module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunsoo Cho, Eunmi Kim, Ae Ja Yee, "The
   Littlewood decomposition via colored Frobenius partitions", arXiv:2503.03121,
   https://arxiv.org/abs/2503.03121, DOI: https://doi.org/10.1007/s11139-025-01186-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import Mathlib.Order.Prod.Lex.Basic

/-!
# $t$-Colored Frobenius Partitions, Kolitsch's Map, and Color Splitting

This module formalizes the $t$-colored Frobenius partitions of Andrews and Kolitsch together with
the color-splitting decomposition used in the Frobenius-partition construction of the Littlewood
decomposition. All declarations live in `namespace Papers.arxiv_2503_03121`.

## Main declarations

- **Colored natural numbers**: `ColoredNat`, `ColoredNat.instLinearOrder`, `ColoredNat.lt_iff`,
  `ColoredNat.le_iff`, `coloredNatEquivNat`, `coloredNatRevEquivNat`,
  `coloredNatRevEquivNat_gt_iff_lt`.
- **Andrews's $t$-colored Frobenius partitions**: `ColoredFrobeniusPartition`,
  `ColoredFrobeniusPartition.weight`, `ColoredFrobeniusPartition.empty`,
  `ColoredFrobeniusPartition.transpose`, `twoColoredWeightTwo`, `twoColoredWeightTwoEquiv`,
  `natCard_twoColoredWeightTwo`, `card_twoColoredWeightTwo`.
- **Kolitsch's bijection $\mathfrak{CF}_t$**: `kolitschMap`, `kolitschEquiv`,
  `mem_kolitschMap_top_iff`, `mem_kolitschMap_bot_iff`, `frobeniusTop_kolitschEquiv_symm`,
  `frobeniusBot_kolitschEquiv_symm`, `mem_frobeniusTop_kolitschEquiv_symm_iff`,
  `mem_frobeniusBot_kolitschEquiv_symm_iff`, `kolitschMap_bot`, `kolitschMap_card_top`,
  `kolitschMap_card_bot`.
- **Color splitting $\mathfrak{C}(\lambda_{(j)})$ and weight/transpose identities**:
  `ColoredFrobeniusPartition.colorTopSlice`, `ColoredFrobeniusPartition.colorBotSlice`,
  `ColoredFrobeniusPartition.colorSlice`, `ofColorSlices`, `colorSlicesEquiv`, `youngColorSlice`,
  `youngColorSlicesEquiv`, `sum_youngColorSlice_card_eq_durfee`,
  `sum_youngColorSlice_snd_card_eq_durfee`, `sum_youngColorSlice_charge_eq_zero`,
  `card_eq_sum_youngColorSlice_int`, `youngColorSlice_transpose_fst`,
  `youngColorSlice_transpose_snd`.
- **Worked example $\lambda = (8, 7, 7, 4, 4, 2)$**: `exampleDiagram877442`,
  `exampleDiagram877442_frobeniusTop`, `exampleDiagram877442_frobeniusBot`,
  `exampleDiagram877442_colorSlices`.

## Source correspondence

Source file:
`Littlewood_decomposition_via_colored_Frobenius_partitions_re.tex`
(`arXiv:2503.03121`):
- Section 2.1, $t$-colored integers and total order (lines 200–204): `ColoredNat`,
  `ColoredNat.instLinearOrder`, `ColoredNat.lt_iff`, `ColoredNat.le_iff`.
- Section 2.1, $t$-colored Frobenius partitions and $2$-colored partitions of $2$ (lines 204–233):
  `ColoredFrobeniusPartition`, `ColoredFrobeniusPartition.weight`, `twoColoredWeightTwoEquiv`,
  `natCard_twoColoredWeightTwo`, `card_twoColoredWeightTwo`.
- Section 2.1, Kolitsch's $t$-colored Frobenius partition $\mathfrak{CF}_t(\lambda)$ and
  color-order reversal (lines 234–265): `coloredNatEquivNat`, `coloredNatRevEquivNat`,
  `coloredNatRevEquivNat_gt_iff_lt`, `kolitschMap`, `kolitschEquiv`.
- Section 3.1, color splitting $\mathfrak{C}(\lambda_{(j)})$ and size formula (lines 454–482,
  503–508): `ColoredFrobeniusPartition.colorTopSlice`, `ColoredFrobeniusPartition.colorBotSlice`,
  `ColoredFrobeniusPartition.colorSlice`, `ofColorSlices`, `colorSlicesEquiv`, `youngColorSlice`,
  `youngColorSlicesEquiv`, `sum_youngColorSlice_card_eq_durfee`,
  `sum_youngColorSlice_charge_eq_zero`, `card_eq_sum_youngColorSlice_int`,
  `youngColorSlice_transpose_fst`, `youngColorSlice_transpose_snd`.
- Worked example $\lambda = (8, 7, 7, 4, 4, 2)$ at $t = 3$ (lines 248–261, 473–482):
  `exampleDiagram877442`, `exampleDiagram877442_frobeniusTop`,
  `exampleDiagram877442_frobeniusBot`, `exampleDiagram877442_colorSlices`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2503_03121

/-! ### Colored integers and order-preserving / order-reversing encodings -/

/-- A $t$-colored nonnegative integer $k_i$, consisting of a numerical value `val : ℕ` and a
color `color : Fin t`. -/
@[ext]
structure ColoredNat (t : ℕ) : Type where
  /-- Numerical value $k \in \mathbb{N}$. -/
  val : ℕ
  /-- Color index $i \in \{0, \dots, t - 1\}$. -/
  color : Fin t
  deriving DecidableEq

namespace ColoredNat

/-- Total ordering on `ColoredNat t`: $k_i > m_j$ iff $k > m$ or ($k = m$ and $i > j$). -/
instance instLinearOrder (t : ℕ) : LinearOrder (ColoredNat t) :=
  LinearOrder.lift' (fun x ↦ toLex (x.val, x.color)) fun _ _ h ↦ by
    have h' := toLex.injective h
    exact ColoredNat.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

@[simp, grind =]
theorem lt_iff {t : ℕ} {x y : ColoredNat t} :
    x < y ↔ x.val < y.val ∨ (x.val = y.val ∧ x.color < y.color) := by
  change toLex (x.val, x.color) < toLex (y.val, y.color) ↔ _
  exact Prod.Lex.toLex_lt_toLex

@[simp, grind =]
theorem le_iff {t : ℕ} {x y : ColoredNat t} :
    x ≤ y ↔ x.val < y.val ∨ (x.val = y.val ∧ x.color ≤ y.color) := by
  change toLex (x.val, x.color) ≤ toLex (y.val, y.color) ↔ _
  exact Prod.Lex.toLex_le_toLex

/-- Strict greater-than characterization on `ColoredNat t`:
$k_i > m_j \iff k > m \lor (k = m \land i > j)$. -/
theorem gt_iff {t : ℕ} {x y : ColoredNat t} :
    x > y ↔ x.val > y.val ∨ (x.val = y.val ∧ x.color > y.color) := by
  simp [gt_iff_lt, eq_comm]

end ColoredNat

/-- Order-preserving bijection between `ColoredNat t` and `ℕ` sending $k_i \mapsto t k + i$ for
$t > 0$. -/
def coloredNatEquivNat {t : ℕ} (ht : 0 < t) : ColoredNat t ≃ ℕ where
  toFun x := t * x.val + x.color.val
  invFun a := ⟨a / t, ⟨a % t, Nat.mod_lt a ht⟩⟩
  left_inv x := by
    ext
    · simp only [Nat.mul_add_div ht, Nat.div_eq_of_lt x.color.isLt, add_zero]
    · simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt x.color.isLt]
  right_inv a := Nat.div_add_mod a t

@[simp, grind =]
theorem coloredNatEquivNat_apply {t : ℕ} (ht : 0 < t) (x : ColoredNat t) :
    coloredNatEquivNat ht x = t * x.val + x.color.val :=
  rfl

@[simp, grind =]
theorem coloredNatEquivNat_symm_apply {t : ℕ} (ht : 0 < t) (a : ℕ) :
    (coloredNatEquivNat ht).symm a = ⟨a / t, ⟨a % t, Nat.mod_lt a ht⟩⟩ :=
  rfl

/-- Color-reversing bijection between `ColoredNat t` and `ℕ` sending
$k_i \mapsto t k + (t - 1 - i)$ for $t > 0$. -/
def coloredNatRevEquivNat {t : ℕ} (ht : 0 < t) : ColoredNat t ≃ ℕ where
  toFun x := t * x.val + (t - 1 - x.color.val)
  invFun b := ⟨b / t, ⟨t - 1 - b % t, by have := Nat.mod_lt b ht; omega⟩⟩
  left_inv x := by
    have hx : x.color.val < t := x.color.isLt
    have hrem : t - 1 - x.color.val < t := by omega
    ext
    · simp only [Nat.mul_add_div ht, Nat.div_eq_of_lt hrem, add_zero]
    · simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      omega
  right_inv b := by
    have hmod : b % t < t := Nat.mod_lt b ht
    have hsub : t - 1 - (t - 1 - b % t) = b % t := by omega
    dsimp only
    rw [hsub, Nat.div_add_mod]

@[simp, grind =]
theorem coloredNatRevEquivNat_apply {t : ℕ} (ht : 0 < t) (x : ColoredNat t) :
    coloredNatRevEquivNat ht x = t * x.val + (t - 1 - x.color.val) :=
  rfl

@[simp, grind =]
theorem coloredNatRevEquivNat_symm_apply {t : ℕ} (ht : 0 < t) (b : ℕ) :
    (coloredNatRevEquivNat ht).symm b =
      ⟨b / t, ⟨t - 1 - b % t, by have := Nat.mod_lt b ht; omega⟩⟩ :=
  rfl

/-- Color-order reversal for fixed quotient $q$:
$t q + (t - 1 - r_1) > t q + (t - 1 - r_2) \iff \langle q, r_1 \rangle < \langle q, r_2 \rangle$. -/
theorem coloredNatRevEquivNat_gt_iff_lt {t : ℕ} (q : ℕ) (r₁ r₂ : Fin t) :
    t * q + (t - 1 - r₁.val) > t * q + (t - 1 - r₂.val) ↔
      (⟨q, r₁⟩ : ColoredNat t) < ⟨q, r₂⟩ := by
  have hr₁ : r₁.val < t := r₁.isLt
  have hr₂ : r₂.val < t := r₂.isLt
  rw [ColoredNat.lt_iff]
  simp only [lt_irrefl, true_and, false_or, Fin.lt_def]
  omega

/-! ### Andrews's $t$-colored Frobenius partitions -/

/-- A $t$-colored Frobenius partition, represented by equal-cardinality finite subsets `top` and
`bot` of `ColoredNat t` (canonically corresponding to strictly decreasing rows under the total
order on `ColoredNat t`). -/
@[ext]
structure ColoredFrobeniusPartition (t : ℕ) : Type where
  /-- Top-row entries in strictly decreasing order (as a finite set). -/
  top : Finset (ColoredNat t)
  /-- Bottom-row entries in strictly decreasing order (as a finite set). -/
  bot : Finset (ColoredNat t)
  /-- The top and bottom rows have the same number of columns. -/
  card_eq : top.card = bot.card
  deriving DecidableEq

namespace ColoredFrobeniusPartition

/-- Weight of a $t$-colored Frobenius partition: the number of columns plus the sum of the
numerical values of all entries in both rows. -/
def weight {t : ℕ} (F : ColoredFrobeniusPartition t) : ℕ :=
  F.top.card + (∑ x ∈ F.top, x.val) + ∑ y ∈ F.bot, y.val

/-- Definitional unfolding of `ColoredFrobeniusPartition.weight`. -/
theorem weight_def {t : ℕ} (F : ColoredFrobeniusPartition t) :
    F.weight = F.top.card + (∑ x ∈ F.top, x.val) + ∑ y ∈ F.bot, y.val :=
  rfl

@[simp, grind =]
theorem weight_mk {t : ℕ} (A B : Finset (ColoredNat t)) (h : A.card = B.card) :
    ({ top := A, bot := B, card_eq := h } : ColoredFrobeniusPartition t).weight =
      A.card + (∑ x ∈ A, x.val) + ∑ y ∈ B, y.val :=
  rfl

/-- The empty $t$-colored Frobenius partition of weight `0`. -/
def empty (t : ℕ) : ColoredFrobeniusPartition t where
  top := ∅
  bot := ∅
  card_eq := rfl

@[simp, grind =]
theorem empty_top (t : ℕ) : (empty t).top = ∅ :=
  rfl

@[simp, grind =]
theorem empty_bot (t : ℕ) : (empty t).bot = ∅ :=
  rfl

@[simp, grind =]
theorem empty_weight (t : ℕ) : (empty t).weight = 0 := by
  simp [weight_def]

@[simp, grind =]
theorem weight_eq_zero_iff {t : ℕ} {F : ColoredFrobeniusPartition t} :
    F.weight = 0 ↔ F = empty t := by
  constructor
  · intro h
    rw [weight_def] at h
    have hcard : F.top.card = 0 := by omega
    have htop : F.top = ∅ := Finset.card_eq_zero.mp hcard
    have hbot : F.bot = ∅ := Finset.card_eq_zero.mp (F.card_eq.symm.trans hcard)
    exact ColoredFrobeniusPartition.ext htop hbot
  · rintro rfl
    exact empty_weight t

/-- Transpose of a $t$-colored Frobenius partition, obtained by swapping `top` and `bot`. -/
def transpose {t : ℕ} (F : ColoredFrobeniusPartition t) : ColoredFrobeniusPartition t where
  top := F.bot
  bot := F.top
  card_eq := F.card_eq.symm

@[simp, grind =]
theorem transpose_top {t : ℕ} (F : ColoredFrobeniusPartition t) : F.transpose.top = F.bot :=
  rfl

@[simp, grind =]
theorem transpose_bot {t : ℕ} (F : ColoredFrobeniusPartition t) : F.transpose.bot = F.top :=
  rfl

@[simp, grind =]
theorem transpose_transpose {t : ℕ} (F : ColoredFrobeniusPartition t) :
    F.transpose.transpose = F :=
  ColoredFrobeniusPartition.ext rfl rfl

@[simp, grind =]
theorem transpose_empty (t : ℕ) : (empty t).transpose = empty t :=
  ColoredFrobeniusPartition.ext rfl rfl

@[simp, grind =]
theorem transpose_weight {t : ℕ} (F : ColoredFrobeniusPartition t) :
    F.transpose.weight = F.weight := by
  rw [weight_def, weight_def, transpose_top, transpose_bot, F.card_eq]
  omega

end ColoredFrobeniusPartition

/-! ### Enumeration of $2$-colored Frobenius partitions of $2$ -/

/-- The 9 explicit $2$-colored Frobenius partitions of weight $2$. -/
def twoColoredWeightTwo : Fin 9 → ColoredFrobeniusPartition 2
  | 0 => ⟨{⟨0, 1⟩, ⟨0, 0⟩}, {⟨0, 1⟩, ⟨0, 0⟩}, rfl⟩
  | 1 => ⟨{⟨1, 0⟩}, {⟨0, 0⟩}, rfl⟩
  | 2 => ⟨{⟨1, 1⟩}, {⟨0, 0⟩}, rfl⟩
  | 3 => ⟨{⟨1, 0⟩}, {⟨0, 1⟩}, rfl⟩
  | 4 => ⟨{⟨1, 1⟩}, {⟨0, 1⟩}, rfl⟩
  | 5 => ⟨{⟨0, 0⟩}, {⟨1, 0⟩}, rfl⟩
  | 6 => ⟨{⟨0, 1⟩}, {⟨1, 0⟩}, rfl⟩
  | 7 => ⟨{⟨0, 0⟩}, {⟨1, 1⟩}, rfl⟩
  | 8 => ⟨{⟨0, 1⟩}, {⟨1, 1⟩}, rfl⟩

/-- Every partition in `twoColoredWeightTwo` has weight `2`. -/
theorem weight_twoColoredWeightTwo (i : Fin 9) : (twoColoredWeightTwo i).weight = 2 := by
  fin_cases i <;> decide

/-- `twoColoredWeightTwo` is injective. -/
theorem twoColoredWeightTwo_injective : Function.Injective twoColoredWeightTwo := by
  intro i j h
  have htop : (twoColoredWeightTwo i).top = (twoColoredWeightTwo j).top :=
    congrArg ColoredFrobeniusPartition.top h
  have hbot : (twoColoredWeightTwo i).bot = (twoColoredWeightTwo j).bot :=
    congrArg ColoredFrobeniusPartition.bot h
  have hcard : (twoColoredWeightTwo i).top.card = (twoColoredWeightTwo j).top.card :=
    congrArg Finset.card htop
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd hcard (by decide)
    | (simp only [twoColoredWeightTwo, Finset.singleton_inj] at htop hbot
       exact absurd (And.intro htop hbot) (by decide))

private theorem eq_twoColoredZeroPair_of_sum_val_eq_zero {S : Finset (ColoredNat 2)}
    (hcard : S.card = 2) (hsum : ∑ x ∈ S, x.val = 0) :
    S = ({⟨0, 1⟩, ⟨0, 0⟩} : Finset (ColoredNat 2)) := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hcard]; decide)
  have hle : x.val ≤ ∑ y ∈ S, y.val := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
  have hx0 : x.val = 0 := Nat.eq_zero_of_le_zero (hsum ▸ hle)
  rcases x with ⟨v, c⟩
  dsimp only at hx0
  subst hx0
  fin_cases c <;> decide

/-- Every $2$-colored Frobenius partition of weight $2$ is one of the 9 partitions in
`twoColoredWeightTwo`. -/
theorem exists_twoColoredWeightTwo_of_weight_eq_two {F : ColoredFrobeniusPartition 2}
    (hF : F.weight = 2) : ∃ i : Fin 9, twoColoredWeightTwo i = F := by
  rw [ColoredFrobeniusPartition.weight_def] at hF
  rcases Nat.lt_trichotomy F.top.card 1 with h0 | h1 | hgt
  · have hc0 : F.top.card = 0 := by omega
    have ht0 : F.top = ∅ := Finset.card_eq_zero.mp hc0
    have hb0 : F.bot = ∅ := Finset.card_eq_zero.mp (F.card_eq.symm.trans hc0)
    rw [ht0, hb0] at hF
    simp at hF
  · obtain ⟨⟨a, ca⟩, htop⟩ := Finset.card_eq_one.mp h1
    obtain ⟨⟨b, cb⟩, hbot⟩ := Finset.card_eq_one.mp (F.card_eq.symm.trans h1)
    rw [htop, hbot, Finset.card_singleton, Finset.sum_singleton, Finset.sum_singleton] at hF
    dsimp only at hF
    rcases (by omega : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · fin_cases ca <;> fin_cases cb
      · exact ⟨1, ColoredFrobeniusPartition.ext (by rw [htop]; rfl) (by rw [hbot]; rfl)⟩
      · exact ⟨3, ColoredFrobeniusPartition.ext (by rw [htop]; rfl) (by rw [hbot]; rfl)⟩
      · exact ⟨2, ColoredFrobeniusPartition.ext (by rw [htop]; rfl) (by rw [hbot]; rfl)⟩
      · exact ⟨4, ColoredFrobeniusPartition.ext (by rw [htop]; rfl) (by rw [hbot]; rfl)⟩
    · fin_cases ca <;> fin_cases cb
      · exact ⟨5, ColoredFrobeniusPartition.ext (by rw [htop]; rfl) (by rw [hbot]; rfl)⟩
      · exact ⟨7, ColoredFrobeniusPartition.ext (by rw [htop]; rfl) (by rw [hbot]; rfl)⟩
      · exact ⟨6, ColoredFrobeniusPartition.ext (by rw [htop]; rfl) (by rw [hbot]; rfl)⟩
      · exact ⟨8, ColoredFrobeniusPartition.ext (by rw [htop]; rfl) (by rw [hbot]; rfl)⟩
  · have hc2 : F.top.card = 2 := by omega
    have hbot2 : F.bot.card = 2 := F.card_eq.symm.trans hc2
    have hsum1 : ∑ x ∈ F.top, x.val = 0 := by omega
    have hsum2 : ∑ y ∈ F.bot, y.val = 0 := by omega
    refine ⟨0, ColoredFrobeniusPartition.ext ?_ ?_⟩
    · exact (eq_twoColoredZeroPair_of_sum_val_eq_zero hc2 hsum1).symm
    · exact (eq_twoColoredZeroPair_of_sum_val_eq_zero hbot2 hsum2).symm

/-- Explicit bijection between `Fin 9` and the weight-$2$ $2$-colored Frobenius partitions. -/
noncomputable def twoColoredWeightTwoEquiv :
    Fin 9 ≃ {F : ColoredFrobeniusPartition 2 // F.weight = 2} :=
  Equiv.ofBijective (fun i ↦ ⟨twoColoredWeightTwo i, weight_twoColoredWeightTwo i⟩)
    ⟨fun _ _ h ↦ twoColoredWeightTwo_injective (congrArg Subtype.val h),
     fun ⟨_, hF⟩ ↦ let ⟨i, hi⟩ := exists_twoColoredWeightTwo_of_weight_eq_two hF
       ⟨i, Subtype.ext hi⟩⟩

/-- There are exactly $9$ $2$-colored Frobenius partitions of weight $2$ (`Nat.card`). -/
theorem natCard_twoColoredWeightTwo :
    Nat.card {F : ColoredFrobeniusPartition 2 // F.weight = 2} = 9 := by
  rw [Nat.card_congr twoColoredWeightTwoEquiv.symm, Nat.card_fin]

/-- Finite type instance for weight-$2$ $2$-colored Frobenius partitions. -/
noncomputable instance instFintypeTwoColoredWeightTwo :
    Fintype {F : ColoredFrobeniusPartition 2 // F.weight = 2} :=
  Fintype.ofEquiv (Fin 9) twoColoredWeightTwoEquiv

/-- There are exactly $9$ $2$-colored Frobenius partitions of weight $2$ (`Fintype.card`). -/
theorem card_twoColoredWeightTwo :
    Fintype.card {F : ColoredFrobeniusPartition 2 // F.weight = 2} = 9 := by
  rw [Fintype.card_congr twoColoredWeightTwoEquiv.symm, Fintype.card_fin]

/-! ### Kolitsch's $t$-colored Frobenius partition $\mathfrak{CF}_t(\lambda)$ -/

/-- Kolitsch's $t$-colored Frobenius partition $\mathfrak{CF}_t(\mu)$ attached to a Young diagram
`μ` for $t > 0$. -/
def kolitschMap {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) : ColoredFrobeniusPartition t where
  top := μ.frobeniusTop.map (coloredNatEquivNat ht).symm.toEmbedding
  bot := μ.frobeniusBot.map (coloredNatRevEquivNat ht).symm.toEmbedding
  card_eq := by simp

/-- Definitional unfolding of `kolitschMap`. -/
theorem kolitschMap_def {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    kolitschMap ht μ =
      { top := μ.frobeniusTop.map (coloredNatEquivNat ht).symm.toEmbedding
        bot := μ.frobeniusBot.map (coloredNatRevEquivNat ht).symm.toEmbedding
        card_eq := by simp } :=
  rfl

/-- Explicit image description of `(kolitschMap ht μ).top`. -/
theorem kolitschMap_top_eq {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    (kolitschMap ht μ).top = μ.frobeniusTop.map (coloredNatEquivNat ht).symm.toEmbedding :=
  rfl

/-- Explicit image description of `(kolitschMap ht μ).bot`. -/
theorem kolitschMap_bot_eq {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    (kolitschMap ht μ).bot = μ.frobeniusBot.map (coloredNatRevEquivNat ht).symm.toEmbedding :=
  rfl

@[simp, grind =]
theorem mem_kolitschMap_top_iff {t : ℕ} (ht : 0 < t) {μ : YoungDiagram} {x : ColoredNat t} :
    x ∈ (kolitschMap ht μ).top ↔ t * x.val + x.color.val ∈ μ.frobeniusTop := by
  rw [kolitschMap_top_eq, Finset.mem_map_equiv]
  simp

@[simp, grind =]
theorem mem_kolitschMap_bot_iff {t : ℕ} (ht : 0 < t) {μ : YoungDiagram} {y : ColoredNat t} :
    y ∈ (kolitschMap ht μ).bot ↔ t * y.val + (t - 1 - y.color.val) ∈ μ.frobeniusBot := by
  rw [kolitschMap_bot_eq, Finset.mem_map_equiv]
  simp

@[simp, grind =]
theorem kolitschMap_bot {t : ℕ} (ht : 0 < t) :
    kolitschMap ht ⊥ = ColoredFrobeniusPartition.empty t := by
  ext x <;> simp

@[simp, grind =]
theorem kolitschMap_card_top {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    (kolitschMap ht μ).top.card = μ.durfee := by
  rw [kolitschMap_top_eq, Finset.card_map, YoungDiagram.card_frobeniusTop]

@[simp, grind =]
theorem kolitschMap_card_bot {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    (kolitschMap ht μ).bot.card = μ.durfee := by
  rw [kolitschMap_bot_eq, Finset.card_map, YoungDiagram.card_frobeniusBot]

/-- Kolitsch's bijection between Young diagrams and $t$-colored Frobenius partitions for $t > 0$. -/
def kolitschEquiv {t : ℕ} (ht : 0 < t) : YoungDiagram ≃ ColoredFrobeniusPartition t where
  toFun := kolitschMap ht
  invFun F :=
    YoungDiagram.ofFrobeniusSets
      (F.top.map (coloredNatEquivNat ht).toEmbedding)
      (F.bot.map (coloredNatRevEquivNat ht).toEmbedding)
      (by simp [F.card_eq])
  left_inv μ := by
    refine YoungDiagram.eq_of_frobeniusTop_eq_and_frobeniusBot_eq ?_ ?_
    · rw [YoungDiagram.frobeniusTop_ofFrobeniusSets]
      ext a
      rw [Finset.mem_map_equiv, kolitschMap_top_eq, Finset.mem_map_equiv]
      exact iff_of_eq (congrArg (· ∈ μ.frobeniusTop) ((coloredNatEquivNat ht).apply_symm_apply a))
    · rw [YoungDiagram.frobeniusBot_ofFrobeniusSets]
      ext b
      rw [Finset.mem_map_equiv, kolitschMap_bot_eq, Finset.mem_map_equiv]
      exact iff_of_eq
        (congrArg (· ∈ μ.frobeniusBot) ((coloredNatRevEquivNat ht).apply_symm_apply b))
  right_inv F := by
    ext x
    · rw [kolitschMap_top_eq, Finset.mem_map_equiv, YoungDiagram.frobeniusTop_ofFrobeniusSets,
        Finset.mem_map_equiv]
      change (coloredNatEquivNat ht).symm (coloredNatEquivNat ht x) ∈ F.top ↔ x ∈ F.top
      rw [Equiv.symm_apply_apply]
    · rw [kolitschMap_bot_eq, Finset.mem_map_equiv, YoungDiagram.frobeniusBot_ofFrobeniusSets,
        Finset.mem_map_equiv]
      change (coloredNatRevEquivNat ht).symm (coloredNatRevEquivNat ht x) ∈ F.bot ↔ x ∈ F.bot
      rw [Equiv.symm_apply_apply]

@[simp, grind =]
theorem kolitschEquiv_apply {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    kolitschEquiv ht μ = kolitschMap ht μ :=
  rfl

/-- Inverse evaluation of `kolitschEquiv` via `YoungDiagram.ofFrobeniusSets`. -/
theorem kolitschEquiv_symm_apply {t : ℕ} (ht : 0 < t) (F : ColoredFrobeniusPartition t) :
    (kolitschEquiv ht).symm F =
      YoungDiagram.ofFrobeniusSets
        (F.top.map (coloredNatEquivNat ht).toEmbedding)
        (F.bot.map (coloredNatRevEquivNat ht).toEmbedding)
        (by simp [F.card_eq]) :=
  rfl

@[simp, grind =]
theorem frobeniusTop_kolitschEquiv_symm {t : ℕ} (ht : 0 < t)
    (F : ColoredFrobeniusPartition t) :
    ((kolitschEquiv ht).symm F).frobeniusTop = F.top.map (coloredNatEquivNat ht).toEmbedding := by
  rw [kolitschEquiv_symm_apply, YoungDiagram.frobeniusTop_ofFrobeniusSets]

@[simp, grind =]
theorem frobeniusBot_kolitschEquiv_symm {t : ℕ} (ht : 0 < t)
    (F : ColoredFrobeniusPartition t) :
    ((kolitschEquiv ht).symm F).frobeniusBot =
      F.bot.map (coloredNatRevEquivNat ht).toEmbedding := by
  rw [kolitschEquiv_symm_apply, YoungDiagram.frobeniusBot_ofFrobeniusSets]

/-- Membership in `((kolitschEquiv ht).symm F).frobeniusTop` via `(coloredNatEquivNat ht).symm`. -/
@[grind =]
theorem mem_frobeniusTop_kolitschEquiv_symm_iff {t : ℕ} (ht : 0 < t)
    (F : ColoredFrobeniusPartition t) (a : ℕ) :
    a ∈ ((kolitschEquiv ht).symm F).frobeniusTop ↔ (coloredNatEquivNat ht).symm a ∈ F.top := by
  rw [frobeniusTop_kolitschEquiv_symm, Finset.mem_map_equiv]

/-- Membership in `((kolitschEquiv ht).symm F).frobeniusBot` via
`(coloredNatRevEquivNat ht).symm`. -/
@[grind =]
theorem mem_frobeniusBot_kolitschEquiv_symm_iff {t : ℕ} (ht : 0 < t)
    (F : ColoredFrobeniusPartition t) (b : ℕ) :
    b ∈ ((kolitschEquiv ht).symm F).frobeniusBot ↔ (coloredNatRevEquivNat ht).symm b ∈ F.bot := by
  rw [frobeniusBot_kolitschEquiv_symm, Finset.mem_map_equiv]

@[simp, grind =]
theorem durfee_kolitschEquiv_symm {t : ℕ} (ht : 0 < t) (F : ColoredFrobeniusPartition t) :
    ((kolitschEquiv ht).symm F).durfee = F.top.card := by
  rw [kolitschEquiv_symm_apply, YoungDiagram.durfee_ofFrobeniusSets, Finset.card_map]

/-! ### Color splitting $\mathfrak{C}(\lambda_{(j)})$ and weight / transpose identities -/

namespace ColoredFrobeniusPartition

/-- Top-row numerical entries of `F` having color `j`. -/
def colorTopSlice {t : ℕ} (F : ColoredFrobeniusPartition t) (j : Fin t) : Finset ℕ :=
  (F.top.filter (·.color = j)).image ColoredNat.val

/-- Definitional unfolding of `ColoredFrobeniusPartition.colorTopSlice`. -/
theorem colorTopSlice_def {t : ℕ} (F : ColoredFrobeniusPartition t) (j : Fin t) :
    F.colorTopSlice j = (F.top.filter (·.color = j)).image ColoredNat.val :=
  rfl

/-- Bottom-row numerical entries of `F` having color `j`. -/
def colorBotSlice {t : ℕ} (F : ColoredFrobeniusPartition t) (j : Fin t) : Finset ℕ :=
  (F.bot.filter (·.color = j)).image ColoredNat.val

/-- Definitional unfolding of `ColoredFrobeniusPartition.colorBotSlice`. -/
theorem colorBotSlice_def {t : ℕ} (F : ColoredFrobeniusPartition t) (j : Fin t) :
    F.colorBotSlice j = (F.bot.filter (·.color = j)).image ColoredNat.val :=
  rfl

/-- The two-rowed array $\mathfrak{C}_j(F)$ obtained by collecting the entries of color `j` from
`F`. -/
def colorSlice {t : ℕ} (F : ColoredFrobeniusPartition t) (j : Fin t) : Finset ℕ × Finset ℕ :=
  (F.colorTopSlice j, F.colorBotSlice j)

/-- Definitional unfolding of `ColoredFrobeniusPartition.colorSlice`. -/
theorem colorSlice_def {t : ℕ} (F : ColoredFrobeniusPartition t) (j : Fin t) :
    F.colorSlice j = (F.colorTopSlice j, F.colorBotSlice j) :=
  rfl

@[simp, grind =]
theorem colorSlice_fst {t : ℕ} (F : ColoredFrobeniusPartition t) (j : Fin t) :
    (F.colorSlice j).1 = F.colorTopSlice j :=
  rfl

@[simp, grind =]
theorem colorSlice_snd {t : ℕ} (F : ColoredFrobeniusPartition t) (j : Fin t) :
    (F.colorSlice j).2 = F.colorBotSlice j :=
  rfl

end ColoredFrobeniusPartition

@[simp, grind =]
theorem mem_colorTopSlice_iff {t : ℕ} {F : ColoredFrobeniusPartition t} {j : Fin t} {q : ℕ} :
    q ∈ F.colorTopSlice j ↔ ColoredNat.mk q j ∈ F.top := by
  rw [ColoredFrobeniusPartition.colorTopSlice_def, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    have hmk : ColoredNat.mk x.val j = x := ColoredNat.ext rfl hx.2.symm
    simpa [hmk] using hx.1
  · intro hmem
    exact ⟨⟨q, j⟩, Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩

@[simp, grind =]
theorem mem_colorBotSlice_iff {t : ℕ} {F : ColoredFrobeniusPartition t} {j : Fin t} {q : ℕ} :
    q ∈ F.colorBotSlice j ↔ ColoredNat.mk q j ∈ F.bot := by
  rw [ColoredFrobeniusPartition.colorBotSlice_def, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Finset.mem_filter] at hy
    have hmk : ColoredNat.mk y.val j = y := ColoredNat.ext rfl hy.2.symm
    simpa [hmk] using hy.1
  · intro hmem
    exact ⟨⟨q, j⟩, Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩

namespace ColoredFrobeniusPartition

@[simp, grind =]
theorem colorTopSlice_empty (t : ℕ) (j : Fin t) : (empty t).colorTopSlice j = ∅ := by
  ext q
  simp

@[simp, grind =]
theorem colorBotSlice_empty (t : ℕ) (j : Fin t) : (empty t).colorBotSlice j = ∅ := by
  ext q
  simp

@[simp, grind =]
theorem colorTopSlice_transpose {t : ℕ} (F : ColoredFrobeniusPartition t) (j : Fin t) :
    F.transpose.colorTopSlice j = F.colorBotSlice j := by
  ext q
  simp

@[simp, grind =]
theorem colorBotSlice_transpose {t : ℕ} (F : ColoredFrobeniusPartition t) (j : Fin t) :
    F.transpose.colorBotSlice j = F.colorTopSlice j := by
  ext q
  simp

end ColoredFrobeniusPartition

private theorem card_colorTopSlice_eq_card_filter {t : ℕ} (F : ColoredFrobeniusPartition t)
    (j : Fin t) : (F.colorTopSlice j).card = (F.top.filter (·.color = j)).card := by
  rw [ColoredFrobeniusPartition.colorTopSlice_def]
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  rw [Finset.coe_filter] at hx hy
  exact ColoredNat.ext hxy (hx.2.trans hy.2.symm)

private theorem card_colorBotSlice_eq_card_filter {t : ℕ} (F : ColoredFrobeniusPartition t)
    (j : Fin t) : (F.colorBotSlice j).card = (F.bot.filter (·.color = j)).card := by
  rw [ColoredFrobeniusPartition.colorBotSlice_def]
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  rw [Finset.coe_filter] at hx hy
  exact ColoredNat.ext hxy (hx.2.trans hy.2.symm)

/-- The color-top slice cardinalities sum to `F.top.card`. -/
theorem sum_colorTopSlice_card {t : ℕ} (F : ColoredFrobeniusPartition t) :
    ∑ j : Fin t, (F.colorTopSlice j).card = F.top.card := by
  simp_rw [card_colorTopSlice_eq_card_filter]
  exact (Finset.card_eq_sum_card_fiberwise (f := ColoredNat.color)
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- The color-bottom slice cardinalities sum to `F.bot.card`. -/
theorem sum_colorBotSlice_card {t : ℕ} (F : ColoredFrobeniusPartition t) :
    ∑ j : Fin t, (F.colorBotSlice j).card = F.bot.card := by
  simp_rw [card_colorBotSlice_eq_card_filter]
  exact (Finset.card_eq_sum_card_fiberwise (f := ColoredNat.color)
    (fun _ _ ↦ Finset.mem_univ _)).symm

private theorem card_biUnion_colorSlice {t : ℕ} (A : Fin t → Finset ℕ) :
    (Finset.univ.biUnion fun j : Fin t ↦ (A j).map
      ⟨fun q ↦ ColoredNat.mk q j, fun _ _ h ↦ congrArg ColoredNat.val h⟩).card =
      ∑ j : Fin t, (A j).card := by
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.card_map _
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨q, c⟩ h₁ h₂
    simp only [Finset.mem_map] at h₁ h₂
    obtain ⟨_, _, h₁'⟩ := h₁
    obtain ⟨_, _, h₂'⟩ := h₂
    have hc₁ : c = j₁ := congrArg ColoredNat.color h₁'.symm
    have hc₂ : c = j₂ := congrArg ColoredNat.color h₂'.symm
    exact hne (hc₁.symm.trans hc₂)

/-- Assembles a `ColoredFrobeniusPartition t` from a balanced family
`S : Fin t → Finset ℕ × Finset ℕ` of color slices. -/
def ofColorSlices {t : ℕ} (S : Fin t → Finset ℕ × Finset ℕ)
    (hbal : ∑ j : Fin t, (S j).1.card = ∑ j : Fin t, (S j).2.card) :
    ColoredFrobeniusPartition t where
  top := Finset.univ.biUnion fun j : Fin t ↦
    (S j).1.map ⟨fun q ↦ ColoredNat.mk q j, fun _ _ h ↦ congrArg ColoredNat.val h⟩
  bot := Finset.univ.biUnion fun j : Fin t ↦
    (S j).2.map ⟨fun q ↦ ColoredNat.mk q j, fun _ _ h ↦ congrArg ColoredNat.val h⟩
  card_eq := by
    rw [card_biUnion_colorSlice (fun j ↦ (S j).1), card_biUnion_colorSlice (fun j ↦ (S j).2),
      hbal]

/-- Definitional unfolding of `ofColorSlices`. -/
theorem ofColorSlices_def {t : ℕ} (S : Fin t → Finset ℕ × Finset ℕ)
    (hbal : ∑ j : Fin t, (S j).1.card = ∑ j : Fin t, (S j).2.card) :
    ofColorSlices S hbal =
      { top := Finset.univ.biUnion fun j : Fin t ↦
          (S j).1.map ⟨fun q ↦ ColoredNat.mk q j, fun _ _ h ↦ congrArg ColoredNat.val h⟩
        bot := Finset.univ.biUnion fun j : Fin t ↦
          (S j).2.map ⟨fun q ↦ ColoredNat.mk q j, fun _ _ h ↦ congrArg ColoredNat.val h⟩
        card_eq := by
          rw [card_biUnion_colorSlice (fun j ↦ (S j).1),
            card_biUnion_colorSlice (fun j ↦ (S j).2), hbal] } :=
  rfl

@[simp, grind =]
theorem mem_ofColorSlices_top_iff {t : ℕ} (S : Fin t → Finset ℕ × Finset ℕ)
    (hbal : ∑ j : Fin t, (S j).1.card = ∑ j : Fin t, (S j).2.card) (x : ColoredNat t) :
    x ∈ (ofColorSlices S hbal).top ↔ x.val ∈ (S x.color).1 := by
  rw [ofColorSlices_def]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨j, q, hq, hxq⟩
    have hq' : q = x.val := congrArg ColoredNat.val hxq
    have hj' : j = x.color := congrArg ColoredNat.color hxq
    simpa [hq', hj'] using hq
  · intro hx
    exact ⟨x.color, x.val, hx, rfl⟩

@[simp, grind =]
theorem mem_ofColorSlices_bot_iff {t : ℕ} (S : Fin t → Finset ℕ × Finset ℕ)
    (hbal : ∑ j : Fin t, (S j).1.card = ∑ j : Fin t, (S j).2.card) (y : ColoredNat t) :
    y ∈ (ofColorSlices S hbal).bot ↔ y.val ∈ (S y.color).2 := by
  rw [ofColorSlices_def]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨j, q, hq, hyq⟩
    have hq' : q = y.val := congrArg ColoredNat.val hyq
    have hj' : j = y.color := congrArg ColoredNat.color hyq
    simpa [hq', hj'] using hq
  · intro hy
    exact ⟨y.color, y.val, hy, rfl⟩

@[simp, grind =]
theorem colorTopSlice_ofColorSlices {t : ℕ} (S : Fin t → Finset ℕ × Finset ℕ)
    (hbal : ∑ j : Fin t, (S j).1.card = ∑ j : Fin t, (S j).2.card) (j : Fin t) :
    (ofColorSlices S hbal).colorTopSlice j = (S j).1 := by
  ext q
  simp

@[simp, grind =]
theorem colorBotSlice_ofColorSlices {t : ℕ} (S : Fin t → Finset ℕ × Finset ℕ)
    (hbal : ∑ j : Fin t, (S j).1.card = ∑ j : Fin t, (S j).2.card) (j : Fin t) :
    (ofColorSlices S hbal).colorBotSlice j = (S j).2 := by
  ext q
  simp

@[simp, grind =]
theorem colorSlice_ofColorSlices {t : ℕ} (S : Fin t → Finset ℕ × Finset ℕ)
    (hbal : ∑ j : Fin t, (S j).1.card = ∑ j : Fin t, (S j).2.card) (j : Fin t) :
    (ofColorSlices S hbal).colorSlice j = S j :=
  Prod.ext (colorTopSlice_ofColorSlices S hbal j) (colorBotSlice_ofColorSlices S hbal j)

@[simp, grind =]
theorem ofColorSlices_colorSlice {t : ℕ} (F : ColoredFrobeniusPartition t) :
    ofColorSlices F.colorSlice (by
      simpa using
        (sum_colorTopSlice_card F).trans (F.card_eq.trans (sum_colorBotSlice_card F).symm)) =
      F := by
  ext x <;> simp

/-- Bijection between $t$-colored Frobenius partitions and balanced $t$-tuples of pairs of
finite subsets of `ℕ`. -/
def colorSlicesEquiv (t : ℕ) :
    ColoredFrobeniusPartition t ≃
      {S : Fin t → Finset ℕ × Finset ℕ // ∑ j, (S j).1.card = ∑ j, (S j).2.card} where
  toFun F :=
    ⟨F.colorSlice, by
      simpa using
        (sum_colorTopSlice_card F).trans (F.card_eq.trans (sum_colorBotSlice_card F).symm)⟩
  invFun S := ofColorSlices S.1 S.2
  left_inv F := ofColorSlices_colorSlice F
  right_inv S := Subtype.ext (funext fun j ↦ colorSlice_ofColorSlices S.1 S.2 j)

@[simp, grind =]
theorem colorSlicesEquiv_apply (t : ℕ) (F : ColoredFrobeniusPartition t) :
    (colorSlicesEquiv t F : Fin t → Finset ℕ × Finset ℕ) = F.colorSlice :=
  rfl

@[simp, grind =]
theorem colorSlicesEquiv_symm_apply (t : ℕ)
    (S : {S : Fin t → Finset ℕ × Finset ℕ // ∑ j, (S j).1.card = ∑ j, (S j).2.card}) :
    (colorSlicesEquiv t).symm S = ofColorSlices S.1 S.2 :=
  rfl

/-- The color-$j$ two-rowed slice $\mathfrak{C}(\mu_{(j)})$ of a Young diagram `μ` for `t > 0`. -/
def youngColorSlice {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) (j : Fin t) :
    Finset ℕ × Finset ℕ :=
  (kolitschMap ht μ).colorSlice j

/-- Definitional unfolding of `youngColorSlice`. -/
theorem youngColorSlice_def {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) (j : Fin t) :
    youngColorSlice ht μ j = (kolitschMap ht μ).colorSlice j :=
  rfl

@[simp, grind =]
theorem mem_youngColorSlice_fst_iff {t : ℕ} (ht : 0 < t) {μ : YoungDiagram} {j : Fin t} {q : ℕ} :
    q ∈ (youngColorSlice ht μ j).1 ↔ t * q + j.val ∈ μ.frobeniusTop := by
  rw [youngColorSlice_def, ColoredFrobeniusPartition.colorSlice_fst, mem_colorTopSlice_iff,
    mem_kolitschMap_top_iff]

@[simp, grind =]
theorem mem_youngColorSlice_snd_iff {t : ℕ} (ht : 0 < t) {μ : YoungDiagram} {j : Fin t} {q : ℕ} :
    q ∈ (youngColorSlice ht μ j).2 ↔ t * q + (t - 1 - j.val) ∈ μ.frobeniusBot := by
  rw [youngColorSlice_def, ColoredFrobeniusPartition.colorSlice_snd, mem_colorBotSlice_iff,
    mem_kolitschMap_bot_iff]

@[simp, grind =]
theorem youngColorSlice_bot {t : ℕ} (ht : 0 < t) (j : Fin t) :
    youngColorSlice ht ⊥ j = (∅, ∅) := by
  ext q <;> simp

/-- Bijection between Young diagrams and balanced $t$-tuples of color-slice pairs for $t > 0$. -/
def youngColorSlicesEquiv {t : ℕ} (ht : 0 < t) :
    YoungDiagram ≃
      {S : Fin t → Finset ℕ × Finset ℕ // ∑ j, (S j).1.card = ∑ j, (S j).2.card} :=
  (kolitschEquiv ht).trans (colorSlicesEquiv t)

@[simp, grind =]
theorem youngColorSlicesEquiv_apply {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    (youngColorSlicesEquiv ht μ : Fin t → Finset ℕ × Finset ℕ) = youngColorSlice ht μ :=
  rfl

@[simp, grind =]
theorem youngColorSlicesEquiv_symm_apply {t : ℕ} (ht : 0 < t)
    (S : {S : Fin t → Finset ℕ × Finset ℕ // ∑ j, (S j).1.card = ∑ j, (S j).2.card}) :
    (youngColorSlicesEquiv ht).symm S = (kolitschEquiv ht).symm (ofColorSlices S.1 S.2) :=
  rfl

/-- The sum of top color-slice cardinalities $\sum_{j=0}^{t-1} u_j$ equals the Durfee square side
length `μ.durfee`. -/
theorem sum_youngColorSlice_card_eq_durfee {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    ∑ j : Fin t, (youngColorSlice ht μ j).1.card = μ.durfee := by
  simp_rw [youngColorSlice_def, ColoredFrobeniusPartition.colorSlice_fst]
  rw [sum_colorTopSlice_card, kolitschMap_card_top]

/-- The sum of bottom color-slice cardinalities $\sum_{j=0}^{t-1} v_j$ equals the Durfee square
side length `μ.durfee`. -/
theorem sum_youngColorSlice_snd_card_eq_durfee {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    ∑ j : Fin t, (youngColorSlice ht μ j).2.card = μ.durfee := by
  simp_rw [youngColorSlice_def, ColoredFrobeniusPartition.colorSlice_snd]
  rw [sum_colorBotSlice_card, kolitschMap_card_bot]

/-- The signed color-charge vector $w_j = u_j - v_j$ sums to `0`. -/
theorem sum_youngColorSlice_charge_eq_zero {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    ∑ j : Fin t,
      (((youngColorSlice ht μ j).1.card : ℤ) - ((youngColorSlice ht μ j).2.card : ℤ)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin t, ((youngColorSlice ht μ j).1.card : ℤ) = (μ.durfee : ℤ) := by
    exact_mod_cast sum_youngColorSlice_card_eq_durfee ht μ
  have h2 : ∑ j : Fin t, ((youngColorSlice ht μ j).2.card : ℤ) = (μ.durfee : ℤ) := by
    exact_mod_cast sum_youngColorSlice_snd_card_eq_durfee ht μ
  rw [h1, h2, sub_self]

private theorem sum_top_eq_sum_colorTopSlice {t : ℕ} {M : Type*} [AddCommMonoid M]
    (F : ColoredFrobeniusPartition t) (f : ColoredNat t → M) :
    ∑ x ∈ F.top, f x = ∑ j : Fin t, ∑ a ∈ F.colorTopSlice j, f ⟨a, j⟩ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := ColoredNat.color) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ColoredFrobeniusPartition.colorTopSlice_def, Finset.sum_image]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx
    exact congrArg f (ColoredNat.ext rfl hx.2)
  · intro x hx y hy hxy
    rw [Finset.coe_filter] at hx hy
    exact ColoredNat.ext hxy (hx.2.trans hy.2.symm)

private theorem sum_bot_eq_sum_colorBotSlice {t : ℕ} {M : Type*} [AddCommMonoid M]
    (F : ColoredFrobeniusPartition t) (f : ColoredNat t → M) :
    ∑ y ∈ F.bot, f y = ∑ j : Fin t, ∑ b ∈ F.colorBotSlice j, f ⟨b, j⟩ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := ColoredNat.color) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ColoredFrobeniusPartition.colorBotSlice_def, Finset.sum_image]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_filter] at hy
    exact congrArg f (ColoredNat.ext rfl hy.2)
  · intro x hx y hy hxy
    rw [Finset.coe_filter] at hx hy
    exact ColoredNat.ext hxy (hx.2.trans hy.2.symm)

/-- **Color-sliced weight identity**: expresses `μ.card` in terms of the color-split arrays
`youngColorSlice ht μ j` and their cardinalities $u_j, v_j$. -/
theorem card_eq_sum_youngColorSlice_int {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    (μ.card : ℤ) =
      ∑ j : Fin t,
        ((t : ℤ) * (∑ a ∈ (youngColorSlice ht μ j).1, (a : ℤ)) +
          (t : ℤ) * (∑ b ∈ (youngColorSlice ht μ j).2, (b : ℤ)) +
          (j.val : ℤ) *
            (((youngColorSlice ht μ j).1.card : ℤ) - ((youngColorSlice ht μ j).2.card : ℤ)) +
          (t : ℤ) * ((youngColorSlice ht μ j).2.card : ℤ)) := by
  have htop : ∑ a ∈ μ.frobeniusTop, a =
      ∑ j : Fin t, (t * (∑ a ∈ (youngColorSlice ht μ j).1, a) +
        j.val * (youngColorSlice ht μ j).1.card) := by
    have hmap : ∑ a ∈ μ.frobeniusTop, a =
        ∑ x ∈ (kolitschMap ht μ).top, (t * x.val + x.color.val) := by
      rw [kolitschMap_top_eq, Finset.sum_map]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact ((coloredNatEquivNat ht).apply_symm_apply a).symm
    rw [hmap, sum_top_eq_sum_colorTopSlice]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [youngColorSlice_def, ColoredFrobeniusPartition.colorSlice_fst,
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ j.val]
    rw [← Finset.mul_sum]
  have hbot : ∑ b ∈ μ.frobeniusBot, b =
      ∑ j : Fin t, (t * (∑ b ∈ (youngColorSlice ht μ j).2, b) +
        (t - 1 - j.val) * (youngColorSlice ht μ j).2.card) := by
    have hmap : ∑ b ∈ μ.frobeniusBot, b =
        ∑ y ∈ (kolitschMap ht μ).bot, (t * y.val + (t - 1 - y.color.val)) := by
      rw [kolitschMap_bot_eq, Finset.sum_map]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact ((coloredNatRevEquivNat ht).apply_symm_apply b).symm
    rw [hmap, sum_bot_eq_sum_colorBotSlice]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [youngColorSlice_def, ColoredFrobeniusPartition.colorSlice_snd,
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ (t - 1 - j.val)]
    rw [← Finset.mul_sum]
  have hnat : μ.card =
      ∑ j : Fin t,
        ((youngColorSlice ht μ j).2.card +
          (t * (∑ a ∈ (youngColorSlice ht μ j).1, a) + j.val * (youngColorSlice ht μ j).1.card) +
          (t * (∑ b ∈ (youngColorSlice ht μ j).2, b) +
            (t - 1 - j.val) * (youngColorSlice ht μ j).2.card)) := by
    rw [YoungDiagram.card_eq_durfee_add_sum_top_bot, htop, hbot,
      ← sum_youngColorSlice_snd_card_eq_durfee ht μ]
    simp only [Finset.sum_add_distrib]
  have hz := congrArg (Nat.cast (R := ℤ)) hnat
  rw [Nat.cast_sum] at hz
  rw [hz]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.val < t := j.isLt
  have hsub : ((t - 1 - j.val : ℕ) : ℤ) = (t : ℤ) - 1 - (j.val : ℤ) := by omega
  push_cast
  rw [hsub]
  ring

/-- Transposing `μ` swaps the first component of `youngColorSlice` at color `j` with the second
component at the reflected color `j.rev`. -/
@[simp, grind =]
theorem youngColorSlice_transpose_fst {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) (j : Fin t) :
    (youngColorSlice ht μ.transpose j).1 = (youngColorSlice ht μ j.rev).2 := by
  ext q
  simp only [mem_youngColorSlice_fst_iff, mem_youngColorSlice_snd_iff,
    YoungDiagram.frobeniusTop_transpose, Fin.val_rev]
  have hj : j.val < t := j.isLt
  have hrev : t - 1 - (t - (j.val + 1)) = j.val := by omega
  rw [hrev]

/-- Transposing `μ` swaps the second component of `youngColorSlice` at color `j` with the first
component at the reflected color `j.rev`. -/
@[simp, grind =]
theorem youngColorSlice_transpose_snd {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) (j : Fin t) :
    (youngColorSlice ht μ.transpose j).2 = (youngColorSlice ht μ j.rev).1 := by
  ext q
  simp only [mem_youngColorSlice_snd_iff, mem_youngColorSlice_fst_iff,
    YoungDiagram.frobeniusBot_transpose, Fin.val_rev]
  have hj : j.val < t := j.isLt
  have hrev : t - (j.val + 1) = t - 1 - j.val := by omega
  rw [hrev]

/-! ### Worked example $\lambda = (8, 7, 7, 4, 4, 2)$ at $t = 3$ -/

/-- The Young diagram of the partition $\lambda = (8, 7, 7, 4, 4, 2)$. -/
def exampleDiagram877442 : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![8, 7, 7, 4, 4, 2] (Fin.antitone_iff_succ_le.mpr (by decide))

/-- Definitional unfolding of `exampleDiagram877442`. -/
theorem exampleDiagram877442_def :
    exampleDiagram877442 =
      YoungDiagram.ofRowLensFin ![8, 7, 7, 4, 4, 2] (Fin.antitone_iff_succ_le.mpr (by decide)) :=
  rfl

/-- The cell count of `(8, 7, 7, 4, 4, 2)` is `32`. -/
theorem exampleDiagram877442_card : exampleDiagram877442.card = 32 := by
  rw [exampleDiagram877442_def, YoungDiagram.card_ofRowLensFin]
  decide

/-- The Durfee square side length of `(8, 7, 7, 4, 4, 2)` is `4`. -/
theorem exampleDiagram877442_durfee : exampleDiagram877442.durfee = 4 := by
  have hlt : 3 < exampleDiagram877442.durfee := by
    rw [YoungDiagram.lt_durfee_iff, exampleDiagram877442_def, YoungDiagram.mem_ofRowLensFin_iff]
    exact ⟨by decide, by decide⟩
  have hnotMem : (4, 4) ∉ exampleDiagram877442 := by
    rw [exampleDiagram877442_def, YoungDiagram.mem_ofRowLensFin_iff]
    rintro ⟨h4, hlt4⟩
    have h4val : ![8, 7, 7, 4, 4, 2] ⟨4, h4⟩ = 4 := rfl
    omega
  have hnot : ¬ 4 < exampleDiagram877442.durfee := by
    rw [YoungDiagram.lt_durfee_iff]
    exact hnotMem
  omega

/-- The Frobenius top row of `(8, 7, 7, 4, 4, 2)` is `{7, 5, 4, 0}`. -/
theorem exampleDiagram877442_frobeniusTop : exampleDiagram877442.frobeniusTop = {7, 5, 4, 0} := by
  rw [YoungDiagram.frobeniusTop_def, exampleDiagram877442_durfee,
    show Finset.range 4 = {0, 1, 2, 3} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, YoungDiagram.frobeniusArm_eq_rowLen_sub,
    exampleDiagram877442_def]
  rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩,
    YoungDiagram.rowLen_ofRowLensFin _ _ ⟨1, by decide⟩,
    YoungDiagram.rowLen_ofRowLensFin _ _ ⟨2, by decide⟩,
    YoungDiagram.rowLen_ofRowLensFin _ _ ⟨3, by decide⟩]
  decide

/-- The Frobenius bottom row of `(8, 7, 7, 4, 4, 2)` is `{5, 4, 2, 1}`. -/
theorem exampleDiagram877442_frobeniusBot : exampleDiagram877442.frobeniusBot = {5, 4, 2, 1} := by
  rw [YoungDiagram.frobeniusBot_def, exampleDiagram877442_durfee,
    show Finset.range 4 = {0, 1, 2, 3} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, YoungDiagram.frobeniusLeg_eq_colLen_sub,
    exampleDiagram877442_def, YoungDiagram.colLen_ofRowLensFin]
  decide

/-- The $3$-colored Frobenius partition of `(8, 7, 7, 4, 4, 2)` and its three color slices
$\mathfrak{C}(\lambda_{(0)}) = (\{0\}, \{1, 0\})$,
$\mathfrak{C}(\lambda_{(1)}) = (\{2, 1\}, \{1, 0\})$,
$\mathfrak{C}(\lambda_{(2)}) = (\{1\}, \emptyset)$. -/
theorem exampleDiagram877442_colorSlices :
    have ht : 0 < 3 := by decide
    (kolitschMap ht exampleDiagram877442).top = {⟨2, 1⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨0, 0⟩} ∧
      (kolitschMap ht exampleDiagram877442).bot = {⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩} ∧
      youngColorSlice ht exampleDiagram877442 0 = ({0}, {1, 0}) ∧
      youngColorSlice ht exampleDiagram877442 1 = ({2, 1}, {1, 0}) ∧
      youngColorSlice ht exampleDiagram877442 2 = ({1}, ∅) := by
  intro ht
  have htop : (kolitschMap ht exampleDiagram877442).top = {⟨2, 1⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨0, 0⟩} := by
    rw [kolitschMap_top_eq, exampleDiagram877442_frobeniusTop]
    decide
  have hbot : (kolitschMap ht exampleDiagram877442).bot = {⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩} := by
    rw [kolitschMap_bot_eq, exampleDiagram877442_frobeniusBot]
    decide
  refine ⟨htop, hbot, ?_, ?_, ?_⟩
  all_goals
    rw [youngColorSlice_def, ColoredFrobeniusPartition.colorSlice_def,
      ColoredFrobeniusPartition.colorTopSlice_def, ColoredFrobeniusPartition.colorBotSlice_def,
      htop, hbot]
    decide

end Papers.arxiv_2503_03121
