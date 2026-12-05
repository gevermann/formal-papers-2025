module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Papers.arxiv_2505_11947.Defs
public import PaperLib.Data.Nat.PadovanPerrin
public import PaperLib.Data.Nat.Zeckendorf

/-!
# Trail 0-1 Sequence Families for Support Trees and All Support Networks

Bit-weight helpers, alternating and transition support-tree sequence families (`NFenceTreeSeq`,
`CrownTreeSeq`, `MFenceTreeSeq`), and `𝒜`-admissible 0-1 sequences (`FenceASeq`, `CrownASeq`)
with Fibonacci and Lucas cardinality theorems (`arXiv:2505.11947v1`).

## Main declarations

- `bitWeight`, `le_bool_fun_iff`, `bitWeight_eq_sum`, `bitWeight_mono`, `bitWeight_strictMono`
- `NFenceTreeSeq`, `CrownTreeSeq`, `MFenceTreeSeq`, `mFenceTreeSeq_iff_local`,
  `card_nFenceTreeSeq`, `card_crownTreeSeq`, `card_mFenceTreeSeq`
- `FenceASeq`, `CrownASeq`, `card_fenceASeq`, `card_crownASeq`
- `padovanSeq`, `padovanSeq_add_three`, `one_le_padovanSeq`, `perrin_eq_two_mul_padovanSeq_add`,
  `cast_padovanSeq_le_plasticNumber_pow`, `plasticNumber_pow_le_cast_padovanSeq`,
  `isTheta_padovanSeq_plasticNumber_pow`

## Source correspondence

- `takatora-counting.tex`:
  - Sec. 2.2, Eqs. `(1)`–`(2)`
  - Sec. 4.1, Eq. `(3)` &
    Thm. `\ref{thm:fibonacci.lucas}`
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function

/-! ### 1. Bit-Weight, Pointwise Order, and Combinatorial Helpers -/

/-- The Hamming weight (number of `true` entries) of a 0-1 sequence `b : Fin m → Bool`. -/
def bitWeight {m : ℕ} (b : Fin m → Bool) : ℕ := (Finset.univ.filter (fun i ↦ b i = true)).card
lemma bitWeight_def {m : ℕ} (b : Fin m → Bool) :
    bitWeight b = (Finset.univ.filter (fun i ↦ b i = true)).card := by rfl

/-- Pointwise order on `Fin m → Bool` corresponds to implication of `true` positions. -/
theorem le_bool_fun_iff {m : ℕ} {b₁ b₂ : Fin m → Bool} :
    b₁ ≤ b₂ ↔ ∀ i : Fin m, b₁ i = true → b₂ i = true :=
  ⟨fun h i hi ↦ Bool.eq_true_of_not_eq_false fun h2 ↦ absurd (h i) (by simp [hi, h2]),
    fun h i ↦ by cases h1 : b₁ i <;> [simp; exact by simp [h i h1]]⟩

/-- `bitWeight` equals the sum of indicator values `1` at `true` positions. -/
theorem bitWeight_eq_sum {m : ℕ} (b : Fin m → Bool) :
    bitWeight b = ∑ i : Fin m, if b i = true then 1 else 0 := by
  rw [bitWeight_def, Finset.card_filter]

/-- `bitWeight` is monotone with respect to the pointwise order on `Fin m → Bool`. -/
theorem bitWeight_mono {m : ℕ} {b₁ b₂ : Fin m → Bool} (h : b₁ ≤ b₂) :
    bitWeight b₁ ≤ bitWeight b₂ :=
  Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact le_bool_fun_iff.mp h i hi

/-- `bitWeight` is strictly monotone with respect to the pointwise order on `Fin m → Bool`. -/
theorem bitWeight_strictMono {m : ℕ} : StrictMono (bitWeight (m := m)) := fun b₁ b₂ hlt ↦ by
  obtain ⟨hle, hnot⟩ := lt_iff_le_not_ge.mp hlt
  rw [le_bool_fun_iff] at hnot; push Not at hnot; obtain ⟨i, hi₂, hi₁⟩ := hnot
  refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ hi₁ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact le_bool_fun_iff.mp hle j hj
  · exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi₂⟩))).2

lemma card_subtype_split {α : Type*} [Fintype α] {P P₁ P₂ : α → Prop}
    [DecidablePred P] [DecidablePred P₁] [DecidablePred P₂]
    (hiff : ∀ x, P x ↔ P₁ x ∨ P₂ x) (hdisj : ∀ x, ¬ (P₁ x ∧ P₂ x)) :
    Fintype.card {x // P x} = Fintype.card {x // P₁ x} + Fintype.card {x // P₂ x} := by
  classical
  have hu : Finset.univ.filter P = Finset.univ.filter P₁ ∪ Finset.univ.filter P₂ := by
    ext x; simp [hiff]
  simp only [Fintype.card_subtype]
  rw [hu, Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun x _ h₁ h₂ ↦ hdisj x ⟨h₁, h₂⟩)]

private lemma sum_fin_two_mul : ∀ (r : ℕ) (f : Fin (2 * r) → ℕ),
    ∑ i : Fin (2 * r), f i = ∑ k : Fin r, (f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩)
  | 0, _ => by simp
  | r + 1, f => by
    let e : Fin ((2 * r + 1) + 1) ≃ Fin (2 * (r + 1)) := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      sum_fin_two_mul r _, add_assoc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_ <;>
      exact congrArg₂ (· + ·) (congrArg f (Fin.ext (by simp [e])))
        (congrArg f (Fin.ext (by simp [e])))
lemma bitWeight_two_mul {r : ℕ} (b : Fin (2 * r) → Bool) : bitWeight b = ∑ k : Fin r,
    ((if b ⟨2 * k.1, by omega⟩ = true then 1 else 0) +
      (if b ⟨2 * k.1 + 1, by omega⟩ = true then 1 else 0)) := by
  rw [bitWeight_eq_sum, sum_fin_two_mul]
lemma bitWeight_two_mul_add_one {r : ℕ} (b : Fin (2 * r + 1) → Bool) :
    bitWeight b = (∑ k : Fin r, ((if b ⟨2 * k.1, by omega⟩ = true then 1 else 0) +
      (if b ⟨2 * k.1 + 1, by omega⟩ = true then 1 else 0))) +
      (if b ⟨2 * r, by omega⟩ = true then 1 else 0) := by
  rw [bitWeight_eq_sum, Fin.sum_univ_castSucc, sum_fin_two_mul]; rfl
lemma bitWeight_two_mul_add_two {r : ℕ} (b : Fin (2 * r + 2) → Bool) :
    bitWeight b = (if b ⟨0, by omega⟩ = true then 1 else 0) +
      (∑ k : Fin r, ((if b ⟨2 * k.1 + 1, by omega⟩ = true then 1 else 0) +
        (if b ⟨2 * k.1 + 2, by omega⟩ = true then 1 else 0))) +
      (if b ⟨2 * r + 1, by omega⟩ = true then 1 else 0) := by
  rw [bitWeight_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ, sum_fin_two_mul]; rfl
lemma pair_sum_ge_and_eq {m r : ℕ} (b : Fin m → Bool) (f g : Fin r → Fin m)
    (hor : ∀ k : Fin r, b (f k) = true ∨ b (g k) = true) :
    r ≤ ∑ k : Fin r, ((if b (f k) = true then 1 else 0) + (if b (g k) = true then 1 else 0)) ∧
      ((∑ k : Fin r, ((if b (f k) = true then 1 else 0) + (if b (g k) = true then 1 else 0))) =
        r → ∀ k : Fin r, b (f k) ≠ b (g k)) := by
  have hge : ∀ k ∈ (Finset.univ : Finset (Fin r)),
      1 ≤ (if b (f k) = true then 1 else 0) + (if b (g k) = true then 1 else 0) := fun k _ ↦ by
    rcases hor k with h | h <;> simp [h]
  refine ⟨by simpa using Finset.sum_le_sum hge, fun heq k ↦ ?_⟩
  have hk := (Finset.sum_eq_sum_iff_of_le hge).mp
    (by simpa [Finset.sum_const] using heq.symm) k (Finset.mem_univ k)
  revert hk; cases b (f k) <;> cases b (g k) <;> simp
lemma bool_ne_of_true {a b : Bool} (ha : a = true) (hne : a ≠ b) : b = false := by
  cases a <;> cases b <;> simp_all
/-- Cyclic successor index `(i + 1) mod m` on `Fin m`. -/
@[expose] def cycNext {m : ℕ} (i : Fin m) : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩
/-- Cyclic predecessor index `(i + m - 1) mod m` on `Fin m`. -/
@[expose] def cycPrev {m : ℕ} (i : Fin m) : Fin m := ⟨(i.1 + (m - 1)) % m, Nat.mod_lt _ i.pos⟩
lemma cycNext_mk_lt {m i : ℕ} (hi : i + 1 < m) :
    cycNext (⟨i, by omega⟩ : Fin m) = ⟨i + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
lemma cycNext_mk_last {m i : ℕ} (h : i + 1 = m) :
    cycNext (⟨i, by omega⟩ : Fin m) = ⟨0, by omega⟩ :=
  Fin.ext (by dsimp [cycNext]; rw [h, Nat.mod_self])
lemma cycNext_cycPrev {m : ℕ} (i : Fin m) : cycNext (cycPrev i) = i := by
  have := i.pos; ext; dsimp [cycNext, cycPrev]
  rw [Nat.mod_add_mod, show i.1 + (m - 1) + 1 = i.1 + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
lemma cycPrev_cycNext {m : ℕ} (i : Fin m) : cycPrev (cycNext i) = i := by
  have := i.pos; ext; dsimp [cycNext, cycPrev]
  rw [Nat.mod_add_mod, show i.1 + 1 + (m - 1) = i.1 + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
lemma cycNext_cycNext {m : ℕ} (i : Fin m) :
    cycNext (cycNext i) = ⟨(i.1 + 2) % m, Nat.mod_lt _ i.pos⟩ :=
  Fin.ext (by dsimp [cycNext]; rw [Nat.mod_add_mod, add_assoc])
lemma cycNext_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : cycNext i ≠ i := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp [cycNext] at hv
  by_cases hlt : i.1 + 1 < m <;> [rw [Nat.mod_eq_of_lt hlt] at hv;
    rw [show i.1 + 1 = m by omega, Nat.mod_self] at hv] <;> omega
lemma cycNext_cycNext_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycNext (cycNext i) ≠ i := fun h ↦ by
  rw [cycNext_cycNext] at h; have hv := congrArg Fin.val h; dsimp at hv
  by_cases hlt : i.1 + 2 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.1 + 2 = (i.1 + 2 - m) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hv; omega
lemma even_cycNext_iff {r : ℕ} (i : Fin (2 * r)) :
    Even (cycNext i).1 ↔ ¬ Even i.1 := by
  by_cases hlt : i.1 + 1 < 2 * r
  · rw [cycNext_mk_lt hlt]; exact Nat.even_add_one
  · dsimp [cycNext]; rw [show i.1 + 1 = 2 * r by omega, Nat.mod_self]
    simp only [Even.zero, true_iff]; intro ⟨k, hk⟩; omega
/-- Concatenation of two Boolean sequences `b : Fin n → Bool` and `t : Fin r → Bool` along
`n + r = m`. -/
def spliceBits {n r m : ℕ} (h : n + r = m) (b : Fin n → Bool) (t : Fin r → Bool)
    (i : Fin m) : Bool := if hi : i.1 < n then b ⟨i.1, hi⟩ else t ⟨i.1 - n, by omega⟩
lemma spliceBits_lt {n r m : ℕ} (h : n + r = m) (b : Fin n → Bool) (t : Fin r → Bool)
    {i : ℕ} (hi : i < n) : spliceBits h b t ⟨i, by omega⟩ = b ⟨i, hi⟩ := dite_eq_left hi
lemma spliceBits_ge {n r m : ℕ} (h : n + r = m) (b : Fin n → Bool) (t : Fin r → Bool)
    {i : ℕ} (hn : n ≤ i) (hi : i < m) :
    spliceBits h b t ⟨i, hi⟩ = t ⟨i - n, by omega⟩ := dite_eq_right (not_lt.mpr hn)
private lemma spliceBits_restrict {n r m : ℕ} (h : n + r = m) (b : Fin m → Bool)
    (t : Fin r → Bool) (ht : ∀ j : Fin r, b ⟨n + j.1, by omega⟩ = t j) :
    spliceBits h (fun i : Fin n ↦ b ⟨i.1, by omega⟩) t = b := by
  ext ⟨i, hi⟩; by_cases hlt : i < n
  · exact spliceBits_lt h _ t hlt
  · rw [spliceBits_ge h _ t (not_lt.mp hlt) hi, ← ht ⟨i - n, by omega⟩]
    exact congrArg b (Fin.ext (by dsimp; omega))
private lemma restrict_spliceBits {n r m : ℕ} (h : n + r = m) (b : Fin n → Bool)
    (t : Fin r → Bool) : (fun i : Fin n ↦ spliceBits h b t ⟨i.1, by omega⟩) = b :=
  funext fun i ↦ spliceBits_lt h b t i.2
/-- Cyclic shift equivalence on Boolean sequences `Fin m → Bool`. -/
def rotBits {m : ℕ} : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun b i := b (cycNext i)
  invFun b i := b (cycPrev i)
  left_inv _ := funext fun _ ↦ congrArg _ (cycNext_cycPrev _)
  right_inv _ := funext fun _ ↦ congrArg _ (cycPrev_cycNext _)
/-- Equivalence between prefix/suffix-fixed `P : (Fin m → Bool) → Prop` and
`Q : (Fin n → Bool) → Prop` via `spliceBits`. -/
def spliceEquiv {n r m : ℕ} (h : n + r = m) {P : (Fin m → Bool) → Prop}
    {Q : (Fin n → Bool) → Prop} (t : Fin r → Bool)
    (hto : ∀ x, P x → (∀ j : Fin r, x ⟨n + j.1, by omega⟩ = t j) ∧
      Q (fun i : Fin n ↦ x ⟨i.1, by omega⟩))
    (hinv : ∀ y, Q y → P (spliceBits h y t)) :
    {b : Fin m → Bool // P b} ≃ {b : Fin n → Bool // Q b} where
  toFun x := ⟨fun i ↦ x.1 ⟨i.1, by omega⟩, (hto x.1 x.2).2⟩
  invFun y := ⟨spliceBits h y.1 t, hinv y.1 y.2⟩
  left_inv x := Subtype.ext (spliceBits_restrict h x.1 t (hto x.1 x.2).1)
  right_inv y := Subtype.ext (restrict_spliceBits h y.1 t)

/-! ### 2. Support-Tree Sequence Families -/

/-- Alternating 0-1 sequence `b i = decide (Even i)` for an N-fence support-tree selection. -/
def NFenceTreeSeq (m : ℕ) (b : Fin m → Bool) : Prop := ∀ i : Fin m, b i = decide (Even i.1)
lemma nFenceTreeSeq_def (m : ℕ) (b : Fin m → Bool) :
    NFenceTreeSeq m b = ∀ i : Fin m, b i = decide (Even i.1) := by rfl
@[simp, grind =] theorem nFenceTreeSeq_iff {m : ℕ} {b : Fin m → Bool} :
    NFenceTreeSeq m b ↔ b = fun i : Fin m ↦ decide (Even i.1) := funext_iff.symm
/-- Decidability of `NFenceTreeSeq m`. -/
instance instDecidablePredNFenceTreeSeq (m : ℕ) : DecidablePred (NFenceTreeSeq m) := fun b ↦
  decidable_of_iff (b = fun i : Fin m ↦ decide (Even i.1)) nFenceTreeSeq_iff.symm
/-- For every `m`, there is a unique sequence satisfying `NFenceTreeSeq m`. -/
theorem card_nFenceTreeSeq (m : ℕ) : Fintype.card {b : Fin m → Bool // NFenceTreeSeq m b} = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨fun i ↦ decide (Even i.1), fun _ ↦ rfl⟩,
    fun ⟨_, hb⟩ ↦ Subtype.ext (funext hb)⟩

lemma bitWeight_evenSeq :
    ∀ m : ℕ, bitWeight (fun i : Fin m ↦ decide (Even i.1)) = (m + 1) / 2
  | 0 | 1 => by simp [bitWeight_def]
  | r + 2 => by
    have ih := bitWeight_evenSeq r
    rw [bitWeight_eq_sum] at ih ⊢; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, decide_eq_true_eq] at ih ⊢
    by_cases hr : Even r
    · simp only [hr, show ¬ Even (r + 1) by simpa [Nat.even_add_one] using hr, ↓reduceIte]; omega
    · simp only [hr, show Even (r + 1) by simpa [Nat.even_add_one] using hr, ↓reduceIte]; omega

/-- Every `NFenceTreeSeq m` sequence has Hamming weight `(m + 1) / 2`. -/
theorem NFenceTreeSeq.bitWeight_eq {m : ℕ} {b : Fin m → Bool} (hb : NFenceTreeSeq m b) :
    bitWeight b = (m + 1) / 2 := by rw [nFenceTreeSeq_iff.mp hb, bitWeight_evenSeq]

/-- The two alternating 0-1 sequences `⟨(10)^{m/2}⟩` and `⟨(01)^{m/2}⟩` on a crown. -/
@[expose] def CrownTreeSeq (m : ℕ) (b : Fin m → Bool) : Prop :=
  (∀ i : Fin m, b i = decide (Even i.1)) ∨ (∀ i : Fin m, b i = decide (Odd i.1))
lemma crownTreeSeq_def (m : ℕ) (b : Fin m → Bool) : CrownTreeSeq m b =
    ((∀ i : Fin m, b i = decide (Even i.1)) ∨ (∀ i : Fin m, b i = decide (Odd i.1))) := by rfl
theorem crownTreeSeq_iff {m : ℕ} {b : Fin m → Bool} : CrownTreeSeq m b ↔
    b = (fun i : Fin m ↦ decide (Even i.1)) ∨ b = (fun i : Fin m ↦ decide (Odd i.1)) := by
  simp [CrownTreeSeq, funext_iff]
/-- Decidability of `CrownTreeSeq m`. -/
instance instDecidablePredCrownTreeSeq (m : ℕ) : DecidablePred (CrownTreeSeq m) := fun b ↦
  decidable_of_iff (b = (fun i : Fin m ↦ decide (Even i.1)) ∨
    b = (fun i : Fin m ↦ decide (Odd i.1))) crownTreeSeq_iff.symm
/-- For `1 ≤ m`, the even-parity and odd-parity alternating sequences on `Fin m` are distinct. -/
theorem evenSeq_ne_oddSeq {m : ℕ} (hm : 1 ≤ m) :
    (fun i : Fin m ↦ decide (Even i.1)) ≠ (fun i : Fin m ↦ decide (Odd i.1)) := fun h ↦ by
  have := congrFun h ⟨0, hm⟩; simp at this
/-- For `1 ≤ m`, there are exactly `2` sequences satisfying `CrownTreeSeq m`. -/
theorem card_crownTreeSeq {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card {b : Fin m → Bool // CrownTreeSeq m b} = 2 := by
  rw [Fintype.card_subtype, show Finset.univ.filter (CrownTreeSeq m) =
    {fun i : Fin m ↦ decide (Even i.1), fun i : Fin m ↦ decide (Odd i.1)} by
      ext b; simp [crownTreeSeq_iff], Finset.card_pair (evenSeq_ne_oddSeq hm)]
/-- For even `m`, every `CrownTreeSeq m` sequence has Hamming weight `m / 2`. -/
theorem CrownTreeSeq.bitWeight_eq {m : ℕ} (hm : Even m) {b : Fin m → Bool}
    (hb : CrownTreeSeq m b) : bitWeight b = m / 2 := by
  obtain ⟨r, rfl⟩ := hm; rcases crownTreeSeq_iff.mp hb with rfl | rfl
  · rw [bitWeight_evenSeq]; omega
  · have hp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (r + r)))) (p := fun i : Fin (r + r) ↦ decide (Even i.1))
    have ho : Finset.univ.filter (fun i : Fin (r + r) ↦ decide (Odd i.1) = true) =
        Finset.univ.filter (fun i : Fin (r + r) ↦ ¬ decide (Even i.1) = true) := by
      ext i; simp [Nat.not_even_iff_odd]
    have he := bitWeight_evenSeq (r + r); rw [bitWeight_def] at he ⊢
    rw [← ho, he, Finset.card_fin] at hp; omega

/-- Support-tree 0-1 sequence `⟨1(01)^p(10)^q 1⟩` (`p + q = (m - 2) / 2`) for an M-fence of even
length `m ≥ 2`. -/
def MFenceTreeSeq (m : ℕ) (b : Fin m → Bool) : Prop :=
  Even m ∧ ∃ hm : 2 ≤ m, ∃ p : ℕ, ∃ _ : p ≤ (m - 2) / 2,
    b ⟨0, by omega⟩ = true ∧ b ⟨m - 1, by omega⟩ = true ∧
    (∀ k : ℕ, (hk : k < p) →
      b ⟨2 * k + 1, by omega⟩ = false ∧ b ⟨2 * k + 2, by omega⟩ = true) ∧
    (∀ k : ℕ, p ≤ k → (hk : k < (m - 2) / 2) →
      b ⟨2 * k + 1, by omega⟩ = true ∧ b ⟨2 * k + 2, by omega⟩ = false)
lemma mFenceTreeSeq_def (m : ℕ) (b : Fin m → Bool) :
    MFenceTreeSeq m b = (Even m ∧ ∃ hm : 2 ≤ m, ∃ p : ℕ, ∃ _ : p ≤ (m - 2) / 2,
      b ⟨0, by omega⟩ = true ∧ b ⟨m - 1, by omega⟩ = true ∧
      (∀ k : ℕ, (hk : k < p) →
        b ⟨2 * k + 1, by omega⟩ = false ∧ b ⟨2 * k + 2, by omega⟩ = true) ∧
      (∀ k : ℕ, p ≤ k → (hk : k < (m - 2) / 2) →
        b ⟨2 * k + 1, by omega⟩ = true ∧ b ⟨2 * k + 2, by omega⟩ = false)) := by rfl

/-- Explicit index-transition characterization of `MFenceTreeSeq` for even `m ≥ 2`. -/
theorem mFenceTreeSeq_iff {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m) {b : Fin m → Bool} :
    MFenceTreeSeq m b ↔ ∃ p : ℕ, ∃ _ : p ≤ (m - 2) / 2,
      b ⟨0, by omega⟩ = true ∧ b ⟨m - 1, by omega⟩ = true ∧
      (∀ k : ℕ, (hk : k < p) →
        b ⟨2 * k + 1, by omega⟩ = false ∧ b ⟨2 * k + 2, by omega⟩ = true) ∧
      (∀ k : ℕ, p ≤ k → (hk : k < (m - 2) / 2) →
        b ⟨2 * k + 1, by omega⟩ = true ∧ b ⟨2 * k + 2, by omega⟩ = false) := by
  simp [MFenceTreeSeq, hm_even, hm2]

/-- Explicit `p`-th transition sequence of `MFenceTreeSeq`. -/
def mFenceSeqOfIndex {m : ℕ} (p : Fin (m / 2)) (i : Fin m) : Bool :=
  if i.1 = 0 ∨ i.1 = m - 1 then true
  else if (i.1 - 1) % 2 = 0 then decide (p.1 ≤ (i.1 - 1) / 2) else decide ((i.1 - 1) / 2 < p.1)

/-- Pointwise evaluation formula for `mFenceSeqOfIndex`. -/
lemma mFenceSeqOfIndex_apply {m : ℕ} (p : Fin (m / 2)) (i : Fin m) :
    mFenceSeqOfIndex p i =
      if i.1 = 0 ∨ i.1 = m - 1 then true
      else if (i.1 - 1) % 2 = 0 then decide (p.1 ≤ (i.1 - 1) / 2)
      else decide ((i.1 - 1) / 2 < p.1) := by rfl

lemma mFenceTreeSeq_ofIndex {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m) (p : Fin (m / 2)) :
    MFenceTreeSeq m (mFenceSeqOfIndex p) := by
  obtain ⟨r, rfl⟩ := hm_even
  refine (mFenceTreeSeq_iff ⟨r, rfl⟩ hm2).mpr ⟨p.1, by omega, by simp [mFenceSeqOfIndex],
    by simp [mFenceSeqOfIndex], fun k hk ↦ ?_, fun k hpk hk ↦ ?_⟩ <;>
    simp [mFenceSeqOfIndex, show 2 * k + 1 ≠ r + r - 1 by omega,
      show 2 * k + 2 ≠ r + r - 1 by omega, show (2 * k + 1) / 2 = k by omega,
      not_le.mpr, not_lt.mpr, *]

/-- Local vertex-admissibility characterization of `MFenceTreeSeq` for even `m ≥ 2`. -/
theorem mFenceTreeSeq_iff_local {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m) {b : Fin m → Bool} :
    MFenceTreeSeq m b ↔
      b ⟨0, by omega⟩ = true ∧ b ⟨m - 1, by omega⟩ = true ∧
      (∀ k : ℕ, (hk : 2 * k + 1 < m) →
        b ⟨2 * k, by omega⟩ = true ∨ b ⟨2 * k + 1, hk⟩ = true) ∧
      (∀ k : ℕ, (hk : 2 * k + 2 < m) → b ⟨2 * k + 1, by omega⟩ ≠ b ⟨2 * k + 2, hk⟩) := by
  rw [mFenceTreeSeq_iff hm_even hm2]
  obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 2 := ⟨(m - 2) / 2, by obtain ⟨k, rfl⟩ := hm_even; omega⟩
  refine ⟨fun ⟨p, hp, hb0, hbm, hlt, hge⟩ ↦ ⟨hb0, hbm, fun k hk ↦ ?_, fun k hk ↦ ?_⟩, ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk0; · exact .inl hb0
    by_cases hkr : k = r
    · exact .inr ((Fin.ext (by dsimp; omega) :
        (⟨2 * k + 1, hk⟩ : Fin (2 * r + 2)) = ⟨2 * r + 2 - 1, by omega⟩) ▸ hbm)
    · by_cases hjp : k - 1 < p
      · exact .inl ((Fin.ext (by dsimp; omega) :
          (⟨2 * k, by omega⟩ : Fin (2 * r + 2)) = ⟨2 * (k - 1) + 2, by omega⟩) ▸ (hlt _ hjp).2)
      · exact .inr (hge k (by omega) (by omega)).1
  · by_cases hkp : k < p <;> [obtain ⟨h1, h2⟩ := hlt k hkp;
      obtain ⟨h1, h2⟩ := hge k (by omega) (by omega)] <;> simp [h1, h2]
  · rintro ⟨hb0, hbm, hor, hne⟩
    have pair_of : ∀ k (hk : k < r) (s : Bool), b ⟨2 * k + 1, by omega⟩ = s →
        b ⟨2 * k + 1, by omega⟩ = s ∧ b ⟨2 * k + 2, by omega⟩ = !s := fun k hk s hs ↦ by
      have hnek := hne k (by omega); refine ⟨hs, ?_⟩
      revert hs hnek; cases b ⟨2 * k + 1, by omega⟩ <;> cases b ⟨2 * k + 2, by omega⟩ <;> simp
    have hmono : ∀ j k : ℕ, (hjk : j ≤ k) → (hk : k < r) →
        b ⟨2 * j + 1, by omega⟩ = true → b ⟨2 * k + 1, by omega⟩ = true := fun j k hjk ↦ by
      induction k, hjk using Nat.le_induction with
      | base => exact fun _ h ↦ h
      | succ k _ ih =>
        intro hk h; have hb2 := (pair_of k (by omega) true (ih (by omega) h)).2
        exact (hor (k + 1) (by omega)).resolve_left (by
          rw [show (⟨2 * (k + 1), by omega⟩ : Fin (2 * r + 2)) = ⟨2 * k + 2, by omega⟩ by
            ext; dsimp; omega, hb2]; decide)
    by_cases hex : ∃ k : Fin r, b ⟨2 * k.1 + 1, by omega⟩ = true
    · classical
      let ex' : ∃ k : ℕ, ∃ _ : k < r, b ⟨2 * k + 1, by omega⟩ = true :=
        ⟨hex.choose.1, hex.choose.2, hex.choose_spec⟩
      let p := Nat.find ex'; obtain ⟨_, hp_spec⟩ := Nat.find_spec ex'
      exact ⟨p, by omega, hb0, hbm, fun k hk ↦ pair_of k (by omega) false
        (Bool.eq_false_iff.mpr fun h ↦ Nat.find_min ex' hk ⟨by omega, h⟩),
        fun k hpk hk ↦ pair_of k (by omega) true (hmono p k hpk (by omega) hp_spec)⟩
    · push Not at hex; exact ⟨r, by omega, hb0, hbm, fun k hk ↦ pair_of k (by omega) false
        (Bool.eq_false_iff.mpr (hex ⟨k, by omega⟩)), fun _ _ _ ↦ by omega⟩

/-- Decidability of `MFenceTreeSeq m`. -/
instance instDecidablePredMFenceTreeSeq (m : ℕ) : DecidablePred (MFenceTreeSeq m) := fun b ↦
  if hm : Even m ∧ 2 ≤ m then
    decidable_of_iff
      (b ⟨0, by omega⟩ = true ∧ b ⟨m - 1, by omega⟩ = true ∧
        (∀ k : Fin (m / 2), (hk : 2 * k.1 + 1 < m) →
          b ⟨2 * k.1, by omega⟩ = true ∨ b ⟨2 * k.1 + 1, hk⟩ = true) ∧
        (∀ k : Fin (m / 2), (hk : 2 * k.1 + 2 < m) →
          b ⟨2 * k.1 + 1, by omega⟩ ≠ b ⟨2 * k.1 + 2, hk⟩))
      (by
        rw [mFenceTreeSeq_iff_local hm.1 hm.2]; obtain ⟨r, hr⟩ := hm.1
        refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_ <;>
          exact ⟨fun h k hk ↦ h ⟨k, by omega⟩ hk, fun h k hk ↦ h k.1 hk⟩)
  else isFalse fun h ↦ by rw [mFenceTreeSeq_def] at h; exact hm ⟨h.1, h.2.choose⟩

/-- For even `m ≥ 2`, there are exactly `m / 2` sequences satisfying `MFenceTreeSeq m`. -/
theorem card_mFenceTreeSeq {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m) :
    Fintype.card {b : Fin m → Bool // MFenceTreeSeq m b} = m / 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 2 := ⟨(m - 2) / 2, by obtain ⟨k, rfl⟩ := hm_even; omega⟩
  let toSeq : Fin ((2 * r + 2) / 2) →
      {b : Fin (2 * r + 2) → Bool // MFenceTreeSeq (2 * r + 2) b} :=
    fun p ↦ ⟨mFenceSeqOfIndex p, mFenceTreeSeq_ofIndex ⟨r + 1, by omega⟩ hm2 p⟩
  have hodd : ∀ (p : Fin ((2 * r + 2) / 2)) {k : ℕ} (_ : k < r),
      mFenceSeqOfIndex p ⟨2 * k + 1, by omega⟩ = decide (p.1 ≤ k) := fun p k hk ↦ by
    simp [mFenceSeqOfIndex, show k ≠ r by omega]
  have hev : ∀ (p : Fin ((2 * r + 2) / 2)) {k : ℕ} (_ : k < r),
      mFenceSeqOfIndex p ⟨2 * k + 2, by omega⟩ = decide (k < p.1) := fun p k hk ↦ by
    simp [mFenceSeqOfIndex, show 2 * k + 1 ≠ 2 * r by omega, show (2 * k + 1) / 2 = k by omega]
  have hbij : Bijective toSeq := ⟨fun p₁ p₂ heq ↦ by
      by_contra hne; wlog hlt : p₁ < p₂ generalizing p₁ p₂
      · exact this p₂ p₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      have hval := congrFun (Subtype.mk.inj heq) ⟨2 * p₁.1 + 1, by omega⟩
      change mFenceSeqOfIndex p₁ _ = mFenceSeqOfIndex p₂ _ at hval
      rw [hodd p₁ (by omega), hodd p₂ (by omega)] at hval
      exact not_le.mpr hlt (of_decide_eq_true (by simpa using hval.symm)),
    fun ⟨b, hb⟩ ↦ by
      obtain ⟨p, hp, hb0, hbm, hlt, hge⟩ := (mFenceTreeSeq_iff ⟨r + 1, by omega⟩ hm2).mp hb
      refine ⟨⟨p, by omega⟩, Subtype.ext <| funext fun ⟨i, hi⟩ ↦ ?_⟩
      by_cases hi0 : i = 0; · subst hi0; simpa [toSeq, mFenceSeqOfIndex] using hb0.symm
      by_cases him : i = 2 * r + 1; · subst him; simpa [toSeq, mFenceSeqOfIndex] using hbm.symm
      set k := (i - 1) / 2; by_cases hmod : (i - 1) % 2 = 0
      · rw [show (⟨i, hi⟩ : Fin (2 * r + 2)) = ⟨2 * k + 1, by omega⟩ by ext; dsimp; omega]
        dsimp [toSeq]; rw [hodd ⟨p, by omega⟩ (by omega)]
        by_cases hkp : k < p <;> [rw [(hlt k hkp).1, decide_eq_false (not_le.mpr hkp)];
          rw [(hge k (not_lt.mp hkp) (by omega)).1, decide_eq_true (not_lt.mp hkp)]]
      · rw [show (⟨i, hi⟩ : Fin (2 * r + 2)) = ⟨2 * k + 2, by omega⟩ by ext; dsimp; omega]
        dsimp [toSeq]; rw [hev ⟨p, by omega⟩ (by omega)]
        by_cases hkp : k < p <;> [rw [(hlt k hkp).2, decide_eq_true hkp];
          rw [(hge k (not_lt.mp hkp) (by omega)).2, decide_eq_false hkp]]⟩
  simpa using (Fintype.card_of_bijective hbij).symm

/-- Every `MFenceTreeSeq m` sequence has Hamming weight `m / 2 + 1`. -/
theorem MFenceTreeSeq.bitWeight_eq {m : ℕ} {b : Fin m → Bool} (hb : MFenceTreeSeq m b) :
    bitWeight b = m / 2 + 1 := by
  have hm_even := hb.1; have hm2 := hb.2.choose
  obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 2 := ⟨(m - 2) / 2, by obtain ⟨k, rfl⟩ := hm_even; omega⟩
  obtain ⟨hb0, hbm, -, hne⟩ := (mFenceTreeSeq_iff_local hm_even hm2).mp hb
  have hp : ∀ k : Fin r, (if b ⟨2 * k.1 + 1, by omega⟩ = true then 1 else 0) +
      (if b ⟨2 * k.1 + 2, by omega⟩ = true then 1 else 0) = 1 := fun k ↦ by
    have hk := hne k.1 (by omega)
    revert hk; cases b ⟨2 * k.1 + 1, by omega⟩ <;> cases b ⟨2 * k.1 + 2, by omega⟩ <;> simp
  rw [bitWeight_two_mul_add_two, hb0, show (⟨2 * r + 1, by omega⟩ : Fin (2 * r + 2)) =
    ⟨2 * r + 2 - 1, by omega⟩ by ext; simp, hbm]
  simp only [hp, ↓reduceIte, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]; omega

/-! ### 3. All-Support-Network Sequence Families (`𝒜`, Fibonacci and Lucas Counts) -/

/-- `𝒜`-admissible 0-1 sequence on a fence of length `m`: terminal bits `true` and no `00`. -/
@[expose] def FenceASeq (m : ℕ) (b : Fin m → Bool) : Prop :=
  (∀ h : 0 < m, b ⟨0, h⟩ = true ∧ b ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = true) ∧
    ∀ i : ℕ, (hi : i + 1 < m) → b ⟨i, Nat.lt_of_succ_lt hi⟩ = true ∨ b ⟨i + 1, hi⟩ = true
lemma fenceASeq_def (m : ℕ) (b : Fin m → Bool) : FenceASeq m b =
    ((∀ h : 0 < m, b ⟨0, h⟩ = true ∧ b ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = true) ∧
      ∀ i : ℕ, (hi : i + 1 < m) →
        b ⟨i, Nat.lt_of_succ_lt hi⟩ = true ∨ b ⟨i + 1, hi⟩ = true) := by rfl
/-- Decidability of `FenceASeq m`. -/
instance instDecidablePredFenceASeq (m : ℕ) : DecidablePred (FenceASeq m) := fun b ↦
  decidable_of_iff
    ((∀ h : 0 < m, b ⟨0, h⟩ = true ∧ b ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = true) ∧
      ∀ i : Fin m, (hi : i.1 + 1 < m) → b i = true ∨ b ⟨i.1 + 1, hi⟩ = true)
    (by rw [fenceASeq_def]; exact and_congr_right fun _ ↦
      ⟨fun h i hi ↦ h ⟨i, Nat.lt_of_succ_lt hi⟩ hi, fun h i hi ↦ h i.1 hi⟩)

/-- For odd `m`, every `NFenceTreeSeq m` sequence belongs to `FenceASeq m`. -/
theorem NFenceTreeSeq.fenceASeq {m : ℕ} (hm : Odd m) {b : Fin m → Bool}
    (hb : NFenceTreeSeq m b) : FenceASeq m b := by
  obtain ⟨r, rfl⟩ := hm
  refine ⟨fun _ ↦ ⟨by rw [hb ⟨0, by omega⟩]; simp,
      by rw [show (⟨2 * r + 1 - 1, by omega⟩ : Fin (2 * r + 1)) = ⟨2 * r, by omega⟩ by ext; simp,
        hb ⟨2 * r, by omega⟩]; simp⟩, fun i hi ↦ ?_⟩
  rw [hb ⟨i, _⟩, hb ⟨i + 1, hi⟩]; rcases Nat.even_or_odd i with hev | hodd
  · exact .inl (decide_eq_true hev)
  · exact .inr (decide_eq_true (by simpa [Nat.even_add_one, Nat.not_even_iff_odd] using hodd))

/-- Every `MFenceTreeSeq m` sequence belongs to `FenceASeq m`. -/
theorem MFenceTreeSeq.fenceASeq {m : ℕ} {b : Fin m → Bool} (hb : MFenceTreeSeq m b) :
    FenceASeq m b := by
  obtain ⟨hb0, hbm, hor, hne⟩ := (mFenceTreeSeq_iff_local hb.1 hb.2.choose).mp hb
  refine ⟨fun _ ↦ ⟨hb0, hbm⟩, fun i hi ↦ ?_⟩
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simpa [two_mul] using hor k (by omega)
  · have hk := hne k (by omega)
    revert hk; cases b ⟨2 * k + 1, Nat.lt_of_succ_lt hi⟩ <;> cases b ⟨2 * k + 1 + 1, hi⟩ <;> simp

/-- `𝒜`-admissible 0-1 sequence on a crown of length `m`: no cyclic `00`. -/
@[expose] def CrownASeq (m : ℕ) (b : Fin m → Bool) : Prop :=
  ∀ i : Fin m,
    b i = true ∨ b ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩ = true
lemma crownASeq_def (m : ℕ) (b : Fin m → Bool) :
    CrownASeq m b = ∀ i : Fin m, b i = true ∨
      b ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩ = true := by rfl
/-- Decidability of `CrownASeq m`. -/
instance instDecidablePredCrownASeq (m : ℕ) : DecidablePred (CrownASeq m) := fun b ↦
  decidable_of_iff (∀ i : Fin m,
    b i = true ∨ b ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩ = true)
    (by rw [crownASeq_def])

/-- For even `m`, every `CrownTreeSeq m` sequence belongs to `CrownASeq m`. -/
theorem CrownTreeSeq.crownASeq {m : ℕ} (hm : Even m) {b : Fin m → Bool}
    (hb : CrownTreeSeq m b) : CrownASeq m b := by
  obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by obtain ⟨k, rfl⟩ := hm; omega⟩
  intro i; have hnext := even_cycNext_iff i
  change b i = true ∨ b (cycNext i) = true
  rcases hb with hev | hodd
  · rw [hev i, hev (cycNext i)]; by_cases hi : Even i.1
    exacts [.inl (decide_eq_true hi), .inr (decide_eq_true (hnext.mpr hi))]
  · rw [hodd i, hodd (cycNext i)]; by_cases hi : Odd i.1
    · exact .inl (decide_eq_true hi)
    · exact .inr (decide_eq_true (Nat.not_even_iff_odd.mp
        (mt hnext.mp (not_not.mpr (Nat.not_odd_iff_even.mp hi)))))

lemma spliceBits_fenceASeq {n r m : ℕ} (h : n + r = m) (hn : 1 ≤ n) (hr : 1 ≤ r)
    {b : Fin n → Bool} {t : Fin r → Bool} (hb : FenceASeq n b) (ht : ∀ i : Fin r, t i = true ∨
      (if hlt : i.1 + 1 < r then t ⟨i.1 + 1, hlt⟩ = true else False))
    (hl : t ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ = true) :
    FenceASeq m (spliceBits h b t) := by
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun i hi ↦ ?_⟩
  · rw [spliceBits_lt h b t (by omega)]; exact (hb.1 hn).1
  · rw [spliceBits_ge h b t (by omega) (by omega),
      show (⟨m - 1 - n, by omega⟩ : Fin r) = ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ from
        Fin.ext (by dsimp; omega)]
    exact hl
  · rcases lt_trichotomy (i + 1) n with hlt | heq | hgt
    · rw [spliceBits_lt h b t (by omega), spliceBits_lt h b t hlt]; exact hb.2 i hlt
    · rw [spliceBits_lt h b t (by omega)]; exact .inl (by
        rw [show (⟨i, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact (hb.1 hn).2)
    · rw [spliceBits_ge h b t (by omega) hi]
      by_cases hin : i < n
      · rw [spliceBits_lt h b t hin]; exact .inl (by
          rw [show (⟨i, hin⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
          exact (hb.1 hn).2)
      · rw [spliceBits_ge h b t (not_lt.mp hin) (by omega)]
        rcases ht ⟨i - n, by omega⟩ with h1 | h2
        · exact .inl h1
        · dsimp at h2; split_ifs at h2 with hlt'
          exact .inr (by
            rw [show (⟨i + 1 - n, by omega⟩ : Fin r) = ⟨i - n + 1, hlt'⟩ from
              Fin.ext (by dsimp; omega)]
            exact h2)

lemma crownASeq_rotBits {m : ℕ} {b : Fin m → Bool} :
    CrownASeq m (rotBits b) ↔ CrownASeq m b :=
  ⟨fun h i ↦ by
    have h1 := h (cycPrev i)
    change b (cycNext (cycPrev i)) = true ∨ b (cycNext (cycNext (cycPrev i))) = true at h1
    rwa [cycNext_cycPrev] at h1, fun h i ↦ h (cycNext i)⟩

/-- For `1 ≤ m`, the number of `FenceASeq m` sequences equals the Fibonacci number `Nat.fib m`. -/
theorem card_fenceASeq {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card {b : Fin m → Bool // FenceASeq m b} = Nat.fib m := by
  match m, hm with
  | 1, _ =>
    refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ true, ⟨fun _ ↦ ⟨rfl, rfl⟩, by omega⟩⟩, ?_⟩
    rintro ⟨b, hb⟩; ext ⟨i, hi⟩
    rw [show (⟨i, hi⟩ : Fin 1) = ⟨0, by omega⟩ by ext; omega]; exact (hb.1 (by omega)).1
  | 2, _ =>
    refine Fintype.card_eq_one_iff.mpr
      ⟨⟨fun _ ↦ true, ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ .inl rfl⟩⟩, ?_⟩
    rintro ⟨b, hb⟩; ext ⟨i, hi⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    exacts [(hb.1 (by omega)).1, (hb.1 (by omega)).2]
  | k + 3, _ =>
    have hsp := card_subtype_split (P := FenceASeq (k + 3))
      (P₁ := fun b ↦ FenceASeq (k + 3) b ∧ b ⟨k + 1, by omega⟩ = true)
      (P₂ := fun b ↦ FenceASeq (k + 3) b ∧ b ⟨k + 1, by omega⟩ = false)
      (fun b ↦ by cases b ⟨k + 1, by omega⟩ <;> simp) (fun b ⟨h1, h2⟩ ↦ by simp [h1.2] at h2)
    have e1 := spliceEquiv (show (k + 2) + 1 = k + 3 by omega)
      (P := fun b ↦ FenceASeq (k + 3) b ∧ b ⟨k + 1, by omega⟩ = true) (Q := FenceASeq (k + 2))
      ![true] (fun x ⟨hA, hx⟩ ↦ ⟨fun j ↦ by fin_cases j; exact (hA.1 (by omega)).2,
        ⟨fun _ ↦ ⟨(hA.1 (by omega)).1, hx⟩, fun i hi ↦ hA.2 i (by omega)⟩⟩)
      fun y hy ↦ ⟨spliceBits_fenceASeq (by omega) (by omega) le_rfl hy
        (fun i ↦ by fin_cases i; exact .inl rfl) rfl,
        by rw [spliceBits_lt (by omega) _ _ (by omega)]; exact (hy.1 (by omega)).2⟩
    have e2 := spliceEquiv (show (k + 1) + 2 = k + 3 by omega)
      (P := fun b ↦ FenceASeq (k + 3) b ∧ b ⟨k + 1, by omega⟩ = false) (Q := FenceASeq (k + 1))
      ![false, true] (fun x ⟨hA, hx⟩ ↦ ⟨fun j ↦ by
        fin_cases j <;> [exact hx; exact (hA.1 (by omega)).2],
        ⟨fun _ ↦ ⟨(hA.1 (by omega)).1, (hA.2 k (by omega)).resolve_right (by simp [hx])⟩,
          fun i hi ↦ hA.2 i (by omega)⟩⟩)
      fun z hz ↦ ⟨spliceBits_fenceASeq (by omega) (by omega) (by omega) hz
        (fun i ↦ by fin_cases i <;> [exact .inr rfl; exact .inl rfl]) rfl,
        by rw [spliceBits_ge (by omega) _ _ (by omega) (by omega)]; simp⟩
    rw [hsp, Fintype.card_congr e1, Fintype.card_congr e2, card_fenceASeq (by omega),
      card_fenceASeq (by omega), show k + 3 = (k + 1) + 2 by omega, Nat.fib_add_two (n := k + 1),
      show k + 1 + 1 = k + 2 by omega]; omega

/-- Equivalence between cyclic `CrownASeq m` sequences with `b 0 = false` and `FenceASeq (m - 1)`
sequences (`3 ≤ m`). -/
def crownASeqFalseZeroEquivFence {m : ℕ} (hm : 3 ≤ m) :
    {b : Fin m → Bool // CrownASeq m b ∧ b ⟨0, by omega⟩ = false} ≃
      {b : Fin (m - 1) → Bool // FenceASeq (m - 1) b} where
  toFun x := ⟨fun i ↦ x.1 ⟨i.1 + 1, by omega⟩, ⟨fun _ ↦ ⟨by
      have hx : x.1 ⟨0, by omega⟩ = true ∨ x.1 (cycNext ⟨0, by omega⟩) = true :=
        x.2.1 ⟨0, by omega⟩
      rw [cycNext_mk_lt (by omega), x.2.2] at hx; exact hx.resolve_left (by decide), by
      have hx : x.1 ⟨m - 1, by omega⟩ = true ∨ x.1 (cycNext ⟨m - 1, by omega⟩) = true :=
        x.2.1 ⟨m - 1, by omega⟩
      rw [cycNext_mk_last (by omega), x.2.2] at hx
      dsimp; rw [show (⟨m - 1 - 1 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]; exact hx.resolve_right (by decide)⟩, fun i hi ↦ by
      have hx : x.1 ⟨i + 1, by omega⟩ = true ∨ x.1 (cycNext ⟨i + 1, by omega⟩) = true :=
        x.2.1 ⟨i + 1, by omega⟩
      rwa [cycNext_mk_lt (by omega)] at hx⟩⟩
  invFun z := ⟨spliceBits (by omega) ![false] z.1, ⟨fun ⟨i, hi⟩ ↦ by
      change spliceBits _ ![false] z.1 ⟨i, hi⟩ = true ∨
        spliceBits _ ![false] z.1 (cycNext ⟨i, hi⟩) = true
      rcases (show i = 0 ∨ i = m - 1 ∨ (1 ≤ i ∧ i + 1 < m) by omega) with rfl | rfl | ⟨h1, hlt⟩
      · rw [cycNext_mk_lt (by omega), show (⟨0 + 1, by omega⟩ : Fin m) = ⟨1, by omega⟩ from rfl,
          spliceBits_ge (by omega) _ _ le_rfl (by omega)]
        exact .inr (by simpa using (z.2.1 (by omega)).1)
      · rw [spliceBits_ge (by omega) _ _ (by omega) hi]; exact .inl (z.2.1 (by omega)).2
      · rw [cycNext_mk_lt hlt, spliceBits_ge (by omega) _ _ h1 hi,
          spliceBits_ge (by omega) _ _ (by omega) (by omega)]
        simpa [show i - 1 + 1 = i by omega] using z.2.2 (i - 1) (by omega),
      by rw [spliceBits_lt (by omega) _ _ (by omega)]; rfl⟩⟩
  left_inv x := Subtype.ext <| funext fun ⟨i, hi⟩ ↦ by
    dsimp; by_cases hi0 : i = 0
    · subst hi0; rw [spliceBits_lt _ _ _ (by omega)]; exact x.2.2.symm
    · rw [spliceBits_ge _ _ _ (by omega) hi]; exact congrArg x.1 (Fin.ext (by dsimp; omega))
  right_inv z := Subtype.ext <| funext fun ⟨i, hi⟩ ↦ by
    dsimp; rw [spliceBits_ge _ _ _ (by omega) (by omega)]; rfl

/-- For `3 ≤ m`, the number of `CrownASeq m` sequences equals the Lucas number `Nat.lucas m`. -/
theorem card_crownASeq {m : ℕ} (hm : 3 ≤ m) :
    Fintype.card {b : Fin m → Bool // CrownASeq m b} = Nat.lucas m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsp1 := card_subtype_split (P := CrownASeq (k + 3))
    (P₁ := fun b ↦ CrownASeq (k + 3) b ∧ b ⟨0, by omega⟩ = true ∧ b ⟨k + 2, by omega⟩ = true)
    (P₂ := fun b ↦ CrownASeq (k + 3) b ∧
      (b ⟨0, by omega⟩ = false ∨ b ⟨k + 2, by omega⟩ = false))
    (fun b ↦ by cases b ⟨0, by omega⟩ <;> cases b ⟨k + 2, by omega⟩ <;> simp)
    (fun b ⟨h1, h2⟩ ↦ by
      rcases h2.2 with h | h <;> [rw [h1.2.1] at h; rw [h1.2.2] at h] <;> cases h)
  have hsp2 := card_subtype_split
    (P := fun b ↦ CrownASeq (k + 3) b ∧ (b ⟨0, by omega⟩ = false ∨ b ⟨k + 2, by omega⟩ = false))
    (P₁ := fun b ↦ CrownASeq (k + 3) b ∧ b ⟨0, by omega⟩ = false)
    (P₂ := fun b ↦ CrownASeq (k + 3) b ∧ b ⟨k + 2, by omega⟩ = false) (fun _ ↦ and_or_left)
    (fun b ⟨h1, h2⟩ ↦ by
      have hx : b ⟨k + 2, by omega⟩ = true ∨ b (cycNext ⟨k + 2, by omega⟩) = true :=
        h1.1 ⟨k + 2, by omega⟩
      rw [cycNext_mk_last (by omega), h1.2, h2.2] at hx; simp at hx)
  have e1 : {b : Fin (k + 3) → Bool //
      CrownASeq (k + 3) b ∧ b ⟨0, by omega⟩ = true ∧ b ⟨k + 2, by omega⟩ = true} ≃
      {b : Fin (k + 3) → Bool // FenceASeq (k + 3) b} :=
    { toFun := fun x ↦ ⟨x.1, ⟨fun _ ↦ x.2.2, fun i hi ↦ by
        have hx : x.1 ⟨i, by omega⟩ = true ∨ x.1 (cycNext ⟨i, by omega⟩) = true :=
          x.2.1 ⟨i, by omega⟩
        rwa [cycNext_mk_lt hi] at hx⟩⟩
      invFun := fun y ↦ ⟨y.1, ⟨fun ⟨i, hi⟩ ↦ by
        change y.1 ⟨i, hi⟩ = true ∨ y.1 (cycNext ⟨i, hi⟩) = true
        by_cases hlt : i + 1 < k + 3
        · rw [cycNext_mk_lt hlt]; exact y.2.2 i hlt
        · exact .inl ((Fin.ext (by dsimp; omega) : (⟨i, hi⟩ : Fin (k + 3)) = ⟨k + 2, by omega⟩) ▸
            (y.2.1 (by omega)).2), y.2.1 (by omega)⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have e3 : {b : Fin (k + 3) → Bool // CrownASeq (k + 3) b ∧ b ⟨k + 2, by omega⟩ = false} ≃
      {b : Fin (k + 3) → Bool // CrownASeq (k + 3) b ∧ b ⟨0, by omega⟩ = false} := by
    have hprev0 : cycPrev (⟨0, by omega⟩ : Fin (k + 3)) = ⟨k + 2, by omega⟩ := by
      ext; dsimp [cycPrev]; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    refine Equiv.subtypeEquiv rotBits.symm fun b ↦
      ⟨fun ⟨hA, hl⟩ ↦ ⟨?_, ?_⟩, fun ⟨hA, h0⟩ ↦ ⟨?_, ?_⟩⟩
    · exact crownASeq_rotBits.mp (by simpa using hA)
    · change b (cycPrev ⟨0, by omega⟩) = false; rwa [hprev0]
    · simpa using crownASeq_rotBits.mpr hA
    · change b (cycPrev ⟨0, by omega⟩) = false at h0; rwa [hprev0] at h0
  rw [hsp1, hsp2, Fintype.card_congr e1, Fintype.card_congr e3,
    Fintype.card_congr (crownASeqFalseZeroEquivFence (by omega)),
    card_fenceASeq (by omega), card_fenceASeq (by omega), show k + 3 - 1 = k + 2 by omega]
  have hL := Nat.lucas_succ_eq_fib_add_fib_add_two (k + 2)
  have hf := Nat.fib_add_two (n := k + 2)
  rw [show k + 2 + 1 = k + 3 by omega, show k + 2 + 2 = k + 4 by omega] at hL hf; omega

@[simp] theorem cycNext_apply {m : ℕ} (i : Fin m) :
    cycNext i = ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ := by rfl
@[simp] theorem cycPrev_apply {m : ℕ} (i : Fin m) :
    cycPrev i = ⟨(i.1 + (m - 1)) % m, Nat.mod_lt _ i.pos⟩ := by rfl
@[simp] theorem rotBits_apply {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    rotBits b i = b (cycNext i) := by rfl
@[simp] theorem rotBits_symm_apply {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    rotBits.symm b i = b (cycPrev i) := by rfl
@[simp] theorem crownASeqFalseZeroEquivFence_apply {m : ℕ} (hm : 3 ≤ m)
    (x : {b : Fin m → Bool // CrownASeq m b ∧ b ⟨0, by omega⟩ = false}) (i : Fin (m - 1)) :
    (crownASeqFalseZeroEquivFence hm x).1 i = x.1 ⟨i.1 + 1, by omega⟩ := by rfl
theorem crownASeqFalseZeroEquivFence_symm_apply_succ {m : ℕ} (hm : 3 ≤ m)
    (y : {b : Fin (m - 1) → Bool // FenceASeq (m - 1) b}) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < m) :
    ((crownASeqFalseZeroEquivFence hm).symm y).1 ⟨j, hj2⟩ = y.1 ⟨j - 1, by omega⟩ := by
  have happ := congrFun (congrArg Subtype.val
    ((crownASeqFalseZeroEquivFence hm).apply_symm_apply y)) ⟨j - 1, by omega⟩
  rw [crownASeqFalseZeroEquivFence_apply] at happ
  rwa [show (⟨j - 1 + 1, by omega⟩ : Fin m) = ⟨j, hj2⟩ from Fin.ext (by dsimp; omega)] at happ

/-! ### 4. Shifted `(1, 1, 1)`-Indexed Padovan Sequence (`padovanSeq`) -/

/-- The paper's shifted Padovan sequence `P_n = Nat.padovan (n + 4)` (`P_0 = 0, P_1 = P_2 = P_3 = 1,
P_4 = 2`, `P_{n + 3} = P_{n + 1} + P_n`). -/
@[expose] def padovanSeq (n : ℕ) : ℕ := Nat.padovan (n + 4)

lemma padovanSeq_def (n : ℕ) : padovanSeq n = Nat.padovan (n + 4) := rfl

/-- Base value `padovanSeq 0 = 0`. -/
@[simp, grind =] theorem padovanSeq_zero : padovanSeq 0 = 0 := Nat.padovan_four

/-- Base value `padovanSeq 1 = 1`. -/
@[simp, grind =] theorem padovanSeq_one : padovanSeq 1 = 1 := Nat.padovan_five

/-- Base value `padovanSeq 2 = 1`. -/
@[simp, grind =] theorem padovanSeq_two : padovanSeq 2 = 1 := Nat.padovan_six

/-- Value `padovanSeq 3 = 1`. -/
@[simp, grind =] theorem padovanSeq_three : padovanSeq 3 = 1 := Nat.padovan_seven

/-- Value `padovanSeq 4 = 2`. -/
@[simp, grind =] theorem padovanSeq_four : padovanSeq 4 = 2 := Nat.padovan_eight

/-- Third-order recurrence `padovanSeq (n + 3) = padovanSeq (n + 1) + padovanSeq n`. -/
@[grind =] theorem padovanSeq_add_three (n : ℕ) :
    padovanSeq (n + 3) = padovanSeq (n + 1) + padovanSeq n := by
  simp only [padovanSeq_def]
  rw [show n + 3 + 4 = (n + 4) + 3 by omega, show n + 1 + 4 = (n + 4) + 1 by omega,
    Nat.padovan_add_three]

/-- Positivity `1 ≤ padovanSeq n` for all `1 ≤ n`. -/
theorem one_le_padovanSeq {n : ℕ} (hn : 1 ≤ n) : 1 ≤ padovanSeq n :=
  Nat.padovan_pos_of_five_le (by omega)

/-- Bridge identity `Nat.perrin m = 2 * padovanSeq (m - 1) + padovanSeq (m - 4)` for `5 ≤ m`. -/
theorem perrin_eq_two_mul_padovanSeq_add {m : ℕ} (hm : 5 ≤ m) :
    Nat.perrin m = 2 * padovanSeq (m - 1) + padovanSeq (m - 4) := by
  rw [padovanSeq_def, padovanSeq_def, show m - 1 + 4 = m + 3 by omega,
    show m - 4 + 4 = m by omega]
  exact Nat.perrin_eq_two_mul_padovan_add_three_add m

/-- Exponential upper bound `(padovanSeq n : ℝ) ≤ Real.plasticNumber ^ (n - 1)` for `1 ≤ n`. -/
theorem cast_padovanSeq_le_plasticNumber_pow {n : ℕ} (hn : 1 ≤ n) :
    (padovanSeq n : ℝ) ≤ Real.plasticNumber ^ (n - 1) :=
  Nat.cast_padovan_add_four_le_plasticNumber_pow hn

/-- Exponential lower bound
`Real.plasticNumber ^ n * Real.plasticNumber⁻¹ ^ 4 ≤ (padovanSeq n : ℝ)` for `1 ≤ n`. -/
theorem plasticNumber_pow_le_cast_padovanSeq {n : ℕ} (hn : 1 ≤ n) :
    Real.plasticNumber ^ n * Real.plasticNumber⁻¹ ^ 4 ≤ (padovanSeq n : ℝ) :=
  Nat.plasticNumber_pow_le_cast_padovan_add_four hn

/-- Asymptotic growth equivalence
`(fun n ↦ (padovanSeq n : ℝ)) =Θ[Filter.atTop] (fun n ↦ Real.plasticNumber ^ n)`. -/
theorem isTheta_padovanSeq_plasticNumber_pow :
    (fun n : ℕ ↦ (padovanSeq n : ℝ)) =Θ[Filter.atTop] (fun n ↦ Real.plasticNumber ^ n) :=
  Nat.isTheta_padovan_add_four_plasticNumber_pow

end Papers.arxiv_2505_11947
