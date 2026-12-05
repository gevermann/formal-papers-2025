module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhu Sudan, "Algebra in Algorithmic Coding
   Theory", arXiv:2512.06478 (v1), https://arxiv.org/abs/2512.06478. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

/-!
# Core Definitions for Algorithmic Coding Theory

This module provides the shared definitions and basic APIs for Madhu Sudan,
*Algebra in Algorithmic Coding Theory* (`arXiv:2512.06478v1`): normalized Hamming distance,
`p`-bounded adversarial channels, `(p, L)`-list decoders, `(R, p, q, L)`-coding schemes,
normalized minimum distance via `Set.hammingMinDist`, code rate, polynomial list-size growth,
and linear interpolation polynomials for Folded Reed–Solomon list decoding.

## Main declarations

* `Papers.«arxiv-2512.06478».normHammingDist`: normalized Hamming distance `\delta(x, y)`.
* `Papers.«arxiv-2512.06478».IsBoundedChannel`: `p`-bounded adversarial channel predicate.
* `Papers.«arxiv-2512.06478».IsListDecoder`, `Papers.«arxiv-2512.06478».IsErrorCorrectionScheme`:
  `(p, L)`-list decoders and unique-decoding (`L = 1`) schemes.
* `Papers.«arxiv-2512.06478».CodingScheme`, `Papers.«arxiv-2512.06478».HasCodingScheme`,
  `Papers.«arxiv-2512.06478».nonempty_codingScheme_iff`: `(R, p, q, L)`-coding schemes of
  blocklength `n` (Definition 1.1).
* `Papers.«arxiv-2512.06478».codeNormMinDist`, `Papers.«arxiv-2512.06478».codeRate`: normalized
  minimum distance (built on `Set.hammingMinDist`) and rate `R(C) = (\log_q |C|) / n`.
* `Papers.«arxiv-2512.06478».IsPolyBounded`: polynomial growth predicate on `ℕ → ℕ`.
* `Papers.«arxiv-2512.06478».FRSInterpPoly`: linear interpolation polynomial
  `Q(X, Y_1, \ldots, Y_s) = A_0(X) + \sum_{i=1}^s A_i(X) Y_i` for overlapping FRS decoding.

## Source correspondence

* `arxiv-v2.tex`:
  Section 1 (lines 389–424, Definition 1.1),
  Section 6 (lines 645–654, Overlapping FRS List-Decoding Algorithm Step 1).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_06478

/-! ### Section 1: Normalized Hamming Distance, Channels, List Decoders, and Coding Schemes -/

section CoreCodingDefs

variable {ι A M : Type*} [Fintype ι] [DecidableEq A]

/-- The **normalized Hamming distance**
`\delta(x, y) = \frac{1}{|ι|} |\{i \in ι \mid x_i \ne y_i\}|` between two words `x, y : ι → A`. -/
def normHammingDist (x y : ι → A) : ℝ := (hammingDist x y : ℝ) / (Fintype.card ι : ℝ)

/-- Defining formula for `normHammingDist`. -/
theorem normHammingDist_def (x y : ι → A) :
    normHammingDist x y = (hammingDist x y : ℝ) / (Fintype.card ι : ℝ) := (rfl)

/-- The normalized Hamming distance from any word to itself vanishes. -/
@[simp, grind =]
theorem normHammingDist_self (x : ι → A) : normHammingDist x x = 0 := by simp [normHammingDist]

/-- Normalized Hamming distance is symmetric. -/
theorem normHammingDist_comm (x y : ι → A) : normHammingDist x y = normHammingDist y x := by
  simp [normHammingDist, hammingDist_comm]

/-- Normalized Hamming distance is nonnegative. -/
theorem normHammingDist_nonneg (x y : ι → A) : 0 ≤ normHammingDist x y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Normalized Hamming distance never exceeds `1`. -/
theorem normHammingDist_le_one (x y : ι → A) : normHammingDist x y ≤ 1 := by
  rw [normHammingDist]
  by_cases h0 : Fintype.card ι = 0
  · simp [h0]
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr hammingDist_le_card_fintype) (Nat.cast_nonneg _)

/-- Normalized Hamming distance satisfies the triangle inequality. -/
theorem normHammingDist_triangle (x y z : ι → A) :
    normHammingDist x z ≤ normHammingDist x y + normHammingDist y z := by
  rw [normHammingDist, normHammingDist, normHammingDist, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hammingDist_triangle x y z)
    (Nat.cast_nonneg _)

/-- On a nonempty index set `ι`, two words have normalized Hamming distance `0` if and only if they
are equal. -/
theorem normHammingDist_eq_zero_iff [Nonempty ι] (x y : ι → A) :
    normHammingDist x y = 0 ↔ x = y := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [normHammingDist, div_eq_zero_iff, or_iff_left hcard, Nat.cast_eq_zero, hammingDist_eq_zero]

/-- Reindexing coordinates by `eι : ι₁ ≃ ι₂` and relabeling alphabet symbols by `eA : A₁ ≃ A₂`
preserves `hammingDist`. -/
theorem hammingDist_comp_equiv {ι₁ ι₂ A₁ A₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq A₁] [DecidableEq A₂] (eι : ι₁ ≃ ι₂) (eA : A₁ ≃ A₂) (x y : ι₂ → A₁) :
    hammingDist (fun i ↦ eA (x (eι i))) (fun i ↦ eA (y (eι i))) = hammingDist x y := by
  simp only [hammingDist, ne_eq, eA.injective.eq_iff, ← Finset.card_map eι.toEmbedding]
  congr 1; ext j; simp [Equiv.toEmbedding]

/-- Reindexing coordinates by `eι : ι₁ ≃ ι₂` and relabeling alphabet symbols by `eA : A₁ ≃ A₂`
preserves normalized Hamming distance. -/
theorem normHammingDist_comp_equiv {ι₁ ι₂ A₁ A₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq A₁] [DecidableEq A₂] (eι : ι₁ ≃ ι₂) (eA : A₁ ≃ A₂) (x y : ι₂ → A₁) :
    normHammingDist (fun i ↦ eA (x (eι i))) (fun i ↦ eA (y (eι i))) = normHammingDist x y := by
  simp only [normHammingDist, hammingDist_comp_equiv eι eA x y, Fintype.card_congr eι]

/-- A channel `ch : (ι → A) → (ι → A)` is **`p`-bounded** if `\delta(x, ch(x)) \le p` for all
`x`. -/
def IsBoundedChannel (p : ℝ) (ch : (ι → A) → (ι → A)) : Prop :=
  ∀ x : ι → A, normHammingDist x (ch x) ≤ p

/-- Defining formula for `IsBoundedChannel`. -/
theorem isBoundedChannel_def (p : ℝ) (ch : (ι → A) → (ι → A)) :
    IsBoundedChannel p ch = (∀ x : ι → A, normHammingDist x (ch x) ≤ p) := (rfl)

/-- Pointwise characterization of a `p`-bounded channel. -/
@[simp, grind =]
theorem isBoundedChannel_iff {p : ℝ} {ch : (ι → A) → (ι → A)} :
    IsBoundedChannel p ch ↔ ∀ x : ι → A, normHammingDist x (ch x) ≤ p := Iff.rfl

/-- For any `0 ≤ p`, the noiseless identity channel is `p`-bounded. -/
theorem isBoundedChannel_id {p : ℝ} (hp : 0 ≤ p) :
    IsBoundedChannel p (id : (ι → A) → (ι → A)) := fun x ↦ by simpa using hp

/-- Monotonicity of `IsBoundedChannel` in the error-fraction parameter `p`. -/
theorem IsBoundedChannel.mono {p₁ p₂ : ℝ} {ch : (ι → A) → (ι → A)}
    (h : IsBoundedChannel p₁ ch) (hp : p₁ ≤ p₂) : IsBoundedChannel p₂ ch :=
  fun x ↦ (h x).trans hp

/-- An encoder `E : M → (ι → A)` and list decoder `D : (ι → A) → (Fin L → M)` form a
**`(p, L)`-list decoder** if `m ∈ Set.range (D (ch (E m)))` for every `m` and `p`-bounded `ch`. -/
def IsListDecoder (p : ℝ) {L : ℕ} (E : M → (ι → A)) (D : (ι → A) → (Fin L → M)) : Prop :=
  ∀ (m : M) (ch : (ι → A) → (ι → A)), IsBoundedChannel p ch → m ∈ Set.range (D (ch (E m)))

/-- Defining formula for `IsListDecoder`. -/
theorem isListDecoder_def (p : ℝ) {L : ℕ} (E : M → (ι → A)) (D : (ι → A) → (Fin L → M)) :
    IsListDecoder p E D = (∀ (m : M) (ch : (ι → A) → (ι → A)),
      IsBoundedChannel p ch → m ∈ Set.range (D (ch (E m)))) := (rfl)

/-- Pointwise Hamming-ball characterization of `(p, L)`-list decoding: `(E, D)` is a `(p, L)`-list
decoder if and only if `m ∈ Set.range (D y)` whenever `normHammingDist (E m) y ≤ p`. -/
theorem isListDecoder_iff_forall_normHammingDist_le {p : ℝ} {L : ℕ}
    (E : M → (ι → A)) (D : (ι → A) → (Fin L → M)) :
    IsListDecoder p E D ↔
      ∀ (m : M) (y : ι → A), normHammingDist (E m) y ≤ p → m ∈ Set.range (D y) := by
  constructor
  · intro h m y hmy
    classical
    have hp : 0 ≤ p := (normHammingDist_nonneg (E m) y).trans hmy
    let ch : (ι → A) → (ι → A) := fun x ↦ if x = E m then y else x
    have hch : IsBoundedChannel p ch := fun x ↦ by
      dsimp only [ch]; split_ifs with hx <;> [rwa [hx]; simpa using hp]
    simpa [ch] using h m ch hch
  · exact fun h m ch hch ↦ h m (ch (E m)) (hch (E m))

/-- Monotonicity of `IsListDecoder` under decreasing the error fraction `p`. -/
theorem IsListDecoder.anti_left {p₁ p₂ : ℝ} {L : ℕ}
    {E : M → (ι → A)} {D : (ι → A) → (Fin L → M)}
    (h : IsListDecoder p₂ E D) (hp : p₁ ≤ p₂) : IsListDecoder p₁ E D :=
  fun m ch hch ↦ h m ch (hch.mono hp)

/-- A **`p`-error-correction scheme** is a `(p, 1)`-list decoder (`L = 1`). -/
def IsErrorCorrectionScheme (p : ℝ) (E : M → (ι → A)) (D : (ι → A) → (Fin 1 → M)) : Prop :=
  IsListDecoder p E D

/-- Defining equation for `IsErrorCorrectionScheme`. -/
theorem isErrorCorrectionScheme_def (p : ℝ) (E : M → (ι → A)) (D : (ι → A) → (Fin 1 → M)) :
    IsErrorCorrectionScheme p E D = IsListDecoder p E D := (rfl)

/-- Any unique-decoding scheme (`L = 1`) for `0 ≤ p` has an injective encoding map `E`. -/
theorem IsListDecoder.injective_of_nonneg {p : ℝ} (hp : 0 ≤ p)
    {E : M → (ι → A)} {D : (ι → A) → (Fin 1 → M)} (h : IsListDecoder p E D) :
    Function.Injective E := by
  intro m₁ m₂ hm
  obtain ⟨i₁, hi₁⟩ := h m₁ id (isBoundedChannel_id hp)
  obtain ⟨i₂, hi₂⟩ := h m₂ id (isBoundedChannel_id hp)
  dsimp only [id] at hi₁ hi₂
  rw [← hm, Subsingleton.elim i₂ i₁] at hi₂
  exact hi₁.symm.trans hi₂

/-- An **`(R, p, q, L)`-coding scheme of blocklength `n`** consists of a positive message length
`k ≥ R n`, an encoder `E : (Fin k → Fin q) → (Fin n → Fin q)`, and a list decoder
`D : (Fin n → Fin q) → (Fin L → (Fin k → Fin q))` forming a `(p, L)`-list decoder. -/
structure CodingScheme (R p : ℝ) (q n L : ℕ) : Type where
  /-- Message length `k` over the alphabet of size `q`. -/
  k : ℕ
  /-- Positivity of the message length `k`. -/
  hk_pos : 0 < k
  /-- Rate lower bound `k ≥ R n`. -/
  hR : R * (n : ℝ) ≤ (k : ℝ)
  /-- Encoding function `E : \Sigma^k \to \Sigma^n`. -/
  E : (Fin k → Fin q) → (Fin n → Fin q)
  /-- List-decoding function `D : \Sigma^n \to (\Sigma^k)^L`. -/
  D : (Fin n → Fin q) → (Fin L → (Fin k → Fin q))
  /-- `(E, D)` corrects any `p`-bounded channel with list size `L`. -/
  isListDecoder : IsListDecoder p E D

/-- Existence proposition for an `(R, p, q, L)`-coding scheme of blocklength `n`. -/
def HasCodingScheme (R p : ℝ) (q n L : ℕ) : Prop := Nonempty (CodingScheme R p q n L)

/-- Defining equation for `HasCodingScheme`. -/
theorem hasCodingScheme_def (R p : ℝ) (q n L : ℕ) :
    HasCodingScheme R p q n L = Nonempty (CodingScheme R p q n L) := (rfl)

/-- Alphabet-transport equivalence for `(R, p, q, L)`-coding schemes over any finite alphabet `A`
with `Fintype.card A = q`. -/
theorem nonempty_codingScheme_iff [Fintype A] {R p : ℝ} {q n L : ℕ} (hA : Fintype.card A = q) :
    HasCodingScheme R p q n L ↔
      ∃ (k : ℕ), 0 < k ∧ R * (n : ℝ) ≤ (k : ℝ) ∧
        ∃ (E : (Fin k → A) → (Fin n → A)) (D : (Fin n → A) → (Fin L → (Fin k → A))),
          IsListDecoder p E D := by
  let e : A ≃ Fin q := Fintype.equivFinOfCardEq hA
  constructor
  · rintro ⟨s⟩
    let E' : (Fin s.k → A) → (Fin n → A) := fun m i ↦ e.symm (s.E (fun j ↦ e (m j)) i)
    let D' : (Fin n → A) → (Fin L → (Fin s.k → A)) :=
      fun y l j ↦ e.symm (s.D (fun i ↦ e (y i)) l j)
    refine ⟨s.k, s.hk_pos, s.hR, E', D', (isListDecoder_iff_forall_normHammingDist_le E' D').mpr ?_⟩
    intro m y hmy
    have heq := normHammingDist_comp_equiv (Equiv.refl (Fin n)) e (E' m) y
    dsimp only [E', Equiv.refl_apply] at heq; simp only [Equiv.apply_symm_apply] at heq
    obtain ⟨l, hl⟩ := (isListDecoder_iff_forall_normHammingDist_le s.E s.D).mp s.isListDecoder
      (fun j ↦ e (m j)) (fun i ↦ e (y i)) (heq.symm ▸ hmy)
    refine ⟨l, funext fun j ↦ ?_⟩; dsimp only [D']; rw [congrFun hl j, Equiv.symm_apply_apply]
  · rintro ⟨k, hk_pos, hR, E', D', hED'⟩
    let E : (Fin k → Fin q) → (Fin n → Fin q) := fun m i ↦ e (E' (fun j ↦ e.symm (m j)) i)
    let D : (Fin n → Fin q) → (Fin L → (Fin k → Fin q)) :=
      fun y l j ↦ e (D' (fun i ↦ e.symm (y i)) l j)
    refine ⟨⟨k, hk_pos, hR, E, D, (isListDecoder_iff_forall_normHammingDist_le E D).mpr ?_⟩⟩
    intro m y hmy
    have heq := normHammingDist_comp_equiv (Equiv.refl (Fin n)) e.symm (E m) y
    dsimp only [E, Equiv.refl_apply] at heq; simp only [Equiv.symm_apply_apply] at heq
    obtain ⟨l, hl⟩ := (isListDecoder_iff_forall_normHammingDist_le E' D').mp hED'
      (fun j ↦ e.symm (m j)) (fun i ↦ e.symm (y i)) (heq.symm ▸ hmy)
    refine ⟨l, funext fun j ↦ ?_⟩; dsimp only [D]; rw [congrFun hl j, Equiv.apply_symm_apply]

/-- The **normalized minimum distance** `\delta(C) = \min_{x \ne y \in C} \delta(x, y)` of a finite
code `C : Finset (ι → A)`, defined directly in terms of the canonical `Set.hammingMinDist`. -/
def codeNormMinDist (C : Finset (ι → A)) : ℝ :=
  ((C : Set (ι → A)).hammingMinDist : ℝ) / (Fintype.card ι : ℝ)

/-- Defining formula for `codeNormMinDist`. -/
theorem codeNormMinDist_def (C : Finset (ι → A)) :
    codeNormMinDist C = ((C : Set (ι → A)).hammingMinDist : ℝ) / (Fintype.card ι : ℝ) := (rfl)

/-- For any two distinct codewords `x, y ∈ C`, `codeNormMinDist C ≤ normHammingDist x y`. -/
theorem codeNormMinDist_le_normHammingDist {C : Finset (ι → A)} {x y : ι → A}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : codeNormMinDist C ≤ normHammingDist x y := by
  rw [codeNormMinDist, normHammingDist]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Set.hammingMinDist_le (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy)
    (Nat.cast_nonneg _)

/-- Every finite code `C` with `1 < C.card` contains two distinct codewords attaining
`codeNormMinDist C`. -/
theorem exists_ne_normHammingDist_eq_codeNormMinDist {C : Finset (ι → A)} (hC : 1 < C.card) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ normHammingDist x y = codeNormMinDist C := by
  have hnt : (C : Set (ι → A)).Nontrivial := Finset.one_lt_card_iff_nontrivial.mp hC
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
  exact ⟨x, Finset.mem_coe.mp hx, y, Finset.mem_coe.mp hy, hxy,
    by simp [normHammingDist, codeNormMinDist, hdist]⟩

/-- The **rate** `R(C) = \frac{\log_q |C|}{|ι|}` of a finite code `C : Finset (ι → A)`. -/
def codeRate [Fintype A] (C : Finset (ι → A)) : ℝ :=
  Real.logb (Fintype.card A : ℝ) (C.card : ℝ) / (Fintype.card ι : ℝ)

omit [DecidableEq A] in
/-- Defining formula for `codeRate`. -/
theorem codeRate_def [Fintype A] (C : Finset (ι → A)) :
    codeRate C = Real.logb (Fintype.card A : ℝ) (C.card : ℝ) / (Fintype.card ι : ℝ) := (rfl)

/-- The image of an injective encoder `E : (Fin k → A) → (ι → A)` (`1 < Fintype.card A`) has rate
`R(C) = k / |ι|`. -/
theorem codeRate_image_of_injective [Fintype A] {k : ℕ}
    {E : (Fin k → A) → (ι → A)} (hE : Function.Injective E) (hA : 1 < Fintype.card A) :
    codeRate (Finset.univ.image E) = (k : ℝ) / (Fintype.card ι : ℝ) := by
  have hcard : (Finset.univ.image E).card = (Fintype.card A) ^ k := by
    rw [Finset.card_image_of_injective _ hE, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hq1 : (1 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast hA
  have hlog_self : Real.logb (Fintype.card A : ℝ) (Fintype.card A : ℝ) = 1 := by
    rw [Real.logb, div_self (Real.log_pos hq1).ne']
  rw [codeRate, hcard, Nat.cast_pow, Real.logb_pow, hlog_self, mul_one]

/-- A function `f : ℕ → ℕ` is **polynomially bounded** if `f n ≤ C * (n + 1) ^ d` for all `n`. -/
def IsPolyBounded (f : ℕ → ℕ) : Prop := ∃ C d : ℕ, ∀ n : ℕ, f n ≤ C * (n + 1) ^ d

/-- Defining equation for `IsPolyBounded`. -/
theorem isPolyBounded_def (f : ℕ → ℕ) :
    IsPolyBounded f = (∃ C d : ℕ, ∀ n : ℕ, f n ≤ C * (n + 1) ^ d) := (rfl)

/-- Every constant function `fun _ ↦ c` is polynomially bounded. -/
theorem isPolyBounded_const (c : ℕ) : IsPolyBounded (fun _ : ℕ ↦ c) := ⟨c, 0, fun _ ↦ by simp⟩

/-- The identity function `fun n ↦ n` is polynomially bounded. -/
theorem isPolyBounded_id : IsPolyBounded (fun n : ℕ ↦ n) := ⟨1, 1, fun n ↦ by simp⟩

end CoreCodingDefs

/-! ### Section 2: Folded Reed–Solomon Linear Interpolation Polynomials -/

/-- A **linear interpolation polynomial**
`Q(X, Y_1, \ldots, Y_s) = A_0(X) + \sum_{i=0}^{s-1} A_{i+1}(X) Y_{i+1}` for the overlapping Folded
Reed–Solomon list-decoding algorithm. -/
@[ext]
structure FRSInterpPoly (F : Type*) [Semiring F] (s : ℕ) where
  /-- The degree-bounded inhomogeneous polynomial term `A_0(X)`. -/
  a0 : Polynomial F
  /-- The `s` coefficient polynomials `A_1(X), \ldots, A_s(X)` of `Y_1, \ldots, Y_s`. -/
  ai : Fin s → Polynomial F

instance instZeroFRSInterpPoly {F : Type*} [Semiring F] {s : ℕ} : Zero (FRSInterpPoly F s) where
  zero := ⟨0, 0⟩

/-- The `a0` field of `0 : FRSInterpPoly F s` is `0`. -/
@[simp]
theorem FRSInterpPoly.zero_a0 {F : Type*} [Semiring F] {s : ℕ} :
    (0 : FRSInterpPoly F s).a0 = 0 := (rfl)

/-- The `ai` field of `0 : FRSInterpPoly F s` is `0`. -/
@[simp]
theorem FRSInterpPoly.zero_ai {F : Type*} [Semiring F] {s : ℕ} :
    (0 : FRSInterpPoly F s).ai = 0 := (rfl)

/-- `Q : FRSInterpPoly F s` is nonzero if and only if `Q.a0 ≠ 0` or `Q.ai i ≠ 0` for some `i`. -/
theorem FRSInterpPoly.ne_zero_iff {F : Type*} [Semiring F] {s : ℕ} {Q : FRSInterpPoly F s} :
    Q ≠ 0 ↔ Q.a0 ≠ 0 ∨ ∃ i : Fin s, Q.ai i ≠ 0 := by
  rw [ne_eq, FRSInterpPoly.ext_iff, funext_iff, not_and_or, not_forall]; rfl

end Papers.arxiv_2512_06478
