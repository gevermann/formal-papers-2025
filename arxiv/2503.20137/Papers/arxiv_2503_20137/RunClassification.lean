module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongxing Qiu, Weijun Fang, "New
   constructions of MDS symbol-pair codes via simple-root cyclic codes", arXiv:2503.20137 (v1),
   https://arxiv.org/abs/2503.20137v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_20137/README.md.
-/

public import PaperLib.InformationTheory.Coding.BSymbolSingleton

/-!
# Canonical Block-Form Run Decompositions and Symbol-Pair Weight Classifications

This module formalizes the canonical cyclic-shift block-form word predicates and symbol-pair
weight classification theorems used in Section 3 of Rongxing Qiu and Weijun Fang, *"New
constructions of MDS symbol-pair codes via simple-root cyclic codes"* (`arXiv:2503.20137v1`):

1. **Canonical block-form word predicates (`IsOneRunForm`, `IsTwoRunForm`, `IsThreeRunForm`)**:
   predicates characterizing words of the shapes $(\star^a, \mathbf{0}_{n-a})$,
   $(\star^a, \mathbf{0}_r, \star^b, \mathbf{0}_{n-a-r-b})$, and
   $(\star^a, \mathbf{0}_r, \star^b, \mathbf{0}_s, \star^d, \mathbf{0}_{n-a-r-b-s-d})$, together
   with their `@[simp]` characterization lemmas, Hamming weight formulas, scalar-multiplication
   invariance, polynomial degree exclusion (`not_isOneRunForm_of_mem_cyclicCodeOfGenPoly`), and
   `Polynomial.aeval` block-sum expansions (`IsTwoRunForm.aeval_codewordToPoly`,
   `IsThreeRunForm.aeval_codewordToPoly`).
2. **Cyclic-shift canonical block-form decompositions**:
   characterizations of words over an arbitrary semiring with `1`, `2`, or `3` cyclic
   zero-to-nonzero transitions up to powers of `TauCeti.cyclicShiftEquiv R n`
   (`exists_cyclicShift_isOneRunForm`, `exists_cyclicShift_isTwoRunForm`, and
   `exists_cyclicShift_isThreeRunForm_of_hammingNorm_eq_four`).
3. **Symbol-pair weight `6`, `7`, and `8` shift classifications**:
   ready-to-use case splits classifying all words of symbol-pair weight `6` (`4 ≤ hammingNorm c`,
   `6 < n`), `7` (`7 < n`), and `8` (`6 ≤ hammingNorm c`, `8 < n`) up to cyclic shift
   (`pairWeight_eq_six_shift_cases`, `pairWeight_eq_seven_shift_cases`,
   `pairWeight_eq_eight_shift_cases`).

## Main declarations

* `Papers.arxiv_2503_20137.IsOneRunForm`, `Papers.arxiv_2503_20137.isOneRunForm_def`,
  `Papers.arxiv_2503_20137.isOneRunForm_iff`,
  `Papers.arxiv_2503_20137.IsOneRunForm.hammingNorm_eq`,
  `Papers.arxiv_2503_20137.IsOneRunForm.natDegree_codewordToPoly`,
  `Papers.arxiv_2503_20137.not_isOneRunForm_of_mem_cyclicCodeOfGenPoly`.
* `Papers.arxiv_2503_20137.IsTwoRunForm`, `Papers.arxiv_2503_20137.isTwoRunForm_def`,
  `Papers.arxiv_2503_20137.isTwoRunForm_iff`,
  `Papers.arxiv_2503_20137.IsTwoRunForm.hammingNorm_eq`,
  `Papers.arxiv_2503_20137.IsTwoRunForm.smul_unit`,
  `Papers.arxiv_2503_20137.IsTwoRunForm.smul_of_ne_zero`,
  `Papers.arxiv_2503_20137.IsTwoRunForm.aeval_codewordToPoly`.
* `Papers.arxiv_2503_20137.IsThreeRunForm`, `Papers.arxiv_2503_20137.isThreeRunForm_def`,
  `Papers.arxiv_2503_20137.isThreeRunForm_iff`,
  `Papers.arxiv_2503_20137.IsThreeRunForm.hammingNorm_eq`,
  `Papers.arxiv_2503_20137.IsThreeRunForm.smul_unit`,
  `Papers.arxiv_2503_20137.IsThreeRunForm.smul_of_ne_zero`,
  `Papers.arxiv_2503_20137.IsThreeRunForm.aeval_codewordToPoly`.
* `Papers.arxiv_2503_20137.exists_cyclicShift_isOneRunForm`,
  `Papers.arxiv_2503_20137.exists_cyclicShift_isTwoRunForm`,
  `Papers.arxiv_2503_20137.exists_cyclicShift_isThreeRunForm_of_hammingNorm_eq_four`.
* `Papers.arxiv_2503_20137.pairWeight_eq_six_shift_cases`,
  `Papers.arxiv_2503_20137.pairWeight_eq_seven_shift_cases`,
  `Papers.arxiv_2503_20137.pairWeight_eq_eight_shift_cases`.

## Source correspondence

* `MDS_symbol-pair_codes.tex` (`arXiv:2503.20137v1`, Section 3):
  * Line `388`: block-form notation $(\star, \dots, \mathbf{0}_t)$ (`IsOneRunForm`,
    `IsTwoRunForm`, `IsThreeRunForm`).
  * Lines `499–504`: pair-weight `6` cyclic-shift
    reduction and 1-run degree exclusion (`pairWeight_eq_six_shift_cases`,
    `not_isOneRunForm_of_mem_cyclicCodeOfGenPoly`).
  * Lines `537–541`, `699–704`: pair-weight `7` cyclic-shift reduction
    (`pairWeight_eq_seven_shift_cases`).
  * Lines `1300–1306`: pair-weight `8` cyclic-shift reduction
    (`pairWeight_eq_eight_shift_cases`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_20137

open Finset Polynomial

/-! ### 1. Block-form word predicates, Hamming weights, and polynomial expansions -/

private def shiftEmb (m len n : ℕ) (h : m + len ≤ n) : Fin len ↪ Fin n where
  toFun j := ⟨m + j.1, by omega⟩
  inj' _ _ hj := Fin.ext (by have := congrArg Fin.val hj; dsimp only at this; omega)

private lemma shiftEmb_val (m len n : ℕ) (h : m + len ≤ n) (j : Fin len) :
    ((shiftEmb m len n h) j : ℕ) = m + j.1 := rfl

private lemma units_smul_ne_zero {R : Type*} [Semiring R] (u : Rˣ) (x : R) :
    u • x ≠ 0 ↔ x ≠ 0 := by
  rw [Units.smul_def, smul_eq_mul]
  refine ⟨fun h hx ↦ h (by rw [hx, mul_zero]), fun hx h ↦ hx ?_⟩
  calc x = 1 * x := (one_mul x).symm
    _ = ((u⁻¹ : Rˣ) : R) * (u : R) * x := by rw [Units.inv_mul]
    _ = ((u⁻¹ : Rˣ) : R) * ((u : R) * x) := mul_assoc _ _ _
    _ = 0 := by rw [h, mul_zero]

/-- A word `c : Fin n → α` is in **canonical 1-run block form** of run length `a` if `a ≤ n` and
its support consists precisely of the first `a` coordinates `0, …, a - 1`. -/
def IsOneRunForm {n : ℕ} {α : Type*} [Zero α] (a : ℕ) (c : Fin n → α) : Prop :=
  a ≤ n ∧ ∀ i : Fin n, c i ≠ 0 ↔ i.1 < a

/-- Defining equation for `IsOneRunForm`. -/
theorem isOneRunForm_def {n : ℕ} {α : Type*} [Zero α] (a : ℕ) (c : Fin n → α) :
    IsOneRunForm a c = (a ≤ n ∧ ∀ i : Fin n, c i ≠ 0 ↔ i.1 < a) := by rfl

/-- Equivalence characterization of `IsOneRunForm`. -/
@[simp, grind =]
theorem isOneRunForm_iff {n : ℕ} {α : Type*} [Zero α] {a : ℕ} {c : Fin n → α} :
    IsOneRunForm a c ↔ a ≤ n ∧ ∀ i : Fin n, c i ≠ 0 ↔ i.1 < a := by rfl

/-- Coordinate length bound from `IsOneRunForm a c`. -/
theorem IsOneRunForm.le {n : ℕ} {α : Type*} [Zero α] {a : ℕ} {c : Fin n → α}
    (h : IsOneRunForm a c) : a ≤ n := h.1

/-- Nonzero-coordinate characterization from `IsOneRunForm a c`. -/
theorem IsOneRunForm.ne_zero_iff {n : ℕ} {α : Type*} [Zero α] {a : ℕ} {c : Fin n → α}
    (h : IsOneRunForm a c) (i : Fin n) : c i ≠ 0 ↔ i.1 < a := h.2 i

/-- Zero-coordinate characterization from `IsOneRunForm a c`. -/
theorem IsOneRunForm.eq_zero_iff {n : ℕ} {α : Type*} [Zero α] {a : ℕ} {c : Fin n → α}
    (h : IsOneRunForm a c) (i : Fin n) : c i = 0 ↔ a ≤ i.1 := by
  have hnot := (h.2 i).not; push Not at hnot; simpa only [Nat.not_lt] using hnot

/-- Every word satisfying `IsOneRunForm a c` has Hamming weight `a`. -/
theorem IsOneRunForm.hammingNorm_eq {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] {a : ℕ}
    {c : Fin n → α} (h : IsOneRunForm a c) : hammingNorm c = a := by
  have hsupp : (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) =
      (Finset.univ : Finset (Fin a)).map (Fin.castLEEmb h.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.ne_zero_iff, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hammingNorm, hsupp, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `IsOneRunForm` is invariant under scaling by a unit `u : Rˣ`. -/
theorem IsOneRunForm.smul_unit {n : ℕ} {R : Type*} [Semiring R] {a : ℕ} {c : Fin n → R}
    (h : IsOneRunForm a c) (u : Rˣ) : IsOneRunForm a (u • c) :=
  ⟨h.1, fun i ↦ by rw [Pi.smul_apply, units_smul_ne_zero, h.ne_zero_iff]⟩

/-- Over a semiring without zero divisors, `IsOneRunForm` is invariant under scaling by `u ≠ 0`. -/
theorem IsOneRunForm.smul_of_ne_zero {n : ℕ} {R : Type*} [Semiring R] [NoZeroDivisors R] {a : ℕ}
    {c : Fin n → R} (h : IsOneRunForm a c) {u : R} (hu : u ≠ 0) : IsOneRunForm a (u • c) :=
  ⟨h.1, fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right hu, h.ne_zero_iff]⟩

/-- When `1 ≤ a`, the polynomial associated to a word in `IsOneRunForm a c` is nonzero. -/
theorem IsOneRunForm.codewordToPoly_ne_zero {n : ℕ} {R : Type*} [Semiring R] {a : ℕ}
    {c : Fin n → R} (h : IsOneRunForm a c) (ha : 1 ≤ a) :
    TauCeti.codewordToPoly c ≠ 0 := by
  intro hzero
  have hi : a - 1 < n := by have := h.1; omega
  have hcoeff := TauCeti.coeff_codewordToPoly c ⟨a - 1, hi⟩
  rw [hzero, Polynomial.coeff_zero] at hcoeff
  exact ((h.ne_zero_iff ⟨a - 1, hi⟩).mpr (show a - 1 < a by omega)) hcoeff.symm

/-- When `1 ≤ a`, the polynomial associated to a word in `IsOneRunForm a c` has `natDegree` equal
to `a - 1`. -/
theorem IsOneRunForm.natDegree_codewordToPoly {n : ℕ} {R : Type*} [Semiring R] {a : ℕ}
    {c : Fin n → R} (h : IsOneRunForm a c) (ha : 1 ≤ a) :
    (TauCeti.codewordToPoly c).natDegree = a - 1 := by
  have hi : a - 1 < n := by have := h.1; omega
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · by_cases hkn : k < n
    · rw [TauCeti.coeff_codewordToPoly c ⟨k, hkn⟩]
      exact (h.eq_zero_iff ⟨k, hkn⟩).mpr (show a ≤ k by omega)
    · exact TauCeti.coeff_codewordToPoly_of_ge c (by omega)
  · rw [TauCeti.coeff_codewordToPoly c ⟨a - 1, hi⟩]
    exact (h.ne_zero_iff ⟨a - 1, hi⟩).mpr (show a - 1 < a by omega)

/-- Over a commutative semiring without zero divisors, the generator-polynomial code
`TauCeti.cyclicCodeOfGenPoly n g` contains no word in `IsOneRunForm a` for `1 ≤ a ≤ g.natDegree`. -/
theorem not_isOneRunForm_of_mem_cyclicCodeOfGenPoly {F : Type*} [CommSemiring F] [NoZeroDivisors F]
    {n : ℕ} {g : F[X]} {a : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ g.natDegree) {c : Fin n → F}
    (hc : c ∈ TauCeti.cyclicCodeOfGenPoly n g) : ¬ IsOneRunForm a c := fun hrun ↦ by
  have hle := Polynomial.natDegree_le_of_dvd (TauCeti.mem_cyclicCodeOfGenPoly.mp hc)
    (hrun.codewordToPoly_ne_zero ha1)
  have hdeg := hrun.natDegree_codewordToPoly ha1
  omega

/-- A word `c : Fin n → α` is in **canonical 2-run block form** with parameters `(a, r, b)` if
`a + r + b ≤ n` and `c i ≠ 0` holds precisely on `[0, a)` and `[a + r, a + r + b)`. -/
def IsTwoRunForm {n : ℕ} {α : Type*} [Zero α] (a r b : ℕ) (c : Fin n → α) : Prop :=
  a + r + b ≤ n ∧ ∀ i : Fin n, c i ≠ 0 ↔ i.1 < a ∨ (a + r ≤ i.1 ∧ i.1 < a + r + b)

/-- Defining equation for `IsTwoRunForm`. -/
theorem isTwoRunForm_def {n : ℕ} {α : Type*} [Zero α] (a r b : ℕ) (c : Fin n → α) :
    IsTwoRunForm a r b c =
      (a + r + b ≤ n ∧ ∀ i : Fin n, c i ≠ 0 ↔ i.1 < a ∨ (a + r ≤ i.1 ∧ i.1 < a + r + b)) := by rfl

/-- Equivalence characterization of `IsTwoRunForm`. -/
@[simp, grind =]
theorem isTwoRunForm_iff {n : ℕ} {α : Type*} [Zero α] {a r b : ℕ} {c : Fin n → α} :
    IsTwoRunForm a r b c ↔
      a + r + b ≤ n ∧ ∀ i : Fin n, c i ≠ 0 ↔ i.1 < a ∨ (a + r ≤ i.1 ∧ i.1 < a + r + b) := by rfl

/-- Coordinate length bound from `IsTwoRunForm a r b c`. -/
theorem IsTwoRunForm.le {n : ℕ} {α : Type*} [Zero α] {a r b : ℕ} {c : Fin n → α}
    (h : IsTwoRunForm a r b c) : a + r + b ≤ n := h.1

/-- Nonzero-coordinate characterization from `IsTwoRunForm a r b c`. -/
theorem IsTwoRunForm.ne_zero_iff {n : ℕ} {α : Type*} [Zero α] {a r b : ℕ} {c : Fin n → α}
    (h : IsTwoRunForm a r b c) (i : Fin n) :
    c i ≠ 0 ↔ i.1 < a ∨ (a + r ≤ i.1 ∧ i.1 < a + r + b) := h.2 i

private lemma twoRunForm_disjoint {n a r b : ℕ} (h : a + r + b ≤ n) :
    Disjoint ((Finset.univ : Finset (Fin a)).map (Fin.castLEEmb (by omega)))
      ((Finset.univ : Finset (Fin b)).map (shiftEmb (a + r) b n h)) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  rcases Finset.mem_map.mp hx₁ with ⟨i, -, rfl⟩
  rcases Finset.mem_map.mp hx₂ with ⟨j, -, hj⟩
  have hv := congrArg Fin.val hj
  simp only [Fin.castLEEmb_apply, Fin.val_castLE, shiftEmb_val] at hv
  omega

private lemma twoRunForm_support_eq {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] {a r b : ℕ}
    {c : Fin n → α} (h : IsTwoRunForm a r b c) :
    (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) =
      (Finset.univ : Finset (Fin a)).map (Fin.castLEEmb (by have := h.1; omega)) ∪
        (Finset.univ : Finset (Fin b)).map (shiftEmb (a + r) b n h.1) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.ne_zero_iff, Finset.mem_union,
    Finset.mem_map]
  refine ⟨?_, ?_⟩
  · rintro (hxa | ⟨hlo, hhi⟩)
    · exact Or.inl ⟨⟨x.1, hxa⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨x.1 - (a + r), by omega⟩, Fin.ext (by simp only [shiftEmb_val]; omega)⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl i.2
    · simp only [shiftEmb_val]; exact Or.inr ⟨by omega, by omega⟩

/-- Every word satisfying `IsTwoRunForm a r b c` has Hamming weight `a + b`. -/
theorem IsTwoRunForm.hammingNorm_eq {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] {a r b : ℕ}
    {c : Fin n → α} (h : IsTwoRunForm a r b c) : hammingNorm c = a + b := by
  rw [hammingNorm, twoRunForm_support_eq h, Finset.card_union_of_disjoint (twoRunForm_disjoint h.1),
    Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin]

/-- Any word in `IsTwoRunForm a r b c` with `0 < a + b` is nonzero. -/
theorem IsTwoRunForm.ne_zero {n : ℕ} {α : Type*} [Zero α] {a r b : ℕ} {c : Fin n → α}
    (h : IsTwoRunForm a r b c) (hab : 0 < a + b) : c ≠ 0 := by
  classical exact hammingNorm_pos_iff.mp (h.hammingNorm_eq.symm ▸ hab)

/-- `IsTwoRunForm` is invariant under scaling by a unit `u : Rˣ`. -/
theorem IsTwoRunForm.smul_unit {n : ℕ} {R : Type*} [Semiring R] {a r b : ℕ} {c : Fin n → R}
    (h : IsTwoRunForm a r b c) (u : Rˣ) : IsTwoRunForm a r b (u • c) :=
  ⟨h.1, fun i ↦ by rw [Pi.smul_apply, units_smul_ne_zero, h.ne_zero_iff]⟩

/-- Over a semiring without zero divisors, `IsTwoRunForm` is invariant under scaling by `u ≠ 0`. -/
theorem IsTwoRunForm.smul_of_ne_zero {n : ℕ} {R : Type*} [Semiring R] [NoZeroDivisors R]
    {a r b : ℕ} {c : Fin n → R} (h : IsTwoRunForm a r b c) {u : R} (hu : u ≠ 0) :
    IsTwoRunForm a r b (u • c) :=
  ⟨h.1, fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right hu, h.ne_zero_iff]⟩

/-- A word `c : Fin n → α` is in **canonical 3-run block form** with parameters `(a, r, b, s, d)`
if `a + r + b + s + d ≤ n` and `c i ≠ 0` holds precisely on `[0, a)`, `[a + r, a + r + b)`, and
`[a + r + b + s, a + r + b + s + d)`. -/
def IsThreeRunForm {n : ℕ} {α : Type*} [Zero α] (a r b s d : ℕ) (c : Fin n → α) : Prop :=
  a + r + b + s + d ≤ n ∧
    ∀ i : Fin n, c i ≠ 0 ↔
      i.1 < a ∨ (a + r ≤ i.1 ∧ i.1 < a + r + b) ∨
        (a + r + b + s ≤ i.1 ∧ i.1 < a + r + b + s + d)

/-- Defining equation for `IsThreeRunForm`. -/
theorem isThreeRunForm_def {n : ℕ} {α : Type*} [Zero α] (a r b s d : ℕ) (c : Fin n → α) :
    IsThreeRunForm a r b s d c =
      (a + r + b + s + d ≤ n ∧
        ∀ i : Fin n, c i ≠ 0 ↔
          i.1 < a ∨ (a + r ≤ i.1 ∧ i.1 < a + r + b) ∨
            (a + r + b + s ≤ i.1 ∧ i.1 < a + r + b + s + d)) := by rfl

/-- Equivalence characterization of `IsThreeRunForm`. -/
@[simp, grind =]
theorem isThreeRunForm_iff {n : ℕ} {α : Type*} [Zero α] {a r b s d : ℕ} {c : Fin n → α} :
    IsThreeRunForm a r b s d c ↔
      a + r + b + s + d ≤ n ∧
        ∀ i : Fin n, c i ≠ 0 ↔
          i.1 < a ∨ (a + r ≤ i.1 ∧ i.1 < a + r + b) ∨
            (a + r + b + s ≤ i.1 ∧ i.1 < a + r + b + s + d) := by rfl

/-- Coordinate length bound from `IsThreeRunForm a r b s d c`. -/
theorem IsThreeRunForm.le {n : ℕ} {α : Type*} [Zero α] {a r b s d : ℕ} {c : Fin n → α}
    (h : IsThreeRunForm a r b s d c) : a + r + b + s + d ≤ n := h.1

/-- Nonzero-coordinate characterization from `IsThreeRunForm a r b s d c`. -/
theorem IsThreeRunForm.ne_zero_iff {n : ℕ} {α : Type*} [Zero α] {a r b s d : ℕ} {c : Fin n → α}
    (h : IsThreeRunForm a r b s d c) (i : Fin n) :
    c i ≠ 0 ↔
      i.1 < a ∨ (a + r ≤ i.1 ∧ i.1 < a + r + b) ∨
        (a + r + b + s ≤ i.1 ∧ i.1 < a + r + b + s + d) := h.2 i

private lemma threeRunForm_disjoint_third {n a r b s d : ℕ} (h : a + r + b + s + d ≤ n) :
    Disjoint
      ((Finset.univ : Finset (Fin a)).map (Fin.castLEEmb (by omega)) ∪
        (Finset.univ : Finset (Fin b)).map (shiftEmb (a + r) b n (by omega)))
      ((Finset.univ : Finset (Fin d)).map (shiftEmb (a + r + b + s) d n h)) := by
  rw [Finset.disjoint_left]; intro x hx₁₂ hx₃
  rcases Finset.mem_map.mp hx₃ with ⟨t, -, rfl⟩
  rcases Finset.mem_union.mp hx₁₂ with hx₁ | hx₂
  · rcases Finset.mem_map.mp hx₁ with ⟨i, -, hj⟩
    have hv := congrArg Fin.val hj
    simp only [Fin.castLEEmb_apply, Fin.val_castLE, shiftEmb_val] at hv
    omega
  · rcases Finset.mem_map.mp hx₂ with ⟨j, -, hj⟩
    have hv := congrArg Fin.val hj; simp only [shiftEmb_val] at hv; omega

private lemma threeRunForm_support_eq {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {a r b s d : ℕ} {c : Fin n → α} (h : IsThreeRunForm a r b s d c) :
    (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) =
      ((Finset.univ : Finset (Fin a)).map (Fin.castLEEmb (by have := h.1; omega)) ∪
        (Finset.univ : Finset (Fin b)).map (shiftEmb (a + r) b n (by have := h.1; omega))) ∪
        (Finset.univ : Finset (Fin d)).map (shiftEmb (a + r + b + s) d n h.1) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.ne_zero_iff, Finset.mem_union,
    Finset.mem_map]
  refine ⟨?_, ?_⟩
  · rintro (hxa | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
    · exact Or.inl (Or.inl ⟨⟨x.1, hxa⟩, Fin.ext rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨x.1 - (a + r), by omega⟩,
        Fin.ext (by simp only [shiftEmb_val]; omega)⟩)
    · exact Or.inr ⟨⟨x.1 - (a + r + b + s), by omega⟩,
        Fin.ext (by simp only [shiftEmb_val]; omega)⟩
  · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨t, rfl⟩)
    · exact Or.inl i.2
    · simp only [shiftEmb_val]; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · simp only [shiftEmb_val]; exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Every word satisfying `IsThreeRunForm a r b s d c` has Hamming weight `a + b + d`. -/
theorem IsThreeRunForm.hammingNorm_eq {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {a r b s d : ℕ} {c : Fin n → α} (h : IsThreeRunForm a r b s d c) :
    hammingNorm c = a + b + d := by
  rw [hammingNorm, threeRunForm_support_eq h,
    Finset.card_union_of_disjoint (threeRunForm_disjoint_third h.1),
    Finset.card_union_of_disjoint (twoRunForm_disjoint (by have := h.1; omega)),
    Finset.card_map, Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

/-- Any word in `IsThreeRunForm a r b s d c` with `0 < a + b + d` is nonzero. -/
theorem IsThreeRunForm.ne_zero {n : ℕ} {α : Type*} [Zero α] {a r b s d : ℕ} {c : Fin n → α}
    (h : IsThreeRunForm a r b s d c) (habd : 0 < a + b + d) : c ≠ 0 := by
  classical exact hammingNorm_pos_iff.mp (h.hammingNorm_eq.symm ▸ habd)

/-- `IsThreeRunForm` is invariant under scaling by a unit `u : Rˣ`. -/
theorem IsThreeRunForm.smul_unit {n : ℕ} {R : Type*} [Semiring R] {a r b s d : ℕ} {c : Fin n → R}
    (h : IsThreeRunForm a r b s d c) (u : Rˣ) : IsThreeRunForm a r b s d (u • c) :=
  ⟨h.1, fun i ↦ by rw [Pi.smul_apply, units_smul_ne_zero, h.ne_zero_iff]⟩

/-- Over a semiring without zero divisors, `IsThreeRunForm` is invariant under scaling by
`u ≠ 0`. -/
theorem IsThreeRunForm.smul_of_ne_zero {n : ℕ} {R : Type*} [Semiring R] [NoZeroDivisors R]
    {a r b s d : ℕ} {c : Fin n → R} (h : IsThreeRunForm a r b s d c) {u : R} (hu : u ≠ 0) :
    IsThreeRunForm a r b s d (u • c) :=
  ⟨h.1, fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right hu, h.ne_zero_iff]⟩

private lemma aeval_codewordToPoly_eq_sum_support {F E : Type*} [CommSemiring F] [DecidableEq F]
    [CommSemiring E] [Algebra F E] {n : ℕ} (c : Fin n → F) (x : E) :
    Polynomial.aeval x (TauCeti.codewordToPoly c) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0), algebraMap F E (c i) * x ^ i.1 := by
  have hpoly : TauCeti.codewordToPoly c = ∑ i : Fin n, Polynomial.monomial i.1 (c i) :=
    DFunLike.congr_fun (TauCeti.codewordToPoly_def n) c
  rw [hpoly, map_sum,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0))]
  · exact Finset.sum_congr rfl fun i _ ↦ Polynomial.aeval_monomial x
  · intro i _ hi
    have hci : c i = 0 := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
    rw [hci, Polynomial.monomial_zero_right, map_zero]

/-- Two-block `Polynomial.aeval` expansion of `TauCeti.codewordToPoly c` for any word satisfying
`IsTwoRunForm a r b c`. -/
theorem IsTwoRunForm.aeval_codewordToPoly {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {n a r b : ℕ} {c : Fin n → F} (h : IsTwoRunForm a r b c) (x : E) :
    Polynomial.aeval x (TauCeti.codewordToPoly c) =
      (∑ i : Fin a, algebraMap F E (c ⟨i.1, by have := h.1; omega⟩) * x ^ i.1) +
        (∑ j : Fin b,
          algebraMap F E (c ⟨a + r + j.1, by have := h.1; omega⟩) * x ^ (a + r + j.1)) := by
  classical
  rw [aeval_codewordToPoly_eq_sum_support, twoRunForm_support_eq h,
    Finset.sum_union (twoRunForm_disjoint h.1), Finset.sum_map, Finset.sum_map]
  rfl

/-- Three-block `Polynomial.aeval` expansion of `TauCeti.codewordToPoly c` for any word satisfying
`IsThreeRunForm a r b s d c`. -/
theorem IsThreeRunForm.aeval_codewordToPoly {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {n a r b s d : ℕ} {c : Fin n → F} (h : IsThreeRunForm a r b s d c) (x : E) :
    Polynomial.aeval x (TauCeti.codewordToPoly c) =
      (∑ i : Fin a, algebraMap F E (c ⟨i.1, by have := h.1; omega⟩) * x ^ i.1) +
        (∑ j : Fin b,
          algebraMap F E (c ⟨a + r + j.1, by have := h.1; omega⟩) * x ^ (a + r + j.1)) +
        (∑ t : Fin d,
          algebraMap F E (c ⟨a + r + b + s + t.1, by have := h.1; omega⟩) *
            x ^ (a + r + b + s + t.1)) := by
  classical
  rw [aeval_codewordToPoly_eq_sum_support, threeRunForm_support_eq h,
    Finset.sum_union (threeRunForm_disjoint_third h.1),
    Finset.sum_union (twoRunForm_disjoint (by have := h.1; omega)),
    Finset.sum_map, Finset.sum_map, Finset.sum_map]
  rfl

/-! ### 2. Cyclic-shift canonical block-form decompositions -/

private lemma cyclicShiftPerm_pow_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma cyclicShiftPerm_eq_succ {n : ℕ} [NeZero n] {m : ℕ} (hm : m + 1 < n) :
    TauCeti.cyclicShiftPerm n ⟨m, by omega⟩ = ⟨m + 1, hm⟩ :=
  Fin.ext (by rw [TauCeti.cyclicShiftPerm_apply_val]; exact Nat.mod_eq_of_lt hm)

private lemma add_mod_eq_ite {x t n : ℕ} (hx : x < n) (ht : t ≤ n) :
    (x + t) % n = if x + t < n then x + t else x + t - n := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)

private lemma cyclicShiftEquiv_pow_apply {R : Type*} [Semiring R] {n : ℕ} (k : ℕ)
    (v : Fin n → R) (i : Fin n) :
    ((TauCeti.cyclicShiftEquiv R n) ^ k) v i =
      v (((TauCeti.cyclicShiftPerm n) ^ k).symm i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, TauCeti.cyclicShiftEquiv_apply, ih]; rfl

private lemma cyclicShiftEquiv_pow_sub_apply {R : Type*} [Semiring R] {n t : ℕ} (ht : t ≤ n)
    (v : Fin n → R) (i : Fin n) :
    ((TauCeti.cyclicShiftEquiv R n) ^ (n - t)) v i =
      v (((TauCeti.cyclicShiftPerm n) ^ t) i) := by
  rw [cyclicShiftEquiv_pow_apply]
  have hinv : ((TauCeti.cyclicShiftPerm n) ^ (n - t))⁻¹ = (TauCeti.cyclicShiftPerm n) ^ t :=
    inv_eq_of_mul_eq_one_right
      (by rw [← pow_add, Nat.sub_add_cancel ht, TauCeti.cyclicShiftPerm_pow_self])
  exact congrArg v (DFunLike.congr_fun hinv i)

private lemma cyclicShiftEquiv_pow_pow_apply {R : Type*} [Semiring R] {n : ℕ} (k₂ k₁ : ℕ)
    (c : Fin n → R) :
    ((TauCeti.cyclicShiftEquiv R n) ^ k₂) (((TauCeti.cyclicShiftEquiv R n) ^ k₁) c) =
      ((TauCeti.cyclicShiftEquiv R n) ^ (k₂ + k₁)) c := by
  rw [pow_add, mul_apply_eq_comp]

private lemma bSymbolWeight_cyclicShiftEquiv_pow {R : Type*} [Semiring R] [DecidableEq R]
    {n : ℕ} (b k : ℕ) (v : Fin n → R) :
    TauCeti.bSymbolWeight b (((TauCeti.cyclicShiftEquiv R n) ^ k) v) =
      TauCeti.bSymbolWeight b v := by
  let σ : Equiv.Perm (Fin n) := (TauCeti.cyclicShiftPerm n).symm ^ k
  have hread : ∀ i : Fin n,
      TauCeti.bSymbolRead b n (((TauCeti.cyclicShiftEquiv R n) ^ k) v) i =
        TauCeti.bSymbolRead b n v (σ i) := fun i ↦ funext fun j ↦ by
    simp only [TauCeti.bSymbolRead_apply, cyclicShiftEquiv_pow_apply, σ]
    congr 1
    have hcomm : Commute (TauCeti.cyclicShiftPerm n).symm (TauCeti.cyclicShiftPerm n) :=
      (Commute.refl _).inv_left
    exact DFunLike.congr_fun (hcomm.pow_pow k j.1).eq i
  rw [TauCeti.bSymbolWeight_def, TauCeti.bSymbolWeight_def, hammingNorm, hammingNorm]
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [hread i] using (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [hread (σ.symm j), Equiv.apply_symm_apply] using (Finset.mem_filter.mp hj).2⟩,
      Equiv.apply_symm_apply _ _⟩)

private lemma hammingNorm_cyclicShiftEquiv_pow {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    (k : ℕ) (v : Fin n → R) :
    hammingNorm (((TauCeti.cyclicShiftEquiv R n) ^ k) v) = hammingNorm v := by
  simpa only [TauCeti.bSymbolWeight_one] using bSymbolWeight_cyclicShiftEquiv_pow 1 k v

private lemma zeroToNonzero_cyclicShiftEquiv_pow {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    (k : ℕ) (v : Fin n → R) :
    (Finset.univ.filter fun i : Fin n ↦
        (((TauCeti.cyclicShiftEquiv R n) ^ k) v) i = 0 ∧
          (((TauCeti.cyclicShiftEquiv R n) ^ k) v) (TauCeti.cyclicShiftPerm n i) ≠ 0).card =
      (Finset.univ.filter fun i : Fin n ↦ v i = 0 ∧ v (TauCeti.cyclicShiftPerm n i) ≠ 0).card := by
  have h1 := InformationTheory.bSymbolWeight_two_eq_hammingNorm_add_transitions
    (((TauCeti.cyclicShiftEquiv R n) ^ k) v)
  have h2 := InformationTheory.bSymbolWeight_two_eq_hammingNorm_add_transitions v
  have h3 := bSymbolWeight_cyclicShiftEquiv_pow 2 k v
  have h4 := hammingNorm_cyclicShiftEquiv_pow k v
  omega

private def interiorTransitions {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (w : Fin n → α) :
    Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 + 1 < n ∧ w i = 0 ∧ w (TauCeti.cyclicShiftPerm n i) ≠ 0

private lemma exists_shift_zero_ne_last_eq {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    {c : Fin n → R}
    (hpos : 0 < (Finset.univ.filter fun i : Fin n ↦
      c i = 0 ∧ c (TauCeti.cyclicShiftPerm n i) ≠ 0).card) :
    ∃ (hn : 0 < n) (k : ℕ),
      let w := ((TauCeti.cyclicShiftEquiv R n) ^ k) c
      w ⟨0, hn⟩ ≠ 0 ∧ w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 ∧
        (interiorTransitions w).card + 1 =
          (Finset.univ.filter fun i : Fin n ↦
            c i = 0 ∧ c (TauCeti.cyclicShiftPerm n i) ≠ 0).card := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
  obtain ⟨hci₀, hcnext⟩ := (Finset.mem_filter.mp hi₀).2
  have hn : 0 < n := Nat.zero_lt_of_lt i₀.2
  have hne_n : NeZero n := ⟨by omega⟩
  let k : ℕ := n - 1 - i₀.1
  let w := ((TauCeti.cyclicShiftEquiv R n) ^ k) c
  have hshift_apply : ∀ j : Fin n, w (((TauCeti.cyclicShiftPerm n) ^ k) j) = c j := fun j ↦ by
    dsimp only [w]; rw [cyclicShiftEquiv_pow_apply, Equiv.symm_apply_apply]
  have hw0 : w ⟨0, hn⟩ ≠ 0 := by
    have h0 : ((TauCeti.cyclicShiftPerm n) ^ k) (TauCeti.cyclicShiftPerm n i₀) = ⟨0, hn⟩ := by
      refine Fin.ext ?_; rw [cyclicShiftPerm_pow_val, TauCeti.cyclicShiftPerm_apply_val]
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt i₀.2) with hlt | heq
      · rw [Nat.mod_eq_of_lt (by omega : i₀.1 + 1 < n), show (i₀.1 + 1) + k = n by omega,
          Nat.mod_self]
      · rw [show i₀.1 + 1 = n by omega, Nat.mod_self, show k = 0 by omega, add_zero, Nat.zero_mod]
    rwa [← h0, hshift_apply]
  have hwlast : w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 := by
    have hl : ((TauCeti.cyclicShiftPerm n) ^ k) i₀ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
      Fin.ext (by rw [cyclicShiftPerm_pow_val, show i₀.1 + k = n - 1 by have := i₀.2; omega,
        Nat.mod_eq_of_lt (by omega : n - 1 < n)])
    rwa [← hl, hshift_apply]
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hnext_last : TauCeti.cyclicShiftPerm n lastIdx = ⟨0, hn⟩ := Fin.ext (by
    rw [TauCeti.cyclicShiftPerm_apply_val]; change (n - 1 + 1) % n = 0
    rw [show n - 1 + 1 = n by omega, Nat.mod_self])
  have hnot_mem : lastIdx ∉ interiorTransitions w := fun hmem ↦ by
    have hlt := (Finset.mem_filter.mp hmem).2.1; change n - 1 + 1 < n at hlt; omega
  have hins : insert lastIdx (interiorTransitions w) =
      (Finset.univ.filter fun i : Fin n ↦ w i = 0 ∧ w (TauCeti.cyclicShiftPerm n i) ≠ 0) := by
    ext i
    simp only [Finset.mem_insert, interiorTransitions, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨hwi, hwnext⟩ ↦ ?_⟩
    · rintro (rfl | ⟨-, hwi, hwnext⟩); exacts [⟨hwlast, by rwa [hnext_last]⟩, ⟨hwi, hwnext⟩]
    · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt i.2) with hlt | heq
      · exact Or.inr ⟨by omega, hwi, hwnext⟩
      · exact Or.inl (Fin.ext heq)
  refine ⟨hn, k, hw0, hwlast, ?_⟩
  rw [← Finset.card_insert_of_notMem hnot_mem, hins]
  exact zeroToNonzero_cyclicShiftEquiv_pow k c

private lemma interval_run_split {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] {w : Fin n → α}
    {lo hi : ℕ} (hlo_hi : lo ≤ hi) (hhi : hi < n) (hw_lo : w ⟨lo, by omega⟩ ≠ 0)
    (hw_hi : w ⟨hi, hhi⟩ = 0)
    (hno_int : ∀ m : ℕ, (hm : m < hi) → lo ≤ m → ⟨m, by omega⟩ ∉ interiorTransitions w) :
    ∃ z : ℕ, lo < z ∧ z ≤ hi ∧
      ∀ i : Fin n, lo ≤ i.1 → i.1 ≤ hi → (w i ≠ 0 ↔ i.1 < z) := by
  have hne_n : NeZero n := ⟨by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ lo ≤ i.1 ∧ i.1 ≤ hi ∧ w i = 0
  have hhi_mem : ⟨hi, hhi⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_hi, le_rfl, hw_hi⟩
  let zIdx : Fin n := S.min' ⟨⟨hi, hhi⟩, hhi_mem⟩
  let z : ℕ := zIdx.1
  obtain ⟨hlo_z, hzhi, hwz⟩ : lo ≤ z ∧ z ≤ hi ∧ w ⟨z, zIdx.2⟩ = 0 :=
    (Finset.mem_filter.mp (Finset.min'_mem S ⟨⟨hi, hhi⟩, hhi_mem⟩)).2
  have hlo_lt_z : lo < z := (eq_or_lt_of_le hlo_z).resolve_left fun heq ↦
    hw_lo (by simpa [Fin.ext_iff, heq] using hwz)
  have htail_zero : ∀ t : ℕ, (ht : z + t ≤ hi) → w ⟨z + t, by omega⟩ = 0 := by
    intro t; induction t with
    | zero => exact fun _ ↦ hwz
    | succ t ih =>
      intro ht; by_contra hwnext
      have hidx : (⟨z + (t + 1), by omega⟩ : Fin n) = ⟨(z + t) + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, ← cyclicShiftPerm_eq_succ (by omega)] at hwnext
      exact hno_int (z + t) (by omega) (by omega)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (z + t) + 1 < n by omega,
          ih (by omega), hwnext⟩)
  refine ⟨z, hlo_lt_z, hzhi, fun i hloi hihi ↦ ⟨fun hwi ↦ ?_, fun hilt hwi0 ↦ ?_⟩⟩
  · by_contra hge
    have heq : i = ⟨z + (i.1 - z), by omega⟩ := Fin.ext (by dsimp only; omega)
    exact hwi (heq ▸ htail_zero (i.1 - z) (by omega))
  · exact not_lt_of_ge
      (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloi, hihi, hwi0⟩)) hilt

private lemma isTwoRunForm_rotate {n : ℕ} {R : Type*} [Semiring R] {a r b : ℕ} {w : Fin n → R}
    (hw : IsTwoRunForm a r b w) (hlt : a + r + b < n) :
    IsTwoRunForm b (n - (a + r + b)) a
      (((TauCeti.cyclicShiftEquiv R n) ^ (n - (a + r))) w) := by
  have hne_n : NeZero n := ⟨by omega⟩
  refine ⟨by omega, fun i ↦ ?_⟩
  rw [cyclicShiftEquiv_pow_sub_apply (by omega : a + r ≤ n) w i, hw.ne_zero_iff,
    cyclicShiftPerm_pow_val, add_mod_eq_ite i.2 (by omega)]
  split_ifs <;> omega

private lemma isThreeRunForm_rotate {n : ℕ} {R : Type*} [Semiring R] {a r₁ b r₂ d : ℕ}
    {w : Fin n → R} (hw : IsThreeRunForm a r₁ b r₂ d w) (hlt : a + r₁ + b + r₂ + d < n) :
    IsThreeRunForm b r₂ d (n - (a + r₁ + b + r₂ + d)) a
      (((TauCeti.cyclicShiftEquiv R n) ^ (n - (a + r₁))) w) := by
  have hne_n : NeZero n := ⟨by omega⟩
  refine ⟨by omega, fun i ↦ ?_⟩
  rw [cyclicShiftEquiv_pow_sub_apply (by omega : a + r₁ ≤ n) w i, hw.ne_zero_iff,
    cyclicShiftPerm_pow_val, add_mod_eq_ite i.2 (by omega)]
  split_ifs <;> omega

/-- **1-run cyclic-shift decomposition**: any word `c : Fin n → R` with exactly `1` cyclic
zero-to-nonzero transition shifts via `(TauCeti.cyclicShiftEquiv R n) ^ k` into
`IsOneRunForm (hammingNorm c)`. -/
theorem exists_cyclicShift_isOneRunForm {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    {c : Fin n → R}
    (hruns : (Finset.univ.filter fun i : Fin n ↦
      c i = 0 ∧ c (TauCeti.cyclicShiftPerm n i) ≠ 0).card = 1) :
    ∃ k : ℕ, IsOneRunForm (hammingNorm c) (((TauCeti.cyclicShiftEquiv R n) ^ k) c) := by
  obtain ⟨hn, k, hw0, hwlast, hint⟩ := exists_shift_zero_ne_last_eq (c := c) (by omega)
  let w := ((TauCeti.cyclicShiftEquiv R n) ^ k) c
  have hint_eq : (interiorTransitions w).card + 1 = 1 := hint.trans hruns
  have hint_empty : interiorTransitions w = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨z, -, hzn, hiff⟩ := interval_run_split (w := w) (Nat.zero_le (n - 1))
    (Nat.sub_lt hn Nat.one_pos) hw0 hwlast (fun m _ _ ↦ by rw [hint_empty]; exact notMem_empty _)
  have hz_form : IsOneRunForm z w :=
    ⟨by omega, fun i ↦ hiff i (Nat.zero_le _) (Nat.le_sub_one_of_lt i.2)⟩
  have hz_eq : z = hammingNorm c :=
    hz_form.hammingNorm_eq.symm.trans (hammingNorm_cyclicShiftEquiv_pow k c)
  exact ⟨k, hz_eq ▸ hz_form⟩

/-- **2-run cyclic-shift decomposition**: any word `c : Fin n → R` with exactly `2` cyclic
zero-to-nonzero transitions shifts via `(TauCeti.cyclicShiftEquiv R n) ^ k` into
`IsTwoRunForm a r b` with `1 ≤ b ≤ a`, `a + b = hammingNorm c`, `1 ≤ r`, and `a + b + r < n`. -/
theorem exists_cyclicShift_isTwoRunForm {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    {c : Fin n → R}
    (hruns : (Finset.univ.filter fun i : Fin n ↦
      c i = 0 ∧ c (TauCeti.cyclicShiftPerm n i) ≠ 0).card = 2) :
    ∃ k a b r : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ b ≤ a ∧ a + b = hammingNorm c ∧ 1 ≤ r ∧ a + b + r < n ∧
      IsTwoRunForm a r b (((TauCeti.cyclicShiftEquiv R n) ^ k) c) := by
  obtain ⟨hn, k, hw0, hwlast, hint⟩ := exists_shift_zero_ne_last_eq (c := c) (by omega)
  have hne_n : NeZero n := ⟨by omega⟩
  let w := ((TauCeti.cyclicShiftEquiv R n) ^ k) c
  have hint_eq : (interiorTransitions w).card + 1 = 2 := hint.trans hruns
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp (by omega : (interiorTransitions w).card = 1)
  obtain ⟨hp_lt, hwp, hwnext⟩ :=
    (Finset.mem_filter.mp (hp_eq ▸ Finset.mem_singleton_self p)).2
  have hwp1 : w ⟨p.1 + 1, hp_lt⟩ ≠ 0 := cyclicShiftPerm_eq_succ hp_lt ▸ hwnext
  obtain ⟨z₁, hz₁_pos, hz₁_le, hiff₁⟩ := interval_run_split (Nat.zero_le p.1) p.2 hw0 hwp
    (fun m hm _ hmem ↦ by
      have := congrArg Fin.val (Finset.mem_singleton.mp (hp_eq ▸ hmem)); dsimp only at this; omega)
  obtain ⟨z₂, hz₂_gt, hz₂_le, hiff₂⟩ := interval_run_split
    (by omega : p.1 + 1 ≤ n - 1) (Nat.sub_lt hn Nat.one_pos) hwp1 hwlast
    (fun m _ hlo hmem ↦ by
      have := congrArg Fin.val (Finset.mem_singleton.mp (hp_eq ▸ hmem)); dsimp only at this; omega)
  let a₁ := z₁; let r₁ := p.1 + 1 - z₁; let b₁ := z₂ - (p.1 + 1)
  have hw_form : IsTwoRunForm a₁ r₁ b₁ w := ⟨by omega, fun i ↦ by
    rcases le_or_gt i.1 p.1 with hle | hgt
    · rw [hiff₁ i (Nat.zero_le _) hle]; omega
    · rw [hiff₂ i (by omega) (Nat.le_sub_one_of_lt i.2)]; omega⟩
  have hsum : a₁ + b₁ = hammingNorm c :=
    hw_form.hammingNorm_eq.symm.trans (hammingNorm_cyclicShiftEquiv_pow k c)
  rcases le_or_gt b₁ a₁ with hba | hab
  · exact ⟨k, a₁, b₁, r₁, by omega, by omega, hba, hsum, by omega, by omega, hw_form⟩
  · have hrot := isTwoRunForm_rotate hw_form (by omega : a₁ + r₁ + b₁ < n)
    rw [cyclicShiftEquiv_pow_pow_apply] at hrot
    exact ⟨(n - (a₁ + r₁)) + k, b₁, a₁, n - (a₁ + r₁ + b₁), by omega, by omega, hab.le,
      by omega, by omega, by omega, hrot⟩

/-- **3-run weight-`4` cyclic-shift decomposition**: any word `c : Fin n → R` of Hamming weight `4`
with exactly `3` cyclic zero-to-nonzero transitions shifts via `(TauCeti.cyclicShiftEquiv R n) ^ k`
into `IsThreeRunForm 2 r 1 s 1` with `1 ≤ r ≤ n - 5`, `1 ≤ s ≤ n - 5`, and
`2 ≤ r + s ≤ n - 5`. -/
theorem exists_cyclicShift_isThreeRunForm_of_hammingNorm_eq_four {R : Type*} [Semiring R]
    [DecidableEq R] {n : ℕ} {c : Fin n → R} (hw_c : hammingNorm c = 4)
    (hruns : (Finset.univ.filter fun i : Fin n ↦
      c i = 0 ∧ c (TauCeti.cyclicShiftPerm n i) ≠ 0).card = 3) :
    ∃ k r s : ℕ, 1 ≤ r ∧ r ≤ n - 5 ∧ 1 ≤ s ∧ s ≤ n - 5 ∧ 2 ≤ r + s ∧ r + s ≤ n - 5 ∧
      IsThreeRunForm 2 r 1 s 1 (((TauCeti.cyclicShiftEquiv R n) ^ k) c) := by
  obtain ⟨hn, k₀, hw0, hwlast, hint⟩ := exists_shift_zero_ne_last_eq (c := c) (by omega)
  have hne_n : NeZero n := ⟨by omega⟩
  let w := ((TauCeti.cyclicShiftEquiv R n) ^ k₀) c
  have hint_eq : (interiorTransitions w).card + 1 = 3 := hint.trans hruns
  obtain ⟨x, y, hxy, hpair⟩ :=
    Finset.card_eq_two.mp (by omega : (interiorTransitions w).card = 2)
  have hord : ∃ p₁ p₂ : Fin n, p₁.1 < p₂.1 ∧ interiorTransitions w = {p₁, p₂} := by
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · exact ⟨x, y, hlt, hpair⟩
    · exact absurd (Fin.ext heq) hxy
    · exact ⟨y, x, hgt, hpair.trans (Finset.pair_comm x y)⟩
  obtain ⟨p₁, p₂, hp₁₂, hp_eq⟩ := hord
  obtain ⟨hp₁_lt, hwp₁, hwnext₁⟩ :=
    (Finset.mem_filter.mp (by rw [hp_eq]; simp : p₁ ∈ interiorTransitions w)).2
  obtain ⟨hp₂_lt, hwp₂, hwnext₂⟩ :=
    (Finset.mem_filter.mp (by rw [hp_eq]; simp : p₂ ∈ interiorTransitions w)).2
  have hnot_pair : ∀ m : ℕ, (hm : m < n) → m ≠ p₁.1 → m ≠ p₂.1 →
      ⟨m, hm⟩ ∉ interiorTransitions w := fun m hm hne₁ hne₂ hmem ↦ by
    rw [hp_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.elim (fun h ↦ hne₁ (congrArg Fin.val h)) (fun h ↦ hne₂ (congrArg Fin.val h))
  obtain ⟨z₁, hz₁_pos, hz₁_le, hiff₁⟩ := interval_run_split (Nat.zero_le p₁.1) p₁.2 hw0 hwp₁
    (fun m hm _ ↦ hnot_pair m (by omega) (by omega) (by omega))
  obtain ⟨z₂, hz₂_gt, hz₂_le, hiff₂⟩ := interval_run_split (by omega : p₁.1 + 1 ≤ p₂.1) p₂.2
    (cyclicShiftPerm_eq_succ hp₁_lt ▸ hwnext₁) hwp₂
    (fun m hm hlo ↦ hnot_pair m (by omega) (by omega) (by omega))
  obtain ⟨z₃, hz₃_gt, hz₃_le, hiff₃⟩ := interval_run_split (by omega : p₂.1 + 1 ≤ n - 1)
    (Nat.sub_lt hn Nat.one_pos) (cyclicShiftPerm_eq_succ hp₂_lt ▸ hwnext₂) hwlast
    (fun m _ hlo ↦ hnot_pair m (by omega) (by omega) (by omega))
  let a := z₁; let r₁ := p₁.1 + 1 - z₁; let b := z₂ - (p₁.1 + 1)
  let r₂ := p₂.1 + 1 - z₂; let d := z₃ - (p₂.1 + 1)
  have hw_form : IsThreeRunForm a r₁ b r₂ d w := ⟨by omega, fun i ↦ by
    rcases le_or_gt i.1 p₁.1 with hle₁ | hgt₁
    · rw [hiff₁ i (Nat.zero_le _) hle₁]; omega
    · rcases le_or_gt i.1 p₂.1 with hle₂ | hgt₂
      · rw [hiff₂ i (by omega) hle₂]; omega
      · rw [hiff₃ i (by omega) (Nat.le_sub_one_of_lt i.2)]; omega⟩
  have hsum : a + b + d = 4 :=
    hw_form.hammingNorm_eq.symm.trans ((hammingNorm_cyclicShiftEquiv_pow k₀ c).trans hw_c)
  have habd_cases : (a = 2 ∧ b = 1 ∧ d = 1) ∨ (a = 1 ∧ b = 2 ∧ d = 1) ∨
      (a = 1 ∧ b = 1 ∧ d = 2) := by omega
  rcases habd_cases with ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩
  · refine ⟨k₀, r₁, r₂, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    simpa only [ha, hb, hd] using hw_form
  · have hrot₁ := isThreeRunForm_rotate hw_form (by omega : a + r₁ + b + r₂ + d < n)
    rw [cyclicShiftEquiv_pow_pow_apply] at hrot₁
    refine ⟨(n - (a + r₁)) + k₀, r₂, n - (a + r₁ + b + r₂ + d),
      by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    simpa only [ha, hb, hd] using hrot₁
  · have hrot₁ := isThreeRunForm_rotate hw_form (by omega : a + r₁ + b + r₂ + d < n)
    have hrot₂ := isThreeRunForm_rotate hrot₁
      (by omega : b + r₂ + d + (n - (a + r₁ + b + r₂ + d)) + a < n)
    dsimp only [w] at hrot₂
    rw [cyclicShiftEquiv_pow_pow_apply, cyclicShiftEquiv_pow_pow_apply] at hrot₂
    have hr₁_eq : n - (1 + r₂ + 2 + (n - (1 + r₁ + 1 + r₂ + 2)) + 1) = r₁ := by omega
    refine ⟨n - (1 + r₂) + (n - (1 + r₁)) + k₀, n - (1 + r₁ + 1 + r₂ + 2), r₁,
      by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    simpa only [ha, hb, hd, hr₁_eq] using hrot₂

/-! ### 3. Symbol-pair weight `6`, `7`, and `8` cyclic-shift classifications -/

private lemma exists_zeroToNonzero_of_bSymbolWeight_eq {R : Type*} [Semiring R] [DecidableEq R]
    {n p : ℕ} (hn : p < n) (hp2 : 2 ≤ p) {c : Fin n → R} (hw : 1 ≤ hammingNorm c)
    (hp : TauCeti.bSymbolWeight 2 c = p) :
    ∃ t : ℕ, 1 ≤ t ∧ hammingNorm c + t = p ∧
      (Finset.univ.filter fun i : Fin n ↦
        c i = 0 ∧ c (TauCeti.cyclicShiftPerm n i) ≠ 0).card = t := by
  have hw_le : hammingNorm c ≤ n - 2 := by
    by_contra hgt
    have hn3 : 3 ≤ n := by omega
    have hne_n : NeZero n := ⟨by omega⟩
    have heq : TauCeti.bSymbolWeight 2 c = n := by
      rw [TauCeti.bSymbolWeight_def, hammingNorm]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ TauCeti.bSymbolRead 2 n c i ≠ 0) =
          Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, iff_true]
        intro h0
        have hi0 : c i = 0 := by simpa [TauCeti.bSymbolRead_apply] using congrFun h0 0
        have hi1 : c (TauCeti.cyclicShiftPerm n i) = 0 := by
          simpa [TauCeti.bSymbolRead_apply] using congrFun h0 1
        have hne_idx : i ≠ TauCeti.cyclicShiftPerm n i := by
          intro hsame
          have hval := congrArg Fin.val hsame
          rw [TauCeti.cyclicShiftPerm_apply_val] at hval
          by_cases hlast : i.1 + 1 = n
          · rw [hlast, Nat.mod_self] at hval; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
        have hsub : ({i, TauCeti.cyclicShiftPerm n i} : Finset (Fin n)) ⊆
            Finset.univ.filter fun j : Fin n ↦ c j = 0 := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
          · rw [Finset.mem_singleton.mp hj']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩
        have hcard2 := Finset.card_le_card hsub
        rw [Finset.card_pair hne_idx] at hcard2
        have hunion :
            (Finset.univ.filter fun j : Fin n ↦ c j ≠ 0) ∪
              (Finset.univ.filter fun j : Fin n ↦ c j = 0) = Finset.univ := by
          ext j; simp; tauto
        have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ c j ≠ 0)
            (Finset.univ.filter fun j : Fin n ↦ c j = 0) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
        have hcomp := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hcomp
        change hammingNorm c + (Finset.univ.filter fun j : Fin n ↦ c j = 0).card = n at hcomp
        omega
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    omega
  have hlb := TauCeti.hammingNorm_add_sub_one_le_bSymbolWeight (by omega : 1 ≤ 2) (by omega)
    (by omega) (by omega : hammingNorm c ≤ n - (2 - 1))
  have hrun := InformationTheory.bSymbolWeight_two_eq_hammingNorm_add_transitions c
  exact ⟨_, by omega, by omega, rfl⟩

/-- **Pair-weight `6` cyclic-shift classification**: over any semiring `R`, if `6 < n`,
`4 ≤ hammingNorm c`, and `TauCeti.bSymbolWeight 2 c = 6`, then some cyclic shift `c'` of `c`
satisfies `IsOneRunForm 5 c'`, `IsTwoRunForm 3 r 1 c'` (`1 ≤ r ≤ n - 5`), or
`IsTwoRunForm 2 r 2 c'` (`1 ≤ r ≤ n - 5`). -/
theorem pairWeight_eq_six_shift_cases {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    (hn : 6 < n) {c : Fin n → R} (hw : 4 ≤ hammingNorm c)
    (hp : TauCeti.bSymbolWeight 2 c = 6) :
    ∃ k : ℕ, let c' := ((TauCeti.cyclicShiftEquiv R n) ^ k) c
      IsOneRunForm 5 c' ∨
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ n - 5 ∧ IsTwoRunForm 3 r 1 c') ∨
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ n - 5 ∧ IsTwoRunForm 2 r 2 c') := by
  obtain ⟨t, ht1, hsum, ht_eq⟩ :=
    exists_zeroToNonzero_of_bSymbolWeight_eq hn (by omega) (by omega) hp
  rcases (by omega : (hammingNorm c = 5 ∧ t = 1) ∨ (hammingNorm c = 4 ∧ t = 2)) with
    ⟨hw5, rfl⟩ | ⟨hw4, rfl⟩
  · obtain ⟨k, hk⟩ := exists_cyclicShift_isOneRunForm ht_eq
    exact ⟨k, Or.inl (hw5 ▸ hk)⟩
  · obtain ⟨k, a, b, r, ha1, hb1, hba, hab, hr1, hrn, hk⟩ := exists_cyclicShift_isTwoRunForm ht_eq
    rcases (by have := hab.trans hw4; omega : (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨k, Or.inr (Or.inl ⟨r, hr1, by omega, hk⟩)⟩
    · exact ⟨k, Or.inr (Or.inr ⟨r, hr1, by omega, hk⟩)⟩

/-- **Pair-weight `7` cyclic-shift classification**: over any semiring `R`, if `7 < n` and
`TauCeti.bSymbolWeight 2 c = 7`, then some cyclic shift `c'` of `c` satisfies `IsOneRunForm 6 c'`,
`IsTwoRunForm 4 r 1 c'` (`1 ≤ r ≤ n - 6`), `IsTwoRunForm 3 r 2 c'` (`1 ≤ r ≤ n - 6`), or
`IsThreeRunForm 2 r 1 s 1 c'` (`1 ≤ r, s ≤ n - 5`, `2 ≤ r + s ≤ n - 5`). -/
theorem pairWeight_eq_seven_shift_cases {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    (hn : 7 < n) {c : Fin n → R} (hp : TauCeti.bSymbolWeight 2 c = 7) :
    ∃ k : ℕ, let c' := ((TauCeti.cyclicShiftEquiv R n) ^ k) c
      IsOneRunForm 6 c' ∨
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ n - 6 ∧ IsTwoRunForm 4 r 1 c') ∨
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ n - 6 ∧ IsTwoRunForm 3 r 2 c') ∨
        (∃ r s : ℕ, 1 ≤ r ∧ r ≤ n - 5 ∧ 1 ≤ s ∧ s ≤ n - 5 ∧
          2 ≤ r + s ∧ r + s ≤ n - 5 ∧ IsThreeRunForm 2 r 1 s 1 c') := by
  have hw : 4 ≤ hammingNorm c := by
    have := TauCeti.bSymbolWeight_le_mul_hammingNorm 2 c; omega
  obtain ⟨t, ht1, hsum, ht_eq⟩ :=
    exists_zeroToNonzero_of_bSymbolWeight_eq hn (by omega) (by omega) hp
  rcases (by omega : (hammingNorm c = 6 ∧ t = 1) ∨ (hammingNorm c = 5 ∧ t = 2) ∨
      (hammingNorm c = 4 ∧ t = 3)) with ⟨hw6, rfl⟩ | ⟨hw5, rfl⟩ | ⟨hw4, rfl⟩
  · obtain ⟨k, hk⟩ := exists_cyclicShift_isOneRunForm ht_eq
    exact ⟨k, Or.inl (hw6 ▸ hk)⟩
  · obtain ⟨k, a, b, r, ha1, hb1, hba, hab, hr1, hrn, hk⟩ := exists_cyclicShift_isTwoRunForm ht_eq
    rcases (by have := hab.trans hw5; omega : (a = 4 ∧ b = 1) ∨ (a = 3 ∧ b = 2)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨k, Or.inr (Or.inl ⟨r, hr1, by omega, hk⟩)⟩
    · exact ⟨k, Or.inr (Or.inr (Or.inl ⟨r, hr1, by omega, hk⟩))⟩
  · obtain ⟨k, r, s, hr1, hr2, hs1, hs2, hrs1, hrs2, hk⟩ :=
      exists_cyclicShift_isThreeRunForm_of_hammingNorm_eq_four hw4 ht_eq
    exact ⟨k, Or.inr (Or.inr (Or.inr ⟨r, s, hr1, hr2, hs1, hs2, hrs1, hrs2, hk⟩))⟩

/-- **Pair-weight `8` cyclic-shift classification**: over any semiring `R`, if `8 < n`,
`6 ≤ hammingNorm c`, and `TauCeti.bSymbolWeight 2 c = 8`, then some cyclic shift `c'` of `c`
satisfies `IsOneRunForm 7 c'`, `IsTwoRunForm 5 r 1 c'` (`1 ≤ r ≤ n - 7`),
`IsTwoRunForm 4 r 2 c'` (`1 ≤ r ≤ n - 7`), or `IsTwoRunForm 3 r 3 c'` (`1 ≤ r ≤ n - 7`). -/
theorem pairWeight_eq_eight_shift_cases {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    (hn : 8 < n) {c : Fin n → R} (hw : 6 ≤ hammingNorm c)
    (hp : TauCeti.bSymbolWeight 2 c = 8) :
    ∃ k : ℕ, let c' := ((TauCeti.cyclicShiftEquiv R n) ^ k) c
      IsOneRunForm 7 c' ∨
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ n - 7 ∧ IsTwoRunForm 5 r 1 c') ∨
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ n - 7 ∧ IsTwoRunForm 4 r 2 c') ∨
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ n - 7 ∧ IsTwoRunForm 3 r 3 c') := by
  obtain ⟨t, ht1, hsum, ht_eq⟩ :=
    exists_zeroToNonzero_of_bSymbolWeight_eq hn (by omega) (by omega) hp
  rcases (by omega : (hammingNorm c = 7 ∧ t = 1) ∨ (hammingNorm c = 6 ∧ t = 2)) with
    ⟨hw7, rfl⟩ | ⟨hw6, rfl⟩
  · obtain ⟨k, hk⟩ := exists_cyclicShift_isOneRunForm ht_eq
    exact ⟨k, Or.inl (hw7 ▸ hk)⟩
  · obtain ⟨k, a, b, r, ha1, hb1, hba, hab, hr1, hrn, hk⟩ := exists_cyclicShift_isTwoRunForm ht_eq
    rcases (by have := hab.trans hw6; omega : (a = 5 ∧ b = 1) ∨ (a = 4 ∧ b = 2) ∨ (a = 3 ∧ b = 3))
      with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨k, Or.inr (Or.inl ⟨r, hr1, by omega, hk⟩)⟩
    · exact ⟨k, Or.inr (Or.inr (Or.inl ⟨r, hr1, by omega, hk⟩))⟩
    · exact ⟨k, Or.inr (Or.inr (Or.inr ⟨r, hr1, by omega, hk⟩))⟩

end Papers.arxiv_2503_20137

end
