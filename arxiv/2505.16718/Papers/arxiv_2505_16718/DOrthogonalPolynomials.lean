module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "$d$-orthogonal polynomials,
   Fuss-Catalan matrices and lattice paths", arXiv:2505.16718, https://arxiv.org/abs/2505.16718.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Monic
public import Papers.arxiv_2505_16718.AlmostRiordanAndMerliniHe
public import Papers.arxiv_2505_16718.GeneralizedCatalan

/-!
# $d$-Orthogonal Polynomials, Almost-Riordan Arrays, and Moment Production Matrices

This module formalizes Section 3 of Paul Barry, *$d$-orthogonal polynomials, Fuss-Catalan
matrices and lattice paths* (`arXiv:2505.16718v1`), under standard Lean axioms.

## Main declarations

- **Coefficient and moment matrices of monic degree-graded polynomial sequences**:
  `polyCoeffMatrix`, `IsMonicGradedSeq`, `momentMatrix`, `X_pow_eq_sum_momentMatrix_smul`,
  `X_mul_eq_sum_productionMatrix_momentMatrix`, `productionMatrix_momentMatrix_of_X_mul_eq`.
- **Constant-coefficient $d$-orthogonal polynomial sequences (Section 3)**:
  `dOrthRecSeq`, `dOrthDenom`, `dOrthAlmostRiordan`, `polyCoeffMatrix_dOrthRecSeq`,
  `productionMatrix_momentMatrix_dOrthRecSeq_of_ge`,
  `productionMatrix_momentMatrix_dOrthRecSeq_banded`, and explicit specializations for
  $d = 1, 2, 3$ together with Riordan reduction criteria and source-errata counterexamples.

## Source correspondence

- Section 3, lines 266–337: constant-coefficient $d$-orthogonal recurrences, almost-Riordan
  coefficient arrays, $(d + 2)$-diagonal production matrices of moment arrays, and Riordan
  reduction criteria for $d = 1, 2, 3$ and general $d \ge 1$.

## Formalization Notes

- Section 3, lines 267–268: display slip $(g(x), x g_r(x))$ and $Z(x) = (1 - x)^{r+1}$ vs
  $(g_r(x), x g_r(x)^r)$ with $Z(x) = (1 + x)^{r-1}$ (`erratum_lines_267_279_int`).
- Section 3, lines 300, 313, 326, and 330: the $(1, 0)$-entry omits $+\gamma$, and row $5$ of the
  $d = 3$ production matrix prints $0$ instead of $d$ at entry $(5, 2)$
  (`erratum_lines_300_313_326_int`, `erratum_lines_326_330_int`).
- Section 3, lines 320 and 334: minor sign, exponent, and degree slips in the displayed Riordan
  generating functions for $d = 2$ and $d = 3$ (`erratum_line_320_int`, `erratum_line_334_int`).
-/

@[expose] public section

namespace Papers.arxiv_2505_16718

open scoped PowerSeries

/-! ### 1. Polynomial Coefficient Matrices, Moment Matrices, and Multiplication by `X` -/

private theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private theorem poly_coeff_cubic {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ : R) (k : ℕ) :
    (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
        Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₃ * Polynomial.X ^ 3).coeff k =
      if k = 0 then c₀ else if k = 1 then c₁ else if k = 2 then c₂
      else if k = 3 then c₃ else 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  rcases k with _ | _ | _ | _ | k <;> simp

private theorem ps_coeff_cubic {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ : R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.C c₀ + PowerSeries.C c₁ * PowerSeries.X +
        PowerSeries.C c₂ * PowerSeries.X ^ 2 + PowerSeries.C c₃ * PowerSeries.X ^ 3) =
      if k = 0 then c₀ else if k = 1 then c₁ else if k = 2 then c₂
      else if k = 3 then c₃ else 0 := by
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X, PowerSeries.coeff_C]
  rcases k with _ | _ | _ | _ | k <;> simp

/-- Infinite coefficient matrix `Matrix.of fun n k ↦ (P n).coeff k` of `P : ℕ → Polynomial R`. -/
def polyCoeffMatrix {R : Type*} [Semiring R] (P : ℕ → Polynomial R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ (P n).coeff k

/-- Unfolding formula for `polyCoeffMatrix`. -/
theorem polyCoeffMatrix_def {R : Type*} [Semiring R] (P : ℕ → Polynomial R) :
    polyCoeffMatrix P = Matrix.of fun n k ↦ (P n).coeff k := rfl

/-- Entry evaluation for `polyCoeffMatrix`. -/
@[simp, grind =]
theorem polyCoeffMatrix_apply {R : Type*} [Semiring R] (P : ℕ → Polynomial R) (n k : ℕ) :
    polyCoeffMatrix P n k = (P n).coeff k := rfl

/-- Predicate asserting that `P : ℕ → Polynomial R` is a monic degree-graded polynomial sequence:
for every `n : ℕ`, `(P n).coeff n = 1` and `(P n).coeff k = 0` for all `k > n`. -/
def IsMonicGradedSeq {R : Type*} [Semiring R] (P : ℕ → Polynomial R) : Prop :=
  ∀ n : ℕ, (P n).coeff n = 1 ∧ ∀ k : ℕ, n < k → (P n).coeff k = 0

/-- Definitional unfolding of `IsMonicGradedSeq`. -/
theorem isMonicGradedSeq_def {R : Type*} [Semiring R] (P : ℕ → Polynomial R) :
    IsMonicGradedSeq P = (∀ n : ℕ, (P n).coeff n = 1 ∧ ∀ k : ℕ, n < k → (P n).coeff k = 0) :=
  rfl

/-- Logical characterization of `IsMonicGradedSeq`. -/
@[grind =]
theorem isMonicGradedSeq_iff {R : Type*} [Semiring R] {P : ℕ → Polynomial R} :
    IsMonicGradedSeq P ↔ ∀ n : ℕ, (P n).coeff n = 1 ∧ ∀ k : ℕ, n < k → (P n).coeff k = 0 :=
  Iff.rfl

/-- Over a nontrivial semiring, `IsMonicGradedSeq P` is equivalent to every `P n` being monic of
`natDegree` equal to `n`. -/
theorem isMonicGradedSeq_iff_monic_and_natDegree {R : Type*} [Semiring R] [Nontrivial R]
    {P : ℕ → Polynomial R} :
    IsMonicGradedSeq P ↔ ∀ n : ℕ, (P n).Monic ∧ (P n).natDegree = n := by
  constructor
  · intro hP n
    have hdeg : (P n).natDegree = n :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (hP n).2)
        (by rw [(hP n).1]; exact one_ne_zero)
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, (hP n).1], hdeg⟩
  · intro hP n
    obtain ⟨hmon, hdeg⟩ := hP n
    have hl : (P n).coeff (P n).natDegree = 1 := hmon.leadingCoeff
    rw [hdeg] at hl
    refine ⟨hl, fun k hnk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_⟩
    rw [hdeg]; exact hnk

/-- Every term of a monic degree-graded sequence is monic. -/
theorem IsMonicGradedSeq.monic {R : Type*} [Semiring R] {P : ℕ → Polynomial R}
    (hP : IsMonicGradedSeq P) (n : ℕ) : (P n).Monic := by
  nontriviality R
  exact ((isMonicGradedSeq_iff_monic_and_natDegree.mp hP) n).1

/-- Over a nontrivial semiring, `(P n).natDegree = n` for a monic degree-graded sequence `P`. -/
theorem IsMonicGradedSeq.natDegree_eq {R : Type*} [Semiring R] [Nontrivial R]
    {P : ℕ → Polynomial R} (hP : IsMonicGradedSeq P) (n : ℕ) :
    (P n).natDegree = n :=
  ((isMonicGradedSeq_iff_monic_and_natDegree.mp hP) n).2

/-- The `0`-th term of any monic degree-graded sequence is `1`. -/
theorem IsMonicGradedSeq.zero_eq_one {R : Type*} [Semiring R] {P : ℕ → Polynomial R}
    (hP : IsMonicGradedSeq P) : P 0 = 1 := by
  ext k
  cases k with
  | zero => simp [(hP 0).1]
  | succ k =>
    rw [(hP 0).2 (k + 1) (Nat.zero_lt_succ k), ← Polynomial.C_1,
      Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero k)]

/-- For a monic degree-graded sequence `P`, `polyCoeffMatrix P` is lower triangular. -/
theorem IsMonicGradedSeq.isLowerTriangular_polyCoeffMatrix {R : Type*} [Semiring R]
    {P : ℕ → Polynomial R} (hP : IsMonicGradedSeq P) :
    (polyCoeffMatrix P).IsLowerTriangular :=
  fun n k hnk ↦ (hP n).2 k (OrderDual.toDual_lt_toDual.mp hnk)

/-- Every diagonal entry of `polyCoeffMatrix P` is `1` when `P` is monic degree-graded. -/
theorem IsMonicGradedSeq.polyCoeffMatrix_diag {R : Type*} [Semiring R]
    {P : ℕ → Polynomial R} (hP : IsMonicGradedSeq P) (n : ℕ) :
    polyCoeffMatrix P n n = 1 :=
  (hP n).1

/-- Every diagonal entry of `polyCoeffMatrix P` is a unit when `P` is monic degree-graded. -/
theorem IsMonicGradedSeq.isUnit_polyCoeffMatrix_diag {R : Type*} [Semiring R]
    {P : ℕ → Polynomial R} (hP : IsMonicGradedSeq P) (n : ℕ) :
    IsUnit (polyCoeffMatrix P n n) :=
  (hP.polyCoeffMatrix_diag n) ▸ isUnit_one

/-- Moment matrix of a monic degree-graded polynomial sequence `P : ℕ → Polynomial R`, defined as
`ltInv (polyCoeffMatrix P)`. -/
noncomputable def momentMatrix {R : Type*} [CommRing R] (P : ℕ → Polynomial R)
    (hP : IsMonicGradedSeq P) : Matrix ℕ ℕ R :=
  ltInv (polyCoeffMatrix P) hP.isLowerTriangular_polyCoeffMatrix hP.isUnit_polyCoeffMatrix_diag

/-- Unfolding formula for `momentMatrix`. -/
theorem momentMatrix_def {R : Type*} [CommRing R] (P : ℕ → Polynomial R)
    (hP : IsMonicGradedSeq P) :
    momentMatrix P hP =
      ltInv (polyCoeffMatrix P) hP.isLowerTriangular_polyCoeffMatrix
        hP.isUnit_polyCoeffMatrix_diag :=
  rfl

/-- `momentMatrix P hP` is lower triangular. -/
theorem isLowerTriangular_momentMatrix {R : Type*} [CommRing R] (P : ℕ → Polynomial R)
    (hP : IsMonicGradedSeq P) :
    (momentMatrix P hP).IsLowerTriangular :=
  isLowerTriangular_ltInv _ _ _

/-- Every diagonal entry of `momentMatrix P hP` equals `1`. -/
@[simp]
theorem momentMatrix_diag {R : Type*} [CommRing R] (P : ℕ → Polynomial R)
    (hP : IsMonicGradedSeq P) (n : ℕ) :
    momentMatrix P hP n n = 1 := by
  have hu : (hP.isUnit_polyCoeffMatrix_diag n).unit = 1 :=
    Units.ext ((IsUnit.unit_spec _).trans (hP.polyCoeffMatrix_diag n))
  rw [momentMatrix_def, ltInv_diag, hu, inv_one, Units.val_one]

/-- Every diagonal entry of `momentMatrix P hP` is a unit in `R`. -/
theorem isUnit_momentMatrix_diag {R : Type*} [CommRing R] (P : ℕ → Polynomial R)
    (hP : IsMonicGradedSeq P) (n : ℕ) :
    IsUnit (momentMatrix P hP n n) :=
  (momentMatrix_diag P hP n) ▸ isUnit_one

/-- Right inverse identity `(polyCoeffMatrix P).ltMul (momentMatrix P hP) = 1`. -/
@[simp]
theorem polyCoeffMatrix_ltMul_momentMatrix {R : Type*} [CommRing R] (P : ℕ → Polynomial R)
    (hP : IsMonicGradedSeq P) :
    (polyCoeffMatrix P).ltMul (momentMatrix P hP) = 1 :=
  self_ltMul_ltInv _ _ _

/-- Left inverse identity `(momentMatrix P hP).ltMul (polyCoeffMatrix P) = 1`. -/
@[simp]
theorem momentMatrix_ltMul_polyCoeffMatrix {R : Type*} [CommRing R] (P : ℕ → Polynomial R)
    (hP : IsMonicGradedSeq P) :
    (momentMatrix P hP).ltMul (polyCoeffMatrix P) = 1 :=
  ltInv_ltMul_self _ _ _

/-- Double-inverse identity `ltInv (momentMatrix P hP) = polyCoeffMatrix P`. -/
@[simp]
theorem ltInv_momentMatrix {R : Type*} [CommRing R] (P : ℕ → Polynomial R)
    (hP : IsMonicGradedSeq P) :
    ltInv (momentMatrix P hP) (isLowerTriangular_momentMatrix P hP)
        (isUnit_momentMatrix_diag P hP) =
      polyCoeffMatrix P :=
  (eq_ltInv_of_ltMul_self_eq_one (isLowerTriangular_momentMatrix P hP)
    (isUnit_momentMatrix_diag P hP) hP.isLowerTriangular_polyCoeffMatrix
    (polyCoeffMatrix_ltMul_momentMatrix P hP)).symm

/-- Monomial expansion `X ^ n = ∑ i ∈ Finset.range (n + 1), momentMatrix P hP n i • P i`. -/
theorem X_pow_eq_sum_momentMatrix_smul {R : Type*} [CommRing R] (P : ℕ → Polynomial R)
    (hP : IsMonicGradedSeq P) (n : ℕ) :
    (Polynomial.X : Polynomial R) ^ n =
      ∑ i ∈ Finset.range (n + 1), momentMatrix P hP n i • P i := by
  ext k
  rw [Polynomial.coeff_X_pow, coeff_finset_sum]
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← polyCoeffMatrix_apply]
  have hmul := congrArg (fun M : Matrix ℕ ℕ R ↦ M n k) (momentMatrix_ltMul_polyCoeffMatrix P hP)
  simpa only [Matrix.ltMul_apply, Matrix.one_apply, eq_comm (a := n) (b := k)] using hmul.symm

/-- Linear independence of any monic degree-graded polynomial sequence. -/
theorem IsMonicGradedSeq.eq_zero_of_sum_smul_eq_zero {R : Type*} [Semiring R]
    {P : ℕ → Polynomial R} (hP : IsMonicGradedSeq P) :
    ∀ {m : ℕ} {c : ℕ → R},
      ∑ j ∈ Finset.range m, c j • P j = 0 → ∀ j < m, c j = 0
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, c, hsum, j, hj => by
    have htop : c m = 0 := by
      have hc := congrArg (fun q : Polynomial R ↦ q.coeff m) hsum
      rw [Polynomial.coeff_zero, Finset.sum_range_succ, Polynomial.coeff_add,
        AddMonoidAlgebra.coeff_smul_apply, (hP m).1, smul_eq_mul, mul_one, coeff_finset_sum] at hc
      have hlow : ∑ i ∈ Finset.range m, (c i • P i).coeff m = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [AddMonoidAlgebra.coeff_smul_apply, (hP i).2 m (Finset.mem_range.mp hi), smul_zero]
      rwa [hlow, zero_add] at hc
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
    · exact htop
    · rw [Finset.sum_range_succ, htop, zero_smul, add_zero] at hsum
      exact hP.eq_zero_of_sum_smul_eq_zero hsum j hlt

/-- Uniqueness of coefficients in a monic degree-graded polynomial basis. -/
theorem IsMonicGradedSeq.eq_of_sum_smul_eq {R : Type*} [Ring R]
    {P : ℕ → Polynomial R} (hP : IsMonicGradedSeq P) {m : ℕ} {c₁ c₂ : ℕ → R}
    (hsum : ∑ j ∈ Finset.range m, c₁ j • P j = ∑ j ∈ Finset.range m, c₂ j • P j) :
    ∀ j < m, c₁ j = c₂ j := fun j hj ↦ by
  have h0 : ∑ i ∈ Finset.range m, (c₁ i - c₂ i) • P i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
  exact sub_eq_zero.mp (hP.eq_zero_of_sum_smul_eq_zero h0 j hj)

/-- **Universal multiplication-by-`X` expansion via the moment production matrix.** -/
theorem X_mul_eq_sum_productionMatrix_momentMatrix {R : Type*} [CommRing R]
    (P : ℕ → Polynomial R) (hP : IsMonicGradedSeq P) (i : ℕ) :
    Polynomial.X * P i =
      ∑ j ∈ Finset.range (i + 2),
        productionMatrix (momentMatrix P hP) (isLowerTriangular_momentMatrix P hP)
          (isUnit_momentMatrix_diag P hP) i j • P j := by
  let M := momentMatrix P hP
  have hM : M.IsLowerTriangular := isLowerTriangular_momentMatrix P hP
  ext k
  rw [coeff_finset_sum]
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, productionMatrix_apply,
    ltInv_momentMatrix, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have hinner :
      ∑ r ∈ Finset.range (i + 1),
          ∑ x ∈ Finset.range (i + 2),
            polyCoeffMatrix P i r * (M (r + 1) x * (P x).coeff k) =
        ∑ r ∈ Finset.range (i + 1),
          polyCoeffMatrix P i r * (if r + 1 = k then 1 else 0) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have hri : r + 2 ≤ i + 2 := by have := Finset.mem_range.mp hr; omega
    have hsub :
        ∑ x ∈ Finset.range (i + 2), M (r + 1) x * (P x).coeff k =
          ∑ x ∈ Finset.range (r + 2), M (r + 1) x * polyCoeffMatrix P x k := by
      symm
      refine Finset.sum_subset (Finset.range_mono hri) fun x _ hx2 ↦ ?_
      simp only [Finset.mem_range, not_lt] at hx2
      rw [hM (OrderDual.toDual_lt_toDual.mpr (by omega)), zero_mul]
    rw [hsub, ← Matrix.ltMul_apply, momentMatrix_ltMul_polyCoeffMatrix, Matrix.one_apply]
  rw [hinner]
  cases k with
  | zero => simp
  | succ s =>
    rw [Polynomial.coeff_X_mul]
    by_cases hsi : s ≤ i
    · rw [Finset.sum_eq_single s]
      · simp
      · intro r _ hrs; rw [ite_eq_right (by omega), mul_zero]
      · intro hs; exact False.elim (hs (Finset.mem_range.mpr (Nat.lt_succ_of_le hsi)))
    · rw [(hP i).2 s (Nat.lt_of_not_ge hsi), Finset.sum_eq_zero]
      intro r hr
      rw [ite_eq_right (by simp only [Finset.mem_range] at hr; omega), mul_zero]

/-- **Row-level multiplication-by-`X` formula for `productionMatrix (momentMatrix P hP)`.** -/
theorem productionMatrix_momentMatrix_row_eq_of_X_mul_eq {R : Type*} [CommRing R]
    {P : ℕ → Polynomial R} (hP : IsMonicGradedSeq P) {i : ℕ} {row : ℕ → R}
    (hrow_zero : ∀ j : ℕ, i + 1 < j → row j = 0)
    (hX : Polynomial.X * P i = ∑ j ∈ Finset.range (i + 2), row j • P j) (j : ℕ) :
    productionMatrix (momentMatrix P hP) (isLowerTriangular_momentMatrix P hP)
        (isUnit_momentMatrix_diag P hP) i j = row j := by
  by_cases hij : j < i + 2
  · exact hP.eq_of_sum_smul_eq
      ((X_mul_eq_sum_productionMatrix_momentMatrix P hP i).symm.trans hX) j hij
  · have hlt : i + 1 < j := by omega
    rw [productionMatrix_eq_zero_of_lt _ _ _ hlt, hrow_zero j hlt]

/-- **Multiplication-by-`X` production-matrix theorem.** -/
theorem productionMatrix_momentMatrix_of_X_mul_eq {R : Type*} [CommRing R]
    {P : ℕ → Polynomial R} (hP : IsMonicGradedSeq P) (B : Matrix ℕ ℕ R)
    (hH : ∀ i j : ℕ, i + 1 < j → B i j = 0)
    (hX : ∀ i : ℕ, Polynomial.X * P i = ∑ j ∈ Finset.range (i + 2), B i j • P j) :
    productionMatrix (momentMatrix P hP) (isLowerTriangular_momentMatrix P hP)
        (isUnit_momentMatrix_diag P hP) = B := by
  ext i j
  exact productionMatrix_momentMatrix_row_eq_of_X_mul_eq hP (hH i) (hX i) j

/-! ### 2. General Constant-Coefficient $d$-Orthogonal Polynomial Sequences (Section 3) -/

/-- Constant-coefficient $d$-orthogonal polynomial sequence `P : ℕ → Polynomial R` determined by
initial polynomials `init : Fin (d + 1) → Polynomial R` and recurrence coefficients
`c : Fin (d + 1) → R`, satisfying
`P_{n + d + 1} = (X - C (c 0)) * P_{n + d} - ∑ j : Fin d, C (c j.succ) * P_{n + d - 1 - j.1}`. -/
noncomputable def dOrthRecSeq {R : Type*} [CommRing R] (d : ℕ) (c : Fin (d + 1) → R)
    (init : Fin (d + 1) → Polynomial R) : ℕ → Polynomial R
  | n =>
    if h : n < d + 1 then init ⟨n, h⟩
    else
      (Polynomial.X - Polynomial.C (c 0)) * dOrthRecSeq d c init (n - 1) -
        ∑ j : Fin d, Polynomial.C (c j.succ) * dOrthRecSeq d c init (n - 2 - j.1)
termination_by n => n
decreasing_by
  · omega
  · omega

/-- Initial condition `dOrthRecSeq d c init n = init ⟨n, hn⟩` for `n < d + 1`. -/
@[simp, grind =]
theorem dOrthRecSeq_of_lt {R : Type*} [CommRing R] (d : ℕ) (c : Fin (d + 1) → R)
    (init : Fin (d + 1) → Polynomial R) {n : ℕ} (hn : n < d + 1) :
    dOrthRecSeq d c init n = init ⟨n, hn⟩ := by
  rw [dOrthRecSeq, dite_eq_left hn]

/-- Constant-coefficient recurrence for `dOrthRecSeq d c init` at index `n + d + 1`. -/
theorem dOrthRecSeq_add_succ {R : Type*} [CommRing R] (d : ℕ) (c : Fin (d + 1) → R)
    (init : Fin (d + 1) → Polynomial R) (n : ℕ) :
    dOrthRecSeq d c init (n + d + 1) =
      (Polynomial.X - Polynomial.C (c 0)) * dOrthRecSeq d c init (n + d) -
        ∑ j : Fin d, Polynomial.C (c j.succ) * dOrthRecSeq d c init (n + d - 1 - j.1) := by
  conv_lhs => rw [dOrthRecSeq]
  rw [dite_eq_right (by omega), Nat.add_sub_cancel]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
    rw [show n + d + 1 - 2 - j.1 = n + d - 1 - j.1 by omega])

/-- Monic degree-gradedness of `dOrthRecSeq d c init` from monic degree-graded initial data. -/
theorem isMonicGradedSeq_dOrthRecSeq {R : Type*} [CommRing R] (d : ℕ) (c : Fin (d + 1) → R)
    {init : Fin (d + 1) → Polynomial R}
    (hinit : ∀ i : Fin (d + 1), (init i).coeff i.1 = 1 ∧ ∀ k : ℕ, i.1 < k → (init i).coeff k = 0) :
    IsMonicGradedSeq (dOrthRecSeq d c init) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < d + 1
    · rw [dOrthRecSeq_of_lt d c init hn]; exact hinit ⟨n, hn⟩
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + d + 1 := ⟨n - (d + 1), by omega⟩
      rw [dOrthRecSeq_add_succ]
      have ih_top := ih (m + d) (by omega)
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [Polynomial.coeff_sub, sub_mul, Polynomial.coeff_sub,
          show m + d + 1 = (m + d) + 1 from rfl, Polynomial.coeff_X_mul, ih_top.1,
          Polynomial.coeff_C_mul, ih_top.2 (m + d + 1) (Nat.lt_succ_self _), mul_zero, sub_zero,
          coeff_finset_sum]
        have hsum0 : ∑ j : Fin d,
            (Polynomial.C (c j.succ) * dOrthRecSeq d c init (m + d - 1 - j.1)).coeff
              (m + d + 1) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [Polynomial.coeff_C_mul,
              (ih (m + d - 1 - j.1) (by omega)).2 (m + d + 1) (by omega), mul_zero]
        rw [hsum0, sub_zero]
      · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Polynomial.coeff_sub, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          ih_top.2 k' (by omega), Polynomial.coeff_C_mul, ih_top.2 (k' + 1) (by omega), mul_zero,
          sub_zero, coeff_finset_sum]
        have hsum0 : ∑ j : Fin d,
            (Polynomial.C (c j.succ) * dOrthRecSeq d c init (m + d - 1 - j.1)).coeff
              (k' + 1) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [Polynomial.coeff_C_mul,
              (ih (m + d - 1 - j.1) (by omega)).2 (k' + 1) (by omega), mul_zero]
        rw [hsum0, sub_zero]

/-- Characteristic denominator `1 + ∑ i : Fin (d + 1), C (c i) * X ^ (i + 1) ∈ R⟦X⟧`. -/
noncomputable def dOrthDenom {R : Type*} [CommRing R] (d : ℕ) (c : Fin (d + 1) → R) : R⟦X⟧ :=
  1 + ∑ i : Fin (d + 1), PowerSeries.C (c i) * PowerSeries.X ^ (i.1 + 1)

/-- Unfolding formula for `dOrthDenom`. -/
theorem dOrthDenom_def {R : Type*} [CommRing R] (d : ℕ) (c : Fin (d + 1) → R) :
    dOrthDenom d c = 1 + ∑ i : Fin (d + 1), PowerSeries.C (c i) * PowerSeries.X ^ (i.1 + 1) :=
  rfl

/-- Constant coefficient of `dOrthDenom d c` is `1`. -/
@[simp, grind =]
theorem constantCoeff_dOrthDenom {R : Type*} [CommRing R] (d : ℕ) (c : Fin (d + 1) → R) :
    PowerSeries.constantCoeff (dOrthDenom d c) = 1 := by
  simp [dOrthDenom_def]

/-- Column-`k` power series `∑ n, ((P n).coeff k) X ^ n` of a polynomial sequence `P`. -/
noncomputable def polyColSeries {R : Type*} [Semiring R] (P : ℕ → Polynomial R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (P n).coeff k

/-- Coefficient extraction for `polyColSeries`. -/
@[simp, grind =]
theorem coeff_polyColSeries {R : Type*} [Semiring R] (P : ℕ → Polynomial R) (k n : ℕ) :
    PowerSeries.coeff n (polyColSeries P k) = (P n).coeff k :=
  PowerSeries.coeff_mk n _

private theorem coeff_dOrthDenom_mul_polyColSeries {R : Type*} [CommRing R] (d : ℕ)
    (c : Fin (d + 1) → R) (P : ℕ → Polynomial R) (k N : ℕ) :
    PowerSeries.coeff N (dOrthDenom d c * polyColSeries P k) =
      (P N).coeff k +
        ∑ i : Fin (d + 1),
          if i.1 + 1 ≤ N then c i * (P (N - (i.1 + 1))).coeff k else 0 := by
  rw [dOrthDenom_def, add_mul, one_mul, map_add, coeff_polyColSeries, Finset.sum_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

/-- Above degree `d`, `dOrthDenom d c * polyColSeries (dOrthRecSeq d c init) k` matches
`X`-multiplication `(X * P (r + d)).coeff k`. -/
theorem coeff_add_succ_dOrthDenom_mul_polyColSeries {R : Type*} [CommRing R] (d : ℕ)
    (c : Fin (d + 1) → R) (init : Fin (d + 1) → Polynomial R) (k r : ℕ) :
    PowerSeries.coeff (r + d + 1)
        (dOrthDenom d c * polyColSeries (dOrthRecSeq d c init) k) =
      (Polynomial.X * dOrthRecSeq d c init (r + d)).coeff k := by
  let P := dOrthRecSeq d c init
  rw [coeff_dOrthDenom_mul_polyColSeries, Fin.sum_univ_succ]
  have h0 : (0 : Fin (d + 1)).1 + 1 ≤ r + d + 1 := by simp
  rw [ite_eq_left h0, show r + d + 1 - ((0 : Fin (d + 1)).1 + 1) = r + d by simp]
  have hrest :
      (∑ j : Fin d,
          if j.succ.1 + 1 ≤ r + d + 1 then c j.succ * (P (r + d + 1 - (j.succ.1 + 1))).coeff k
          else 0) =
        ∑ j : Fin d, (Polynomial.C (c j.succ) * P (r + d - 1 - j.1)).coeff k := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_left (by simp; omega), show r + d + 1 - (j.succ.1 + 1) = r + d - 1 - j.1 by
      simp; omega, Polynomial.coeff_C_mul]
  rw [hrest, ← coeff_finset_sum]
  have hrec : P (r + d + 1) + Polynomial.C (c 0) * P (r + d) +
      ∑ j : Fin d, Polynomial.C (c j.succ) * P (r + d - 1 - j.1) =
        Polynomial.X * P (r + d) := by
    have h := dOrthRecSeq_add_succ d c init r
    change P (r + d + 1) = _ at h
    rw [h]; ring
  simpa only [Polynomial.coeff_add, Polynomial.coeff_C_mul, add_assoc] using
    congrArg (fun q : Polynomial R ↦ q.coeff k) hrec

/-- For `k ≥ d - 1` (`1 ≤ d`), `dOrthDenom d c * polyColSeries P (k + 1) = X * polyColSeries P k`.
-/
theorem dOrthDenom_mul_polyColSeries_succ_of_le {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (c : Fin (d + 1) → R) {init : Fin (d + 1) → Polynomial R}
    (hinit : ∀ i : Fin (d + 1), (init i).coeff i.1 = 1 ∧ ∀ k : ℕ, i.1 < k → (init i).coeff k = 0)
    {k : ℕ} (hk : d - 1 ≤ k) :
    dOrthDenom d c * polyColSeries (dOrthRecSeq d c init) (k + 1) =
      PowerSeries.X * polyColSeries (dOrthRecSeq d c init) k := by
  let P := dOrthRecSeq d c init
  have hP : IsMonicGradedSeq P := isMonicGradedSeq_dOrthRecSeq d c hinit
  ext N
  rcases lt_trichotomy N d with hlt | heq | hgt
  · rw [coeff_dOrthDenom_mul_polyColSeries, (hP N).2 (k + 1) (by omega), zero_add]
    have hsum0 :
        (∑ i : Fin (d + 1),
            if i.1 + 1 ≤ N then c i * (P (N - (i.1 + 1))).coeff (k + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with hi
        · rw [(hP (N - (i.1 + 1))).2 (k + 1) (by omega), mul_zero]
        · rfl
    rw [hsum0]
    cases N with
    | zero => simp
    | succ N' => rw [PowerSeries.coeff_succ_X_mul, coeff_polyColSeries, (hP N').2 k (by omega)]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
    have hNd : N = m + 1 := heq.trans hm
    have hmk0 : m ≤ k := by omega
    rw [hNd, coeff_dOrthDenom_mul_polyColSeries]
    have hsum0 :
        (∑ i : Fin (d + 1),
            if i.1 + 1 ≤ m + 1 then c i * (P (m + 1 - (i.1 + 1))).coeff (k + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with hi
        · rw [(hP (m + 1 - (i.1 + 1))).2 (k + 1) (by omega), mul_zero]
        · rfl
    rw [hsum0, add_zero, PowerSeries.coeff_succ_X_mul, coeff_polyColSeries]
    rcases eq_or_lt_of_le hmk0 with rfl | hmk
    · rw [(hP (m + 1)).1, (hP m).1]
    · rw [(hP (m + 1)).2 (k + 1) (Nat.succ_lt_succ hmk), (hP m).2 k hmk]
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, N = r + d + 1 := ⟨N - (d + 1), by omega⟩
    rw [coeff_add_succ_dOrthDenom_mul_polyColSeries, Polynomial.coeff_X_mul,
      PowerSeries.coeff_succ_X_mul, coeff_polyColSeries]

/-- Order-`(d - 1)` almost-Riordan array realizing `polyCoeffMatrix (dOrthRecSeq d c init)`. -/
noncomputable def dOrthAlmostRiordan {R : Type*} [CommRing R] (d : ℕ)
    (c : Fin (d + 1) → R) (init : Fin (d + 1) → Polynomial R)
    (hinit : ∀ i : Fin (d + 1), (init i).coeff i.1 = 1 ∧ ∀ k : ℕ, i.1 < k → (init i).coeff k = 0) :
    AlmostRiordanArray R (d - 1) where
  cols j := polyColSeries (dOrthRecSeq d c init) j.1
  coeff_lt_cols j n hnj := by
    rw [coeff_polyColSeries]
    exact (isMonicGradedSeq_dOrthRecSeq d c hinit n).2 j.1 hnj
  isUnit_diag_cols j := by
    rw [coeff_polyColSeries, (isMonicGradedSeq_dOrthRecSeq d c hinit j.1).1]
    exact isUnit_one
  core :=
    { g := PowerSeries.mk fun n ↦ (dOrthRecSeq d c init (n + (d - 1))).coeff (d - 1)
      f := PowerSeries.X * PowerSeries.invOfUnit (dOrthDenom d c) 1
      isUnit_constantCoeff_g := by
        rw [PowerSeries.constantCoeff_mk, zero_add,
          (isMonicGradedSeq_dOrthRecSeq d c hinit (d - 1)).1]
        exact isUnit_one
      constantCoeff_f := by simp
      isUnit_coeff_one_f := by
        rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_invOfUnit]
        exact isUnit_one }

/-- Multiplier series `X / dOrthDenom d c` of the embedded Riordan core of `dOrthAlmostRiordan`. -/
@[simp, grind =]
theorem dOrthAlmostRiordan_core_f {R : Type*} [CommRing R] (d : ℕ)
    (c : Fin (d + 1) → R) (init : Fin (d + 1) → Polynomial R)
    (hinit : ∀ i : Fin (d + 1), (init i).coeff i.1 = 1 ∧ ∀ k : ℕ, i.1 < k → (init i).coeff k = 0) :
    (dOrthAlmostRiordan d c init hinit).core.f =
      PowerSeries.X * PowerSeries.invOfUnit (dOrthDenom d c) 1 :=
  rfl

/-- **Section 3 general theorem (almost-Riordan coefficient array).** For every `d ≥ 1`,
`polyCoeffMatrix (dOrthRecSeq d c init)` equals `(dOrthAlmostRiordan d c init hinit).toMatrix`. -/
theorem polyCoeffMatrix_dOrthRecSeq {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (c : Fin (d + 1) → R) (init : Fin (d + 1) → Polynomial R)
    (hinit : ∀ i : Fin (d + 1), (init i).coeff i.1 = 1 ∧ ∀ k : ℕ, i.1 < k → (init i).coeff k = 0) :
    polyCoeffMatrix (dOrthRecSeq d c init) =
      (dOrthAlmostRiordan d c init hinit).toMatrix := by
  let P := dOrthRecSeq d c init
  let A := dOrthAlmostRiordan d c init hinit
  have hP : IsMonicGradedSeq P := isMonicGradedSeq_dOrthRecSeq d c hinit
  have hQinv : PowerSeries.invOfUnit (dOrthDenom d c) 1 * dOrthDenom d c = 1 :=
    PowerSeries.invOfUnit_mul (dOrthDenom d c) 1 (by simp)
  have hcol_pow : ∀ s : ℕ,
      polyColSeries P (s + (d - 1)) = PowerSeries.X ^ (d - 1) * (A.core.g * A.core.f ^ s) := by
    intro s
    induction s with
    | zero =>
      rw [zero_add, pow_zero, mul_one]
      ext n
      rw [coeff_polyColSeries, PowerSeries.coeff_X_pow_mul']
      split_ifs with hn
      · dsimp [A, P, dOrthAlmostRiordan]; rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hn]
      · exact (hP n).2 (d - 1) (Nat.lt_of_not_ge hn)
    | succ s ih =>
      have hmul := congrArg (PowerSeries.invOfUnit (dOrthDenom d c) 1 * ·)
        (dOrthDenom_mul_polyColSeries_succ_of_le hd c hinit (Nat.le_add_left (d - 1) s))
      rw [← mul_assoc, hQinv, one_mul] at hmul
      rw [show s + 1 + (d - 1) = s + (d - 1) + 1 by omega, hmul, ih, pow_succ]
      change PowerSeries.invOfUnit (dOrthDenom d c) 1 *
          (PowerSeries.X * (PowerSeries.X ^ (d - 1) * (A.core.g * A.core.f ^ s))) =
        PowerSeries.X ^ (d - 1) *
          (A.core.g * (A.core.f ^ s * (PowerSeries.X * PowerSeries.invOfUnit (dOrthDenom d c) 1)))
      ring
  ext n k
  by_cases hk : k < d - 1
  · rw [A.toMatrix_apply_of_lt n hk, polyCoeffMatrix_apply]
    dsimp [A, dOrthAlmostRiordan]; rw [coeff_polyColSeries]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hk)
    by_cases hn : n < d - 1
    · rw [A.toMatrix_apply_eq_zero_of_lt_of_le hn (Nat.le_add_left (d - 1) s),
        polyCoeffMatrix_apply, (hP n).2 (s + (d - 1)) (by omega)]
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hn)
      rw [A.toMatrix_apply_add, Combinatorics.RiordanArray.entry_def, polyCoeffMatrix_apply]
      simpa only [coeff_polyColSeries, PowerSeries.coeff_X_pow_mul',
        Nat.le_add_left (d - 1) n', ↓reduceIte, Nat.add_sub_cancel] using
        congrArg (PowerSeries.coeff (n' + (d - 1))) (hcol_pow s)

/-- **Section 3 general theorem (Toeplitz rows of the moment production matrix).** -/
theorem productionMatrix_momentMatrix_dOrthRecSeq_of_ge {R : Type*} [CommRing R] (d : ℕ)
    (c : Fin (d + 1) → R) {init : Fin (d + 1) → Polynomial R}
    (hinit : ∀ i : Fin (d + 1), (init i).coeff i.1 = 1 ∧ ∀ k : ℕ, i.1 < k → (init i).coeff k = 0)
    (n j : ℕ) :
    productionMatrix
        (momentMatrix (dOrthRecSeq d c init) (isMonicGradedSeq_dOrthRecSeq d c hinit))
        (isLowerTriangular_momentMatrix _ _) (isUnit_momentMatrix_diag _ _) (n + d) j =
      if j = n + d + 1 then 1
      else if h : n ≤ j ∧ j ≤ n + d then c ⟨n + d - j, by omega⟩
      else 0 := by
  let P := dOrthRecSeq d c init
  let row : ℕ → R := fun m ↦
    if m = n + d + 1 then 1
    else if h : n ≤ m ∧ m ≤ n + d then c ⟨n + d - m, by omega⟩
    else 0
  change _ = row j
  refine productionMatrix_momentMatrix_row_eq_of_X_mul_eq
    (isMonicGradedSeq_dOrthRecSeq d c hinit) (i := n + d) (row := row) (fun m hm ↦ ?_) ?_ j
  · dsimp [row]; rw [ite_eq_right (by omega), dite_eq_right (by omega)]
  · rw [Finset.sum_range_succ]
    have htop : row (n + d + 1) • P (n + d + 1) = P (n + d + 1) := by simp [row]
    rw [htop]
    have hsplit : n + d + 1 = n + (d + 1) := by omega
    conv_rhs => lhs; rw [hsplit, Finset.sum_range_add]
    have hlow0 : ∑ x ∈ Finset.range n, row x • P x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hlt : x < n := Finset.mem_range.mp hx
        have hr0 : row x = 0 := by
          dsimp [row]; rw [ite_eq_right (by omega), dite_eq_right (by omega)]
        rw [hr0, zero_smul]
    rw [hlow0, zero_add]
    have hmid :
        ∑ x ∈ Finset.range (d + 1), row (n + x) • P (n + x) =
          Polynomial.C (c 0) * P (n + d) +
            ∑ s : Fin d, Polynomial.C (c s.succ) * P (n + d - 1 - s.1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun x ↦ row (n + x) • P (n + x)) (d + 1),
        ← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (d + 1))), Fin.sum_univ_succ]
      have h0 : (Fin.revPerm (0 : Fin (d + 1))).1 = d := by simp
      have hr0 : row (n + (Fin.revPerm (0 : Fin (d + 1))).1) = c 0 := by
        rw [h0]; dsimp [row]
        rw [ite_eq_right (by omega), dite_eq_left ⟨Nat.le_add_right n d, le_rfl⟩]
        congr 1; ext; simp
      rw [hr0, h0, Polynomial.smul_eq_C_mul]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : (Fin.revPerm s.succ).1 = d - 1 - s.1 := by simp [Fin.val_rev]; omega
      have hrs : row (n + (Fin.revPerm s.succ).1) = c s.succ := by
        rw [hs]; dsimp [row]
        rw [ite_eq_right (by omega),
          dite_eq_left ⟨Nat.le_add_right _ _, Nat.add_le_add_left (by omega) n⟩]
        congr 1; ext; simp; omega
      rw [hrs, hs, show n + (d - 1 - s.1) = n + d - 1 - s.1 by omega, Polynomial.smul_eq_C_mul]
    rw [hmid]
    have hrec := dOrthRecSeq_add_succ d c init n
    change P (n + d + 1) = _ at hrec
    rw [hrec]; ring

/-- **Section 3 general theorem (`(d + 2)`-diagonal bandedness).** -/
theorem productionMatrix_momentMatrix_dOrthRecSeq_banded {R : Type*} [CommRing R] (d : ℕ)
    (c : Fin (d + 1) → R) {init : Fin (d + 1) → Polynomial R}
    (hinit : ∀ i : Fin (d + 1), (init i).coeff i.1 = 1 ∧ ∀ k : ℕ, i.1 < k → (init i).coeff k = 0)
    {i j : ℕ} (hband : i + 1 < j ∨ j + d < i) :
    productionMatrix
        (momentMatrix (dOrthRecSeq d c init) (isMonicGradedSeq_dOrthRecSeq d c hinit))
        (isLowerTriangular_momentMatrix _ _) (isUnit_momentMatrix_diag _ _) i j = 0 := by
  rcases hband with hij | hji
  · exact productionMatrix_eq_zero_of_lt _ _ _ hij
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + d := ⟨i - d, by omega⟩
    rw [productionMatrix_momentMatrix_dOrthRecSeq_of_ge d c hinit n j,
      ite_eq_right (by omega), dite_eq_right (by omega)]

private theorem productionMatrix_congr {R : Type*} [CommRing R] {M₁ M₂ : Matrix ℕ ℕ R}
    (h : M₁ = M₂) (hM₁ : M₁.IsLowerTriangular) (hd₁ : ∀ n, IsUnit (M₁ n n))
    (hM₂ : M₂.IsLowerTriangular) (hd₂ : ∀ n, IsUnit (M₂ n n)) :
    productionMatrix M₁ hM₁ hd₁ = productionMatrix M₂ hM₂ hd₂ := by
  subst h; rfl

private theorem polyCoeffMatrix_eq_riordanArray_of_col_eq {R : Type*} [CommRing R]
    {Q num : R⟦X⟧} (hQ : PowerSeries.constantCoeff Q = 1)
    {P : ℕ → Polynomial R} (D : Combinatorics.RiordanArray R)
    (hDg : D.g = num * PowerSeries.invOfUnit Q 1)
    (hDf : D.f = PowerSeries.X * PowerSeries.invOfUnit Q 1)
    (h0 : Q * polyColSeries P 0 = num)
    (hsucc : ∀ k : ℕ, Q * polyColSeries P (k + 1) = PowerSeries.X * polyColSeries P k) :
    polyCoeffMatrix P = D.toMatrix := by
  have hQinv : PowerSeries.invOfUnit Q 1 * Q = 1 :=
    PowerSeries.invOfUnit_mul Q 1 (by simpa using hQ)
  have hcol : ∀ k : ℕ, polyColSeries P k = D.g * D.f ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, mul_one, hDg, ← h0, mul_comm _ (PowerSeries.invOfUnit Q 1), ← mul_assoc,
        hQinv, one_mul]
    | succ k ih =>
      have hm := congrArg (PowerSeries.invOfUnit Q 1 * ·) (hsucc k)
      rw [← mul_assoc, hQinv, one_mul] at hm
      rw [hm, ih, pow_succ, hDf]; ring
  ext n k
  simpa only [polyCoeffMatrix_apply, Combinatorics.RiordanArray.toMatrix_apply,
    Combinatorics.RiordanArray.entry_def, ← coeff_polyColSeries] using
    congrArg (PowerSeries.coeff n) (hcol k)

private theorem productionMatrix_momentMatrix_eq_aSeq_of_eq_riordan {R : Type*} [CommRing R]
    {P : ℕ → Polynomial R} (hP : IsMonicGradedSeq P) {D : Combinatorics.RiordanArray R}
    (hD : polyCoeffMatrix P = D.toMatrix) :
    ∃ a : ℕ → R, ∀ r k : ℕ,
      productionMatrix (momentMatrix P hP) (isLowerTriangular_momentMatrix P hP)
        (isUnit_momentMatrix_diag P hP) r (k + 1) = if k ≤ r then a (r - k) else 0 := by
  have hM : momentMatrix P hP = (D⁻¹).toMatrix :=
    (eq_ltInv_of_ltMul_eq_one hP.isLowerTriangular_polyCoeffMatrix
      hP.isUnit_polyCoeffMatrix_diag (hD ▸ D.toMatrix_mul_inv)).symm
  refine ⟨(D⁻¹).aSeq, fun r k ↦ ?_⟩
  rw [productionMatrix_congr hM _ _ (D⁻¹).isLowerTriangular_toMatrix (D⁻¹).isUnit_entry_diag]
  exact productionMatrix_riordanArray_succ (D⁻¹) r k

/-- Exact entry formula for `productionMatrix (preFussCatalanRiordan R m).toMatrix` (`1 ≤ m`). -/
theorem productionMatrix_preFussCatalanRiordan_natCast (R : Type*) [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) (i j : ℕ) :
    productionMatrix (preFussCatalanRiordan R (m : ℤ)).toMatrix
        (preFussCatalanRiordan R (m : ℤ)).isLowerTriangular_toMatrix
        (preFussCatalanRiordan R (m : ℤ)).isUnit_entry_diag i j =
      match j with
      | 0 => ((m - 1).choose i : R)
      | k + 1 => if k ≤ i then (m.choose (i - k) : R) else 0 := by
  cases j with
  | zero =>
    rw [productionMatrix_riordanArray_zero _ (isNormalized_preFussCatalanRiordan R (m : ℤ)),
      Combinatorics.RiordanArray.zSeq_def, zSeries_preFussCatalanRiordan, coeff_zpow_oneAddXUnit,
      show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, genBinomInt_natCast, Int.cast_natCast]
  | succ k =>
    rw [productionMatrix_riordanArray_succ, Combinatorics.RiordanArray.aSeq_def,
      aSeries_preFussCatalanRiordan, coeff_zpow_oneAddXUnit, genBinomInt_natCast,
      Int.cast_natCast]

/-! ### 3. Section 3 Specializations ($d = 1, 2, 3$) and Source Discrepancy Witnesses -/

private theorem ps_coeff_quartic {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ c₄ : R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.C c₀ + PowerSeries.C c₁ * PowerSeries.X +
        PowerSeries.C c₂ * PowerSeries.X ^ 2 + PowerSeries.C c₃ * PowerSeries.X ^ 3 +
        PowerSeries.C c₄ * PowerSeries.X ^ 4) =
      if k = 0 then c₀ else if k = 1 then c₁ else if k = 2 then c₂
      else if k = 3 then c₃ else if k = 4 then c₄ else 0 := by
  rw [map_add, ps_coeff_cubic, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rcases k with _ | _ | _ | _ | _ | k <;> simp

/-- Proper Riordan array `(num / Q, X / Q)` for power series `num, Q : R⟦X⟧` with
`constantCoeff num = 1`. -/
noncomputable def rationalRiordan {R : Type*} [CommRing R] (num Q : R⟦X⟧)
    (hnum : PowerSeries.constantCoeff num = 1) : Combinatorics.RiordanArray R where
  g := num * PowerSeries.invOfUnit Q 1
  f := PowerSeries.X * PowerSeries.invOfUnit Q 1
  isUnit_constantCoeff_g := by simp [hnum]
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_invOfUnit]
    exact isUnit_one

/-- Column-`0` series of `rationalRiordan num Q`. -/
@[simp, grind =]
theorem rationalRiordan_g {R : Type*} [CommRing R] (num Q : R⟦X⟧)
    (hnum : PowerSeries.constantCoeff num = 1) :
    (rationalRiordan num Q hnum).g = num * PowerSeries.invOfUnit Q 1 := rfl

/-- Multiplier series of `rationalRiordan num Q`. -/
@[simp, grind =]
theorem rationalRiordan_f {R : Type*} [CommRing R] (num Q : R⟦X⟧)
    (hnum : PowerSeries.constantCoeff num = 1) :
    (rationalRiordan num Q hnum).f = PowerSeries.X * PowerSeries.invOfUnit Q 1 := rfl

private theorem monicInit_cubic {R : Type*} [CommRing R] {P : Polynomial R} {d : ℕ} (hd : d ≤ 3)
    (c₀ c₁ c₂ c₃ : R)
    (hP : P = Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₃ * Polynomial.X ^ 3)
    (hdiag : (if d = 0 then c₀ else if d = 1 then c₁ else if d = 2 then c₂ else c₃) = 1)
    (hhi : ∀ k : ℕ, d < k → k ≤ 3 →
      (if k = 0 then c₀ else if k = 1 then c₁ else if k = 2 then c₂ else c₃) = 0) :
    P.coeff d = 1 ∧ ∀ k : ℕ, d < k → P.coeff k = 0 := by
  rw [hP]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [poly_coeff_cubic]
    match d with | 0 | 1 | 2 | 3 => exact hdiag | _ + 4 => omega
  · rw [poly_coeff_cubic]
    by_cases hk3 : k ≤ 3
    · have h := hhi k hk hk3
      match k with | 0 | 1 | 2 | 3 => exact h | _ + 4 => omega
    · simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]

private theorem monicInit_zero {R : Type*} [CommRing R] :
    (1 : Polynomial R).coeff 0 = 1 ∧ ∀ k : ℕ, 0 < k → (1 : Polynomial R).coeff k = 0 :=
  monicInit_cubic (by decide) 1 0 0 0 (by simp) rfl (fun k hk _ ↦ by
    rcases k with _ | _ | _ | _ | k <;> first | rfl | omega)

private theorem monicInit_one {R : Type*} [CommRing R] (α : R) :
    (Polynomial.X - Polynomial.C α).coeff 1 = 1 ∧
      ∀ k : ℕ, 1 < k → (Polynomial.X - Polynomial.C α).coeff k = 0 :=
  monicInit_cubic (by decide) (-α) 1 0 0 (by simp; ring) rfl (fun k hk _ ↦ by
    rcases k with _ | _ | _ | _ | k <;> first | rfl | omega)

private theorem monicInit_two {R : Type*} [CommRing R] (β γ : R) :
    (Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ).coeff 2 = 1 ∧
      ∀ k : ℕ, 2 < k →
        (Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ).coeff k = 0 :=
  monicInit_cubic (by decide) (-γ) (-β) 1 0 (by simp; ring) rfl (fun k hk _ ↦ by
    rcases k with _ | _ | _ | _ | k <;> first | rfl | omega)

private theorem monicInit_three {R : Type*} [CommRing R] (ρ σ τ : R) :
    (Polynomial.X ^ 3 - Polynomial.C ρ * Polynomial.X ^ 2 -
        Polynomial.C σ * Polynomial.X - Polynomial.C τ).coeff 3 = 1 ∧
      ∀ k : ℕ, 3 < k →
        (Polynomial.X ^ 3 - Polynomial.C ρ * Polynomial.X ^ 2 -
          Polynomial.C σ * Polynomial.X - Polynomial.C τ).coeff k = 0 :=
  monicInit_cubic le_rfl (-τ) (-σ) (-ρ) 1 (by simp; ring) rfl (fun _ hk hk3 ↦ by omega)

/-- Initial monic degree-gradedness condition for `dOrthOneSeq`. -/
theorem monicInit_dOrthOne {R : Type*} [CommRing R] (α : R) :
    ∀ i : Fin 2, (![1, Polynomial.X - Polynomial.C α] i).coeff i.1 = 1 ∧
      ∀ k : ℕ, i.1 < k → (![1, Polynomial.X - Polynomial.C α] i).coeff k = 0 := fun i ↦ by
  fin_cases i
  · exact monicInit_zero
  · exact monicInit_one α

/-- Initial monic degree-gradedness condition for `dOrthTwoSeq`. -/
theorem monicInit_dOrthTwo {R : Type*} [CommRing R] (α β γ : R) :
    ∀ i : Fin 3,
      (![1, Polynomial.X - Polynomial.C α,
          Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ] i).coeff i.1 = 1 ∧
        ∀ k : ℕ, i.1 < k →
          (![1, Polynomial.X - Polynomial.C α,
            Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ] i).coeff k = 0 :=
  fun i ↦ by
    fin_cases i
    · exact monicInit_zero
    · exact monicInit_one α
    · exact monicInit_two β γ

/-- Initial monic degree-gradedness condition for `dOrthThreeSeq`. -/
theorem monicInit_dOrthThree {R : Type*} [CommRing R] (α β γ ρ σ τ : R) :
    ∀ i : Fin 4,
      (![1, Polynomial.X - Polynomial.C α,
          Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ,
          Polynomial.X ^ 3 - Polynomial.C ρ * Polynomial.X ^ 2 -
            Polynomial.C σ * Polynomial.X - Polynomial.C τ] i).coeff i.1 = 1 ∧
        ∀ k : ℕ, i.1 < k →
          (![1, Polynomial.X - Polynomial.C α,
            Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ,
            Polynomial.X ^ 3 - Polynomial.C ρ * Polynomial.X ^ 2 -
              Polynomial.C σ * Polynomial.X - Polynomial.C τ] i).coeff k = 0 :=
  fun i ↦ by
    fin_cases i
    · exact monicInit_zero
    · exact monicInit_one α
    · exact monicInit_two β γ
    · exact monicInit_three ρ σ τ

private theorem dOrthDenom_mul_col_zero_eq {R : Type*} [CommRing R] (d : ℕ)
    (c : Fin (d + 1) → R) (init : Fin (d + 1) → Polynomial R) {num : R⟦X⟧}
    (hhi : ∀ r : ℕ, PowerSeries.coeff (r + d + 1) num = 0)
    (hlo : ∀ N : ℕ, N ≤ d →
      PowerSeries.coeff N (dOrthDenom d c * polyColSeries (dOrthRecSeq d c init) 0) =
        PowerSeries.coeff N num) :
    dOrthDenom d c * polyColSeries (dOrthRecSeq d c init) 0 = num := by
  ext N
  by_cases hNd : N ≤ d
  · exact hlo N hNd
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, N = r + d + 1 := ⟨N - (d + 1), by omega⟩
    rw [coeff_add_succ_dOrthDenom_mul_polyColSeries, Polynomial.coeff_X_mul_zero, hhi r]

private theorem dOrthDenom_mul_col_succ_eq {R : Type*} [CommRing R] (d : ℕ)
    (c : Fin (d + 1) → R) (init : Fin (d + 1) → Polynomial R) (k : ℕ)
    (hlo : ∀ N : ℕ, N ≤ d →
      PowerSeries.coeff N (dOrthDenom d c * polyColSeries (dOrthRecSeq d c init) (k + 1)) =
        PowerSeries.coeff N (PowerSeries.X * polyColSeries (dOrthRecSeq d c init) k)) :
    dOrthDenom d c * polyColSeries (dOrthRecSeq d c init) (k + 1) =
      PowerSeries.X * polyColSeries (dOrthRecSeq d c init) k := by
  ext N
  by_cases hNd : N ≤ d
  · exact hlo N hNd
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, N = r + d + 1 := ⟨N - (d + 1), by omega⟩
    rw [coeff_add_succ_dOrthDenom_mul_polyColSeries, Polynomial.coeff_X_mul,
      PowerSeries.coeff_succ_X_mul, coeff_polyColSeries]

/-- Constant-coefficient $1$-orthogonal polynomial sequence. -/
noncomputable def dOrthOneSeq {R : Type*} [CommRing R] (α a b : R) : ℕ → Polynomial R :=
  dOrthRecSeq 1 ![a, b] ![1, Polynomial.X - Polynomial.C α]

/-- Initial polynomial `P_0 = 1` of `dOrthOneSeq`. -/
@[simp, grind =]
theorem dOrthOneSeq_zero {R : Type*} [CommRing R] (α a b : R) :
    dOrthOneSeq α a b 0 = 1 := by simp [dOrthOneSeq]

/-- Initial polynomial `P_1 = X - C α` of `dOrthOneSeq`. -/
@[simp, grind =]
theorem dOrthOneSeq_one {R : Type*} [CommRing R] (α a b : R) :
    dOrthOneSeq α a b 1 = Polynomial.X - Polynomial.C α := by simp [dOrthOneSeq]

/-- Three-term recurrence `P_{n + 2} = (X - C a) * P_{n + 1} - C b * P_n` for `dOrthOneSeq`. -/
theorem dOrthOneSeq_add_two {R : Type*} [CommRing R] (α a b : R) (n : ℕ) :
    dOrthOneSeq α a b (n + 2) =
      (Polynomial.X - Polynomial.C a) * dOrthOneSeq α a b (n + 1) -
        Polynomial.C b * dOrthOneSeq α a b n := by
  simpa [dOrthOneSeq] using
    dOrthRecSeq_add_succ 1 ![a, b] ![1, Polynomial.X - Polynomial.C α] n

/-- `dOrthOneSeq α a b` is monic degree-graded. -/
theorem isMonicGradedSeq_dOrthOneSeq {R : Type*} [CommRing R] (α a b : R) :
    IsMonicGradedSeq (dOrthOneSeq α a b) :=
  isMonicGradedSeq_dOrthRecSeq 1 ![a, b] (monicInit_dOrthOne α)

/-- Proper Riordan array `((1 + (a - α) X) / (1 + a X + b X^2), X / (1 + a X + b X^2))` realizing
`polyCoeffMatrix (dOrthOneSeq α a b)`. -/
noncomputable abbrev dOrthOneRiordan {R : Type*} [CommRing R] (α a b : R) :
    Combinatorics.RiordanArray R :=
  rationalRiordan (1 + PowerSeries.C (a - α) * PowerSeries.X)
    (1 + PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2)
    (by simp)

/-- **Case `d = 1` Riordan coefficient matrix.** -/
theorem polyCoeffMatrix_dOrthOneSeq {R : Type*} [CommRing R] (α a b : R) :
    polyCoeffMatrix (dOrthOneSeq α a b) = (dOrthOneRiordan α a b).toMatrix := by
  have hQ : dOrthDenom 1 (![a, b] : Fin 2 → R) =
      1 + PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 := by
    rw [dOrthDenom_def, Fin.sum_univ_two]; simp [add_assoc]
  have hnum : (1 + PowerSeries.C (a - α) * PowerSeries.X : R⟦X⟧) =
      PowerSeries.C 1 + PowerSeries.C (a - α) * PowerSeries.X +
        PowerSeries.C 0 * PowerSeries.X ^ 2 + PowerSeries.C 0 * PowerSeries.X ^ 3 := by simp
  refine polyCoeffMatrix_eq_riordanArray_of_col_eq
    (Q := 1 + PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2)
    (num := 1 + PowerSeries.C (a - α) * PowerSeries.X) (by simp)
    (dOrthOneRiordan α a b) rfl rfl ?_ (fun k ↦ ?_)
  · rw [← hQ]; dsimp only [dOrthOneSeq]
    refine dOrthDenom_mul_col_zero_eq 1 ![a, b] _ (fun r ↦ ?_) (fun N hN ↦ ?_)
    · rw [hnum, ps_coeff_cubic]; simp
    · rw [hnum, ps_coeff_cubic, coeff_dOrthDenom_mul_polyColSeries, Fin.sum_univ_two]
      rcases N with _ | _ | N
      · simp
      · simp; ring
      · omega
  · rw [← hQ]; dsimp only [dOrthOneSeq]
    exact dOrthDenom_mul_polyColSeries_succ_of_le le_rfl ![a, b] (monicInit_dOrthOne α)
      (Nat.zero_le k)

/-- **Case `d = 1` tridiagonal moment production matrix.** -/
theorem productionMatrix_momentMatrix_dOrthOneSeq {R : Type*} [CommRing R] (α a b : R)
    (i j : ℕ) :
    productionMatrix (momentMatrix (dOrthOneSeq α a b) (isMonicGradedSeq_dOrthOneSeq α a b))
        (isLowerTriangular_momentMatrix _ _) (isUnit_momentMatrix_diag _ _) i j =
      match i with
      | 0 => if j = 0 then α else if j = 1 then 1 else 0
      | m + 1 =>
        if j = m then b else if j = m + 1 then a else if j = m + 2 then 1 else 0 := by
  cases i with
  | zero =>
    refine productionMatrix_momentMatrix_row_eq_of_X_mul_eq (isMonicGradedSeq_dOrthOneSeq α a b)
      (i := 0) (row := fun m ↦ if m = 0 then α else if m = 1 then 1 else 0)
      (fun m hm ↦ by simp [show m ≠ 0 by omega, show m ≠ 1 by omega]) ?_ j
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [Polynomial.smul_eq_C_mul]
  | succ m =>
    dsimp only [dOrthOneSeq]
    rw [productionMatrix_momentMatrix_dOrthRecSeq_of_ge 1 ![a, b] (monicInit_dOrthOne α) m j]
    rcases eq_or_ne j m with h0 | h0
    · rw [h0]; simp [ite_eq_right (by omega : m ≠ m + 1 + 1)]
    · rcases eq_or_ne j (m + 1) with h1 | h1
      · rw [h1]; simp
      · rcases eq_or_ne j (m + 2) with h2 | h2
        · rw [h2]; simp
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2,
            dite_eq_right (by omega)]

/-- Constant-coefficient $2$-orthogonal polynomial sequence. -/
noncomputable def dOrthTwoSeq {R : Type*} [CommRing R] (α β γ a b c : R) : ℕ → Polynomial R :=
  dOrthRecSeq 2 ![a, b, c]
    ![1, Polynomial.X - Polynomial.C α,
      Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ]

/-- Initial polynomial `P_0 = 1` of `dOrthTwoSeq`. -/
@[simp, grind =]
theorem dOrthTwoSeq_zero {R : Type*} [CommRing R] (α β γ a b c : R) :
    dOrthTwoSeq α β γ a b c 0 = 1 := by simp [dOrthTwoSeq]

/-- Initial polynomial `P_1 = X - C α` of `dOrthTwoSeq`. -/
@[simp, grind =]
theorem dOrthTwoSeq_one {R : Type*} [CommRing R] (α β γ a b c : R) :
    dOrthTwoSeq α β γ a b c 1 = Polynomial.X - Polynomial.C α := by simp [dOrthTwoSeq]

/-- Initial polynomial `P_2 = X^2 - C β * X - C γ` of `dOrthTwoSeq`. -/
@[simp, grind =]
theorem dOrthTwoSeq_two {R : Type*} [CommRing R] (α β γ a b c : R) :
    dOrthTwoSeq α β γ a b c 2 =
      Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ := by simp [dOrthTwoSeq]

/-- Four-term recurrence `P_{n + 3} = (X - C a) * P_{n + 2} - C b * P_{n + 1} - C c * P_n`. -/
theorem dOrthTwoSeq_add_three {R : Type*} [CommRing R] (α β γ a b c : R) (n : ℕ) :
    dOrthTwoSeq α β γ a b c (n + 3) =
      (Polynomial.X - Polynomial.C a) * dOrthTwoSeq α β γ a b c (n + 2) -
        Polynomial.C b * dOrthTwoSeq α β γ a b c (n + 1) -
        Polynomial.C c * dOrthTwoSeq α β γ a b c n := by
  have h := dOrthRecSeq_add_succ 2 ![a, b, c]
    ![1, Polynomial.X - Polynomial.C α,
      Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ] n
  rw [Fin.sum_univ_two] at h
  simpa [dOrthTwoSeq, sub_sub] using h

/-- `dOrthTwoSeq α β γ a b c` is monic degree-graded. -/
theorem isMonicGradedSeq_dOrthTwoSeq {R : Type*} [CommRing R] (α β γ a b c : R) :
    IsMonicGradedSeq (dOrthTwoSeq α β γ a b c) :=
  isMonicGradedSeq_dOrthRecSeq 2 ![a, b, c] (monicInit_dOrthTwo α β γ)

/-- First-order almost-Riordan array (`FirstOrderAlmostRiordan R`) realizing
`polyCoeffMatrix (dOrthTwoSeq α β γ a b c)`. -/
noncomputable def dOrthTwoAlmostRiordan {R : Type*} [CommRing R] (α β γ a b c : R) :
    FirstOrderAlmostRiordan R :=
  dOrthAlmostRiordan 2 ![a, b, c]
    ![1, Polynomial.X - Polynomial.C α,
      Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ]
    (monicInit_dOrthTwo α β γ)

/-- **Case `d = 2` first-order almost-Riordan coefficient array.** -/
theorem polyCoeffMatrix_dOrthTwoSeq_almostRiordan {R : Type*} [CommRing R] (α β γ a b c : R) :
    polyCoeffMatrix (dOrthTwoSeq α β γ a b c) =
      (dOrthTwoAlmostRiordan α β γ a b c).toMatrix :=
  polyCoeffMatrix_dOrthRecSeq (by decide) ![a, b, c] _ (monicInit_dOrthTwo α β γ)

/-- **Case `d = 2` exact $4$-diagonal moment production matrix.** -/
theorem productionMatrix_momentMatrix_dOrthTwoSeq {R : Type*} [CommRing R] (α β γ a b c : R)
    (i j : ℕ) :
    productionMatrix
        (momentMatrix (dOrthTwoSeq α β γ a b c) (isMonicGradedSeq_dOrthTwoSeq α β γ a b c))
        (isLowerTriangular_momentMatrix _ _) (isUnit_momentMatrix_diag _ _) i j =
      match i with
      | 0 => if j = 0 then α else if j = 1 then 1 else 0
      | 1 => if j = 0 then α * (β - α) + γ else if j = 1 then β - α else if j = 2 then 1 else 0
      | m + 2 =>
        if j = m then c else if j = m + 1 then b else if j = m + 2 then a
        else if j = m + 3 then 1 else 0 := by
  rcases i with _ | _ | m
  · refine productionMatrix_momentMatrix_row_eq_of_X_mul_eq
      (isMonicGradedSeq_dOrthTwoSeq α β γ a b c) (i := 0)
      (row := fun s ↦ if s = 0 then α else if s = 1 then 1 else 0)
      (fun s hs ↦ by simp [show s ≠ 0 by omega, show s ≠ 1 by omega]) ?_ j
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [Polynomial.smul_eq_C_mul]
  · refine productionMatrix_momentMatrix_row_eq_of_X_mul_eq
      (isMonicGradedSeq_dOrthTwoSeq α β γ a b c) (i := 1)
      (row := fun s ↦
        if s = 0 then α * (β - α) + γ else if s = 1 then β - α else if s = 2 then 1 else 0)
      (fun s hs ↦ by simp [show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega]) ?_ j
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Polynomial.smul_eq_C_mul, map_add, map_sub, map_mul]; ring
  · dsimp only [dOrthTwoSeq]
    rw [productionMatrix_momentMatrix_dOrthRecSeq_of_ge 2 ![a, b, c] (monicInit_dOrthTwo α β γ) m j]
    rcases eq_or_ne j m with h0 | h0
    · rw [h0]; simp [ite_eq_right (by omega : m ≠ m + 2 + 1)]
    · rcases eq_or_ne j (m + 1) with h1 | h1
      · rw [h1]; simp
      · rcases eq_or_ne j (m + 2) with h2 | h2
        · rw [h2]; simp
        · rcases eq_or_ne j (m + 3) with h3 | h3
          · rw [h3]; simp
          · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
              ite_eq_right h3, dite_eq_right (by omega)]

/-- Proper Riordan array obtained from `dOrthTwoSeq` when `β - α = a`. -/
noncomputable abbrev dOrthTwoRiordan {R : Type*} [CommRing R] (α γ a b c : R) :
    Combinatorics.RiordanArray R :=
  rationalRiordan
    (1 + PowerSeries.C (a - α) * PowerSeries.X + PowerSeries.C (b - a * α - γ) * PowerSeries.X ^ 2)
    (1 + PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 +
      PowerSeries.C c * PowerSeries.X ^ 3)
    (by simp)

/-- **Case `d = 2` Riordan reduction formula.** -/
theorem polyCoeffMatrix_dOrthTwoSeq_eq_riordan_of_sub_eq {R : Type*} [CommRing R]
    {α β γ a b c : R} (hβα : β - α = a) :
    polyCoeffMatrix (dOrthTwoSeq α β γ a b c) = (dOrthTwoRiordan α γ a b c).toMatrix := by
  have hQ : dOrthDenom 2 (![a, b, c] : Fin 3 → R) =
      1 + PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 +
        PowerSeries.C c * PowerSeries.X ^ 3 := by
    rw [dOrthDenom_def, Fin.sum_univ_three]; simp [add_assoc]
  have hnum : (1 + PowerSeries.C (a - α) * PowerSeries.X +
        PowerSeries.C (b - a * α - γ) * PowerSeries.X ^ 2 : R⟦X⟧) =
      PowerSeries.C 1 + PowerSeries.C (a - α) * PowerSeries.X +
        PowerSeries.C (b - a * α - γ) * PowerSeries.X ^ 2 +
        PowerSeries.C 0 * PowerSeries.X ^ 3 := by simp
  refine polyCoeffMatrix_eq_riordanArray_of_col_eq
    (Q := 1 + PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 +
      PowerSeries.C c * PowerSeries.X ^ 3)
    (num := 1 + PowerSeries.C (a - α) * PowerSeries.X +
      PowerSeries.C (b - a * α - γ) * PowerSeries.X ^ 2) (by simp)
    (dOrthTwoRiordan α γ a b c) rfl rfl ?_ (fun k ↦ ?_)
  · rw [← hQ]; dsimp only [dOrthTwoSeq]
    refine dOrthDenom_mul_col_zero_eq 2 ![a, b, c] _ (fun r ↦ ?_) (fun N hN ↦ ?_)
    · rw [hnum, ps_coeff_cubic]
      simp [show r + 2 + 1 ≠ 2 by omega]
    · rw [hnum, ps_coeff_cubic, coeff_dOrthDenom_mul_polyColSeries, Fin.sum_univ_three]
      rcases N with _ | _ | _ | N
      · simp
      · simp; ring
      · simp; ring
      · omega
  · rw [← hQ]; dsimp only [dOrthTwoSeq]
    cases k with
    | zero =>
      refine dOrthDenom_mul_col_succ_eq 2 ![a, b, c] _ 0 fun N hN ↦ ?_
      rw [coeff_dOrthDenom_mul_polyColSeries, Fin.sum_univ_three]
      rcases N with _ | _ | _ | N
      · simp [Polynomial.coeff_one]
      · simp [Polynomial.coeff_one, Polynomial.coeff_X]
      · simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        linear_combination -hβα
      · omega
    | succ k =>
      exact dOrthDenom_mul_polyColSeries_succ_of_le (by decide) ![a, b, c]
        (monicInit_dOrthTwo α β γ) (Nat.succ_pos k)

/-- **Case `d = 2` necessary and sufficient condition for Riordan reduction.**
-/
theorem exists_riordanArray_polyCoeffMatrix_dOrthTwoSeq_iff {R : Type*} [CommRing R]
    (α β γ a b c : R) :
    (∃ D : Combinatorics.RiordanArray R,
        polyCoeffMatrix (dOrthTwoSeq α β γ a b c) = D.toMatrix) ↔
      β - α = a := by
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨aSeq, ha⟩ := productionMatrix_momentMatrix_eq_aSeq_of_eq_riordan
      (isMonicGradedSeq_dOrthTwoSeq α β γ a b c) hD
    have h11 := ha 1 0; have h22 := ha 2 1
    rw [productionMatrix_momentMatrix_dOrthTwoSeq] at h11 h22
    simp only [zero_le, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      show (1 : ℕ) ≤ 2 by decide, show (2 : ℕ) - 1 = 1 by decide,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] at h11 h22
    exact h11.trans h22.symm
  · intro h
    exact ⟨dOrthTwoRiordan α γ a b c, polyCoeffMatrix_dOrthTwoSeq_eq_riordan_of_sub_eq h⟩

/-- Constant-coefficient $3$-orthogonal polynomial sequence. -/
noncomputable def dOrthThreeSeq {R : Type*} [CommRing R] (α β γ ρ σ τ a b c d : R) :
    ℕ → Polynomial R :=
  dOrthRecSeq 3 ![a, b, c, d]
    ![1, Polynomial.X - Polynomial.C α,
      Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ,
      Polynomial.X ^ 3 - Polynomial.C ρ * Polynomial.X ^ 2 -
        Polynomial.C σ * Polynomial.X - Polynomial.C τ]

/-- Initial polynomial `P_0 = 1` of `dOrthThreeSeq`. -/
@[simp, grind =]
theorem dOrthThreeSeq_zero {R : Type*} [CommRing R] (α β γ ρ σ τ a b c d : R) :
    dOrthThreeSeq α β γ ρ σ τ a b c d 0 = 1 := by simp [dOrthThreeSeq]

/-- Initial polynomial `P_1 = X - C α` of `dOrthThreeSeq`. -/
@[simp, grind =]
theorem dOrthThreeSeq_one {R : Type*} [CommRing R] (α β γ ρ σ τ a b c d : R) :
    dOrthThreeSeq α β γ ρ σ τ a b c d 1 = Polynomial.X - Polynomial.C α := by simp [dOrthThreeSeq]

/-- Initial polynomial `P_2 = X^2 - C β * X - C γ` of `dOrthThreeSeq`. -/
@[simp, grind =]
theorem dOrthThreeSeq_two {R : Type*} [CommRing R] (α β γ ρ σ τ a b c d : R) :
    dOrthThreeSeq α β γ ρ σ τ a b c d 2 =
      Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ := by
  simp [dOrthThreeSeq]

/-- Initial polynomial `P_3 = X^3 - C ρ * X^2 - C σ * X - C τ` of `dOrthThreeSeq`. -/
@[simp, grind =]
theorem dOrthThreeSeq_three {R : Type*} [CommRing R] (α β γ ρ σ τ a b c d : R) :
    dOrthThreeSeq α β γ ρ σ τ a b c d 3 =
      Polynomial.X ^ 3 - Polynomial.C ρ * Polynomial.X ^ 2 -
        Polynomial.C σ * Polynomial.X - Polynomial.C τ := by
  simp [dOrthThreeSeq]

/-- Five-term recurrence for `dOrthThreeSeq`. -/
theorem dOrthThreeSeq_add_four {R : Type*} [CommRing R] (α β γ ρ σ τ a b c d : R) (n : ℕ) :
    dOrthThreeSeq α β γ ρ σ τ a b c d (n + 4) =
      (Polynomial.X - Polynomial.C a) * dOrthThreeSeq α β γ ρ σ τ a b c d (n + 3) -
        Polynomial.C b * dOrthThreeSeq α β γ ρ σ τ a b c d (n + 2) -
        Polynomial.C c * dOrthThreeSeq α β γ ρ σ τ a b c d (n + 1) -
        Polynomial.C d * dOrthThreeSeq α β γ ρ σ τ a b c d n := by
  have h := dOrthRecSeq_add_succ 3 ![a, b, c, d]
    ![1, Polynomial.X - Polynomial.C α,
      Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ,
      Polynomial.X ^ 3 - Polynomial.C ρ * Polynomial.X ^ 2 -
        Polynomial.C σ * Polynomial.X - Polynomial.C τ] n
  rw [Fin.sum_univ_three] at h
  simpa [dOrthThreeSeq, sub_sub, add_assoc] using h

/-- `dOrthThreeSeq α β γ ρ σ τ a b c d` is monic degree-graded. -/
theorem isMonicGradedSeq_dOrthThreeSeq {R : Type*} [CommRing R] (α β γ ρ σ τ a b c d : R) :
    IsMonicGradedSeq (dOrthThreeSeq α β γ ρ σ τ a b c d) :=
  isMonicGradedSeq_dOrthRecSeq 3 ![a, b, c, d] (monicInit_dOrthThree α β γ ρ σ τ)

/-- Second-order almost-Riordan array (`SecondOrderAlmostRiordan R`) realizing
`polyCoeffMatrix (dOrthThreeSeq α β γ ρ σ τ a b c d)`. -/
noncomputable def dOrthThreeAlmostRiordan {R : Type*} [CommRing R] (α β γ ρ σ τ a b c d : R) :
    SecondOrderAlmostRiordan R :=
  dOrthAlmostRiordan 3 ![a, b, c, d]
    ![1, Polynomial.X - Polynomial.C α,
      Polynomial.X ^ 2 - Polynomial.C β * Polynomial.X - Polynomial.C γ,
      Polynomial.X ^ 3 - Polynomial.C ρ * Polynomial.X ^ 2 -
        Polynomial.C σ * Polynomial.X - Polynomial.C τ]
    (monicInit_dOrthThree α β γ ρ σ τ)

/-- **Case `d = 3` second-order almost-Riordan coefficient array.** -/
theorem polyCoeffMatrix_dOrthThreeSeq_almostRiordan {R : Type*} [CommRing R]
    (α β γ ρ σ τ a b c d : R) :
    polyCoeffMatrix (dOrthThreeSeq α β γ ρ σ τ a b c d) =
      (dOrthThreeAlmostRiordan α β γ ρ σ τ a b c d).toMatrix :=
  polyCoeffMatrix_dOrthRecSeq (by decide) ![a, b, c, d] _ (monicInit_dOrthThree α β γ ρ σ τ)

/-- **Case `d = 3` exact $5$-diagonal moment production matrix.** -/
theorem productionMatrix_momentMatrix_dOrthThreeSeq {R : Type*} [CommRing R]
    (α β γ ρ σ τ a b c d : R) (i j : ℕ) :
    productionMatrix
        (momentMatrix (dOrthThreeSeq α β γ ρ σ τ a b c d)
          (isMonicGradedSeq_dOrthThreeSeq α β γ ρ σ τ a b c d))
        (isLowerTriangular_momentMatrix _ _) (isUnit_momentMatrix_diag _ _) i j =
      match i with
      | 0 => if j = 0 then α else if j = 1 then 1 else 0
      | 1 => if j = 0 then α * (β - α) + γ else if j = 1 then β - α else if j = 2 then 1 else 0
      | 2 =>
        if j = 0 then -α * (β * (β - ρ) + γ - σ) - γ * (β - ρ) + τ
        else if j = 1 then β * (ρ - β) - γ + σ
        else if j = 2 then ρ - β
        else if j = 3 then 1 else 0
      | m + 3 =>
        if j = m then d else if j = m + 1 then c else if j = m + 2 then b
        else if j = m + 3 then a else if j = m + 4 then 1 else 0 := by
  rcases i with _ | _ | _ | m
  · refine productionMatrix_momentMatrix_row_eq_of_X_mul_eq
      (isMonicGradedSeq_dOrthThreeSeq α β γ ρ σ τ a b c d) (i := 0)
      (row := fun s ↦ if s = 0 then α else if s = 1 then 1 else 0)
      (fun s hs ↦ by simp [show s ≠ 0 by omega, show s ≠ 1 by omega]) ?_ j
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [Polynomial.smul_eq_C_mul]
  · refine productionMatrix_momentMatrix_row_eq_of_X_mul_eq
      (isMonicGradedSeq_dOrthThreeSeq α β γ ρ σ τ a b c d) (i := 1)
      (row := fun s ↦
        if s = 0 then α * (β - α) + γ else if s = 1 then β - α else if s = 2 then 1 else 0)
      (fun s hs ↦ by simp [show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega]) ?_ j
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Polynomial.smul_eq_C_mul, map_add, map_sub, map_mul]; ring
  · refine productionMatrix_momentMatrix_row_eq_of_X_mul_eq
      (isMonicGradedSeq_dOrthThreeSeq α β γ ρ σ τ a b c d) (i := 2)
      (row := fun s ↦
        if s = 0 then -α * (β * (β - ρ) + γ - σ) - γ * (β - ρ) + τ
        else if s = 1 then β * (ρ - β) - γ + σ
        else if s = 2 then ρ - β
        else if s = 3 then 1 else 0)
      (fun s hs ↦ by
        simp [show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega, show s ≠ 3 by omega])
      ?_ j
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Polynomial.smul_eq_C_mul, map_add, map_sub, map_mul, map_neg]; ring
  · dsimp only [dOrthThreeSeq]
    rw [productionMatrix_momentMatrix_dOrthRecSeq_of_ge 3 ![a, b, c, d]
      (monicInit_dOrthThree α β γ ρ σ τ) m j]
    rcases eq_or_ne j m with h0 | h0
    · rw [h0]; simp [ite_eq_right (by omega : m ≠ m + 3 + 1)]
    · rcases eq_or_ne j (m + 1) with h1 | h1
      · rw [h1]; simp
      · rcases eq_or_ne j (m + 2) with h2 | h2
        · rw [h2]; simp
        · rcases eq_or_ne j (m + 3) with h3 | h3
          · rw [h3]; simp
          · rcases eq_or_ne j (m + 4) with h4 | h4
            · rw [h4]; simp
            · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
                ite_eq_right h4, ite_eq_right h4, dite_eq_right (by omega)]

/-- Proper Riordan array obtained from `dOrthThreeSeq` when `β - α = a`, `ρ - β = a`, and
`β * (ρ - β) - γ + σ = b`. -/
noncomputable abbrev dOrthThreeRiordan {R : Type*} [CommRing R] (α γ τ a b c d : R) :
    Combinatorics.RiordanArray R :=
  rationalRiordan
    (1 + PowerSeries.C (a - α) * PowerSeries.X + PowerSeries.C (b - a * α - γ) * PowerSeries.X ^ 2 +
      PowerSeries.C (c - b * α - a * γ - τ) * PowerSeries.X ^ 3)
    (1 + PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 +
      PowerSeries.C c * PowerSeries.X ^ 3 + PowerSeries.C d * PowerSeries.X ^ 4)
    (by simp)

/-- **Case `d = 3` Riordan reduction formula.** -/
theorem polyCoeffMatrix_dOrthThreeSeq_eq_riordan {R : Type*} [CommRing R]
    {α β γ ρ σ τ a b c d : R} (hβα : β - α = a) (hρβ : ρ - β = a)
    (hσ : β * (ρ - β) - γ + σ = b) :
    polyCoeffMatrix (dOrthThreeSeq α β γ ρ σ τ a b c d) =
      (dOrthThreeRiordan α γ τ a b c d).toMatrix := by
  have hQ : dOrthDenom 3 (![a, b, c, d] : Fin 4 → R) =
      1 + PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 +
        PowerSeries.C c * PowerSeries.X ^ 3 + PowerSeries.C d * PowerSeries.X ^ 4 := by
    rw [dOrthDenom_def, Fin.sum_univ_four]; simp [add_assoc]
  have hnum : (1 + PowerSeries.C (a - α) * PowerSeries.X +
        PowerSeries.C (b - a * α - γ) * PowerSeries.X ^ 2 +
        PowerSeries.C (c - b * α - a * γ - τ) * PowerSeries.X ^ 3 : R⟦X⟧) =
      PowerSeries.C 1 + PowerSeries.C (a - α) * PowerSeries.X +
        PowerSeries.C (b - a * α - γ) * PowerSeries.X ^ 2 +
        PowerSeries.C (c - b * α - a * γ - τ) * PowerSeries.X ^ 3 := by simp
  refine polyCoeffMatrix_eq_riordanArray_of_col_eq
    (Q := 1 + PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 +
      PowerSeries.C c * PowerSeries.X ^ 3 + PowerSeries.C d * PowerSeries.X ^ 4)
    (num := 1 + PowerSeries.C (a - α) * PowerSeries.X +
      PowerSeries.C (b - a * α - γ) * PowerSeries.X ^ 2 +
      PowerSeries.C (c - b * α - a * γ - τ) * PowerSeries.X ^ 3) (by simp)
    (dOrthThreeRiordan α γ τ a b c d) rfl rfl ?_ (fun k ↦ ?_)
  · rw [← hQ]; dsimp only [dOrthThreeSeq]
    refine dOrthDenom_mul_col_zero_eq 3 ![a, b, c, d] _ (fun r ↦ ?_) (fun N hN ↦ ?_)
    · rw [hnum, ps_coeff_cubic]
      simp [show r + 3 + 1 ≠ 2 by omega, show r + 3 + 1 ≠ 3 by omega]
    · rw [hnum, ps_coeff_cubic, coeff_dOrthDenom_mul_polyColSeries, Fin.sum_univ_four]
      rcases N with _ | _ | _ | _ | N
      · simp
      · simp; ring
      · simp; ring
      · simp; ring
      · omega
  · rw [← hQ]; dsimp only [dOrthThreeSeq]
    rcases k with _ | _ | k
    · refine dOrthDenom_mul_col_succ_eq 3 ![a, b, c, d] _ 0 fun N hN ↦ ?_
      rw [coeff_dOrthDenom_mul_polyColSeries, Fin.sum_univ_four]
      rcases N with _ | _ | _ | _ | N
      · simp [Polynomial.coeff_one]
      · simp [Polynomial.coeff_one, Polynomial.coeff_X]
      · simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        linear_combination -hβα
      · simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        linear_combination β * hρβ - hσ
      · omega
    · refine dOrthDenom_mul_col_succ_eq 3 ![a, b, c, d] _ 1 fun N hN ↦ ?_
      rw [coeff_dOrthDenom_mul_polyColSeries, Fin.sum_univ_four]
      rcases N with _ | _ | _ | _ | N
      · simp [Polynomial.coeff_one]
      · simp [Polynomial.coeff_one, Polynomial.coeff_X]
      · simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      · simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        linear_combination -hρβ
      · omega
    · exact dOrthDenom_mul_polyColSeries_succ_of_le (by decide) ![a, b, c, d]
        (monicInit_dOrthThree α β γ ρ σ τ) (Nat.le_add_left 2 k)

/-- **Case `d = 3` necessary and sufficient condition for Riordan reduction.**
-/
theorem exists_riordanArray_polyCoeffMatrix_dOrthThreeSeq_iff {R : Type*} [CommRing R]
    (α β γ ρ σ τ a b c d : R) :
    (∃ D : Combinatorics.RiordanArray R,
        polyCoeffMatrix (dOrthThreeSeq α β γ ρ σ τ a b c d) = D.toMatrix) ↔
      β - α = a ∧ ρ - β = a ∧ β * (ρ - β) - γ + σ = b := by
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨aSeq, ha⟩ := productionMatrix_momentMatrix_eq_aSeq_of_eq_riordan
      (isMonicGradedSeq_dOrthThreeSeq α β γ ρ σ τ a b c d) hD
    have h11 := ha 1 0; have h22 := ha 2 1; have h33 := ha 3 2
    have h21 := ha 2 0; have h32 := ha 3 1
    rw [productionMatrix_momentMatrix_dOrthThreeSeq] at h11 h22 h33 h21 h32
    simp only [zero_le, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
      show (1 : ℕ) ≤ 2 by decide, show (2 : ℕ) - 1 = 1 by decide,
      show (2 : ℕ) ≤ 3 by decide, show (1 : ℕ) ≤ 3 by decide,
      show (3 : ℕ) - 1 = 2 by decide] at h11 h22 h33 h21 h32
    exact ⟨h11.trans h33.symm, h22.trans h33.symm, h21.trans h32.symm⟩
  · rintro ⟨hβα, hρβ, hσ⟩
    exact ⟨dOrthThreeRiordan α γ τ a b c d,
      polyCoeffMatrix_dOrthThreeSeq_eq_riordan hβα hρβ hσ⟩

/-- **Source erratum witness for the `(1, 0)` moment production entry** on the `r = 3` family. -/
theorem erratum_lines_300_313_326_int :
    let a : ℤ := 3; let b : ℤ := 3; let c : ℤ := 1
    let α : ℤ := 1; let β : ℤ := 4; let γ : ℤ := -1
    β - α = a ∧
      productionMatrix
          (momentMatrix (dOrthTwoSeq α β γ a b c) (isMonicGradedSeq_dOrthTwoSeq α β γ a b c))
          (isLowerTriangular_momentMatrix _ _) (isUnit_momentMatrix_diag _ _) 1 0 = 2 ∧
      productionMatrix
          (momentMatrix (dOrthTwoSeq α β γ a b c) (isMonicGradedSeq_dOrthTwoSeq α β γ a b c))
          (isLowerTriangular_momentMatrix _ _) (isUnit_momentMatrix_diag _ _) 1 0 ≠ α * (β - α) ∧
      productionMatrix
          (momentMatrix (dOrthTwoSeq α β γ a b c) (isMonicGradedSeq_dOrthTwoSeq α β γ a b c))
          (isLowerTriangular_momentMatrix _ _) (isUnit_momentMatrix_diag _ _) 1 0 ≠ a * α := by
  simp only [productionMatrix_momentMatrix_dOrthTwoSeq]; decide

/-- **Source erratum witness for the `d = 2` Riordan reduction numerator and denominator** on the
`r = 3` family. -/
theorem erratum_line_320_int :
    let Q : ℤ⟦X⟧ :=
      1 + PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.C (3 : ℤ) * PowerSeries.X ^ 2 +
        PowerSeries.C (1 : ℤ) * PowerSeries.X ^ 3
    Q * (dOrthTwoRiordan (1 : ℤ) (-1) 3 3 1).g = 1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 ∧
      Q * (dOrthTwoRiordan (1 : ℤ) (-1) 3 3 1).g ≠
        1 - (3 - 1) * PowerSeries.X - (3 - 3 * 1) * PowerSeries.X ^ 2 ∧
      Q ≠ 1 + 3 * PowerSeries.X + 3 * PowerSeries.X ^ 2 + 1 * PowerSeries.X ^ 2 := by
  intro Q
  have hQ : Q * PowerSeries.invOfUnit Q 1 = 1 := PowerSeries.mul_invOfUnit Q 1 (by simp [Q])
  have hg : Q * (dOrthTwoRiordan (1 : ℤ) (-1) 3 3 1).g =
      1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [dOrthTwoRiordan, rationalRiordan_g, mul_left_comm, hQ, mul_one]; simp
  refine ⟨hg, ?_, ?_⟩
  · intro h
    have hc := congrArg (PowerSeries.coeff 1) (hg.symm.trans h)
    have hL : (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 : ℤ⟦X⟧) =
        PowerSeries.C 1 + PowerSeries.C 2 * PowerSeries.X +
          PowerSeries.C 1 * PowerSeries.X ^ 2 + PowerSeries.C 0 * PowerSeries.X ^ 3 := by simp
    have hR : (1 - (3 - 1) * PowerSeries.X - (3 - 3 * 1) * PowerSeries.X ^ 2 : ℤ⟦X⟧) =
        PowerSeries.C 1 + PowerSeries.C (-2) * PowerSeries.X +
          PowerSeries.C 0 * PowerSeries.X ^ 2 + PowerSeries.C 0 * PowerSeries.X ^ 3 := by
      simp; ring
    rw [hL, hR, ps_coeff_cubic, ps_coeff_cubic] at hc; norm_num at hc
  · intro h
    have hc := congrArg (PowerSeries.coeff 3) h
    have hL : Q = PowerSeries.C 1 + PowerSeries.C 3 * PowerSeries.X +
        PowerSeries.C 3 * PowerSeries.X ^ 2 + PowerSeries.C 1 * PowerSeries.X ^ 3 := by simp [Q]
    have hR : (1 + 3 * PowerSeries.X + 3 * PowerSeries.X ^ 2 + 1 * PowerSeries.X ^ 2 : ℤ⟦X⟧) =
        PowerSeries.C 1 + PowerSeries.C 3 * PowerSeries.X +
          PowerSeries.C 4 * PowerSeries.X ^ 2 + PowerSeries.C 0 * PowerSeries.X ^ 3 := by
      simp; ring
    rw [hL, hR, ps_coeff_cubic, ps_coeff_cubic] at hc; norm_num at hc

/-- **Source erratum witness for the `d = 3` Riordan reduction numerator** on the `r = 4` family. -/
theorem erratum_line_334_int :
    let a : ℤ := 4; let b : ℤ := 6; let c : ℤ := 4; let d : ℤ := 1
    let α : ℤ := 1; let β : ℤ := 5; let γ : ℤ := -1
    let ρ : ℤ := 9; let σ : ℤ := -15; let τ : ℤ := 1
    let Q : ℤ⟦X⟧ :=
      1 + PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 +
        PowerSeries.C c * PowerSeries.X ^ 3 + PowerSeries.C d * PowerSeries.X ^ 4
    (β - α = a ∧ ρ - β = a ∧ β * (ρ - β) - γ + σ = b) ∧
      Q * (dOrthThreeRiordan α γ τ a b c d).g = (1 + PowerSeries.X : ℤ⟦X⟧) ^ 3 ∧
      Q * (dOrthThreeRiordan α γ τ a b c d).g ≠
        1 - PowerSeries.C (α - a) * PowerSeries.X -
          PowerSeries.C (a * α - β + γ) * PowerSeries.X ^ 2 +
          PowerSeries.C (b * α + c - τ) * PowerSeries.X ^ 3 -
          PowerSeries.C γ * PowerSeries.X ^ 4 := by
  intro a b c d α β γ ρ σ τ Q
  have hQ : Q * PowerSeries.invOfUnit Q 1 = 1 := PowerSeries.mul_invOfUnit Q 1 (by simp [Q])
  have hg : Q * (dOrthThreeRiordan α γ τ a b c d).g = (1 + PowerSeries.X : ℤ⟦X⟧) ^ 3 := by
    rw [dOrthThreeRiordan, rationalRiordan_g, mul_left_comm, hQ, mul_one]
    dsimp [a, b, c, α, γ, τ]; simp; ring
  refine ⟨by decide, hg, ?_⟩
  intro h
  have hc := congrArg (PowerSeries.coeff 4) (hg.symm.trans h)
  have hL : (1 + PowerSeries.X : ℤ⟦X⟧) ^ 3 =
      PowerSeries.C 1 + PowerSeries.C 3 * PowerSeries.X + PowerSeries.C 3 * PowerSeries.X ^ 2 +
        PowerSeries.C 1 * PowerSeries.X ^ 3 + PowerSeries.C 0 * PowerSeries.X ^ 4 := by
    simp; ring
  have hR : (1 - PowerSeries.C (α - a) * PowerSeries.X -
        PowerSeries.C (a * α - β + γ) * PowerSeries.X ^ 2 +
        PowerSeries.C (b * α + c - τ) * PowerSeries.X ^ 3 -
        PowerSeries.C γ * PowerSeries.X ^ 4 : ℤ⟦X⟧) =
      PowerSeries.C 1 + PowerSeries.C 3 * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2 +
        PowerSeries.C 9 * PowerSeries.X ^ 3 + PowerSeries.C 1 * PowerSeries.X ^ 4 := by
    dsimp [α, β, γ, τ, a, b, c]; simp
  rw [hL, hR, ps_coeff_quartic, ps_coeff_quartic] at hc; norm_num at hc

/-- **Source erratum witness for the `d = 3` moment production display (lines 326 and 330)** on
the `r = 4` family: entry `(1, 0)` is `3 ≠ α * (β - α)` and entry `(5, 2)` is `1 = d ≠ 0`. -/
theorem erratum_lines_326_330_int :
    let a : ℤ := 4; let b : ℤ := 6; let c : ℤ := 4; let d : ℤ := 1
    let α : ℤ := 1; let β : ℤ := 5; let γ : ℤ := -1
    let ρ : ℤ := 9; let σ : ℤ := -15; let τ : ℤ := 1
    (β - α = a ∧ ρ - β = a ∧ β * (ρ - β) - γ + σ = b) ∧
      productionMatrix
          (momentMatrix (dOrthThreeSeq α β γ ρ σ τ a b c d)
            (isMonicGradedSeq_dOrthThreeSeq α β γ ρ σ τ a b c d))
          (isLowerTriangular_momentMatrix _ _) (isUnit_momentMatrix_diag _ _) 1 0 = 3 ∧
      productionMatrix
          (momentMatrix (dOrthThreeSeq α β γ ρ σ τ a b c d)
            (isMonicGradedSeq_dOrthThreeSeq α β γ ρ σ τ a b c d))
          (isLowerTriangular_momentMatrix _ _) (isUnit_momentMatrix_diag _ _) 1 0 ≠
        α * (β - α) ∧
      productionMatrix
          (momentMatrix (dOrthThreeSeq α β γ ρ σ τ a b c d)
            (isMonicGradedSeq_dOrthThreeSeq α β γ ρ σ τ a b c d))
          (isLowerTriangular_momentMatrix _ _) (isUnit_momentMatrix_diag _ _) 5 2 = 1 ∧
      productionMatrix
          (momentMatrix (dOrthThreeSeq α β γ ρ σ τ a b c d)
            (isMonicGradedSeq_dOrthThreeSeq α β γ ρ σ τ a b c d))
          (isLowerTriangular_momentMatrix _ _) (isUnit_momentMatrix_diag _ _) 5 2 ≠ 0 := by
  simp only [productionMatrix_momentMatrix_dOrthThreeSeq]; decide

end Papers.arxiv_2505_16718
