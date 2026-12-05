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

public import PaperLib.Combinatorics.Riordan.Sequence
public import Mathlib.RingTheory.PowerSeries.Substitution

import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Riordan Characterizations, Almost-Riordan Groups, and Production Matrices

This module formalizes Section 2 of Paul Barry, *$d$-orthogonal polynomials, Fuss-Catalan matrices
and lattice paths* (`arXiv:2505.16718v1`), under standard Lean axioms.

## Main declarations

- **Bivariate generating functions, row/diagonal sums, rectification, downshift, and right binomial
  transform**: `Papers.arxiv_2505_16718.matrixBivariateGF`,
  `Papers.arxiv_2505_16718.rowSumSeries`, `Papers.arxiv_2505_16718.diagSumSeries`,
  `Papers.arxiv_2505_16718.rectify`, `Papers.arxiv_2505_16718.downshift`,
  `Papers.arxiv_2505_16718.mulPascalTranspose`.
- **Lower-triangular matrix inverses, production matrices, and `(A, Z)` laws**:
  `Papers.arxiv_2505_16718.ltInv`, `Papers.arxiv_2505_16718.removeTopRow`,
  `Papers.arxiv_2505_16718.productionMatrix`,
  `Papers.arxiv_2505_16718.productionMatrix_riordanArray_zero`,
  `Papers.arxiv_2505_16718.productionMatrix_riordanArray_succ`,
  `Papers.arxiv_2505_16718.exists_normalized_riordanArray_iff_productionMatrix`,
  `Papers.arxiv_2505_16718.inv_g_mul_aSeries`, `Papers.arxiv_2505_16718.inv_f_eq_X_mul_inv`,
  `Papers.arxiv_2505_16718.aSeries_mul`, `Papers.arxiv_2505_16718.zSeries_mul_mul_aSeries`.

## Source correspondence

- Section 2, lines 173–194 (including Examples 6 and 7): `matrixBivariateGF`, `rowSumSeries`,
  `diagSumSeries`, `rectify`, `rectify_pascal`, `downshift`, `downshift_choose_add`,
  `mulPascalTranspose`.
- Section 2, lines 197–234: `ltInv`, `removeTopRow`, `productionMatrix`,
  `productionMatrix_riordanArray_zero`, `productionMatrix_riordanArray_succ`,
  `exists_normalized_riordanArray_iff_productionMatrix`, `inv_g_mul_aSeries`,
  `inv_f_eq_X_mul_inv`, `aSeries_mul`, `zSeries_mul_mul_aSeries`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_16718

open scoped PowerSeries

/-! ### 1. Bivariate Generating Functions, Row/Diagonal Sums, Rectification, and Downshift -/

section BivariateAndTransforms

/-- Bivariate generating function of an `ℕ × ℕ` matrix `M` over `R`, viewed in `(R⟦X⟧)⟦Y⟧` where
the inner indeterminate counts the vertical row index `n` and the outer indeterminate counts the
horizontal column index `k`. -/
noncomputable def matrixBivariateGF {R : Type*} (M : Matrix ℕ ℕ R) :
    PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun k ↦ PowerSeries.mk fun n ↦ M n k

/-- Unfolding formula for `matrixBivariateGF`. -/
theorem matrixBivariateGF_def {R : Type*} (M : Matrix ℕ ℕ R) :
    matrixBivariateGF M = PowerSeries.mk fun k ↦ PowerSeries.mk fun n ↦ M n k :=
  rfl

/-- Outer column-`k` coefficient series of `matrixBivariateGF M`. -/
@[simp, grind =]
theorem coeff_matrixBivariateGF {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) (k : ℕ) :
    PowerSeries.coeff k (matrixBivariateGF M) = PowerSeries.mk fun n ↦ M n k :=
  PowerSeries.coeff_mk k _

/-- Iterated `[Xⁿ][Yᵏ]` coefficient extraction for `matrixBivariateGF M` recovers `M n k`. -/
@[grind =]
theorem coeff_coeff_matrixBivariateGF {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) (n k : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff k (matrixBivariateGF M)) = M n k := by
  rw [coeff_matrixBivariateGF, PowerSeries.coeff_mk]

/-- Two `ℕ × ℕ` matrices with the same bivariate generating function are equal. -/
theorem matrixBivariateGF_injective {R : Type*} [Semiring R] :
    Function.Injective (matrixBivariateGF (R := R)) := by
  intro M₁ M₂ h
  ext n k
  have hk := congrArg (fun F ↦ PowerSeries.coeff n (PowerSeries.coeff k F)) h
  simpa only [coeff_coeff_matrixBivariateGF] using hk

private theorem one_sub_X_mul_C_mul_bivariateGF_geometric {R : Type*} [CommRing R] (g h : R⟦X⟧) :
    (1 - PowerSeries.X * PowerSeries.C h) *
        matrixBivariateGF (Matrix.of fun n k ↦ PowerSeries.coeff n (g * h ^ k)) =
      PowerSeries.C g := by
  have hcol : ∀ k : ℕ,
      PowerSeries.coeff k
          (matrixBivariateGF (Matrix.of fun n j ↦ PowerSeries.coeff n (g * h ^ j))) =
        g * h ^ k := by
    intro k
    ext n
    simp
  ext k n
  rw [sub_mul, one_mul, mul_assoc, map_sub]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, sub_zero, hcol 0, pow_zero, mul_one,
      PowerSeries.coeff_zero_C]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, hcol (k + 1), hcol k,
      PowerSeries.coeff_C, ite_eq_right k.succ_ne_zero]
    have hmul : g * h ^ (k + 1) = h * (g * h ^ k) := by
      rw [pow_succ]
      ring
    rw [hmul, sub_self, map_zero]

private theorem constantCoeff_one_sub_X_mul_C {R : Type*} [CommRing R] (h : R⟦X⟧) :
    PowerSeries.constantCoeff (1 - PowerSeries.X * PowerSeries.C h) = ((1 : R⟦X⟧ˣ) : R⟦X⟧) := by
  simp

private theorem bivariateGF_geometric_eq_mul_invOfUnit {R : Type*} [CommRing R] (g h : R⟦X⟧) :
    matrixBivariateGF (Matrix.of fun n k ↦ PowerSeries.coeff n (g * h ^ k)) =
      PowerSeries.C g * PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C h) 1 := by
  let Q : PowerSeries (PowerSeries R) := 1 - PowerSeries.X * PowerSeries.C h
  have hmul := one_sub_X_mul_C_mul_bivariateGF_geometric g h
  calc
    matrixBivariateGF (Matrix.of fun n k ↦ PowerSeries.coeff n (g * h ^ k))
        = (PowerSeries.invOfUnit Q 1 * Q) *
            matrixBivariateGF (Matrix.of fun n k ↦ PowerSeries.coeff n (g * h ^ k)) := by
          rw [PowerSeries.invOfUnit_mul Q 1 (constantCoeff_one_sub_X_mul_C h), one_mul]
    _ = PowerSeries.invOfUnit Q 1 *
          (Q * matrixBivariateGF (Matrix.of fun n k ↦ PowerSeries.coeff n (g * h ^ k))) :=
        mul_assoc _ _ _
    _ = PowerSeries.C g * PowerSeries.invOfUnit Q 1 := by
        rw [hmul, mul_comm]

/-- Column-`k` generating series of `matrixBivariateGF D.toMatrix` equals `D.g * D.f ^ k`. -/
theorem coeff_matrixBivariateGF_toMatrix {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (k : ℕ) :
    PowerSeries.coeff k (matrixBivariateGF D.toMatrix) = D.g * D.f ^ k := by
  ext n
  simp [Combinatorics.RiordanArray.entry_def]

/-- Rational denominator identity for the bivariate generating function of a Riordan array:
`(1 - Y · f(X)) · B_D(X, Y) = g(X)`. -/
theorem one_sub_X_mul_C_f_mul_matrixBivariateGF {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) :
    (1 - PowerSeries.X * PowerSeries.C D.f) * matrixBivariateGF D.toMatrix =
      PowerSeries.C D.g := by
  have hmat : D.toMatrix = Matrix.of fun n k ↦ PowerSeries.coeff n (D.g * D.f ^ k) := by
    ext n k
    simp [Combinatorics.RiordanArray.entry_def]
  rw [hmat]
  exact one_sub_X_mul_C_mul_bivariateGF_geometric D.g D.f

/-- Closed-form bivariate generating function of a Riordan array `D = (g, f)`:
`matrixBivariateGF D.toMatrix = C g * (1 - Y * C f)⁻¹`. -/
theorem matrixBivariateGF_toMatrix_eq {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) :
    matrixBivariateGF D.toMatrix =
      PowerSeries.C D.g * PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1 := by
  have hmat : D.toMatrix = Matrix.of fun n k ↦ PowerSeries.coeff n (D.g * D.f ^ k) := by
    ext n k
    simp [Combinatorics.RiordanArray.entry_def]
  rw [hmat]
  exact bivariateGF_geometric_eq_mul_invOfUnit D.g D.f

/-- Extracting `[Xⁿ][Yᵏ]` from `C D.g * (1 - Y * C D.f)⁻¹` yields `D.entry n k`. -/
theorem coeff_coeff_C_g_mul_invOfUnit_one_sub {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (n k : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff k
      (PowerSeries.C D.g * PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C D.f) 1)) =
      D.entry n k := by
  rw [← matrixBivariateGF_toMatrix_eq, coeff_coeff_matrixBivariateGF,
    Combinatorics.RiordanArray.toMatrix_apply]

private theorem coeff_mul_invOfUnit_one_sub {R : Type*} [CommRing R] (g φ : R⟦X⟧)
    (hφ : PowerSeries.constantCoeff φ = 0) (n : ℕ) :
    PowerSeries.coeff n (g * PowerSeries.invOfUnit (1 - φ) 1) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (g * φ ^ k) := by
  have h1φ : PowerSeries.constantCoeff (1 - φ) = ((1 : Rˣ) : R) := by
    simp [hφ]
  have hgeom : (1 - φ) * (∑ k ∈ Finset.range (n + 1), φ ^ k) = 1 - φ ^ (n + 1) := by
    rw [mul_comm]
    exact geom_sum_mul_neg φ (n + 1)
  have hinv : PowerSeries.invOfUnit (1 - φ) 1 * (1 - φ) = 1 :=
    PowerSeries.invOfUnit_mul (1 - φ) 1 h1φ
  have hdiff :
      PowerSeries.invOfUnit (1 - φ) 1 - ∑ k ∈ Finset.range (n + 1), φ ^ k =
        PowerSeries.invOfUnit (1 - φ) 1 * φ ^ (n + 1) := by
    calc
      PowerSeries.invOfUnit (1 - φ) 1 - ∑ k ∈ Finset.range (n + 1), φ ^ k
          = PowerSeries.invOfUnit (1 - φ) 1 * 1 -
              (PowerSeries.invOfUnit (1 - φ) 1 * (1 - φ)) *
                ∑ k ∈ Finset.range (n + 1), φ ^ k := by
            rw [mul_one, hinv, one_mul]
      _ = PowerSeries.invOfUnit (1 - φ) 1 *
            (1 - (1 - φ) * ∑ k ∈ Finset.range (n + 1), φ ^ k) := by
            rw [mul_assoc, mul_sub]
      _ = PowerSeries.invOfUnit (1 - φ) 1 * φ ^ (n + 1) := by
            rw [hgeom, sub_sub_cancel]
  have hmul :
      g * PowerSeries.invOfUnit (1 - φ) 1 - g * ∑ k ∈ Finset.range (n + 1), φ ^ k =
        (g * PowerSeries.invOfUnit (1 - φ) 1) * φ ^ (n + 1) := by
    rw [← mul_sub, hdiff, mul_assoc]
  have hzero : PowerSeries.coeff n ((g * PowerSeries.invOfUnit (1 - φ) 1) * φ ^ (n + 1)) = 0 := by
    refine PowerSeries.coeff_mul_of_lt_order ?_
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n))
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero (n + 1) hφ)
  have hc := congrArg (PowerSeries.coeff n) hmul
  rw [map_sub, hzero, sub_eq_zero, Finset.mul_sum, map_sum] at hc
  exact hc

/-- Generating series `g(X) / (1 - f(X))` of the row sums of a Riordan array `D = (g, f)`. -/
noncomputable def rowSumSeries {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) : R⟦X⟧ :=
  D.g * PowerSeries.invOfUnit (1 - D.f) 1

/-- Unfolding formula for `rowSumSeries`. -/
theorem rowSumSeries_def {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R) :
    rowSumSeries D = D.g * PowerSeries.invOfUnit (1 - D.f) 1 :=
  rfl

/-- Algebraic relation `rowSumSeries D * (1 - D.f) = D.g`. -/
theorem rowSumSeries_mul_one_sub_f {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) :
    rowSumSeries D * (1 - D.f) = D.g := by
  have h1 : PowerSeries.constantCoeff (1 - D.f) = ((1 : Rˣ) : R) := by
    simp [D.constantCoeff_f]
  rw [rowSumSeries_def, mul_assoc, PowerSeries.invOfUnit_mul (1 - D.f) 1 h1, mul_one]

/-- The `n`-th coefficient of `rowSumSeries D` is the `n`-th row sum
`∑ k ∈ Finset.range (n + 1), D.entry n k`. -/
theorem coeff_rowSumSeries {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R) (n : ℕ) :
    PowerSeries.coeff n (rowSumSeries D) = ∑ k ∈ Finset.range (n + 1), D.entry n k := by
  rw [rowSumSeries_def, coeff_mul_invOfUnit_one_sub D.g D.f D.constantCoeff_f n]
  refine Finset.sum_congr rfl fun k _ ↦ (D.entry_def n k).symm

/-- Generating series `g(X) / (1 - X · f(X))` of the rising diagonal sums of a Riordan array
`D = (g, f)`. -/
noncomputable def diagSumSeries {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) : R⟦X⟧ :=
  D.g * PowerSeries.invOfUnit (1 - PowerSeries.X * D.f) 1

/-- Unfolding formula for `diagSumSeries`. -/
theorem diagSumSeries_def {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R) :
    diagSumSeries D = D.g * PowerSeries.invOfUnit (1 - PowerSeries.X * D.f) 1 :=
  rfl

/-- Algebraic relation `diagSumSeries D * (1 - X * D.f) = D.g`. -/
theorem diagSumSeries_mul_one_sub_X_mul_f {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) :
    diagSumSeries D * (1 - PowerSeries.X * D.f) = D.g := by
  have h1 : PowerSeries.constantCoeff (1 - PowerSeries.X * D.f) = ((1 : Rˣ) : R) := by
    simp
  rw [diagSumSeries_def, mul_assoc, PowerSeries.invOfUnit_mul _ 1 h1, mul_one]

/-- The `n`-th coefficient of `diagSumSeries D` equals the rising diagonal sum
`∑ k ∈ Finset.range (n + 1), if k ≤ n then D.entry (n - k) k else 0`. -/
theorem coeff_diagSumSeries {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R) (n : ℕ) :
    PowerSeries.coeff n (diagSumSeries D) =
      ∑ k ∈ Finset.range (n + 1), if k ≤ n then D.entry (n - k) k else 0 := by
  have hXf : PowerSeries.constantCoeff (PowerSeries.X * D.f) = 0 := by simp
  rw [diagSumSeries_def, coeff_mul_invOfUnit_one_sub D.g (PowerSeries.X * D.f) hXf n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : D.g * (PowerSeries.X * D.f) ^ k = PowerSeries.X ^ k * (D.g * D.f ^ k) := by
    rw [mul_pow]
    ring
  rw [hpow, PowerSeries.coeff_X_pow_mul', Combinatorics.RiordanArray.entry_def]

/-- Half-range form of the diagonal sum: `coeff n (diagSumSeries D)` equals
`∑ k ∈ Finset.range (n / 2 + 1), D.entry (n - k) k`. -/
theorem coeff_diagSumSeries_eq_sum_half {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (n : ℕ) :
    PowerSeries.coeff n (diagSumSeries D) =
      ∑ k ∈ Finset.range (n / 2 + 1), D.entry (n - k) k := by
  rw [coeff_diagSumSeries]
  have hclean :
      (∑ k ∈ Finset.range (n + 1), if k ≤ n then D.entry (n - k) k else 0) =
        ∑ k ∈ Finset.range (n + 1), D.entry (n - k) k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [hclean]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk1 hk2 ↦ ?_
  simp only [Finset.mem_range] at hk1 hk2
  exact D.entry_eq_zero_of_lt (by omega)

/-- Rectification of a Riordan array `D = (g, f)`, defined as the infinite square matrix whose
`(n, k)`-entry is `[Xⁿ](g(X) · (f(X) / X)ᵏ)`. -/
noncomputable def rectify {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ PowerSeries.coeff n (D.g * PowerSeries.shift D.f ^ k)

/-- Unfolding formula for `rectify`. -/
theorem rectify_def {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R) :
    rectify D = Matrix.of fun n k ↦ PowerSeries.coeff n (D.g * PowerSeries.shift D.f ^ k) :=
  rfl

/-- Entry evaluation for `rectify`. -/
@[simp, grind =]
theorem rectify_apply {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R) (n k : ℕ) :
    rectify D n k = PowerSeries.coeff n (D.g * PowerSeries.shift D.f ^ k) :=
  rfl

/-- The `(n, k)`-entry of `rectify D` equals the shifted Riordan entry `D.entry (n + k) k`. -/
theorem rectify_eq_entry_add {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (n k : ℕ) :
    rectify D n k = D.entry (n + k) k := by
  rw [Combinatorics.RiordanArray.entry_def, rectify_apply]
  conv_rhs => rw [← PowerSeries.X_mul_shift_of_constantCoeff_zero D.constantCoeff_f]
  have hmul :
      D.g * (PowerSeries.X * PowerSeries.shift D.f) ^ k =
        PowerSeries.X ^ k * (D.g * PowerSeries.shift D.f ^ k) := by
    rw [mul_pow]
    ring
  have hle : k ≤ n + k := Nat.le_add_left k n
  rw [hmul, PowerSeries.coeff_X_pow_mul', ite_eq_left hle, Nat.add_sub_cancel]

/-- Rational bivariate generating function identity for `rectify D`:
`(1 - Y · (f(X) / X)) · B_{rectify D}(X, Y) = g(X)`. -/
theorem one_sub_X_mul_C_shift_f_mul_matrixBivariateGF_rectify {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) :
    (1 - PowerSeries.X * PowerSeries.C (PowerSeries.shift D.f)) *
        matrixBivariateGF (rectify D) =
      PowerSeries.C D.g := by
  rw [rectify_def]
  exact one_sub_X_mul_C_mul_bivariateGF_geometric D.g (PowerSeries.shift D.f)

/-- Closed-form bivariate generating function of `rectify D`:
`matrixBivariateGF (rectify D) = C D.g * (1 - Y * C (shift D.f))⁻¹`. -/
theorem matrixBivariateGF_rectify_eq {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) :
    matrixBivariateGF (rectify D) =
      PowerSeries.C D.g *
        PowerSeries.invOfUnit (1 - PowerSeries.X * PowerSeries.C (PowerSeries.shift D.f)) 1 := by
  rw [rectify_def]
  exact bivariateGF_geometric_eq_mul_invOfUnit D.g (PowerSeries.shift D.f)

/-- The rectification of Pascal's binomial matrix `(pascal R)` has `(n, k)`-entry
`((n + k).choose k : R)`. -/
theorem rectify_pascal (R : Type*) [CommRing R] (n k : ℕ) :
    rectify (Combinatorics.RiordanArray.pascal R) n k = ((n + k).choose k : R) := by
  rw [rectify_eq_entry_add, Combinatorics.RiordanArray.pascal_entry]

/-- Downshift of an `ℕ × ℕ` matrix `M`, sending `(n, k)` to `M (n - k) k` for `k ≤ n` and `0`
above the main diagonal. -/
def downshift {R : Type*} [Zero R] (M : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ if k ≤ n then M (n - k) k else 0

/-- Unfolding formula for `downshift`. -/
theorem downshift_def {R : Type*} [Zero R] (M : Matrix ℕ ℕ R) :
    downshift M = Matrix.of fun n k ↦ if k ≤ n then M (n - k) k else 0 :=
  rfl

/-- Entry evaluation for `downshift`. -/
@[simp, grind =]
theorem downshift_apply {R : Type*} [Zero R] (M : Matrix ℕ ℕ R) (n k : ℕ) :
    downshift M n k = if k ≤ n then M (n - k) k else 0 :=
  rfl

/-- Evaluating `downshift M` at `(n + k, k)` recovers `M n k`. -/
theorem downshift_add_apply {R : Type*} [Zero R] (M : Matrix ℕ ℕ R) (n k : ℕ) :
    downshift M (n + k) k = M n k := by
  have hle : k ≤ n + k := Nat.le_add_left k n
  rw [downshift_apply, ite_eq_left hle, Nat.add_sub_cancel]

/-- Every downshifted matrix is lower triangular. -/
theorem isLowerTriangular_downshift {R : Type*} [Zero R] (M : Matrix ℕ ℕ R) :
    (downshift M).IsLowerTriangular := by
  intro n k hnk
  have hlt : n < k := OrderDual.toDual_lt_toDual.mp hnk
  simp [Nat.not_le_of_lt hlt]

/-- Downshifting the rectification of any Riordan array `D` recovers `D.toMatrix`. -/
@[simp]
theorem downshift_rectify {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R) :
    downshift (rectify D) = D.toMatrix := by
  ext n k
  rw [downshift_apply, Combinatorics.RiordanArray.toMatrix_apply]
  split_ifs with hk
  · rw [rectify_eq_entry_add, Nat.sub_add_cancel hk]
  · exact (D.entry_eq_zero_of_lt (Nat.lt_of_not_ge hk)).symm

/-- Bivariate generating function of `downshift M`: multiplying column `k` of `matrixBivariateGF M`
by `X ^ k` realizes the bivariate substitution `b(X, X · Y)`. -/
theorem matrixBivariateGF_downshift {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) :
    matrixBivariateGF (downshift M) =
      PowerSeries.mk fun k ↦ PowerSeries.X ^ k * PowerSeries.coeff k (matrixBivariateGF M) := by
  ext k n
  simp [PowerSeries.coeff_X_pow_mul']

/-- Over a commutative ring, `matrixBivariateGF (downshift M)` equals the formal power-series
substitution `(matrixBivariateGF M).subst (C X * Y)` representing `b(X, X · Y)`. -/
theorem matrixBivariateGF_downshift_eq_subst {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R) :
    matrixBivariateGF (downshift M) =
      (matrixBivariateGF M).subst (PowerSeries.C PowerSeries.X * PowerSeries.X) := by
  have h0 : PowerSeries.constantCoeff
      (PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X) = 0 := by
    simp
  rw [matrixBivariateGF_downshift]
  ext k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_subst_eq_sum_range _ h0 k]
  have hterm : ∀ j : ℕ,
      (PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X) ^ j =
        PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X ^ j := by
    intro j
    rw [mul_pow, ← map_pow]
  rw [Finset.sum_eq_single k]
  · rw [hterm k, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one,
      smul_eq_mul, mul_comm]
  · intro j _ hjk
    rw [hterm j, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hjk.symm,
      mul_zero, smul_zero]
  · intro hk
    exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))

/-- Pascal's binomial matrix `(pascal R).toMatrix` is the downshift of the symmetric binomial
matrix `((n + k).choose k)`. -/
theorem downshift_choose_add (R : Type*) [CommRing R] :
    downshift (Matrix.of fun n k ↦ ((n + k).choose k : R)) =
      (Combinatorics.RiordanArray.pascal R).toMatrix := by
  have hrect :
      (Matrix.of fun n k ↦ ((n + k).choose k : R)) =
        rectify (Combinatorics.RiordanArray.pascal R) := by
    ext n k
    exact (rectify_pascal R n k).symm
  rw [hrect, downshift_rectify]

/-- Bivariate generating function identity `(1 - X - Y) * B(X, Y) = 1` for the symmetric binomial
matrix `((n + k).choose k)`. -/
theorem bivariateGF_choose_add_mul_eq_one (R : Type*) [CommRing R] :
    (1 - PowerSeries.C PowerSeries.X - PowerSeries.X) *
        matrixBivariateGF (Matrix.of fun n k ↦ ((n + k).choose k : R)) = 1 := by
  have hrect :
      (Matrix.of fun n k ↦ ((n + k).choose k : R)) =
        rectify (Combinatorics.RiordanArray.pascal R) := by
    ext n k
    exact (rectify_pascal R n k).symm
  have hshift :
      PowerSeries.shift (Combinatorics.RiordanArray.pascal R).f =
        Combinatorics.invOneSubX R := by
    rw [Combinatorics.RiordanArray.pascal_f, PowerSeries.shift_X_mul]
  have hbase := one_sub_X_mul_C_shift_f_mul_matrixBivariateGF_rectify
    (Combinatorics.RiordanArray.pascal R)
  rw [hshift, Combinatorics.RiordanArray.pascal_g] at hbase
  have hmul := congrArg (PowerSeries.C (1 - PowerSeries.X : R⟦X⟧) * ·) hbase
  have hlhs :
      PowerSeries.C (1 - PowerSeries.X : R⟦X⟧) *
          (1 - PowerSeries.X * PowerSeries.C (Combinatorics.invOneSubX R)) =
        1 - PowerSeries.C PowerSeries.X - PowerSeries.X := by
    calc
      PowerSeries.C (1 - PowerSeries.X : R⟦X⟧) *
          (1 - PowerSeries.X * PowerSeries.C (Combinatorics.invOneSubX R))
          = PowerSeries.C (1 - PowerSeries.X : R⟦X⟧) -
              PowerSeries.X *
                (PowerSeries.C (1 - PowerSeries.X) *
                  PowerSeries.C (Combinatorics.invOneSubX R)) := by
            ring
      _ = 1 - PowerSeries.C PowerSeries.X - PowerSeries.X := by
            rw [← map_mul, Combinatorics.one_sub_X_mul_invOneSubX, map_one, map_sub, map_one,
              mul_one]
  rw [← mul_assoc, hlhs, ← map_mul, Combinatorics.one_sub_X_mul_invOneSubX, map_one, ← hrect]
    at hmul
  exact hmul

/-- Bivariate generating function identity `(1 - X - X * Y) * B_{pascal}(X, Y) = 1` for Pascal's
binomial matrix. -/
theorem bivariateGF_pascal_mul_eq_one (R : Type*) [CommRing R] :
    (1 - PowerSeries.C PowerSeries.X - PowerSeries.C PowerSeries.X * PowerSeries.X) *
        matrixBivariateGF (Combinatorics.RiordanArray.pascal R).toMatrix = 1 := by
  have hbase := one_sub_X_mul_C_f_mul_matrixBivariateGF (Combinatorics.RiordanArray.pascal R)
  rw [Combinatorics.RiordanArray.pascal_f, Combinatorics.RiordanArray.pascal_g] at hbase
  have hmul := congrArg (PowerSeries.C (1 - PowerSeries.X : R⟦X⟧) * ·) hbase
  have hfx :
      (1 - PowerSeries.X : R⟦X⟧) * (PowerSeries.X * Combinatorics.invOneSubX R) =
        PowerSeries.X := by
    rw [← mul_assoc, mul_comm (1 - PowerSeries.X) PowerSeries.X, mul_assoc,
      Combinatorics.one_sub_X_mul_invOneSubX, mul_one]
  have hlhs :
      PowerSeries.C (1 - PowerSeries.X : R⟦X⟧) *
          (1 - PowerSeries.X * PowerSeries.C (PowerSeries.X * Combinatorics.invOneSubX R)) =
        1 - PowerSeries.C PowerSeries.X - PowerSeries.C PowerSeries.X * PowerSeries.X := by
    calc
      PowerSeries.C (1 - PowerSeries.X : R⟦X⟧) *
          (1 - PowerSeries.X * PowerSeries.C (PowerSeries.X * Combinatorics.invOneSubX R))
          = PowerSeries.C (1 - PowerSeries.X : R⟦X⟧) -
              PowerSeries.X *
                (PowerSeries.C (1 - PowerSeries.X) *
                  PowerSeries.C (PowerSeries.X * Combinatorics.invOneSubX R)) := by
            ring
      _ = 1 - PowerSeries.C PowerSeries.X - PowerSeries.C PowerSeries.X * PowerSeries.X := by
            rw [← map_mul, hfx, map_sub, map_one, mul_comm PowerSeries.X _]
  rw [← mul_assoc, hlhs, ← map_mul, Combinatorics.one_sub_X_mul_invOneSubX, map_one] at hmul
  exact hmul

/-- Right product of an `ℕ × ℕ` matrix `M` with the transpose `Bᵀ` of Pascal's binomial matrix,
sending `(n, k)` to the finite sum `∑ j ∈ Finset.range (n + 1), M n j * (k.choose j : R)`. -/
def mulPascalTranspose {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ ∑ j ∈ Finset.range (n + 1), M n j * (k.choose j : R)

/-- Unfolding formula for `mulPascalTranspose`. -/
theorem mulPascalTranspose_def {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R) :
    mulPascalTranspose M =
      Matrix.of fun n k ↦ ∑ j ∈ Finset.range (n + 1), M n j * (k.choose j : R) :=
  rfl

/-- Entry evaluation for `mulPascalTranspose`. -/
@[simp, grind =]
theorem mulPascalTranspose_apply {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R) (n k : ℕ) :
    mulPascalTranspose M n k = ∑ j ∈ Finset.range (n + 1), M n j * (k.choose j : R) :=
  rfl

/-- Compatibility of `mulPascalTranspose` with the transpose of `(pascal R).toMatrix`. -/
theorem mulPascalTranspose_eq_sum_pascal_transpose {R : Type*} [CommRing R]
    (M : Matrix ℕ ℕ R) (n k : ℕ) :
    mulPascalTranspose M n k =
      ∑ j ∈ Finset.range (n + 1),
        M n j * Matrix.transpose (Combinatorics.RiordanArray.pascal R).toMatrix j k := by
  rw [mulPascalTranspose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, Combinatorics.RiordanArray.toMatrix_apply,
    Combinatorics.RiordanArray.pascal_entry]

/-- For any Riordan array `D = (g, f)`, the `(n, k)`-entry of `mulPascalTranspose D.toMatrix`
equals `[Xⁿ](D.g * (1 + D.f) ^ k)`. -/
theorem mulPascalTranspose_toMatrix_apply {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (n k : ℕ) :
    mulPascalTranspose D.toMatrix n k = PowerSeries.coeff n (D.g * (1 + D.f) ^ k) := by
  have hcoeff : ∀ j : ℕ, PowerSeries.coeff j ((1 + PowerSeries.X : R⟦X⟧) ^ k) = (k.choose j : R) :=
    fun j ↦ by
      have hp : (((1 + Polynomial.X : Polynomial R) ^ k : Polynomial R) : R⟦X⟧) =
          (1 + PowerSeries.X : R⟦X⟧) ^ k := by simp
      rw [← hp, Polynomial.coeff_coe, add_comm (1 : Polynomial R), Polynomial.coeff_X_add_one_pow]
  have hsubst : ((1 + PowerSeries.X : R⟦X⟧) ^ k).subst D.f = (1 + D.f) ^ k := by
    rw [PowerSeries.subst_pow D.hasSubst_f, PowerSeries.subst_add D.hasSubst_f,
      PowerSeries.subst_one, PowerSeries.subst_X D.hasSubst_f]
  rw [mulPascalTranspose_apply, ← hsubst, ← D.ltMulVec_toMatrix_apply ((1 + PowerSeries.X) ^ k) n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Combinatorics.RiordanArray.toMatrix_apply, hcoeff j]

end BivariateAndTransforms

/-! ### 2. Lower-Triangular Matrix Inverses, Production Matrices, and `(A, Z)` Laws -/

section LowerTriangularAndProduction

/-- Recursive column solver for `ltInv`: `ltInvAux M hd k n` computes the `(n, k)`-entry of the
lower-triangular inverse of `M`. -/
noncomputable def ltInvAux {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hd : ∀ n, IsUnit (M n n)) (k : ℕ) : ℕ → R
  | n =>
    if n < k then 0
    else if n = k then ((hd k).unit⁻¹ : Rˣ)
    else -((hd n).unit⁻¹ : Rˣ) *
      ∑ j ∈ (Finset.range n).attach, M n j.1 * ltInvAux M hd k j.1
termination_by n => n
decreasing_by exact Finset.mem_range.mp j.2

private theorem ltInvAux_of_lt {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hd : ∀ n, IsUnit (M n n)) {k n : ℕ} (h : n < k) :
    ltInvAux M hd k n = 0 := by
  rw [ltInvAux]
  simp [h]

private theorem ltInvAux_diag {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hd : ∀ n, IsUnit (M n n)) (k : ℕ) :
    ltInvAux M hd k k = ((hd k).unit⁻¹ : Rˣ) := by
  rw [ltInvAux]
  simp

private theorem ltInvAux_of_gt {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hd : ∀ n, IsUnit (M n n)) {k n : ℕ} (h : k < n) :
    ltInvAux M hd k n =
      -((hd n).unit⁻¹ : Rˣ) * ∑ j ∈ Finset.range n, M n j * ltInvAux M hd k j := by
  rw [ltInvAux]
  have h1 : ¬ n < k := Nat.not_lt_of_gt h
  have h2 : n ≠ k := ne_of_gt h
  simp only [h1, ↓reduceIte, h2]
  congr 1
  exact Finset.sum_attach (Finset.range n) fun j ↦ M n j * ltInvAux M hd k j

/-- Lower-triangular inverse of an infinite lower-triangular matrix `M : Matrix ℕ ℕ R` with unit
diagonal entries, satisfying `(ltInv M hM hd).ltMul M = 1` and `M.ltMul (ltInv M hM hd) = 1`. -/
noncomputable def ltInv {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (_hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ ltInvAux M hd k n

/-- Unfolding formula for `ltInv`. -/
theorem ltInv_def {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) :
    ltInv M hM hd = Matrix.of fun n k ↦ ltInvAux M hd k n :=
  rfl

private theorem ltInv_apply_eq {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) (n k : ℕ) :
    ltInv M hM hd n k = ltInvAux M hd k n :=
  rfl

/-- Diagonal entry formula for `ltInv`. -/
@[simp]
theorem ltInv_diag {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) (n : ℕ) :
    ltInv M hM hd n n = ((hd n).unit⁻¹ : Rˣ) := by
  rw [ltInv_apply_eq, ltInvAux_diag]

/-- Every diagonal entry of `ltInv M hM hd` is a unit in `R`. -/
theorem isUnit_ltInv_diag {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) (n : ℕ) :
    IsUnit (ltInv M hM hd n n) := by
  rw [ltInv_diag]
  exact Units.isUnit _

/-- `ltInv M hM hd` vanishes strictly above the main diagonal. -/
theorem ltInv_eq_zero_of_lt {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) {n k : ℕ} (h : n < k) :
    ltInv M hM hd n k = 0 := by
  rw [ltInv_apply_eq, ltInvAux_of_lt M hd h]

/-- The lower-triangular inverse `ltInv M hM hd` is lower triangular. -/
theorem isLowerTriangular_ltInv {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) :
    (ltInv M hM hd).IsLowerTriangular :=
  fun _ _ hnk ↦ ltInv_eq_zero_of_lt M hM hd (OrderDual.toDual_lt_toDual.mp hnk)

/-- Right inverse law `M.ltMul (ltInv M hM hd) = 1`. -/
@[simp]
theorem self_ltMul_ltInv {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) :
    M.ltMul (ltInv M hM hd) = 1 := by
  have hmul_unit : ∀ n : ℕ, M n n * (((hd n).unit⁻¹ : Rˣ) : R) = 1 := fun n ↦ by
    have hu := Units.mul_inv (hd n).unit
    rwa [IsUnit.unit_spec] at hu
  ext n k
  rw [Matrix.ltMul_apply, Matrix.one_apply]
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [ite_eq_right (ne_of_lt hlt)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hlt
    rw [ltInv_eq_zero_of_lt M hM hd hjk, mul_zero]
  · rw [ite_eq_left rfl, Finset.sum_range_succ, ltInv_diag, hmul_unit n]
    have h0 : ∑ j ∈ Finset.range n, M n j * ltInv M hM hd j n = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [ltInv_eq_zero_of_lt M hM hd (Finset.mem_range.mp hj), mul_zero]
    rw [h0, zero_add]
  · rw [ite_eq_right (ne_of_gt hgt), Finset.sum_range_succ]
    simp_rw [ltInv_apply_eq]
    rw [ltInvAux_of_gt M hd hgt, ← mul_assoc, mul_neg, hmul_unit n, neg_one_mul, add_neg_cancel]

/-- Left inverse law `(ltInv M hM hd).ltMul M = 1`. -/
@[simp]
theorem ltInv_ltMul_self {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) :
    (ltInv M hM hd).ltMul M = 1 := by
  let N := ltInv M hM hd
  have hN : N.IsLowerTriangular := isLowerTriangular_ltInv M hM hd
  have hdN : ∀ n, IsUnit (N n n) := isUnit_ltInv_diag M hM hd
  let P := ltInv N hN hdN
  have hNP : N.ltMul P = 1 := self_ltMul_ltInv N hN hdN
  have hMN : M.ltMul N = 1 := self_ltMul_ltInv M hM hd
  have hMP : M = P := by
    calc
      M = M.ltMul 1 := (hM.ltMul_one).symm
      _ = M.ltMul (N.ltMul P) := by rw [hNP]
      _ = (M.ltMul N).ltMul P := (hN.ltMul_assoc).symm
      _ = (1 : Matrix ℕ ℕ R).ltMul P := by rw [hMN]
      _ = P := Matrix.IsLowerTriangular.one_ltMul P
  simpa only [N, ← hMP] using hNP

/-- Uniqueness of right `Matrix.ltMul`-inverses: any `Y` satisfying `M.ltMul Y = 1` equals
`ltInv M hM hd`. -/
theorem eq_ltInv_of_ltMul_eq_one {R : Type*} [CommRing R] {M Y : Matrix ℕ ℕ R}
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) (hY : M.ltMul Y = 1) :
    Y = ltInv M hM hd := by
  calc
    Y = (1 : Matrix ℕ ℕ R).ltMul Y := (Matrix.IsLowerTriangular.one_ltMul Y).symm
    _ = ((ltInv M hM hd).ltMul M).ltMul Y := by rw [ltInv_ltMul_self M hM hd]
    _ = (ltInv M hM hd).ltMul (M.ltMul Y) := hM.ltMul_assoc
    _ = (ltInv M hM hd).ltMul 1 := by rw [hY]
    _ = ltInv M hM hd := (isLowerTriangular_ltInv M hM hd).ltMul_one

/-- Uniqueness of lower-triangular left `Matrix.ltMul`-inverses: any lower-triangular `X`
satisfying `X.ltMul M = 1` equals `ltInv M hM hd`. -/
theorem eq_ltInv_of_ltMul_self_eq_one {R : Type*} [CommRing R] {M X : Matrix ℕ ℕ R}
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) (hX : X.IsLowerTriangular)
    (hXM : X.ltMul M = 1) :
    X = ltInv M hM hd := by
  calc
    X = X.ltMul 1 := (hX.ltMul_one).symm
    _ = X.ltMul (M.ltMul (ltInv M hM hd)) := by rw [self_ltMul_ltInv M hM hd]
    _ = (X.ltMul M).ltMul (ltInv M hM hd) := (hM.ltMul_assoc).symm
    _ = (1 : Matrix ℕ ℕ R).ltMul (ltInv M hM hd) := by rw [hXM]
    _ = ltInv M hM hd := Matrix.IsLowerTriangular.one_ltMul _

/-- For any Riordan array `D`, `ltInv D.toMatrix` coincides with `(D⁻¹).toMatrix`. -/
@[simp]
theorem ltInv_toMatrix {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R) :
    ltInv D.toMatrix D.isLowerTriangular_toMatrix D.isUnit_entry_diag = (D⁻¹).toMatrix :=
  (eq_ltInv_of_ltMul_eq_one D.isLowerTriangular_toMatrix D.isUnit_entry_diag
    D.toMatrix_mul_inv).symm

/-- Matrix obtained from `M : Matrix ℕ ℕ R` by removing its top row (`(i, j) ↦ M (i + 1) j`). -/
def removeTopRow {R : Type*} (M : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ M (i + 1) j

/-- Unfolding formula for `removeTopRow`. -/
theorem removeTopRow_def {R : Type*} (M : Matrix ℕ ℕ R) :
    removeTopRow M = Matrix.of fun i j ↦ M (i + 1) j :=
  rfl

/-- Entry evaluation for `removeTopRow`. -/
@[simp, grind =]
theorem removeTopRow_apply {R : Type*} (M : Matrix ℕ ℕ R) (i j : ℕ) :
    removeTopRow M i j = M (i + 1) j :=
  rfl

/-- Production matrix `P = M⁻¹ * removeTopRow M` of an infinite lower-triangular matrix `M` with
unit diagonal entries. -/
noncomputable def productionMatrix {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) : Matrix ℕ ℕ R :=
  (ltInv M hM hd).ltMul (removeTopRow M)

/-- Unfolding formula for `productionMatrix`. -/
theorem productionMatrix_def {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) :
    productionMatrix M hM hd = (ltInv M hM hd).ltMul (removeTopRow M) :=
  rfl

/-- Entry evaluation for `productionMatrix`. -/
@[simp, grind =]
theorem productionMatrix_apply {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) (i j : ℕ) :
    productionMatrix M hM hd i j =
      ∑ r ∈ Finset.range (i + 1), ltInv M hM hd i r * M (r + 1) j := by
  rw [productionMatrix_def, Matrix.ltMul_apply]
  rfl

/-- Fundamental recurrence `M.ltMul (productionMatrix M hM hd) = removeTopRow M`. -/
@[simp]
theorem ltMul_productionMatrix {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) :
    M.ltMul (productionMatrix M hM hd) = removeTopRow M := by
  rw [productionMatrix_def, ← (isLowerTriangular_ltInv M hM hd).ltMul_assoc,
    self_ltMul_ltInv, Matrix.IsLowerTriangular.one_ltMul]

/-- Entrywise form of `M · P = removeTopRow M`:
`M (n + 1) j = ∑ r ∈ Finset.range (n + 1), M n r * productionMatrix M hM hd r j`. -/
theorem apply_succ_eq_sum_productionMatrix {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) (n j : ℕ) :
    M (n + 1) j = ∑ r ∈ Finset.range (n + 1), M n r * productionMatrix M hM hd r j := by
  have h := congrArg (fun X : Matrix ℕ ℕ R ↦ X n j) (ltMul_productionMatrix M hM hd)
  simpa only [Matrix.ltMul_apply, removeTopRow_apply] using h.symm

/-- Uniqueness of the production matrix: any `P : Matrix ℕ ℕ R` satisfying
`M.ltMul P = removeTopRow M` equals `productionMatrix M hM hd`. -/
theorem eq_productionMatrix_of_ltMul_eq {R : Type*} [CommRing R] {M P : Matrix ℕ ℕ R}
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n))
    (hP : M.ltMul P = removeTopRow M) :
    P = productionMatrix M hM hd := by
  calc
    P = (1 : Matrix ℕ ℕ R).ltMul P := (Matrix.IsLowerTriangular.one_ltMul P).symm
    _ = ((ltInv M hM hd).ltMul M).ltMul P := by rw [ltInv_ltMul_self M hM hd]
    _ = (ltInv M hM hd).ltMul (M.ltMul P) := hM.ltMul_assoc
    _ = productionMatrix M hM hd := by rw [hP, productionMatrix_def]

/-- Every production matrix is lower-Hessenberg (`productionMatrix M hM hd i j = 0` whenever
`i + 1 < j`). -/
theorem productionMatrix_eq_zero_of_lt {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R)
    (hM : M.IsLowerTriangular) (hd : ∀ n, IsUnit (M n n)) {i j : ℕ} (hij : i + 1 < j) :
    productionMatrix M hM hd i j = 0 := by
  rw [productionMatrix_apply]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hrj : OrderDual.toDual j < OrderDual.toDual (r + 1) :=
    OrderDual.toDual_lt_toDual.mpr
      (lt_of_le_of_lt (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) hij)
  rw [hM hrj, mul_zero]

private theorem sum_range_shift_mul_entry {R : Type*} [CommRing R] {M : Matrix ℕ ℕ R}
    (hM : M.IsLowerTriangular) (a : ℕ → R) (n k : ℕ) :
    ∑ r ∈ Finset.range (n + 1), M n r * (if k ≤ r then a (r - k) else 0) =
      ∑ j ∈ Finset.range (n - k + 1), a j * M n (k + j) := by
  by_cases hkn : k ≤ n
  · have hsplit : n + 1 = k + (n - k + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hzero : ∑ r ∈ Finset.range k, M n r * (if k ≤ r then a (r - k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hlt : ¬ k ≤ r := by simp only [Finset.mem_range] at hr; omega
      simp [hlt]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    have hsub : n - k = 0 := Nat.sub_eq_zero_of_le hlt.le
    have hMk : M n k = 0 := hM (OrderDual.toDual_lt_toDual.mpr hlt)
    rw [hsub, zero_add, Finset.sum_range_one, add_zero, hMk, mul_zero]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrk : ¬ k ≤ r := by simp only [Finset.mem_range] at hr; omega
    simp [hrk]

/-- Column `0` of the production matrix of a normalized Riordan array `D` is its $Z$-sequence
`D.zSeq hD`. -/
theorem productionMatrix_riordanArray_zero {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (hD : D.IsNormalized) (r : ℕ) :
    productionMatrix D.toMatrix D.isLowerTriangular_toMatrix D.isUnit_entry_diag r 0 =
      D.zSeq hD r := by
  let P : Matrix ℕ ℕ R := Matrix.of fun i j ↦
    match j with
    | 0 => D.zSeq hD i
    | k + 1 => if k ≤ i then D.aSeq (i - k) else 0
  have hDP : D.toMatrix.ltMul P = removeTopRow D.toMatrix := by
    ext n j
    rw [Matrix.ltMul_apply, removeTopRow_apply, Combinatorics.RiordanArray.toMatrix_apply]
    cases j with
    | zero =>
      rw [D.entry_succ_zero_eq_sum_zSeq hD n]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [P, mul_comm]
    | succ k =>
      rw [D.entry_succ_succ_eq_sum_aSeq n k]
      simpa only [P, Matrix.of_apply, Combinatorics.RiordanArray.toMatrix_apply] using
        sum_range_shift_mul_entry D.isLowerTriangular_toMatrix D.aSeq n k
  have hPeq := eq_productionMatrix_of_ltMul_eq D.isLowerTriangular_toMatrix
    D.isUnit_entry_diag hDP
  simpa only [P, Matrix.of_apply] using (congrArg (fun X : Matrix ℕ ℕ R ↦ X r 0) hPeq).symm

/-- Shifted column `k + 1` of the production matrix of a Riordan array `D` equals
`if k ≤ r then D.aSeq (r - k) else 0` (holding unconditionally, even without normalization). -/
theorem productionMatrix_riordanArray_succ {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) (r k : ℕ) :
    productionMatrix D.toMatrix D.isLowerTriangular_toMatrix D.isUnit_entry_diag r (k + 1) =
      if k ≤ r then D.aSeq (r - k) else 0 := by
  let P0 := productionMatrix D.toMatrix D.isLowerTriangular_toMatrix D.isUnit_entry_diag
  let P : Matrix ℕ ℕ R := Matrix.of fun i j ↦
    match j with
    | 0 => P0 i 0
    | m + 1 => if m ≤ i then D.aSeq (i - m) else 0
  have hDP : D.toMatrix.ltMul P = removeTopRow D.toMatrix := by
    ext n j
    rw [Matrix.ltMul_apply, removeTopRow_apply]
    cases j with
    | zero =>
      exact (apply_succ_eq_sum_productionMatrix D.toMatrix D.isLowerTriangular_toMatrix
        D.isUnit_entry_diag n 0).symm
    | succ m =>
      rw [Combinatorics.RiordanArray.toMatrix_apply, D.entry_succ_succ_eq_sum_aSeq n m]
      simpa only [P, Matrix.of_apply, Combinatorics.RiordanArray.toMatrix_apply] using
        sum_range_shift_mul_entry D.isLowerTriangular_toMatrix D.aSeq n m
  have hPeq := eq_productionMatrix_of_ltMul_eq D.isLowerTriangular_toMatrix
    D.isUnit_entry_diag hDP
  simpa only [P, Matrix.of_apply] using (congrArg (fun X : Matrix ℕ ℕ R ↦ X r (k + 1)) hPeq).symm

/-- **Production-matrix characterization of normalized Riordan arrays.** A lower-triangular matrix
`M : Matrix ℕ ℕ R` with `M 0 0 = 1` and unit diagonal entries is the matrix of a normalized
Riordan array `D` if and only if columns `k + 1` of its production matrix have the Toeplitz form
`if k ≤ r then a (r - k) else 0` for some sequence `a : ℕ → R` with `IsUnit (a 0)`. -/
theorem exists_normalized_riordanArray_iff_productionMatrix {R : Type*} [CommRing R]
    {M : Matrix ℕ ℕ R} (hM : M.IsLowerTriangular) (hM₀ : M 0 0 = 1)
    (hd : ∀ n, IsUnit (M n n)) :
    (∃ D : Combinatorics.RiordanArray R, D.IsNormalized ∧ D.toMatrix = M) ↔
      ∃ a : ℕ → R, IsUnit (a 0) ∧
        ∀ r k : ℕ, productionMatrix M hM hd r (k + 1) = if k ≤ r then a (r - k) else 0 := by
  constructor
  · rintro ⟨D, hD, rfl⟩
    refine ⟨D.aSeq, ?_, fun r k ↦ productionMatrix_riordanArray_succ D r k⟩
    rw [D.aSeq_zero]
    exact D.isUnit_coeff_one_f
  · rintro ⟨a, ha₀, hprod⟩
    let z : ℕ → R := fun r ↦ productionMatrix M hM hd r 0
    have hzrec : ∀ n : ℕ, M (n + 1) 0 = ∑ j ∈ Finset.range (n + 1), z j * M n j := by
      intro n
      rw [apply_succ_eq_sum_productionMatrix M hM hd n 0]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [z, mul_comm]
    have harec : ∀ n k : ℕ, M (n + 1) (k + 1) =
        ∑ j ∈ Finset.range (n - k + 1), a j * M n (k + j) := by
      intro n k
      rw [apply_succ_eq_sum_productionMatrix M hM hd n (k + 1)]
      simp_rw [hprod _ k]
      exact sum_range_shift_mul_entry hM a n k
    obtain ⟨D, ⟨hDM, hD, _, _⟩, _⟩ :=
      Combinatorics.RiordanArray.existsUnique_normalized_of_aSeq_zSeq_recurrence
        hM hM₀ ha₀ hzrec harec
    exact ⟨D, hD, hDM⟩

/-- **Inverse multiplier formula in terms of `A(X)`**: `(D⁻¹).f = X * (D.aSeries)⁻¹`. -/
theorem inv_f_eq_X_mul_inv {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R) :
    (D⁻¹).f = PowerSeries.X * ((D.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  let uA : R⟦X⟧ := ((D.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hmul : D.aSeries * uA = 1 := by
    have hu := Units.mul_inv D.isUnit_aSeries.unit
    rwa [IsUnit.unit_spec] at hu
  calc
    (D⁻¹).f = (D⁻¹).f * (D.aSeries * uA) := by rw [hmul, mul_one]
    _ = ((D⁻¹).f * D.aSeries) * uA := (mul_assoc _ _ _).symm
    _ = PowerSeries.X * uA := by rw [D.inv_f_mul_aSeries_eq_X]

/-- **Inverse column-`0` formula in terms of `(A(X), Z(X))` (product form)**:
`(D⁻¹).g * D.aSeries = D.aSeries - X * D.zSeries hD`. -/
theorem inv_g_mul_aSeries {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R)
    (hD : D.IsNormalized) :
    (D⁻¹).g * D.aSeries = D.aSeries - PowerSeries.X * D.zSeries hD := by
  have hsub := congrArg (PowerSeries.subst (D⁻¹).f) (D.g_mul_one_sub_X_mul_subst_zSeries hD)
  have hf_inv : D.f.subst (D⁻¹).f = PowerSeries.X := by
    rw [← Combinatorics.RiordanArray.mul_f (D⁻¹) D, inv_mul_cancel,
      Combinatorics.RiordanArray.one_f]
  rw [PowerSeries.subst_mul (D⁻¹).hasSubst_f, PowerSeries.subst_sub (D⁻¹).hasSubst_f,
    PowerSeries.subst_one, PowerSeries.subst_mul (D⁻¹).hasSubst_f,
    PowerSeries.subst_X (D⁻¹).hasSubst_f,
    PowerSeries.subst_comp_subst_apply D.hasSubst_f (D⁻¹).hasSubst_f, hf_inv,
    PowerSeries.X_subst] at hsub
  have hinv := congrArg ((D⁻¹).g * ·) hsub
  rw [← mul_assoc, D.inv_g_mul_subst_inv, one_mul, mul_one] at hinv
  have h1g : (D⁻¹).g = 1 - (D⁻¹).f * D.zSeries hD := hinv.symm
  calc
    (D⁻¹).g * D.aSeries = (1 - (D⁻¹).f * D.zSeries hD) * D.aSeries := by rw [h1g]
    _ = D.aSeries - ((D⁻¹).f * D.aSeries) * D.zSeries hD := by ring
    _ = D.aSeries - PowerSeries.X * D.zSeries hD := by rw [D.inv_f_mul_aSeries_eq_X]

/-- **Inverse column-`0` formula in terms of `(A(X), Z(X))` (divided form)**:
`(D⁻¹).g = (D.aSeries - X * D.zSeries hD) * (D.aSeries)⁻¹`. -/
theorem inv_g_eq_sub_mul_inv {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R)
    (hD : D.IsNormalized) :
    (D⁻¹).g =
      (D.aSeries - PowerSeries.X * D.zSeries hD) * ((D.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  let uA : R⟦X⟧ := ((D.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hmul : D.aSeries * uA = 1 := by
    have hu := Units.mul_inv D.isUnit_aSeries.unit
    rwa [IsUnit.unit_spec] at hu
  calc
    (D⁻¹).g = (D⁻¹).g * (D.aSeries * uA) := by rw [hmul, mul_one]
    _ = ((D⁻¹).g * D.aSeries) * uA := (mul_assoc _ _ _).symm
    _ = (D.aSeries - PowerSeries.X * D.zSeries hD) * uA := by rw [inv_g_mul_aSeries D hD]

/-- **$A$-series product law**: for any Riordan arrays `D₁, D₂`,
`(D₁ * D₂).aSeries = D₂.aSeries * D₁.aSeries(X / D₂.aSeries)`. -/
theorem aSeries_mul {R : Type*} [CommRing R] (D₁ D₂ : Combinatorics.RiordanArray R) :
    (D₁ * D₂).aSeries =
      D₂.aSeries * D₁.aSeries.subst
        (PowerSeries.X * ((D₂.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  let U₂ : R⟦X⟧ := ((D₂.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  refine ((D₁ * D₂).eq_aSeries_of_f_eq_X_mul_subst ?_).symm
  have hs : PowerSeries.HasSubst ((D₁ * D₂).f) := (D₁ * D₂).hasSubst_f
  have hXU₂ : (D₂⁻¹).f = PowerSeries.X * U₂ := inv_f_eq_X_mul_inv D₂
  have hsU₂ : PowerSeries.HasSubst (PowerSeries.X * U₂) := by
    rw [← hXU₂]; exact (D₂⁻¹).hasSubst_f
  have harg : (PowerSeries.X * U₂).subst ((D₁ * D₂).f) = D₁.f := by
    rw [← hXU₂, Combinatorics.RiordanArray.mul_f,
      ← PowerSeries.subst_comp_subst_apply D₂.hasSubst_f D₁.hasSubst_f (D₂⁻¹).f]
    have h2 : (D₂⁻¹).f.subst D₂.f = PowerSeries.X := by
      rw [← Combinatorics.RiordanArray.mul_f D₂ D₂⁻¹, mul_inv_cancel,
        Combinatorics.RiordanArray.one_f]
    rw [h2, PowerSeries.subst_X D₁.hasSubst_f]
  change (D₁ * D₂).f = PowerSeries.X * (D₂.aSeries * D₁.aSeries.subst (PowerSeries.X * U₂)).subst
    ((D₁ * D₂).f)
  rw [PowerSeries.subst_mul hs, PowerSeries.subst_comp_subst_apply hsU₂ hs D₁.aSeries,
    harg, Combinatorics.RiordanArray.mul_f]
  calc
    D₂.f.subst D₁.f
        = (PowerSeries.X * D₂.aSeries.subst D₂.f).subst D₁.f := by
            conv_lhs => rw [D₂.f_eq_X_mul_subst_aSeries]
    _ = D₁.f * D₂.aSeries.subst (D₂.f.subst D₁.f) := by
          rw [PowerSeries.subst_mul D₁.hasSubst_f, PowerSeries.subst_X D₁.hasSubst_f,
            PowerSeries.subst_comp_subst_apply D₂.hasSubst_f D₁.hasSubst_f D₂.aSeries]
    _ = (PowerSeries.X * D₁.aSeries.subst D₁.f) * D₂.aSeries.subst ((D₁ * D₂).f) := by
          conv_lhs => lhs; rw [D₁.f_eq_X_mul_subst_aSeries]
          rfl
    _ = PowerSeries.X * (D₂.aSeries.subst ((D₁ * D₂).f) * D₁.aSeries.subst D₁.f) := by
          ring

/-- **$Z$-series product law (product form)**: for normalized Riordan arrays `D₁, D₂`,
`((D₁ * D₂).zSeries (h₁.mul h₂)) * D₂.aSeries` equals
`D₂.zSeries h₂ * (D₁ * D₂).aSeries + D₁.zSeries h₁ (X / D₂.aSeries) *
(D₂.aSeries - X * D₂.zSeries h₂)`. -/
theorem zSeries_mul_mul_aSeries {R : Type*} [CommRing R]
    {D₁ D₂ : Combinatorics.RiordanArray R}
    (h₁ : D₁.IsNormalized) (h₂ : D₂.IsNormalized) :
    (D₁ * D₂).zSeries (h₁.mul h₂) * D₂.aSeries =
      D₂.zSeries h₂ * (D₁ * D₂).aSeries +
        (D₁.zSeries h₁).subst
            (PowerSeries.X * ((D₂.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
          (D₂.aSeries - PowerSeries.X * D₂.zSeries h₂) := by
  let U₂ : R⟦X⟧ := ((D₂.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hmulU₂ : D₂.aSeries * U₂ = 1 := by
    have hu := Units.mul_inv D₂.isUnit_aSeries.unit
    rwa [IsUnit.unit_spec] at hu
  have hXU₂ : (D₂⁻¹).f = PowerSeries.X * U₂ := inv_f_eq_X_mul_inv D₂
  have hA₃_eq : (D₁ * D₂).aSeries = D₂.aSeries * D₁.aSeries.subst (PowerSeries.X * U₂) :=
    aSeries_mul D₁ D₂
  have hinv₃ : ((D₁ * D₂)⁻¹).g = (D₂⁻¹).g * (D₁⁻¹).g.subst (PowerSeries.X * U₂) := by
    rw [mul_inv_rev, Combinatorics.RiordanArray.mul_g, hXU₂]
  have h₃ := inv_g_mul_aSeries (D₁ * D₂) (h₁.mul h₂)
  have h₂g := inv_g_mul_aSeries D₂ h₂
  have h₁g := congrArg (PowerSeries.subst (D₂⁻¹).f) (inv_g_mul_aSeries D₁ h₁)
  rw [PowerSeries.subst_mul (D₂⁻¹).hasSubst_f, PowerSeries.subst_sub (D₂⁻¹).hasSubst_f,
    PowerSeries.subst_mul (D₂⁻¹).hasSubst_f, PowerSeries.subst_X (D₂⁻¹).hasSubst_f, hXU₂] at h₁g
  have h₁A₃ :
      ((D₁⁻¹).g.subst (PowerSeries.X * U₂)) * (D₁ * D₂).aSeries =
        (D₁ * D₂).aSeries - PowerSeries.X * (D₁.zSeries h₁).subst (PowerSeries.X * U₂) := by
    calc
      ((D₁⁻¹).g.subst (PowerSeries.X * U₂)) * (D₁ * D₂).aSeries
          = D₂.aSeries * (((D₁⁻¹).g.subst (PowerSeries.X * U₂)) *
              D₁.aSeries.subst (PowerSeries.X * U₂)) := by
            rw [hA₃_eq]
            ring
      _ = D₂.aSeries * (D₁.aSeries.subst (PowerSeries.X * U₂) -
            (PowerSeries.X * U₂) * (D₁.zSeries h₁).subst (PowerSeries.X * U₂)) := by
            rw [h₁g]
      _ = (D₁ * D₂).aSeries -
            PowerSeries.X * (D₂.aSeries * U₂) * (D₁.zSeries h₁).subst (PowerSeries.X * U₂) := by
            rw [hA₃_eq]
            ring
      _ = (D₁ * D₂).aSeries - PowerSeries.X * (D₁.zSeries h₁).subst (PowerSeries.X * U₂) := by
            rw [hmulU₂, mul_one]
  have hXeq :
      PowerSeries.X * ((D₁ * D₂).zSeries (h₁.mul h₂) * D₂.aSeries) =
        PowerSeries.X *
          (D₂.zSeries h₂ * (D₁ * D₂).aSeries +
            (D₁.zSeries h₁).subst (PowerSeries.X * U₂) *
              (D₂.aSeries - PowerSeries.X * D₂.zSeries h₂)) := by
    have h₃' : PowerSeries.X * (D₁ * D₂).zSeries (h₁.mul h₂) =
        (D₁ * D₂).aSeries - ((D₁ * D₂)⁻¹).g * (D₁ * D₂).aSeries := by
      linear_combination h₃
    calc
      PowerSeries.X * ((D₁ * D₂).zSeries (h₁.mul h₂) * D₂.aSeries)
          = (PowerSeries.X * (D₁ * D₂).zSeries (h₁.mul h₂)) * D₂.aSeries :=
            (mul_assoc _ _ _).symm
      _ = ((D₁ * D₂).aSeries - ((D₁ * D₂)⁻¹).g * (D₁ * D₂).aSeries) * D₂.aSeries := by
            rw [h₃']
      _ = (D₁ * D₂).aSeries * D₂.aSeries -
            ((D₂⁻¹).g * D₂.aSeries) *
              (((D₁⁻¹).g.subst (PowerSeries.X * U₂)) * (D₁ * D₂).aSeries) := by
            rw [hinv₃]
            ring
      _ = (D₁ * D₂).aSeries * D₂.aSeries -
            (D₂.aSeries - PowerSeries.X * D₂.zSeries h₂) *
              ((D₁ * D₂).aSeries -
                PowerSeries.X * (D₁.zSeries h₁).subst (PowerSeries.X * U₂)) := by
            rw [h₂g, h₁A₃]
      _ = PowerSeries.X *
            (D₂.zSeries h₂ * (D₁ * D₂).aSeries +
              (D₁.zSeries h₁).subst (PowerSeries.X * U₂) *
                (D₂.aSeries - PowerSeries.X * D₂.zSeries h₂)) := by
            ring
  simpa only [PowerSeries.shift_X_mul] using congrArg PowerSeries.shift hXeq

/-- **$Z$-series product law (divided form)**: for normalized Riordan arrays `D₁, D₂`,
`(D₁ * D₂).zSeries (h₁.mul h₂)` equals
`(D₂.zSeries h₂ * (D₁ * D₂).aSeries + D₁.zSeries h₁ (X / D₂.aSeries) *
(D₂.aSeries - X * D₂.zSeries h₂)) * (D₂.aSeries)⁻¹`. -/
theorem zSeries_mul_eq {R : Type*} [CommRing R]
    {D₁ D₂ : Combinatorics.RiordanArray R}
    (h₁ : D₁.IsNormalized) (h₂ : D₂.IsNormalized) :
    (D₁ * D₂).zSeries (h₁.mul h₂) =
      (D₂.zSeries h₂ * (D₁ * D₂).aSeries +
        (D₁.zSeries h₁).subst
            (PowerSeries.X * ((D₂.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
          (D₂.aSeries - PowerSeries.X * D₂.zSeries h₂)) *
        ((D₂.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  let U₂ : R⟦X⟧ := ((D₂.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hmul : D₂.aSeries * U₂ = 1 := by
    have hu := Units.mul_inv D₂.isUnit_aSeries.unit
    rwa [IsUnit.unit_spec] at hu
  calc
    (D₁ * D₂).zSeries (h₁.mul h₂)
        = (D₁ * D₂).zSeries (h₁.mul h₂) * (D₂.aSeries * U₂) := by rw [hmul, mul_one]
    _ = ((D₁ * D₂).zSeries (h₁.mul h₂) * D₂.aSeries) * U₂ := (mul_assoc _ _ _).symm
    _ = _ := by rw [zSeries_mul_mul_aSeries h₁ h₂]

end LowerTriangularAndProduction

end Papers.arxiv_2505_16718
