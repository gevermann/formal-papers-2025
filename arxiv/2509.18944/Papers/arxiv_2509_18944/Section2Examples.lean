module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadya Nabahi, Vladimir Shpilrain, "Easy estimates of Lyapunov exponents for random products of
matrices", arXiv:2509.18944v5 (2026-07-28), https://arxiv.org/abs/2509.18944. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_18944.Theorem1

import Mathlib.Probability.Independence.Integration

/-!
# Section 2 Average-Growth Examples and Concrete Matrix Families (`arXiv:2509.18944v5`)

This module formalizes the concrete `2 × 2` matrix families, entrywise expectation and
absolute-expectation recurrences, exact dominant eigenvalues, and `Θ(μ^n)` / `O(μ^n)` expected
max-norm asymptotics from Sections 1 and 2 of Nabahi and Shpilrain (`arXiv:2509.18944v5`):

1. **Shear matrix family `(A(k), B(m))` at `p = 1 / 2`**:
   * `shearA k = [[1, k], [0, 1]]` and `shearB m = [[1, 0], [m, 1]]` (`det = 1`, entrywise
     nonnegative for `0 ≤ k, m`) have expectation matrix `shearExpectation k m = [[1, k / 2],
     [m / 2, 1]]`.
   * Both rows of the `n`-step random product satisfy the coupled linear recurrence
     `aBar (n + 1) = aBar n + (m / 2) * bBar n`, `bBar (n + 1) = (k / 2) * aBar n + bBar n`
     (`shear_expected_recurrence` and `shear_expected_rowVec_eq`).
   * For `0 < k` and `0 < m`, `shearExpectation k m` has distinct real eigenvalues with largest
     positive eigenvalue `1 + √(km) / 2`, yielding `Θ((1 + √(km) / 2) ^ n)` expected max-norm
     growth (`shear_expected_matrixMaxNorm_theta`).
2. **Symmetric and negative-parameter shear specializations**:
   * `A(1), B(1)`: recurrence, vector form
     `![aBar n, bBar n] = (shearExpectation 1 1) ^ n *ᵥ ![1, 0]`, largest eigenvalue `3 / 2`, and
     `Θ((3 / 2) ^ n)` growth.
   * `A(2), B(2)`: recurrence `aBar (n + 1) = aBar n + bBar n`, `bBar (n + 1) = aBar n + bBar n`,
     largest eigenvalue `2`, and `Θ(2 ^ n)` growth.
   * `A(k), B(k)` for `0 < k`: largest eigenvalue `1 + k / 2` and
     `Θ((1 + k / 2) ^ n)` growth.
   * Negative parameters `k < 0` and `k, m < 0`: conjugation by
     `shearSignConj = diag(1, -1)` preserves `matrixMaxNorm` pathwise
     (`matrixMaxNorm_binaryRandMatProd_shear_neg`), yielding both `O((1 + |k| / 2) ^ n)` via
     `binaryAbsExpectation` and exact `Θ((1 + |k| / 2) ^ n)` and `Θ((1 + √(km) / 2) ^ n)` growth.
3. **Signed-entry `2 × 2` example**:
   * `sec22A = [[-2, 1], [3, 1]]` (`det = -5`) and `sec22B = [[1, 0], [1, 1]]` (`det = 1`) at
     `p = 1 / 2` satisfy the coupled absolute-value expectation inequality recurrence
     (`sec22_expected_abs_recurrence`) with `sec22AbsExpectation = [[3 / 2, 1 / 2], [2, 1]]`.
   * The true simple dominant eigenvalue of `sec22AbsExpectation` is `(5 + √17) / 4 < 1 + √2`
     (whereas `1 + √2` is not a root of `sec22AbsExpectation.charpoly`), giving the sharp upper
     bound `O(((5 + √17) / 4) ^ n)` and the relaxed bound `O((1 + √2) ^ n)`.
4. **Pollicott's positive `2 × 2` matrices**:
   * `pollicottA = [[2, 1], [1, 1]]` and `pollicottB = [[3, 1], [2, 1]]` (`det = 1`, strictly
     positive entries) have expectation matrix `pollicottExpectation = [[5 / 2, 1], [3 / 2, 1]]`
     and transpose recurrence matrix `pollicottExpectationᵀ = [[5 / 2, 3 / 2], [1, 1]]`, with
     largest eigenvalue `μ = (7 + √33) / 4 ∈ (3.186, 3.187)` and `Θ(μ ^ n)` growth.
5. **Singular nonnegative `2 × 2` example (Section 1)**:
   * `singularA = [[0, 0], [2, 1]]` and `singularB = [[0, 2], [0, 1]]` (`det = 0`) at `p = 1 / 2`
     have expectation matrix `singularExpectation = [[0, 1], [1, 1]]` (distinct from `[[0, 1],
     [1, 2]]`) with simple dominant eigenvalue `(1 + √5) / 2 < 1 + √2`, giving
     `Θ(((1 + √5) / 2) ^ n)` expected max-norm growth (and `O((1 + √2) ^ n)`).

## Main declarations

* `Papers.arxiv_2509_18944.shearA`, `Papers.arxiv_2509_18944.shearA_def`,
  `Papers.arxiv_2509_18944.shearA_apply`, `Papers.arxiv_2509_18944.shearA_nonneg`,
  `Papers.arxiv_2509_18944.shearA_det_eq_one`
* `Papers.arxiv_2509_18944.shearB`, `Papers.arxiv_2509_18944.shearB_def`,
  `Papers.arxiv_2509_18944.shearB_apply`, `Papers.arxiv_2509_18944.shearB_nonneg`,
  `Papers.arxiv_2509_18944.shearB_det_eq_one`
* `Papers.arxiv_2509_18944.shearExpectation`, `Papers.arxiv_2509_18944.shearExpectation_def`,
  `Papers.arxiv_2509_18944.shearExpectation_eq`,
  `Papers.arxiv_2509_18944.shearExpectation_apply`,
  `Papers.arxiv_2509_18944.shearExpectation_transpose_self`,
  `Papers.arxiv_2509_18944.shear_expected_recurrence`,
  `Papers.arxiv_2509_18944.shear_expected_rowVec_eq`,
  `Papers.arxiv_2509_18944.hasDistinctRealEigenvalues_shearExpectation`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_shearExpectation`,
  `Papers.arxiv_2509_18944.shear_expected_matrixMaxNorm_theta`
* `Papers.arxiv_2509_18944.shearExpectation_one_eq`,
  `Papers.arxiv_2509_18944.shear_one_expected_recurrence`,
  `Papers.arxiv_2509_18944.shear_one_expected_rowVec_eq`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_shearExpectation_one`,
  `Papers.arxiv_2509_18944.shear_one_expected_matrixMaxNorm_theta`
* `Papers.arxiv_2509_18944.shearExpectation_two_eq`,
  `Papers.arxiv_2509_18944.shear_two_expected_recurrence`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_shearExpectation_two`,
  `Papers.arxiv_2509_18944.shear_two_expected_matrixMaxNorm_theta`
* `Papers.arxiv_2509_18944.shearExpectation_diag_eq`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_shearExpectation_diag`,
  `Papers.arxiv_2509_18944.shear_diag_expected_matrixMaxNorm_theta`
* `Papers.arxiv_2509_18944.pollicottA`, `Papers.arxiv_2509_18944.pollicottA_def`,
  `Papers.arxiv_2509_18944.pollicottA_apply`, `Papers.arxiv_2509_18944.pollicottA_nonneg`,
  `Papers.arxiv_2509_18944.pollicottA_pos`, `Papers.arxiv_2509_18944.pollicottA_det_eq_one`
* `Papers.arxiv_2509_18944.pollicottB`, `Papers.arxiv_2509_18944.pollicottB_def`,
  `Papers.arxiv_2509_18944.pollicottB_apply`, `Papers.arxiv_2509_18944.pollicottB_nonneg`,
  `Papers.arxiv_2509_18944.pollicottB_pos`, `Papers.arxiv_2509_18944.pollicottB_det_eq_one`
* `Papers.arxiv_2509_18944.pollicottExpectation`,
  `Papers.arxiv_2509_18944.pollicottExpectation_def`,
  `Papers.arxiv_2509_18944.pollicottExpectation_eq`,
  `Papers.arxiv_2509_18944.pollicottExpectation_apply`,
  `Papers.arxiv_2509_18944.pollicottExpectation_transpose_eq`,
  `Papers.arxiv_2509_18944.pollicott_expected_recurrence`,
  `Papers.arxiv_2509_18944.pollicott_expected_rowVec_eq`,
  `Papers.arxiv_2509_18944.pollicottExpectation_transpose_charpoly`,
  `Papers.arxiv_2509_18944.hasDistinctRealEigenvalues_pollicottExpectation`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_pollicottExpectation`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_pollicottExpectation_transpose`,
  `Papers.arxiv_2509_18944.pollicott_root_bounds`,
  `Papers.arxiv_2509_18944.pollicott_expected_matrixMaxNorm_theta`
* `Papers.arxiv_2509_18944.sec22A`, `Papers.arxiv_2509_18944.sec22A_def`,
  `Papers.arxiv_2509_18944.sec22A_apply`, `Papers.arxiv_2509_18944.sec22A_det_eq`,
  `Papers.arxiv_2509_18944.sec22B`, `Papers.arxiv_2509_18944.sec22B_def`,
  `Papers.arxiv_2509_18944.sec22B_apply`, `Papers.arxiv_2509_18944.sec22B_det_eq`
* `Papers.arxiv_2509_18944.sec22AbsExpectation`,
  `Papers.arxiv_2509_18944.sec22AbsExpectation_def`,
  `Papers.arxiv_2509_18944.sec22AbsExpectation_eq`,
  `Papers.arxiv_2509_18944.sec22AbsExpectation_apply`,
  `Papers.arxiv_2509_18944.sec22_expected_abs_recurrence`,
  `Papers.arxiv_2509_18944.hasDistinctRealEigenvalues_sec22AbsExpectation`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_sec22AbsExpectation`,
  `Papers.arxiv_2509_18944.isSimpleDominantEigenvalue_sec22AbsExpectation`,
  `Papers.arxiv_2509_18944.not_isRoot_one_add_sqrt_two_sec22AbsExpectation`,
  `Papers.arxiv_2509_18944.sec22_eigenvalue_lt_one_add_sqrt_two`,
  `Papers.arxiv_2509_18944.sec22_expected_matrixMaxNorm_O_sharp`,
  `Papers.arxiv_2509_18944.sec22_expected_matrixMaxNorm_O`
* `Papers.arxiv_2509_18944.shearSignConj`, `Papers.arxiv_2509_18944.shearSignConj_def`,
  `Papers.arxiv_2509_18944.shearSignConj_apply`,
  `Papers.arxiv_2509_18944.shearA_mul_neg`, `Papers.arxiv_2509_18944.shearB_mul_neg`,
  `Papers.arxiv_2509_18944.shearSignConj_mul_self`,
  `Papers.arxiv_2509_18944.shearSignConj_mul_shearA_mul_shearSignConj`,
  `Papers.arxiv_2509_18944.shearSignConj_mul_shearB_mul_shearSignConj`,
  `Papers.arxiv_2509_18944.matrixMaxNorm_binaryRandMatProd_shear_neg`,
  `Papers.arxiv_2509_18944.shear_diag_expected_matrixMaxNorm_O_of_neg`,
  `Papers.arxiv_2509_18944.shear_diag_expected_matrixMaxNorm_theta_of_neg`,
  `Papers.arxiv_2509_18944.shear_expected_matrixMaxNorm_theta_of_neg`
* `Papers.arxiv_2509_18944.singularA`, `Papers.arxiv_2509_18944.singularA_def`,
  `Papers.arxiv_2509_18944.singularA_apply`, `Papers.arxiv_2509_18944.singularA_nonneg`,
  `Papers.arxiv_2509_18944.singularA_det_eq_zero`,
  `Papers.arxiv_2509_18944.singularB`, `Papers.arxiv_2509_18944.singularB_def`,
  `Papers.arxiv_2509_18944.singularB_apply`, `Papers.arxiv_2509_18944.singularB_nonneg`,
  `Papers.arxiv_2509_18944.singularB_det_eq_zero`
* `Papers.arxiv_2509_18944.singularExpectation`,
  `Papers.arxiv_2509_18944.singularExpectation_def`,
  `Papers.arxiv_2509_18944.singularExpectation_eq`,
  `Papers.arxiv_2509_18944.singularExpectation_apply`,
  `Papers.arxiv_2509_18944.hasDistinctRealEigenvalues_singularExpectation`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_singularExpectation`,
  `Papers.arxiv_2509_18944.isSimpleDominantEigenvalue_singularExpectation`,
  `Papers.arxiv_2509_18944.singularExpectation_ne_one_two`,
  `Papers.arxiv_2509_18944.not_isRoot_one_add_sqrt_two_singularExpectation`,
  `Papers.arxiv_2509_18944.singular_eigenvalue_lt_one_add_sqrt_two`,
  `Papers.arxiv_2509_18944.singular_expected_matrixMaxNorm_theta`,
  `Papers.arxiv_2509_18944.singular_expected_matrixMaxNorm_O`

## Source correspondence

* `Lyapunov_exp.tex` (`arXiv:2509.18944v5`, 2026-07-28):
  * `Section 1` singular example (L114-116): singular pair `A = [[0, 0], [2, 1]]`,
    `B = [[0, 2], [0, 1]]` at `p = 1 / 2` with expectation matrix `[[0, 1], [1, 1]]` (noting
    the L116 `(1, 1)` entry slip `2` vs `1`) and dominant eigenvalue `(1 + √5) / 2 < 1 + √2`,
    formalized in `singularA`, `singularB`, `singularExpectation`,
    `hasDistinctRealEigenvalues_singularExpectation`, `isLargestPosEigenvalue_singularExpectation`,
    `isSimpleDominantEigenvalue_singularExpectation`, `singularExpectation_ne_one_two`,
    `not_isRoot_one_add_sqrt_two_singularExpectation`, `singular_eigenvalue_lt_one_add_sqrt_two`,
    `singular_expected_matrixMaxNorm_theta`, and `singular_expected_matrixMaxNorm_O`.
  * `Section 2` (`\label{growthav}`, L138-150): shear pair `A(k), B(m)` at `p = 1 / 2`, formalized
    in `shearA`, `shearB`, `shearExpectation`, `shear_expected_recurrence`,
    `shear_expected_rowVec_eq`, `hasDistinctRealEigenvalues_shearExpectation`,
    `isLargestPosEigenvalue_shearExpectation`, and `shear_expected_matrixMaxNorm_theta`.
  * `§2.1` (`\label{growthav11}`, L155-178): `A(1), B(1)` recurrence, vector identity
    `(\bar a_n, \bar b_n) = M^n \cdot (1, 0)`, and `μ = 3 / 2`, formalized in
    `shear_one_expected_recurrence`, `shear_one_expected_rowVec_eq`,
    `isLargestPosEigenvalue_shearExpectation_one`, and `shear_one_expected_matrixMaxNorm_theta`.
  * `§2.2` (`\label{growthav1-1}`, L181-201): signed-entry pair `A = [[-2, 1], [3, 1]]`,
    `B = [[1, 0], [1, 1]]`, absolute expectation `[[3 / 2, 1 / 2], [2, 1]]`, inequality
    recurrence, and true dominant eigenvalue `(5 + √17) / 4 < 1 + √2`, formalized in `sec22A`,
    `sec22B`, `sec22AbsExpectation`, `sec22_expected_abs_recurrence`,
    `hasDistinctRealEigenvalues_sec22AbsExpectation`, `isLargestPosEigenvalue_sec22AbsExpectation`,
    `isSimpleDominantEigenvalue_sec22AbsExpectation`,
    `not_isRoot_one_add_sqrt_two_sec22AbsExpectation`, `sec22_eigenvalue_lt_one_add_sqrt_two`,
    `sec22_expected_matrixMaxNorm_O_sharp`, and `sec22_expected_matrixMaxNorm_O`.
  * `§2.3` (`\label{cut}`, L211-227): triangle-inequality mechanism for Proposition 1(b), mirrored
    in `sec22_expected_abs_recurrence` and `sec22_expected_matrixMaxNorm_O_sharp`.
  * `§2.4` (`\label{growthav22}`, L235-245) and `Section 4` (Example (2) L353; L343): diagonal
    shear pair `(A(k), B(k))` for `k > 0` with `μ = 1 + k / 2`, `A(2), B(2)` (`μ = 2`), and the
    negative-parameter cases (`k < 0` and `k, m < 0`), formalized in `shear_two_*`,
    `shearExpectation_diag_eq`, `isLargestPosEigenvalue_shearExpectation_diag`,
    `shear_diag_expected_matrixMaxNorm_theta`, `shearA_mul_neg`, `shearB_mul_neg`,
    `shearSignConj`, `matrixMaxNorm_binaryRandMatProd_shear_neg`,
    `shear_diag_expected_matrixMaxNorm_O_of_neg`,
    `shear_diag_expected_matrixMaxNorm_theta_of_neg`, and
    `shear_expected_matrixMaxNorm_theta_of_neg`.
  * `§2.5` (`\label{Pollicottmatrices}`, L251-272): Pollicott's matrices `A`, `B`, recurrence
    relations (noting transpose convention `Mᵀ = [[5 / 2, 3 / 2], [1, 1]]`), largest eigenvalue
    `(7 + √33) / 4 ≈ 3.186`, and `Θ(μ^n)` growth, formalized in `pollicottA`, `pollicottB`,
    `pollicottExpectation`, `pollicott_expected_recurrence`, `pollicott_expected_rowVec_eq`,
    `pollicottExpectation_transpose_charpoly`, `isLargestPosEigenvalue_pollicottExpectation`,
    `isLargestPosEigenvalue_pollicottExpectation_transpose`, `pollicott_root_bounds`, and
    `pollicott_expected_matrixMaxNorm_theta`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Papers.arxiv_2509_18944

namespace Papers.arxiv_2509_18944

section Helpers

private lemma binary_fin_two_expected_recurrence
    (A B : Matrix (Fin 2) (Fin 2) ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : Fin 2) (n : ℕ) :
    (∫ ω, (binaryRandMatProd A B (n + 1) ω) i 0 ∂(binaryProdLaw p hp0 hp1) =
      binaryExpectation p A B 0 0 *
        ∫ ω, (binaryRandMatProd A B n ω) i 0 ∂(binaryProdLaw p hp0 hp1) +
      binaryExpectation p A B 1 0 *
        ∫ ω, (binaryRandMatProd A B n ω) i 1 ∂(binaryProdLaw p hp0 hp1)) ∧
    (∫ ω, (binaryRandMatProd A B (n + 1) ω) i 1 ∂(binaryProdLaw p hp0 hp1) =
      binaryExpectation p A B 0 1 *
        ∫ ω, (binaryRandMatProd A B n ω) i 0 ∂(binaryProdLaw p hp0 hp1) +
      binaryExpectation p A B 1 1 *
        ∫ ω, (binaryRandMatProd A B n ω) i 1 ∂(binaryProdLaw p hp0 hp1)) := by
  simp only [integral_binaryRandMatProd_apply_eq_pow, pow_succ, Matrix.mul_apply,
    Fin.sum_univ_two]
  constructor <;> ring

private lemma binary_fin_two_expected_rowVec_eq
    (A B : Matrix (Fin 2) (Fin 2) ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : Fin 2) (n : ℕ) :
    ![∫ ω, (binaryRandMatProd A B n ω) i 0 ∂(binaryProdLaw p hp0 hp1),
      ∫ ω, (binaryRandMatProd A B n ω) i 1 ∂(binaryProdLaw p hp0 hp1)] =
      ((binaryExpectation p A B)ᵀ) ^ n *ᵥ
        ![(1 : Matrix (Fin 2) (Fin 2) ℝ) i 0, (1 : Matrix (Fin 2) (Fin 2) ℝ) i 1] := by
  ext j
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← Matrix.transpose_pow]
  fin_cases i <;> fin_cases j <;>
    simp [integral_binaryRandMatProd_apply_eq_pow, Matrix.one_apply]

private lemma fin_two_spectral_of_roots_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (μ ν₂ : ℝ)
    (hμ_pos : 0 < μ) (hν_lt : ν₂ < μ)
    (hsum : μ + ν₂ = M 0 0 + M 1 1) (hmul : μ * ν₂ = M 0 0 * M 1 1 - M 0 1 * M 1 0) :
    HasDistinctRealEigenvalues M ∧ IsLargestPosEigenvalue M μ ∧
      (∀ r : ℝ, M.charpoly.IsRoot r ↔ r = μ ∨ r = ν₂) := by
  have hdisc : 0 < (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    have hsq : 0 < (μ - ν₂) ^ 2 := sq_pos_of_pos (sub_pos.mpr hν_lt)
    rw [← hsum, ← hmul]
    linarith
  have hdist : HasDistinctRealEigenvalues M :=
    hasDistinctRealEigenvalues_fin_two_of_disc_pos M hdisc
  have hroot_iff : ∀ r : ℝ, M.charpoly.IsRoot r ↔ r = μ ∨ r = ν₂ := by
    intro r
    rw [Polynomial.IsRoot.def, charpoly_fin_two M, ← hsum, ← hmul]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hfac : r ^ 2 - (μ + ν₂) * r + μ * ν₂ = (r - μ) * (r - ν₂) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  refine ⟨hdist, isLargestPosEigenvalue_iff.mpr
    ⟨hμ_pos, (hroot_iff μ).mpr (Or.inl rfl), fun r hr ↦ ?_⟩, hroot_iff⟩
  rcases (hroot_iff r).mp hr with rfl | rfl
  · exact le_rfl
  · exact hν_lt.le

private lemma fin_two_spectral_of_roots {M : Matrix (Fin 2) (Fin 2) ℝ} (μ ν₂ : ℝ)
    (hμ_pos : 0 < μ) (hν_lt : ν₂ < μ)
    (hsum : μ + ν₂ = M 0 0 + M 1 1) (hmul : μ * ν₂ = M 0 0 * M 1 1 - M 0 1 * M 1 0) :
    HasDistinctRealEigenvalues M ∧ IsLargestPosEigenvalue M μ :=
  let h := fin_two_spectral_of_roots_iff μ ν₂ hμ_pos hν_lt hsum hmul
  ⟨h.1, h.2.1⟩

end Helpers

/-! ### 1. Shear matrices `A(k)`, `B(m)` and general `(k, m)` average growth -/

section ShearMatrices

/-- Upper-triangular `2 × 2` shear matrix `[[1, k], [0, 1]]`. -/
def shearA (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, k], ![0, 1]]

/-- Explicit unfolding of `shearA`. -/
theorem shearA_def (k : ℝ) : shearA k = Matrix.of ![![1, k], ![0, 1]] := by rfl

/-- Entrywise evaluation of `shearA`. -/
@[simp, grind =]
theorem shearA_apply (k : ℝ) (i j : Fin 2) :
    shearA k i j = ![![1, k], ![0, 1]] i j := by rfl

/-- When `0 ≤ k`, every entry of `shearA k` is nonnegative. -/
theorem shearA_nonneg {k : ℝ} (hk : 0 ≤ k) (i j : Fin 2) : 0 ≤ shearA k i j := by
  fin_cases i <;> fin_cases j <;> simp [hk]

/-- The determinant of `shearA k` equals `1`. -/
@[simp, grind =]
theorem shearA_det_eq_one (k : ℝ) : (shearA k).det = 1 := by
  rw [Matrix.det_fin_two]
  simp

/-- Lower-triangular `2 × 2` shear matrix `[[1, 0], [m, 1]]`. -/
def shearB (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![m, 1]]

/-- Explicit unfolding of `shearB`. -/
theorem shearB_def (m : ℝ) : shearB m = Matrix.of ![![1, 0], ![m, 1]] := by rfl

/-- Entrywise evaluation of `shearB`. -/
@[simp, grind =]
theorem shearB_apply (m : ℝ) (i j : Fin 2) :
    shearB m i j = ![![1, 0], ![m, 1]] i j := by rfl

/-- When `0 ≤ m`, every entry of `shearB m` is nonnegative. -/
theorem shearB_nonneg {m : ℝ} (hm : 0 ≤ m) (i j : Fin 2) : 0 ≤ shearB m i j := by
  fin_cases i <;> fin_cases j <;> simp [hm]

/-- The determinant of `shearB m` equals `1`. -/
@[simp, grind =]
theorem shearB_det_eq_one (m : ℝ) : (shearB m).det = 1 := by
  rw [Matrix.det_fin_two]
  simp

/-- Uniform (`p = 1 / 2`) binary expectation matrix `(shearA k + shearB m) / 2`. -/
noncomputable def shearExpectation (k m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  binaryExpectation (1 / 2) (shearA k) (shearB m)

/-- Explicit unfolding of `shearExpectation`. -/
theorem shearExpectation_def (k m : ℝ) :
    shearExpectation k m = binaryExpectation (1 / 2) (shearA k) (shearB m) := by rfl

/-- Explicit `2 × 2` matrix form `[[1, k / 2], [m / 2, 1]]` of `shearExpectation k m`. -/
theorem shearExpectation_eq (k m : ℝ) :
    shearExpectation k m = Matrix.of ![![1, k / 2], ![m / 2, 1]] := by
  ext i j
  rw [shearExpectation_def, binaryExpectation_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Entrywise evaluation of `shearExpectation k m`. -/
@[simp, grind =]
theorem shearExpectation_apply (k m : ℝ) (i j : Fin 2) :
    shearExpectation k m i j = ![![1, k / 2], ![m / 2, 1]] i j := by
  rw [shearExpectation_eq]
  rfl

/-- On the diagonal `m = k`, `shearExpectation k k` is symmetric (`Mᵀ = M`). -/
theorem shearExpectation_transpose_self (k : ℝ) :
    (shearExpectation k k)ᵀ = shearExpectation k k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise linear recurrence relations for both rows (`i = 0` for `(ā_n, b̄_n)` and `i = 1`
for `(c̄_n, d̄_n)`) of the uniform binary random product of `shearA k` and `shearB m`. -/
theorem shear_expected_recurrence (k m : ℝ) (i : Fin 2) (n : ℕ) :
    (∫ ω, (binaryRandMatProd (shearA k) (shearB m) (n + 1) ω) i 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) =
      ∫ ω, (binaryRandMatProd (shearA k) (shearB m) n ω) i 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) +
      (m / 2) * ∫ ω, (binaryRandMatProd (shearA k) (shearB m) n ω) i 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num))) ∧
    (∫ ω, (binaryRandMatProd (shearA k) (shearB m) (n + 1) ω) i 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) =
      (k / 2) * ∫ ω, (binaryRandMatProd (shearA k) (shearB m) n ω) i 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) +
      ∫ ω, (binaryRandMatProd (shearA k) (shearB m) n ω) i 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num))) := by
  have h := binary_fin_two_expected_recurrence (shearA k) (shearB m) (p := 1 / 2)
    (by norm_num) (by norm_num) i n
  simpa only [← shearExpectation_def, shearExpectation_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul] using h

/-- Matrix-power vector closed form for row `i` of the expected random product of `shearA k` and
`shearB m` at `p = 1 / 2`. -/
theorem shear_expected_rowVec_eq (k m : ℝ) (i : Fin 2) (n : ℕ) :
    ![∫ ω, (binaryRandMatProd (shearA k) (shearB m) n ω) i 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)),
      ∫ ω, (binaryRandMatProd (shearA k) (shearB m) n ω) i 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num))] =
      ((shearExpectation k m)ᵀ) ^ n *ᵥ
        ![(1 : Matrix (Fin 2) (Fin 2) ℝ) i 0, (1 : Matrix (Fin 2) (Fin 2) ℝ) i 1] := by
  rw [shearExpectation_def]
  exact binary_fin_two_expected_rowVec_eq (shearA k) (shearB m) (by norm_num) (by norm_num) i n

private lemma shearExpectation_spectral {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    HasDistinctRealEigenvalues (shearExpectation k m) ∧
      IsLargestPosEigenvalue (shearExpectation k m) (1 + Real.sqrt (k * m) / 2) := by
  have hkm : 0 < k * m := mul_pos hk hm
  have hsqrt_pos : 0 < Real.sqrt (k * m) := Real.sqrt_pos.mpr hkm
  have hsqrt_sq : Real.sqrt (k * m) ^ 2 = k * m := Real.sq_sqrt hkm.le
  refine fin_two_spectral_of_roots (1 + Real.sqrt (k * m) / 2) (1 - Real.sqrt (k * m) / 2)
    (by positivity) (by linarith) ?_ ?_
  · simp
  · simp only [shearExpectation_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    calc
      (1 + Real.sqrt (k * m) / 2) * (1 - Real.sqrt (k * m) / 2)
        = 1 - Real.sqrt (k * m) ^ 2 / 4 := by ring
      _ = 1 - k * m / 4 := by rw [hsqrt_sq]
      _ = 1 - k / 2 * (m / 2) := by ring

/-- For `0 < k` and `0 < m`, `shearExpectation k m` has distinct real eigenvalues. -/
theorem hasDistinctRealEigenvalues_shearExpectation {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    HasDistinctRealEigenvalues (shearExpectation k m) :=
  (shearExpectation_spectral hk hm).1

/-- For `0 < k` and `0 < m`, the largest positive eigenvalue of `shearExpectation k m` is
`1 + Real.sqrt (k * m) / 2`. -/
theorem isLargestPosEigenvalue_shearExpectation {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    IsLargestPosEigenvalue (shearExpectation k m) (1 + Real.sqrt (k * m) / 2) :=
  (shearExpectation_spectral hk hm).2

/-- For `0 < k` and `0 < m`, the expected entrywise max norm of the uniform (`p = 1 / 2`) binary
random product of `shearA k` and `shearB m` grows as `Θ((1 + Real.sqrt (k * m) / 2) ^ n)`. -/
theorem shear_expected_matrixMaxNorm_theta {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * (1 + Real.sqrt (k * m) / 2) ^ n ≤
          ∫ ω, matrixMaxNorm (binaryRandMatProd (shearA k) (shearB m) n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ∧
        ∫ ω, matrixMaxNorm (binaryRandMatProd (shearA k) (shearB m) n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * (1 + Real.sqrt (k * m) / 2) ^ n :=
  binary_expected_matrixMaxNorm_theta_of_nonneg (by norm_num) (by norm_num)
    (shearA_nonneg hk.le) (shearB_nonneg hm.le)
    (hasDistinctRealEigenvalues_shearExpectation hk hm)
    (isLargestPosEigenvalue_shearExpectation hk hm)

end ShearMatrices

/-! ### 2. Symmetric shear specializations: `A(1), B(1)`, `A(2), B(2)`, and `A(k), B(k)` -/

section ShearSpecializations

/-- Explicit `2 × 2` form of `shearExpectation 1 1`. -/
theorem shearExpectation_one_eq :
    shearExpectation 1 1 = Matrix.of ![![1, 1 / 2], ![1 / 2, 1]] :=
  shearExpectation_eq 1 1

/-- Linear recurrence for `(ā_n, b̄_n)` (at `i = 0`) and `(c̄_n, d̄_n)` (at `i = 1`) of random
products of `shearA 1` and `shearB 1` at `p = 1 / 2`. -/
theorem shear_one_expected_recurrence (i : Fin 2) (n : ℕ) :
    (∫ ω, (binaryRandMatProd (shearA 1) (shearB 1) (n + 1) ω) i 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) =
      ∫ ω, (binaryRandMatProd (shearA 1) (shearB 1) n ω) i 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) +
      (1 / 2) * ∫ ω, (binaryRandMatProd (shearA 1) (shearB 1) n ω) i 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num))) ∧
    (∫ ω, (binaryRandMatProd (shearA 1) (shearB 1) (n + 1) ω) i 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) =
      (1 / 2) * ∫ ω, (binaryRandMatProd (shearA 1) (shearB 1) n ω) i 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) +
      ∫ ω, (binaryRandMatProd (shearA 1) (shearB 1) n ω) i 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num))) :=
  shear_expected_recurrence 1 1 i n

/-- Matrix-power vector solution `![ā_n, b̄_n] = (shearExpectation 1 1) ^ n *ᵥ ![1, 0]` for
random products of `shearA 1` and `shearB 1`. -/
theorem shear_one_expected_rowVec_eq (n : ℕ) :
    ![∫ ω, (binaryRandMatProd (shearA 1) (shearB 1) n ω) 0 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)),
      ∫ ω, (binaryRandMatProd (shearA 1) (shearB 1) n ω) 0 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num))] =
      (shearExpectation 1 1) ^ n *ᵥ ![1, 0] := by
  simpa [shearExpectation_transpose_self] using shear_expected_rowVec_eq 1 1 0 n

/-- The largest positive eigenvalue of `shearExpectation 1 1` is `3 / 2`. -/
theorem isLargestPosEigenvalue_shearExpectation_one :
    IsLargestPosEigenvalue (shearExpectation 1 1) (3 / 2) := by
  have h := isLargestPosEigenvalue_shearExpectation (k := 1) (m := 1) one_pos one_pos
  have hval : (1 : ℝ) + Real.sqrt (1 * 1) / 2 = 3 / 2 := by norm_num
  simpa only [hval] using h

/-- Expected entrywise max-norm growth `Θ((3 / 2) ^ n)` for uniform random products of `shearA 1`
and `shearB 1`. -/
theorem shear_one_expected_matrixMaxNorm_theta :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * (3 / 2 : ℝ) ^ n ≤
          ∫ ω, matrixMaxNorm (binaryRandMatProd (shearA 1) (shearB 1) n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ∧
        ∫ ω, matrixMaxNorm (binaryRandMatProd (shearA 1) (shearB 1) n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * (3 / 2 : ℝ) ^ n := by
  have h := shear_expected_matrixMaxNorm_theta (k := 1) (m := 1) one_pos one_pos
  have hval : (1 : ℝ) + Real.sqrt (1 * 1) / 2 = 3 / 2 := by norm_num
  simpa only [hval] using h

/-- Explicit `2 × 2` form of `shearExpectation 2 2`. -/
theorem shearExpectation_two_eq :
    shearExpectation 2 2 = Matrix.of ![![1, 1], ![1, 1]] := by
  simpa using shearExpectation_eq 2 2

/-- Linear recurrence `ā_{n+1} = ā_n + b̄_n`, `b̄_{n+1} = ā_n + b̄_n` for both rows of uniform
random products of `shearA 2` and `shearB 2`. -/
theorem shear_two_expected_recurrence (i : Fin 2) (n : ℕ) :
    (∫ ω, (binaryRandMatProd (shearA 2) (shearB 2) (n + 1) ω) i 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) =
      ∫ ω, (binaryRandMatProd (shearA 2) (shearB 2) n ω) i 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) +
      ∫ ω, (binaryRandMatProd (shearA 2) (shearB 2) n ω) i 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num))) ∧
    (∫ ω, (binaryRandMatProd (shearA 2) (shearB 2) (n + 1) ω) i 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) =
      ∫ ω, (binaryRandMatProd (shearA 2) (shearB 2) n ω) i 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) +
      ∫ ω, (binaryRandMatProd (shearA 2) (shearB 2) n ω) i 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num))) := by
  simpa using shear_expected_recurrence 2 2 i n

/-- The largest positive eigenvalue of `shearExpectation 2 2` is `2`. -/
theorem isLargestPosEigenvalue_shearExpectation_two :
    IsLargestPosEigenvalue (shearExpectation 2 2) 2 := by
  have h := isLargestPosEigenvalue_shearExpectation (k := 2) (m := 2) (by norm_num) (by norm_num)
  have hval : (1 : ℝ) + Real.sqrt (2 * 2) / 2 = 2 := by
    have h4 : Real.sqrt (2 * 2) = 2 := by
      rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  rwa [hval] at h

/-- Expected entrywise max-norm growth `Θ(2 ^ n)` for uniform random products of `shearA 2` and
`shearB 2`. -/
theorem shear_two_expected_matrixMaxNorm_theta :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * (2 : ℝ) ^ n ≤
          ∫ ω, matrixMaxNorm (binaryRandMatProd (shearA 2) (shearB 2) n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ∧
        ∫ ω, matrixMaxNorm (binaryRandMatProd (shearA 2) (shearB 2) n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * (2 : ℝ) ^ n := by
  have h := shear_expected_matrixMaxNorm_theta (k := 2) (m := 2) (by norm_num) (by norm_num)
  have hval : (1 : ℝ) + Real.sqrt (2 * 2) / 2 = 2 := by
    have h4 : Real.sqrt (2 * 2) = 2 := by
      rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  simpa only [hval] using h

/-- Explicit `2 × 2` form of the symmetric shear expectation matrix `shearExpectation k k`. -/
theorem shearExpectation_diag_eq (k : ℝ) :
    shearExpectation k k = Matrix.of ![![1, k / 2], ![k / 2, 1]] :=
  shearExpectation_eq k k

/-- For `0 < k`, the largest positive eigenvalue of `shearExpectation k k` is `1 + k / 2`. -/
theorem isLargestPosEigenvalue_shearExpectation_diag {k : ℝ} (hk : 0 < k) :
    IsLargestPosEigenvalue (shearExpectation k k) (1 + k / 2) := by
  simpa [Real.sqrt_mul_self hk.le] using isLargestPosEigenvalue_shearExpectation hk hk

/-- For `0 < k`, the expected entrywise max norm of uniform random products of `shearA k` and
`shearB k` grows as `Θ((1 + k / 2) ^ n)`. -/
theorem shear_diag_expected_matrixMaxNorm_theta {k : ℝ} (hk : 0 < k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * (1 + k / 2) ^ n ≤
          ∫ ω, matrixMaxNorm (binaryRandMatProd (shearA k) (shearB k) n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ∧
        ∫ ω, matrixMaxNorm (binaryRandMatProd (shearA k) (shearB k) n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * (1 + k / 2) ^ n := by
  simpa [Real.sqrt_mul_self hk.le] using shear_expected_matrixMaxNorm_theta hk hk

end ShearSpecializations

/-! ### 3. Pollicott's positive `2 × 2` matrices -/

section PollicottMatrices

/-- Pollicott's first `2 × 2` positive invertible matrix `[[2, 1], [1, 1]]`. -/
def pollicottA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![1, 1]]

/-- Explicit unfolding of `pollicottA`. -/
theorem pollicottA_def : pollicottA = Matrix.of ![![2, 1], ![1, 1]] := by rfl

/-- Entrywise evaluation of `pollicottA`. -/
@[simp, grind =]
theorem pollicottA_apply (i j : Fin 2) :
    pollicottA i j = ![![2, 1], ![1, 1]] i j := by rfl

/-- Every entry of `pollicottA` is strictly positive. -/
theorem pollicottA_pos (i j : Fin 2) : 0 < pollicottA i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Every entry of `pollicottA` is nonnegative. -/
theorem pollicottA_nonneg (i j : Fin 2) : 0 ≤ pollicottA i j :=
  (pollicottA_pos i j).le

/-- The determinant of `pollicottA` equals `1`. -/
@[simp, grind =]
theorem pollicottA_det_eq_one : pollicottA.det = 1 := by
  rw [Matrix.det_fin_two]
  simp
  norm_num

/-- Pollicott's second `2 × 2` positive invertible matrix `[[3, 1], [2, 1]]`. -/
def pollicottB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3, 1], ![2, 1]]

/-- Explicit unfolding of `pollicottB`. -/
theorem pollicottB_def : pollicottB = Matrix.of ![![3, 1], ![2, 1]] := by rfl

/-- Entrywise evaluation of `pollicottB`. -/
@[simp, grind =]
theorem pollicottB_apply (i j : Fin 2) :
    pollicottB i j = ![![3, 1], ![2, 1]] i j := by rfl

/-- Every entry of `pollicottB` is strictly positive. -/
theorem pollicottB_pos (i j : Fin 2) : 0 < pollicottB i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Every entry of `pollicottB` is nonnegative. -/
theorem pollicottB_nonneg (i j : Fin 2) : 0 ≤ pollicottB i j :=
  (pollicottB_pos i j).le

/-- The determinant of `pollicottB` equals `1`. -/
@[simp, grind =]
theorem pollicottB_det_eq_one : pollicottB.det = 1 := by
  rw [Matrix.det_fin_two]
  simp
  norm_num

/-- Uniform (`p = 1 / 2`) expectation matrix `(pollicottA + pollicottB) / 2`. -/
noncomputable def pollicottExpectation : Matrix (Fin 2) (Fin 2) ℝ :=
  binaryExpectation (1 / 2) pollicottA pollicottB

/-- Explicit unfolding of `pollicottExpectation`. -/
theorem pollicottExpectation_def :
    pollicottExpectation = binaryExpectation (1 / 2) pollicottA pollicottB := by rfl

/-- Explicit `2 × 2` matrix form `[[5 / 2, 1], [3 / 2, 1]]` of `pollicottExpectation`. -/
theorem pollicottExpectation_eq :
    pollicottExpectation = Matrix.of ![![5 / 2, 1], ![3 / 2, 1]] := by
  ext i j
  rw [pollicottExpectation_def, binaryExpectation_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Entrywise evaluation of `pollicottExpectation`. -/
@[simp, grind =]
theorem pollicottExpectation_apply (i j : Fin 2) :
    pollicottExpectation i j = ![![5 / 2, 1], ![3 / 2, 1]] i j := by
  rw [pollicottExpectation_eq]
  rfl

/-- Explicit `2 × 2` form `[[5 / 2, 3 / 2], [1, 1]]` of the row-recurrence transpose matrix
`pollicottExpectationᵀ`. -/
theorem pollicottExpectation_transpose_eq :
    pollicottExpectationᵀ = Matrix.of ![![5 / 2, 3 / 2], ![1, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Linear recurrence relations `ā_{n+1} = (5 / 2) * ā_n + (3 / 2) * b̄_n` and
`b̄_{n+1} = ā_n + b̄_n` for both rows (`i = 0` and `i = 1`) of uniform random products of
`pollicottA` and `pollicottB`. -/
theorem pollicott_expected_recurrence (i : Fin 2) (n : ℕ) :
    (∫ ω, (binaryRandMatProd pollicottA pollicottB (n + 1) ω) i 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) =
      (5 / 2) * ∫ ω, (binaryRandMatProd pollicottA pollicottB n ω) i 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) +
      (3 / 2) * ∫ ω, (binaryRandMatProd pollicottA pollicottB n ω) i 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num))) ∧
    (∫ ω, (binaryRandMatProd pollicottA pollicottB (n + 1) ω) i 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) =
      ∫ ω, (binaryRandMatProd pollicottA pollicottB n ω) i 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) +
      ∫ ω, (binaryRandMatProd pollicottA pollicottB n ω) i 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num))) := by
  have h := binary_fin_two_expected_recurrence pollicottA pollicottB (p := 1 / 2)
    (by norm_num) (by norm_num) i n
  simpa only [← pollicottExpectation_def, pollicottExpectation_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul] using h

/-- Matrix-power vector closed form `![ā_n, b̄_n] = (pollicottExpectationᵀ) ^ n *ᵥ ![1, 0]` for
uniform random products of `pollicottA` and `pollicottB`. -/
theorem pollicott_expected_rowVec_eq (n : ℕ) :
    ![∫ ω, (binaryRandMatProd pollicottA pollicottB n ω) 0 0
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)),
      ∫ ω, (binaryRandMatProd pollicottA pollicottB n ω) 0 1
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num))] =
      (pollicottExpectationᵀ) ^ n *ᵥ ![1, 0] := by
  rw [pollicottExpectation_def]
  exact binary_fin_two_expected_rowVec_eq pollicottA pollicottB (by norm_num) (by norm_num) 0 n

/-- The row-recurrence transpose matrix `pollicottExpectationᵀ` has the same characteristic
polynomial as `pollicottExpectation`. -/
theorem pollicottExpectation_transpose_charpoly :
    (pollicottExpectationᵀ).charpoly = pollicottExpectation.charpoly :=
  Matrix.charpoly_transpose pollicottExpectation

private lemma pollicottExpectation_spectral :
    HasDistinctRealEigenvalues pollicottExpectation ∧
      IsLargestPosEigenvalue pollicottExpectation ((7 + Real.sqrt 33) / 4) := by
  have hsqrt_pos : 0 < Real.sqrt 33 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  refine fin_two_spectral_of_roots ((7 + Real.sqrt 33) / 4) ((7 - Real.sqrt 33) / 4)
    (by linarith) (by linarith) ?_ ?_
  · simp only [pollicottExpectation_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [pollicottExpectation_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, one_mul]
    calc
      ((7 + Real.sqrt 33) / 4) * ((7 - Real.sqrt 33) / 4)
        = (49 - Real.sqrt 33 ^ 2) / 16 := by ring
      _ = (49 - 33) / 16 := by rw [hsqrt_sq]
      _ = 5 / 2 - 3 / 2 := by norm_num

/-- `pollicottExpectation` has distinct real eigenvalues. -/
theorem hasDistinctRealEigenvalues_pollicottExpectation :
    HasDistinctRealEigenvalues pollicottExpectation :=
  pollicottExpectation_spectral.1

/-- The largest positive eigenvalue of `pollicottExpectation` is `(7 + Real.sqrt 33) / 4`. -/
theorem isLargestPosEigenvalue_pollicottExpectation :
    IsLargestPosEigenvalue pollicottExpectation ((7 + Real.sqrt 33) / 4) :=
  pollicottExpectation_spectral.2

/-- The largest positive eigenvalue of the row-recurrence transpose matrix
`pollicottExpectationᵀ = [[5 / 2, 3 / 2], [1, 1]]` is also `(7 + Real.sqrt 33) / 4`. -/
theorem isLargestPosEigenvalue_pollicottExpectation_transpose :
    IsLargestPosEigenvalue (pollicottExpectationᵀ) ((7 + Real.sqrt 33) / 4) := by
  simpa only [isLargestPosEigenvalue_iff, pollicottExpectation_transpose_charpoly] using
    isLargestPosEigenvalue_pollicottExpectation

/-- Numerical bounds `3.186 < (7 + Real.sqrt 33) / 4 < 3.187`. -/
theorem pollicott_root_bounds :
    (3.186 : ℝ) < (7 + Real.sqrt 33) / 4 ∧ (7 + Real.sqrt 33) / 4 < 3.187 := by
  have hlow : (5.744 : ℝ) < Real.sqrt 33 :=
    Real.lt_sqrt_of_sq_lt (by norm_num : (5.744 : ℝ) ^ 2 < 33)
  have hhigh : Real.sqrt 33 < 5.748 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (33 : ℝ) < 5.748 ^ 2)
  exact ⟨by linarith, by linarith⟩

/-- Expected entrywise max-norm growth `Θ(((7 + Real.sqrt 33) / 4) ^ n)` for uniform random
products of `pollicottA` and `pollicottB`. -/
theorem pollicott_expected_matrixMaxNorm_theta :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * ((7 + Real.sqrt 33) / 4) ^ n ≤
          ∫ ω, matrixMaxNorm (binaryRandMatProd pollicottA pollicottB n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ∧
        ∫ ω, matrixMaxNorm (binaryRandMatProd pollicottA pollicottB n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * ((7 + Real.sqrt 33) / 4) ^ n :=
  binary_expected_matrixMaxNorm_theta_of_nonneg (by norm_num) (by norm_num)
    pollicottA_nonneg pollicottB_nonneg
    hasDistinctRealEigenvalues_pollicottExpectation
    isLargestPosEigenvalue_pollicottExpectation

end PollicottMatrices

/-! ### 4. Signed-entry `2 × 2` example -/

section SignedSec22

private lemma integral_abs_binaryRandMatProd_succ_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (i j : ι) :
    ∫ ω, |(binaryRandMatProd A B (n + 1) ω) i j| ∂(binaryProdLaw p hp0 hp1) ≤
      ∑ l : ι, binaryAbsExpectation p A B l j *
        ∫ ω, |(binaryRandMatProd A B n ω) i l| ∂(binaryProdLaw p hp0 hp1) := by
  let μ : Measure (ℕ → Bool) := binaryProdLaw p hp0 hp1
  have hcoord : iIndepFun (fun k (ω : ℕ → Bool) ↦ ω k) μ := by
    rw [show μ = prodLaw (binaryLaw p hp0 hp1) from binaryProdLaw_def p hp0 hp1, prodLaw_def]
    exact iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  have hblock :
      IndepFun (fun (ω : ℕ → Bool) (k : Finset.range n) ↦ ω k)
        (fun (ω : ℕ → Bool) (k : ({n} : Finset ℕ)) ↦ ω k) μ :=
    hcoord.indepFun_finset (Finset.range n) {n}
      (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) fun k ↦ measurable_pi_apply k
  let extPrefix (u : Finset.range n → Bool) (k : ℕ) : Bool :=
    if hk : k ∈ Finset.range n then u ⟨k, hk⟩ else false
  have hextPrefix_m : Measurable extPrefix := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    dsimp only [extPrefix]
    split_ifs with hk
    · exact measurable_pi_apply (⟨k, hk⟩ : Finset.range n)
    · exact measurable_const
  have hindep : ∀ l : ι,
      IndepFun (fun ω ↦ |(binaryRandMatProd A B n ω) i l|)
        (fun ω ↦ |boolMatChoice A B (ω n) l j|) μ := by
    intro l
    have hrand_m : Measurable (fun ω : ℕ → Bool ↦ |(binaryRandMatProd A B n ω) i l|) := by
      rw [binaryRandMatProd_def]
      exact continuous_abs.measurable.comp
        (measurable_randMatProd_apply (boolMatChoice A B) (fun _ _ ↦ Measurable.of_discrete) n i l)
    have hstep_m : Measurable (fun b : Bool ↦ |boolMatChoice A B b l j|) := Measurable.of_discrete
    have hcomp := hblock.comp (hrand_m.comp hextPrefix_m)
      (hstep_m.comp (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩))
    refine hcomp.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
    rw [binaryRandMatProd_def]
    refine congrArg (fun M : Matrix ι ι ℝ ↦ |M i l|) (randMatProd_congr (boolMatChoice A B) n ?_)
    intro k hk
    dsimp only [extPrefix, Finset.restrict]
    split_ifs with hmem
    · rfl
    · exact (hmem (Finset.mem_range.mpr hk)).elim
  have hint_pref : ∀ l : ι, Integrable (fun ω ↦ |(binaryRandMatProd A B n ω) i l|) μ :=
    fun l ↦ (integrable_binaryRandMatProd_apply A B hp0 hp1 n i l).abs
  have hint_step : ∀ l : ι, Integrable (fun ω ↦ |boolMatChoice A B (ω n) l j|) μ := by
    intro l
    have hm : Measurable (fun ω : ℕ → Bool ↦ |boolMatChoice A B (ω n) l j|) :=
      (Measurable.of_discrete : Measurable (fun b : Bool ↦ |boolMatChoice A B b l j|)).comp
        (measurable_pi_apply n)
    refine Integrable.of_bound hm.aestronglyMeasurable (|A l j| + |B l j|)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    cases ω n <;> simp
  have hint_mul : ∀ l ∈ (Finset.univ : Finset ι),
      Integrable (fun ω ↦ |(binaryRandMatProd A B n ω) i l| * |boolMatChoice A B (ω n) l j|) μ :=
    fun l _ ↦ (hindep l).integrable_mul (hint_pref l) (hint_step l)
  have hint_sum : Integrable (fun ω ↦ ∑ l : ι,
      |(binaryRandMatProd A B n ω) i l| * |boolMatChoice A B (ω n) l j|) μ :=
    integrable_finsetSum Finset.univ hint_mul
  have hpoint : ∀ ω : ℕ → Bool, |(binaryRandMatProd A B (n + 1) ω) i j| ≤
      ∑ l : ι, |(binaryRandMatProd A B n ω) i l| * |boolMatChoice A B (ω n) l j| := by
    intro ω
    rw [binaryRandMatProd_succ, Matrix.mul_apply]
    calc
      |∑ l : ι, (binaryRandMatProd A B n ω) i l * boolMatChoice A B (ω n) l j|
        ≤ ∑ l : ι, |(binaryRandMatProd A B n ω) i l * boolMatChoice A B (ω n) l j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : ι, |(binaryRandMatProd A B n ω) i l| * |boolMatChoice A B (ω n) l j| := by
          simp_rw [abs_mul]
  have heval_step : ∀ l : ι,
      ∫ ω, |boolMatChoice A B (ω n) l j| ∂μ = binaryAbsExpectation p A B l j := by
    intro l
    have hpi : Measurable (fun ω : ℕ → Bool ↦ ω n) := measurable_pi_apply n
    have hstep_m : Measurable (fun b : Bool ↦ |boolMatChoice A B b l j|) := Measurable.of_discrete
    have hmap : μ.map (fun ω : ℕ → Bool ↦ ω n) = binaryLaw p hp0 hp1 := by
      dsimp only [μ]
      rw [binaryProdLaw_def, prodLaw_def]
      exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ binaryLaw p hp0 hp1) n
    calc
      ∫ ω, |boolMatChoice A B (ω n) l j| ∂μ
        = ∫ b, |boolMatChoice A B b l j| ∂(μ.map (fun ω : ℕ → Bool ↦ ω n)) :=
          (integral_map hpi.aemeasurable hstep_m.aestronglyMeasurable).symm
      _ = ∫ b, |boolMatChoice A B b l j| ∂(binaryLaw p hp0 hp1) := by rw [hmap]
      _ = absExpectationMatrix (boolMatChoice A B) (binaryLaw p hp0 hp1) l j :=
          (absExpectationMatrix_apply (boolMatChoice A B) (binaryLaw p hp0 hp1) l j).symm
      _ = binaryAbsExpectation p A B l j := by rw [absExpectationMatrix_boolMatChoice_binaryLaw]
  calc
    ∫ ω, |(binaryRandMatProd A B (n + 1) ω) i j| ∂μ
      ≤ ∫ ω, (∑ l : ι, |(binaryRandMatProd A B n ω) i l| * |boolMatChoice A B (ω n) l j|) ∂μ :=
        integral_mono (integrable_binaryRandMatProd_apply A B hp0 hp1 (n + 1) i j).abs
          hint_sum hpoint
    _ = ∑ l : ι, ∫ ω, |(binaryRandMatProd A B n ω) i l| * |boolMatChoice A B (ω n) l j| ∂μ :=
        integral_finsetSum Finset.univ hint_mul
    _ = ∑ l : ι, binaryAbsExpectation p A B l j *
          ∫ ω, |(binaryRandMatProd A B n ω) i l| ∂μ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [(hindep l).integral_fun_mul_eq_mul_integral
          (hint_pref l).aestronglyMeasurable (hint_step l).aestronglyMeasurable,
          heval_step l, mul_comm]

/-- First `2 × 2` signed factor matrix `[[-2, 1], [3, 1]]`. -/
def sec22A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, 1], ![3, 1]]

/-- Explicit unfolding of `sec22A`. -/
theorem sec22A_def : sec22A = Matrix.of ![![-2, 1], ![3, 1]] := by rfl

/-- Entrywise evaluation of `sec22A`. -/
@[simp, grind =]
theorem sec22A_apply (i j : Fin 2) : sec22A i j = ![![-2, 1], ![3, 1]] i j := by rfl

/-- The determinant of `sec22A` equals `-5`. -/
theorem sec22A_det_eq : sec22A.det = -5 := by
  rw [Matrix.det_fin_two]
  simp
  norm_num

/-- Second `2 × 2` factor matrix `[[1, 0], [1, 1]]`. -/
def sec22B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]

/-- Explicit unfolding of `sec22B`. -/
theorem sec22B_def : sec22B = Matrix.of ![![1, 0], ![1, 1]] := by rfl

/-- Entrywise evaluation of `sec22B`. -/
@[simp, grind =]
theorem sec22B_apply (i j : Fin 2) : sec22B i j = ![![1, 0], ![1, 1]] i j := by rfl

/-- The determinant of `sec22B` equals `1`. -/
theorem sec22B_det_eq : sec22B.det = 1 := by
  rw [Matrix.det_fin_two]
  simp

/-- Uniform (`p = 1 / 2`) absolute expectation matrix `(absMatrix sec22A + absMatrix sec22B) / 2`.
-/
noncomputable def sec22AbsExpectation : Matrix (Fin 2) (Fin 2) ℝ :=
  binaryAbsExpectation (1 / 2) sec22A sec22B

/-- Explicit unfolding of `sec22AbsExpectation`. -/
theorem sec22AbsExpectation_def :
    sec22AbsExpectation = binaryAbsExpectation (1 / 2) sec22A sec22B := by rfl

/-- Explicit `2 × 2` matrix form `[[3 / 2, 1 / 2], [2, 1]]` of `sec22AbsExpectation`. -/
theorem sec22AbsExpectation_eq :
    sec22AbsExpectation = Matrix.of ![![3 / 2, 1 / 2], ![2, 1]] := by
  ext i j
  rw [sec22AbsExpectation_def, binaryAbsExpectation_apply]
  fin_cases i <;> fin_cases j <;> simp
  all_goals norm_num

/-- Entrywise evaluation of `sec22AbsExpectation`. -/
@[simp, grind =]
theorem sec22AbsExpectation_apply (i j : Fin 2) :
    sec22AbsExpectation i j = ![![3 / 2, 1 / 2], ![2, 1]] i j := by
  rw [sec22AbsExpectation_eq]
  rfl

/-- Coupled inequality recurrence for expected absolute entry values of uniform random products of
`sec22A` and `sec22B`. -/
theorem sec22_expected_abs_recurrence (i : Fin 2) (n : ℕ) :
    (∫ ω, |(binaryRandMatProd sec22A sec22B (n + 1) ω) i 0|
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
      (3 / 2) * ∫ ω, |(binaryRandMatProd sec22A sec22B n ω) i 0|
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) +
      2 * ∫ ω, |(binaryRandMatProd sec22A sec22B n ω) i 1|
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num))) ∧
    (∫ ω, |(binaryRandMatProd sec22A sec22B (n + 1) ω) i 1|
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
      (1 / 2) * ∫ ω, |(binaryRandMatProd sec22A sec22B n ω) i 0|
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) +
      ∫ ω, |(binaryRandMatProd sec22A sec22B n ω) i 1|
        ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num))) := by
  have h0 := integral_abs_binaryRandMatProd_succ_le sec22A sec22B
    (p := 1 / 2) (by norm_num) (by norm_num) n i 0
  have h1 := integral_abs_binaryRandMatProd_succ_le sec22A sec22B
    (p := 1 / 2) (by norm_num) (by norm_num) n i 1
  simp only [Fin.sum_univ_two, ← sec22AbsExpectation_def, sec22AbsExpectation_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0 h1
  exact ⟨h0, h1⟩

private lemma sec22AbsExpectation_spectral :
    HasDistinctRealEigenvalues sec22AbsExpectation ∧
      IsLargestPosEigenvalue sec22AbsExpectation ((5 + Real.sqrt 17) / 4) ∧
      (∀ r : ℝ, sec22AbsExpectation.charpoly.IsRoot r ↔
        r = (5 + Real.sqrt 17) / 4 ∨ r = (5 - Real.sqrt 17) / 4) := by
  have hsqrt_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  refine fin_two_spectral_of_roots_iff ((5 + Real.sqrt 17) / 4) ((5 - Real.sqrt 17) / 4)
    (by linarith) (by linarith) ?_ ?_
  · simp only [sec22AbsExpectation_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [sec22AbsExpectation_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    calc
      ((5 + Real.sqrt 17) / 4) * ((5 - Real.sqrt 17) / 4)
        = (25 - Real.sqrt 17 ^ 2) / 16 := by ring
      _ = (25 - 17) / 16 := by rw [hsqrt_sq]
      _ = 3 / 2 - 1 / 2 * 2 := by norm_num

/-- `sec22AbsExpectation` has distinct real eigenvalues. -/
theorem hasDistinctRealEigenvalues_sec22AbsExpectation :
    HasDistinctRealEigenvalues sec22AbsExpectation := sec22AbsExpectation_spectral.1

/-- The largest positive eigenvalue of `sec22AbsExpectation` is `(5 + Real.sqrt 17) / 4`. -/
theorem isLargestPosEigenvalue_sec22AbsExpectation :
    IsLargestPosEigenvalue sec22AbsExpectation ((5 + Real.sqrt 17) / 4) :=
  sec22AbsExpectation_spectral.2.1

/-- `(5 + Real.sqrt 17) / 4` is a simple dominant eigenvalue of `sec22AbsExpectation`. -/
theorem isSimpleDominantEigenvalue_sec22AbsExpectation :
    IsSimpleDominantEigenvalue sec22AbsExpectation ((5 + Real.sqrt 17) / 4) := by
  refine hasDistinctRealEigenvalues_unique_largest_implies_simple_dominant
    hasDistinctRealEigenvalues_sec22AbsExpectation isLargestPosEigenvalue_sec22AbsExpectation ?_
  intro r hr hne
  have hsqrt_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 17 < 5 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (17 : ℝ) < 5 ^ 2)
  rcases sec22AbsExpectation_spectral.2.2 r |>.mp hr with rfl | rfl
  · exact (hne rfl).elim
  · exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- `1 + Real.sqrt 2` is not a root of `sec22AbsExpectation.charpoly`. -/
theorem not_isRoot_one_add_sqrt_two_sec22AbsExpectation :
    ¬ sec22AbsExpectation.charpoly.IsRoot (1 + Real.sqrt 2) := by
  intro hroot
  rw [Polynomial.IsRoot.def, charpoly_fin_two sec22AbsExpectation] at hroot
  simp only [sec22AbsExpectation_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hroot
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)
  have heq : (1 + Real.sqrt 2) ^ 2 - (3 / 2 + 1) * (1 + Real.sqrt 2) + (3 / 2 - 1 / 2 * 2) =
      1 - Real.sqrt 2 / 2 := by
    calc
      (1 + Real.sqrt 2) ^ 2 - (3 / 2 + 1) * (1 + Real.sqrt 2) + (3 / 2 - 1 / 2 * 2)
        = Real.sqrt 2 ^ 2 - Real.sqrt 2 / 2 - 1 := by ring
      _ = 2 - Real.sqrt 2 / 2 - 1 := by rw [hsq]
      _ = 1 - Real.sqrt 2 / 2 := by ring
  rw [heq] at hroot
  linarith

/-- The true dominant eigenvalue `(5 + Real.sqrt 17) / 4` of `sec22AbsExpectation` is strictly
smaller than `1 + Real.sqrt 2`. -/
theorem sec22_eigenvalue_lt_one_add_sqrt_two : (5 + Real.sqrt 17) / 4 < 1 + Real.sqrt 2 := by
  have h17 : Real.sqrt 17 < 4.2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (17 : ℝ) < 4.2 ^ 2)
  have h2 : (1.41 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1.41 : ℝ) ^ 2 < 2)
  linarith

/-- Sharp expected entrywise max-norm upper bound `O(((5 + Real.sqrt 17) / 4) ^ n)` for uniform
random products of `sec22A` and `sec22B`. -/
theorem sec22_expected_matrixMaxNorm_O_sharp :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ,
        ∫ ω, matrixMaxNorm (binaryRandMatProd sec22A sec22B n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * ((5 + Real.sqrt 17) / 4) ^ n :=
  binary_expected_matrixMaxNorm_O_of_abs_of_simple_dominant (by norm_num) (by norm_num)
    isSimpleDominantEigenvalue_sec22AbsExpectation

/-- Relaxed expected entrywise max-norm upper bound `O((1 + Real.sqrt 2) ^ n)` for uniform random
products of `sec22A` and `sec22B`. -/
theorem sec22_expected_matrixMaxNorm_O :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ,
        ∫ ω, matrixMaxNorm (binaryRandMatProd sec22A sec22B n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * (1 + Real.sqrt 2) ^ n := by
  obtain ⟨c₂, hc₂, hO⟩ := sec22_expected_matrixMaxNorm_O_sharp
  refine ⟨c₂, hc₂, fun n ↦ (hO n).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) sec22_eigenvalue_lt_one_add_sqrt_two.le n) hc₂.le

end SignedSec22

/-! ### 5. Negative-parameter shear conjugation and asymptotics -/

section NegativeShear

/-- Diagonal sign-conjugation involution `[[1, 0], [0, -1]]`. -/
def shearSignConj : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]

/-- Explicit unfolding of `shearSignConj`. -/
theorem shearSignConj_def : shearSignConj = Matrix.of ![![1, 0], ![0, -1]] := by rfl

/-- Entrywise evaluation of `shearSignConj`. -/
@[simp, grind =]
theorem shearSignConj_apply (i j : Fin 2) :
    shearSignConj i j = ![![1, 0], ![0, -1]] i j := by rfl

/-- `shearA (-k)` is the multiplicative inverse of `shearA k`. -/
theorem shearA_mul_neg (k : ℝ) : shearA k * shearA (-k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `shearB (-m)` is the multiplicative inverse of `shearB m`. -/
theorem shearB_mul_neg (m : ℝ) : shearB m * shearB (-m) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `shearSignConj` squares to the identity matrix. -/
theorem shearSignConj_mul_self : shearSignConj * shearSignConj = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Conjugating `shearA k` by `shearSignConj` negates the off-diagonal shear parameter `k`. -/
theorem shearSignConj_mul_shearA_mul_shearSignConj (k : ℝ) :
    shearSignConj * shearA k * shearSignConj = shearA (-k) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Conjugating `shearB m` by `shearSignConj` negates the off-diagonal shear parameter `m`. -/
theorem shearSignConj_mul_shearB_mul_shearSignConj (m : ℝ) :
    shearSignConj * shearB m * shearSignConj = shearB (-m) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma shearSignConj_mul_binaryRandMatProd_mul_shearSignConj
    (k m : ℝ) (n : ℕ) (ω : ℕ → Bool) :
    shearSignConj * binaryRandMatProd (shearA k) (shearB m) n ω * shearSignConj =
      binaryRandMatProd (shearA (-k)) (shearB (-m)) n ω := by
  induction n with
  | zero => simp [shearSignConj_mul_self]
  | succ n ih =>
    rw [binaryRandMatProd_succ, binaryRandMatProd_succ, ← ih]
    have hstep :
        shearSignConj * boolMatChoice (shearA k) (shearB m) (ω n) * shearSignConj =
          boolMatChoice (shearA (-k)) (shearB (-m)) (ω n) := by
      cases ω n
      · simpa only [boolMatChoice_false] using shearSignConj_mul_shearB_mul_shearSignConj m
      · simpa only [boolMatChoice_true] using shearSignConj_mul_shearA_mul_shearSignConj k
    rw [← hstep]
    calc
      shearSignConj * (binaryRandMatProd (shearA k) (shearB m) n ω *
          boolMatChoice (shearA k) (shearB m) (ω n)) * shearSignConj
        = shearSignConj * binaryRandMatProd (shearA k) (shearB m) n ω *
            (1 * boolMatChoice (shearA k) (shearB m) (ω n) * shearSignConj) := by
            simp [Matrix.mul_assoc]
      _ = shearSignConj * binaryRandMatProd (shearA k) (shearB m) n ω *
            ((shearSignConj * shearSignConj) *
              boolMatChoice (shearA k) (shearB m) (ω n) * shearSignConj) := by
            rw [shearSignConj_mul_self]
      _ = (shearSignConj * binaryRandMatProd (shearA k) (shearB m) n ω * shearSignConj) *
            (shearSignConj * boolMatChoice (shearA k) (shearB m) (ω n) * shearSignConj) := by
            simp [Matrix.mul_assoc]

private lemma matrixMaxNorm_shearSignConj_conj (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixMaxNorm (shearSignConj * M * shearSignConj) = matrixMaxNorm M := by
  have habs : ∀ i j : Fin 2, |(shearSignConj * M * shearSignConj) i j| = |M i j| := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, abs_neg]
  refine le_antisymm ?_ ?_
  · refine (matrixMaxNorm_le_iff (matrixMaxNorm_nonneg M)).mpr fun i j ↦ ?_
    rw [habs]
    exact abs_apply_le_matrixMaxNorm M i j
  · refine (matrixMaxNorm_le_iff (matrixMaxNorm_nonneg _)).mpr fun i j ↦ ?_
    rw [← habs i j]
    exact abs_apply_le_matrixMaxNorm _ i j

/-- Pathwise equality of `matrixMaxNorm` under simultaneous sign reversal `(k, m) ↦ (-k, -m)` of
the shear parameters. -/
theorem matrixMaxNorm_binaryRandMatProd_shear_neg (k m : ℝ) (n : ℕ) (ω : ℕ → Bool) :
    matrixMaxNorm (binaryRandMatProd (shearA (-k)) (shearB (-m)) n ω) =
      matrixMaxNorm (binaryRandMatProd (shearA k) (shearB m) n ω) := by
  rw [← shearSignConj_mul_binaryRandMatProd_mul_shearSignConj k m n ω,
    matrixMaxNorm_shearSignConj_conj]

/-- For `k < 0`, the absolute-expectation bound gives `O((1 + |k| / 2) ^ n)` expected max-norm
growth for uniform random products of `shearA k` and `shearB k`. -/
theorem shear_diag_expected_matrixMaxNorm_O_of_neg {k : ℝ} (hk : k < 0) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ,
        ∫ ω, matrixMaxNorm (binaryRandMatProd (shearA k) (shearB k) n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * (1 + |k| / 2) ^ n := by
  have habs : binaryAbsExpectation (1 / 2) (shearA k) (shearB k) =
      shearExpectation (-k) (-k) := by
    ext i j
    rw [binaryAbsExpectation_apply, shearExpectation_apply]
    fin_cases i <;> fin_cases j <;> simp [abs_of_neg hk] <;> ring
  have hk_pos : 0 < -k := neg_pos.mpr hk
  have hdist : HasDistinctRealEigenvalues (binaryAbsExpectation (1 / 2) (shearA k) (shearB k)) := by
    rw [habs]
    exact hasDistinctRealEigenvalues_shearExpectation hk_pos hk_pos
  have hlargest :
      IsLargestPosEigenvalue (binaryAbsExpectation (1 / 2) (shearA k) (shearB k))
        (1 + |k| / 2) := by
    rw [habs, abs_of_neg hk]
    exact isLargestPosEigenvalue_shearExpectation_diag hk_pos
  exact binary_expected_matrixMaxNorm_O_of_abs_of_hasDistinctRealEigenvalues
    (by norm_num) (by norm_num) hdist hlargest

/-- For `k < 0`, uniform random products of `shearA k` and `shearB k` have exact expected
max-norm growth `Θ((1 + |k| / 2) ^ n)`. -/
theorem shear_diag_expected_matrixMaxNorm_theta_of_neg {k : ℝ} (hk : k < 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * (1 + |k| / 2) ^ n ≤
          ∫ ω, matrixMaxNorm (binaryRandMatProd (shearA k) (shearB k) n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ∧
        ∫ ω, matrixMaxNorm (binaryRandMatProd (shearA k) (shearB k) n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * (1 + |k| / 2) ^ n := by
  have h := shear_diag_expected_matrixMaxNorm_theta (neg_pos.mpr hk)
  have heq : ∀ n : ℕ,
      (fun ω ↦ matrixMaxNorm (binaryRandMatProd (shearA (-k)) (shearB (-k)) n ω)) =
        (fun ω ↦ matrixMaxNorm (binaryRandMatProd (shearA k) (shearB k) n ω)) :=
    fun n ↦ funext fun ω ↦ matrixMaxNorm_binaryRandMatProd_shear_neg k k n ω
  simpa only [heq, abs_of_neg hk] using h

/-- For `k < 0` and `m < 0`, uniform random products of `shearA k` and `shearB m` have exact
expected max-norm growth `Θ((1 + Real.sqrt (k * m) / 2) ^ n)`. -/
theorem shear_expected_matrixMaxNorm_theta_of_neg {k m : ℝ} (hk : k < 0) (hm : m < 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * (1 + Real.sqrt (k * m) / 2) ^ n ≤
          ∫ ω, matrixMaxNorm (binaryRandMatProd (shearA k) (shearB m) n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ∧
        ∫ ω, matrixMaxNorm (binaryRandMatProd (shearA k) (shearB m) n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * (1 + Real.sqrt (k * m) / 2) ^ n := by
  have h := shear_expected_matrixMaxNorm_theta (neg_pos.mpr hk) (neg_pos.mpr hm)
  have heq : ∀ n : ℕ,
      (fun ω ↦ matrixMaxNorm (binaryRandMatProd (shearA (-k)) (shearB (-m)) n ω)) =
        (fun ω ↦ matrixMaxNorm (binaryRandMatProd (shearA k) (shearB m) n ω)) :=
    fun n ↦ funext fun ω ↦ matrixMaxNorm_binaryRandMatProd_shear_neg k m n ω
  simpa only [heq, neg_mul_neg] using h

end NegativeShear

/-! ### 6. Singular nonnegative `2 × 2` matrices -/

section SingularMatrices

/-- First singular nonnegative `2 × 2` matrix `[[0, 0], [2, 1]]` with a zero row. -/
def singularA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![2, 1]]

/-- Explicit unfolding of `singularA`. -/
theorem singularA_def : singularA = Matrix.of ![![0, 0], ![2, 1]] := by rfl

/-- Entrywise evaluation of `singularA`. -/
@[simp, grind =]
theorem singularA_apply (i j : Fin 2) : singularA i j = ![![0, 0], ![2, 1]] i j := by rfl

/-- Every entry of `singularA` is nonnegative. -/
theorem singularA_nonneg (i j : Fin 2) : 0 ≤ singularA i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- `singularA` is singular (`det = 0`). -/
theorem singularA_det_eq_zero : singularA.det = 0 := by
  rw [Matrix.det_fin_two]
  simp

/-- Second singular nonnegative `2 × 2` matrix `[[0, 2], [0, 1]]` with a zero column. -/
def singularB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 1]]

/-- Explicit unfolding of `singularB`. -/
theorem singularB_def : singularB = Matrix.of ![![0, 2], ![0, 1]] := by rfl

/-- Entrywise evaluation of `singularB`. -/
@[simp, grind =]
theorem singularB_apply (i j : Fin 2) : singularB i j = ![![0, 2], ![0, 1]] i j := by rfl

/-- Every entry of `singularB` is nonnegative. -/
theorem singularB_nonneg (i j : Fin 2) : 0 ≤ singularB i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- `singularB` is singular (`det = 0`). -/
theorem singularB_det_eq_zero : singularB.det = 0 := by
  rw [Matrix.det_fin_two]
  simp

/-- Uniform (`p = 1 / 2`) expectation matrix `(singularA + singularB) / 2`. -/
noncomputable def singularExpectation : Matrix (Fin 2) (Fin 2) ℝ :=
  binaryExpectation (1 / 2) singularA singularB

/-- Explicit unfolding of `singularExpectation`. -/
theorem singularExpectation_def :
    singularExpectation = binaryExpectation (1 / 2) singularA singularB := by rfl

/-- Explicit `2 × 2` matrix form `[[0, 1], [1, 1]]` of `singularExpectation`. -/
theorem singularExpectation_eq : singularExpectation = Matrix.of ![![0, 1], ![1, 1]] := by
  ext i j
  rw [singularExpectation_def, binaryExpectation_apply]
  fin_cases i <;> fin_cases j <;> simp
  norm_num

/-- Entrywise evaluation of `singularExpectation`. -/
@[simp, grind =]
theorem singularExpectation_apply (i j : Fin 2) :
    singularExpectation i j = ![![0, 1], ![1, 1]] i j := by
  rw [singularExpectation_eq]
  rfl

private lemma singularExpectation_spectral :
    HasDistinctRealEigenvalues singularExpectation ∧
      IsLargestPosEigenvalue singularExpectation ((1 + Real.sqrt 5) / 2) ∧
      (∀ r : ℝ, singularExpectation.charpoly.IsRoot r ↔
        r = (1 + Real.sqrt 5) / 2 ∨ r = (1 - Real.sqrt 5) / 2) := by
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine fin_two_spectral_of_roots_iff ((1 + Real.sqrt 5) / 2) ((1 - Real.sqrt 5) / 2)
    (by linarith) (by linarith) ?_ ?_
  · simp only [singularExpectation_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [singularExpectation_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    calc
      ((1 + Real.sqrt 5) / 2) * ((1 - Real.sqrt 5) / 2)
        = (1 - Real.sqrt 5 ^ 2) / 4 := by ring
      _ = (1 - 5) / 4 := by rw [hsqrt_sq]
      _ = 0 - 1 := by norm_num

/-- `singularExpectation` has distinct real eigenvalues. -/
theorem hasDistinctRealEigenvalues_singularExpectation :
    HasDistinctRealEigenvalues singularExpectation := singularExpectation_spectral.1

/-- The largest positive eigenvalue of `singularExpectation = [[0, 1], [1, 1]]` is
`(1 + Real.sqrt 5) / 2`. -/
theorem isLargestPosEigenvalue_singularExpectation :
    IsLargestPosEigenvalue singularExpectation ((1 + Real.sqrt 5) / 2) :=
  singularExpectation_spectral.2.1

/-- `(1 + Real.sqrt 5) / 2` is a simple dominant eigenvalue of `singularExpectation`. -/
theorem isSimpleDominantEigenvalue_singularExpectation :
    IsSimpleDominantEigenvalue singularExpectation ((1 + Real.sqrt 5) / 2) := by
  refine hasDistinctRealEigenvalues_unique_largest_implies_simple_dominant
    hasDistinctRealEigenvalues_singularExpectation isLargestPosEigenvalue_singularExpectation ?_
  intro r hr hne
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt : 1 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 5)
  rcases singularExpectation_spectral.2.2 r |>.mp hr with rfl | rfl
  · exact (hne rfl).elim
  · exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- `singularExpectation = [[0, 1], [1, 1]]` differs from `[[0, 1], [1, 2]]` at the `(1, 1)`
entry. -/
theorem singularExpectation_ne_one_two :
    singularExpectation ≠ Matrix.of ![![0, 1], ![1, 2]] := by
  intro h
  have h11 : singularExpectation 1 1 = (Matrix.of ![![0, 1], ![1, 2]]) 1 1 :=
    congrFun (congrFun h 1) 1
  simp at h11

/-- `1 + Real.sqrt 2` is not a root of `singularExpectation.charpoly`. -/
theorem not_isRoot_one_add_sqrt_two_singularExpectation :
    ¬ singularExpectation.charpoly.IsRoot (1 + Real.sqrt 2) := by
  intro hroot
  rw [Polynomial.IsRoot.def, charpoly_fin_two singularExpectation] at hroot
  simp only [singularExpectation_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hroot
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have heq : (1 + Real.sqrt 2) ^ 2 - (0 + 1) * (1 + Real.sqrt 2) + (0 - 1) =
      1 + Real.sqrt 2 := by
    calc
      (1 + Real.sqrt 2) ^ 2 - (0 + 1) * (1 + Real.sqrt 2) + (0 - 1)
        = Real.sqrt 2 ^ 2 + Real.sqrt 2 - 1 := by ring
      _ = 2 + Real.sqrt 2 - 1 := by rw [hsq]
      _ = 1 + Real.sqrt 2 := by ring
  rw [heq] at hroot
  linarith

/-- The true dominant eigenvalue `(1 + Real.sqrt 5) / 2` of `singularExpectation` is strictly
smaller than `1 + Real.sqrt 2`. -/
theorem singular_eigenvalue_lt_one_add_sqrt_two : (1 + Real.sqrt 5) / 2 < 1 + Real.sqrt 2 := by
  have h5 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (5 : ℝ) < 3 ^ 2)
  have h2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  linarith

/-- Expected entrywise max-norm growth `Θ(((1 + Real.sqrt 5) / 2) ^ n)` for uniform random
products of `singularA` and `singularB`. -/
theorem singular_expected_matrixMaxNorm_theta :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ,
        c₁ * ((1 + Real.sqrt 5) / 2) ^ n ≤
          ∫ ω, matrixMaxNorm (binaryRandMatProd singularA singularB n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ∧
        ∫ ω, matrixMaxNorm (binaryRandMatProd singularA singularB n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * ((1 + Real.sqrt 5) / 2) ^ n :=
  binary_expected_matrixMaxNorm_theta_of_nonneg (by norm_num) (by norm_num)
    singularA_nonneg singularB_nonneg
    hasDistinctRealEigenvalues_singularExpectation
    isLargestPosEigenvalue_singularExpectation

/-- Relaxed expected entrywise max-norm upper bound `O((1 + Real.sqrt 2) ^ n)` for uniform random
products of `singularA` and `singularB`. -/
theorem singular_expected_matrixMaxNorm_O :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ,
        ∫ ω, matrixMaxNorm (binaryRandMatProd singularA singularB n ω)
            ∂(binaryProdLaw (1 / 2) (by norm_num) (by norm_num)) ≤
          c₂ * (1 + Real.sqrt 2) ^ n := by
  obtain ⟨_, c₂, _, hc₂, htheta⟩ := singular_expected_matrixMaxNorm_theta
  refine ⟨c₂, hc₂, fun n ↦ (htheta n).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) singular_eigenvalue_lt_one_add_sqrt_two.le n) hc₂.le

end SingularMatrices

end Papers.arxiv_2509_18944
