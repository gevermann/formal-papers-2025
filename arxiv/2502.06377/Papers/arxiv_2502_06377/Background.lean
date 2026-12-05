module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ann Paterson, Jennifer Pestana, Victorita
   Dolean, "An Iterative Block Matrix Inversion (IBMI) Algorithm for Symmetric Positive Definite
   Matrices with Applications to Covariance Matrices", arXiv:2502.06377,
   https://arxiv.org/abs/2502.06377, DOI: https://doi.org/10.1137/25m1732076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import PaperLib.NumericalAnalysis.LinearAlgebra.BenIsrael
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Mathematical Background for IBMI (`arXiv:2502.06377`, Section 1)

This module formalizes the four linear-algebraic and stochastic estimation ingredients surveyed in
Section 1 of Paterson--Pestana--Dolean:

1. **Cholesky inversion sweep** (lines 108--109): given `L * Lᵀ = A` with `IsUnit L`, the inverse
   factorizes as `(Lᵀ)⁻¹ * L⁻¹ = A⁻¹`, solving `L *ᵥ z = Pi.single j 1` and `Lᵀ *ᵥ h = z`
   recovers the `j`-th column `fun i ↦ A⁻¹ i j` of `A⁻¹`, and every real positive-definite matrix
   admits such a lower-triangular Cholesky factor `L` with positive diagonal.
2. **Newton--Schultz iteration** (Eq. `(1.1)`, lines 114--117): `newtonSchultzIter` built from
   `Matrix.benIsraelStep`, its exact residual squaring law
   `1 - A * newtonSchultzIter A X₀ k = (1 - A * X₀) ^ (2 ^ k)`, and convergence to `A⁻¹` for
   arbitrary `IsUnit A` (and positive-definite `A`) under either `‖1 - A * X₀‖ < 1` in the
   Euclidean operator norm or `spectralRadius ℂ ((1 - A * X₀).map Complex.ofRealHom) < 1` via
   `Matrix.IsSchurStable`.
3. **Takahashi recurrences** (Eqs. `(1.2)`--`(1.3)`, lines 119--131): unit-lower-triangular
   inversion properties (`IsUnit L`, `L.det = 1`, `L⁻¹.IsLowerTriangular`, `∀ i, L⁻¹ i i = 1`),
   the matrix recurrence `A⁻¹ = (diagonal d)⁻¹ * L⁻¹ + (1 - Lᵀ) * A⁻¹`, the upper-triangular entry
   recurrence `A⁻¹ i j = (diagonal d)⁻¹ i j - ∑ k ∈ Finset.univ with i < k, L k i * A⁻¹ k j`
   for `i ≤ j` (with diagonal and strictly off-diagonal specializations), and existence via `LDL`
   for every real positive-definite matrix.
4. **Motivational stochastic estimators** (Eqs. `(1.4)`--`(1.6)`, lines 144--162): Hutchinson's
   diagonal estimator `hutchinsonDiagEstimator` with exact Rademacher expectation `A.diag`,
   the Monte Carlo sample covariance estimator `mcCovEstimator`, and Sidén et al.'s Block
   Rao--Blackwellized Monte Carlo estimator `blockRbmcSubmatrix` matching the `(1, 1)`
   Schur-complement block inversion formula algebraically.

## Main declarations

- **Cholesky sweep**: `isUnit_of_mul_transpose_eq`,
  `inv_eq_transpose_inv_mul_inv_of_mul_transpose_eq`, `choleskySweep_eq_inv_col`,
  `choleskySweep_existsUnique`, `posDef_exists_cholesky_lowerTriangular_sweep`.
- **Newton--Schultz iteration**: `newtonSchultzIter`, `newtonSchultzIter_def`,
  `newtonSchultzIter_zero`, `newtonSchultzIter_succ`, `one_sub_mul_newtonSchultzIter`,
  `one_sub_newtonSchultzIter_mul`, `inv_sub_newtonSchultzIter_eq_mul_pow`,
  `l2_opNorm_newtonSchultzIter_sub_inv_le`, `tendsto_newtonSchultzIter_of_l2_opNorm_lt_one`,
  `tendsto_newtonSchultzIter_of_forall_mem_spectrum_norm_lt_one`,
  `tendsto_newtonSchultzIter_of_spectralRadius_lt_one`,
  `tendsto_newtonSchultzIter_of_posDef_of_l2_opNorm_lt_one`,
  `tendsto_newtonSchultzIter_of_posDef_of_spectralRadius_lt_one`.
- **Takahashi recurrences**: `takahashi_unitLowerTriangular_props`,
  `isSymm_of_eq_mul_diagonal_mul_transpose`, `isUnit_of_eq_mul_diagonal_mul_transpose`,
  `takahashi_matrix_eq`, `takahashi_entry_eq`, `takahashi_entry_diag_eq`,
  `takahashi_entry_lt_eq`, `posDef_exists_ldlt_takahashi`.
- **Motivational estimators**: `hutchinsonDiagEstimator`, `hutchinsonDiagEstimator_def`,
  `hutchinsonDiagEstimator_apply`, `hutchinsonDiagEstimator_diagonal`,
  `hutchinsonDiagEstimator_units_eq_div_card`, `expect_hutchinsonDiagEstimator_units`,
  `mcCovEstimator`, `mcCovEstimator_def`, `mcCovEstimator_zero`, `mcCovEstimator_apply`,
  `mcCovEstimator_eq_average_vecMulVec`, `mcCovEstimator_isSymm`, `mcCovEstimator_posSemidef`,
  `blockRbmcSubmatrix`, `blockRbmcSubmatrix_def`, `blockRbmcSubmatrix_zero_samples`,
  `blockRbmcSubmatrix_eq_add_mcCovEstimator`, `blockRbmcSubmatrix_sub_submatrix_inv`,
  `blockRbmcSubmatrix_eq_submatrix_inv_of_mcCovEstimator_eq`, `posDef_blockRbmcSubmatrix`,
  `posDef_blockRbmcSubmatrix_eq_submatrix_inv_of_mcCovEstimator_eq`.

## Source correspondence

Corresponds to `Revised_IBMI_Paper.tex`, Section 1
(`\label{sec:lit review}`, lines 101--188):
- Lines 108--109 (Cholesky inversion sweep): `inv_eq_transpose_inv_mul_inv_of_mul_transpose_eq`,
  `choleskySweep_eq_inv_col`, `choleskySweep_existsUnique`,
  `posDef_exists_cholesky_lowerTriangular_sweep`.
- Lines 114--117, `\eqref{eq:newton}`: `newtonSchultzIter`, `one_sub_mul_newtonSchultzIter`,
  `tendsto_newtonSchultzIter_of_l2_opNorm_lt_one`,
  `tendsto_newtonSchultzIter_of_forall_mem_spectrum_norm_lt_one`,
  `tendsto_newtonSchultzIter_of_spectralRadius_lt_one`,
  `tendsto_newtonSchultzIter_of_posDef_of_l2_opNorm_lt_one`,
  `tendsto_newtonSchultzIter_of_posDef_of_spectralRadius_lt_one`.
- Lines 119--131, `\eqref{eq:taka1}` and `\eqref{eq:taka2}`:
  `takahashi_unitLowerTriangular_props`, `takahashi_matrix_eq`, `takahashi_entry_eq`,
  `takahashi_entry_diag_eq`, `takahashi_entry_lt_eq`, `posDef_exists_ldlt_takahashi`.
- Lines 144--147, `\eqref{Hutch}`: `hutchinsonDiagEstimator`,
  `expect_hutchinsonDiagEstimator_units`.
- Lines 150--154, `\eqref{MC Estimators}`: `mcCovEstimator`,
  `mcCovEstimator_eq_average_vecMulVec`, `mcCovEstimator_posSemidef`.
- Lines 157--162, `\eqref{eq:block RBMC}`: `blockRbmcSubmatrix`,
  `blockRbmcSubmatrix_eq_add_mcCovEstimator`, `blockRbmcSubmatrix_sub_submatrix_inv`,
  `blockRbmcSubmatrix_eq_submatrix_inv_of_mcCovEstimator_eq`, `posDef_blockRbmcSubmatrix`,
  `posDef_blockRbmcSubmatrix_eq_submatrix_inv_of_mcCovEstimator_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_06377

open Filter Finset Matrix
open scoped BigOperators Matrix Topology

/-! ### 1. Cholesky inversion sweep -/

section CholeskySweep

section CommRing

variable {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- If `L` is a unit and `L * Lᵀ = A`, then `A` is a unit. -/
theorem isUnit_of_mul_transpose_eq {A L : Matrix n n R} (hL : IsUnit L) (hA : L * Lᵀ = A) :
    IsUnit A := by
  have hLdet : IsUnit L.det := (isUnit_iff_isUnit_det L).1 hL
  have hLtdet : IsUnit Lᵀ.det := by simpa only [det_transpose] using hLdet
  have hLt : IsUnit Lᵀ := (isUnit_iff_isUnit_det Lᵀ).2 hLtdet
  exact hA ▸ hL.mul hLt

/-- If `L * Lᵀ = A` with `IsUnit L`, then `(Lᵀ)⁻¹ * L⁻¹ = A⁻¹`. -/
theorem inv_eq_transpose_inv_mul_inv_of_mul_transpose_eq {A L : Matrix n n R}
    (hL : IsUnit L) (hA : L * Lᵀ = A) :
    (Lᵀ)⁻¹ * L⁻¹ = A⁻¹ := by
  have hLdet : IsUnit L.det := (isUnit_iff_isUnit_det L).1 hL
  have hLtdet : IsUnit Lᵀ.det := by simpa only [det_transpose] using hLdet
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det A).1 (isUnit_of_mul_transpose_eq hL hA)
  let _ : Invertible A := invertibleOfIsUnitDet A hAdet
  refine (inv_eq_right_inv ?_).symm
  calc
    A * ((Lᵀ)⁻¹ * L⁻¹) = L * (Lᵀ * (Lᵀ)⁻¹) * L⁻¹ := by
      rw [← hA]
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [mul_nonsing_inv Lᵀ hLtdet, Matrix.mul_one, mul_nonsing_inv L hLdet]

/-- Cholesky forward/back substitution sweep: if `L * Lᵀ = A` with `IsUnit L`, solving
`L *ᵥ z = Pi.single j 1` and `Lᵀ *ᵥ h = z` yields the `j`-th column `fun i ↦ A⁻¹ i j` of
`A⁻¹`. -/
theorem choleskySweep_eq_inv_col {A L : Matrix n n R} (hL : IsUnit L) (hA : L * Lᵀ = A)
    {j : n} {z h : n → R} (hz : L *ᵥ z = Pi.single j 1) (hh : Lᵀ *ᵥ h = z) :
    h = fun i ↦ A⁻¹ i j := by
  have hLdet : IsUnit L.det := (isUnit_iff_isUnit_det L).1 hL
  have hLtdet : IsUnit Lᵀ.det := by simpa only [det_transpose] using hLdet
  have hz_eq : z = L⁻¹ *ᵥ Pi.single j 1 := by
    calc
      z = (L⁻¹ * L) *ᵥ z := by rw [nonsing_inv_mul L hLdet, one_mulVec]
      _ = L⁻¹ *ᵥ (L *ᵥ z) := (mulVec_mulVec _ _ _).symm
      _ = L⁻¹ *ᵥ Pi.single j 1 := by rw [hz]
  have hh_eq : h = (Lᵀ)⁻¹ *ᵥ z := by
    calc
      h = ((Lᵀ)⁻¹ * Lᵀ) *ᵥ h := by rw [nonsing_inv_mul Lᵀ hLtdet, one_mulVec]
      _ = (Lᵀ)⁻¹ *ᵥ (Lᵀ *ᵥ h) := (mulVec_mulVec _ _ _).symm
      _ = (Lᵀ)⁻¹ *ᵥ z := by rw [hh]
  calc
    h = ((Lᵀ)⁻¹ * L⁻¹) *ᵥ Pi.single j 1 := by rw [hh_eq, hz_eq, mulVec_mulVec]
    _ = A⁻¹ *ᵥ Pi.single j 1 := by rw [inv_eq_transpose_inv_mul_inv_of_mul_transpose_eq hL hA]
    _ = fun i ↦ A⁻¹ i j := by
      ext i
      simp

/-- Existence and uniqueness of the Cholesky sweep vectors `(z, h)` solving
`L *ᵥ z = Pi.single j 1` and `Lᵀ *ᵥ h = z`, with `h = fun i ↦ A⁻¹ i j`. -/
theorem choleskySweep_existsUnique {A L : Matrix n n R} (hL : IsUnit L) (hA : L * Lᵀ = A)
    (j : n) :
    ∃! p : (n → R) × (n → R),
      L *ᵥ p.1 = Pi.single j 1 ∧ Lᵀ *ᵥ p.2 = p.1 ∧ p.2 = fun i ↦ A⁻¹ i j := by
  have hLdet : IsUnit L.det := (isUnit_iff_isUnit_det L).1 hL
  have hLtdet : IsUnit Lᵀ.det := by simpa only [det_transpose] using hLdet
  let z₀ : n → R := L⁻¹ *ᵥ Pi.single j 1
  let h₀ : n → R := (Lᵀ)⁻¹ *ᵥ z₀
  have hz₀ : L *ᵥ z₀ = Pi.single j 1 := by
    dsimp only [z₀]
    rw [mulVec_mulVec, mul_nonsing_inv L hLdet, one_mulVec]
  have hh₀ : Lᵀ *ᵥ h₀ = z₀ := by
    dsimp only [h₀]
    rw [mulVec_mulVec, mul_nonsing_inv Lᵀ hLtdet, one_mulVec]
  refine ⟨⟨z₀, h₀⟩, ⟨hz₀, hh₀, choleskySweep_eq_inv_col hL hA hz₀ hh₀⟩, ?_⟩
  rintro ⟨z, h⟩ ⟨hz, hh, _⟩
  have hz_eq : z = z₀ := by
    calc
      z = (L⁻¹ * L) *ᵥ z := by rw [nonsing_inv_mul L hLdet, one_mulVec]
      _ = z₀ := by rw [← mulVec_mulVec, hz]
  have hh_eq : h = h₀ := by
    calc
      h = ((Lᵀ)⁻¹ * Lᵀ) *ᵥ h := by rw [nonsing_inv_mul Lᵀ hLtdet, one_mulVec]
      _ = h₀ := by rw [← mulVec_mulVec, hh, hz_eq]
  exact Prod.ext hz_eq hh_eq

end CommRing

/-- Every real positive-definite matrix admits a lower-triangular Cholesky factor `L` with
strictly positive diagonal (`IsUnit L` and `L * Lᵀ = A`), so `(Lᵀ)⁻¹ * L⁻¹ = A⁻¹` and the
Cholesky sweep computes every column of `A⁻¹`. -/
theorem posDef_exists_cholesky_lowerTriangular_sweep {n : Type*} [Fintype n] [LinearOrder n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ L : Matrix n n ℝ,
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L ∧ L * Lᵀ = A ∧
        (Lᵀ)⁻¹ * L⁻¹ = A⁻¹ ∧
        ∀ j : n,
          let z := L⁻¹ *ᵥ Pi.single j 1
          let h := (Lᵀ)⁻¹ *ᵥ z
          L *ᵥ z = Pi.single j 1 ∧ Lᵀ *ᵥ h = z ∧ h = fun i ↦ A⁻¹ i j := by
  let _ : LocallyFiniteOrderBot n :=
    LocallyFiniteOrderBot.ofIic n (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  obtain ⟨B, hB_tri, hB_diag, hBA⟩ := hA.exists_isUpperTriangular_conjTranspose_mul_self_eq
  let L : Matrix n n ℝ := Bᵀ
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦
    hB_tri (OrderDual.toDual_lt_toDual.2 hij)
  have hL_diag : ∀ i, 0 < L i i := fun i ↦ by
    simpa [L] using hB_diag i
  have hL_det : IsUnit L.det := by
    rw [det_of_isLowerTriangular L hL_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hL_diag i).ne'
  have hL_unit : IsUnit L := (isUnit_iff_isUnit_det L).2 hL_det
  have hLLt : L * Lᵀ = A := by
    simpa [L, conjTranspose_eq_transpose_of_trivial] using hBA
  have hLtdet : IsUnit Lᵀ.det := by simpa only [det_transpose] using hL_det
  refine ⟨L, hL_tri, hL_diag, hL_unit, hLLt,
    inv_eq_transpose_inv_mul_inv_of_mul_transpose_eq hL_unit hLLt, fun j ↦ ?_⟩
  dsimp only
  have hz : L *ᵥ (L⁻¹ *ᵥ Pi.single j 1) = Pi.single j 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv L hL_det, one_mulVec]
  have hh : Lᵀ *ᵥ ((Lᵀ)⁻¹ *ᵥ (L⁻¹ *ᵥ Pi.single j 1)) = L⁻¹ *ᵥ Pi.single j 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv Lᵀ hLtdet, one_mulVec]
  exact ⟨hz, hh, choleskySweep_eq_inv_col hL_unit hLLt hz hh⟩

end CholeskySweep

/-! ### 2. Newton--Schultz iteration -/

section NewtonSchultz

section RingIter

variable {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]

/-- The Newton--Schultz iteration `X_{k+1} = X_k * (2 • 1 - A * X_k)` starting from an arbitrary
initial guess `X₀`, defined by iterating `Matrix.benIsraelStep A`. -/
def newtonSchultzIter (A X₀ : Matrix n n R) (k : ℕ) : Matrix n n R :=
  (benIsraelStep A)^[k] X₀

/-- Definitional equation for `newtonSchultzIter`. -/
theorem newtonSchultzIter_def (A X₀ : Matrix n n R) (k : ℕ) :
    newtonSchultzIter A X₀ k = (benIsraelStep A)^[k] X₀ := by rfl

/-- Initial iterate of `newtonSchultzIter`: `newtonSchultzIter A X₀ 0 = X₀`. -/
@[simp, grind =]
theorem newtonSchultzIter_zero (A X₀ : Matrix n n R) :
    newtonSchultzIter A X₀ 0 = X₀ := by rfl

/-- Recursive step of `newtonSchultzIter`:
`newtonSchultzIter A X₀ (k + 1) = benIsraelStep A (newtonSchultzIter A X₀ k)`. -/
@[simp, grind =]
theorem newtonSchultzIter_succ (A X₀ : Matrix n n R) (k : ℕ) :
    newtonSchultzIter A X₀ (k + 1) = benIsraelStep A (newtonSchultzIter A X₀ k) :=
  Function.iterate_succ_apply' (benIsraelStep A) k X₀

/-- Exact left-residual power law for `newtonSchultzIter`:
`1 - A * newtonSchultzIter A X₀ k = (1 - A * X₀) ^ (2 ^ k)`. -/
theorem one_sub_mul_newtonSchultzIter (A X₀ : Matrix n n R) (k : ℕ) :
    1 - A * newtonSchultzIter A X₀ k = (1 - A * X₀) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [newtonSchultzIter_succ, one_sub_mul_benIsraelStep, ih, ← pow_mul, ← pow_succ]

/-- Exact right-residual power law for `newtonSchultzIter`:
`1 - newtonSchultzIter A X₀ k * A = (1 - X₀ * A) ^ (2 ^ k)`. -/
theorem one_sub_newtonSchultzIter_mul (A X₀ : Matrix n n R) (k : ℕ) :
    1 - newtonSchultzIter A X₀ k * A = (1 - X₀ * A) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [newtonSchultzIter_succ, one_sub_benIsraelStep_mul, ih, ← pow_mul, ← pow_succ]

end RingIter

section CommRingIter

variable {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Exact error identity for Newton--Schultz iteration when `A` is invertible:
`A⁻¹ - newtonSchultzIter A X₀ k = A⁻¹ * (1 - A * X₀) ^ (2 ^ k)`. -/
theorem inv_sub_newtonSchultzIter_eq_mul_pow {A : Matrix n n R} (hA : IsUnit A)
    (X₀ : Matrix n n R) (k : ℕ) :
    A⁻¹ - newtonSchultzIter A X₀ k = A⁻¹ * (1 - A * X₀) ^ (2 ^ k) := by
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA
  calc
    A⁻¹ - newtonSchultzIter A X₀ k
        = A⁻¹ * 1 - (A⁻¹ * A) * newtonSchultzIter A X₀ k := by
            rw [Matrix.mul_one, nonsing_inv_mul A hAdet, Matrix.one_mul]
    _ = A⁻¹ * (1 - A * newtonSchultzIter A X₀ k) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    _ = A⁻¹ * (1 - A * X₀) ^ (2 ^ k) := by rw [one_sub_mul_newtonSchultzIter]

end CommRingIter

section NormConvergence

open scoped Matrix.Norms.L2Operator

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Quantitative Euclidean operator-norm error bound for Newton--Schultz iteration when `A` is
invertible: `‖newtonSchultzIter A X₀ k - A⁻¹‖ ≤ ‖A⁻¹‖ * ‖1 - A * X₀‖ ^ (2 ^ k)`. -/
theorem l2_opNorm_newtonSchultzIter_sub_inv_le {A : Matrix n n 𝕜} (hA : IsUnit A)
    (X₀ : Matrix n n 𝕜) (k : ℕ) :
    ‖newtonSchultzIter A X₀ k - A⁻¹‖ ≤ ‖A⁻¹‖ * ‖1 - A * X₀‖ ^ (2 ^ k) := by
  rw [norm_sub_rev, inv_sub_newtonSchultzIter_eq_mul_pow hA]
  exact (l2_opNorm_mul _ _).trans <|
    mul_le_mul_of_nonneg_left (norm_pow_le' _ (pow_pos (by decide : 0 < 2) k)) (norm_nonneg _)

/-- **Norm-contraction convergence of Newton--Schultz iteration**: if `A` is invertible and
`‖1 - A * X₀‖ < 1` in the Euclidean operator norm, then `newtonSchultzIter A X₀ k → A⁻¹`. -/
theorem tendsto_newtonSchultzIter_of_l2_opNorm_lt_one {A X₀ : Matrix n n 𝕜} (hA : IsUnit A)
    (hnorm : ‖1 - A * X₀‖ < 1) :
    Tendsto (newtonSchultzIter A X₀) atTop (𝓝 A⁻¹) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ l2_opNorm_newtonSchultzIter_sub_inv_le hA X₀ k) ?_
  have hpow : Tendsto (fun k : ℕ ↦ ‖1 - A * X₀‖ ^ (2 ^ k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hnorm).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
  simpa only [mul_zero] using hpow.const_mul ‖A⁻¹‖

end NormConvergence

section SpectralConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem tendsto_newtonSchultzIter_of_isSchurStable {A X₀ : Matrix n n ℝ}
    (hA : IsUnit A) (hS : (1 - A * X₀).IsSchurStable) :
    Tendsto (newtonSchultzIter A X₀) atTop (𝓝 A⁻¹) := by
  have hpow : Tendsto (fun k : ℕ ↦ (1 - A * X₀) ^ (2 ^ k)) atTop (𝓝 0) :=
    (isSchurStable_iff.mp hS).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ A⁻¹ * M) := by fun_prop
  have hmul : Tendsto (fun k : ℕ ↦ A⁻¹ * (1 - A * X₀) ^ (2 ^ k)) atTop (𝓝 0) := by
    have hcomp := (hcont.tendsto 0).comp hpow
    simpa only [Function.comp_def, Matrix.mul_zero] using hcomp
  have herr : Tendsto (fun k : ℕ ↦ A⁻¹ - A⁻¹ * (1 - A * X₀) ^ (2 ^ k)) atTop (𝓝 A⁻¹) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hmul
  exact herr.congr fun k ↦ by
    rw [← inv_sub_newtonSchultzIter_eq_mul_pow hA X₀ k, sub_sub_cancel]

/-- **Spectrum convergence of Newton--Schultz iteration** (for arbitrary finite index type `n`):
if `A : Matrix n n ℝ` is invertible and every complex eigenvalue of `1 - A * X₀` lies strictly
inside the open unit disk, then `newtonSchultzIter A X₀ k → A⁻¹`. -/
theorem tendsto_newtonSchultzIter_of_forall_mem_spectrum_norm_lt_one {A X₀ : Matrix n n ℝ}
    (hA : IsUnit A) (hspec : ∀ μ ∈ spectrum ℂ ((1 - A * X₀).map Complex.ofRealHom), ‖μ‖ < 1) :
    Tendsto (newtonSchultzIter A X₀) atTop (𝓝 A⁻¹) :=
  tendsto_newtonSchultzIter_of_isSchurStable hA
    (isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr hspec)

/-- **Spectral-radius convergence of Newton--Schultz iteration**: for nonempty finite `n`, if
`A : Matrix n n ℝ` is invertible and `spectralRadius ℂ ((1 - A * X₀).map Complex.ofRealHom) < 1`,
then `newtonSchultzIter A X₀ k → A⁻¹`. -/
theorem tendsto_newtonSchultzIter_of_spectralRadius_lt_one [Nonempty n] {A X₀ : Matrix n n ℝ}
    (hA : IsUnit A) (hρ : spectralRadius ℂ ((1 - A * X₀).map Complex.ofRealHom) < 1) :
    Tendsto (newtonSchultzIter A X₀) atTop (𝓝 A⁻¹) :=
  tendsto_newtonSchultzIter_of_isSchurStable hA
    (isSchurStable_iff_spectralRadius_lt_one.mpr hρ)

open scoped Matrix.Norms.L2Operator in
/-- Positive-definite specialization of norm-contraction convergence for Newton--Schultz
iteration: if `A : Matrix n n ℝ` is positive definite and `‖1 - A * X₀‖ < 1`, then
`newtonSchultzIter A X₀ k → A⁻¹`. -/
theorem tendsto_newtonSchultzIter_of_posDef_of_l2_opNorm_lt_one {A X₀ : Matrix n n ℝ}
    (hA : A.PosDef) (hnorm : ‖1 - A * X₀‖ < 1) :
    Tendsto (newtonSchultzIter A X₀) atTop (𝓝 A⁻¹) :=
  tendsto_newtonSchultzIter_of_l2_opNorm_lt_one hA.isUnit hnorm

/-- Positive-definite specialization of spectral-radius convergence for Newton--Schultz
iteration: if `A : Matrix n n ℝ` is positive definite (`[Nonempty n]`) and
`spectralRadius ℂ ((1 - A * X₀).map Complex.ofRealHom) < 1`, then
`newtonSchultzIter A X₀ k → A⁻¹`. -/
theorem tendsto_newtonSchultzIter_of_posDef_of_spectralRadius_lt_one [Nonempty n]
    {A X₀ : Matrix n n ℝ} (hA : A.PosDef)
    (hρ : spectralRadius ℂ ((1 - A * X₀).map Complex.ofRealHom) < 1) :
    Tendsto (newtonSchultzIter A X₀) atTop (𝓝 A⁻¹) :=
  tendsto_newtonSchultzIter_of_spectralRadius_lt_one hA.isUnit hρ

end SpectralConvergence

end NewtonSchultz

/-! ### 3. Takahashi recurrences for `LDLᵀ` factorizations -/

section Takahashi

private lemma inv_diagonal_eq_inv_entries {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {d : ι → K} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal (fun k ↦ (d k)⁻¹) := by
  rw [inv_diagonal]
  congr 1
  ext k
  have hd_unit : IsUnit d := Pi.isUnit_iff.mpr fun i ↦ (hd i).isUnit
  have hmul := congrFun (Ring.mul_inverse_cancel d hd_unit) k
  exact eq_inv_of_mul_eq_one_right hmul

section FieldCase

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]

/-- For any unit-lower-triangular matrix `L` over a field, `L.det = 1`, `IsUnit L`,
`L⁻¹.IsLowerTriangular`, and every diagonal entry of `L⁻¹` equals `1`. -/
theorem takahashi_unitLowerTriangular_props {L : Matrix ι ι K} (hL : L.IsUnitLowerTriangular) :
    L.det = 1 ∧ IsUnit L ∧ L⁻¹.IsLowerTriangular ∧ ∀ i, L⁻¹ i i = 1 :=
  ⟨hL.det_eq_one, hL.isUnit, hL.inv.1, hL.inv.2⟩

/-- Any matrix of the form `L * diagonal d * Lᵀ` is symmetric. -/
theorem isSymm_of_eq_mul_diagonal_mul_transpose {A L : Matrix ι ι K} {d : ι → K}
    (hA : A = L * diagonal d * Lᵀ) : A.IsSymm := by
  rw [IsSymm, hA, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

/-- If `A = L * diagonal d * Lᵀ` with `L` unit lower triangular and `∀ i, d i ≠ 0`, then `A` is
invertible (`IsUnit A`). -/
theorem isUnit_of_eq_mul_diagonal_mul_transpose {A L : Matrix ι ι K} {d : ι → K}
    (hL : L.IsUnitLowerTriangular) (hd : ∀ i, d i ≠ 0) (hA : A = L * diagonal d * Lᵀ) :
    IsUnit A := by
  have hD : IsUnit (diagonal d) := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hd i).isUnit)
  have hLtdet : IsUnit Lᵀ.det := by simpa only [det_transpose] using hL.isUnit_det
  have hLt : IsUnit Lᵀ := (isUnit_iff_isUnit_det Lᵀ).2 hLtdet
  exact hA ▸ (hL.isUnit.mul hD).mul hLt

/-- **Takahashi matrix recurrence**: if `A = L * diagonal d * Lᵀ` where `L` is unit lower
triangular and `∀ i, d i ≠ 0`, then `A⁻¹ = (diagonal d)⁻¹ * L⁻¹ + (1 - Lᵀ) * A⁻¹`. -/
theorem takahashi_matrix_eq {A L : Matrix ι ι K} {d : ι → K}
    (hL : L.IsUnitLowerTriangular) (hd : ∀ i, d i ≠ 0) (hA : A = L * diagonal d * Lᵀ) :
    A⁻¹ = (diagonal d)⁻¹ * L⁻¹ + (1 - Lᵀ) * A⁻¹ := by
  have hD_unit : IsUnit (diagonal d) :=
    isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hd i).isUnit)
  have hD_det : IsUnit (diagonal d).det := (isUnit_iff_isUnit_det _).1 hD_unit
  have hA_det : IsUnit A.det :=
    (isUnit_iff_isUnit_det A).1 (isUnit_of_eq_mul_diagonal_mul_transpose hL hd hA)
  have hL_mul : L * (diagonal d * (Lᵀ * A⁻¹)) = 1 := by
    calc
      L * (diagonal d * (Lᵀ * A⁻¹)) = (L * diagonal d * Lᵀ) * A⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = A * A⁻¹ := by rw [← hA]
      _ = 1 := mul_nonsing_inv A hA_det
  have hD_mul : diagonal d * (Lᵀ * A⁻¹) = L⁻¹ := by
    calc
      diagonal d * (Lᵀ * A⁻¹) = (L⁻¹ * L) * (diagonal d * (Lᵀ * A⁻¹)) := by
        rw [hL.inv_mul, Matrix.one_mul]
      _ = L⁻¹ * (L * (diagonal d * (Lᵀ * A⁻¹))) := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ := by rw [hL_mul, Matrix.mul_one]
  have hLtA : Lᵀ * A⁻¹ = (diagonal d)⁻¹ * L⁻¹ := by
    calc
      Lᵀ * A⁻¹ = ((diagonal d)⁻¹ * diagonal d) * (Lᵀ * A⁻¹) := by
        rw [nonsing_inv_mul _ hD_det, Matrix.one_mul]
      _ = (diagonal d)⁻¹ * (diagonal d * (Lᵀ * A⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = (diagonal d)⁻¹ * L⁻¹ := by rw [hD_mul]
  calc
    A⁻¹ = (diagonal d)⁻¹ * L⁻¹ + (A⁻¹ - Lᵀ * A⁻¹) := by
          rw [← hLtA]
          abel
    _ = (diagonal d)⁻¹ * L⁻¹ + (1 - Lᵀ) * A⁻¹ := by
          rw [Matrix.sub_mul, Matrix.one_mul]

/-- **Takahashi entrywise recurrence**: under `A = L * diagonal d * Lᵀ` with `L` unit lower
triangular and `∀ i, d i ≠ 0`, for every `i ≤ j`,
`A⁻¹ i j = (diagonal d)⁻¹ i j - ∑ k ∈ Finset.univ with i < k, L k i * A⁻¹ k j`. -/
theorem takahashi_entry_eq {A L : Matrix ι ι K} {d : ι → K}
    (hL : L.IsUnitLowerTriangular) (hd : ∀ i, d i ≠ 0) (hA : A = L * diagonal d * Lᵀ)
    {i j : ι} (hij : i ≤ j) :
    A⁻¹ i j = (diagonal d)⁻¹ i j - ∑ k ∈ Finset.univ with i < k, L k i * A⁻¹ k j := by
  have hmat := congrArg (fun M : Matrix ι ι K ↦ M i j) (takahashi_matrix_eq hL hd hA)
  rw [Matrix.add_apply] at hmat
  have hinv_diag : (diagonal d)⁻¹ = diagonal (fun k ↦ (d k)⁻¹) :=
    inv_diagonal_eq_inv_entries hd
  have hDL : ((diagonal d)⁻¹ * L⁻¹) i j = (diagonal d)⁻¹ i j := by
    rw [hinv_diag, diagonal_mul, diagonal_apply]
    rcases hij.lt_or_eq with hij_lt | rfl
    · simp [hij_lt.ne, hL.inv.1 hij_lt]
    · simp [hL.inv.2 i]
  have hsum :
      ((1 - Lᵀ) * A⁻¹) i j = -∑ k ∈ Finset.univ with i < k, L k i * A⁻¹ k j := by
    rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    have hfilter :
        ∑ k : ι, (1 - Lᵀ) i k * A⁻¹ k j =
          ∑ k ∈ Finset.univ.filter (fun k ↦ i < k), (1 - Lᵀ) i k * A⁻¹ k j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ i < k)]
      have hvanish :
          ∑ k ∈ Finset.univ.filter (fun k ↦ ¬i < k), (1 - Lᵀ) i k * A⁻¹ k j = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hki : k ≤ i := not_lt.mp (Finset.mem_filter.mp hk).2
        have htri_entry : (1 - Lᵀ) i k = 0 := by
          rcases hki.lt_or_eq with hki_lt | rfl
          · rw [Matrix.sub_apply, Matrix.one_apply_ne hki_lt.ne', Matrix.transpose_apply,
              hL.1 hki_lt, sub_zero]
          · rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.transpose_apply, hL.2 k, sub_self]
        rw [htri_entry, zero_mul]
      rw [hvanish, add_zero]
    rw [hfilter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hik : i < k := (Finset.mem_filter.mp hk).2
    rw [Matrix.sub_apply, Matrix.one_apply_ne hik.ne, Matrix.transpose_apply, zero_sub, neg_mul]
  rw [hDL, hsum] at hmat
  simpa only [sub_eq_add_neg] using hmat

/-- Diagonal specialization (`i = j`) of the Takahashi entrywise recurrence:
`A⁻¹ i i = (d i)⁻¹ - ∑ k ∈ Finset.univ with i < k, L k i * A⁻¹ k i`. -/
theorem takahashi_entry_diag_eq {A L : Matrix ι ι K} {d : ι → K}
    (hL : L.IsUnitLowerTriangular) (hd : ∀ i, d i ≠ 0) (hA : A = L * diagonal d * Lᵀ)
    (i : ι) :
    A⁻¹ i i = (d i)⁻¹ - ∑ k ∈ Finset.univ with i < k, L k i * A⁻¹ k i := by
  have h := takahashi_entry_eq hL hd hA (le_refl i)
  have hdiag : (diagonal d)⁻¹ i i = (d i)⁻¹ := by
    rw [inv_diagonal_eq_inv_entries hd, diagonal_apply_eq]
  rwa [hdiag] at h

/-- Strictly upper-triangular specialization (`i < j`) of the Takahashi entrywise recurrence:
`A⁻¹ i j = -∑ k ∈ Finset.univ with i < k, L k i * A⁻¹ k j`. -/
theorem takahashi_entry_lt_eq {A L : Matrix ι ι K} {d : ι → K}
    (hL : L.IsUnitLowerTriangular) (hd : ∀ i, d i ≠ 0) (hA : A = L * diagonal d * Lᵀ)
    {i j : ι} (hij : i < j) :
    A⁻¹ i j = -∑ k ∈ Finset.univ with i < k, L k i * A⁻¹ k j := by
  have h := takahashi_entry_eq hL hd hA hij.le
  have hzero : (diagonal d)⁻¹ i j = 0 := by
    rw [inv_diagonal, diagonal_apply_ne _ hij.ne]
  rwa [hzero, zero_sub] at h

end FieldCase

/-- Every real positive-definite matrix `A` admits a unit-lower-triangular `LDLᵀ` factorization
with strictly positive diagonal `d`, satisfying both Takahashi recurrences. -/
theorem posDef_exists_ldlt_takahashi {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ (L : Matrix ι ι ℝ) (d : ι → ℝ),
      L.IsUnitLowerTriangular ∧ (∀ i, 0 < d i) ∧ A = L * diagonal d * Lᵀ ∧
        A⁻¹ = (diagonal d)⁻¹ * L⁻¹ + (1 - Lᵀ) * A⁻¹ ∧
        ∀ {i j : ι}, i ≤ j →
          A⁻¹ i j = (diagonal d)⁻¹ i j - ∑ k ∈ Finset.univ with i < k, L k i * A⁻¹ k j := by
  let _ : LocallyFiniteOrderBot ι :=
    LocallyFiniteOrderBot.ofIic ι (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  let L : Matrix ι ι ℝ := LDL.lower hA
  let d : ι → ℝ := LDL.diagEntries hA
  have hL : L.IsUnitLowerTriangular := ⟨LDL.isLowerTriangular_lower hA, LDL.lower_apply_diag hA⟩
  have hd : ∀ i, 0 < d i := LDL.diagEntries_pos hA
  have hA_eq : A = L * diagonal d * Lᵀ := by
    simpa only [L, d, LDL.diag, conjTranspose_eq_transpose_of_trivial] using
      (LDL.lower_conj_diag hA).symm
  refine ⟨L, d, hL, hd, hA_eq,
    takahashi_matrix_eq hL (fun i ↦ (hd i).ne') hA_eq,
    fun hij ↦ takahashi_entry_eq hL (fun i ↦ (hd i).ne') hA_eq hij⟩

end Takahashi

/-! ### 4. Motivational stochastic estimators (Hutchinson, Monte Carlo, Block RBMC) -/

section Estimators

section Hutchinson

variable {κ n : Type*} [Fintype κ] [Fintype n]

/-- Hutchinson's stochastic diagonal estimator for `A : Matrix n n ℝ` using probe vectors
`z : κ → n → ℝ`, computing `(∑ k, z_k ⊙ (A *ᵥ z_k)) ⊘ (∑ k, z_k ⊙ z_k)` entrywise. -/
noncomputable def hutchinsonDiagEstimator (A : Matrix n n ℝ) (z : κ → n → ℝ) : n → ℝ :=
  fun i ↦ (∑ k : κ, z k i * (A *ᵥ z k) i) / (∑ k : κ, z k i * z k i)

/-- Definitional equation for `hutchinsonDiagEstimator`. -/
theorem hutchinsonDiagEstimator_def (A : Matrix n n ℝ) (z : κ → n → ℝ) :
    hutchinsonDiagEstimator A z =
      fun i ↦ (∑ k : κ, z k i * (A *ᵥ z k) i) / (∑ k : κ, z k i * z k i) := by rfl

/-- Entrywise evaluation of `hutchinsonDiagEstimator`. -/
@[simp, grind =]
theorem hutchinsonDiagEstimator_apply (A : Matrix n n ℝ) (z : κ → n → ℝ) (i : n) :
    hutchinsonDiagEstimator A z i =
      (∑ k : κ, z k i * (A *ᵥ z k) i) / (∑ k : κ, z k i * z k i) := by rfl

/-- For any diagonal matrix `diagonal d` and any probe vectors with nonvanishing entrywise
sum of squares, Hutchinson's estimator recovers `d` deterministically. -/
theorem hutchinsonDiagEstimator_diagonal [DecidableEq n] (d : n → ℝ) (z : κ → n → ℝ)
    (hdenom : ∀ i, ∑ k : κ, z k i * z k i ≠ 0) :
    hutchinsonDiagEstimator (diagonal d) z = d := by
  ext i
  rw [hutchinsonDiagEstimator_apply]
  have hnum :
      ∑ k : κ, z k i * (diagonal d *ᵥ z k) i = d i * ∑ k : κ, z k i * z k i := by
    simp_rw [mulVec_diagonal, mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hnum, mul_div_cancel_right₀ _ (hdenom i)]

/-- On Rademacher probe vectors `ε : κ → n → ℤˣ` (`±1` entries), the denominator equals
`Fintype.card κ` identically. -/
theorem hutchinsonDiagEstimator_units_eq_div_card (A : Matrix n n ℝ) (ε : κ → n → ℤˣ) (i : n) :
    hutchinsonDiagEstimator A (fun k j ↦ ((ε k j : ℤ) : ℝ)) i =
      (∑ k : κ, ((ε k i : ℤ) : ℝ) * (A *ᵥ fun j ↦ ((ε k j : ℤ) : ℝ)) i) /
        (Fintype.card κ : ℝ) := by
  rw [hutchinsonDiagEstimator_apply]
  congr 1
  have hsq : ∀ k : κ, ((ε k i : ℤ) : ℝ) * ((ε k i : ℤ) : ℝ) = 1 := fun k ↦ by
    norm_cast
    rw [Int.units_mul_self, Units.val_one]
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- **Unbiasedness of Hutchinson's Rademacher diagonal estimator**: averaged uniformly over
`ε : κ → n → ℤˣ` (for any nonempty finite sample count `κ`), the expectation of
`hutchinsonDiagEstimator A (fun k j ↦ ((ε k j : ℤ) : ℝ))` equals `A.diag`. -/
theorem expect_hutchinsonDiagEstimator_units [DecidableEq κ] [Nonempty κ] [DecidableEq n]
    (A : Matrix n n ℝ) :
    𝔼 ε : κ → n → ℤˣ, hutchinsonDiagEstimator A (fun k j ↦ ((ε k j : ℤ) : ℝ)) = A.diag := by
  ext i
  rw [Finset.expect_apply]
  simp_rw [hutchinsonDiagEstimator_units_eq_div_card]
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Finset.expect_div, Finset.expect_sum_comm]
  have hterm :
      ∀ k : κ,
        𝔼 ε : κ → n → ℤˣ,
          ((ε k i : ℤ) : ℝ) * (A *ᵥ fun j ↦ ((ε k j : ℤ) : ℝ)) i = A i i := by
    intro k
    have hexp :
        ∀ j : n,
          𝔼 ε : κ → n → ℤˣ, ((ε k i : ℤ) : ℝ) * ((ε k j : ℤ) : ℝ) = if i = j then 1 else 0 := by
      intro j
      let e : (κ × n → ℤˣ) ≃ (κ → n → ℤˣ) := Equiv.curry κ n ℤˣ
      have hre :
          𝔼 ε : κ → n → ℤˣ, ((ε k i : ℤ) : ℝ) * ((ε k j : ℤ) : ℝ) =
            𝔼 δ : κ × n → ℤˣ, ((δ (k, i) : ℤ) : ℝ) * ((δ (k, j) : ℤ) : ℝ) := by
        symm
        exact Fintype.expect_equiv e _ _ fun δ ↦ rfl
      rw [hre, TauCeti.expect_units_apply_mul_apply (k, i) (k, j)]
      simp
    have hmul :
        ∀ ε : κ → n → ℤˣ,
          ((ε k i : ℤ) : ℝ) * (A *ᵥ fun j ↦ ((ε k j : ℤ) : ℝ)) i =
            ∑ j : n, A i j * (((ε k i : ℤ) : ℝ) * ((ε k j : ℤ) : ℝ)) := by
      intro ε
      rw [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hmul, Finset.expect_sum_comm, ← Finset.mul_expect, hexp, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard,
    Matrix.diag_apply]

end Hutchinson

section MonteCarlo

variable {p s : Type*} [Fintype s]

/-- Monte Carlo covariance matrix estimator `(1 / N_s) * (Z * Zᵀ)` formed from a matrix
`Z : Matrix p s ℝ` whose columns are `N_s = Fintype.card s` sample vectors in `ℝ ^ p`. -/
noncomputable def mcCovEstimator (Z : Matrix p s ℝ) : Matrix p p ℝ :=
  (Fintype.card s : ℝ)⁻¹ • (Z * Zᵀ)

/-- Definitional equation for `mcCovEstimator`. -/
theorem mcCovEstimator_def (Z : Matrix p s ℝ) :
    mcCovEstimator Z = (Fintype.card s : ℝ)⁻¹ • (Z * Zᵀ) := by rfl

/-- The Monte Carlo covariance estimator of the zero sample matrix vanishes. -/
@[simp, grind =]
theorem mcCovEstimator_zero : mcCovEstimator (0 : Matrix p s ℝ) = 0 := by
  simp [mcCovEstimator_def]

/-- Entrywise evaluation of `mcCovEstimator`. -/
theorem mcCovEstimator_apply (Z : Matrix p s ℝ) (i j : p) :
    mcCovEstimator Z i j = (Fintype.card s : ℝ)⁻¹ * (Z * Zᵀ) i j := by rfl

/-- Outer-product sum form `(1 / N_s) • ∑ j, z_j z_jᵀ` of `mcCovEstimator Z`. -/
theorem mcCovEstimator_eq_average_vecMulVec (Z : Matrix p s ℝ) :
    mcCovEstimator Z =
      (Fintype.card s : ℝ)⁻¹ • ∑ j : s, vecMulVec (fun i ↦ Z i j) (fun i ↦ Z i j) := by
  rw [mcCovEstimator_def]
  congr 1
  ext i k
  simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- `mcCovEstimator Z` is always symmetric. -/
theorem mcCovEstimator_isSymm (Z : Matrix p s ℝ) : (mcCovEstimator Z).IsSymm := by
  rw [mcCovEstimator_def, IsSymm, transpose_smul, transpose_mul, transpose_transpose]

/-- `mcCovEstimator Z` is always positive semidefinite. -/
theorem mcCovEstimator_posSemidef [Finite p] (Z : Matrix p s ℝ) :
    (mcCovEstimator Z).PosSemidef := by
  rw [mcCovEstimator_def]
  have hgram : (Z * Zᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Z
  exact hgram.smul (inv_nonneg.mpr (Nat.cast_nonneg _))

end MonteCarlo

section BlockRBMC

variable {p s : Type*} [Fintype p] [DecidableEq p] [Fintype s]

/-- Sidén et al.'s Block Rao--Blackwellized Monte Carlo (RBMC) submatrix estimator for the
principal block indexed by `I : Finset p`, using sample matrix `Z : Matrix p s ℝ`:
`A_I⁻¹ + (1 / N_s) * A_I⁻¹ * A_{I, I^c} * Z_{I^c} * (Z_{I^c})ᵀ * (A_{I, I^c})ᵀ * A_I⁻¹`. -/
noncomputable def blockRbmcSubmatrix (A : Matrix p p ℝ) (I : Finset p) (Z : Matrix p s ℝ) :
    Matrix {i // i ∈ I} {i // i ∈ I} ℝ :=
  let AI : Matrix {i // i ∈ I} {i // i ∈ I} ℝ := A.submatrix Subtype.val Subtype.val
  let AIIc : Matrix {i // i ∈ I} {j // j ∉ I} ℝ := A.submatrix Subtype.val Subtype.val
  let ZIc : Matrix {j // j ∉ I} s ℝ := Z.submatrix Subtype.val id
  AI⁻¹ + (Fintype.card s : ℝ)⁻¹ • (AI⁻¹ * AIIc * ZIc * ZIcᵀ * AIIcᵀ * AI⁻¹)

/-- Definitional equation for `blockRbmcSubmatrix`. -/
theorem blockRbmcSubmatrix_def (A : Matrix p p ℝ) (I : Finset p) (Z : Matrix p s ℝ) :
    blockRbmcSubmatrix A I Z =
      let AI : Matrix {i // i ∈ I} {i // i ∈ I} ℝ := A.submatrix Subtype.val Subtype.val
      let AIIc : Matrix {i // i ∈ I} {j // j ∉ I} ℝ := A.submatrix Subtype.val Subtype.val
      let ZIc : Matrix {j // j ∉ I} s ℝ := Z.submatrix Subtype.val id
      AI⁻¹ + (Fintype.card s : ℝ)⁻¹ • (AI⁻¹ * AIIc * ZIc * ZIcᵀ * AIIcᵀ * AI⁻¹) := by rfl

/-- With zero sample matrix `Z = 0`, `blockRbmcSubmatrix` reduces to `A_I⁻¹`. -/
@[simp, grind =]
theorem blockRbmcSubmatrix_zero_samples (A : Matrix p p ℝ) (I : Finset p) :
    blockRbmcSubmatrix A I (0 : Matrix p s ℝ) =
      (A.submatrix (↑) (↑) : Matrix {i // i ∈ I} {i // i ∈ I} ℝ)⁻¹ := by
  simp [blockRbmcSubmatrix_def]

/-- Expression of `blockRbmcSubmatrix` in terms of `mcCovEstimator` on the
complementary rows `I^c`:
`A_I⁻¹ + A_I⁻¹ * A_{I, I^c} * mcCovEstimator Z_{I^c} * (A_{I, I^c})ᵀ * A_I⁻¹`. -/
theorem blockRbmcSubmatrix_eq_add_mcCovEstimator (A : Matrix p p ℝ) (I : Finset p)
    (Z : Matrix p s ℝ) :
    blockRbmcSubmatrix A I Z =
      let AI : Matrix {i // i ∈ I} {i // i ∈ I} ℝ := A.submatrix Subtype.val Subtype.val
      let AIIc : Matrix {i // i ∈ I} {j // j ∉ I} ℝ := A.submatrix Subtype.val Subtype.val
      let ZIc : Matrix {j // j ∉ I} s ℝ := Z.submatrix Subtype.val id
      AI⁻¹ + AI⁻¹ * AIIc * mcCovEstimator ZIc * AIIcᵀ * AI⁻¹ := by
  simp only [blockRbmcSubmatrix_def, mcCovEstimator_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

private lemma submatrix_inv_fromBlocks_of_isSymm {A : Matrix p p ℝ}
    (hAsymm : A.IsSymm) (hA : IsUnit A) (I : Finset p)
    (hAI : IsUnit (A.submatrix (↑) (↑) : Matrix {i // i ∈ I} {i // i ∈ I} ℝ)) :
    (A⁻¹.submatrix (↑) (↑) : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) =
      let AI : Matrix {i // i ∈ I} {i // i ∈ I} ℝ := A.submatrix Subtype.val Subtype.val
      let AIIc : Matrix {i // i ∈ I} {j // j ∉ I} ℝ := A.submatrix Subtype.val Subtype.val
      let HInvIc : Matrix {j // j ∉ I} {j // j ∉ I} ℝ :=
        (A⁻¹).submatrix Subtype.val Subtype.val
      AI⁻¹ + AI⁻¹ * AIIc * HInvIc * AIIcᵀ * AI⁻¹ := by
  let e : {i // i ∈ I} ⊕ {j // j ∉ I} ≃ p := Equiv.sumCompl (· ∈ I)
  let AI : Matrix {i // i ∈ I} {i // i ∈ I} ℝ := A.submatrix Subtype.val Subtype.val
  let AIIc : Matrix {i // i ∈ I} {j // j ∉ I} ℝ := A.submatrix Subtype.val Subtype.val
  let AIcI : Matrix {j // j ∉ I} {i // i ∈ I} ℝ := A.submatrix Subtype.val Subtype.val
  let AIc : Matrix {j // j ∉ I} {j // j ∉ I} ℝ := A.submatrix Subtype.val Subtype.val
  have hAIcI : AIcI = AIIcᵀ := by
    ext j i
    exact (hAsymm.apply j.1 i.1).symm
  have hblk : A.submatrix e e = fromBlocks AI AIIc AIcI AIc := by
    ext (i | i) (j | j) <;> rfl
  have hsubA : IsUnit (fromBlocks AI AIIc AIcI AIc) := by
    rw [← hblk]
    have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA
    rw [isUnit_iff_isUnit_det, det_submatrix_equiv_self]
    exact hAdet
  let _ : Invertible AI := hAI.invertible
  let _ : Invertible (fromBlocks AI AIIc AIcI AIc) := hsubA.invertible
  let _ : Invertible (AIc - AIcI * ⅟AI * AIIc) :=
    invertibleOfFromBlocks₁₁Invertible AI AIIc AIcI AIc
  have hinv_blk :
      (A⁻¹).submatrix e e =
        fromBlocks
          (AI⁻¹ + AI⁻¹ * AIIc * (AIc - AIcI * AI⁻¹ * AIIc)⁻¹ * AIcI * AI⁻¹)
          (-(AI⁻¹ * AIIc * (AIc - AIcI * AI⁻¹ * AIIc)⁻¹))
          (-((AIc - AIcI * AI⁻¹ * AIIc)⁻¹ * AIcI * AI⁻¹))
          (AIc - AIcI * AI⁻¹ * AIIc)⁻¹ := by
    rw [← inv_submatrix_equiv, hblk, ← invOf_eq_nonsing_inv, invOf_fromBlocks₁₁_eq]
    simp only [invOf_eq_nonsing_inv]
  have h11 :
      (A⁻¹.submatrix (↑) (↑) : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) =
        AI⁻¹ + AI⁻¹ * AIIc * (AIc - AIcI * AI⁻¹ * AIIc)⁻¹ * AIcI * AI⁻¹ := by
    ext i j
    simpa [e, fromBlocks] using congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) hinv_blk
  have h22 :
      (A⁻¹.submatrix (↑) (↑) : Matrix {j // j ∉ I} {j // j ∉ I} ℝ) =
        (AIc - AIcI * AI⁻¹ * AIIc)⁻¹ := by
    ext i j
    simpa [e, fromBlocks] using congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) hinv_blk
  rw [h11, ← h22, hAIcI]

/-- Exact error identity between the Block RBMC estimator `blockRbmcSubmatrix A I Z` and the
exact principal submatrix `(A⁻¹)_I` of the inverse covariance matrix:
`blockRbmcSubmatrix A I Z - (A⁻¹)_I =
A_I⁻¹ * A_{I, I^c} * (mcCovEstimator Z_{I^c} - (A⁻¹)_{I^c}) * (A_{I, I^c})ᵀ * A_I⁻¹`. -/
theorem blockRbmcSubmatrix_sub_submatrix_inv {A : Matrix p p ℝ}
    (hAsymm : A.IsSymm) (hA : IsUnit A) (I : Finset p)
    (hAI : IsUnit (A.submatrix (↑) (↑) : Matrix {i // i ∈ I} {i // i ∈ I} ℝ))
    (Z : Matrix p s ℝ) :
    blockRbmcSubmatrix A I Z - (A⁻¹.submatrix (↑) (↑) : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) =
      let AI : Matrix {i // i ∈ I} {i // i ∈ I} ℝ := A.submatrix Subtype.val Subtype.val
      let AIIc : Matrix {i // i ∈ I} {j // j ∉ I} ℝ := A.submatrix Subtype.val Subtype.val
      let ZIc : Matrix {j // j ∉ I} s ℝ := Z.submatrix Subtype.val id
      let HInvIc : Matrix {j // j ∉ I} {j // j ∉ I} ℝ :=
        (A⁻¹).submatrix Subtype.val Subtype.val
      AI⁻¹ * AIIc * (mcCovEstimator ZIc - HInvIc) * AIIcᵀ * AI⁻¹ := by
  rw [blockRbmcSubmatrix_eq_add_mcCovEstimator, submatrix_inv_fromBlocks_of_isSymm hAsymm hA I hAI]
  dsimp only
  simp only [Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- **Exact algebraic match for block RBMC**: when the Monte Carlo
sample covariance estimator on `I^c` equals the true Schur complement inverse `(A⁻¹)_{I^c}`,
`blockRbmcSubmatrix A I Z` recovers the exact principal submatrix `(A⁻¹)_I`. -/
theorem blockRbmcSubmatrix_eq_submatrix_inv_of_mcCovEstimator_eq
    {A : Matrix p p ℝ} (hAsymm : A.IsSymm) (hA : IsUnit A) (I : Finset p)
    (hAI : IsUnit (A.submatrix (↑) (↑) : Matrix {i // i ∈ I} {i // i ∈ I} ℝ))
    {Z : Matrix p s ℝ}
    (hZ :
      mcCovEstimator (Z.submatrix (Subtype.val : {j // j ∉ I} → p) id) =
        (A⁻¹.submatrix (↑) (↑) : Matrix {j // j ∉ I} {j // j ∉ I} ℝ)) :
    blockRbmcSubmatrix A I Z =
      (A⁻¹.submatrix (↑) (↑) : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) := by
  rw [← sub_eq_zero, blockRbmcSubmatrix_sub_submatrix_inv hAsymm hA I hAI Z]
  dsimp only
  rw [hZ, sub_self, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

/-- If `A` is positive definite, then `blockRbmcSubmatrix A I Z` is positive definite for
every sample matrix `Z`. -/
theorem posDef_blockRbmcSubmatrix {A : Matrix p p ℝ} (hA : A.PosDef)
    (I : Finset p) (Z : Matrix p s ℝ) :
    (blockRbmcSubmatrix A I Z).PosDef := by
  rw [blockRbmcSubmatrix_eq_add_mcCovEstimator]
  dsimp only
  let AI : Matrix {i // i ∈ I} {i // i ∈ I} ℝ := A.submatrix Subtype.val Subtype.val
  let AIIc : Matrix {i // i ∈ I} {j // j ∉ I} ℝ := A.submatrix Subtype.val Subtype.val
  let ZIc : Matrix {j // j ∉ I} s ℝ := Z.submatrix Subtype.val id
  have hAI_pd : AI.PosDef := hA.submatrix Subtype.coe_injective
  have hAI_inv_pd : AI⁻¹.PosDef := hAI_pd.inv
  have hAI_symm : AI⁻¹ᵀ = AI⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hAI_inv_pd.isHermitian.eq
  have hterm_psd : (AI⁻¹ * AIIc * mcCovEstimator ZIc * AIIcᵀ * AI⁻¹).PosSemidef := by
    have h1 : (AI⁻¹ * AIIc * mcCovEstimator ZIc * AIIcᵀ * AI⁻¹) =
        (AI⁻¹ * AIIc) * mcCovEstimator ZIc * (AI⁻¹ * AIIc)ᴴ := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hAI_symm]
      simp only [Matrix.mul_assoc]
    rw [h1]
    exact (mcCovEstimator_posSemidef ZIc).mul_mul_conjTranspose_same (AI⁻¹ * AIIc)
  exact hAI_inv_pd.add_posSemidef hterm_psd

/-- Positive-definite specialization of exact Block RBMC recovery: if `A` is positive definite and
`mcCovEstimator Z_{I^c} = (A⁻¹)_{I^c}`, then `blockRbmcSubmatrix A I Z = (A⁻¹)_I`. -/
theorem posDef_blockRbmcSubmatrix_eq_submatrix_inv_of_mcCovEstimator_eq
    {A : Matrix p p ℝ} (hA : A.PosDef) (I : Finset p) {Z : Matrix p s ℝ}
    (hZ :
      mcCovEstimator (Z.submatrix (Subtype.val : {j // j ∉ I} → p) id) =
        (A⁻¹.submatrix (↑) (↑) : Matrix {j // j ∉ I} {j // j ∉ I} ℝ)) :
    blockRbmcSubmatrix A I Z =
      (A⁻¹.submatrix (↑) (↑) : Matrix {i // i ∈ I} {i // i ∈ I} ℝ) :=
  blockRbmcSubmatrix_eq_submatrix_inv_of_mcCovEstimator_eq
    (isHermitian_iff_isSymm.mp hA.isHermitian) hA.isUnit I
    (hA.submatrix Subtype.coe_injective).isUnit hZ

end BlockRBMC

end Estimators

end Papers.arxiv_2502_06377
