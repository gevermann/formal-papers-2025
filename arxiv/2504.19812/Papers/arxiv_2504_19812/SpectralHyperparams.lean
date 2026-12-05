module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   Jixian Li, Timbwaoga A. J. Ouermi, Chris R. Johnson, "Hyper-differential sensitivity analysis
   with respect to model discrepancy: Prior distributions", arXiv:2504.19812,
   https://arxiv.org/abs/2504.19812. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2504_19812.PriorExpectations

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Spectral Hyperparameter Calibration and Rescaled Perturbation Expectations

`M_z`-orthonormal generalized eigenvalue decompositions, rescaled Gaussian optimization-variable
perturbations, spectral ratio expectations and `(0, 1)` bounds, `M_u`-weighted Cauchy–Schwarz and
`γ²` expansions, and variance hyperparameter initialization `α_z` with nested-expectation
calibration under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for Joseph
Hart, Bart van Bloemen Waanders, Jixian Li, Timbwaoga A. J. Ouermi, and Chris R. Johnson,
*Hyper-differential sensitivity analysis with respect to model discrepancy: Prior distributions*
(`arXiv:2504.19812`, `main.tex`).

## Main declarations

* `Papers.arxiv-2504.19812.exists_genEigDecomposition`,
  `Papers.arxiv-2504.19812.genEigDecomposition_inv`,
  `Papers.arxiv-2504.19812.genEigDecomposition_inv_powers`,
  `Papers.arxiv-2504.19812.isOrthogonal_sqrt_mul_eigVec`.
* `Papers.arxiv-2504.19812.rescaledPerturbation`,
  `Papers.arxiv-2504.19812.weightedNormSq_rescaledPerturbation`,
  `Papers.arxiv-2504.19812.rescaledPerturbation_quadForm_eq_spectralRatio`,
  `Papers.arxiv-2504.19812.integrable_spectralRatio_stdGaussian`,
  `Papers.arxiv-2504.19812.integrable_rescaledPerturbation_quadForm_stdGaussian`,
  `Papers.arxiv-2504.19812.integral_rescaledPerturbation_quadForm`,
  `Papers.arxiv-2504.19812.integral_spectralRatio_pos`,
  `Papers.arxiv-2504.19812.integral_spectralRatio_mem_Ioo`.
* `Papers.arxiv-2504.19812.abs_weightedInner_le_sqrt_weightedNormSq`,
  `Papers.arxiv-2504.19812.gamma_sq_pointwise_expansion`,
  `Papers.arxiv-2504.19812.gammaSq_eq_two_mul_of_equal_sensitivity`,
  `Papers.arxiv-2504.19812.initAlphaZ`, `Papers.arxiv-2504.19812.initAlphaZ_eq_spectralRatio`,
  `Papers.arxiv-2504.19812.initAlphaZ_pos`,
  `Papers.arxiv-2504.19812.integral_nested_delta_diff_eq_gammaSq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.19812`), Section 4.4
(`eqn:gamma_criteria`, `eqn:gamma_def`, `eqn:alpha_z`, `eqn:gamma_eqn`, Theorem 4
`thm:exp_delta_z`, `eqn:E_z_eig`, `eqn:expectation_of_ratio`, lines 424–494) and Appendix D
(`proof_thm:exp_delta_z`, lines 802–826).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2504_19812/Errata.lean`:
* Appendix D (`proof_thm:exp_delta_z`, `main.tex:822`): defines `ν_z = M_z^{1/2} V ω_z` rather
  than `(M_z^{1/2} V)ᵀ ω_z`; `rescaledPerturbation_quadForm_eq_spectralRatio` uses the exact
  transpose `(CFC.sqrt M_z * V)ᵀ`.
-/

public section

namespace Papers.arxiv_2504_19812

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix RealInnerProductSpace MatrixOrder

/-! ### 1. Generalized eigendecomposition, rescaled perturbations, and spectral ratio expectation -/

private lemma zpow_neg_four_le_neg_two {x : ℝ} (hx : 1 ≤ x) : x ^ (-4 : ℤ) ≤ x ^ (-2 : ℤ) := by
  simpa [zpow_neg] using inv_anti₀ (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hx))
    (by nlinarith [show x ^ 4 = x ^ 2 * x ^ 2 by ring, show 1 ≤ x ^ 2 by nlinarith])

private lemma zpow_neg_four_lt_neg_two {x : ℝ} (hx : 1 < x) : x ^ (-4 : ℤ) < x ^ (-2 : ℤ) := by
  simpa [zpow_neg] using inv_strictAnti₀ (sq_pos_of_pos (lt_trans zero_lt_one hx))
    (by nlinarith [show x ^ 4 = x ^ 2 * x ^ 2 by ring, show 1 < x ^ 2 by nlinarith])

private lemma transpose_sqrt_eq {ι : Type*} [Fintype ι]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint] (M : Matrix ι ι ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq

section SpectralRatioAndTheorem4

variable {ι_z : Type*} [Fintype ι_z]

private lemma ae_ne_zero_stdGaussian [Nonempty ι_z] :
    ∀ᵐ ω : EuclideanSpace ℝ ι_z ∂(stdGaussian (EuclideanSpace ℝ ι_z)), ω.ofLp ≠ 0 := by
  classical rw [stdGaussian_eq_withDensity]; exact withDensity_absolutelyContinuous _ _ (by simp)

private lemma isSymm_of_genEig [DecidableEq ι_z] {M_z E_z V : Matrix ι_z ι_z ℝ} {lam : ι_z → ℝ}
    (hMz : M_z.IsSymm) (hEz : E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z) : E_z.IsSymm := by
  rw [Matrix.IsSymm, hEz]
  simp [Matrix.transpose_mul, hMz.eq, Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma dotProduct_diagonal_mulVec [DecidableEq ι_z] (d ω : ι_z → ℝ) :
    ω ⬝ᵥ (Matrix.diagonal d).mulVec ω = ∑ i : ι_z, (ω i) ^ 2 * d i := by
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_sq_mul_pos {d : ι_z → ℝ} (hd : ∀ i, 0 < d i) {ω : ι_z → ℝ} (hω : ω ≠ 0) :
    0 < ∑ i : ι_z, (ω i) ^ 2 * d i :=
  let ⟨i₀, hi₀⟩ := Function.ne_iff.mp hω
  Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (hd i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos (sq_pos_of_ne_zero hi₀) (hd i₀)⟩

private lemma zpow_neg_two_pos {x : ℝ} (hx : x ≠ 0) : 0 < x ^ (-2 : ℤ) := by
  simpa [zpow_neg] using inv_pos.mpr (sq_pos_of_ne_zero hx)

private lemma zpow_neg_four_pos {x : ℝ} (hx : x ≠ 0) : 0 < x ^ (-4 : ℤ) := by
  rw [show (-4 : ℤ) = -2 + -2 by norm_num, zpow_add₀ hx]
  exact mul_pos (zpow_neg_two_pos hx) (zpow_neg_two_pos hx)

private noncomputable abbrev spectralRatioFun [DecidableEq ι_z] (lam : ι_z → ℝ)
    (ν : EuclideanSpace ℝ ι_z) : ℝ :=
  (ν.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ν.ofLp) /
    (ν.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ν.ofLp)

/-- Existence of an `M_z`-orthonormal generalized eigenvalue decomposition `E_z = M_z V Λ Vᵀ M_z`
with `Vᵀ M_z V = 1` and nonzero generalized eigenvalues `lam` whenever `M_z` is positive definite
and `E_z` is symmetric and nonsingular. -/
theorem exists_genEigDecomposition [DecidableEq ι_z] {M_z E_z : Matrix ι_z ι_z ℝ}
    (hMz : M_z.PosDef) (hEz_symm : E_z.IsSymm) (hEz_unit : IsUnit E_z.det) :
    ∃ (V : Matrix ι_z ι_z ℝ) (lam : ι_z → ℝ),
      Vᵀ * M_z * V = 1 ∧ (∀ i, lam i ≠ 0) ∧ E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z := by
  set S := CFC.sqrt M_z
  have hS_symm : Sᵀ = S := transpose_sqrt_eq M_z
  have hSS : S * S = M_z := by simpa [S, hS_symm] using hMz.posSemidef.sqrt_mul_transpose_sqrt
  have hS_unit : IsUnit S.det := isUnit_of_mul_isUnit_left
    (by rw [← Matrix.det_mul, hSS]; exact Matrix.isUnit_iff_isUnit_det _ |>.1 hMz.isUnit)
  have hSinv_symm : S⁻¹ᵀ = S⁻¹ := (Matrix.transpose_nonsing_inv S).trans (congrArg Inv.inv hS_symm)
  set H := S⁻¹ * E_z * S⁻¹
  have hH : H.IsHermitian := Matrix.isHermitian_iff_isSymm.2 (by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSinv_symm, hEz_symm.eq,
      ← Matrix.mul_assoc])
  set U : Matrix ι_z ι_z ℝ := (hH.eigenvectorUnitary : Matrix ι_z ι_z ℝ)
  set lam : ι_z → ℝ := hH.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hE_eq : E_z = S * H * S := by
    simp only [H, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS_unit, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS_unit, Matrix.mul_one]
  refine ⟨S⁻¹ * U, lam, ?_, fun i hi0 ↦ hEz_unit.ne_zero ?_, ?_⟩
  · rw [Matrix.transpose_mul, hSinv_symm, ← hSS, show Uᵀ * S⁻¹ * (S * S) * (S⁻¹ * U) =
      Uᵀ * (S⁻¹ * S) * (S * S⁻¹) * U by simp only [Matrix.mul_assoc],
      Matrix.nonsing_inv_mul _ hS_unit, Matrix.mul_nonsing_inv _ hS_unit, Matrix.mul_one,
      Matrix.mul_one, hUtU]
  · rw [hE_eq, hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) hi0]; ring
  · rw [hE_eq, hspec, Matrix.transpose_mul, hSinv_symm, ← hSS]
    calc S * (U * Matrix.diagonal lam * Uᵀ) * S
        = S * (S * S⁻¹) * U * Matrix.diagonal lam * Uᵀ * (S⁻¹ * S) * S := by
          rw [Matrix.mul_nonsing_inv _ hS_unit, Matrix.nonsing_inv_mul _ hS_unit]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = S * S * (S⁻¹ * U) * Matrix.diagonal lam * (Uᵀ * S⁻¹) * (S * S) := by
          simp only [Matrix.mul_assoc]

/-- Rescaled Gaussian perturbation `Δz(ω_z) = ‖z̃‖_{M_z} * (E_z⁻¹ M_z^{1/2} ω_z) /
‖E_z⁻¹ M_z^{1/2} ω_z‖_{M_z}` normalized to match the `M_z`-norm of `z_tilde`. -/
noncomputable def rescaledPerturbation [DecidableEq ι_z]
    (M_z E_z : Matrix ι_z ι_z ℝ) (z_tilde ω_z : ι_z → ℝ) : ι_z → ℝ :=
  let v := (E_z⁻¹ * CFC.sqrt M_z).mulVec ω_z
  (Real.sqrt (weightedNormSq M_z z_tilde) / Real.sqrt (weightedNormSq M_z v)) • v

theorem rescaledPerturbation_def [DecidableEq ι_z]
    (M_z E_z : Matrix ι_z ι_z ℝ) (z_tilde ω_z : ι_z → ℝ) :
    rescaledPerturbation M_z E_z z_tilde ω_z =
      (Real.sqrt (weightedNormSq M_z z_tilde) /
        Real.sqrt (weightedNormSq M_z ((E_z⁻¹ * CFC.sqrt M_z).mulVec ω_z))) •
        (E_z⁻¹ * CFC.sqrt M_z).mulVec ω_z := by rfl

/-- Exact `M_z`-norm preservation of `rescaledPerturbation` when `M_z` is positive definite,
`E_z` is nonsingular, and `ω_z ≠ 0`. -/
theorem weightedNormSq_rescaledPerturbation [DecidableEq ι_z] {M_z E_z : Matrix ι_z ι_z ℝ}
    (hMz : M_z.PosDef) (hEz_unit : IsUnit E_z.det) (z_tilde : ι_z → ℝ) {ω_z : ι_z → ℝ}
    (hω : ω_z ≠ 0) :
    weightedNormSq M_z (rescaledPerturbation M_z E_z z_tilde ω_z) = weightedNormSq M_z z_tilde := by
  have hSS : CFC.sqrt M_z * CFC.sqrt M_z = M_z := by
    simpa [transpose_sqrt_eq M_z] using hMz.posSemidef.sqrt_mul_transpose_sqrt
  set v := (E_z⁻¹ * CFC.sqrt M_z).mulVec ω_z
  have hv_pos : 0 < weightedNormSq M_z v := weightedNormSq_pos hMz fun hv0 ↦ by
    have hS0 : (CFC.sqrt M_z).mulVec ω_z = 0 := by
      simpa [v, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hEz_unit] using congrArg E_z.mulVec hv0
    have hpos := weightedNormSq_pos hMz hω
    rw [weightedNormSq_def, ← hSS, ← Matrix.mulVec_mulVec, hS0, Matrix.mulVec_zero,
      dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [rescaledPerturbation_def, weightedNormSq_smul, div_pow,
    Real.sq_sqrt (weightedNormSq_nonneg hMz.posSemidef z_tilde), Real.sq_sqrt hv_pos.le]
  exact div_mul_cancel₀ _ hv_pos.ne'

/-- Generalized eigendecomposition inverse formula: if `E_z = M_z V Λ Vᵀ M_z` with `Vᵀ M_z V = 1`,
`M_z` nonsingular, and `Λ = diagonal lam` with `∀ i, lam i ≠ 0`, then `E_z⁻¹ = V Λ⁻¹ Vᵀ`. -/
theorem genEigDecomposition_inv [DecidableEq ι_z] {M_z E_z V : Matrix ι_z ι_z ℝ} {lam : ι_z → ℝ}
    (hMz_unit : IsUnit M_z.det) (hV_orth : Vᵀ * M_z * V = 1) (hlam : ∀ i, lam i ≠ 0)
    (hEz : E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z) :
    E_z⁻¹ = V * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Vᵀ := by
  have hdiag : Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (lam i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    rcases eq_or_ne i j with rfl | h
    · simp [mul_inv_cancel₀ (hlam i)]
    · simp [h]
  have hM_VVt : M_z * (V * Vᵀ) = 1 := by
    have h1 := congrArg (fun X ↦ M_z * X * M_z⁻¹) (mul_eq_one_comm.1 hV_orth)
    simp only [Matrix.mul_one, Matrix.mul_assoc] at h1; rw [Matrix.mul_nonsing_inv _ hMz_unit] at h1
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMz_unit] using h1
  refine Matrix.inv_eq_right_inv ?_
  rw [hEz, show M_z * V * Matrix.diagonal lam * Vᵀ * M_z *
      (V * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Vᵀ) =
    M_z * V * (Matrix.diagonal lam * (Vᵀ * M_z * V) * Matrix.diagonal (fun i ↦ (lam i)⁻¹)) * Vᵀ
    by simp only [Matrix.mul_assoc], hV_orth, Matrix.mul_one, hdiag, Matrix.mul_one,
    Matrix.mul_assoc, hM_VVt]

/-- Spectral powers of `E_z⁻¹` interlaced with `M_z` under `E_z = M_z V Λ Vᵀ M_z`:
`E_z⁻¹ M_z E_z⁻¹ = V Λ⁻² Vᵀ` and `E_z⁻¹ M_z E_z⁻¹ M_z E_z⁻¹ M_z E_z⁻¹ = V Λ⁻⁴ Vᵀ`. -/
theorem genEigDecomposition_inv_powers [DecidableEq ι_z] {M_z E_z V : Matrix ι_z ι_z ℝ}
    {lam : ι_z → ℝ} (hMz_unit : IsUnit M_z.det) (hV_orth : Vᵀ * M_z * V = 1) (hlam : ∀ i, lam i ≠ 0)
    (hEz : E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z) :
    E_z⁻¹ * M_z * E_z⁻¹ = V * Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ)) * Vᵀ ∧
      E_z⁻¹ * M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z * E_z⁻¹ =
        V * Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ)) * Vᵀ := by
  have hstep {d : ι_z → ℝ} (A : Matrix ι_z ι_z ℝ) (hA : A = V * Matrix.diagonal d * Vᵀ) :
      A * M_z * A = V * Matrix.diagonal (fun i ↦ d i * d i) * Vᵀ := by
    rw [hA, show V * Matrix.diagonal d * Vᵀ * M_z * (V * Matrix.diagonal d * Vᵀ) =
      V * Matrix.diagonal d * (Vᵀ * M_z * V) * Matrix.diagonal d * Vᵀ by
      simp only [Matrix.mul_assoc], hV_orth, Matrix.mul_one, ← Matrix.diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
  have hsq : E_z⁻¹ * M_z * E_z⁻¹ = V * Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ)) * Vᵀ := by
    rw [hstep E_z⁻¹ (genEigDecomposition_inv hMz_unit hV_orth hlam hEz)]
    congr 2; ext i; simp [zpow_neg, sq]
  refine ⟨hsq, ?_⟩
  rw [show E_z⁻¹ * M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z * E_z⁻¹ =
      (E_z⁻¹ * M_z * E_z⁻¹) * M_z * (E_z⁻¹ * M_z * E_z⁻¹) by simp only [Matrix.mul_assoc],
    hstep _ hsq]
  congr 2; refine congrArg Matrix.diagonal (funext fun i ↦ ?_); rw [← zpow_add₀ (hlam i)]; norm_num

/-- Orthogonality of `Q = M_z^{1/2} V` (`Qᵀ Q = 1` and `Q Qᵀ = 1`) whenever `M_z` is positive
semidefinite and `Vᵀ M_z V = 1`. -/
theorem isOrthogonal_sqrt_mul_eigVec [DecidableEq ι_z] {M_z V : Matrix ι_z ι_z ℝ}
    (hMz : M_z.PosSemidef) (hV_orth : Vᵀ * M_z * V = 1) :
    (CFC.sqrt M_z * V)ᵀ * (CFC.sqrt M_z * V) = 1 ∧
      (CFC.sqrt M_z * V) * (CFC.sqrt M_z * V)ᵀ = 1 := by
  have hleft : (CFC.sqrt M_z * V)ᵀ * (CFC.sqrt M_z * V) = 1 := by
    rw [Matrix.transpose_mul, transpose_sqrt_eq M_z, show Vᵀ * CFC.sqrt M_z * (CFC.sqrt M_z * V) =
      Vᵀ * (CFC.sqrt M_z * (CFC.sqrt M_z)ᵀ) * V by
        rw [transpose_sqrt_eq M_z]; simp [Matrix.mul_assoc],
      hMz.sqrt_mul_transpose_sqrt, hV_orth]
  exact ⟨hleft, mul_eq_one_comm.1 hleft⟩

/-- Pointwise spectral ratio representation for `rescaledPerturbation` at any nonzero `ω_z`: with
`Q = M_z^{1/2} V` and `ν = Qᵀ ω_z`,
`Δz(ω_z)ᵀ M_z E_z⁻¹ M_z E_z⁻¹ M_z Δz(ω_z) = ‖z̃‖_{M_z}² * (νᵀ Λ⁻⁴ ν) / (νᵀ Λ⁻² ν)`. -/
theorem rescaledPerturbation_quadForm_eq_spectralRatio [DecidableEq ι_z]
    {M_z E_z V : Matrix ι_z ι_z ℝ} {lam : ι_z → ℝ} (hMz : M_z.PosDef) (hV_orth : Vᵀ * M_z * V = 1)
    (hlam : ∀ i, lam i ≠ 0) (hEz : E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z)
    (z_tilde : ι_z → ℝ) {ω_z : ι_z → ℝ} (hω : ω_z ≠ 0) :
    let Δz := rescaledPerturbation M_z E_z z_tilde ω_z
    let ν := (CFC.sqrt M_z * V)ᵀ.mulVec ω_z
    Δz ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec Δz =
      weightedNormSq M_z z_tilde *
        ((ν ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ν) /
          (ν ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ν)) := by
  intro Δz ν
  have hMz_unit : IsUnit M_z.det := Matrix.isUnit_iff_isUnit_det _ |>.1 hMz.isUnit
  have hsqrt_symm := transpose_sqrt_eq M_z
  have hEinv_symm : E_z⁻¹ᵀ = E_z⁻¹ := (Matrix.transpose_nonsing_inv E_z).trans
    (congrArg Inv.inv (isSymm_of_genEig hMz.isHermitian.isSymm hEz).eq)
  obtain ⟨hpow2, hpow4⟩ := genEigDecomposition_inv_powers hMz_unit hV_orth hlam hEz
  set v := (E_z⁻¹ * CFC.sqrt M_z).mulVec ω_z
  have hconj (A : Matrix ι_z ι_z ℝ) (d : ι_z → ℝ)
      (hA : E_z⁻¹ * A * E_z⁻¹ = V * Matrix.diagonal d * Vᵀ) :
      v ⬝ᵥ A.mulVec v = ν ⬝ᵥ (Matrix.diagonal d).mulVec ν := by
    calc v ⬝ᵥ A.mulVec v
        = ω_z ⬝ᵥ (CFC.sqrt M_z * (E_z⁻¹ * A * E_z⁻¹) * CFC.sqrt M_z).mulVec ω_z := by
          simp only [v, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_mul, hsqrt_symm, hEinv_symm, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ω_z ⬝ᵥ ((CFC.sqrt M_z * V) * Matrix.diagonal d * (CFC.sqrt M_z * V)ᵀ).mulVec ω_z := by
          rw [hA, Matrix.transpose_mul, hsqrt_symm]; simp only [Matrix.mul_assoc]
      _ = ν ⬝ᵥ (Matrix.diagonal d).mulVec ν := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose]
  have hden := hconj M_z (fun i ↦ (lam i) ^ (-2 : ℤ)) hpow2
  have hnum := hconj (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z) (fun i ↦ (lam i) ^ (-4 : ℤ))
    (by simpa only [Matrix.mul_assoc] using hpow4)
  have hν_ne : ν ≠ 0 := fun hν0 ↦ hω <| by
    have h0 := congrArg (CFC.sqrt M_z * V).mulVec hν0
    rwa [Matrix.mulVec_mulVec, (isOrthogonal_sqrt_mul_eigVec hMz.posSemidef hV_orth).2,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h0
  have hden_pos : 0 < weightedNormSq M_z v := by
    rw [weightedNormSq_def, hden, dotProduct_diagonal_mulVec]
    exact sum_sq_mul_pos (fun i ↦ zpow_neg_two_pos (hlam i)) hν_ne
  have hscale : Δz ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec Δz =
      (Real.sqrt (weightedNormSq M_z z_tilde) / Real.sqrt (weightedNormSq M_z v)) ^ 2 *
        (v ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec v) := by
    simp only [Δz, rescaledPerturbation_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, sq, mul_assoc, v]
  rw [hscale, div_pow, Real.sq_sqrt (weightedNormSq_nonneg hMz.posSemidef z_tilde),
    Real.sq_sqrt hden_pos.le, weightedNormSq_def M_z v, hden, hnum]; ring

private lemma measurable_spectralRatio [DecidableEq ι_z] (lam : ι_z → ℝ) :
    Measurable (spectralRatioFun lam) := by
  have hcont (d : ι_z → ℝ) :
      Continuous (fun ν : EuclideanSpace ℝ ι_z ↦ ν.ofLp ⬝ᵥ (Matrix.diagonal d).mulVec ν.ofLp) := by
    rw [show (fun ν : EuclideanSpace ℝ ι_z ↦ ν.ofLp ⬝ᵥ (Matrix.diagonal d).mulVec ν.ofLp) =
      fun ν ↦ ∑ i : ι_z, ν i * (d i * ν i) by funext ν; simp [dotProduct, Matrix.mulVec_diagonal]]
    fun_prop
  exact (hcont _).measurable.div (hcont _).measurable

/-- Bochner integrability of `(νᵀ Λ⁻⁴ ν) / (νᵀ Λ⁻² ν)` with respect to `stdGaussian` on a nonempty
optimization index type `ι_z` for nonzero generalized eigenvalues `lam`. -/
theorem integrable_spectralRatio_stdGaussian [Nonempty ι_z] [DecidableEq ι_z]
    {lam : ι_z → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    Integrable (fun ν : EuclideanSpace ℝ ι_z ↦
        (ν.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ν.ofLp) /
          (ν.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ν.ofLp))
      (stdGaussian (EuclideanSpace ℝ ι_z)) := by
  refine Integrable.of_bound (measurable_spectralRatio lam).aestronglyMeasurable
    (∑ i : ι_z, (lam i) ^ (-2 : ℤ)) (ae_ne_zero_stdGaussian.mono fun ν hν ↦ ?_)
  rw [dotProduct_diagonal_mulVec, dotProduct_diagonal_mulVec]
  set D := ∑ i : ι_z, (ν i) ^ 2 * (lam i) ^ (-2 : ℤ)
  have hz2 : ∀ i, 0 < (lam i) ^ (-2 : ℤ) := fun i ↦ zpow_neg_two_pos (hlam i)
  have hnum_nn : 0 ≤ ∑ i : ι_z, (ν i) ^ 2 * (lam i) ^ (-4 : ℤ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (zpow_neg_four_pos (hlam i)).le
  have hD_pos : 0 < D := sum_sq_mul_pos hz2 hν
  rw [Real.norm_of_nonneg (div_nonneg hnum_nn hD_pos.le), div_le_iff₀ hD_pos, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle := Finset.single_le_sum (fun i _ ↦ mul_nonneg (sq_nonneg (ν i)) (hz2 i).le)
    (Finset.mem_univ j)
  calc (ν j) ^ 2 * (lam j) ^ (-4 : ℤ)
      = ((ν j) ^ 2 * (lam j) ^ (-2 : ℤ)) * (lam j) ^ (-2 : ℤ) := by
        rw [show (-4 : ℤ) = -2 + -2 by norm_num, zpow_add₀ (hlam j), mul_assoc]
    _ ≤ (lam j) ^ (-2 : ℤ) * D := by
        rw [mul_comm _ D]; exact mul_le_mul_of_nonneg_right hle (hz2 j).le

private noncomputable abbrev rescaledQuadForm [DecidableEq ι_z]
    (M_z E_z : Matrix ι_z ι_z ℝ) (z_tilde : ι_z → ℝ) (ω_z : EuclideanSpace ℝ ι_z) : ℝ :=
  rescaledPerturbation M_z E_z z_tilde ω_z.ofLp ⬝ᵥ
    (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec (rescaledPerturbation M_z E_z z_tilde ω_z.ofLp)

private lemma rescaledPerturbation_quadForm_ae_eq [Nonempty ι_z] [DecidableEq ι_z]
    {M_z E_z V : Matrix ι_z ι_z ℝ} {lam : ι_z → ℝ} (hMz : M_z.PosDef) (hV_orth : Vᵀ * M_z * V = 1)
    (hlam : ∀ i, lam i ≠ 0) (hEz : E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z)
    (z_tilde : ι_z → ℝ) :
    let μ := stdGaussian (EuclideanSpace ℝ ι_z)
    let Q := (CFC.sqrt M_z * V)ᵀ
    (rescaledQuadForm M_z E_z z_tilde =ᵐ[μ]
      fun ω_z ↦ weightedNormSq M_z z_tilde * spectralRatioFun lam (Q.toEuclideanLin ω_z)) ∧
      Integrable (fun ω_z ↦ spectralRatioFun lam (Q.toEuclideanLin ω_z)) μ ∧
      ∫ ω_z, spectralRatioFun lam (Q.toEuclideanLin ω_z) ∂μ =
        ∫ ω_z, spectralRatioFun lam ω_z ∂μ := by
  intro μ Q
  have hmap : μ.map (fun ω ↦ Q.toEuclideanLin ω) = μ := by
    have hQ : Q * Qᵀ = 1 := by
      simpa [Q] using (isOrthogonal_sqrt_mul_eigVec hMz.posSemidef hV_orth).1
    have hfun : (fun ω : EuclideanSpace ℝ ι_z ↦ Q.toEuclideanLin ω) =
        fun ω ↦ Q.toEuclideanLin ω + (0 : EuclideanSpace ℝ ι_z) := funext fun _ ↦ (add_zero _).symm
    have hstd : μ = multivariateGaussian (0 : EuclideanSpace ℝ ι_z) 1 := by
      simp [μ, multivariateGaussian]
    rw [hfun, hstd, map_affine_multivariateGaussian 0 Matrix.PosSemidef.one Q 0,
      map_zero, zero_add, Matrix.mul_one, hQ]
  have hmeas_Q : AEMeasurable (fun ω : EuclideanSpace ℝ ι_z ↦ Q.toEuclideanLin ω) μ :=
    Q.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable
  have hf_int := integrable_spectralRatio_stdGaussian hlam
  refine ⟨ae_ne_zero_stdGaussian.mono fun ω_z hω ↦ ?_, ?_, ?_⟩
  · have happly : (Q.toEuclideanLin ω_z).ofLp = Q.mulVec ω_z.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) Q ω_z
    simpa [rescaledQuadForm, spectralRatioFun, Q, happly] using
      rescaledPerturbation_quadForm_eq_spectralRatio hMz hV_orth hlam hEz z_tilde hω
  · exact (integrable_map_measure (by rw [hmap]; exact hf_int.aestronglyMeasurable) hmeas_Q).mp
      (by rwa [hmap])
  · rw [← integral_map hmeas_Q (by rw [hmap]; exact hf_int.aestronglyMeasurable), hmap]

/-- Bochner integrability of `Δz(ω_z)ᵀ M_z E_z⁻¹ M_z E_z⁻¹ M_z Δz(ω_z)` with respect to the
standard Gaussian measure on `EuclideanSpace ℝ ι_z` for positive-definite `M_z` and symmetric
nonsingular `E_z` on a nonempty index type `ι_z`. -/
theorem integrable_rescaledPerturbation_quadForm_stdGaussian [Nonempty ι_z] [DecidableEq ι_z]
    {M_z E_z : Matrix ι_z ι_z ℝ} (hMz : M_z.PosDef) (hEz_symm : E_z.IsSymm)
    (hEz_unit : IsUnit E_z.det) (z_tilde : ι_z → ℝ) :
    Integrable (fun ω_z : EuclideanSpace ℝ ι_z ↦
      rescaledPerturbation M_z E_z z_tilde ω_z.ofLp ⬝ᵥ
        (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec (rescaledPerturbation M_z E_z z_tilde ω_z.ofLp))
      (stdGaussian (EuclideanSpace ℝ ι_z)) := by
  obtain ⟨V, lam, hV_orth, hlam, hEz⟩ := exists_genEigDecomposition hMz hEz_symm hEz_unit
  obtain ⟨hpt, hint, _⟩ := rescaledPerturbation_quadForm_ae_eq hMz hV_orth hlam hEz z_tilde
  exact (hint.const_mul (weightedNormSq M_z z_tilde)).congr hpt.symm

/-- Spectral representation of the expected quadratic form of rescaled Gaussian perturbations on a
nonempty index type `ι_z`: when `E_z = M_z V Λ Vᵀ M_z` is an `M_z`-orthonormal generalized
eigendecomposition (`Vᵀ M_z V = 1`) with positive-definite `M_z` and nonzero eigenvalues `lam`,
`𝔼[Δz(ω_z)ᵀ M_z E_z⁻¹ M_z E_z⁻¹ M_z Δz(ω_z)] = ‖z̃‖_{M_z}² * 𝔼[(ω_zᵀ Λ⁻⁴ ω_z) / (ω_zᵀ Λ⁻² ω_z)]`. -/
theorem integral_rescaledPerturbation_quadForm [Nonempty ι_z] [DecidableEq ι_z]
    {M_z E_z V : Matrix ι_z ι_z ℝ} {lam : ι_z → ℝ} (hMz : M_z.PosDef) (hV_orth : Vᵀ * M_z * V = 1)
    (hlam : ∀ i, lam i ≠ 0) (hEz : E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z)
    (z_tilde : ι_z → ℝ) :
    ∫ ω_z : EuclideanSpace ℝ ι_z,
        rescaledPerturbation M_z E_z z_tilde ω_z.ofLp ⬝ᵥ
          (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec (rescaledPerturbation M_z E_z z_tilde ω_z.ofLp)
        ∂(stdGaussian (EuclideanSpace ℝ ι_z)) =
      weightedNormSq M_z z_tilde *
        ∫ ω_z : EuclideanSpace ℝ ι_z,
          (ω_z.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ω_z.ofLp) /
            (ω_z.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ω_z.ofLp)
          ∂(stdGaussian (EuclideanSpace ℝ ι_z)) := by
  obtain ⟨hpt, _, heq⟩ := rescaledPerturbation_quadForm_ae_eq hMz hV_orth hlam hEz z_tilde
  rw [integral_congr_ae hpt, integral_const_mul, heq]

/-- Generalized eigenvalues of `stationaryOperator β_z K_z M_z = β_z K_z + M_z` satisfy
`λ = 1 + β_z ‖v‖_{K_z}² ≥ 1` whenever `β_z ≥ 0`, `K_z` is positive semidefinite, and `v` has unit
`M_z`-norm. -/
theorem genEigenvalue_ge_one {β_z lam : ℝ} (hβ : 0 ≤ β_z) {K_z M_z : Matrix ι_z ι_z ℝ}
    (hK : K_z.PosSemidef) {v : ι_z → ℝ} (hv_norm : weightedNormSq M_z v = 1)
    (heig : (stationaryOperator β_z K_z M_z).mulVec v = lam • M_z.mulVec v) :
    lam = 1 + β_z * weightedNormSq K_z v ∧ 1 ≤ lam := by
  have hdot := congrArg (fun u ↦ v ⬝ᵥ u) heig
  simp only [stationaryOperator_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hdot
  rw [weightedNormSq_def] at hv_norm
  have hlam : lam = 1 + β_z * weightedNormSq K_z v := by
    rw [weightedNormSq_def, hv_norm, mul_one] at *; linarith
  exact ⟨hlam, by nlinarith [weightedNormSq_nonneg hK v]⟩

/-- Pointwise `[0, 1]` bounds on `(ωᵀ Λ⁻⁴ ω) / (ωᵀ Λ⁻² ω)` at any nonzero vector `ω` whenever
`∀ i, 1 ≤ lam i`. -/
theorem spectralRatio_bounds [DecidableEq ι_z] {lam : ι_z → ℝ} (hlam : ∀ i, 1 ≤ lam i)
    {ω : ι_z → ℝ} (hω : ω ≠ 0) :
    0 ≤ (ω ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ω) /
          (ω ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ω) ∧
      (ω ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ω) /
          (ω ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ω) ≤ 1 := by
  rw [dotProduct_diagonal_mulVec, dotProduct_diagonal_mulVec]
  have hne : ∀ i, lam i ≠ 0 := fun i ↦ (lt_of_lt_of_le zero_lt_one (hlam i)).ne'
  have hden_pos := sum_sq_mul_pos (fun i ↦ zpow_neg_two_pos (hne i)) hω
  exact ⟨div_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (zpow_neg_four_pos (hne i)).le)
      hden_pos.le,
    (div_le_one hden_pos).2 (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (zpow_neg_four_le_neg_two (hlam i)) (sq_nonneg _))⟩

/-- Pointwise strict upper bound `(ωᵀ Λ⁻⁴ ω) / (ωᵀ Λ⁻² ω) < 1` whenever `∀ i, 1 ≤ lam i` and
some coordinate satisfies `1 < lam i` and `ω i ≠ 0`. -/
theorem spectralRatio_lt_one [DecidableEq ι_z] {lam : ι_z → ℝ} (hlam : ∀ i, 1 ≤ lam i)
    (ω : ι_z → ℝ) (hstrict : ∃ i, 1 < lam i ∧ ω i ≠ 0) :
    (ω ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ω) /
        (ω ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ω) < 1 := by
  rw [dotProduct_diagonal_mulVec, dotProduct_diagonal_mulVec]
  have hpos : ∀ i, 0 < lam i := fun i ↦ lt_of_lt_of_le zero_lt_one (hlam i)
  rcases hstrict with ⟨i₀, hlam₀, hω₀⟩
  rw [div_lt_one (Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (zpow_nonneg (hpos i).le _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (sq_pos_of_ne_zero hω₀) (zpow_pos (hpos i₀) _)⟩)]
  exact Finset.sum_lt_sum
    (fun i _ ↦ mul_le_mul_of_nonneg_left (zpow_neg_four_le_neg_two (hlam i)) (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀,
      mul_lt_mul_of_pos_left (zpow_neg_four_lt_neg_two hlam₀) (sq_pos_of_ne_zero hω₀)⟩

private def unitShiftedBox (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {ω | ∀ j : ι, ω j ∈ Set.Ioo (1 : ℝ) 2}

private lemma unitShiftedBox_den_bounds [DecidableEq ι_z] {lam : ι_z → ℝ}
    (hlam : ∀ i, lam i ≠ 0) (i₀ : ι_z) :
    let M : ℝ := ∑ j : ι_z, 4 * (lam j) ^ (-2 : ℤ)
    MeasurableSet (unitShiftedBox ι_z) ∧
      0 < (stdGaussian (EuclideanSpace ℝ ι_z)).real (unitShiftedBox ι_z) ∧ 0 < M ∧
      ∀ ω ∈ unitShiftedBox ι_z, (lam i₀) ^ (-4 : ℤ) / M ≤ spectralRatioFun lam ω ∧
        0 < ∑ i : ι_z, (ω i) ^ 2 * (lam i) ^ (-2 : ℤ) ∧
        ∑ i : ι_z, (ω i) ^ 2 * (lam i) ^ (-2 : ℤ) ≤ M := by
  intro M
  have hopen : IsOpen (unitShiftedBox ι_z) := by
    rw [show unitShiftedBox ι_z =
      ⋂ j : ι_z, (fun ω : EuclideanSpace ℝ ι_z ↦ ω j) ⁻¹' Set.Ioo 1 2 by
      ext; simp [unitShiftedBox]]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ j)
  set μ := stdGaussian (EuclideanSpace ℝ ι_z)
  let x₀ : EuclideanSpace ℝ ι_z := WithLp.toLp 2 fun _ : ι_z ↦ (3 / 2 : ℝ)
  have hpos : 0 < μ (unitShiftedBox ι_z) :=
    (Measure.mem_support_iff_forall x₀).mp (by rw [support_stdGaussian]; trivial) _
      (hopen.mem_nhds fun _ ↦ by simp [x₀]; norm_num)
  refine ⟨hopen.measurableSet, ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _),
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (by norm_num) (zpow_neg_two_pos (hlam j)).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos (by norm_num) (zpow_neg_two_pos (hlam i₀))⟩, fun ω hω ↦ ?_⟩
  have hD_pos : 0 < ∑ i : ι_z, (ω i) ^ 2 * (lam i) ^ (-2 : ℤ) :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (zpow_neg_two_pos (hlam i)).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos (by nlinarith [(hω i₀).1]) (zpow_neg_two_pos (hlam i₀))⟩
  have hD_le : ∑ i : ι_z, (ω i) ^ 2 * (lam i) ^ (-2 : ℤ) ≤ M :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (by nlinarith [(hω j).1, (hω j).2]) (zpow_neg_two_pos (hlam j)).le
  have hnum_ge : (lam i₀) ^ (-4 : ℤ) ≤ ∑ i : ι_z, (ω i) ^ 2 * (lam i) ^ (-4 : ℤ) :=
    (le_mul_of_one_le_left (zpow_neg_four_pos (hlam i₀)).le (by nlinarith [(hω i₀).1])).trans
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (sq_nonneg _) (zpow_neg_four_pos (hlam i)).le)
        (Finset.mem_univ i₀))
  refine ⟨?_, hD_pos, hD_le⟩
  dsimp only [spectralRatioFun]; rw [dotProduct_diagonal_mulVec, dotProduct_diagonal_mulVec]
  exact (div_le_div_of_nonneg_left (zpow_neg_four_pos (hlam i₀)).le hD_pos hD_le).trans
    (div_le_div_of_nonneg_right hnum_ge hD_pos.le)

/-- Strict positivity of `𝔼[(ω_zᵀ Λ⁻⁴ ω_z) / (ω_zᵀ Λ⁻² ω_z)]` under the standard Gaussian measure
on a nonempty index type `ι_z` for any nonzero generalized eigenvalues `lam`. -/
theorem integral_spectralRatio_pos [Nonempty ι_z] [DecidableEq ι_z]
    {lam : ι_z → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    0 < ∫ ω_z : EuclideanSpace ℝ ι_z,
      (ω_z.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ω_z.ofLp) /
        (ω_z.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ω_z.ofLp)
      ∂(stdGaussian (EuclideanSpace ℝ ι_z)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι_z›
  set μ := stdGaussian (EuclideanSpace ℝ ι_z)
  set M : ℝ := ∑ j : ι_z, 4 * (lam j) ^ (-2 : ℤ)
  obtain ⟨hB_meas, hμB_pos, hM_pos, hbox⟩ := unitShiftedBox_den_bounds hlam i₀
  have hf_int := integrable_spectralRatio_stdGaussian hlam
  have hae_nn : 0 ≤ᵐ[μ] spectralRatioFun lam := ae_ne_zero_stdGaussian.mono fun ω hω ↦ by
    dsimp only [spectralRatioFun]; rw [dotProduct_diagonal_mulVec, dotProduct_diagonal_mulVec]
    exact div_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (zpow_neg_four_pos (hlam i)).le)
      (sum_sq_mul_pos (fun i ↦ zpow_neg_two_pos (hlam i)) hω).le
  have hset_ge : μ.real (unitShiftedBox ι_z) * ((lam i₀) ^ (-4 : ℤ) / M) ≤
      ∫ ω in unitShiftedBox ι_z, spectralRatioFun lam ω ∂μ := by
    rw [show μ.real (unitShiftedBox ι_z) * ((lam i₀) ^ (-4 : ℤ) / M) =
      ∫ _ in unitShiftedBox ι_z, (lam i₀) ^ (-4 : ℤ) / M ∂μ by simp [smul_eq_mul]]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
      hf_int.integrableOn hB_meas fun ω hω ↦ (hbox ω hω).1
  exact lt_of_lt_of_le (mul_pos hμB_pos (div_pos (zpow_neg_four_pos (hlam i₀)) hM_pos))
    (hset_ge.trans (setIntegral_le_integral hf_int hae_nn))

/-- Strict `(0, 1)` interval membership of `𝔼[(ω_zᵀ Λ⁻⁴ ω_z) / (ω_zᵀ Λ⁻² ω_z)]` under the
standard Gaussian measure whenever `∀ i, 1 ≤ lam i` and `∃ i, 1 < lam i`. -/
theorem integral_spectralRatio_mem_Ioo [DecidableEq ι_z]
    {lam : ι_z → ℝ} (hlam : ∀ i, 1 ≤ lam i) (hstrict : ∃ i, 1 < lam i) :
    (∫ ω_z : EuclideanSpace ℝ ι_z,
        (ω_z.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ω_z.ofLp) /
          (ω_z.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ω_z.ofLp)
        ∂(stdGaussian (EuclideanSpace ℝ ι_z))) ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases hstrict with ⟨i₀, hlam₀⟩
  have hne_inst : Nonempty ι_z := ⟨i₀⟩
  have hne : ∀ i, lam i ≠ 0 := fun i ↦ (lt_of_lt_of_le zero_lt_one (hlam i)).ne'
  refine ⟨integral_spectralRatio_pos hne, ?_⟩
  set μ := stdGaussian (EuclideanSpace ℝ ι_z)
  set M : ℝ := ∑ j : ι_z, 4 * (lam j) ^ (-2 : ℤ)
  obtain ⟨hB_meas, hμB_pos, hM_pos, hbox⟩ := unitShiftedBox_den_bounds hne i₀
  have hf_int := integrable_spectralRatio_stdGaussian hne
  set δ : ℝ := (lam i₀) ^ (-2 : ℤ) - (lam i₀) ^ (-4 : ℤ)
  have hδ_pos : 0 < δ := sub_pos.mpr (zpow_neg_four_lt_neg_two hlam₀)
  have hB_le : ∫ ω in unitShiftedBox ι_z, spectralRatioFun lam ω ∂μ ≤
      μ.real (unitShiftedBox ι_z) * (1 - δ / M) := by
    rw [show μ.real (unitShiftedBox ι_z) * (1 - δ / M) =
      ∫ _ in unitShiftedBox ι_z, (1 - δ / M) ∂μ by simp [smul_eq_mul]]
    refine setIntegral_mono_on hf_int.integrableOn
      (integrableOn_const (hs := measure_ne_top μ _)) hB_meas fun ω hω ↦ ?_
    dsimp only [spectralRatioFun]; rw [dotProduct_diagonal_mulVec, dotProduct_diagonal_mulVec]
    set N := ∑ i : ι_z, (ω i) ^ 2 * (lam i) ^ (-4 : ℤ)
    set D := ∑ i : ι_z, (ω i) ^ 2 * (lam i) ^ (-2 : ℤ)
    obtain ⟨_, hD_pos, hD_le⟩ := hbox ω hω
    have hdiff_ge : δ ≤ D - N := by
      rw [show D - N = ∑ i : ι_z, (ω i) ^ 2 * ((lam i) ^ (-2 : ℤ) - (lam i) ^ (-4 : ℤ)) by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact (le_mul_of_one_le_left hδ_pos.le (by nlinarith [(hω i₀).1])).trans
        (Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (zpow_neg_four_le_neg_two (hlam i))))
          (Finset.mem_univ i₀))
    have hdiv_le : N / D ≤ 1 - δ / D := by
      rw [le_sub_iff_add_le, ← add_div, div_le_one hD_pos]; linarith
    linarith [div_le_div_of_nonneg_left hδ_pos.le hD_pos hD_le]
  have hBc_le : ∫ ω in (unitShiftedBox ι_z)ᶜ, spectralRatioFun lam ω ∂μ ≤
      μ.real (unitShiftedBox ι_z)ᶜ := by
    rw [show μ.real (unitShiftedBox ι_z)ᶜ = ∫ _ in (unitShiftedBox ι_z)ᶜ, (1 : ℝ) ∂μ by
      simp [smul_eq_mul]]
    exact setIntegral_mono_ae hf_int.integrableOn (integrableOn_const (hs := measure_ne_top μ _))
      (ae_ne_zero_stdGaussian.mono fun ω hω ↦ (spectralRatio_bounds hlam hω).2)
  have hprob : μ.real (unitShiftedBox ι_z) + μ.real (unitShiftedBox ι_z)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hB_meas]; simp [μ]
  change ∫ ω, spectralRatioFun lam ω ∂μ < 1
  rw [← integral_add_compl hB_meas hf_int]; nlinarith [div_pos hδ_pos hM_pos]

private lemma integral_rescaledPerturbation_quadForm_pos [Nonempty ι_z] [DecidableEq ι_z]
    {M_z E_z : Matrix ι_z ι_z ℝ} (hMz : M_z.PosDef) (hEz_symm : E_z.IsSymm)
    (hEz_unit : IsUnit E_z.det) {z_tilde : ι_z → ℝ} (hz_tilde : z_tilde ≠ 0) :
    0 < ∫ ω_z : EuclideanSpace ℝ ι_z, rescaledQuadForm M_z E_z z_tilde ω_z
      ∂(stdGaussian (EuclideanSpace ℝ ι_z)) := by
  obtain ⟨V, lam, hV_orth, hlam, hEz⟩ := exists_genEigDecomposition hMz hEz_symm hEz_unit
  rw [integral_rescaledPerturbation_quadForm hMz hV_orth hlam hEz z_tilde]
  exact mul_pos (weightedNormSq_pos hMz hz_tilde) (integral_spectralRatio_pos hlam)

end SpectralRatioAndTheorem4

/-! ### 2. Discrepancy sensitivity difference decomposition and variance initialization `α_z` -/

section GammaAndAlphaZ

/-- `M_u`-weighted Cauchy–Schwarz inequality for positive-semidefinite `M_u`:
`|(u, v)_{M_u}| ≤ ‖u‖_{M_u} * ‖v‖_{M_u}`, showing that the cosine of the `M_u`-angle between
nonzero sensitivity increments lies in `[-1, 1]`. -/
theorem abs_weightedInner_le_sqrt_weightedNormSq {ι_u : Type*} [Fintype ι_u]
    {M_u : Matrix ι_u ι_u ℝ} (hMu : M_u.PosSemidef) (u v : ι_u → ℝ) :
    |weightedInner M_u u v| ≤
      Real.sqrt (weightedNormSq M_u u) * Real.sqrt (weightedNormSq M_u v) := by
  classical
  set S := CFC.sqrt M_u
  have hS_symm : Sᵀ = S := transpose_sqrt_eq M_u
  have hSS : S * S = M_u := by simpa [S, hS_symm] using hMu.sqrt_mul_transpose_sqrt
  have hinner_eq (x y : ι_u → ℝ) :
      weightedInner M_u x y = ⟪WithLp.toLp 2 (S.mulVec x), WithLp.toLp 2 (S.mulVec y)⟫ := by
    rw [weightedInner_def, ← hSS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hS_symm, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  have hnorm_eq (x : ι_u → ℝ) :
      Real.sqrt (weightedNormSq M_u x) = ‖WithLp.toLp 2 (S.mulVec x)‖ := by
    rw [← weightedInner_self, hinner_eq, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hinner_eq u v, hnorm_eq u, hnorm_eq v]; exact abs_real_inner_le_norm _ _

/-- Pointwise quadratic expansion of the `M_u`-weighted squared norm of `ΔS - ΔS̃` for symmetric
`M_u`: `‖ΔS - ΔS̃‖_{M_u}² = ‖ΔS‖_{M_u}² + ‖ΔS̃‖_{M_u}² - 2 (ΔS, ΔS̃)_{M_u}`. -/
theorem gamma_sq_pointwise_expansion {ι_u : Type*} [Fintype ι_u] {M_u : Matrix ι_u ι_u ℝ}
    (hMu_symm : M_u.IsSymm) (ΔS ΔS_tilde : ι_u → ℝ) :
    weightedNormSq M_u (ΔS - ΔS_tilde) =
      weightedNormSq M_u ΔS + weightedNormSq M_u ΔS_tilde - 2 * weightedInner M_u ΔS ΔS_tilde := by
  rw [weightedNormSq_def, weightedNormSq_def, weightedNormSq_def, weightedInner_def,
    Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  have hcomm : ΔS ⬝ᵥ M_u.mulVec ΔS_tilde = ΔS_tilde ⬝ᵥ M_u.mulVec ΔS := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMu_symm.eq, dotProduct_comm]
  linarith

/-- Under equal average squared sensitivity `∫ ‖ΔS‖_{M_u}² ∂μ = ∫ ‖ΔS̃‖_{M_u}² ∂μ` and symmetric
`M_u`, `∫ ‖ΔS(x) - ΔS̃(x)‖_{M_u}² ∂μ = 2 * ∫ (‖ΔS̃(x)‖_{M_u}² - (ΔS(x), ΔS̃(x))_{M_u}) ∂μ`. -/
theorem gammaSq_eq_two_mul_of_equal_sensitivity {Ω ι_u : Type*} [MeasurableSpace Ω] [Fintype ι_u]
    {μ : Measure Ω} {M_u : Matrix ι_u ι_u ℝ} (hMu_symm : M_u.IsSymm) {ΔS ΔS_tilde : Ω → ι_u → ℝ}
    (hInt_S : Integrable (fun x ↦ weightedNormSq M_u (ΔS x)) μ)
    (hInt_tilde : Integrable (fun x ↦ weightedNormSq M_u (ΔS_tilde x)) μ)
    (hInt_inner : Integrable (fun x ↦ weightedInner M_u (ΔS x) (ΔS_tilde x)) μ)
    (heq_sens : ∫ x, weightedNormSq M_u (ΔS x) ∂μ = ∫ x, weightedNormSq M_u (ΔS_tilde x) ∂μ) :
    ∫ x, weightedNormSq M_u (ΔS x - ΔS_tilde x) ∂μ =
      2 * ∫ x, (weightedNormSq M_u (ΔS_tilde x) - weightedInner M_u (ΔS x) (ΔS_tilde x)) ∂μ := by
  have hpt : (fun x ↦ weightedNormSq M_u (ΔS x - ΔS_tilde x)) =
      fun x ↦ (weightedNormSq M_u (ΔS x) + weightedNormSq M_u (ΔS_tilde x)) -
        2 * weightedInner M_u (ΔS x) (ΔS_tilde x) :=
    funext fun x ↦ gamma_sq_pointwise_expansion hMu_symm (ΔS x) (ΔS_tilde x)
  have hInt_sum : Integrable
      (fun x ↦ weightedNormSq M_u (ΔS x) + weightedNormSq M_u (ΔS_tilde x)) μ :=
    hInt_S.add hInt_tilde
  rw [hpt, integral_sub hInt_sum (hInt_inner.const_mul 2), integral_add hInt_S hInt_tilde,
    integral_const_mul, integral_sub hInt_tilde hInt_inner, heq_sens]; ring

/-- Optimization-variable variance hyperparameter initialization
`α_z = (γ² / ‖d₁‖_{M_u}²) / 𝔼_{ω_z}[Δz(ω_z)ᵀ M_z E_z⁻¹ M_z E_z⁻¹ M_z Δz(ω_z)]` calibrating the
expected squared prior discrepancy increment over rescaled perturbations `Δz(ω_z)` to `γ²`. -/
noncomputable def initAlphaZ {ι_u ι_z : Type*} [Fintype ι_u] [Fintype ι_z] [DecidableEq ι_z]
    (M_u : Matrix ι_u ι_u ℝ) (M_z E_z : Matrix ι_z ι_z ℝ)
    (z_tilde : ι_z → ℝ) (d₁ : ι_u → ℝ) (γ_sq : ℝ) : ℝ :=
  (γ_sq / weightedNormSq M_u d₁) /
    (∫ ω_z : EuclideanSpace ℝ ι_z,
      rescaledPerturbation M_z E_z z_tilde ω_z.ofLp ⬝ᵥ
        (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec (rescaledPerturbation M_z E_z z_tilde ω_z.ofLp)
      ∂(stdGaussian (EuclideanSpace ℝ ι_z)))

theorem initAlphaZ_def {ι_u ι_z : Type*} [Fintype ι_u] [Fintype ι_z] [DecidableEq ι_z]
    (M_u : Matrix ι_u ι_u ℝ) (M_z E_z : Matrix ι_z ι_z ℝ)
    (z_tilde : ι_z → ℝ) (d₁ : ι_u → ℝ) (γ_sq : ℝ) :
    initAlphaZ M_u M_z E_z z_tilde d₁ γ_sq = (γ_sq / weightedNormSq M_u d₁) /
      (∫ ω_z : EuclideanSpace ℝ ι_z, rescaledPerturbation M_z E_z z_tilde ω_z.ofLp ⬝ᵥ
        (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec (rescaledPerturbation M_z E_z z_tilde ω_z.ofLp)
        ∂(stdGaussian (EuclideanSpace ℝ ι_z))) := by rfl

/-- Spectral formula for `initAlphaZ` under an `M_z`-orthonormal generalized eigendecomposition
`E_z = M_z V Λ Vᵀ M_z` on a nonempty index type `ι_z`:
`α_z = (γ² / ‖d₁‖_{M_u}²) / (‖z̃‖_{M_z}² * 𝔼[(ω_zᵀ Λ⁻⁴ ω_z) / (ω_zᵀ Λ⁻² ω_z)])`. -/
theorem initAlphaZ_eq_spectralRatio {ι_u ι_z : Type*} [Fintype ι_u] [Fintype ι_z]
    [Nonempty ι_z] [DecidableEq ι_z] (M_u : Matrix ι_u ι_u ℝ) {M_z E_z V : Matrix ι_z ι_z ℝ}
    {lam : ι_z → ℝ} (hMz : M_z.PosDef) (hV_orth : Vᵀ * M_z * V = 1) (hlam : ∀ i, lam i ≠ 0)
    (hEz : E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z)
    (z_tilde : ι_z → ℝ) (d₁ : ι_u → ℝ) (γ_sq : ℝ) :
    initAlphaZ M_u M_z E_z z_tilde d₁ γ_sq = (γ_sq / weightedNormSq M_u d₁) /
      (weightedNormSq M_z z_tilde * ∫ ω_z : EuclideanSpace ℝ ι_z,
        (ω_z.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ω_z.ofLp) /
          (ω_z.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ω_z.ofLp)
        ∂(stdGaussian (EuclideanSpace ℝ ι_z))) := by
  rw [initAlphaZ_def, integral_rescaledPerturbation_quadForm hMz hV_orth hlam hEz z_tilde]

/-- Strict positivity of `initAlphaZ M_u M_z E_z z_tilde d₁ γ_sq` on a nonempty index type `ι_z`
when `M_u` and `M_z` are positive definite, `E_z` is symmetric and nonsingular, `z_tilde ≠ 0`,
`d₁ ≠ 0`, and `γ_sq > 0`. -/
theorem initAlphaZ_pos {ι_u ι_z : Type*} [Fintype ι_u] [Fintype ι_z] [Nonempty ι_z]
    [DecidableEq ι_z] {M_u : Matrix ι_u ι_u ℝ} (hMu : M_u.PosDef) {M_z E_z : Matrix ι_z ι_z ℝ}
    (hMz : M_z.PosDef) (hEz_symm : E_z.IsSymm) (hEz_unit : IsUnit E_z.det)
    {z_tilde : ι_z → ℝ} (hz_tilde : z_tilde ≠ 0) {d₁ : ι_u → ℝ} (hd₁ : d₁ ≠ 0)
    {γ_sq : ℝ} (hγ : 0 < γ_sq) :
    0 < initAlphaZ M_u M_z E_z z_tilde d₁ γ_sq := by
  rw [initAlphaZ_def]
  exact div_pos (div_pos hγ (weightedNormSq_pos hMu hd₁))
    (integral_rescaledPerturbation_quadForm_pos hMz hEz_symm hEz_unit hz_tilde)

/-- Exact nested-expectation calibration identity for `initAlphaU` and `initAlphaZ`: on nonempty
state and optimization index types with positive-definite `M_u` and `M_z`, symmetric nonsingular
`E_u` and `E_z`, `z_tilde ≠ 0`, `d₁ ≠ 0`, and `γ_sq ≥ 0`, setting `α_u = initAlphaU M_u E_u d₁`,
`α_z = initAlphaZ M_u M_z E_z z_tilde d₁ γ_sq`, and
`T_θ = priorFactor (ellipticFactor α_u E_u M_u) (ellipticFactor α_z E_z M_z) M_z z_tilde` yields
`𝔼_{ω_z}[𝔼_{ω_θ}[‖δ(z̃ + Δz(ω_z), T_θ ω_θ) - δ(z̃, T_θ ω_θ)‖_{M_u}²]] = γ_sq`. -/
theorem integral_nested_delta_diff_eq_gammaSq {ι_u ι_z : Type*}
    [Fintype ι_u] [Nonempty ι_u] [DecidableEq ι_u] [Fintype ι_z] [Nonempty ι_z] [DecidableEq ι_z]
    {M_u E_u : Matrix ι_u ι_u ℝ} (hMu : M_u.PosDef) (hEu_symm : E_u.IsSymm)
    (hEu_unit : IsUnit E_u.det) {M_z E_z : Matrix ι_z ι_z ℝ} (hMz : M_z.PosDef)
    (hEz_symm : E_z.IsSymm) (hEz_unit : IsUnit E_z.det) {z_tilde : ι_z → ℝ}
    (hz_tilde : z_tilde ≠ 0) {d₁ : ι_u → ℝ} (hd₁ : d₁ ≠ 0) {γ_sq : ℝ} (hγ : 0 ≤ γ_sq) :
    let α_u := initAlphaU M_u E_u d₁
    let α_z := initAlphaZ M_u M_z E_z z_tilde d₁ γ_sq
    let T_θ := priorFactor (ellipticFactor α_u E_u M_u) (ellipticFactor α_z E_z M_z) M_z z_tilde
    ∫ ω_z : EuclideanSpace ℝ ι_z,
      (∫ ω_θ : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)), weightedNormSq M_u
        (delta M_z (z_tilde + rescaledPerturbation M_z E_z z_tilde ω_z.ofLp) (T_θ.mulVec ω_θ.ofLp) -
          delta M_z z_tilde (T_θ.mulVec ω_θ.ofLp))
        ∂(stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)))))
      ∂(stdGaussian (EuclideanSpace ℝ ι_z)) = γ_sq := by
  intro α_u α_z T_θ
  set T_u := ellipticFactor α_u E_u M_u
  set T_z := ellipticFactor α_z E_z M_z
  have hMz_symm : M_z.IsSymm := hMz.isHermitian.isSymm
  have hd₁_pos : 0 < weightedNormSq M_u d₁ := weightedNormSq_pos hMu hd₁
  have hden_pos := integral_rescaledPerturbation_quadForm_pos hMz hEz_symm hEz_unit hz_tilde
  have htr_eq : weightedTrace M_u (T_u * T_uᵀ) = weightedNormSq M_u d₁ := by
    rw [← integral_delta_at_zTilde_weightedNormSq M_u T_u T_z hMz_symm z_tilde]
    exact integral_delta_at_zTilde_eq_dataNormSq hMu hEu_symm hEu_unit T_z hMz_symm z_tilde d₁
  have hTz : T_z * T_zᵀ = ellipticCov α_z E_z M_z :=
    ellipticFactor_mul_transpose (div_nonneg (div_nonneg hγ hd₁_pos.le) hden_pos.le)
      hEz_symm hMz.posSemidef
  have hinner (ω_z : EuclideanSpace ℝ ι_z) :
      let Δz := rescaledPerturbation M_z E_z z_tilde ω_z.ofLp
      (∫ ω_θ : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)),
        weightedNormSq M_u (delta M_z (z_tilde + Δz) (T_θ.mulVec ω_θ.ofLp) -
          delta M_z z_tilde (T_θ.mulVec ω_θ.ofLp))
        ∂(stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z))))) =
      (weightedNormSq M_u d₁ * α_z) * (Δz ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec Δz) := by
    intro Δz
    rw [integral_delta_diff_weightedNormSq M_u T_u T_z hMz_symm z_tilde, htr_eq, hTz,
      ellipticCov_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    simp only [mul_assoc]
  simp_rw [hinner]; rw [integral_const_mul]; dsimp only [α_z]; rw [initAlphaZ_def]
  field_simp [hd₁_pos.ne', hden_pos.ne']

/-- Joint non-degenerate sanity check on `ℝ² × ℝ²` (`ι_u = Fin 2`, `ι_z = Fin 2`) with distinct
generalized eigenvalues `lam = ![1, 2]` verifying spectral ratio `(0, 1)` bounds, strict
positivity of `initAlphaZ`, and exact nested-expectation calibration to `γ² = 3`. -/
theorem spectralHyperparams_fin2_witness :
    let M_u : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let E_u : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 5]
    let lam : Fin 2 → ℝ := ![1, 2]
    let E_z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal lam
    let z_tilde : Fin 2 → ℝ := ![1, 2]
    let d₁ : Fin 2 → ℝ := ![1, -1]
    let α_z := initAlphaZ M_u 1 E_z z_tilde d₁ 3
    let T_θ := priorFactor (ellipticFactor (initAlphaU M_u E_u d₁) E_u M_u)
      (ellipticFactor α_z E_z 1) 1 z_tilde
    (∫ ω_z : EuclideanSpace ℝ (Fin 2),
        (ω_z.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ω_z.ofLp) /
          (ω_z.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ω_z.ofLp)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 2)))) ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < α_z ∧
      ∫ ω_z : EuclideanSpace ℝ (Fin 2),
        (∫ ω_θ : EuclideanSpace ℝ (Fin 2 ⊕ (Fin 2 × Fin 2)), weightedNormSq M_u
          (delta 1 (z_tilde + rescaledPerturbation 1 E_z z_tilde ω_z.ofLp) (T_θ.mulVec ω_θ.ofLp) -
            delta 1 z_tilde (T_θ.mulVec ω_θ.ofLp))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 2 ⊕ (Fin 2 × Fin 2)))))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) = 3 := by
  intro M_u E_u lam E_z z_tilde d₁ α_z T_θ
  have hMu : M_u.PosDef := Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num)
  have hEu : E_u.PosDef := Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num)
  have hEz : E_z.PosDef := Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num [lam])
  have hz : z_tilde ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [z_tilde] at this
  have hd : d₁ ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [d₁] at this
  exact ⟨integral_spectralRatio_mem_Ioo (fun i ↦ by fin_cases i <;> norm_num [lam])
      ⟨1, by norm_num [lam]⟩,
    initAlphaZ_pos hMu Matrix.PosDef.one hEz.isHermitian.isSymm
      (Matrix.isUnit_iff_isUnit_det _ |>.1 hEz.isUnit) hz hd (by norm_num),
    integral_nested_delta_diff_eq_gammaSq hMu hEu.isHermitian.isSymm
      (Matrix.isUnit_iff_isUnit_det _ |>.1 hEu.isUnit) Matrix.PosDef.one hEz.isHermitian.isSymm
      (Matrix.isUnit_iff_isUnit_det _ |>.1 hEz.isUnit) hz hd (by norm_num)⟩

end GammaAndAlphaZ

end Papers.arxiv_2504_19812
