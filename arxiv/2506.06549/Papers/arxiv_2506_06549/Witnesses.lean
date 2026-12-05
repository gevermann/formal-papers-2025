module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Naima Tasnim, Lalitha
   Sankar, Oliver Kosut, "GeoClip: Geometry-Aware Clipping for Differentially Private SGD",
   arXiv:2506.06549 (v1), https://arxiv.org/abs/2506.06549. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06549.Algorithms
public import Papers.arxiv_2506_06549.Framework
public import Papers.arxiv_2506_06549.OptimalTransform
public import Papers.arxiv_2506_06549.ProductTrajectory
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Non-Vacuous Intended-Domain Witnesses for GeoClip

Concrete, non-degenerate intended-domain witnesses under standard Lean axioms verifying joint
hypothesis satisfiability and strict quantitative gaps across the main GeoClip theorems:

1. **Correlated 2D covariance and strict soft-whitening advantage ($d = 2, \gamma = 1$)**: a
   non-diagonal $2 \times 2$ positive-definite covariance matrix $\Sigma = U \Lambda U^\top$
   rotated by $45^\circ$ with eigenvalues $(4, 1)$ and off-diagonal entry $3 / 2$, achieving
   active trace-covariance constraint $1$, optimal noise-injection objective $9$, and a strict
   improvement $9 < 10$ over traditional whitening.
2. **2D pseudo-Huber empirical risk ($d = 2, N = 2$)**: smooth, $1$-Lipschitz-gradient,
   $1$-bounded-gradient pseudo-Huber losses centered at $(\pm 1, 0)$ with global minimizer at
   $0$, strictly positive stochastic gradient variance $\sigma_g^2 = 1 / 2 > 0$ at $0$ bounded
   uniformly by $1$, nontrivial initialization $\theta_0 = (1, 1)$ with step size $\eta = 1 / 3$,
   a full-covariance GeoClip trajectory preserving positive-definite covariances and uniform
   transform bounds, and an end-to-end probabilistic convergence witness over
   `GeoClipSampleSpace 2 2`.
3. **3D-to-2D streaming rank-2 PCA and low-rank GeoClip ($d = 3, k = 2$)**: an out-of-subspace
   gradient $z = (1, 2, 2)$ driving a full-rank-$3$ augmented factor projected strictly to an
   orthonormal rank-$2$ basis with positive antitone eigenvalues, together with a low-rank
   GeoClip trajectory maintaining right-invertibility $M_t M_t^{\mathrm{inv}} = I_2$ and a
   symmetric idempotent rank-$2$ back-projector $M_t^{\mathrm{inv}} M_t$ of trace $2$.
4. **Anisotropic optimal-transform convergence ($d = 2, N = 4, T = 3$)**: four linearly tilted
   2D pseudo-Huber losses with shifts $(\pm 2, 0), (0, \pm 1)$ whose empirical gradient covariance
   equals $\mathrm{diag}(2, 1/2)$ everywhere (strictly positive definite and anisotropic),
   instantiating `thm_convergence_with_optimalTransform` over `GeoClipSampleSpace 2 4`.
5. **Mini-batch Gaussian covariance scaling ($d = 2, B = 2$)**: two i.i.d. standard Gaussian
   noise coordinates on `GeoClipSampleSpace 2 2` instantiating `covMatrix_batchAverage` with
   batch-average covariance $\frac{1}{2} I_2$.

## Main declarations

- `Papers.arxiv_2506_06549.rot45Mat`,
  `Papers.arxiv_2506_06549.corrEigenvalues`,
  `Papers.arxiv_2506_06549.corrCov2D`,
  `Papers.arxiv_2506_06549.corrCov2D_offDiag_ne_zero`,
  `Papers.arxiv_2506_06549.rot45Mat_mem_orthogonalGroup`,
  `Papers.arxiv_2506_06549.isSortedEigenDecomp_corrCov2D`,
  `Papers.arxiv_2506_06549.posDef_corrCov2D`, and
  `Papers.arxiv_2506_06549.witness_optimalTransform_corrCov2D`: correlated 2D positive-definite
  covariance witness and strict soft-whitening optimality gap.
- `Papers.arxiv_2506_06549.huberCenter`,
  `Papers.arxiv_2506_06549.pseudoHuberLoss`,
  `Papers.arxiv_2506_06549.pseudoHuberGrad`,
  `Papers.arxiv_2506_06549.pseudoHuberInit`,
  `Papers.arxiv_2506_06549.hasFDerivAt_pseudoHuberLoss`,
  `Papers.arxiv_2506_06549.measurable_pseudoHuberGrad`,
  `Papers.arxiv_2506_06549.norm_pseudoHuberGrad_le_one`,
  `Papers.arxiv_2506_06549.hasLipschitzGrad_pseudoHuberLoss`,
  `Papers.arxiv_2506_06549.hasLipschitzGrad_pseudoHuber_empirical`,
  `Papers.arxiv_2506_06549.isMinOn_pseudoHuber_empirical_zero`,
  `Papers.arxiv_2506_06549.pseudoHuber_grad_var_zero`,
  `Papers.arxiv_2506_06549.pseudoHuber_nontrivial_init`,
  `Papers.arxiv_2506_06549.witness_geoClipFullRun_pseudoHuber`, and
  `Papers.arxiv_2506_06549.witness_thm_convergence_geoClipFullRun`: 2D pseudo-Huber empirical
  risk, smoothness, variance, initialization, deterministic trajectory, and end-to-end
  product-space convergence witnesses.
- `Papers.arxiv_2506_06549.pcaInitEigenvalues`,
  `Papers.arxiv_2506_06549.pcaNonSubspaceGrad`, and
  `Papers.arxiv_2506_06549.witness_streamingRank2PCA`: 3D-to-2D streaming rank-2 PCA and
  low-rank GeoClip trajectory witness.
- `Papers.arxiv_2506_06549.optShift`, `Papers.arxiv_2506_06549.optHuberLoss`,
  `Papers.arxiv_2506_06549.optHuberGrad`, `Papers.arxiv_2506_06549.optCovEigenvalues`,
  `Papers.arxiv_2506_06549.hasFDerivAt_optHuberLoss`,
  `Papers.arxiv_2506_06549.measurable_optHuberGrad`,
  `Papers.arxiv_2506_06549.norm_optHuberGrad_le_three`,
  `Papers.arxiv_2506_06549.empiricalLoss_optHuberLoss`,
  `Papers.arxiv_2506_06549.empiricalGrad_optHuberGrad`,
  `Papers.arxiv_2506_06549.hasLipschitzGrad_optHuber_empirical`,
  `Papers.arxiv_2506_06549.isMinOn_optHuber_empirical_zero`,
  `Papers.arxiv_2506_06549.optHuber_grad_var`,
  `Papers.arxiv_2506_06549.empiricalCov_optHuberGrad`,
  `Papers.arxiv_2506_06549.witness_thm_convergence_with_optimalTransform`, and
  `Papers.arxiv_2506_06549.witness_covMatrix_batchAverage`: anisotropic optimal-transform
  convergence (`GeoClipSampleSpace 2 4`) and mini-batch covariance scaling witnesses.

## Source correspondence

- `neurips_2025.tex`:
  - Section 2: empirical risk Eq. (1), optimization problem Eq. (10),
    Theorem 2 (`\label{thm:optimal-solution-gen}`, Eq. (11)), and Remark 2 (soft whitening vs.
    traditional whitening, Eqs. (12)–(13)).
  - Section 3 (`\label{alg:geoclip}`, Eqs. (14)–(19)): full-covariance
    GeoClip, mini-batch covariance scaling, and streaming rank-$k$ PCA update.
  - Section 4: smoothness, bounded gradient, bounded stochastic
    gradient variance, step-size assumptions, and optimal-transform specialization.
  - Appendix C (`\label{alg:geoclip-pca-full}`, Eqs. (49)–(51)): low-rank PCA GeoClip algorithm.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2506_06549

/-! ### 1. Correlated 2D Positive-Definite Covariance & Strict Soft-Whitening Advantage -/

/-- Orthogonal $45^\circ$ rotation matrix
`rot45Mat = (√2)⁻¹ • [[1, -1], [1, 1]] : Matrix (Fin 2) (Fin 2) ℝ`. -/
noncomputable def rot45Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    (Real.sqrt 2)⁻¹ * (if i = 0 ∧ j = 1 then -1 else 1)

theorem rot45Mat_def :
    rot45Mat = Matrix.of fun i j : Fin 2 ↦
      (Real.sqrt 2)⁻¹ * (if i = 0 ∧ j = 1 then -1 else 1) :=
  rfl

@[simp, grind =]
theorem rot45Mat_apply (i j : Fin 2) :
    rot45Mat i j = (Real.sqrt 2)⁻¹ * (if i = 0 ∧ j = 1 then -1 else 1) :=
  rfl

/-- Anisotropic eigenvalue spectrum `(4, 1)` for the 2D covariance witness. -/
def corrEigenvalues : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 1

theorem corrEigenvalues_def :
    corrEigenvalues = fun i : Fin 2 ↦ if i = 0 then 4 else 1 :=
  rfl

@[simp, grind =]
theorem corrEigenvalues_apply (i : Fin 2) :
    corrEigenvalues i = if i = 0 then 4 else 1 :=
  rfl

/-- Correlated $2 \times 2$ covariance matrix `Σ = rot45Mat * diag(4, 1) * rot45Matᵀ`, equal to
`[[5/2, 3/2], [3/2, 5/2]]`. -/
noncomputable def corrCov2D : Matrix (Fin 2) (Fin 2) ℝ :=
  rot45Mat * Matrix.diagonal corrEigenvalues * rot45Matᵀ

theorem corrCov2D_def :
    corrCov2D = rot45Mat * Matrix.diagonal corrEigenvalues * rot45Matᵀ :=
  rfl

private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The off-diagonal covariance entry `corrCov2D 0 1` equals `3 / 2`. -/
theorem corrCov2D_offDiag_eq : corrCov2D 0 1 = 3 / 2 := by
  rw [corrCov2D_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, rot45Mat_apply, corrEigenvalues_apply]
  linarith [inv_sqrt_two_mul_self]

/-- The 2D covariance witness `corrCov2D` has strictly nonzero off-diagonal correlation
`corrCov2D 0 1 ≠ 0`. -/
theorem corrCov2D_offDiag_ne_zero : corrCov2D 0 1 ≠ 0 := by
  rw [corrCov2D_offDiag_eq]
  norm_num

/-- The $45^\circ$ rotation matrix `rot45Mat` lies in the orthogonal group `O(2)`. -/
theorem rot45Mat_mem_orthogonalGroup : rot45Mat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, rot45Mat_apply] <;>
    linarith [inv_sqrt_two_mul_self]

/-- `corrCov2D = rot45Mat * diag(4, 1) * rot45Matᵀ` is a sorted orthogonal eigendecomposition. -/
theorem isSortedEigenDecomp_corrCov2D :
    Matrix.IsSortedEigenDecomp corrCov2D corrEigenvalues rot45Mat := by
  refine ⟨rot45Mat_mem_orthogonalGroup, fun i j hij ↦ ?_, rfl⟩
  fin_cases i <;> fin_cases j <;> simp_all [corrEigenvalues_apply]

/-- The correlated 2D covariance witness `corrCov2D` is positive definite. -/
theorem posDef_corrCov2D : corrCov2D.PosDef := by
  have hUtU : rot45Matᵀ * rot45Mat = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp rot45Mat_mem_orthogonalGroup
  have hu : IsUnit rot45Mat := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : rot45Mat.det * rot45Mat.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hUtU
    exact IsUnit.of_mul_eq_one rot45Mat.det hdet
  have hdiag : (Matrix.diagonal corrEigenvalues).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [corrEigenvalues_apply]
  have hform : corrCov2D = rot45Mat * Matrix.diagonal corrEigenvalues * star rot45Mat := by
    rw [corrCov2D_def, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hform]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hdiag

private lemma sum_sqrt_corrEigenvalues :
    ∑ i : Fin 2, Real.sqrt (corrEigenvalues i) = 3 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Fin.sum_univ_two]
  simp [corrEigenvalues_apply, h4]
  norm_num

private lemma sum_corrEigenvalues :
    ∑ i : Fin 2, corrEigenvalues i = 5 := by
  rw [Fin.sum_univ_two]
  simp [corrEigenvalues_apply]
  norm_num

/-- Non-vacuous 2D correlated-covariance witness (`d = 2, γ = 1`) applying
`thm_optimal_solution_gen` and `optimalTransform_of_isSortedEigenDecomp`: `M*` is invertible,
saturates `Tr(M*ᵀ M* Σ) = 1`, achieves noise-injection objective `Tr((M*ᵀ M*)⁻¹) = 9`, beats all
invertible feasible transforms, yields anisotropic soft-whitened covariance `diag(2/3, 1/3)`, and
strictly improves upon traditional whitening (`9 < 10`). -/
theorem witness_optimalTransform_corrCov2D :
    IsUnit (optimalTransform 1 corrEigenvalues rot45Mat) ∧
    ((optimalTransform 1 corrEigenvalues rot45Mat)ᵀ *
      optimalTransform 1 corrEigenvalues rot45Mat * corrCov2D).trace = 1 ∧
    (((optimalTransform 1 corrEigenvalues rot45Mat)ᵀ *
      optimalTransform 1 corrEigenvalues rot45Mat)⁻¹).trace = 9 ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℝ, IsUnit M → (Mᵀ * M * corrCov2D).trace ≤ 1 →
      9 ≤ ((Mᵀ * M)⁻¹).trace) ∧
    optimalTransform 1 corrEigenvalues rot45Mat * corrCov2D *
      (optimalTransform 1 corrEigenvalues rot45Mat)ᵀ =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 / 3 : ℝ) else 1 / 3) ∧
    (((whiteningTransform 1 corrEigenvalues rot45Mat)ᵀ *
      whiteningTransform 1 corrEigenvalues rot45Mat)⁻¹).trace = 10 ∧
    (((optimalTransform 1 corrEigenvalues rot45Mat)ᵀ *
      optimalTransform 1 corrEigenvalues rot45Mat)⁻¹).trace <
      (((whiteningTransform 1 corrEigenvalues rot45Mat)ᵀ *
        whiteningTransform 1 corrEigenvalues rot45Mat)⁻¹).trace := by
  obtain ⟨hu, hcon, hobj, hmin⟩ :=
    thm_optimal_solution_gen posDef_corrCov2D rot45Mat_mem_orthogonalGroup rfl zero_lt_one
  obtain ⟨_, _, _, _, hcov⟩ :=
    optimalTransform_of_isSortedEigenDecomp posDef_corrCov2D isSortedEigenDecomp_corrCov2D
      zero_lt_one
  have hlam_pos : ∀ i : Fin 2, 0 < corrEigenvalues i := fun i ↦ by
    fin_cases i <;> norm_num [corrEigenvalues_apply]
  have hobj_val :
      (((optimalTransform 1 corrEigenvalues rot45Mat)ᵀ *
        optimalTransform 1 corrEigenvalues rot45Mat)⁻¹).trace = 9 := by
    rw [hobj, sum_sqrt_corrEigenvalues]
    norm_num
  have hw_obj :
      (((whiteningTransform 1 corrEigenvalues rot45Mat)ᵀ *
        whiteningTransform 1 corrEigenvalues rot45Mat)⁻¹).trace = 10 := by
    rw [whiteningTransform_objective_eq rot45Mat_mem_orthogonalGroup hlam_pos zero_lt_one,
      sum_corrEigenvalues]
    norm_num
  have hlt_raw := softWhitening_lt_whitening_of_ne hlam_pos zero_lt_one
    ⟨0, 1, by norm_num [corrEigenvalues_apply]⟩
  have hlt :
      (((optimalTransform 1 corrEigenvalues rot45Mat)ᵀ *
        optimalTransform 1 corrEigenvalues rot45Mat)⁻¹).trace <
        (((whiteningTransform 1 corrEigenvalues rot45Mat)ᵀ *
          whiteningTransform 1 corrEigenvalues rot45Mat)⁻¹).trace := by
    rw [hobj, whiteningTransform_objective_eq rot45Mat_mem_orthogonalGroup hlam_pos zero_lt_one]
    exact hlt_raw
  have hcov_diag :
      optimalTransform 1 corrEigenvalues rot45Mat * corrCov2D *
        (optimalTransform 1 corrEigenvalues rot45Mat)ᵀ =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 / 3 : ℝ) else 1 / 3) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hcov, sum_sqrt_corrEigenvalues, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [corrEigenvalues_apply, h4]
  refine ⟨hu, hcon, hobj_val, fun M hM hfeas ↦ ?_, hcov_diag, hw_obj, hlt⟩
  linarith [hmin M hM hfeas]

/-! ### 2. 2D Pseudo-Huber Empirical Risk Witness (`d = 2, N = 2`) -/

/-- Two opposing data centers `c₀ = (1, 0)` and `c₁ = (-1, 0)` in `ℝ²`. -/
def huberCenter (k : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (if k = 0 then (1 : ℝ) else -1) else 0)

theorem huberCenter_def (k : Fin 2) :
    huberCenter k =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (if k = 0 then (1 : ℝ) else -1) else 0) :=
  rfl

@[simp, grind =]
theorem huberCenter_apply (k i : Fin 2) :
    huberCenter k i = if i = 0 then (if k = 0 then (1 : ℝ) else -1) else 0 :=
  rfl

/-- Per-sample 2D pseudo-Huber loss `f_k(θ) = √(1 + ‖θ - c_k‖²)`. -/
noncomputable def pseudoHuberLoss (k : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (1 + ‖θ - huberCenter k‖ ^ 2)

theorem pseudoHuberLoss_def (k : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    pseudoHuberLoss k θ = Real.sqrt (1 + ‖θ - huberCenter k‖ ^ 2) :=
  rfl

@[simp, grind =]
theorem pseudoHuberLoss_apply (k : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    pseudoHuberLoss k θ = Real.sqrt (1 + ‖θ - huberCenter k‖ ^ 2) :=
  rfl

/-- Per-sample 2D pseudo-Huber gradient `∇f_k(θ) = (√(1 + ‖θ - c_k‖²))⁻¹ • (θ - c_k)`. -/
noncomputable def pseudoHuberGrad (k : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (1 + ‖θ - huberCenter k‖ ^ 2))⁻¹ • (θ - huberCenter k)

theorem pseudoHuberGrad_def (k : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    pseudoHuberGrad k θ =
      (Real.sqrt (1 + ‖θ - huberCenter k‖ ^ 2))⁻¹ • (θ - huberCenter k) :=
  rfl

@[simp, grind =]
theorem pseudoHuberGrad_apply (k : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    pseudoHuberGrad k θ =
      (Real.sqrt (1 + ‖θ - huberCenter k‖ ^ 2))⁻¹ • (θ - huberCenter k) :=
  rfl

/-- Non-stationary initial parameter vector `θ₀ = (1, 1)` in `ℝ²`. -/
def pseudoHuberInit : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))

theorem pseudoHuberInit_def :
    pseudoHuberInit = WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) :=
  rfl

@[simp, grind =]
theorem pseudoHuberInit_apply (i : Fin 2) :
    pseudoHuberInit i = 1 :=
  rfl

private lemma norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Fréchet differentiability of each per-sample pseudo-Huber loss `pseudoHuberLoss k`. -/
theorem hasFDerivAt_pseudoHuberLoss (k : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (pseudoHuberLoss k) (innerSL ℝ (pseudoHuberGrad k θ)) θ := by
  have hsub : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ θ' - huberCenter k)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) θ :=
    (hasFDerivAt_id θ).sub_const (huberCenter k)
  have hsq : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖θ' - huberCenter k‖ ^ 2)
      (2 • (innerSL ℝ (θ - huberCenter k)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) θ :=
    hsub.norm_sq.const_add (1 : ℝ)
  have hpos : 1 + ‖θ - huberCenter k‖ ^ 2 ≠ 0 := by positivity
  have hsqrt := hsq.sqrt hpos
  have hlin : (1 / (2 * Real.sqrt (1 + ‖θ - huberCenter k‖ ^ 2))) •
      (2 • (innerSL ℝ (θ - huberCenter k)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) =
      innerSL ℝ (pseudoHuberGrad k θ) := by
    ext y
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, pseudoHuberGrad_apply,
      real_inner_smul_left, smul_eq_mul]
    ring
  rw [hlin] at hsqrt
  exact hsqrt

/-- Borel measurability of each per-sample pseudo-Huber gradient `pseudoHuberGrad k`. -/
theorem measurable_pseudoHuberGrad : ∀ k : Fin 2, Measurable (pseudoHuberGrad k) := fun _ ↦
  (((Real.continuous_sqrt.comp (continuous_const.add
    ((continuous_id.sub continuous_const).norm.pow 2))).inv₀ fun _ ↦
      ne_of_gt (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))).smul
    (continuous_id.sub continuous_const)).measurable

/-- Uniform per-sample gradient norm bound `‖∇f_k(θ)‖ ≤ 1` (`G = 1`). -/
theorem norm_pseudoHuberGrad_le_one (k : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    ‖pseudoHuberGrad k θ‖ ≤ 1 := by
  set v := θ - huberCenter k
  have hpos : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := by positivity
  rw [pseudoHuberGrad_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_le_one₀ hpos]
  calc ‖v‖
    _ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
    _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)

/-- Each per-sample pseudo-Huber loss `f_k` is `1`-smooth (`L = 1`) via the unit-sphere radial
projection inequality in `ℝ² × ℝ`. -/
theorem hasLipschitzGrad_pseudoHuberLoss (k : Fin 2) :
    TauCeti.HasLipschitzGrad 1 (pseudoHuberLoss k) (pseudoHuberGrad k) := by
  refine ⟨zero_le_one, hasFDerivAt_pseudoHuberLoss k, fun x y ↦ ?_⟩
  rw [one_mul]
  set u := x - huberCenter k
  set v := y - huberCenter k
  have huv : u - v = x - y := sub_sub_sub_cancel_right x y (huberCenter k)
  rw [← huv, pseudoHuberGrad_apply, pseudoHuberGrad_apply]
  change ‖(Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ • u - (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • v‖ ≤ ‖u - v‖
  set a := Real.sqrt (1 + ‖u‖ ^ 2)
  set b := Real.sqrt (1 + ‖v‖ ^ 2)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have ha_sq : a ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  have ha1 : 1 ≤ a := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖u‖])
  have hb1 : 1 ≤ b := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v‖])
  have hab1 : 1 ≤ a * b := by nlinarith
  have hcs : ⟪u, v⟫ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have hab_ge : 1 + ‖u‖ * ‖v‖ ≤ a * b := by
    have hsq : (1 + ‖u‖ * ‖v‖) ^ 2 ≤ (a * b) ^ 2 := by
      rw [mul_pow, ha_sq, hb_sq]
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    nlinarith [norm_nonneg u, norm_nonneg v]
  have hnorm_diff :
      ‖a⁻¹ • u - b⁻¹ • v‖ ^ 2 =
        a⁻¹ ^ 2 * ‖u‖ ^ 2 - 2 * a⁻¹ * b⁻¹ * ⟪u, v⟫ + b⁻¹ ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hident :
      (a * b) * (‖a⁻¹ • u - b⁻¹ • v‖ ^ 2 + (a⁻¹ - b⁻¹) ^ 2) =
        2 * a * b - 2 * ⟪u, v⟫ - 2 := by
    rw [hnorm_diff]
    have hu_sq : ‖u‖ ^ 2 = a ^ 2 - 1 := by linarith
    have hv_sq : ‖v‖ ^ 2 = b ^ 2 - 1 := by linarith
    rw [hu_sq, hv_sq]
    field_simp [ha_pos.ne', hb_pos.ne']
    ring
  have hstep1 : (a * b) * ‖a⁻¹ • u - b⁻¹ • v‖ ^ 2 ≤ 2 * a * b - 2 * ⟪u, v⟫ - 2 := by
    nlinarith [sq_nonneg (a⁻¹ - b⁻¹), mul_pos ha_pos hb_pos]
  have hstep2 : 2 * a * b - 2 * ⟪u, v⟫ - 2 ≤ (a * b) * (2 * a * b - 2 * ⟪u, v⟫ - 2) := by
    nlinarith
  have hstep3 : 2 * a * b - 2 * ⟪u, v⟫ - 2 ≤ ‖u - v‖ ^ 2 := by
    rw [norm_sub_sq_real]
    nlinarith [sq_nonneg (a - b)]
  have hsq_le : ‖a⁻¹ • u - b⁻¹ • v‖ ^ 2 ≤ ‖u - v‖ ^ 2 :=
    le_of_mul_le_mul_left (hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hstep3
      (mul_pos ha_pos hb_pos).le))) (mul_pos ha_pos hb_pos)
  nlinarith [norm_nonneg (a⁻¹ • u - b⁻¹ • v), norm_nonneg (u - v)]

/-- The 2D pseudo-Huber empirical risk `empiricalLoss pseudoHuberLoss` is `1`-smooth (`L = 1`). -/
theorem hasLipschitzGrad_pseudoHuber_empirical :
    TauCeti.HasLipschitzGrad 1 (empiricalLoss pseudoHuberLoss) (empiricalGrad pseudoHuberGrad) :=
  hasLipschitzGrad_empiricalLoss hasLipschitzGrad_pseudoHuberLoss

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` is the global minimizer of
`empiricalLoss pseudoHuberLoss`, with minimum value `√2`. -/
theorem isMinOn_pseudoHuber_empirical_zero :
    IsMinOn (empiricalLoss pseudoHuberLoss) Set.univ 0 := by
  intro θ _
  rw [Set.mem_ofPred_eq]
  have h0_norm0 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - huberCenter 0‖ ^ 2 = 1 := by
    rw [norm_sq_fin_two]
    simp [huberCenter_apply]
  have h0_norm1 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - huberCenter 1‖ ^ 2 = 1 := by
    rw [norm_sq_fin_two]
    simp [huberCenter_apply]
  have hval0 : empiricalLoss pseudoHuberLoss 0 = Real.sqrt 2 := by
    rw [empiricalLoss_apply, Fin.sum_univ_two, pseudoHuberLoss_apply, pseudoHuberLoss_apply,
      h0_norm0, h0_norm1]
    norm_num
    ring
  rw [hval0, empiricalLoss_apply, Fin.sum_univ_two, pseudoHuberLoss_apply, pseudoHuberLoss_apply]
  have hn0 : ‖θ - huberCenter 0‖ ^ 2 = (θ 0 - 1) ^ 2 + θ 1 ^ 2 := by
    rw [norm_sq_fin_two]
    simp [huberCenter_apply]
  have hn1 : ‖θ - huberCenter 1‖ ^ 2 = (θ 0 + 1) ^ 2 + θ 1 ^ 2 := by
    rw [norm_sq_fin_two]
    simp [huberCenter_apply]
  rw [hn0, hn1]
  set r₀ := Real.sqrt (1 + ((θ 0 - 1) ^ 2 + θ 1 ^ 2))
  set r₁ := Real.sqrt (1 + ((θ 0 + 1) ^ 2 + θ 1 ^ 2))
  have hr₀_nn : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₀_sq : r₀ ^ 2 = 1 + ((θ 0 - 1) ^ 2 + θ 1 ^ 2) := Real.sq_sqrt (by positivity)
  have hr₁_sq : r₁ ^ 2 = 1 + ((θ 0 + 1) ^ 2 + θ 1 ^ 2) := Real.sq_sqrt (by positivity)
  have hprod_sq : (2 - θ 0 ^ 2 - θ 1 ^ 2) ^ 2 ≤ (r₀ * r₁) ^ 2 := by
    rw [mul_pow, hr₀_sq, hr₁_sq]
    nlinarith [sq_nonneg (θ 0), sq_nonneg (θ 1)]
  have hprod : 2 - θ 0 ^ 2 - θ 1 ^ 2 ≤ r₀ * r₁ :=
    le_of_sq_le_sq hprod_sq (mul_nonneg hr₀_nn hr₁_nn)
  have hsum_sq : (2 * Real.sqrt 2) ^ 2 ≤ (r₀ + r₁) ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsum : 2 * Real.sqrt 2 ≤ r₀ + r₁ :=
    le_of_sq_le_sq hsum_sq (add_nonneg hr₀_nn hr₁_nn)
  linarith

/-- At the global minimizer `θ = 0`, the stochastic gradient variance equals `1 / 2 > 0`
(strictly positive mini-batch gradient disagreement), while across all `θ` the variance is
bounded above by `1`. -/
theorem pseudoHuber_grad_var_zero :
    (2 : ℝ)⁻¹ * ∑ k : Fin 2,
      ‖pseudoHuberGrad k 0 - empiricalGrad pseudoHuberGrad 0‖ ^ 2 = 1 / 2 ∧
    0 < (2 : ℝ)⁻¹ * ∑ k : Fin 2,
      ‖pseudoHuberGrad k 0 - empiricalGrad pseudoHuberGrad 0‖ ^ 2 ∧
    ∀ θ : EuclideanSpace ℝ (Fin 2),
      (2 : ℝ)⁻¹ * ∑ k : Fin 2,
        ‖pseudoHuberGrad k θ - empiricalGrad pseudoHuberGrad θ‖ ^ 2 ≤ 1 := by
  have h0_norm0 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - huberCenter 0‖ ^ 2 = 1 := by
    rw [norm_sq_fin_two]; simp [huberCenter_apply]
  have h0_norm1 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - huberCenter 1‖ ^ 2 = 1 := by
    rw [norm_sq_fin_two]; simp [huberCenter_apply]
  have hgrad_emp0 : empiricalGrad pseudoHuberGrad 0 = 0 := by
    ext i
    rw [empiricalGrad_apply, Fin.sum_univ_two, pseudoHuberGrad_apply, pseudoHuberGrad_apply,
      h0_norm0, h0_norm1]
    fin_cases i <;> simp [huberCenter_apply]
  have hdiff0 : ‖pseudoHuberGrad 0 0 - empiricalGrad pseudoHuberGrad 0‖ ^ 2 = 1 / 2 := by
    rw [hgrad_emp0, sub_zero, pseudoHuberGrad_apply, h0_norm0, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num)]
    have hn : ‖(0 : EuclideanSpace ℝ (Fin 2)) - huberCenter 0‖ ^ 2 = 1 := h0_norm0
    rw [hn]
    norm_num
  have hdiff1 : ‖pseudoHuberGrad 1 0 - empiricalGrad pseudoHuberGrad 0‖ ^ 2 = 1 / 2 := by
    rw [hgrad_emp0, sub_zero, pseudoHuberGrad_apply, h0_norm1, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num)]
    have hn : ‖(0 : EuclideanSpace ℝ (Fin 2)) - huberCenter 1‖ ^ 2 = 1 := h0_norm1
    rw [hn]
    norm_num
  have heq :
      (2 : ℝ)⁻¹ * ∑ k : Fin 2,
        ‖pseudoHuberGrad k 0 - empiricalGrad pseudoHuberGrad 0‖ ^ 2 = 1 / 2 := by
    rw [Fin.sum_univ_two, hdiff0, hdiff1]
    norm_num
  refine ⟨heq, by linarith, fun θ ↦ ?_⟩
  have hmeas := integral_uniformFinMeasure_grad_sub_sq (by omega : 1 ≤ 2) pseudoHuberGrad θ
  have hle := integral_uniformFinMeasure_grad_sub_sq_le (by omega : 1 ≤ 2)
    (fun k ↦ norm_pseudoHuberGrad_le_one k θ)
  linarith

/-- At `θ₀ = (1, 1)` with step size `η = 1 / 3`, the empirical risk is strictly above its
minimum, the empirical gradient is strictly nonzero, and `η` satisfies `0 < η`, `3 L η < 2`,
and `η < 2 / (3 L)` for `L = 1`. -/
theorem pseudoHuber_nontrivial_init :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := pseudoHuberInit
    let η : ℝ := 1 / 3
    empiricalLoss pseudoHuberLoss 0 < empiricalLoss pseudoHuberLoss θ₀ ∧
    0 < ‖empiricalGrad pseudoHuberGrad θ₀‖ ∧
    0 < η ∧ 3 * 1 * η < 2 ∧ η < 2 / (3 * 1) := by
  dsimp only
  have h0_norm0 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - huberCenter 0‖ ^ 2 = 1 := by
    rw [norm_sq_fin_two]; simp [huberCenter_apply]
  have h0_norm1 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - huberCenter 1‖ ^ 2 = 1 := by
    rw [norm_sq_fin_two]; simp [huberCenter_apply]
  have hi_norm0 : ‖pseudoHuberInit - huberCenter 0‖ ^ 2 = 1 := by
    rw [norm_sq_fin_two]; simp [pseudoHuberInit_apply, huberCenter_apply]
  have hi_norm1 : ‖pseudoHuberInit - huberCenter 1‖ ^ 2 = 5 := by
    rw [norm_sq_fin_two]; simp [pseudoHuberInit_apply, huberCenter_apply]; norm_num
  have hloss_lt :
      empiricalLoss pseudoHuberLoss 0 < empiricalLoss pseudoHuberLoss pseudoHuberInit := by
    rw [empiricalLoss_apply, empiricalLoss_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      pseudoHuberLoss_apply, pseudoHuberLoss_apply, pseudoHuberLoss_apply, pseudoHuberLoss_apply,
      h0_norm0, h0_norm1, hi_norm0, hi_norm1]
    have hlt : Real.sqrt 2 < Real.sqrt 6 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    norm_num at hlt ⊢
  have hgrad_pos : 0 < ‖empiricalGrad pseudoHuberGrad pseudoHuberInit‖ := by
    rw [norm_pos_iff]
    intro hzero
    have hy := congrFun (congrArg WithLp.ofLp hzero) 1
    change (empiricalGrad pseudoHuberGrad pseudoHuberInit) 1 = 0 at hy
    rw [empiricalGrad_apply, Fin.sum_univ_two, pseudoHuberGrad_apply, pseudoHuberGrad_apply,
      hi_norm0, hi_norm1] at hy
    simp [pseudoHuberInit_apply, huberCenter_apply] at hy
    have hpos1 : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have hpos2 : (0 : ℝ) < (Real.sqrt 6)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    linarith
  exact ⟨hloss_lt, hgrad_pos, by norm_num, by norm_num, by norm_num⟩

/-- Full-covariance GeoClip trajectory witness on the 2D pseudo-Huber empirical risk problem
(`d = 2, N = 2, η = 1/3, h₁ = 1/10, h₂ = 10, β₁ = 9/10, β₂ = 9/10, γ = 1`), verifying
positive-definite running covariances `S_t`, mutual invertibility `M_t * M_inv_t = 1`, and
uniform running-mean bound `‖a_t‖ ≤ 1` for all `t`. -/
theorem witness_geoClipFullRun_pseudoHuber :
    let idx : ℕ → Fin 2 := fun t ↦ ⟨t % 2, Nat.mod_lt t (by omega)⟩
    let noise : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    ∀ t : ℕ,
      let st := geoClipFullRun pseudoHuberGrad (1 / 3) (1 / 10) 10 (9 / 10) (9 / 10) 1
        pseudoHuberInit idx noise t
      st.S.PosDef ∧
      st.M * st.M_inv = 1 ∧
      st.M_inv * st.M = 1 ∧
      IsUnit st.M ∧
      ‖st.a‖ ≤ 1 := by
  dsimp only
  intro t
  let idx : ℕ → Fin 2 := fun s ↦ ⟨s % 2, Nat.mod_lt s (by omega)⟩
  let noise : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  exact ⟨geoClipFullRun_posDef_S pseudoHuberGrad (1 / 3) (1 / 10) 10 (9 / 10) (9 / 10) 1
      pseudoHuberInit idx noise (by norm_num) (by norm_num) t,
    geoClipFullRun_mul_inv pseudoHuberGrad (1 / 3) (1 / 10) 10 (9 / 10) (9 / 10) 1
      pseudoHuberInit idx noise (by norm_num) (by norm_num) zero_lt_one t,
    geoClipFullRun_inv_mul pseudoHuberGrad (1 / 3) (1 / 10) 10 (9 / 10) (9 / 10) 1
      pseudoHuberInit idx noise (by norm_num) (by norm_num) zero_lt_one t,
    geoClipFullRun_isUnit_M pseudoHuberGrad (1 / 3) (1 / 10) 10 (9 / 10) (9 / 10) 1
      pseudoHuberInit idx noise (by norm_num) (by norm_num) zero_lt_one t,
    geoClipFullRun_norm_a_le_of_noise_zero pseudoHuberGrad (1 / 3) (1 / 10) 10 (9 / 10) (9 / 10) 1
      pseudoHuberInit idx noise 1 (by norm_num) (by norm_num) zero_lt_one (by norm_num)
      (by norm_num) zero_le_one norm_pseudoHuberGrad_le_one fun _ _ ↦ rfl⟩

/-- Non-vacuous end-to-end witness for `thm_convergence_geoClipFullRun` (`Theorem 1` instantiated
on `Algorithm 1` `geoClipFullRun`) on the 2D pseudo-Huber empirical risk problem (`d = 2, N = 2,
T = 3, σ = 1, η = 1/3, h₁ = 1/10, h₂ = 10, β₁ = 9/10, β₂ = 9/10, γ = 1`) over the canonical
infinite-product probability space `GeoClipSampleSpace 2 2`. -/
theorem witness_thm_convergence_geoClipFullRun :
    let P := geoClipProductMeasure 2 2 NeZero.one_le 1
    let ℱ := geoClipFiltration 2 2
    let st := fun t (ω : GeoClipSampleSpace 2 2) ↦
      geoClipFullRun pseudoHuberGrad (1 / 3) (1 / 10) 10 (9 / 10) (9 / 10) 1
        pseudoHuberInit (fun s ↦ sampleIdx s ω) (fun s ↦ sampleNoise s ω) t
    (3 : ℝ)⁻¹ * ∑ t ∈ Finset.range 3, ∫ ω, ‖empiricalGrad pseudoHuberGrad (st t ω).θ‖ ^ 2 ∂P ≤
      (empiricalLoss pseudoHuberLoss pseudoHuberInit - empiricalLoss pseudoHuberLoss 0) /
        ((3 : ℝ) * ((1 / 3 : ℝ) - 3 * 1 * (1 / 3 : ℝ) ^ 2 / 2)) +
      ((3 * 1 * (1 / 3 : ℝ)) / (2 - 3 * 1 * (1 / 3 : ℝ))) * 1 ^ 2 +
      ((1 * (1 / 3 : ℝ) * 1 ^ 2) / ((3 : ℝ) * (2 - 3 * 1 * (1 / 3 : ℝ)))) *
        ∑ t ∈ Finset.range 3, ∫ ω, (((st t ω).Mᵀ * (st t ω).M)⁻¹).trace ∂P +
      (2 / ((3 : ℝ) * (2 - 3 * 1 * (1 / 3 : ℝ)))) *
        ∑ t ∈ Finset.range 3,
          ∫ ω, betaScale 1 1 (1 / 3) (st t ω).a *
            (((st t ω).Mᵀ * (st t ω).M *
              ProbabilityTheory.condCovMatrix P (ℱ t)
                (fun ω' ↦ pseudoHuberGrad (sampleIdx t ω') (st t ω').θ)
                (fun ω' ↦ pseudoHuberGrad (sampleIdx t ω') (st t ω').θ) ω).trace +
              ‖(st t ω).M.toEuclideanLin
                (P[fun ω' ↦ pseudoHuberGrad (sampleIdx t ω') (st t ω').θ | ℱ t] ω -
                  (st t ω).a)‖ ^ 2) ∂P :=
  thm_convergence_geoClipFullRun (d := 2) (N := 2) (T := 3)
    (f := pseudoHuberLoss) (gradF := pseudoHuberGrad)
    (θ₀ := pseudoHuberInit) (θStar := 0)
    (L := 1) (G := 1) (σ_g := 1) (σ := 1)
    (η := 1 / 3) (h₁ := 1 / 10) (h₂ := 10) (β₁ := 9 / 10) (β₂ := 9 / 10) (γ := 1)
    (by norm_num) hasLipschitzGrad_pseudoHuber_empirical measurable_pseudoHuberGrad
    norm_pseudoHuberGrad_le_one (fun θ ↦ (pseudoHuber_grad_var_zero.2.2 θ).trans (by norm_num))
    isMinOn_pseudoHuber_empirical_zero (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num)

/-! ### 3. 3D-to-2D Streaming Rank-2 PCA & Low-Rank GeoClip Witness (`d = 3, k = 2`) -/

/-- Initial rank-2 eigenvalue profile `(4, 1)` for streaming PCA. -/
def pcaInitEigenvalues : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 1

theorem pcaInitEigenvalues_def :
    pcaInitEigenvalues = fun i : Fin 2 ↦ if i = 0 then 4 else 1 :=
  rfl

@[simp, grind =]
theorem pcaInitEigenvalues_apply (i : Fin 2) :
    pcaInitEigenvalues i = if i = 0 then 4 else 1 :=
  rfl

/-- Out-of-subspace gradient vector `z = (1, 2, 2) ∈ ℝ³` with `z 2 = 2 ≠ 0`. -/
def pcaNonSubspaceGrad : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 2)

theorem pcaNonSubspaceGrad_def :
    pcaNonSubspaceGrad = WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 2) :=
  rfl

@[simp, grind =]
theorem pcaNonSubspaceGrad_apply (i : Fin 3) :
    pcaNonSubspaceGrad i = if i = 0 then (1 : ℝ) else 2 :=
  rfl

private lemma det_pcaSqrtFactor_witness :
    (pcaSqrtFactor (1 / 2) (stdBasisCols 3 2) pcaInitEigenvalues pcaNonSubspaceGrad).det =
      Real.sqrt 2 := by
  let Z := pcaSqrtFactor (1 / 2) (stdBasisCols 3 2) pcaInitEigenvalues pcaNonSubspaceGrad
  change Z.det = Real.sqrt 2
  rw [Matrix.det_fin_three]
  have h10 : Z 1 0 = 0 := by
    simpa [Z, stdBasisCols_apply] using
      pcaSqrtFactor_castSucc (1 / 2) (stdBasisCols 3 2) pcaInitEigenvalues pcaNonSubspaceGrad 1 0
  have h20 : Z 2 0 = 0 := by
    simpa [Z, stdBasisCols_apply] using
      pcaSqrtFactor_castSucc (1 / 2) (stdBasisCols 3 2) pcaInitEigenvalues pcaNonSubspaceGrad 2 0
  have h21 : Z 2 1 = 0 := by
    simpa [Z, stdBasisCols_apply] using
      pcaSqrtFactor_castSucc (1 / 2) (stdBasisCols 3 2) pcaInitEigenvalues pcaNonSubspaceGrad 2 1
  have h00 : Z 0 0 = Real.sqrt 2 := by
    have h := pcaSqrtFactor_castSucc (1 / 2) (stdBasisCols 3 2) pcaInitEigenvalues
      pcaNonSubspaceGrad 0 0
    simp only [stdBasisCols_apply, pcaInitEigenvalues_apply, ↓reduceIte] at h
    norm_num at h
    exact h
  have h11 : Z 1 1 = (Real.sqrt 2)⁻¹ := by
    simpa [Z, stdBasisCols_apply, pcaInitEigenvalues_apply] using
      pcaSqrtFactor_castSucc (1 / 2) (stdBasisCols 3 2) pcaInitEigenvalues
        pcaNonSubspaceGrad 1 1
  have h22 : Z 2 2 = 2 * (Real.sqrt 2)⁻¹ := by
    have h := pcaSqrtFactor_last (1 / 2) (stdBasisCols 3 2) pcaInitEigenvalues
      pcaNonSubspaceGrad 2
    simp only [pcaNonSubspaceGrad_apply] at h
    norm_num at h
    exact h
  rw [h10, h20, h21, h00, h11, h22]
  have hmul : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc Real.sqrt 2 * (Real.sqrt 2)⁻¹ * (2 * (Real.sqrt 2)⁻¹) -
        Real.sqrt 2 * Z 1 2 * 0 - Z 0 1 * 0 * (2 * (Real.sqrt 2)⁻¹) +
        Z 0 1 * Z 1 2 * 0 + Z 0 2 * 0 * 0 - Z 0 2 * (Real.sqrt 2)⁻¹ * 0
    _ = (Real.sqrt 2 * (Real.sqrt 2)⁻¹) * (2 * (Real.sqrt 2)⁻¹) := by ring
    _ = 2 * (Real.sqrt 2)⁻¹ := by rw [hmul, one_mul]
    _ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by rw [hsq2]
    _ = Real.sqrt 2 := by rw [mul_assoc, hmul, mul_one]

private lemma rank_of_isOrthonormalCols {d k : ℕ} {U : Matrix (Fin d) (Fin k) ℝ}
    (hU : U.IsOrthonormalCols) : U.rank = k := by
  apply le_antisymm (Matrix.rank_le_width U)
  calc k = (1 : Matrix (Fin k) (Fin k) ℝ).rank := by simp
    _ = (Uᵀ * U).rank := by rw [Matrix.isOrthonormalCols_iff.mp hU]
    _ ≤ U.rank := Matrix.rank_mul_le_right Uᵀ U

private lemma rank_proj_of_mul_inv {d k : ℕ} {M : Matrix (Fin k) (Fin d) ℝ}
    {M_inv : Matrix (Fin d) (Fin k) ℝ} (h : M * M_inv = 1) :
    (M_inv * M).rank = k := by
  apply le_antisymm ((Matrix.rank_mul_le_left M_inv M).trans (Matrix.rank_le_width M_inv))
  have hmul : M * (M_inv * M) * M_inv = 1 := by
    calc M * (M_inv * M) * M_inv
      _ = (M * M_inv) * (M * M_inv) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [h, mul_one]
  calc k = (1 : Matrix (Fin k) (Fin k) ℝ).rank := by simp
    _ = (M * (M_inv * M) * M_inv).rank := by rw [hmul]
    _ ≤ (M * (M_inv * M)).rank := Matrix.rank_mul_le_left _ M_inv
    _ ≤ (M_inv * M).rank := Matrix.rank_mul_le_right M _

private lemma streamingRank2PCA_out_of_subspace :
    ∃ j : Fin 2,
      (streamingRankKPCA (Nat.le_succ 2) (1 / 2) (stdBasisCols 3 2)
        pcaInitEigenvalues pcaNonSubspaceGrad).1 2 j ≠ 0 := by
  by_contra h
  push Not at h
  let Z := pcaSqrtFactor (1 / 2) (stdBasisCols 3 2) pcaInitEigenvalues pcaNonSubspaceGrad
  let svd := Matrix.canonicalFullSVD Z
  have h_svd : svd.IsFullSVD Z := Matrix.isFullSVD_canonicalFullSVD Z
  have hu20 : svd.U 2 0 = 0 := h 0
  have hu21 : svd.U 2 1 = 0 := h 1
  have hUUt : svd.U * svd.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp h_svd.1
  have hUtU : svd.Uᵀ * svd.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp h_svd.1
  have hrow2 := congrFun (congrFun hUUt 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.one_apply_eq, hu20, hu21] at hrow2
  have hcol2 := congrFun (congrFun hUtU 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.one_apply_eq] at hcol2
  have hu02 : svd.U 0 2 = 0 := by
    nlinarith [sq_nonneg (svd.U 0 2), sq_nonneg (svd.U 1 2)]
  have hV : svd.Vᵀ * svd.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp h_svd.2.1
  have hZZ : Z * Zᵀ = svd.U * (svd.sigmaMatrix * svd.sigmaMatrixᵀ) * svd.Uᵀ := by
    rw [h_svd.2.2.2.2]
    calc (svd.U * svd.sigmaMatrix * svd.Vᵀ) * (svd.U * svd.sigmaMatrix * svd.Vᵀ)ᵀ
      _ = svd.U * svd.sigmaMatrix * (svd.Vᵀ * svd.V) * svd.sigmaMatrixᵀ * svd.Uᵀ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = svd.U * (svd.sigmaMatrix * svd.sigmaMatrixᵀ) * svd.Uᵀ := by
        rw [hV, Matrix.mul_one]; simp [Matrix.mul_assoc]
  have h02_zero : (Z * Zᵀ) 0 2 = 0 := by
    rw [hZZ]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hu20, hu21, hu02]
  have h02_one : (Z * Zᵀ) 0 2 = 1 := by
    dsimp only [Z]
    rw [pcaSqrtFactor_mul_transpose (by norm_num) (by norm_num) (stdBasisCols 3 2)
      (fun i ↦ by fin_cases i <;> norm_num [pcaInitEigenvalues_apply])]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      stdBasisCols_apply, Matrix.vecMulVec_apply, pcaNonSubspaceGrad_apply]
    norm_num
  linarith

private lemma streamingRank2PCA_eigenvalues_pos (i : Fin 2) :
    0 < (streamingRankKPCA (Nat.le_succ 2) (1 / 2) (stdBasisCols 3 2)
      pcaInitEigenvalues pcaNonSubspaceGrad).2 i := by
  let Z := pcaSqrtFactor (1 / 2) (stdBasisCols 3 2) pcaInitEigenvalues pcaNonSubspaceGrad
  let svd := Matrix.canonicalFullSVD Z
  have h_svd : svd.IsFullSVD Z := Matrix.isFullSVD_canonicalFullSVD Z
  have hZ_det_ne : Z.det ≠ 0 := by
    rw [det_pcaSqrtFactor_witness]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hZ_rank : Z.rank = 3 := by simpa using Matrix.rank_of_det_ne_zero hZ_det_ne
  let idx : Fin (min 3 (2 + 1)) := Fin.castLE (le_min (Nat.le_succ 2) (Nat.le_succ 2)) i
  have hs_pos : 0 < svd.s idx :=
    (h_svd.toOrderedThinSVD.singularValues_pos_iff_lt_rank idx).mpr
      (by rw [hZ_rank]; exact lt_trans i.2 (Nat.lt_succ_self 2))
  rw [streamingRankKPCA_def]
  exact sq_pos_of_pos hs_pos

/-- Non-vacuous 3D-to-2D streaming rank-2 PCA and low-rank GeoClip witness (`d = 3, k = 2`):
an out-of-subspace gradient `z = (1, 2, 2)` (`z 2 ≠ 0`) produces a full-rank-3 augmented factor
projected strictly down to rank `2 < 3` with orthonormal columns `U₁`, out-of-subspace rotation
`∃ j, U₁ 2 j ≠ 0`, and strictly positive antitone eigenvalues, while `geoClipLowRankRun` with
`h₁ = 1 / 10, h₂ = 10, γ = 1` maintains `M_t * M_inv_t = 1` and a symmetric idempotent rank-2
back-projector `M_inv_t * M_t` of trace `2` for all `t`. -/
theorem witness_streamingRank2PCA :
    let hk : (2 : ℕ) ≤ 3 := Nat.le_succ 2
    let U₀ : Matrix (Fin 3) (Fin 2) ℝ := stdBasisCols 3 2
    let res := streamingRankKPCA hk (1 / 2) U₀ pcaInitEigenvalues pcaNonSubspaceGrad
    pcaNonSubspaceGrad 2 ≠ 0 ∧
    (∀ v : EuclideanSpace ℝ (Fin 2), U₀.toEuclideanLin v ≠ pcaNonSubspaceGrad) ∧
    (pcaSqrtFactor (1 / 2) U₀ pcaInitEigenvalues pcaNonSubspaceGrad).rank = 3 ∧
    res.1.rank = 2 ∧
    res.1.rank < (pcaSqrtFactor (1 / 2) U₀ pcaInitEigenvalues pcaNonSubspaceGrad).rank ∧
    res.1.IsOrthonormalCols ∧
    (∃ j : Fin 2, res.1 2 j ≠ 0) ∧
    Antitone res.2 ∧
    (∀ i : Fin 2, 0 ≤ res.2 i) ∧
    (∀ i : Fin 2, 0 < res.2 i) ∧
    ∀ {ι : Type*} (gradF : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (η β₁ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 3))
      (idx : ℕ → ι) (noise : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ),
      let st := geoClipLowRankRun hk gradF η (1 / 10) 10 β₁ (1 / 2) 1 θ₀ idx noise t
      st.M * st.M_inv = 1 ∧
      (st.M_inv * st.M)ᵀ = st.M_inv * st.M ∧
      (st.M_inv * st.M) * (st.M_inv * st.M) = st.M_inv * st.M ∧
      (st.M_inv * st.M).rank = 2 ∧
      (st.M_inv * st.M).trace = 2 := by
  dsimp only
  let hk : (2 : ℕ) ≤ 3 := Nat.le_succ 2
  let U₀ : Matrix (Fin 3) (Fin 2) ℝ := stdBasisCols 3 2
  let res := streamingRankKPCA hk (1 / 2) U₀ pcaInitEigenvalues pcaNonSubspaceGrad
  have hz2 : pcaNonSubspaceGrad 2 ≠ 0 := by simp [pcaNonSubspaceGrad_apply]
  have hout : ∀ v : EuclideanSpace ℝ (Fin 2), U₀.toEuclideanLin v ≠ pcaNonSubspaceGrad := by
    intro v hv
    have h2 := congrFun (congrArg WithLp.ofLp hv) 2
    change (U₀.toEuclideanLin v) 2 = pcaNonSubspaceGrad 2 at h2
    simp [U₀, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      stdBasisCols_apply, pcaNonSubspaceGrad_apply] at h2
  have hZ_det_ne :
      (pcaSqrtFactor (1 / 2) U₀ pcaInitEigenvalues pcaNonSubspaceGrad).det ≠ 0 := by
    rw [det_pcaSqrtFactor_witness]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hZ_rank :
      (pcaSqrtFactor (1 / 2) U₀ pcaInitEigenvalues pcaNonSubspaceGrad).rank = 3 := by
    simpa using Matrix.rank_of_det_ne_zero hZ_det_ne
  have hU1_orth : res.1.IsOrthonormalCols :=
    streamingRankKPCA_isOrthonormalCols hk (1 / 2) U₀ pcaInitEigenvalues pcaNonSubspaceGrad
  have hU1_rank : res.1.rank = 2 := rank_of_isOrthonormalCols hU1_orth
  have hrank_lt :
      res.1.rank < (pcaSqrtFactor (1 / 2) U₀ pcaInitEigenvalues pcaNonSubspaceGrad).rank := by
    omega
  refine ⟨hz2, hout, hZ_rank, hU1_rank, hrank_lt, hU1_orth, streamingRank2PCA_out_of_subspace,
    streamingRankKPCA_eigenvalues_antitone hk (1 / 2) U₀ pcaInitEigenvalues pcaNonSubspaceGrad,
    streamingRankKPCA_eigenvalues_nonneg hk (1 / 2) U₀ pcaInitEigenvalues pcaNonSubspaceGrad,
    streamingRank2PCA_eigenvalues_pos, fun gradF η β₁ θ₀ idx noise t ↦ ?_⟩
  have hmul := geoClipLowRankRun_mul_inv hk gradF η (1 / 10) 10 β₁ (1 / 2) 1 θ₀ idx noise
    (by norm_num) zero_lt_one t
  obtain ⟨hsym, hidemp, htr⟩ := geoClipLowRankRun_inv_mul_proj_props hk gradF η (1 / 10) 10 β₁
    (1 / 2) 1 θ₀ idx noise (by norm_num) zero_lt_one t
  exact ⟨hmul, hsym, hidemp, rank_proj_of_mul_inv hmul, by simpa using htr⟩

/-! ### 4. Anisotropic Optimal-Transform Convergence Witness (`d = 2, N = 4, T = 3`) -/

/-- Four zero-sum anisotropic gradient shifts `(2, 0), (-2, 0), (0, 1), (0, -1)` in `ℝ²`. -/
def optShift (k : Fin 4) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦
  if k = 0 then (if i = 0 then 2 else 0) else if k = 1 then (if i = 0 then -2 else 0)
  else if k = 2 then (if i = 1 then 1 else 0) else if i = 1 then -1 else 0)
theorem optShift_def (k : Fin 4) : optShift k = WithLp.toLp 2 (fun i : Fin 2 ↦
  if k = 0 then (if i = 0 then 2 else 0) else if k = 1 then (if i = 0 then -2 else 0)
  else if k = 2 then (if i = 1 then 1 else 0) else if i = 1 then -1 else 0) := rfl
@[simp, grind =] theorem optShift_apply (k : Fin 4) (i : Fin 2) : optShift k i =
  if k = 0 then (if i = 0 then 2 else 0) else if k = 1 then (if i = 0 then -2 else 0)
  else if k = 2 then (if i = 1 then 1 else 0) else if i = 1 then -1 else 0 := rfl

/-- Linearly tilted 2D pseudo-Huber per-sample loss `f_k(θ) = √(1 + ‖θ‖²) + ⟪s_k, θ⟫`. -/
noncomputable def optHuberLoss (k : Fin 4) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (1 + ‖θ‖ ^ 2) + ⟪optShift k, θ⟫
theorem optHuberLoss_def (k : Fin 4) (θ : EuclideanSpace ℝ (Fin 2)) :
    optHuberLoss k θ = Real.sqrt (1 + ‖θ‖ ^ 2) + ⟪optShift k, θ⟫ := rfl
@[simp, grind =] theorem optHuberLoss_apply (k : Fin 4) (θ : EuclideanSpace ℝ (Fin 2)) :
    optHuberLoss k θ = Real.sqrt (1 + ‖θ‖ ^ 2) + ⟪optShift k, θ⟫ := rfl

/-- Per-sample gradient `∇f_k(θ) = (√(1 + ‖θ‖²))⁻¹ • θ + s_k` of `optHuberLoss k`. -/
noncomputable def optHuberGrad (k : Fin 4) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := (Real.sqrt (1 + ‖θ‖ ^ 2))⁻¹ • θ + optShift k
theorem optHuberGrad_def (k : Fin 4) (θ : EuclideanSpace ℝ (Fin 2)) :
    optHuberGrad k θ = (Real.sqrt (1 + ‖θ‖ ^ 2))⁻¹ • θ + optShift k := rfl
@[simp, grind =] theorem optHuberGrad_apply (k : Fin 4) (θ : EuclideanSpace ℝ (Fin 2)) :
    optHuberGrad k θ = (Real.sqrt (1 + ‖θ‖ ^ 2))⁻¹ • θ + optShift k := rfl

/-- Strictly positive anisotropic covariance eigenvalues `(2, 1 / 2)` for `optHuberGrad`. -/
noncomputable def optCovEigenvalues : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1 / 2
theorem optCovEigenvalues_def :
    optCovEigenvalues = fun i : Fin 2 ↦ if i = 0 then 2 else 1 / 2 := rfl
@[simp, grind =] theorem optCovEigenvalues_apply (i : Fin 2) :
    optCovEigenvalues i = if i = 0 then 2 else 1 / 2 := rfl

private lemma sum_optShift_eq_zero : ∑ k : Fin 4, optShift k = 0 := by
  rw [Fin.sum_univ_four]; ext i; fin_cases i <;> simp [optShift_apply]
private lemma continuous_radialHuberGrad :
    Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 + ‖θ‖ ^ 2))⁻¹ • θ) :=
  ((Real.continuous_sqrt.comp (continuous_const.add (continuous_id.norm.pow 2))).inv₀ fun _ ↦
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne').smul
    continuous_id
private lemma hasFDerivAt_sqrt_one_add_norm_sq (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 + ‖θ'‖ ^ 2))
      (innerSL ℝ ((Real.sqrt (1 + ‖θ‖ ^ 2))⁻¹ • θ)) θ := by
  have hsqrt := ((hasFDerivAt_id θ).norm_sq.const_add (1 : ℝ)).sqrt (by positivity)
  have hlin : (1 / (2 * Real.sqrt (1 + ‖θ‖ ^ 2))) • (2 • (innerSL ℝ θ).comp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) =
      innerSL ℝ ((Real.sqrt (1 + ‖θ‖ ^ 2))⁻¹ • θ) := by
    ext y; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring
  simpa only [id_eq, hlin] using hsqrt

/-- Fréchet differentiability of each linearly tilted pseudo-Huber loss `optHuberLoss k`. -/
theorem hasFDerivAt_optHuberLoss (k : Fin 4) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (optHuberLoss k) (innerSL ℝ (optHuberGrad k θ)) θ := by
  have h := (hasFDerivAt_sqrt_one_add_norm_sq θ).add (innerSL ℝ (optShift k)).hasFDerivAt
  rwa [← map_add (innerSL ℝ)] at h
/-- Borel measurability of each per-sample tilted pseudo-Huber gradient `optHuberGrad k`. -/
theorem measurable_optHuberGrad : ∀ k : Fin 4, Measurable (optHuberGrad k) := fun _ ↦
  (continuous_radialHuberGrad.add continuous_const).measurable
/-- Uniform per-sample gradient norm bound `‖optHuberGrad k θ‖ ≤ 3` (`G = 3`). -/
theorem norm_optHuberGrad_le_three (k : Fin 4) (θ : EuclideanSpace ℝ (Fin 2)) :
    ‖optHuberGrad k θ‖ ≤ 3 := by
  have h1 : ‖(Real.sqrt (1 + ‖θ‖ ^ 2))⁻¹ • θ‖ ≤ 1 := by
    simpa [pseudoHuberGrad_apply] using norm_pseudoHuberGrad_le_one 0 (θ + huberCenter 0)
  have hsq : ‖optShift k‖ ^ 2 ≤ 2 ^ 2 := by
    rw [norm_sq_fin_two]; fin_cases k <;> norm_num [optShift_apply]
  exact (norm_add_le _ _).trans (by nlinarith [norm_nonneg (optShift k)])
/-- The empirical risk of `optHuberLoss` cancels the linear shifts and equals `√(1 + ‖θ‖²)`. -/
theorem empiricalLoss_optHuberLoss (θ : EuclideanSpace ℝ (Fin 2)) :
    empiricalLoss optHuberLoss θ = Real.sqrt (1 + ‖θ‖ ^ 2) := by
  rw [empiricalLoss_apply]; simp only [optHuberLoss_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_inner, sum_optShift_eq_zero,
    inner_zero_left, add_zero]; ring
/-- The empirical gradient of `optHuberGrad` cancels the shifts and equals `(√(1 + ‖θ‖²))⁻¹ • θ`. -/
theorem empiricalGrad_optHuberGrad (θ : EuclideanSpace ℝ (Fin 2)) :
    empiricalGrad optHuberGrad θ = (Real.sqrt (1 + ‖θ‖ ^ 2))⁻¹ • θ := by
  rw [empiricalGrad_apply]; simp only [optHuberGrad_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, sum_optShift_eq_zero, add_zero, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]; congr 1; ring
/-- The empirical risk `empiricalLoss optHuberLoss` is `1`-smooth (`L = 1`). -/
theorem hasLipschitzGrad_optHuber_empirical :
    TauCeti.HasLipschitzGrad 1 (empiricalLoss optHuberLoss) (empiricalGrad optHuberGrad) := by
  refine ⟨zero_le_one, fun θ ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [funext empiricalLoss_optHuberLoss, empiricalGrad_optHuberGrad] using
      hasFDerivAt_sqrt_one_add_norm_sq θ
  · rw [empiricalGrad_optHuberGrad, empiricalGrad_optHuberGrad]; simpa [pseudoHuberGrad_apply] using
      (hasLipschitzGrad_pseudoHuberLoss 0).2.2 (x + huberCenter 0) (y + huberCenter 0)
/-- The origin `0` is the global minimizer of `empiricalLoss optHuberLoss`. -/
theorem isMinOn_optHuber_empirical_zero : IsMinOn (empiricalLoss optHuberLoss) Set.univ 0 := by
  intro θ _; rw [Set.mem_ofPred_eq, empiricalLoss_optHuberLoss, empiricalLoss_optHuberLoss]
  exact Real.sqrt_le_sqrt (by simp)
/-- The per-sample gradient variance of `optHuberGrad` equals `5 / 2` everywhere (hence `≤ 2²`). -/
theorem optHuber_grad_var (θ : EuclideanSpace ℝ (Fin 2)) :
    (4 : ℝ)⁻¹ * ∑ k : Fin 4, ‖optHuberGrad k θ - empiricalGrad optHuberGrad θ‖ ^ 2 = 5 / 2 := by
  have hsub : ∀ k : Fin 4, optHuberGrad k θ - empiricalGrad optHuberGrad θ = optShift k :=
    fun k ↦ by rw [optHuberGrad_apply, empiricalGrad_optHuberGrad, add_sub_cancel_left]
  simp_rw [hsub, norm_sq_fin_two]; rw [Fin.sum_univ_four]; norm_num [optShift_apply]
/-- The empirical gradient covariance of `optHuberGrad` equals `diag(2, 1 / 2)` everywhere. -/
theorem empiricalCov_optHuberGrad (θ : EuclideanSpace ℝ (Fin 2)) :
    empiricalCov optHuberGrad θ = Matrix.diagonal optCovEigenvalues := by
  ext i j; rw [empiricalCov_apply, Fin.sum_univ_four]
  simp only [optHuberGrad_apply, empiricalGrad_optHuberGrad, PiLp.add_apply, add_sub_cancel_left]
  fin_cases i <;> fin_cases j <;> norm_num [optShift_apply, optCovEigenvalues_apply]

private lemma measurable_geoClipStep_optHuber (M_opt M_inv_opt : Matrix (Fin 2) (Fin 2) ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) ↦
        geoClipStep (1 / 6) M_inv_opt M_opt (empiricalGrad optHuberGrad p.1) p.2.1 p.2.2 p.1) := by
  have hc : Continuous (empiricalGrad optHuberGrad) :=
    (funext empiricalGrad_optHuberGrad) ▸ continuous_radialHuberGrad
  simp only [geoClipStep_def, geoClipGrad_def, geoClipNoisy_def, geoClipForward_def]
  exact (continuous_fst.sub (((M_inv_opt.toEuclideanLin.toContinuousLinearMap.continuous.comp
    ((continuous_clipUnit.comp (M_opt.toEuclideanLin.toContinuousLinearMap.continuous.comp
      ((continuous_fst.comp continuous_snd).sub (hc.comp continuous_fst)))).add
      (continuous_snd.comp continuous_snd))).add (hc.comp continuous_fst)).const_smul
    (1 / 6 : ℝ))).measurable
private lemma measurable_geoClipStateRun_optHuber {step : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) ↦ step p.1 p.2.1 p.2.2)) (t : ℕ) :
    Measurable[geoClipFiltration 2 4 t]
      (geoClipStateRun optHuberGrad id pseudoHuberInit step t) := by
  have hemp : Measurable (empiricalGrad optHuberGrad) :=
    (funext empiricalGrad_optHuberGrad) ▸ continuous_radialHuberGrad.measurable
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hst := ih.mono ((geoClipFiltration 2 4).mono (Nat.le_succ t)) le_rfl
    have hev : Measurable[geoClipFiltration 2 4 (t + 1)] (fun ω : GeoClipSampleSpace 2 4 ↦ ω t) :=
      (measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Set.Iio (t + 1))).comp
        (geoClipFiltration_def 2 4 (t + 1) ▸ Measurable.of_comap_le le_rfl)
    have hg : Measurable[geoClipFiltration 2 4 (t + 1)] (fun ω ↦ optHuberGrad (sampleIdx t ω)
        (geoClipStateRun optHuberGrad id pseudoHuberInit step t ω)) :=
      (funext fun ω ↦ by rw [optHuberGrad_apply, empiricalGrad_optHuberGrad] :
        (fun ω ↦ optHuberGrad (sampleIdx t ω)
          (geoClipStateRun optHuberGrad id pseudoHuberInit step t ω)) = fun ω ↦
          empiricalGrad optHuberGrad (geoClipStateRun optHuberGrad id pseudoHuberInit step t ω) +
            optShift (sampleIdx t ω)) ▸
        (hemp.comp hst).add ((measurable_of_finite optShift).comp (measurable_fst.comp hev))
    exact hstep.comp (hst.prodMk (hg.prodMk (measurable_snd.comp hev)))

open scoped Matrix.Norms.Frobenius in
/-- Non-vacuous anisotropic intended-domain witness for `thm_convergence_with_optimalTransform`
(`d = 2, N = 4, T = 3, L = 1, G = 3, σ_g = 2, σ = 1, η = 1 / 6, γ = 1`) over
`GeoClipSampleSpace 2 4`, with anisotropic eigenvalues `(2, 1 / 2)` (`2 ≠ 1 / 2`) and strict
soft-whitening advantage over traditional whitening. -/
theorem witness_thm_convergence_with_optimalTransform :
    let P := geoClipProductMeasure 2 4 NeZero.one_le 1
    let M_opt := optimalTransform 1 optCovEigenvalues 1
    let M_inv_opt := optimalTransformInv 1 optCovEigenvalues 1
    let θ := geoClipStateRun optHuberGrad id pseudoHuberInit (fun st g noise ↦
      geoClipStep (1 / 6) M_inv_opt M_opt (empiricalGrad optHuberGrad st) g noise st)
    optCovEigenvalues 0 ≠ optCovEigenvalues 1 ∧
    (∑ i : Fin 2, Real.sqrt (optCovEigenvalues i)) ^ 2 / 1 <
      ((2 : ℝ) / 1) * ∑ i : Fin 2, optCovEigenvalues i ∧
    (3 : ℝ)⁻¹ * ∑ t ∈ Finset.range 3, ∫ ω, ‖empiricalGrad optHuberGrad (θ t ω)‖ ^ 2 ∂P ≤
      (empiricalLoss optHuberLoss pseudoHuberInit - empiricalLoss optHuberLoss 0) /
        ((3 : ℝ) * ((1 / 6 : ℝ) - 3 * 1 * (1 / 6 : ℝ) ^ 2 / 2)) +
      ((3 * 1 * (1 / 6 : ℝ)) / (2 - 3 * 1 * (1 / 6 : ℝ))) * 2 ^ 2 +
      ((1 * (1 / 6 : ℝ) * 1 ^ 2) / ((3 : ℝ) * (2 - 3 * 1 * (1 / 6 : ℝ)))) *
        ∑ _t ∈ Finset.range 3, ∫ _ω, ((∑ i : Fin 2, Real.sqrt (optCovEigenvalues i)) ^ 2 / 1) ∂P +
      (4 * 3 ^ 2 * (1 + 3 * 1 * (1 / 6 : ℝ)) * 1) / (2 - 3 * 1 * (1 / 6 : ℝ)) := by
  dsimp only; let P := geoClipProductMeasure 2 4 NeZero.one_le 1; let ℱ := geoClipFiltration 2 4
  let M_opt := optimalTransform 1 optCovEigenvalues 1
  let M_inv_opt := optimalTransformInv 1 optCovEigenvalues 1
  let θ := geoClipStateRun optHuberGrad id pseudoHuberInit (fun st g noise ↦
    geoClipStep (1 / 6) M_inv_opt M_opt (empiricalGrad optHuberGrad st) g noise st)
  have hlam : ∀ i : Fin 2, 0 < optCovEigenvalues i :=
    fun i ↦ by fin_cases i <;> norm_num [optCovEigenvalues_apply]
  have hne : optCovEigenvalues 0 ≠ optCovEigenvalues 1 := by norm_num [optCovEigenvalues_apply]
  have hU : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := one_mem _
  have hθm : ∀ t, Measurable[ℱ t] (θ t) :=
    measurable_geoClipStateRun_optHuber (measurable_geoClipStep_optHuber M_opt M_inv_opt)
  have him : ∀ t, Measurable (sampleIdx (d := 2) (N := 4) t) :=
    fun t ↦ measurable_fst.comp (measurable_pi_apply t)
  have hcov : ∀ t, ProbabilityTheory.condCovMatrix P (ℱ t)
      (fun ω' ↦ optHuberGrad (sampleIdx t ω') (θ t ω'))
      (fun ω' ↦ optHuberGrad (sampleIdx t ω') (θ t ω')) =ᵐ[P]
      fun _ ↦ Matrix.diagonal optCovEigenvalues := fun t ↦ by
    filter_upwards [condCovMatrix_grad_ae_eq_empiricalCov NeZero.one_le (ℱ.le t)
      measurable_optHuberGrad norm_optHuberGrad_le_three (hθm t) (him t)
      (hasLaw_sampleIdx 2 4 NeZero.one_le 1 t)
      (indep_sampleIdx_geoClipFiltration 2 4 NeZero.one_le 1 t)] with ω hω
    rw [hω, empiricalCov_optHuberGrad]
  exact ⟨hne, softWhitening_lt_whitening_of_ne hlam zero_lt_one ⟨0, 1, hne⟩,
    thm_convergence_with_optimalTransform (d := 2) (N := 4) (T := 3) (by norm_num)
      hasLipschitzGrad_optHuber_empirical measurable_optHuberGrad norm_optHuberGrad_le_three
      (fun _ ↦ by push_cast; rw [optHuber_grad_var]; norm_num) isMinOn_optHuber_empirical_zero
      (by norm_num) (by norm_num) zero_lt_one ℱ θ (fun _ _ ↦ M_opt) (fun _ _ ↦ M_inv_opt)
      (fun t ω ↦ empiricalGrad optHuberGrad (θ t ω)) sampleIdx sampleNoise
      (fun _ _ ↦ optCovEigenvalues) (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ rfl) hθm
      (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) (fun t ↦
        ((funext empiricalGrad_optHuberGrad) ▸ continuous_radialHuberGrad.measurable).comp (hθm t))
      (fun _ _ ↦ optimalTransform_mul_inv hU hlam zero_lt_one)
      (fun _ _ ↦ optimalTransformInv_mul hU hlam zero_lt_one)
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ hU)
      (fun t ↦ by filter_upwards [hcov t] with ω hω; rw [hω]; exact Matrix.PosDef.diagonal hlam)
      (fun t ↦ by filter_upwards [hcov t] with ω hω; rw [hω]; simp)
      (fun t ↦ (condExp_grad_eq_empiricalGrad NeZero.one_le (ℱ.le t) measurable_optHuberGrad
        norm_optHuberGrad_le_three (hθm t) (him t) (hasLaw_sampleIdx 2 4 NeZero.one_le 1 t)
        (indep_sampleIdx_geoClipFiltration 2 4 NeZero.one_le 1 t)).symm)
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl)
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl) (fun _ ↦ memLp_const M_opt)
      (fun _ ↦ memLp_const M_inv_opt) him (fun t ↦ measurable_snd.comp (measurable_pi_apply t))
      (hasLaw_sampleIdx 2 4 NeZero.one_le 1) (indep_sampleIdx_geoClipFiltration 2 4 NeZero.one_le 1)
      (hasLaw_sampleNoise 2 4 NeZero.one_le 1)
      (indep_sampleNoise_sup_geoClipFiltration_sampleIdx 2 4 NeZero.one_le 1) (fun _ _ ↦ rfl)⟩

/-! ### 5. Mini-Batch Gaussian Covariance Scaling Witness (`d = 2, B = 2`) -/

/-- Non-vacuous intended-domain witness for `covMatrix_batchAverage` (`d = 2, B = 2`) using
two i.i.d. standard Gaussian noise coordinates `X_i = sampleNoise i` on `GeoClipSampleSpace 2 2`,
yielding batch-average covariance `(1 / 2) • I₂ ≠ 0`. -/
theorem witness_covMatrix_batchAverage :
    let P := geoClipProductMeasure 2 2 NeZero.one_le 1
    let X : Fin 2 → GeoClipSampleSpace 2 2 → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ sampleNoise i.1 ω
    let covBar := TauCeti.covMatrix (P.map (fun ω ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, X i ω))
    covBar = (2 : ℝ)⁻¹ • TauCeti.covMatrix (P.map (X 0)) ∧
    covBar = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ covBar ≠ 0 := by
  dsimp only; let P := geoClipProductMeasure 2 2 NeZero.one_le 1
  have hcov := covMatrix_batchAverage (X := fun (i : Fin 2) ω ↦ sampleNoise i.1 ω)
    (fun i ↦ (hasLaw_sampleNoise 2 2 NeZero.one_le 1 i.1).memLp (IsGaussian.memLp_id _ 2 (by simp)))
    (fun i j hij ↦ ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ stepMeasure 2 2 NeZero.one_le 1)).indepFun (Fin.val_ne_of_ne hij)).comp
      measurable_snd measurable_snd)
    (fun i ↦ (Measure.identDistrib_eval_infinitePi
      (stepMeasure 2 2 NeZero.one_le 1) i.1 0).comp measurable_snd)
  simp only [Nat.cast_ofNat] at hcov
  have hcov0 : TauCeti.covMatrix (P.map (fun ω ↦ sampleNoise (0 : Fin 2).1 ω)) = 1 := by
    change TauCeti.covMatrix (P.map (sampleNoise 0)) = 1
    rw [(hasLaw_sampleNoise 2 2 NeZero.one_le 1 0).map_eq]
    simpa using TauCeti.Probability.covMatrix_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (by simp [Matrix.PosSemidef.one] : ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef)
  exact ⟨hcov, by rw [hcov, hcov0], fun hzero ↦ by
    rw [hcov, hcov0] at hzero; have h00 := congrFun (congrFun hzero 0) 0; norm_num at h00⟩

end Papers.arxiv_2506_06549
