module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Scott, Tianshi Xu, Ziyuan Tang,
   Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi, "Design Criteria for SGD
   Preconditioners: Local Conditioning, Noise Floors, and Basin Stability", arXiv:2511.19716,
   https://arxiv.org/abs/2511.19716. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19716.GlobalCurvature
public import Papers.arxiv_2511_19716.SpectralDeflation
public import Papers.arxiv_2511_19716.StochasticVariance

import TauCeti.Analysis.Convex.Hessian

/-!
# Diagnostic Quadratic Objective, Synthesized Noise, and Spectral Deflation Bridge

Formalizes the diagnostic quadratic model, synthesized mini-batch gradient noise, and end-to-end
spectral deflation constants for `Papers.«arxiv-2511.19716»` (`\label{sec:diagnostic-quadratic}`,
`\label{fig:bound}`), proved in Lean under standard Lean axioms:

1. **Diagnostic quadratic objective (`quadraticObj`)**: `C^n` smoothness, exact gradient, Hessian,
   preconditioned Hessian `Pᵀ * H * P`, global minimizer `w_star` and minimum value `F_star`, and
   exact `M`-strong convexity and `M`-Lipschitz gradient constants.
2. **Synthesized mini-batch gradient noise**: unbiasedness, `weightedVariance` trace-covariance
   formula, noise trace `(σ² / B) * tr(M⁻¹ * H)` when `Cov(ζ) = (σ² / B) • H`, and second moment.
3. **Spectral deflation bridge**: exact `M`-strong convexity, `M`-smoothness, and `M⁻¹`-weighted
   gradient variance `(σ² / B) * ∑ i, deflatedEigenvalue hH_pd.isHermitian S τ i` of `quadraticObj`
   under `M = spectralDeflation hH_pd.isHermitian S τ` (`0 < τ` on `S`).

## Main declarations

- `quadraticObj`, `quadraticObj_def`, `quadraticObj_self`, `quadraticObj_zero_curvature`,
  `contDiff_quadraticObj`, `differentiable_quadraticObj`, `hasGradientAt_quadraticObj`,
  `gradient_quadraticObj`, `hessianMatrix_quadraticObj`, `precondHessian_quadraticObj`,
  `posDef_transpose_mul_posDef_mul`, `isMinOn_quadraticObj_self`, `minimizer_quadraticObj_eq`,
  `minVal_quadraticObj_eq`, `isMStronglyConvex_quadraticObj`, `hasMLipschitzGrad_quadraticObj`,
  `isMStronglyConvex_one_quadraticObj`, `hasMLipschitzGrad_one_quadraticObj`.
- `integral_gradient_quadraticObj_add_noise`, `weightedVariance_gradient_quadraticObj_add_noise`,
  `weightedVariance_quadraticObj_add_noise_eq`, `second_moment_quadraticObj_add_noise_eq`.
- `precondHessian_spectralDeflation_quadraticObj`,
  `weightedVariance_spectralDeflation_quadraticObj_add_noise_eq`,
  `second_moment_spectralDeflation_quadraticObj_add_noise_eq`,
  `isMStronglyConvex_spectralDeflation_quadraticObj`,
  `hasMLipschitzGrad_spectralDeflation_quadraticObj`, `spectralDeflation_quadraticObj_bridge`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.19716`):
- `\label{sec:diagnostic-quadratic}` (lines 696–714): `quadraticObj`, `gradient_quadraticObj`,
  `hessianMatrix_quadraticObj`, `precondHessian_quadraticObj`, `minimizer_quadraticObj_eq`,
  `minVal_quadraticObj_eq`, `isMStronglyConvex_quadraticObj`, `hasMLipschitzGrad_quadraticObj`,
  `integral_gradient_quadraticObj_add_noise`, `weightedVariance_quadraticObj_add_noise_eq`,
  `second_moment_quadraticObj_add_noise_eq`.
- `\label{sec:diagnostic-quadratic}`, `\label{fig:bound}` (lines 701–703, 731–736):
  `weightedVariance_spectralDeflation_quadraticObj_add_noise_eq`,
  `isMStronglyConvex_spectralDeflation_quadraticObj`,
  `hasMLipschitzGrad_spectralDeflation_quadraticObj`, `spectralDeflation_quadraticObj_bridge`.

-/

public section

namespace Papers.arxiv_2511_19716

open InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Diagnostic Quadratic Objective -/

section QuadraticObjective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagnostic quadratic objective `(1 / 2) * ⟪w - w_star, H (w - w_star)⟫_ℝ + F_star` on
`EuclideanSpace ℝ ι` with curvature `H`, stationary center `w_star`, and minimum `F_star`. -/
noncomputable def quadraticObj (H : Matrix ι ι ℝ) (w_star : EuclideanSpace ℝ ι) (F_star : ℝ)
    (w : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2) * ⟪w - w_star, H.toEuclideanLin (w - w_star)⟫_ℝ + F_star

/-- Definitional expansion of `quadraticObj`. -/
theorem quadraticObj_def (H : Matrix ι ι ℝ) (w_star : EuclideanSpace ℝ ι) (F_star : ℝ)
    (w : EuclideanSpace ℝ ι) :
    quadraticObj H w_star F_star w =
      (1 / 2) * ⟪w - w_star, H.toEuclideanLin (w - w_star)⟫_ℝ + F_star := by rfl

/-- Evaluation of `quadraticObj` at its stationary center `w_star` yields `F_star`. -/
@[simp, grind =] theorem quadraticObj_self (H : Matrix ι ι ℝ) (w_star : EuclideanSpace ℝ ι)
    (F_star : ℝ) : quadraticObj H w_star F_star w_star = F_star := by simp [quadraticObj_def]

/-- With zero curvature `H = 0`, `quadraticObj` is identically equal to `F_star`. -/
@[simp, grind =] theorem quadraticObj_zero_curvature (w_star : EuclideanSpace ℝ ι) (F_star : ℝ)
    (w : EuclideanSpace ℝ ι) : quadraticObj (0 : Matrix ι ι ℝ) w_star F_star w = F_star := by
  simp [quadraticObj_def, Matrix.toEuclideanLin]

/-- Arbitrary-order `C^n` smoothness of `quadraticObj`. -/
theorem contDiff_quadraticObj (H : Matrix ι ι ℝ) (w_star : EuclideanSpace ℝ ι) (F_star : ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (quadraticObj H w_star F_star) := by
  have heq : quadraticObj H w_star F_star = fun w ↦
      (1 / 2 : ℝ) * ⟪w - w_star, Matrix.toEuclideanCLM (𝕜 := ℝ) H (w - w_star)⟫_ℝ + F_star :=
    funext fun w ↦ by simp [quadraticObj_def, Matrix.toEuclideanCLM_apply]
  rw [heq]
  have hsub : ContDiff ℝ n (fun w : EuclideanSpace ℝ ι ↦ w - w_star) :=
    contDiff_id.sub contDiff_const
  exact (contDiff_const.mul
    (hsub.inner ℝ ((Matrix.toEuclideanCLM (𝕜 := ℝ) H).contDiff.comp hsub))).add contDiff_const

/-- Global differentiability of `quadraticObj`. -/
theorem differentiable_quadraticObj (H : Matrix ι ι ℝ) (w_star : EuclideanSpace ℝ ι)
    (F_star : ℝ) : Differentiable ℝ (quadraticObj H w_star F_star) :=
  (contDiff_quadraticObj H w_star F_star (n := 1)).differentiable one_ne_zero

private lemma inner_toEuclideanLin_symm_quad {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (x y : EuclideanSpace ℝ ι) : ⟪x, H.toEuclideanLin y⟫_ℝ = ⟪H.toEuclideanLin x, y⟫_ℝ :=
  (Matrix.inner_toEuclideanLin_comm_of_isSymm hH x y).trans (real_inner_comm _ _)

/-- Pointwise gradient `H.toEuclideanLin (w - w_star)` of `quadraticObj` for symmetric `H`. -/
theorem hasGradientAt_quadraticObj {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (w_star : EuclideanSpace ℝ ι) (F_star : ℝ) (w : EuclideanSpace ℝ ι) :
    HasGradientAt (quadraticObj H w_star F_star) (H.toEuclideanLin (w - w_star)) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) H
  have heq : quadraticObj H w_star F_star =
      fun y ↦ (1 / 2 : ℝ) * ⟪y - w_star, L (y - w_star)⟫_ℝ + F_star :=
    funext fun y ↦ by simp [L, quadraticObj_def, Matrix.toEuclideanCLM_apply]
  rw [heq]
  have hu : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y - w_star)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) w := (hasFDerivAt_id w).sub_const w_star
  have hLu : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ L (y - w_star)) L w :=
    (L.hasFDerivAt.comp w hu).congr_fderiv (ContinuousLinearMap.comp_id L)
  refine (((hu.inner ℝ hLu).const_mul (1 / 2 : ℝ)).add_const F_star).congr_fderiv ?_
  ext v
  simp only [L, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, Matrix.toEuclideanCLM_apply,
    toDual_apply_apply, smul_eq_mul]
  linarith [inner_toEuclideanLin_symm_quad hH (w - w_star) v,
    real_inner_comm v (H.toEuclideanLin (w - w_star))]

/-- Closed-form Euclidean gradient `H.toEuclideanLin (w - w_star)` of `quadraticObj` for
symmetric `H`. -/
theorem gradient_quadraticObj {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (w_star : EuclideanSpace ℝ ι) (F_star : ℝ) (w : EuclideanSpace ℝ ι) :
    gradient (quadraticObj H w_star F_star) w = H.toEuclideanLin (w - w_star) :=
  (hasGradientAt_quadraticObj hH w_star F_star w).gradient

/-- Standard-basis Hessian matrix of `quadraticObj H w_star F_star` is constantly `H` for
symmetric `H`. -/
theorem hessianMatrix_quadraticObj {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (w_star : EuclideanSpace ℝ ι) (F_star : ℝ) (w : EuclideanSpace ℝ ι) :
    TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) (quadraticObj H w_star F_star) w = H := by
  have hgrad_eq : gradient (quadraticObj H w_star F_star) =
      fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) H (y - w_star) :=
    funext fun y ↦ by rw [gradient_quadraticObj hH, Matrix.toEuclideanCLM_apply]
  have hop : TauCeti.hessianOperator (quadraticObj H w_star F_star) w =
      Matrix.toEuclideanCLM (𝕜 := ℝ) H := by
    rw [← TauCeti.fderiv_gradient, hgrad_eq]
    exact (((Matrix.toEuclideanCLM (𝕜 := ℝ) H).hasFDerivAt.comp w
      ((hasFDerivAt_id w).sub_const w_star)).congr_fderiv (ContinuousLinearMap.comp_id _)).fderiv
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun v ↦ ?_
  nth_rw 1 [TauCeti.hessianMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rw [Matrix.toLin_toMatrix, ContinuousLinearMap.coe_coe, hop, Matrix.toEuclideanCLM_apply]

/-- Preconditioned Hessian of `quadraticObj H w_star F_star` under `P` equals `Pᵀ * H * P` for
symmetric `H`. -/
theorem precondHessian_quadraticObj (P : Matrix ι ι ℝ) {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (w_star : EuclideanSpace ℝ ι) (F_star : ℝ) (w : EuclideanSpace ℝ ι) :
    precondHessian P (quadraticObj H w_star F_star) w = Pᵀ * H * P := by
  rw [precondHessian_def, hessianMatrix_quadraticObj hH]

/-- Positive definiteness of `Pᵀ * H * P` under `M.PosDef`, `M⁻¹ = P * Pᵀ`, and `H.PosDef`. -/
theorem posDef_transpose_mul_posDef_mul {M P H : Matrix ι ι ℝ} (hM : M.PosDef)
    (hP : M⁻¹ = P * Pᵀ) (hH : H.PosDef) : (Pᵀ * H * P).PosDef := by
  have hdet : M⁻¹.det ≠ 0 := hM.inv.det_pos.ne'
  rw [hP, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hP_unit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr
    (isUnit_iff_ne_zero.mpr fun h0 ↦ hdet (by rw [h0, zero_mul]))
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hH.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hP_unit)

/-- Global optimality of `w_star` for `quadraticObj H w_star F_star` under `H.PosSemidef`. -/
theorem isMinOn_quadraticObj_self {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (w_star : EuclideanSpace ℝ ι) (F_star : ℝ) :
    IsMinOn (quadraticObj H w_star F_star) univ w_star := fun w _ ↦ by
  change quadraticObj H w_star F_star w_star ≤ quadraticObj H w_star F_star w
  rw [quadraticObj_self, quadraticObj_def, ← Matrix.weightedNorm_sq_of_posSemidef hH]
  linarith [show 0 ≤ (1 / 2 : ℝ) * Matrix.weightedNorm H (w - w_star) ^ 2 by positivity]

/-- Under `M.PosDef` and `H.PosSemidef`, the unique `M`-strongly convex minimizer of
`quadraticObj H w_star F_star` equals `w_star`. -/
theorem minimizer_quadraticObj_eq {M H : Matrix ι ι ℝ} {c : ℝ} {w_star : EuclideanSpace ℝ ι}
    {F_star : ℝ} (hM : M.PosDef) (hH : H.PosSemidef)
    (hc : IsMStronglyConvex M c (quadraticObj H w_star F_star)) :
    hc.minimizer hM = w_star :=
  (hc.minimizer_unique hM (isMinOn_quadraticObj_self hH w_star F_star)).symm

/-- Under `M.PosDef` and `H.PosSemidef`, the global minimum value `hc.minVal hM` of
`quadraticObj H w_star F_star` equals `F_star`. -/
theorem minVal_quadraticObj_eq {M H : Matrix ι ι ℝ} {c : ℝ} {w_star : EuclideanSpace ℝ ι}
    {F_star : ℝ} (hM : M.PosDef) (hH : H.PosSemidef)
    (hc : IsMStronglyConvex M c (quadraticObj H w_star F_star)) :
    hc.minVal hM = F_star := by
  rw [IsMStronglyConvex.minVal_def, minimizer_quadraticObj_eq hM hH hc, quadraticObj_self]

private lemma eigenvalues_congr_eq_quad {A B : Matrix ι ι ℝ} (hAB : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : ι) :
    hA.eigenvalues i = hB.eigenvalues i := by subst hAB; rfl

section NonemptyQuadratic

variable [Nonempty ι]

/-- Global `M`-strong convexity of `quadraticObj` with modulus `λ_min(Pᵀ * H * P)` when
`M.PosDef`, `M⁻¹ = P * Pᵀ`, and `H.PosDef`. -/
theorem isMStronglyConvex_quadraticObj {M P H : Matrix ι ι ℝ} (hM : M.PosDef)
    (hP : M⁻¹ = P * Pᵀ) (hH : H.PosDef) (w_star : EuclideanSpace ℝ ι) (F_star : ℝ) :
    IsMStronglyConvex M (posDef_transpose_mul_posDef_mul hM hP hH).isHermitian.minEigenvalue
      (quadraticObj H w_star F_star) := by
  set hPHP := posDef_transpose_mul_posDef_mul hM hP hH
  have hF : ContDiff ℝ 2 (quadraticObj H w_star F_star) := contDiff_quadraticObj H w_star F_star
  have hH_symm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
  rw [isMStronglyConvex_iff_eigenvalues_ge hM hP hF hPHP.minEigenvalue_pos]
  intro w i
  rw [eigenvalues_congr_eq_quad (precondHessian_quadraticObj P hH_symm w_star F_star w)
    (isHermitian_precondHessian P hF w) hPHP.isHermitian i]
  exact hPHP.isHermitian.minEigenvalue_le_eigenvalues i

/-- Global `M`-Lipschitz gradient smoothness of `quadraticObj` with constant `λ_max(Pᵀ * H * P)`
when `M.PosDef`, `M⁻¹ = P * Pᵀ`, and `H.PosDef`. -/
theorem hasMLipschitzGrad_quadraticObj {M P H : Matrix ι ι ℝ} (hM : M.PosDef)
    (hP : M⁻¹ = P * Pᵀ) (hH : H.PosDef) (w_star : EuclideanSpace ℝ ι) (F_star : ℝ) :
    HasMLipschitzGrad M (posDef_transpose_mul_posDef_mul hM hP hH).isHermitian.maxEigenvalue
      (quadraticObj H w_star F_star) := by
  set hPHP := posDef_transpose_mul_posDef_mul hM hP hH
  have hmax_pos : 0 < hPHP.isHermitian.maxEigenvalue :=
    hPHP.minEigenvalue_pos.trans_le hPHP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hF : ContDiff ℝ 2 (quadraticObj H w_star F_star) := contDiff_quadraticObj H w_star F_star
  have hH_symm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
  rw [hasMLipschitzGrad_iff_abs_eigenvalues_le hM hP hF hmax_pos]
  intro w i
  rw [eigenvalues_congr_eq_quad (precondHessian_quadraticObj P hH_symm w_star F_star w)
    (isHermitian_precondHessian P hF w) hPHP.isHermitian i, abs_of_pos (hPHP.eigenvalues_pos i)]
  exact hPHP.isHermitian.eigenvalues_le_maxEigenvalue i

/-- Euclidean (`M = 1`) strong convexity of `quadraticObj` with modulus `λ_min(H)` under
`H.PosDef`. -/
theorem isMStronglyConvex_one_quadraticObj {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (w_star : EuclideanSpace ℝ ι) (F_star : ℝ) :
    IsMStronglyConvex (1 : Matrix ι ι ℝ) hH.isHermitian.minEigenvalue
      (quadraticObj H w_star F_star) := by
  have hF : ContDiff ℝ 2 (quadraticObj H w_star F_star) := contDiff_quadraticObj H w_star F_star
  have hH_symm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
  rw [isMStronglyConvex_one_iff_eigenvalues_ge hF hH.minEigenvalue_pos]
  intro w i
  rw [eigenvalues_congr_eq_quad (hessianMatrix_quadraticObj hH_symm w_star F_star w)
    (isHermitian_hessianMatrix hF w) hH.isHermitian i]
  exact hH.isHermitian.minEigenvalue_le_eigenvalues i

/-- Euclidean (`M = 1`) Lipschitz gradient smoothness of `quadraticObj` with constant `λ_max(H)`
under `H.PosDef`. -/
theorem hasMLipschitzGrad_one_quadraticObj {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (w_star : EuclideanSpace ℝ ι) (F_star : ℝ) :
    HasMLipschitzGrad (1 : Matrix ι ι ℝ) hH.isHermitian.maxEigenvalue
      (quadraticObj H w_star F_star) := by
  have hmax_pos : 0 < hH.isHermitian.maxEigenvalue :=
    hH.minEigenvalue_pos.trans_le hH.isHermitian.minEigenvalue_le_maxEigenvalue
  have hF : ContDiff ℝ 2 (quadraticObj H w_star F_star) := contDiff_quadraticObj H w_star F_star
  have hH_symm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
  rw [hasMLipschitzGrad_one_iff_abs_eigenvalues_le hF hmax_pos]
  intro w i
  rw [eigenvalues_congr_eq_quad (hessianMatrix_quadraticObj hH_symm w_star F_star w)
    (isHermitian_hessianMatrix hF w) hH.isHermitian i, abs_of_pos (hH.eigenvalues_pos i)]
  exact hH.isHermitian.eigenvalues_le_maxEigenvalue i

end NonemptyQuadratic

end QuadraticObjective

/-! ### 2. Synthesized Mini-Batch Gradient Noise -/

section SynthesizedNoise

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] [DecidableEq ι]

/-- Unbiasedness of the synthesized mini-batch gradient `∇F(w) + ζ(ω)` under zero-mean
square-integrable noise `ζ`. -/
theorem integral_gradient_quadraticObj_add_noise (H : Matrix ι ι ℝ)
    (w_star w : EuclideanSpace ℝ ι) (F_star : ℝ) {ζ : Ω → EuclideanSpace ℝ ι}
    (hζ : MemLp ζ 2 μ) (hmean : ∫ ω, ζ ω ∂μ = 0) :
    ∫ ω, (gradient (quadraticObj H w_star F_star) w + ζ ω) ∂μ =
      gradient (quadraticObj H w_star F_star) w := by
  rw [integral_add (integrable_const _) (hζ.integrable one_le_two), integral_const, probReal_univ,
    one_smul, hmean, add_zero]

/-- Dual-norm `weightedVariance` of `∇F(w) + ζ(ω)` equals `tr(M⁻¹ * crossCovMatrix μ ζ ζ)` for
`M.PosDef` and square-integrable `ζ`. -/
theorem weightedVariance_gradient_quadraticObj_add_noise (H : Matrix ι ι ℝ)
    (w_star w : EuclideanSpace ℝ ι) (F_star : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {ζ : Ω → EuclideanSpace ℝ ι} (hζ : MemLp ζ 2 μ) :
    weightedVariance μ M⁻¹ (fun ω ↦ gradient (quadraticObj H w_star F_star) w + ζ ω) =
      (M⁻¹ * crossCovMatrix μ ζ ζ).trace := by
  set c := gradient (quadraticObj H w_star F_star) w
  have hcζ : MemLp (fun ω ↦ c + ζ ω) 2 μ := (memLp_const c).add hζ
  have hint_add : ∫ ω', (c + ζ ω') ∂μ = c + ∫ ω', ζ ω' ∂μ := by
    rw [integral_add (integrable_const c) (hζ.integrable one_le_two), integral_const,
      probReal_univ, one_smul]
  rw [weightedVariance_eq_integral_sub_mean hM.inv.posSemidef hcζ, hint_add]
  simp_rw [add_sub_add_left_eq_sub]
  rw [← weightedVariance_eq_integral_sub_mean hM.inv.posSemidef hζ,
    weightedVariance_inv_eq_trace_mul_crossCovMatrix hM hζ]

/-- Closed-form preconditioned noise trace `(σ ^ 2 / B_batch) * (M⁻¹ * H).trace` when
`crossCovMatrix μ ζ ζ = (σ ^ 2 / B_batch) • H`. -/
theorem weightedVariance_quadraticObj_add_noise_eq (H : Matrix ι ι ℝ)
    (w_star w : EuclideanSpace ℝ ι) (F_star : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {ζ : Ω → EuclideanSpace ℝ ι} (hζ : MemLp ζ 2 μ) {σ B_batch : ℝ}
    (hcov : crossCovMatrix μ ζ ζ = (σ ^ 2 / B_batch) • H) :
    weightedVariance μ M⁻¹ (fun ω ↦ gradient (quadraticObj H w_star F_star) w + ζ ω) =
      (σ ^ 2 / B_batch) * (M⁻¹ * H).trace := by
  rw [weightedVariance_gradient_quadraticObj_add_noise H w_star w F_star hM hζ, hcov,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Exact dual-norm second moment of the unbiased synthesized mini-batch gradient when
`∫ ζ ∂μ = 0` and `crossCovMatrix μ ζ ζ = (σ ^ 2 / B_batch) • H`. -/
theorem second_moment_quadraticObj_add_noise_eq (H : Matrix ι ι ℝ)
    (w_star w : EuclideanSpace ℝ ι) (F_star : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {ζ : Ω → EuclideanSpace ℝ ι} (hζ : MemLp ζ 2 μ) (hmean : ∫ ω, ζ ω ∂μ = 0)
    {σ B_batch : ℝ} (hcov : crossCovMatrix μ ζ ζ = (σ ^ 2 / B_batch) • H) :
    ∫ ω, Matrix.weightedNorm M⁻¹ (gradient (quadraticObj H w_star F_star) w + ζ ω) ^ 2 ∂μ =
      (σ ^ 2 / B_batch) * (M⁻¹ * H).trace +
        Matrix.weightedNorm M⁻¹ (gradient (quadraticObj H w_star F_star) w) ^ 2 := by
  rw [second_moment_eq_weightedVariance_add_sq,
    weightedVariance_quadraticObj_add_noise_eq H w_star w F_star hM hζ hcov,
    integral_gradient_quadraticObj_add_noise H w_star w F_star hζ hmean]

end SynthesizedNoise

/-! ### 3. End-to-End Spectral Deflation Bridge for `quadraticObj` -/

section SpectralDeflationBridge

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] [DecidableEq ι]

/-- Preconditioned Hessian of `quadraticObj` under
`P = spectralDeflation hH_pd.isHermitian S (fun j ↦ 1 / √(τ j))` equals
`(spectralDeflation hH_pd.isHermitian S τ)⁻¹ * H`. -/
theorem precondHessian_spectralDeflation_quadraticObj {H : Matrix ι ι ℝ} (hH_pd : H.PosDef)
    (S : Finset ι) {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i)
    (w_star : EuclideanSpace ℝ ι) (F_star : ℝ) (w : EuclideanSpace ℝ ι) :
    precondHessian (spectralDeflation hH_pd.isHermitian S (fun j ↦ 1 / Real.sqrt (τ j)))
        (quadraticObj H w_star F_star) w =
      (spectralDeflation hH_pd.isHermitian S τ)⁻¹ * H := by
  rw [precondHessian_quadraticObj _ (Matrix.isHermitian_iff_isSymm.mp hH_pd.isHermitian),
    precond_spectralDeflation_eq_inv_mul hH_pd.isHermitian S hτ]

/-- Closed-form `M⁻¹`-weighted gradient variance `(σ ^ 2 / B_batch) * ∑ i, deflatedEigenvalue ...`
under `M = spectralDeflation hH_pd.isHermitian S τ` and `Cov(ζ) = (σ ^ 2 / B_batch) • H`. -/
theorem weightedVariance_spectralDeflation_quadraticObj_add_noise_eq {H : Matrix ι ι ℝ}
    (hH_pd : H.PosDef) (S : Finset ι) {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i)
    (w_star w : EuclideanSpace ℝ ι) (F_star : ℝ) {ζ : Ω → EuclideanSpace ℝ ι} (hζ : MemLp ζ 2 μ)
    {σ B_batch : ℝ} (hcov : crossCovMatrix μ ζ ζ = (σ ^ 2 / B_batch) • H) :
    weightedVariance μ (spectralDeflation hH_pd.isHermitian S τ)⁻¹
        (fun ω ↦ gradient (quadraticObj H w_star F_star) w + ζ ω) =
      (σ ^ 2 / B_batch) * ∑ i : ι, deflatedEigenvalue hH_pd.isHermitian S τ i := by
  rw [weightedVariance_quadraticObj_add_noise_eq H w_star w F_star
    (posDef_spectralDeflation hH_pd.isHermitian S hτ) hζ hcov,
    trace_inv_spectralDeflation_mul hH_pd.isHermitian S hτ]

/-- Closed-form `M⁻¹`-weighted second moment of the unbiased synthesized gradient of
`quadraticObj` under `M = spectralDeflation hH_pd.isHermitian S τ`. -/
theorem second_moment_spectralDeflation_quadraticObj_add_noise_eq {H : Matrix ι ι ℝ}
    (hH_pd : H.PosDef) (S : Finset ι) {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i)
    (w_star w : EuclideanSpace ℝ ι) (F_star : ℝ) {ζ : Ω → EuclideanSpace ℝ ι} (hζ : MemLp ζ 2 μ)
    (hmean : ∫ ω, ζ ω ∂μ = 0) {σ B_batch : ℝ}
    (hcov : crossCovMatrix μ ζ ζ = (σ ^ 2 / B_batch) • H) :
    ∫ ω, Matrix.weightedNorm (spectralDeflation hH_pd.isHermitian S τ)⁻¹
        (gradient (quadraticObj H w_star F_star) w + ζ ω) ^ 2 ∂μ =
      (σ ^ 2 / B_batch) * (∑ i : ι, deflatedEigenvalue hH_pd.isHermitian S τ i) +
        Matrix.weightedNorm (spectralDeflation hH_pd.isHermitian S τ)⁻¹
          (gradient (quadraticObj H w_star F_star) w) ^ 2 := by
  rw [second_moment_quadraticObj_add_noise_eq H w_star w F_star
    (posDef_spectralDeflation hH_pd.isHermitian S hτ) hζ hmean hcov,
    trace_inv_spectralDeflation_mul hH_pd.isHermitian S hτ]

section NonemptyBridge

variable [Nonempty ι]

/-- Global `M`-strong convexity of `quadraticObj` under
`M = spectralDeflation hH_pd.isHermitian S τ` (`0 < τ` on `S`). -/
theorem isMStronglyConvex_spectralDeflation_quadraticObj {H : Matrix ι ι ℝ} (hH_pd : H.PosDef)
    (S : Finset ι) {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i)
    (w_star : EuclideanSpace ℝ ι) (F_star : ℝ) :
    IsMStronglyConvex (spectralDeflation hH_pd.isHermitian S τ)
      (isHermitian_precond_spectralDeflation hH_pd.isHermitian S τ).minEigenvalue
      (quadraticObj H w_star F_star) :=
  isMStronglyConvex_quadraticObj (posDef_spectralDeflation hH_pd.isHermitian S hτ)
    (spectralDeflation_sqrt_factor hH_pd.isHermitian S hτ).1 hH_pd w_star F_star

/-- Global `M`-Lipschitz gradient smoothness of `quadraticObj` under
`M = spectralDeflation hH_pd.isHermitian S τ` (`0 < τ` on `S`). -/
theorem hasMLipschitzGrad_spectralDeflation_quadraticObj {H : Matrix ι ι ℝ} (hH_pd : H.PosDef)
    (S : Finset ι) {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i)
    (w_star : EuclideanSpace ℝ ι) (F_star : ℝ) :
    HasMLipschitzGrad (spectralDeflation hH_pd.isHermitian S τ)
      (isHermitian_precond_spectralDeflation hH_pd.isHermitian S τ).maxEigenvalue
      (quadraticObj H w_star F_star) :=
  hasMLipschitzGrad_quadraticObj (posDef_spectralDeflation hH_pd.isHermitian S hτ)
    (spectralDeflation_sqrt_factor hH_pd.isHermitian S hτ).1 hH_pd w_star F_star

/-- Joint spectral deflation characterization for `quadraticObj`: with
`M = spectralDeflation hH_pd.isHermitian S τ` and
`P = spectralDeflation hH_pd.isHermitian S (fun i ↦ 1 / √(τ i))`, `M⁻¹ = P * Pᵀ` holds alongside
`M`-strong convexity, `M`-smoothness, and `M⁻¹`-weighted gradient variance. -/
theorem spectralDeflation_quadraticObj_bridge {H : Matrix ι ι ℝ} (hH_pd : H.PosDef)
    (S : Finset ι) {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i)
    (w_star w : EuclideanSpace ℝ ι) (F_star : ℝ) {ζ : Ω → EuclideanSpace ℝ ι} (hζ : MemLp ζ 2 μ)
    {σ B_batch : ℝ} (hcov : crossCovMatrix μ ζ ζ = (σ ^ 2 / B_batch) • H) :
    let M := spectralDeflation hH_pd.isHermitian S τ
    let P := spectralDeflation hH_pd.isHermitian S (fun i ↦ 1 / Real.sqrt (τ i))
    M⁻¹ = P * Pᵀ ∧
      IsMStronglyConvex M
        (isHermitian_precond_spectralDeflation hH_pd.isHermitian S τ).minEigenvalue
        (quadraticObj H w_star F_star) ∧
      HasMLipschitzGrad M
        (isHermitian_precond_spectralDeflation hH_pd.isHermitian S τ).maxEigenvalue
        (quadraticObj H w_star F_star) ∧
      weightedVariance μ M⁻¹ (fun ω ↦ gradient (quadraticObj H w_star F_star) w + ζ ω) =
        (σ ^ 2 / B_batch) * ∑ i : ι, deflatedEigenvalue hH_pd.isHermitian S τ i :=
  ⟨(spectralDeflation_sqrt_factor hH_pd.isHermitian S hτ).1,
    isMStronglyConvex_spectralDeflation_quadraticObj hH_pd S hτ w_star F_star,
    hasMLipschitzGrad_spectralDeflation_quadraticObj hH_pd S hτ w_star F_star,
    weightedVariance_spectralDeflation_quadraticObj_add_noise_eq hH_pd S hτ w_star w F_star
      hζ hcov⟩

end NonemptyBridge

end SpectralDeflationBridge

end Papers.arxiv_2511_19716
