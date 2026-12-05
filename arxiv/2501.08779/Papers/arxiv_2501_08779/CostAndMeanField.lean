module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sydney Vernon, Eviatar Bach, Oliver R. A.
   Dunbar, "Nesterov Acceleration for Ensemble Kalman Inversion and Variants", arXiv:2501.08779v2,
   https://arxiv.org/abs/2501.08779v2, DOI: https://doi.org/10.1016/j.jcp.2025.114063. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Ensemble Kalman Inversion Cost, Linearization, Affine Invariance, and Mean-Field Flows

This module formalizes the continuous-time inverse problem formulation, Gaussian negative
log-likelihood cost, population cross-covariance linearization, covariance-preconditioned
gradient flow, affine invariance, and mean-field Nesterov-accelerated ensemble Kalman inversion
dynamics from Sections 1 and 2 of Vernon, Bach, and Dunbar (`arXiv:2501.08779v2`,
`Revised_Manuscript.tex`).

## Main declarations

* **Inverse problem cost and Gaussian log-likelihood**:
  `Papers.arxiv_2501_08779.ekiCost`, `Papers.arxiv_2501_08779.ekiCost_def`,
  `Papers.arxiv_2501_08779.ekiCost_apply`,
  `Papers.arxiv_2501_08779.observation_law_eq_multivariateGaussian`,
  `Papers.arxiv_2501_08779.ekiCost_nonneg`,
  `Papers.arxiv_2501_08779.ekiCost_eq_zero_iff`,
  `Papers.arxiv_2501_08779.neg_log_multivariateGaussianPDFReal_eq_ekiCost_add`,
  `Papers.arxiv_2501_08779.isMinOn_neg_log_likelihood_iff_isMinOn_ekiCost`,
  `Papers.arxiv_2501_08779.isMaxOn_multivariateGaussianPDFReal_iff_isMinOn_ekiCost`.
* **Fréchet derivative and gradient of the misfit cost**:
  `Papers.arxiv_2501_08779.hasFDerivAt_ekiCost`,
  `Papers.arxiv_2501_08779.hasFDerivAt_ekiCost_of_posDef`,
  `Papers.arxiv_2501_08779.hasGradientAt_ekiCost`,
  `Papers.arxiv_2501_08779.hasGradientAt_ekiCost_of_posDef`,
  `Papers.arxiv_2501_08779.neg_gradient_ekiCost`,
  `Papers.arxiv_2501_08779.neg_gradient_ekiCost_of_posDef`,
  `Papers.arxiv_2501_08779.neg_gradient_ekiCost_of_matrix`,
  `Papers.arxiv_2501_08779.neg_gradient_ekiCost_of_toEuclideanCLM`,
  `Papers.arxiv_2501_08779.neg_gradient_ekiCost_affine`.
* **Population cross-covariance and small-second-derivative linearization**:
  `Papers.arxiv_2501_08779.crossCovMatrix`, `Papers.arxiv_2501_08779.crossCovMatrix_def`,
  `Papers.arxiv_2501_08779.crossCovMatrix_apply`,
  `Papers.arxiv_2501_08779.crossCovMatrix_id_eq_covMatrix`,
  `Papers.arxiv_2501_08779.crossCovMatrix_affine`,
  `Papers.arxiv_2501_08779.inner_crossCovMatrix_sub_covMatrix_fderiv_eq`,
  `Papers.arxiv_2501_08779.abs_inner_crossCovMatrix_sub_covMatrix_fderiv_le`,
  `Papers.arxiv_2501_08779.abs_inner_crossCovMatrix_sub_covMatrix_fderiv_le_of_memLp`.
* **Covariance-preconditioned flows, affine invariance, and mean-field Nesterov EKI**:
  `Papers.arxiv_2501_08779.covPrecondGradDrift`, `Papers.arxiv_2501_08779.meanFieldEkiDrift`,
  `Papers.arxiv_2501_08779.meanFieldEkiDrift_eq_covPrecondGradDrift_of_affine`,
  `Papers.arxiv_2501_08779.covMatrix_map_affine`,
  `Papers.arxiv_2501_08779.covPrecondGradDrift_comp_affine`,
  `Papers.arxiv_2501_08779.IsCovPrecondGradFlow`,
  `Papers.arxiv_2501_08779.isCovPrecondGradFlow_comp_affine_iff`,
  `Papers.arxiv_2501_08779.IsMeanFieldEKI`,
  `Papers.arxiv_2501_08779.isMeanFieldEKI_iff_isCovPrecondGradFlow_of_affine`,
  `Papers.arxiv_2501_08779.IsCovPrecondNesterovFlow`,
  `Papers.arxiv_2501_08779.isCovPrecondNesterovFlow_comp_affine_iff`,
  `Papers.arxiv_2501_08779.IsMeanFieldNesterovEKI`,
  `Papers.arxiv_2501_08779.isMeanFieldNesterovEKI_iff_isCovPrecondNesterovFlow_of_affine`.
* **Two-dimensional Gaussian domain witnesses**:
  `Papers.arxiv_2501_08779.witnessNoiseCov`, `Papers.arxiv_2501_08779.posDef_witnessNoiseCov`,
  `Papers.arxiv_2501_08779.witnessGaussianLaw`,
  `Papers.arxiv_2501_08779.witnessNonlinearModel`,
  `Papers.arxiv_2501_08779.witnessGL`, `Papers.arxiv_2501_08779.witnessTrajectory`,
  `Papers.arxiv_2501_08779.witness_fin2_joint_satisfaction`.

## Source correspondence

* `\label{eq:ip}` (additive Gaussian observation model $y = \mathcal{G}(u^*) + \eta$,
  $\eta \sim \mathcal{N}(0, \Gamma)$):
  `Papers.arxiv_2501_08779.observation_law_eq_multivariateGaussian`.
* `\label{eq:cost}` (quadratic misfit cost $\mathcal{J}(u)$, exact Gaussian negative
  log-likelihood up to the $u$-independent log-normalization constant, and maximum-likelihood
  equivalence): `Papers.arxiv_2501_08779.ekiCost`, `Papers.arxiv_2501_08779.ekiCost_nonneg`,
  `Papers.arxiv_2501_08779.ekiCost_eq_zero_iff`,
  `Papers.arxiv_2501_08779.neg_log_multivariateGaussianPDFReal_eq_ekiCost_add`,
  `Papers.arxiv_2501_08779.isMinOn_neg_log_likelihood_iff_isMinOn_ekiCost`,
  `Papers.arxiv_2501_08779.isMaxOn_multivariateGaussianPDFReal_iff_isMinOn_ekiCost`.
* `\label{eq:grad}` (negative gradient identity
  $-\nabla\mathcal{J}(u) = (d\mathcal{G}/du)^\top \Gamma^{-1}(y - \mathcal{G}(u))$):
  `Papers.arxiv_2501_08779.hasFDerivAt_ekiCost`, `Papers.arxiv_2501_08779.hasGradientAt_ekiCost`,
  `Papers.arxiv_2501_08779.neg_gradient_ekiCost`,
  `Papers.arxiv_2501_08779.neg_gradient_ekiCost_of_matrix`,
  `Papers.arxiv_2501_08779.neg_gradient_ekiCost_of_toEuclideanCLM`.
* `\label{eq:grad_approx}` (population cross-covariance $C^{u\mathcal{G}}$, exactness for affine
  forward maps, and quantitative $O(\|D^2\mathcal{G}\|)$ remainder bound):
  `Papers.arxiv_2501_08779.crossCovMatrix`,
  `Papers.arxiv_2501_08779.crossCovMatrix_id_eq_covMatrix`,
  `Papers.arxiv_2501_08779.crossCovMatrix_affine`,
  `Papers.arxiv_2501_08779.inner_crossCovMatrix_sub_covMatrix_fderiv_eq`,
  `Papers.arxiv_2501_08779.abs_inner_crossCovMatrix_sub_covMatrix_fderiv_le`.
* `\label{eq:grad_flow}` and `\label{eq:mf_eki}` (covariance-preconditioned gradient flow,
  mean-field EKI, and affine invariance): `Papers.arxiv_2501_08779.covPrecondGradDrift`,
  `Papers.arxiv_2501_08779.meanFieldEkiDrift`,
  `Papers.arxiv_2501_08779.meanFieldEkiDrift_eq_covPrecondGradDrift_of_affine`,
  `Papers.arxiv_2501_08779.covMatrix_map_affine`,
  `Papers.arxiv_2501_08779.covPrecondGradDrift_comp_affine`,
  `Papers.arxiv_2501_08779.IsCovPrecondGradFlow`,
  `Papers.arxiv_2501_08779.isCovPrecondGradFlow_comp_affine_iff`,
  `Papers.arxiv_2501_08779.IsMeanFieldEKI`,
  `Papers.arxiv_2501_08779.isMeanFieldEKI_iff_isCovPrecondGradFlow_of_affine`.
* `\label{eq:nesterov}` and `\label{eq:nesterov_eki}` (covariance-preconditioned Nesterov flow,
  trajectory-level affine invariance, and mean-field Nesterov-accelerated EKI):
  `Papers.arxiv_2501_08779.IsCovPrecondNesterovFlow`,
  `Papers.arxiv_2501_08779.isCovPrecondNesterovFlow_comp_affine_iff`,
  `Papers.arxiv_2501_08779.IsMeanFieldNesterovEKI`,
  `Papers.arxiv_2501_08779.isMeanFieldNesterovEKI_iff_isCovPrecondNesterovFlow_of_affine`.
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_08779

/-! ### 1. Inverse problem, quadratic misfit cost, and Gaussian log-likelihood -/

section CostAndLikelihood

/-- The ensemble Kalman inversion quadratic data-misfit cost
$\mathcal{J}(u) = \frac{1}{2}\langle y - \mathcal{G}(u), \Gamma^{-1}(y - \mathcal{G}(u))\rangle$
associated with forward model `G`, observation noise covariance `Γ`, and data `y`. -/
def ekiCost {d k : Type*} [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : EuclideanSpace ℝ d) : ℝ :=
  (1 / 2 : ℝ) * ⟪y - G u, Γ⁻¹.toEuclideanLin (y - G u)⟫_ℝ

/-- Function-level defining equation for `Optimization.ekiCost`. -/
theorem ekiCost_def {d k : Type*} [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) :
    ekiCost G Γ y = fun u ↦ (1 / 2 : ℝ) * ⟪y - G u, Γ⁻¹.toEuclideanLin (y - G u)⟫_ℝ := rfl

@[simp, grind =]
theorem ekiCost_apply {d k : Type*} [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : EuclideanSpace ℝ d) :
    ekiCost G Γ y u = (1 / 2 : ℝ) * ⟪y - G u, Γ⁻¹.toEuclideanLin (y - G u)⟫_ℝ := rfl

/-- Under the additive Gaussian observation model $y = \mathcal{G}(u^*) + \eta$ with
$\eta \sim \mathcal{N}(0, \Gamma)$ for positive-semidefinite $\Gamma$, the observation $y$ has
law $\mathcal{N}(\mathcal{G}(u^*), \Gamma)$. -/
theorem observation_law_eq_multivariateGaussian {d k : Type*} [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosSemidef)
    (uStar : EuclideanSpace ℝ d) :
    (multivariateGaussian 0 Γ).map (fun η ↦ G uStar + η) =
      multivariateGaussian (G uStar) Γ := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian 0 hΓ (G uStar) 1
  simp only [one_smul, smul_zero, add_zero, one_pow] at h
  exact h

private lemma inner_toEuclideanLin_eq_dotProduct {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k ℝ) (z : EuclideanSpace ℝ k) :
    ⟪z, M.toEuclideanLin z⟫_ℝ = star z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The EKI misfit cost is nonnegative whenever the noise covariance `Γ` is positive
semidefinite. -/
theorem ekiCost_nonneg_of_posSemidef {d k : Type*} [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosSemidef)
    (y : EuclideanSpace ℝ k) (u : EuclideanSpace ℝ d) :
    0 ≤ ekiCost G Γ y u := by
  rw [ekiCost_apply, inner_toEuclideanLin_eq_dotProduct]
  exact mul_nonneg (by norm_num) (hΓ.inv.dotProduct_mulVec_nonneg (y - G u).ofLp)

/-- The EKI misfit cost is nonnegative whenever the noise covariance `Γ` is positive definite. -/
theorem ekiCost_nonneg {d k : Type*} [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ k) (u : EuclideanSpace ℝ d) :
    0 ≤ ekiCost G Γ y u :=
  ekiCost_nonneg_of_posSemidef G hΓ.posSemidef y u

/-- For positive-definite noise covariance `Γ`, the EKI misfit cost vanishes at `u` if and only
if `G u = y`. -/
theorem ekiCost_eq_zero_iff {d k : Type*} [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ k) (u : EuclideanSpace ℝ d) :
    ekiCost G Γ y u = 0 ↔ G u = y := by
  constructor
  · intro h0
    by_contra hne
    have hsub : (y - G u).ofLp ≠ 0 := by
      intro hlp
      apply hne
      exact (sub_eq_zero.mp (WithLp.ofLp_injective 2 hlp)).symm
    have hpos : 0 < ekiCost G Γ y u := by
      rw [ekiCost_apply, inner_toEuclideanLin_eq_dotProduct]
      exact mul_pos (by norm_num) (hΓ.inv.dotProduct_mulVec_pos hsub)
    linarith
  · intro hGu
    simp [hGu]

/-- For positive-definite `Γ`, the negative log-density of $\mathcal{N}(\mathcal{G}(u), \Gamma)$
at `y` equals `ekiCost G Γ y u` plus the $u$-independent Gaussian log-normalization constant
$\frac{k}{2}\log(2\pi) + \frac{1}{2}\log\det\Gamma$. -/
theorem neg_log_multivariateGaussianPDFReal_eq_ekiCost_add {d k : Type*}
    [Fintype k] [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ k) (u : EuclideanSpace ℝ d) :
    -Real.log (TauCeti.Probability.multivariateGaussianPDFReal (G u) Γ y) =
      ekiCost G Γ y u + ((Fintype.card k : ℝ) / 2) * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * Real.log Γ.det := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet : 0 < Γ.det := hΓ.det_pos
  have ha : 0 < (2 * Real.pi) ^ (-(Fintype.card k : ℝ) / 2) := Real.rpow_pos_of_pos h2pi _
  have hb : 0 < Γ.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet _
  have hc : 0 < Real.exp (-⟪y - G u, Γ⁻¹.toEuclideanLin (y - G u)⟫_ℝ / 2) := Real.exp_pos _
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, ekiCost_apply]
  dsimp only
  rw [Real.log_mul (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne',
    Real.log_rpow h2pi, Real.log_rpow hdet, Real.log_exp]
  ring

/-- Minimizing the Gaussian negative log-likelihood over all parameters `u` is equivalent to
minimizing `ekiCost G Γ y` when `Γ` is positive definite. -/
theorem isMinOn_neg_log_likelihood_iff_isMinOn_ekiCost {d k : Type*}
    [Fintype k] [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ k) (uStar : EuclideanSpace ℝ d) :
    IsMinOn (fun u ↦ -Real.log (TauCeti.Probability.multivariateGaussianPDFReal (G u) Γ y))
        Set.univ uStar ↔
      IsMinOn (ekiCost G Γ y) Set.univ uStar := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    neg_log_multivariateGaussianPDFReal_eq_ekiCost_add G hΓ y]
  exact forall_congr' fun u ↦ by constructor <;> intro h <;> linarith

/-- Maximizing the Gaussian likelihood density $\mathbb{P}(y \mid u)$ over all parameters `u` is
equivalent to minimizing `ekiCost G Γ y` when `Γ` is positive definite. -/
theorem isMaxOn_multivariateGaussianPDFReal_iff_isMinOn_ekiCost {d k : Type*}
    [Fintype k] [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ k) (uStar : EuclideanSpace ℝ d) :
    IsMaxOn (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal (G u) Γ y)
        Set.univ uStar ↔
      IsMinOn (ekiCost G Γ y) Set.univ uStar := by
  rw [← isMinOn_neg_log_likelihood_iff_isMinOn_ekiCost G hΓ y uStar]
  simp only [IsMaxOn, IsMaxFilter, IsMinOn, IsMinFilter, Filter.eventually_principal,
    Set.mem_univ, forall_true_left]
  refine forall_congr' fun u ↦ ?_
  have hp_u := TauCeti.Probability.multivariateGaussianPDFReal_pos hΓ.det_pos (G u) y
  have hp_s := TauCeti.Probability.multivariateGaussianPDFReal_pos hΓ.det_pos (G uStar) y
  rw [← Real.log_le_log_iff hp_u hp_s]
  exact neg_le_neg_iff.symm

end CostAndLikelihood

/-! ### 2. Exact Fréchet derivative and gradient of the misfit cost -/

section CostGradient

private lemma inner_toEuclideanLin_symm_comm {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℝ} (hM : M.IsSymm) (v w : EuclideanSpace ℝ k) :
    ⟪v, M.toEuclideanLin w⟫_ℝ = ⟪M.toEuclideanLin v, w⟫_ℝ := by
  have hH : Mᴴ = M := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM.eq
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH]

/-- Fréchet derivative of `ekiCost G Γ y` at `u` for any symmetric `Γ` and any forward model `G`
with Fréchet derivative `G'` at `u`. -/
theorem hasFDerivAt_ekiCost {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k}
    {G' : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ k}
    {Γ : Matrix k k ℝ} (hΓ : Γ.IsSymm) (y : EuclideanSpace ℝ k) {u : EuclideanSpace ℝ d}
    (hG : HasFDerivAt G G' u) :
    HasFDerivAt (ekiCost G Γ y)
      (toDual ℝ (EuclideanSpace ℝ d) (-(G'.adjoint (Γ⁻¹.toEuclideanLin (y - G u))))) u := by
  let L : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ k := Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹
  have hsub : HasFDerivAt (fun v ↦ y - G v) (-G') u := hG.const_sub y
  have hLsub : HasFDerivAt (fun v ↦ L (y - G v)) (L.comp (-G')) u :=
    L.hasFDerivAt.comp u hsub
  have hinner := hsub.inner (𝕜 := ℝ) hLsub
  have hscale := hinner.const_mul (1 / 2 : ℝ)
  have heq : ekiCost G Γ y = fun v ↦ (1 / 2 : ℝ) * ⟪y - G v, L (y - G v)⟫_ℝ := by
    ext v
    simp [ekiCost_apply, L]
  have hΓinv_symm : Γ⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hΓ.eq]
  rw [heq]
  refine hscale.congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, neg_apply, map_neg, smul_eq_mul, inner_neg_right, inner_neg_left,
    toDual_apply_apply, L, Matrix.toEuclideanCLM_apply]
  rw [inner_toEuclideanLin_symm_comm hΓinv_symm (y - G u) (G' h),
    real_inner_comm (Γ⁻¹.toEuclideanLin (y - G u)) (G' h),
    ContinuousLinearMap.adjoint_inner_left]
  ring

/-- Fréchet derivative of `ekiCost G Γ y` at `u` when `Γ` is positive definite. -/
theorem hasFDerivAt_ekiCost_of_posDef {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k}
    {G' : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ k}
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ k) {u : EuclideanSpace ℝ d}
    (hG : HasFDerivAt G G' u) :
    HasFDerivAt (ekiCost G Γ y)
      (toDual ℝ (EuclideanSpace ℝ d) (-(G'.adjoint (Γ⁻¹.toEuclideanLin (y - G u))))) u :=
  hasFDerivAt_ekiCost (Matrix.isHermitian_iff_isSymm.mp hΓ.isHermitian) y hG

/-- Gradient of `ekiCost G Γ y` at `u` for symmetric `Γ` and Fréchet derivative `G'`. -/
theorem hasGradientAt_ekiCost {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k}
    {G' : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ k}
    {Γ : Matrix k k ℝ} (hΓ : Γ.IsSymm) (y : EuclideanSpace ℝ k) {u : EuclideanSpace ℝ d}
    (hG : HasFDerivAt G G' u) :
    HasGradientAt (ekiCost G Γ y) (-(G'.adjoint (Γ⁻¹.toEuclideanLin (y - G u)))) u :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_ekiCost hΓ y hG)

/-- Gradient of `ekiCost G Γ y` at `u` when `Γ` is positive definite. -/
theorem hasGradientAt_ekiCost_of_posDef {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k}
    {G' : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ k}
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ k) {u : EuclideanSpace ℝ d}
    (hG : HasFDerivAt G G' u) :
    HasGradientAt (ekiCost G Γ y) (-(G'.adjoint (Γ⁻¹.toEuclideanLin (y - G u)))) u :=
  hasGradientAt_ekiCost (Matrix.isHermitian_iff_isSymm.mp hΓ.isHermitian) y hG

/-- Exact negative gradient identity
$-\nabla\mathcal{J}(u) = (d\mathcal{G}/du)^* \Gamma^{-1}(y - \mathcal{G}(u))$ for symmetric `Γ`. -/
theorem neg_gradient_ekiCost {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k}
    {G' : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ k}
    {Γ : Matrix k k ℝ} (hΓ : Γ.IsSymm) (y : EuclideanSpace ℝ k) {u : EuclideanSpace ℝ d}
    (hG : HasFDerivAt G G' u) :
    -gradient (ekiCost G Γ y) u = G'.adjoint (Γ⁻¹.toEuclideanLin (y - G u)) := by
  rw [(hasGradientAt_ekiCost hΓ y hG).gradient, neg_neg]

/-- Exact negative gradient identity for positive-definite `Γ`. -/
theorem neg_gradient_ekiCost_of_posDef {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k}
    {G' : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ k}
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ k) {u : EuclideanSpace ℝ d}
    (hG : HasFDerivAt G G' u) :
    -gradient (ekiCost G Γ y) u = G'.adjoint (Γ⁻¹.toEuclideanLin (y - G u)) :=
  neg_gradient_ekiCost (Matrix.isHermitian_iff_isSymm.mp hΓ.isHermitian) y hG

private lemma adjoint_toContinuousLinearMap_toEuclideanLin {d k : Type*}
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    (A : Matrix k d ℝ) (w : EuclideanSpace ℝ k) :
    (A.toEuclideanLin.toContinuousLinearMap).adjoint w = Aᵀ.toEuclideanLin w := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap',
    ← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Rectangular matrix Jacobian specialization of `-gradient (ekiCost G Γ y) u`: when `G` has
Fréchet derivative `A.toEuclideanLin.toContinuousLinearMap` at `u` for `A : Matrix k d ℝ`,
`-gradient (ekiCost G Γ y) u = (Aᵀ * Γ⁻¹).toEuclideanLin (y - G u)`. -/
theorem neg_gradient_ekiCost_of_matrix {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k}
    (A : Matrix k d ℝ) {Γ : Matrix k k ℝ} (hΓ : Γ.IsSymm)
    (y : EuclideanSpace ℝ k) {u : EuclideanSpace ℝ d}
    (hG : HasFDerivAt G A.toEuclideanLin.toContinuousLinearMap u) :
    -gradient (ekiCost G Γ y) u = (Aᵀ * Γ⁻¹).toEuclideanLin (y - G u) := by
  rw [neg_gradient_ekiCost hΓ y hG, adjoint_toContinuousLinearMap_toEuclideanLin]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Square matrix Jacobian specialization of `-gradient (ekiCost G Γ y) u` when
`G' = Matrix.toEuclideanCLM (𝕜 := ℝ) A`. -/
theorem neg_gradient_ekiCost_of_toEuclideanCLM {d : Type*} [Fintype d] [DecidableEq d]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ d} (A : Matrix d d ℝ)
    {Γ : Matrix d d ℝ} (hΓ : Γ.IsSymm) (y u : EuclideanSpace ℝ d)
    (hG : HasFDerivAt G (Matrix.toEuclideanCLM (𝕜 := ℝ) A) u) :
    -gradient (ekiCost G Γ y) u = (Aᵀ * Γ⁻¹).toEuclideanLin (y - G u) := by
  have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) A = A.toEuclideanLin.toContinuousLinearMap := by
    ext v
    simp
  exact neg_gradient_ekiCost_of_matrix A hΓ y (hclm ▸ hG)

/-- Closed-form negative gradient of `ekiCost` for an affine forward map
`u ↦ A.toEuclideanLin u + b`. -/
theorem neg_gradient_ekiCost_affine {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (A : Matrix k d ℝ) (b : EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.IsSymm) (y : EuclideanSpace ℝ k) (u : EuclideanSpace ℝ d) :
    -gradient (ekiCost (fun v ↦ A.toEuclideanLin v + b) Γ y) u =
      (Aᵀ * Γ⁻¹).toEuclideanLin (y - (A.toEuclideanLin u + b)) := by
  let T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ k := A.toEuclideanLin.toContinuousLinearMap
  have hG : HasFDerivAt (fun v ↦ A.toEuclideanLin v + b) T u := by
    simpa [T] using T.hasFDerivAt.add_const b
  exact neg_gradient_ekiCost_of_matrix A hΓ y hG

end CostGradient

/-! ### 3. Population cross-covariance and small-second-derivative linearization -/

section CrossCovariance

/-- The population parameter-to-observation cross-covariance matrix
$C^{u\mathcal{G}}_{ij} = \int (u_i - (\int z\,d\mu)_i)
(\mathcal{G}(u)_j - (\int \mathcal{G}(z)\,d\mu)_j)\,d\mu(u)$. -/
def crossCovMatrix {d k : Type*} [Fintype d] [Fintype k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (μ : Measure (EuclideanSpace ℝ d)) : Matrix d k ℝ :=
  fun i j ↦ ∫ u, (u i - (∫ z, z ∂μ) i) * (G u j - (∫ z, G z ∂μ) j) ∂μ

/-- Matrix-level defining equation for `Optimization.crossCovMatrix`. -/
theorem crossCovMatrix_def {d k : Type*} [Fintype d] [Fintype k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (μ : Measure (EuclideanSpace ℝ d)) :
    crossCovMatrix G μ =
      fun i j ↦ ∫ u, (u i - (∫ z, z ∂μ) i) * (G u j - (∫ z, G z ∂μ) j) ∂μ := rfl

@[simp, grind =]
theorem crossCovMatrix_apply {d k : Type*} [Fintype d] [Fintype k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (μ : Measure (EuclideanSpace ℝ d)) (i : d) (j : k) :
    crossCovMatrix G μ i j =
      ∫ u, (u i - (∫ z, z ∂μ) i) * (G u j - (∫ z, G z ∂μ) j) ∂μ := rfl

private lemma eval_bochner_integral_euclidean {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ ι}
    (hf : Integrable f μ) (i : ι) :
    (∫ ω, f ω ∂μ) i = ∫ ω, f ω i ∂μ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf).symm

/-- For a probability measure `μ` with finite second moment, the cross-covariance of the identity
map coincides with `TauCeti.covMatrix μ`. -/
theorem crossCovMatrix_id_eq_covMatrix {d : Type*} [Fintype d]
    (μ : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    crossCovMatrix id μ = TauCeti.covMatrix μ := by
  have hint : Integrable (fun z ↦ z) μ := hμ.integrable one_le_two
  refine Matrix.ext fun i j ↦ ?_
  rw [crossCovMatrix_apply, TauCeti.covMatrix_apply, covariance]
  simp only [id_eq]
  rw [eval_bochner_integral_euclidean hint i, eval_bochner_integral_euclidean hint j]

/-- For an affine forward map `u ↦ A.toEuclideanLin u + b` and a probability measure `μ` with
finite second moment, $C^{u\mathcal{G}} = C^{uu} A^\top$ holds with zero linearization error. -/
theorem crossCovMatrix_affine {d k : Type*} [Fintype d] [DecidableEq d] [Fintype k]
    (A : Matrix k d ℝ) (b : EuclideanSpace ℝ k)
    (μ : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    crossCovMatrix (fun u ↦ A.toEuclideanLin u + b) μ = TauCeti.covMatrix μ * Aᵀ := by
  set m := ∫ z, z ∂μ
  let T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ k := A.toEuclideanLin.toContinuousLinearMap
  have hint : Integrable (fun z ↦ z) μ := hμ.integrable one_le_two
  have hm_coord (i : d) : m i = ∫ z, z i ∂μ := eval_bochner_integral_euclidean hint i
  have hmeanG : ∫ z, A.toEuclideanLin z + b ∂μ = A.toEuclideanLin m + b := by
    have hT_int : Integrable (fun z ↦ T z) μ := T.integrable_comp hint
    rw [show (fun z ↦ A.toEuclideanLin z + b) = fun z ↦ T z + b from rfl,
      integral_add hT_int (integrable_const b),
      T.integral_comp_comm hint, integral_const, probReal_univ, one_smul]
    rfl
  have hcoord_mem (l : d) : MemLp (fun u : EuclideanSpace ℝ d ↦ u l - m l) 2 μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) l).comp_memLp' hμ).sub (memLp_const _)
  refine Matrix.ext fun i j ↦ ?_
  rw [crossCovMatrix_apply, hmeanG]
  have hpt (u : EuclideanSpace ℝ d) :
      (u i - m i) * ((A.toEuclideanLin u + b) j - (A.toEuclideanLin m + b) j) =
        ∑ l : d, ((u i - m i) * (u l - m l)) * A j l := by
    have hlin : (A.toEuclideanLin u + b) j - (A.toEuclideanLin m + b) j =
        (A.toEuclideanLin (u - m)) j := by
      rw [← PiLp.sub_apply, add_sub_add_right_eq_sub, ← map_sub]
    rw [hlin]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [show (fun u ↦ (u i - m i) * ((A.toEuclideanLin u + b) j - (A.toEuclideanLin m + b) j)) =
      fun u ↦ ∑ l : d, ((u i - m i) * (u l - m l)) * A j l from funext hpt]
  have hint_term (l : d) :
      Integrable (fun u : EuclideanSpace ℝ d ↦ ((u i - m i) * (u l - m l)) * A j l) μ :=
    ((hcoord_mem i).integrable_mul (hcoord_mem l)).mul_const (A j l)
  rw [integral_finsetSum Finset.univ fun l _ ↦ hint_term l, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.transpose_apply, integral_mul_const, TauCeti.covMatrix_apply, covariance,
    hm_coord i, hm_coord l]

private lemma quadratic_taylor_remainder_bound {d k : Type*} [Fintype d] [Fintype k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} (hG : ContDiff ℝ 2 G)
    {M : ℝ} (hM : ∀ u, ‖fderiv ℝ (fderiv ℝ G) u‖ ≤ M)
    (m u : EuclideanSpace ℝ d) :
    ‖G u - G m - fderiv ℝ G m (u - m)‖ ≤ (M / 2) * ‖u - m‖ ^ 2 := by
  have hG1_cd : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (m := 1) (by norm_num)
  have hG1_diff : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hG2_diff : Differentiable ℝ (fderiv ℝ G) := hG1_cd.differentiable one_ne_zero
  have hlip_fderiv : ∀ x z : EuclideanSpace ℝ d, ‖fderiv ℝ G x - fderiv ℝ G z‖ ≤ M * ‖x - z‖ := by
    intro x z
    exact convex_univ.norm_image_sub_le_of_norm_fderivWithin_le hG2_diff.differentiableOn
      (fun y _ ↦ by rw [fderivWithin_univ]; exact hM y) (mem_univ z) (mem_univ x)
  let γ : ℝ → EuclideanSpace ℝ d := fun t ↦ m + t • (u - m)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (u - m) t := fun t ↦
    (((hasDerivAt_id' t).smul_const (u - m)).const_add m).congr_deriv (one_smul _ _)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ G (γ s) - s • fderiv ℝ G m (u - m))
        ((fderiv ℝ G (γ t) - fderiv ℝ G m) (u - m)) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ G (γ s)) (fderiv ℝ G (γ t) (u - m)) t :=
      (hG1_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have h2 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ G m (u - m)) (fderiv ℝ G m (u - m)) t :=
      ((hasDerivAt_id' t).smul_const (fderiv ℝ G m (u - m))).congr_deriv (one_smul _ _)
    exact (h1.fun_sub h2).congr_deriv (sub_apply _ _ _).symm
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (fderiv ℝ G (γ t) - fderiv ℝ G m) (u - m)) volume 0 1 := by
    have hcont : Continuous (fun t : ℝ ↦ (fderiv ℝ G (γ t) - fderiv ℝ G m) (u - m)) :=
      (((hG1_cd.continuous.comp (by fun_prop)).sub continuous_const).clm_apply continuous_const)
    exact hcont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hval : (G (γ 1) - (1 : ℝ) • fderiv ℝ G m (u - m)) -
      (G (γ 0) - (0 : ℝ) • fderiv ℝ G m (u - m)) = G u - G m - fderiv ℝ G m (u - m) := by
    simp [γ]
    abel
  rw [hval] at hftc
  rw [← hftc]
  have hbound : ‖∫ t in (0 : ℝ)..1, (fderiv ℝ G (γ t) - fderiv ℝ G m) (u - m)‖ ≤
      ∫ t in (0 : ℝ)..1, M * t * ‖u - m‖ ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((by fun_prop : Continuous fun t : ℝ ↦ M * t * ‖u - m‖ ^ 2).intervalIntegrable 0 1)
    filter_upwards with t ht
    calc ‖(fderiv ℝ G (γ t) - fderiv ℝ G m) (u - m)‖
        ≤ ‖fderiv ℝ G (γ t) - fderiv ℝ G m‖ * ‖u - m‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖γ t - m‖) * ‖u - m‖ :=
          mul_le_mul_of_nonneg_right (hlip_fderiv (γ t) m) (norm_nonneg _)
      _ = M * t * ‖u - m‖ ^ 2 := by
          have ht0 : 0 ≤ t := ht.1.le
          simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
          ring
  refine hbound.trans_eq ?_
  calc ∫ t in (0 : ℝ)..1, M * t * ‖u - m‖ ^ 2
      = (M * ‖u - m‖ ^ 2) * ∫ t in (0 : ℝ)..1, t := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1 with t
        ring
    _ = (M / 2) * ‖u - m‖ ^ 2 := by
        rw [integral_id]
        ring

private lemma memLp_three_of_integrable_norm_cube {d : Type*} [Fintype d]
    {μ : Measure (EuclideanSpace ℝ d)} (hμ : Integrable (fun u ↦ ‖u‖ ^ 3) μ) :
    MemLp id 3 μ := by
  rw [← integrable_norm_rpow_iff aestronglyMeasurable_id (by norm_num) (by norm_num)]
  simpa using hμ

private lemma abs_inner_taylor_remainder_le {d k : Type*} [Fintype d] [Fintype k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} (hG : ContDiff ℝ 2 G)
    {M : ℝ} (hM : ∀ u, ‖fderiv ℝ (fderiv ℝ G) u‖ ≤ M)
    (m v : EuclideanSpace ℝ d) (w : EuclideanSpace ℝ k) (u : EuclideanSpace ℝ d) :
    |⟪v, u - m⟫_ℝ * ⟪w, G u - G m - fderiv ℝ G m (u - m)⟫_ℝ| ≤
      ((M / 2) * ‖v‖ * ‖w‖) * ‖u - m‖ ^ 3 := by
  rw [abs_mul]
  calc |⟪v, u - m⟫_ℝ| * |⟪w, G u - G m - fderiv ℝ G m (u - m)⟫_ℝ|
      ≤ (‖v‖ * ‖u - m‖) * (‖w‖ * ‖G u - G m - fderiv ℝ G m (u - m)‖) :=
        mul_le_mul (abs_real_inner_le_norm v (u - m)) (abs_real_inner_le_norm w _)
          (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (‖v‖ * ‖u - m‖) * (‖w‖ * ((M / 2) * ‖u - m‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (quadratic_taylor_remainder_bound hG hM m u) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ((M / 2) * ‖v‖ * ‖w‖) * ‖u - m‖ ^ 3 := by ring

private lemma integrable_inner_taylor_remainder {d k : Type*} [Fintype d] [Fintype k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} (hG : ContDiff ℝ 2 G)
    {M : ℝ} (hM : ∀ u, ‖fderiv ℝ (fderiv ℝ G) u‖ ≤ M)
    {μ : Measure (EuclideanSpace ℝ d)} [IsProbabilityMeasure μ]
    (hμ3 : MemLp id 3 μ) (m v : EuclideanSpace ℝ d) (w : EuclideanSpace ℝ k) :
    Integrable (fun u ↦ ⟪v, u - m⟫_ℝ * ⟪w, G u - G m - fderiv ℝ G m (u - m)⟫_ℝ) μ := by
  have hnorm3 : Integrable (fun u ↦ ‖u - m‖ ^ 3) μ := by
    simpa using (hμ3.sub (memLp_const m)).integrable_norm_pow'
  have hG_cont : Continuous G := (hG.differentiable (by norm_num)).continuous
  have hR_cont : Continuous (fun u ↦ G u - G m - fderiv ℝ G m (u - m)) :=
    (hG_cont.sub continuous_const).sub
      ((fderiv ℝ G m).continuous.comp (continuous_id.sub continuous_const))
  have hmeas : AEStronglyMeasurable
      (fun u ↦ ⟪v, u - m⟫_ℝ * ⟪w, G u - G m - fderiv ℝ G m (u - m)⟫_ℝ) μ := by
    have hc1 : Continuous (fun u : EuclideanSpace ℝ d ↦ ⟪v, u - m⟫_ℝ) := by fun_prop
    exact (hc1.mul (continuous_const.inner hR_cont)).aestronglyMeasurable
  refine (hnorm3.const_mul ((M / 2) * ‖v‖ * ‖w‖)).mono' hmeas
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_inner_taylor_remainder_le hG hM m v w u

private lemma integrable_coord_crossCov_of_contDiff_two {d k : Type*} [Fintype d] [Fintype k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} (hG : ContDiff ℝ 2 G)
    {M : ℝ} (hM : ∀ u, ‖fderiv ℝ (fderiv ℝ G) u‖ ≤ M)
    {μ : Measure (EuclideanSpace ℝ d)} [IsProbabilityMeasure μ]
    (hμ3 : MemLp id 3 μ) (i : d) (j : k) :
    let m := ∫ z, z ∂μ
    let gBar := ∫ z, G z ∂μ
    Integrable (fun u ↦ (u i - m i) * (G u j - gBar j)) μ := by
  intro m gBar
  let L := fderiv ℝ G m
  let R : EuclideanSpace ℝ d → EuclideanSpace ℝ k := fun u ↦ G u - G m - L (u - m)
  have hsub3 : MemLp (fun u ↦ u - m) 3 μ := hμ3.sub (memLp_const m)
  have hsub2 : MemLp (fun u ↦ u - m) 2 μ := hsub3.mono_exponent (by norm_num)
  have hnorm1 : Integrable (fun u ↦ ‖u - m‖) μ := (hsub3.integrable (by norm_num)).norm
  have hnorm2 : Integrable (fun u ↦ ‖u - m‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hsub2.aestronglyMeasurable).mp hsub2
  have hnorm3 : Integrable (fun u ↦ ‖u - m‖ ^ 3) μ := by
    simpa using hsub3.integrable_norm_pow'
  have hG_cont : Continuous G := (hG.differentiable (by norm_num)).continuous
  have hmeas : AEStronglyMeasurable (fun u ↦ (u i - m i) * (G u j - gBar j)) μ := by
    have hc1 : Continuous (fun u : EuclideanSpace ℝ d ↦ u i - m i) := by fun_prop
    have hc2 : Continuous (fun u : EuclideanSpace ℝ d ↦ G u j - gBar j) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hG_cont).sub continuous_const
    exact (hc1.mul hc2).aestronglyMeasurable
  have hdom : Integrable
      (fun u ↦ (‖G m‖ + ‖gBar‖) * ‖u - m‖ + ‖L‖ * ‖u - m‖ ^ 2 + (M / 2) * ‖u - m‖ ^ 3) μ :=
    ((hnorm1.const_mul _).add (hnorm2.const_mul _)).add (hnorm3.const_mul _)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hi : |u i - m i| ≤ ‖u - m‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - m) i
  have hj : |G u j - gBar j| ≤ ‖G m‖ + ‖gBar‖ + ‖L‖ * ‖u - m‖ + (M / 2) * ‖u - m‖ ^ 2 := by
    have hj1 : |G u j - gBar j| ≤ ‖G u - gBar‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (G u - gBar) j
    have hj2 : ‖G u - gBar‖ ≤ ‖G m - gBar‖ + ‖L (u - m)‖ + ‖R u‖ := by
      have hid : G u - gBar = (G m - gBar) + L (u - m) + R u := by
        simp only [R]; abel
      calc ‖G u - gBar‖
          = ‖(G m - gBar) + L (u - m) + R u‖ := by rw [hid]
        _ ≤ ‖(G m - gBar) + L (u - m)‖ + ‖R u‖ := norm_add_le _ _
        _ ≤ ‖G m - gBar‖ + ‖L (u - m)‖ + ‖R u‖ := add_le_add (norm_add_le _ _) le_rfl
    have hj3 : ‖G m - gBar‖ ≤ ‖G m‖ + ‖gBar‖ := norm_sub_le _ _
    have hj4 : ‖L (u - m)‖ ≤ ‖L‖ * ‖u - m‖ := L.le_opNorm (u - m)
    linarith [quadratic_taylor_remainder_bound hG hM m u]
  calc |u i - m i| * |G u j - gBar j|
      ≤ ‖u - m‖ * (‖G m‖ + ‖gBar‖ + ‖L‖ * ‖u - m‖ + (M / 2) * ‖u - m‖ ^ 2) :=
        mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
    _ = (‖G m‖ + ‖gBar‖) * ‖u - m‖ + ‖L‖ * ‖u - m‖ ^ 2 + (M / 2) * ‖u - m‖ ^ 3 := by ring

/-- Exact bilinear remainder identity for the linearization of `crossCovMatrix G μ` around the
mean $m = \int z\,d\mu$: for any $C^2$ map `G` with uniformly bounded second Fréchet derivative
and any probability measure `μ` with finite third moment,
$\langle v, C^{u\mathcal{G}} w\rangle - \langle C^{uu} v, (DG(m))^* w\rangle
= \int \langle v, u - m\rangle
\langle w, \mathcal{G}(u) - \mathcal{G}(m) - DG(m)(u - m)\rangle\,d\mu(u)$. -/
theorem inner_crossCovMatrix_sub_covMatrix_fderiv_eq {d k : Type*}
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} (hG : ContDiff ℝ 2 G)
    {M : ℝ} (hM : ∀ u, ‖fderiv ℝ (fderiv ℝ G) u‖ ≤ M)
    {μ : Measure (EuclideanSpace ℝ d)} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun u ↦ ‖u‖ ^ 3) μ)
    (v : EuclideanSpace ℝ d) (w : EuclideanSpace ℝ k) :
    let m := ∫ z, z ∂μ
    ⟪v, (crossCovMatrix G μ).toEuclideanLin w⟫_ℝ -
        ⟪(TauCeti.covMatrix μ).toEuclideanLin v, (fderiv ℝ G m).adjoint w⟫_ℝ =
      ∫ u, ⟪v, u - m⟫_ℝ * ⟪w, G u - G m - fderiv ℝ G m (u - m)⟫_ℝ ∂μ := by
  intro m
  let L := fderiv ℝ G m
  let R : EuclideanSpace ℝ d → EuclideanSpace ℝ k := fun u ↦ G u - G m - L (u - m)
  set gBar := ∫ z, G z ∂μ
  have hμ3 : MemLp id 3 μ := memLp_three_of_integrable_norm_cube hμ
  have hμ2 : MemLp id 2 μ := hμ3.mono_exponent (by norm_num)
  have hμ1 : Integrable (fun u ↦ u) μ := hμ3.integrable (by norm_num)
  have hsub2 : MemLp (fun u ↦ u - m) 2 μ := (hμ3.sub (memLp_const m)).mono_exponent (by norm_num)
  have hsub1 : Integrable (fun u ↦ u - m) μ := (hμ3.sub (memLp_const m)).integrable (by norm_num)
  have hcross_eq : ⟪v, (crossCovMatrix G μ).toEuclideanLin w⟫_ℝ =
      ∫ u, ⟪v, u - m⟫_ℝ * ⟪w, G u - gBar⟫_ℝ ∂μ := by
    have hpt (u : EuclideanSpace ℝ d) :
        ⟪v, u - m⟫_ℝ * ⟪w, G u - gBar⟫_ℝ =
          ∑ i : d, ∑ j : k, v i * w j * ((u i - m i) * (G u j - gBar j)) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hint_ij (i : d) (j : k) :
        Integrable (fun u ↦ v i * w j * ((u i - m i) * (G u j - gBar j))) μ :=
      (integrable_coord_crossCov_of_contDiff_two hG hM hμ3 i j).const_mul (v i * w j)
    rw [show (fun u ↦ ⟪v, u - m⟫_ℝ * ⟪w, G u - gBar⟫_ℝ) =
        fun u ↦ ∑ i : d, ∑ j : k, v i * w j * ((u i - m i) * (G u j - gBar j)) from funext hpt,
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, crossCovMatrix_apply]
    ring
  have hmean_sub : ∫ u, u - m ∂μ = 0 := by
    rw [integral_sub hμ1 (integrable_const m), integral_const, probReal_univ, one_smul]
    exact sub_self m
  have hzero_const (c : ℝ) : ∫ u, ⟪v, u - m⟫_ℝ * c ∂μ = 0 := by
    rw [integral_mul_const, integral_inner hsub1 v, real_inner_comm, hmean_sub, inner_zero_left,
      zero_mul]
  have hcov_eq : ⟪(TauCeti.covMatrix μ).toEuclideanLin v, L.adjoint w⟫_ℝ =
      ∫ u, ⟪v, u - m⟫_ℝ * ⟪w, L (u - m)⟫_ℝ ∂μ := by
    have hS : (TauCeti.covMatrix μ).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (TauCeti.isHermitian_covMatrix μ)
    rw [← inner_toEuclideanLin_symm_comm hS v (L.adjoint w),
      ← TauCeti.covarianceBilin_eq_covMatrix μ hμ2 v (L.adjoint w), covarianceBilin_apply hμ2]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [id_eq]
    rw [real_inner_comm (u - m) v, ContinuousLinearMap.adjoint_inner_left]
  have hint_lin : Integrable (fun u ↦ ⟪v, u - m⟫_ℝ * ⟪w, L (u - m)⟫_ℝ) μ :=
    ((innerSL ℝ v).comp_memLp' hsub2).integrable_mul (((innerSL ℝ w).comp L).comp_memLp' hsub2)
  have hint_R : Integrable (fun u ↦ ⟪v, u - m⟫_ℝ * ⟪w, R u⟫_ℝ) μ :=
    integrable_inner_taylor_remainder hG hM hμ3 m v w
  have hint_const : Integrable (fun u ↦ ⟪v, u - m⟫_ℝ * ⟪w, G m - gBar⟫_ℝ) μ :=
    ((innerSL ℝ v).integrable_comp hsub1).mul_const _
  have hdecomp : (fun u ↦ ⟪v, u - m⟫_ℝ * ⟪w, G u - gBar⟫_ℝ) =
      fun u ↦ ⟪v, u - m⟫_ℝ * ⟪w, L (u - m)⟫_ℝ +
        ⟪v, u - m⟫_ℝ * ⟪w, R u⟫_ℝ + ⟪v, u - m⟫_ℝ * ⟪w, G m - gBar⟫_ℝ := by
    ext u
    have hid : G u - gBar = L (u - m) + R u + (G m - gBar) := by
      simp only [R]; abel
    rw [hid, inner_add_right, inner_add_right]
    ring
  have hint_linR :
      Integrable (fun u ↦ ⟪v, u - m⟫_ℝ * ⟪w, L (u - m)⟫_ℝ + ⟪v, u - m⟫_ℝ * ⟪w, R u⟫_ℝ) μ :=
    hint_lin.add hint_R
  rw [hcross_eq, hcov_eq, hdecomp, integral_add hint_linR hint_const,
    integral_add hint_lin hint_R, hzero_const]
  ring

/-- **Quantitative small-second-derivative cross-covariance linearization bound**:
for a $C^2$ forward map `G` with uniformly bounded second Fréchet derivative
`∀ u, ‖fderiv ℝ (fderiv ℝ G) u‖ ≤ M` and a probability measure `μ` with finite third moment
`Integrable (fun u ↦ ‖u‖ ^ 3) μ` and mean `m := ∫ z, z ∂μ`,
$|\langle v, C^{u\mathcal{G}} w\rangle - \langle C^{uu} v, (DG(m))^* w\rangle|
\le \frac{M}{2}\|v\|\|w\|\int \|u - m\|^3\,d\mu(u)$. -/
theorem abs_inner_crossCovMatrix_sub_covMatrix_fderiv_le {d k : Type*}
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} (hG : ContDiff ℝ 2 G)
    {M : ℝ} (hM : ∀ u, ‖fderiv ℝ (fderiv ℝ G) u‖ ≤ M)
    {μ : Measure (EuclideanSpace ℝ d)} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun u ↦ ‖u‖ ^ 3) μ)
    (v : EuclideanSpace ℝ d) (w : EuclideanSpace ℝ k) :
    let m := ∫ z, z ∂μ
    |⟪v, (crossCovMatrix G μ).toEuclideanLin w⟫_ℝ -
        ⟪(TauCeti.covMatrix μ).toEuclideanLin v, (fderiv ℝ G m).adjoint w⟫_ℝ| ≤
      (M / 2) * ‖v‖ * ‖w‖ * ∫ u, ‖u - m‖ ^ 3 ∂μ := by
  intro m
  rw [inner_crossCovMatrix_sub_covMatrix_fderiv_eq hG hM hμ v w]
  have hμ3 : MemLp id 3 μ := memLp_three_of_integrable_norm_cube hμ
  have hnorm3 : Integrable (fun u ↦ ‖u - m‖ ^ 3) μ := by
    simpa using (hμ3.sub (memLp_const m)).integrable_norm_pow'
  have hint := integrable_inner_taylor_remainder hG hM hμ3 m v w
  calc |∫ u, ⟪v, u - m⟫_ℝ * ⟪w, G u - G m - fderiv ℝ G m (u - m)⟫_ℝ ∂μ|
      ≤ ∫ u, |⟪v, u - m⟫_ℝ * ⟪w, G u - G m - fderiv ℝ G m (u - m)⟫_ℝ| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun u ↦ ⟪v, u - m⟫_ℝ * ⟪w, G u - G m - fderiv ℝ G m (u - m)⟫_ℝ)
    _ ≤ ∫ u, ((M / 2) * ‖v‖ * ‖w‖) * ‖u - m‖ ^ 3 ∂μ :=
        integral_mono_ae hint.norm (hnorm3.const_mul _)
          (Filter.Eventually.of_forall (abs_inner_taylor_remainder_le hG hM m v w))
    _ = (M / 2) * ‖v‖ * ‖w‖ * ∫ u, ‖u - m‖ ^ 3 ∂μ := integral_const_mul _ _

/-- `MemLp id 3 μ` formulation of `abs_inner_crossCovMatrix_sub_covMatrix_fderiv_le`. -/
theorem abs_inner_crossCovMatrix_sub_covMatrix_fderiv_le_of_memLp {d k : Type*}
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} (hG : ContDiff ℝ 2 G)
    {M : ℝ} (hM : ∀ u, ‖fderiv ℝ (fderiv ℝ G) u‖ ≤ M)
    {μ : Measure (EuclideanSpace ℝ d)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ)
    (v : EuclideanSpace ℝ d) (w : EuclideanSpace ℝ k) :
    let m := ∫ z, z ∂μ
    |⟪v, (crossCovMatrix G μ).toEuclideanLin w⟫_ℝ -
        ⟪(TauCeti.covMatrix μ).toEuclideanLin v, (fderiv ℝ G m).adjoint w⟫_ℝ| ≤
      (M / 2) * ‖v‖ * ‖w‖ * ∫ u, ‖u - m‖ ^ 3 ∂μ :=
  abs_inner_crossCovMatrix_sub_covMatrix_fderiv_le hG hM
    (by simpa using hμ.integrable_norm_pow') v w

end CrossCovariance

/-! ### 4. Covariance-preconditioned gradient flow, affine invariance, and mean-field EKI -/

section MeanFieldFlows

/-- The covariance-preconditioned negative gradient drift $-C^{uu}\nabla J(u)$ associated with
objective `J` and ensemble distribution `μ`. -/
def covPrecondGradDrift {d : Type*} [Fintype d] [DecidableEq d]
    (J : EuclideanSpace ℝ d → ℝ) (μ : Measure (EuclideanSpace ℝ d))
    (u : EuclideanSpace ℝ d) : EuclideanSpace ℝ d :=
  -((TauCeti.covMatrix μ).toEuclideanLin (gradient J u))

/-- Function-level defining equation for `Optimization.covPrecondGradDrift`. -/
theorem covPrecondGradDrift_def {d : Type*} [Fintype d] [DecidableEq d]
    (J : EuclideanSpace ℝ d → ℝ) (μ : Measure (EuclideanSpace ℝ d)) :
    covPrecondGradDrift J μ = fun u ↦ -((TauCeti.covMatrix μ).toEuclideanLin (gradient J u)) := rfl

@[simp, grind =]
theorem covPrecondGradDrift_apply {d : Type*} [Fintype d] [DecidableEq d]
    (J : EuclideanSpace ℝ d → ℝ) (μ : Measure (EuclideanSpace ℝ d))
    (u : EuclideanSpace ℝ d) :
    covPrecondGradDrift J μ u = -((TauCeti.covMatrix μ).toEuclideanLin (gradient J u)) := rfl

/-- The derivative-free mean-field EKI drift $C^{u\mathcal{G}}\Gamma^{-1}(y - \mathcal{G}(u))$. -/
def meanFieldEkiDrift {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (μ : Measure (EuclideanSpace ℝ d))
    (u : EuclideanSpace ℝ d) : EuclideanSpace ℝ d :=
  (crossCovMatrix G μ).toEuclideanLin (Γ⁻¹.toEuclideanLin (y - G u))

/-- Function-level defining equation for `Optimization.meanFieldEkiDrift`. -/
theorem meanFieldEkiDrift_def {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (μ : Measure (EuclideanSpace ℝ d)) :
    meanFieldEkiDrift G Γ y μ =
      fun u ↦ (crossCovMatrix G μ).toEuclideanLin (Γ⁻¹.toEuclideanLin (y - G u)) := rfl

@[simp, grind =]
theorem meanFieldEkiDrift_apply {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (μ : Measure (EuclideanSpace ℝ d))
    (u : EuclideanSpace ℝ d) :
    meanFieldEkiDrift G Γ y μ u =
      (crossCovMatrix G μ).toEuclideanLin (Γ⁻¹.toEuclideanLin (y - G u)) := rfl

/-- For an affine forward map `u ↦ A.toEuclideanLin u + b`, symmetric noise covariance `Γ`, and
probability measure `μ` with finite second moment, the derivative-free mean-field EKI drift
equals the covariance-preconditioned gradient drift of `ekiCost`. -/
theorem meanFieldEkiDrift_eq_covPrecondGradDrift_of_affine {d k : Type*}
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    (A : Matrix k d ℝ) (b : EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.IsSymm)
    (y : EuclideanSpace ℝ k) (μ : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : EuclideanSpace ℝ d) :
    meanFieldEkiDrift (fun v ↦ A.toEuclideanLin v + b) Γ y μ u =
      covPrecondGradDrift (ekiCost (fun v ↦ A.toEuclideanLin v + b) Γ y) μ u := by
  rw [meanFieldEkiDrift_apply, crossCovMatrix_affine A b μ hμ, covPrecondGradDrift_apply,
    ← map_neg, neg_gradient_ekiCost_affine A b hΓ y u]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Under an affine pushforward `u ↦ M.toEuclideanLin u + c` by any matrix `M : Matrix k d ℝ`,
the covariance matrix of a probability measure with finite second moment transforms by matrix
congruence `M * covMatrix μ * Mᵀ`. -/
theorem covMatrix_map_toEuclideanLin_add {d k : Type*} [Fintype d] [DecidableEq d] [Finite k]
    (M : Matrix k d ℝ) (c : EuclideanSpace ℝ k)
    (μ : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    TauCeti.covMatrix (μ.map (fun u ↦ M.toEuclideanLin u + c)) =
      M * TauCeti.covMatrix μ * Mᵀ := by
  let _ : Fintype k := Fintype.ofFinite k
  let Φ : EuclideanSpace ℝ d → EuclideanSpace ℝ k := fun u ↦ M.toEuclideanLin u + c
  let T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ k := M.toEuclideanLin.toContinuousLinearMap
  have hΦ_meas : Measurable Φ := (T.continuous.add continuous_const).measurable
  have hΦ_mem : MemLp Φ 2 μ := (T.comp_memLp' hμ).add (memLp_const c)
  have hmap_mem : MemLp id 2 (μ.map Φ) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hΦ_meas.aemeasurable).mpr hΦ_mem
  have hint_id : Integrable (fun z ↦ z) μ := hμ.integrable one_le_two
  have hmean_map : ∫ v, v ∂(μ.map Φ) = ∫ u, Φ u ∂μ :=
    integral_map hΦ_meas.aemeasurable aestronglyMeasurable_id
  rw [← crossCovMatrix_id_eq_covMatrix (μ.map Φ) hmap_mem]
  refine Matrix.ext fun i j ↦ ?_
  rw [crossCovMatrix_apply]
  simp only [id_eq]
  rw [hmean_map, integral_map hΦ_meas.aemeasurable]
  · have h1 : (fun u ↦ ((Φ u) i - (∫ z, Φ z ∂μ) i) * ((Φ u) j - (∫ z, Φ z ∂μ) j)) =
        fun u ↦ ∑ r : d, M i r * ((u r - (∫ z, z ∂μ) r) * ((Φ u) j - (∫ z, Φ z ∂μ) j)) := by
      ext u
      have hmeanΦ : ∫ z, Φ z ∂μ = M.toEuclideanLin (∫ z, z ∂μ) + c := by
        have hT_int : Integrable (fun z ↦ T z) μ := T.integrable_comp hint_id
        rw [show Φ = fun z ↦ T z + c from rfl, integral_add hT_int (integrable_const c),
          T.integral_comp_comm hint_id, integral_const, probReal_univ, one_smul]
        rfl
      have hsub : (Φ u) i - (∫ z, Φ z ∂μ) i = (M.toEuclideanLin (u - ∫ z, z ∂μ)) i := by
        rw [hmeanΦ, ← PiLp.sub_apply]
        simp only [Φ, add_sub_add_right_eq_sub, ← map_sub]
      rw [hsub]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.sub_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [h1]
    have hcoord_u (r : d) : MemLp (fun u : EuclideanSpace ℝ d ↦ u r - (∫ z, z ∂μ) r) 2 μ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp' hμ).sub (memLp_const _)
    have hcoord_Φ : MemLp (fun u : EuclideanSpace ℝ d ↦ (Φ u) j - (∫ z, Φ z ∂μ) j) 2 μ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hΦ_mem).sub (memLp_const _)
    have hint_r (r : d) : Integrable (fun u : EuclideanSpace ℝ d ↦
        M i r * ((u r - (∫ z, z ∂μ) r) * ((Φ u) j - (∫ z, Φ z ∂μ) j))) μ :=
      ((hcoord_u r).integrable_mul hcoord_Φ).const_mul (M i r)
    rw [integral_finsetSum Finset.univ fun r _ ↦ hint_r r]
    have hsum : (∑ r : d, ∫ u, M i r * ((u r - (∫ z, z ∂μ) r) * ((Φ u) j - (∫ z, Φ z ∂μ) j)) ∂μ) =
        ∑ r : d, ∑ s : d, M i r * TauCeti.covMatrix μ r s * M j s := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, ← crossCovMatrix_apply Φ μ r j, crossCovMatrix_affine M c μ hμ,
        Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.transpose_apply]
      ring
    rw [hsum, Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  · have hc : Continuous (fun v : EuclideanSpace ℝ k ↦
        (v i - (∫ z, Φ z ∂μ) i) * (v j - (∫ z, Φ z ∂μ) j)) := by fun_prop
    exact hc.aestronglyMeasurable

/-- **Covariance transformation under invertible affine reparameterization**:
for `B : Matrix.GeneralLinearGroup d ℝ`, shift `c`, and probability measure `μ` with finite
second moment, `covMatrix (μ.map Φ) = B * covMatrix μ * Bᵀ`. -/
theorem covMatrix_map_affine {d : Type*} [Fintype d] [DecidableEq d]
    (B : Matrix.GeneralLinearGroup d ℝ) (c : EuclideanSpace ℝ d)
    (μ : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    let Φ := fun u ↦ (B : Matrix d d ℝ).toEuclideanLin u + c
    TauCeti.covMatrix (μ.map Φ) = (B : Matrix d d ℝ) * TauCeti.covMatrix μ * (B : Matrix d d ℝ)ᵀ :=
  covMatrix_map_toEuclideanLin_add (B : Matrix d d ℝ) c μ hμ

/-- **Equivariance of covariance-preconditioned gradient drift under affine transformations**:
for `B : Matrix.GeneralLinearGroup d ℝ`, shift `c`, probability measure `μ` with finite second
moment, and `J` differentiable at `u`,
`covPrecondGradDrift (J ∘ Φ_inv) (μ.map Φ) (Φ u) = B.toEuclideanLin (covPrecondGradDrift J μ u)`. -/
theorem covPrecondGradDrift_comp_affine {d : Type*} [Fintype d] [DecidableEq d]
    (B : Matrix.GeneralLinearGroup d ℝ) (c : EuclideanSpace ℝ d)
    {J : EuclideanSpace ℝ d → ℝ} {u : EuclideanSpace ℝ d} (hJ : DifferentiableAt ℝ J u)
    (μ : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    let Φ := fun z ↦ (B : Matrix d d ℝ).toEuclideanLin z + c
    let Φ_inv := fun v ↦ (↑B⁻¹ : Matrix d d ℝ).toEuclideanLin (v - c)
    covPrecondGradDrift (J ∘ Φ_inv) (μ.map Φ) (Φ u) =
      (B : Matrix d d ℝ).toEuclideanLin (covPrecondGradDrift J μ u) := by
  intro Φ Φ_inv
  have hBinv_mul : (↑B⁻¹ : Matrix d d ℝ) * (B : Matrix d d ℝ) = 1 := Units.inv_mul B
  have hΦ_left : Φ_inv (Φ u) = u := by
    dsimp only [Φ, Φ_inv]
    rw [add_sub_cancel_right]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  let L_inv : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (↑B⁻¹ : Matrix d d ℝ)
  have hΦ_inv_fderiv : HasFDerivAt Φ_inv L_inv (Φ u) := by
    have heq : Φ_inv = fun v ↦ L_inv v - L_inv c := by
      ext v
      simp [Φ_inv, L_inv, map_sub]
    rw [heq]
    exact L_inv.hasFDerivAt.sub_const (L_inv c)
  have hJ_grad : HasFDerivAt J (toDual ℝ (EuclideanSpace ℝ d) (gradient J u)) (Φ_inv (Φ u)) := by
    rw [hΦ_left]
    exact hasGradientAt_iff_hasFDerivAt.mp hJ.hasGradientAt
  have hcomp_grad : HasGradientAt (J ∘ Φ_inv) (L_inv.adjoint (gradient J u)) (Φ u) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hJ_grad.comp (Φ u) hΦ_inv_fderiv).congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply,
      ContinuousLinearMap.adjoint_inner_left]
  have hgrad_eq : gradient (J ∘ Φ_inv) (Φ u) =
      (↑B⁻¹ : Matrix d d ℝ)ᵀ.toEuclideanLin (gradient J u) := by
    rw [hcomp_grad.gradient]
    simp only [L_inv, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanCLM_apply]
  have hmat : (B : Matrix d d ℝ) * TauCeti.covMatrix μ * (B : Matrix d d ℝ)ᵀ *
      (↑B⁻¹ : Matrix d d ℝ)ᵀ = (B : Matrix d d ℝ) * TauCeti.covMatrix μ := by
    rw [Matrix.mul_assoc ((B : Matrix d d ℝ) * TauCeti.covMatrix μ),
      ← Matrix.transpose_mul, hBinv_mul, Matrix.transpose_one, Matrix.mul_one]
  rw [covPrecondGradDrift_apply, covMatrix_map_affine B c μ hμ, hgrad_eq,
    covPrecondGradDrift_apply, map_neg]
  congr 1
  calc ((B : Matrix d d ℝ) * TauCeti.covMatrix μ * (B : Matrix d d ℝ)ᵀ).toEuclideanLin
        ((↑B⁻¹ : Matrix d d ℝ)ᵀ.toEuclideanLin (gradient J u))
      = ((B : Matrix d d ℝ) * TauCeti.covMatrix μ * (B : Matrix d d ℝ)ᵀ *
          (↑B⁻¹ : Matrix d d ℝ)ᵀ).toEuclideanLin (gradient J u) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    _ = ((B : Matrix d d ℝ) * TauCeti.covMatrix μ).toEuclideanLin (gradient J u) := by
        rw [hmat]
    _ = (B : Matrix d d ℝ).toEuclideanLin
          ((TauCeti.covMatrix μ).toEuclideanLin (gradient J u)) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Trajectory predicate for the first-order covariance-preconditioned gradient flow
$\dot u(t) + C^{uu}(t)\nabla J(u(t)) = 0$ on a time domain `s`. -/
def IsCovPrecondGradFlow {d : Type*} [Fintype d] [DecidableEq d]
    (J : EuclideanSpace ℝ d → ℝ) (μ : ℝ → Measure (EuclideanSpace ℝ d))
    (s : Set ℝ) (u : ℝ → EuclideanSpace ℝ d) : Prop :=
  ∀ t ∈ s, HasDerivAt u (covPrecondGradDrift J (μ t) (u t)) t

/-- Defining equation for `Optimization.IsCovPrecondGradFlow`. -/
theorem isCovPrecondGradFlow_def {d : Type*} [Fintype d] [DecidableEq d]
    (J : EuclideanSpace ℝ d → ℝ) (μ : ℝ → Measure (EuclideanSpace ℝ d))
    (s : Set ℝ) (u : ℝ → EuclideanSpace ℝ d) :
    IsCovPrecondGradFlow J μ s u =
      (∀ t ∈ s, HasDerivAt u (covPrecondGradDrift J (μ t) (u t)) t) := rfl

@[simp, grind =]
theorem isCovPrecondGradFlow_iff {d : Type*} [Fintype d] [DecidableEq d]
    {J : EuclideanSpace ℝ d → ℝ} {μ : ℝ → Measure (EuclideanSpace ℝ d)}
    {s : Set ℝ} {u : ℝ → EuclideanSpace ℝ d} :
    IsCovPrecondGradFlow J μ s u ↔
      ∀ t ∈ s, HasDerivAt u (covPrecondGradDrift J (μ t) (u t)) t := Iff.rfl

private lemma hasDerivAt_comp_affine_iff {d : Type*} [Fintype d] [DecidableEq d]
    (B : Matrix.GeneralLinearGroup d ℝ) (c : EuclideanSpace ℝ d)
    {u : ℝ → EuclideanSpace ℝ d} {w : EuclideanSpace ℝ d} {t : ℝ} :
    HasDerivAt (fun τ ↦ (B : Matrix d d ℝ).toEuclideanLin (u τ) + c)
        ((B : Matrix d d ℝ).toEuclideanLin w) t ↔
      HasDerivAt u w t := by
  let e : EuclideanSpace ℝ d ≃L[ℝ] EuclideanSpace ℝ d :=
    (B : Matrix d d ℝ).toEuclideanCLE B.det_ne_zero
  constructor
  · intro h
    have hsub : HasDerivAt (fun τ ↦ e (u τ)) (e w) t := by
      simpa [e] using h.sub_const c
    have hinv := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hsub
    simpa [Function.comp_def] using hinv
  · intro h
    have he := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
    simpa [Function.comp_def, e] using he.add_const c

private lemma differentiableAt_comp_affine_iff {d : Type*} [Fintype d] [DecidableEq d]
    (B : Matrix.GeneralLinearGroup d ℝ) (c : EuclideanSpace ℝ d)
    {u : ℝ → EuclideanSpace ℝ d} {t : ℝ} :
    DifferentiableAt ℝ (fun τ ↦ (B : Matrix d d ℝ).toEuclideanLin (u τ) + c) t ↔
      DifferentiableAt ℝ u t := by
  let e : EuclideanSpace ℝ d ≃L[ℝ] EuclideanSpace ℝ d :=
    (B : Matrix d d ℝ).toEuclideanCLE B.det_ne_zero
  constructor
  · intro h
    have hsub : DifferentiableAt ℝ (fun τ ↦ e (u τ)) t := by
      simpa [e] using h.sub_const c
    have hinv := e.symm.toContinuousLinearMap.differentiableAt.comp t hsub
    simpa [Function.comp_def] using hinv
  · intro h
    have he := e.toContinuousLinearMap.differentiableAt.comp t h
    simpa [Function.comp_def, e] using he.add_const c

private lemma deriv_comp_affine_eq {d : Type*} [Fintype d] [DecidableEq d]
    (B : Matrix.GeneralLinearGroup d ℝ) (c : EuclideanSpace ℝ d)
    (u : ℝ → EuclideanSpace ℝ d) :
    deriv (fun τ ↦ (B : Matrix d d ℝ).toEuclideanLin (u τ) + c) =
      fun τ ↦ (B : Matrix d d ℝ).toEuclideanLin (deriv u τ) := by
  funext τ
  by_cases hu : DifferentiableAt ℝ u τ
  · exact ((hasDerivAt_comp_affine_iff B c).mpr hu.hasDerivAt).deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun s ↦ (B : Matrix d d ℝ).toEuclideanLin (u s) + c) τ :=
      fun h ↦ hu ((differentiableAt_comp_affine_iff B c).mp h)
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hu, map_zero]

/-- **Trajectory-level affine invariance of covariance-preconditioned gradient flow**:
under any invertible affine map `Φ u = B u + c`, `Φ ∘ u` solves the covariance-preconditioned
gradient flow of `J ∘ Φ_inv` driven by `(μ ·).map Φ` on `s` if and only if `u` solves the
covariance-preconditioned gradient flow of `J` driven by `μ` on `s`. -/
theorem isCovPrecondGradFlow_comp_affine_iff {d : Type*} [Fintype d] [DecidableEq d]
    (B : Matrix.GeneralLinearGroup d ℝ) (c : EuclideanSpace ℝ d)
    {J : EuclideanSpace ℝ d → ℝ} {μ : ℝ → Measure (EuclideanSpace ℝ d)}
    {s : Set ℝ} {u : ℝ → EuclideanSpace ℝ d}
    (hprob : ∀ t ∈ s, IsProbabilityMeasure (μ t))
    (hmem : ∀ t ∈ s, MemLp id 2 (μ t))
    (hJ : ∀ t ∈ s, DifferentiableAt ℝ J (u t)) :
    let Φ := fun z ↦ (B : Matrix d d ℝ).toEuclideanLin z + c
    let Φ_inv := fun v ↦ (↑B⁻¹ : Matrix d d ℝ).toEuclideanLin (v - c)
    IsCovPrecondGradFlow (J ∘ Φ_inv) (fun t ↦ (μ t).map Φ) s (Φ ∘ u) ↔
      IsCovPrecondGradFlow J μ s u := by
  intro Φ Φ_inv
  simp only [isCovPrecondGradFlow_iff]
  refine forall₂_congr fun t ht ↦ ?_
  let _ : IsProbabilityMeasure (μ t) := hprob t ht
  rw [Function.comp_apply, covPrecondGradDrift_comp_affine B c (hJ t ht) (μ t) (hmem t ht)]
  exact hasDerivAt_comp_affine_iff B c

/-- Trajectory predicate for the first-order mean-field EKI equation
$\dot u(t) = C^{u\mathcal{G}}(t)\Gamma^{-1}(y - \mathcal{G}(u(t)))$ on a time domain `s`. -/
def IsMeanFieldEKI {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (μ : ℝ → Measure (EuclideanSpace ℝ d))
    (s : Set ℝ) (u : ℝ → EuclideanSpace ℝ d) : Prop :=
  ∀ t ∈ s, HasDerivAt u (meanFieldEkiDrift G Γ y (μ t) (u t)) t

/-- Defining equation for `Optimization.IsMeanFieldEKI`. -/
theorem isMeanFieldEKI_def {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (μ : ℝ → Measure (EuclideanSpace ℝ d))
    (s : Set ℝ) (u : ℝ → EuclideanSpace ℝ d) :
    IsMeanFieldEKI G Γ y μ s u =
      (∀ t ∈ s, HasDerivAt u (meanFieldEkiDrift G Γ y (μ t) (u t)) t) := rfl

@[simp, grind =]
theorem isMeanFieldEKI_iff {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} {Γ : Matrix k k ℝ}
    {y : EuclideanSpace ℝ k} {μ : ℝ → Measure (EuclideanSpace ℝ d)}
    {s : Set ℝ} {u : ℝ → EuclideanSpace ℝ d} :
    IsMeanFieldEKI G Γ y μ s u ↔
      ∀ t ∈ s, HasDerivAt u (meanFieldEkiDrift G Γ y (μ t) (u t)) t := Iff.rfl

/-- For an affine forward map, first-order mean-field EKI coincides with the
covariance-preconditioned gradient flow of `ekiCost`. -/
theorem isMeanFieldEKI_iff_isCovPrecondGradFlow_of_affine {d k : Type*}
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    (A : Matrix k d ℝ) (b : EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.IsSymm)
    (y : EuclideanSpace ℝ k) {μ : ℝ → Measure (EuclideanSpace ℝ d)}
    {s : Set ℝ} {u : ℝ → EuclideanSpace ℝ d}
    (hprob : ∀ t ∈ s, IsProbabilityMeasure (μ t))
    (hmem : ∀ t ∈ s, MemLp id 2 (μ t)) :
    IsMeanFieldEKI (fun v ↦ A.toEuclideanLin v + b) Γ y μ s u ↔
      IsCovPrecondGradFlow (ekiCost (fun v ↦ A.toEuclideanLin v + b) Γ y) μ s u := by
  simp only [isMeanFieldEKI_iff, isCovPrecondGradFlow_iff]
  refine forall₂_congr fun t ht ↦ ?_
  let _ : IsProbabilityMeasure (μ t) := hprob t ht
  rw [meanFieldEkiDrift_eq_covPrecondGradDrift_of_affine A b hΓ y (μ t) (hmem t ht) (u t)]

/-- Trajectory predicate for the second-order covariance-preconditioned Nesterov gradient flow
$\ddot u(t) + \lambda(t)\dot u(t) + C^{uu}(t)\nabla J(u(t)) = 0$ on a time domain `s`. -/
def IsCovPrecondNesterovFlow {d : Type*} [Fintype d] [DecidableEq d]
    (J : EuclideanSpace ℝ d → ℝ) (lam : ℝ → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ d))
    (s : Set ℝ) (u : ℝ → EuclideanSpace ℝ d) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ u t ∧
    HasDerivAt (deriv u) (covPrecondGradDrift J (μ t) (u t) - lam t • deriv u t) t

/-- Defining equation for `Optimization.IsCovPrecondNesterovFlow`. -/
theorem isCovPrecondNesterovFlow_def {d : Type*} [Fintype d] [DecidableEq d]
    (J : EuclideanSpace ℝ d → ℝ) (lam : ℝ → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ d))
    (s : Set ℝ) (u : ℝ → EuclideanSpace ℝ d) :
    IsCovPrecondNesterovFlow J lam μ s u =
      (∀ t ∈ s, DifferentiableAt ℝ u t ∧
        HasDerivAt (deriv u) (covPrecondGradDrift J (μ t) (u t) - lam t • deriv u t) t) := rfl

@[simp, grind =]
theorem isCovPrecondNesterovFlow_iff {d : Type*} [Fintype d] [DecidableEq d]
    {J : EuclideanSpace ℝ d → ℝ} {lam : ℝ → ℝ}
    {μ : ℝ → Measure (EuclideanSpace ℝ d)}
    {s : Set ℝ} {u : ℝ → EuclideanSpace ℝ d} :
    IsCovPrecondNesterovFlow J lam μ s u ↔
      ∀ t ∈ s, DifferentiableAt ℝ u t ∧
        HasDerivAt (deriv u) (covPrecondGradDrift J (μ t) (u t) - lam t • deriv u t) t := Iff.rfl

/-- **Trajectory-level affine invariance of covariance-preconditioned Nesterov gradient flow**:
under any invertible affine map `Φ u = B u + c`, `Φ ∘ u` solves the second-order
covariance-preconditioned Nesterov flow of `J ∘ Φ_inv` with momentum schedule `lam` and ensemble
law `(μ ·).map Φ` on `s` if and only if `u` solves the second-order covariance-preconditioned
Nesterov flow of `J` with `lam` and `μ` on `s`. -/
theorem isCovPrecondNesterovFlow_comp_affine_iff {d : Type*} [Fintype d] [DecidableEq d]
    (B : Matrix.GeneralLinearGroup d ℝ) (c : EuclideanSpace ℝ d)
    {J : EuclideanSpace ℝ d → ℝ} {lam : ℝ → ℝ}
    {μ : ℝ → Measure (EuclideanSpace ℝ d)}
    {s : Set ℝ} {u : ℝ → EuclideanSpace ℝ d}
    (hprob : ∀ t ∈ s, IsProbabilityMeasure (μ t))
    (hmem : ∀ t ∈ s, MemLp id 2 (μ t))
    (hJ : ∀ t ∈ s, DifferentiableAt ℝ J (u t)) :
    let Φ := fun z ↦ (B : Matrix d d ℝ).toEuclideanLin z + c
    let Φ_inv := fun v ↦ (↑B⁻¹ : Matrix d d ℝ).toEuclideanLin (v - c)
    IsCovPrecondNesterovFlow (J ∘ Φ_inv) lam (fun t ↦ (μ t).map Φ) s (Φ ∘ u) ↔
      IsCovPrecondNesterovFlow J lam μ s u := by
  intro Φ Φ_inv
  simp only [isCovPrecondNesterovFlow_iff]
  refine forall₂_congr fun t ht ↦ ?_
  let _ : IsProbabilityMeasure (μ t) := hprob t ht
  have hcomp_eq : Φ ∘ u = fun τ ↦ (B : Matrix d d ℝ).toEuclideanLin (u τ) + c := rfl
  rw [hcomp_eq, differentiableAt_comp_affine_iff B c, deriv_comp_affine_eq B c,
    covPrecondGradDrift_comp_affine B c (hJ t ht) (μ t) (hmem t ht),
    ← map_smul, ← map_sub]
  refine and_congr_right fun _ ↦ ?_
  have hderiv0 := hasDerivAt_comp_affine_iff B 0 (u := deriv u)
    (w := covPrecondGradDrift J (μ t) (u t) - lam t • deriv u t) (t := t)
  simp only [add_zero] at hderiv0
  exact hderiv0

/-- Trajectory predicate for the mean-field Nesterov-accelerated EKI equation
$\ddot u(t) + \lambda(t)\dot u(t) = C^{u\mathcal{G}}(t)\Gamma^{-1}(y - \mathcal{G}(u(t)))$
on a time domain `s`. -/
def IsMeanFieldNesterovEKI {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℝ → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ d))
    (s : Set ℝ) (u : ℝ → EuclideanSpace ℝ d) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ u t ∧
    HasDerivAt (deriv u) (meanFieldEkiDrift G Γ y (μ t) (u t) - lam t • deriv u t) t

/-- Defining equation for `Optimization.IsMeanFieldNesterovEKI`. -/
theorem isMeanFieldNesterovEKI_def {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℝ → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ d))
    (s : Set ℝ) (u : ℝ → EuclideanSpace ℝ d) :
    IsMeanFieldNesterovEKI G Γ y lam μ s u =
      (∀ t ∈ s, DifferentiableAt ℝ u t ∧
        HasDerivAt (deriv u) (meanFieldEkiDrift G Γ y (μ t) (u t) - lam t • deriv u t) t) := rfl

@[simp, grind =]
theorem isMeanFieldNesterovEKI_iff {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} {Γ : Matrix k k ℝ}
    {y : EuclideanSpace ℝ k} {lam : ℝ → ℝ}
    {μ : ℝ → Measure (EuclideanSpace ℝ d)}
    {s : Set ℝ} {u : ℝ → EuclideanSpace ℝ d} :
    IsMeanFieldNesterovEKI G Γ y lam μ s u ↔
      ∀ t ∈ s, DifferentiableAt ℝ u t ∧
        HasDerivAt (deriv u) (meanFieldEkiDrift G Γ y (μ t) (u t) - lam t • deriv u t) t :=
  Iff.rfl

/-- For an affine forward map `u ↦ A.toEuclideanLin u + b`, symmetric noise covariance `Γ`, and
probability measures `μ t` with finite second moments, mean-field Nesterov-accelerated EKI
coincides with the covariance-preconditioned Nesterov gradient flow of `ekiCost`. -/
theorem isMeanFieldNesterovEKI_iff_isCovPrecondNesterovFlow_of_affine {d k : Type*}
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    (A : Matrix k d ℝ) (b : EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.IsSymm)
    (y : EuclideanSpace ℝ k) (lam : ℝ → ℝ)
    {μ : ℝ → Measure (EuclideanSpace ℝ d)}
    {s : Set ℝ} {u : ℝ → EuclideanSpace ℝ d}
    (hprob : ∀ t ∈ s, IsProbabilityMeasure (μ t))
    (hmem : ∀ t ∈ s, MemLp id 2 (μ t)) :
    IsMeanFieldNesterovEKI (fun v ↦ A.toEuclideanLin v + b) Γ y lam μ s u ↔
      IsCovPrecondNesterovFlow (ekiCost (fun v ↦ A.toEuclideanLin v + b) Γ y) lam μ s u := by
  simp only [isMeanFieldNesterovEKI_iff, isCovPrecondNesterovFlow_iff]
  refine forall₂_congr fun t ht ↦ ?_
  let _ : IsProbabilityMeasure (μ t) := hprob t ht
  rw [meanFieldEkiDrift_eq_covPrecondGradDrift_of_affine A b hΓ y (μ t) (hmem t ht) (u t)]

end MeanFieldFlows

/-! ### 5. Concrete non-degenerate `Fin 2` Gaussian witness -/

section WitnessFin2

/-- Non-diagonal correlated positive-definite `2 × 2` noise covariance matrix
$\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ on `Fin 2`. -/
def witnessNoiseCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- `witnessNoiseCov` is strictly positive definite on `Fin 2`. -/
theorem posDef_witnessNoiseCov : witnessNoiseCov.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    simp [witnessNoiseCov, eq_comm]
  · have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h]
    have hquad : star x ⬝ᵥ (witnessNoiseCov *ᵥ x) =
        x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp only [Fin.sum_univ_two, star_trivial, dotProduct, Matrix.mulVec, witnessNoiseCov,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    rw [hquad]
    rcases hx_ne with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

/-- Nonzero mean vector $(1, -1)^\top \in \mathbb{R}^2$. -/
def witnessMean : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else -1

/-- Non-degenerate bivariate Gaussian law $\mathcal{N}(\text{witnessMean}, \text{witnessNoiseCov})$
on `EuclideanSpace ℝ (Fin 2)`. -/
def witnessGaussianLaw : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ProbabilityTheory.multivariateGaussian witnessMean witnessNoiseCov

/-- Smooth nonlinear forward model $\mathcal{G}(u) = (u_0 + \sin u_1, u_1 + \cos u_0)^\top$ on
`EuclideanSpace ℝ (Fin 2)` with nonzero, uniformly bounded second Fréchet derivative. -/
def witnessNonlinearModel (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (u 0 + Real.sin (u 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (u 1 + Real.cos (u 0)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Non-scalar invertible shear transformation $\begin{pmatrix} 2 & 1 \\ 0 & 1 \end{pmatrix}$ in
`Matrix.GeneralLinearGroup (Fin 2) ℝ`. -/
def witnessGL : Matrix.GeneralLinearGroup (Fin 2) ℝ where
  val := Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else (if j = 1 then 1 else 0)
  inv := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else (if j = 1 then 1 else 0)
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Non-constant smooth trajectory $u(t) = e^{-t} \cdot \text{witnessMean}$ in `Fin 2`. -/
def witnessTrajectory (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-t) • witnessMean

private lemma hasFDerivAt_witnessNonlinearModel (u : EuclideanSpace ℝ (Fin 2)) :
    let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    HasFDerivAt witnessNonlinearModel
      ((p0 + Real.cos (p1 u) • p1).smulRight e0 + (p1 - Real.sin (p0 u) • p0).smulRight e1) u := by
  intro p0 p1 e0 e1
  have h1 : HasFDerivAt (fun z ↦ p0 z + Real.sin (p1 z)) (p0 + Real.cos (p1 u) • p1) u :=
    p0.hasFDerivAt.fun_add ((Real.hasDerivAt_sin (p1 u)).comp_hasFDerivAt u p1.hasFDerivAt)
  have h2 : HasFDerivAt (fun z ↦ p1 z + Real.cos (p0 z)) (p1 - Real.sin (p0 u) • p0) u :=
    (p1.hasFDerivAt.fun_add
      ((Real.hasDerivAt_cos (p0 u)).comp_hasFDerivAt u p0.hasFDerivAt)).congr_fderiv
      (by ext v; simp [sub_eq_add_neg])
  exact (h1.smul_const e0).fun_add (h2.smul_const e1)

private lemma hasFDerivAt_fderiv_witnessNonlinearModel (u : EuclideanSpace ℝ (Fin 2)) :
    let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    HasFDerivAt (fderiv ℝ witnessNonlinearModel)
      (((-Real.sin (p1 u)) • p1).smulRight (p1.smulRight e0) +
        ((-Real.cos (p0 u)) • p0).smulRight (p0.smulRight e1)) u := by
  intro p0 p1 e0 e1
  have hf : fderiv ℝ witnessNonlinearModel =
      fun z ↦ (p0.smulRight e0 + p1.smulRight e1) +
        (Real.cos (p1 z) • p1.smulRight e0 - Real.sin (p0 z) • p0.smulRight e1) := by
    ext z v i
    rw [(hasFDerivAt_witnessNonlinearModel z).fderiv]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hf]
  have hc1 : HasFDerivAt (fun z ↦ Real.cos (p1 z) • p1.smulRight e0)
      (((-Real.sin (p1 u)) • p1).smulRight (p1.smulRight e0)) u :=
    ((Real.hasDerivAt_cos (p1 u)).comp_hasFDerivAt u p1.hasFDerivAt).smul_const (p1.smulRight e0)
  have hc2 : HasFDerivAt (fun z ↦ Real.sin (p0 z) • p0.smulRight e1)
      ((Real.cos (p0 u) • p0).smulRight (p0.smulRight e1)) u :=
    ((Real.hasDerivAt_sin (p0 u)).comp_hasFDerivAt u p0.hasFDerivAt).smul_const (p0.smulRight e1)
  refine ((hc1.fun_sub hc2).const_add (p0.smulRight e0 + p1.smulRight e1)).congr_fderiv ?_
  ext h v i
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, neg_mul]
  ring

private lemma norm_iterated_fderiv_witnessNonlinearModel_le
    (u : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fderiv ℝ witnessNonlinearModel) u‖ ≤ 2 := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hp0_norm : ‖p0‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [p0] using PiLp.norm_apply_le x 0
  have hp1_norm : ‖p1‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [p1] using PiLp.norm_apply_le x 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  rw [(hasFDerivAt_fderiv_witnessNonlinearModel u).fderiv]
  refine (norm_add_le _ _).trans ?_
  have hb1 : ‖((-Real.sin (p1 u)) • p1).smulRight (p1.smulRight e0)‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
      norm_smul, Real.norm_eq_abs, abs_neg, he0_norm, mul_one]
    calc |Real.sin (p1 u)| * ‖p1‖ * ‖p1‖
        ≤ (1 * 1) * 1 := mul_le_mul
          (mul_le_mul (Real.abs_sin_le_one _) hp1_norm (norm_nonneg _) zero_le_one)
          hp1_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hb2 : ‖((-Real.cos (p0 u)) • p0).smulRight (p0.smulRight e1)‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
      norm_smul, Real.norm_eq_abs, abs_neg, he1_norm, mul_one]
    calc |Real.cos (p0 u)| * ‖p0‖ * ‖p0‖
        ≤ (1 * 1) * 1 := mul_le_mul
          (mul_le_mul (Real.abs_cos_le_one _) hp0_norm (norm_nonneg _) zero_le_one)
          hp0_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  linarith

/-- Joint non-vacuity and domain-inhabitation theorem on `Fin 2` verifying that:
1. `witnessNoiseCov` is positive definite and non-diagonal;
2. `witnessGaussianLaw` is a probability measure with finite second and third moments and exact
   covariance `witnessNoiseCov`;
3. `witnessNonlinearModel` is $C^2$ with nonzero Hessian at `0` and global Hessian bound `2`,
   satisfying the quantitative cross-covariance linearization bound;
4. `witnessTrajectory` is non-constant and simultaneously solves the mean-field EKI,
   covariance-preconditioned gradient flow, mean-field Nesterov EKI, and covariance-preconditioned
   Nesterov flow equations, together with its shear-transformed trajectory under `witnessGL`. -/
theorem witness_fin2_joint_satisfaction :
    witnessNoiseCov.PosDef ∧
      witnessNoiseCov 0 1 ≠ 0 ∧
      IsProbabilityMeasure witnessGaussianLaw ∧
      MemLp id 2 witnessGaussianLaw ∧
      Integrable (fun u ↦ ‖u‖ ^ 3) witnessGaussianLaw ∧
      ContDiff ℝ 2 witnessNonlinearModel ∧
      fderiv ℝ (fderiv ℝ witnessNonlinearModel) 0 ≠ 0 ∧
      (∀ u, ‖fderiv ℝ (fderiv ℝ witnessNonlinearModel) u‖ ≤ 2) ∧
      (∀ v w : EuclideanSpace ℝ (Fin 2),
        let m := ∫ z, z ∂witnessGaussianLaw
        |⟪v, (crossCovMatrix witnessNonlinearModel witnessGaussianLaw).toEuclideanLin w⟫_ℝ -
          ⟪(TauCeti.covMatrix witnessGaussianLaw).toEuclideanLin v,
            (fderiv ℝ witnessNonlinearModel m).adjoint w⟫_ℝ| ≤
          ‖v‖ * ‖w‖ * ∫ u, ‖u - m‖ ^ 3 ∂witnessGaussianLaw) ∧
      witnessTrajectory 0 ≠ witnessTrajectory 1 ∧
      IsMeanFieldEKI id (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (fun _ ↦ ProbabilityTheory.multivariateGaussian witnessMean 1) Set.univ
        witnessTrajectory ∧
      IsMeanFieldNesterovEKI id (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (fun _ ↦ 2)
        (fun _ ↦ ProbabilityTheory.multivariateGaussian witnessMean 1) Set.univ
        witnessTrajectory ∧
      IsCovPrecondNesterovFlow
        ((ekiCost id (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) ∘
          fun v ↦ (↑witnessGL⁻¹ : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (v - witnessMean))
        (fun _ ↦ 2)
        (fun _ ↦ (ProbabilityTheory.multivariateGaussian witnessMean 1).map
          (fun z ↦ (witnessGL : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin z + witnessMean))
        Set.univ
        ((fun z ↦ (witnessGL : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin z + witnessMean) ∘
          witnessTrajectory) := by
  have hprob : IsProbabilityMeasure witnessGaussianLaw := by
    unfold witnessGaussianLaw; infer_instance
  have hmem2 : MemLp id 2 witnessGaussianLaw := by
    unfold witnessGaussianLaw; exact IsGaussian.memLp_two_id
  have hmem3 : Integrable (fun u ↦ ‖u‖ ^ 3) witnessGaussianLaw := by
    unfold witnessGaussianLaw
    simpa using (IsGaussian.memLp_id _ 3 (by simp)).integrable_norm_pow'
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hcd : ContDiff ℝ 2 witnessNonlinearModel := by
    have heq : witnessNonlinearModel =
        fun u ↦ (p0 u + Real.sin (p1 u)) • e0 + (p1 u + Real.cos (p0 u)) • e1 := rfl
    rw [heq]; fun_prop
  have hH_ne : fderiv ℝ (fderiv ℝ witnessNonlinearModel) 0 ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun T ↦ (T e0 e0) 1)
      ((hasFDerivAt_fderiv_witnessNonlinearModel 0).fderiv.symm.trans h0)
    simp [e0] at hval
  have hH_le := norm_iterated_fderiv_witnessNonlinearModel_le
  have hbound : ∀ v w : EuclideanSpace ℝ (Fin 2),
      let m := ∫ z, z ∂witnessGaussianLaw
      |⟪v, (crossCovMatrix witnessNonlinearModel witnessGaussianLaw).toEuclideanLin w⟫_ℝ -
        ⟪(TauCeti.covMatrix witnessGaussianLaw).toEuclideanLin v,
          (fderiv ℝ witnessNonlinearModel m).adjoint w⟫_ℝ| ≤
        ‖v‖ * ‖w‖ * ∫ u, ‖u - m‖ ^ 3 ∂witnessGaussianLaw := fun v w ↦ by
    simpa using abs_inner_crossCovMatrix_sub_covMatrix_fderiv_le hcd hH_le hmem3 v w
  have htraj_ne : witnessTrajectory 0 ≠ witnessTrajectory 1 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp only [witnessTrajectory, PiLp.smul_apply, smul_eq_mul, witnessMean,
      ↓reduceIte, mul_one, neg_zero, Real.exp_zero] at h0
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have htraj_deriv (t : ℝ) : HasDerivAt witnessTrajectory (-witnessTrajectory t) t :=
    ((((hasDerivAt_id' t).fun_neg).exp).congr_deriv (by ring) |>.smul_const witnessMean).congr_deriv
      (neg_smul _ _)
  have hid_aff : (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun v ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v + 0 := by ext v i; simp
  let μ0 : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ProbabilityTheory.multivariateGaussian witnessMean (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hcost_eq : ekiCost id (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
      fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + 0 := by ext u; simp [ekiCost_apply]
  have hdrift_u (t : ℝ) :
      covPrecondGradDrift (ekiCost id (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) μ0 (witnessTrajectory t) =
        -witnessTrajectory t := by
    rw [covPrecondGradDrift_apply,
      TauCeti.Probability.covMatrix_multivariateGaussian witnessMean Matrix.PosSemidef.one,
      hcost_eq, TauCeti.gradient_mul_norm_sq_add 1 0 (witnessTrajectory t), one_smul]
    simp
  have hdrift_mf (t : ℝ) :
      meanFieldEkiDrift id (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 μ0 (witnessTrajectory t) =
        -witnessTrajectory t := by
    have heq := meanFieldEkiDrift_eq_covPrecondGradDrift_of_affine
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 Matrix.isSymm_one 0 μ0
      IsGaussian.memLp_two_id (witnessTrajectory t)
    rw [← hid_aff] at heq
    exact heq.trans (hdrift_u t)
  have hmf1 : IsMeanFieldEKI id (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      (fun _ ↦ μ0) Set.univ witnessTrajectory := fun t _ ↦ by
    rw [hdrift_mf t]; exact htraj_deriv t
  have hflow2 : IsCovPrecondNesterovFlow (ekiCost id (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)
      (fun _ ↦ 2) (fun _ ↦ μ0) Set.univ witnessTrajectory := fun t _ ↦ by
    refine ⟨(htraj_deriv t).differentiableAt, ?_⟩
    rw [show deriv witnessTrajectory = fun s ↦ -witnessTrajectory s from
      funext fun s ↦ (htraj_deriv s).deriv, hdrift_u t]
    refine ((htraj_deriv t).fun_neg.congr_deriv (neg_neg _)).congr_deriv ?_
    ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hmf2 : IsMeanFieldNesterovEKI id (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (fun _ ↦ 2)
      (fun _ ↦ μ0) Set.univ witnessTrajectory := fun t ht ↦ by
    rw [hdrift_mf t, ← hdrift_u t]; exact hflow2 t ht
  have hcost_diff (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) :
      DifferentiableAt ℝ (ekiCost id (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) (witnessTrajectory t) := by
    rw [hcost_eq]; exact (TauCeti.hasGradientAt_mul_norm_sq_add 1 0 _).differentiableAt
  have hflow2_aff := (isCovPrecondNesterovFlow_comp_affine_iff witnessGL witnessMean
    (J := ekiCost id (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) (lam := fun _ ↦ 2) (μ := fun _ ↦ μ0)
    (s := Set.univ) (u := witnessTrajectory)
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ IsGaussian.memLp_two_id) hcost_diff).mpr hflow2
  exact ⟨posDef_witnessNoiseCov, by simp [witnessNoiseCov], hprob, hmem2, hmem3, hcd, hH_ne,
    hH_le, hbound, htraj_ne, hmf1, hmf2, hflow2_aff⟩

end WitnessFin2

end Papers.arxiv_2501_08779
