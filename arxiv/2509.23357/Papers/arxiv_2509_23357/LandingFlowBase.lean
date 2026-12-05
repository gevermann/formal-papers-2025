module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.SteinScore
public import Papers.arxiv_2509_23357.TubularProjectorDeriv

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Denoising Landing Flow Identities, Tubular Estimates, and Exact ($\sigma = 0$) Convergence

Formalizes Section 4 (`sec:landingGradientFlow`, `rem:computation`, eqs. (8)–(10)), Appendix F
Lemmas 20–21 (`lem:accumulationPointsFlowPotential`, `lem:lieDerivativeDistance`), and Theorem 22
(`thm:flowSigma0`) of `arXiv:2509.23357v2`, with an $\mathbb{S}^1$ counterexample to the
$\eta = 0$ gradient claim at accumulation points (`erratum_flowSigma0_eta_zero`), inside
`namespace Papers.«arxiv-2509.23357»`.

## Formalization notes

- Appendix F Theorem 22 (`thm:flowSigma0`, lines 2243 and 2279–2285) concludes
  $\mathrm{grad}\, f(x_*) = 0$
  (and bounds $\|\mathrm{grad}\, f(\pi(x_*))\| \le L\tau$); for $\eta = 0$, trajectories need not
  land on $\mathcal{M}$ and only $\mathrm{grad}_{\mathcal{M}}\, f(\pi(x_*)) = 0$ holds.
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Manifold NNReal RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Section 4 Gradients, Remark 4 Backpropagation Symmetry, and Eq. (10) -/

section LandingIdentities
variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]

/-- Gradient of $\mathrm{d}_\sigma(x) = -\sigma^2 \log p_\sigma(x)$ is $x - \pi_\sigma(x)$. -/
theorem hasGradientAt_smoothedSqDist {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (smoothedSqDist μ σ) (x - tweedieScore μ σ x) x := by
  have hlog := hasGradientAt_log_blurredDensity (μ := μ) hσ x
  rw [hasGradientAt_iff_hasFDerivAt] at hlog ⊢
  refine (hlog.const_smul (-σ ^ 2)).congr_fderiv ?_; ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    inner_sub_left, smul_eq_mul, tweedieScore_eq_posteriorMean hσ x]
  rw [← mul_assoc, show -σ ^ 2 * -(1 / σ ^ 2) = 1 by field_simp [hσ.ne'], one_mul]

/-- Pointwise gradient $\nabla \mathrm{d}_\sigma(x) = x - \pi_\sigma(x)$. -/
theorem gradient_smoothedSqDist {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (smoothedSqDist μ σ) x = x - tweedieScore μ σ x :=
  (hasGradientAt_smoothedSqDist hσ x).gradient

/-- Gradient of $F_\sigma^\eta(x)$ is `landingNegField (tweedieScore μ σ) f η x`. -/
theorem hasGradientAt_regularizedObjective {σ : ℝ} (hσ : 0 < σ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (η : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f (tweedieScore μ σ x)) :
    HasGradientAt (regularizedObjective μ σ f η)
      (landingNegField (tweedieScore μ σ) f η x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hf.hasGradientAt.hasFDerivAt.comp x (hasFDerivAt_tweedieScore (μ := μ) hσ x)).add
    ((hasGradientAt_smoothedSqDist (μ := μ) hσ x).hasFDerivAt.const_smul η)).congr_fderiv ?_
  ext v; simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, landingNegField_def, inner_add_left,
    fderiv_tweedieScore_eq_scoreProjector hσ x, real_inner_smul_left,
    ← ContinuousLinearMap.adjoint_inner_right, scoreProjector_adjoint hσ x]

/-- Pointwise gradient and negative-gradient flow identities for `regularizedObjective`. -/
theorem gradient_regularizedObjective {σ : ℝ} (hσ : 0 < σ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (η : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f (tweedieScore μ σ x)) :
    ∇ (regularizedObjective μ σ f η) x = landingNegField (tweedieScore μ σ) f η x ∧
    -∇ (regularizedObjective μ σ f η) x = landingField (tweedieScore μ σ) f η x :=
  let hg := (hasGradientAt_regularizedObjective hσ η hf).gradient
  ⟨hg, by rw [hg, landingField_eq_neg_landingNegField]⟩
end LandingIdentities

section Remark4AndSymmetry
/-- Remark 4 identity: gradient of $z \mapsto \langle s(z), v\rangle$ is $(s'(x))^\dagger v$. -/
theorem hasGradientAt_inner_const {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {s : E → F} {x : E} (hs : DifferentiableAt ℝ s x) (v : F) :
    HasGradientAt (fun z ↦ ⟪s z, v⟫) ((fderiv ℝ s x).adjoint v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((innerSL ℝ v).hasFDerivAt.comp x hs.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by simp [real_inner_comm])).congr_fderiv ?_
  ext w; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Pointwise Remark 4 gradient formula $\nabla_x \langle s(x), v\rangle = (s'(x))^\dagger v$. -/
theorem gradient_inner_const {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {s : E → F} {x : E} (hs : DifferentiableAt ℝ s x) (v : F) :
    ∇ (fun z ↦ ⟪s z, v⟫) x = (fderiv ℝ s x).adjoint v :=
  (hasGradientAt_inner_const hs v).gradient

/-- When $s'(x)$ is symmetric, `landingBackpropField` coincides with `landingField`. -/
theorem landingBackpropField_eq_landingField_of_isSymmetric {d : ℕ}
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hsym : (fderiv ℝ s x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)).IsSymmetric) :
    landingBackpropField s f η x = landingField s f η x := by
  rw [landingBackpropField_def, ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym), landingField_def]

/-- For $s = \pi_\sigma$, `landingBackpropField` equals `landingField`. -/
theorem landingBackpropField_tweedieScore {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    landingBackpropField (tweedieScore μ σ) f η x = landingField (tweedieScore μ σ) f η x :=
  landingBackpropField_eq_landingField_of_isSymmetric f η (by
    rw [fderiv_tweedieScore_eq_scoreProjector hσ x]; exact scoreProjector_isSymmetric hσ x)

/-- For any $C^2$ gradient map $s = \nabla g$, `landingBackpropField` equals `landingField`. -/
theorem landingBackpropField_gradient {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g x)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) :
    landingBackpropField (∇ g) f η x = landingField (∇ g) f η x :=
  landingBackpropField_eq_landingField_of_isSymmetric f η
    (TauCeti.isSymmetric_of_hasFDerivAt_gradient
      ((hg.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
      ((hg.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt)

/-- Symmetry of the closest-point projection Jacobian $P_0(x)$ on the open reach tube. -/
theorem projJacobian_isSymmetric {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    (projJacobian M x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)).IsSymmetric := by
  obtain ⟨τ', _, hx_tub, hτ'_lt⟩ := exists_tubularNhbd_radius_of_ofReal_infDist_lt hM.1 hx
  intro v w; have hid := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.mono ((isOpen_tubularNhbd M τ').mem_nhds hx_tub) fun y hy ↦
      (hasFDerivAt_sqDist_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ'_lt.le hy).differentiableAt)
    (hasFDerivAt_gradient_sqDist hM hr hx) v w
  simp only [ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply, ContinuousLinearMap.coe_id,
    LinearMap.id_apply, inner_sub_left, inner_sub_right] at hid; linarith

/-- For $s = \pi$ on the open reach tube, `landingBackpropField` equals `exactLandingField`. -/
theorem landingBackpropField_nearestPointProj {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    landingBackpropField (Metric.nearestPointProj M) f η x = exactLandingField M f η x := by
  rw [exactLandingField_def]; exact landingBackpropField_eq_landingField_of_isSymmetric f η
    (by rw [← projJacobian_def]; exact projJacobian_isSymmetric hM hr hx)

/-- Tangential-normal orthogonality $\langle P_0(x)v, x - \pi(x)\rangle = 0$. -/
theorem inner_projJacobian_sub_nearestPointProj_eq_zero {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪projJacobian M x v, x - Metric.nearestPointProj M x⟫ = 0 := by
  refine (mem_normalSubspace_iff.mp (mem_normal_sub_nearestPointProj hM (by omega) x)) _ ?_
  rw [projJacobian_eq_sqDistHessian_inv hM hr hx]; exact Submodule.coe_mem _

/-- The normal displacement $x - \pi(x)$ lies in the kernel of $P_0(x)$. -/
theorem projJacobian_sub_nearestPointProj_eq_zero {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    projJacobian M x (x - Metric.nearestPointProj M x) = 0 ∧
    projJacobian M x (Metric.nearestPointProj M x - x) = 0 := by
  have h1 : projJacobian M x (x - nearestPointProj M x) = 0 := by
    rw [projJacobian_eq_sqDistHessian_inv hM hr hx, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
        (mem_normal_sub_nearestPointProj hM (by omega) x), map_zero, map_zero]
  exact ⟨h1, by rw [← neg_sub x, map_neg, h1, neg_zero]⟩

/-- Eq. (10) (`eq:projectedFlowSigma0`): intrinsic decomposition of `exactLandingField`. -/
theorem exactLandingField_eq {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    let p := Metric.nearestPointProj M x
    exactLandingField M f η x =
      -(((sqDistHessianEquiv hM hr hx).symm
        ((tangentSubspace M p).orthogonalProjectionOnto (∇ f p)) :
          tangentSubspace M p) : EuclideanSpace ℝ (Fin d)) + η • (p - x) := by
  rw [exactLandingField_def, landingField_def, ← projJacobian_def,
    projJacobian_eq_sqDistHessian_inv hM hr hx]; rfl
end Remark4AndSymmetry

/-! ### 2. Appendix F Lemmas 20 and 21 -/

section AppendixELemmas
/-- Lemma 20 (`lem:accumulationPointsFlowPotential`): Riemannian gradient bound at $\pi(x_*)$ for
any $\delta$-approximate stationary point $x_* \in \mathcal{T}(\tilde{\tau})$. -/
theorem accumulationPoint_riemannianGrad_le {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε η δ L C τ_tilde : ℝ} (hτ_pos : 0 < τ)
    (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hL0 : 0 ≤ L) (hC0 : 0 ≤ C)
    (hτ_tilde_pos : 0 < τ_tilde) (hτ_tilde_le : τ_tilde ≤ τ)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : ProjUniformApprox M τ ε s) (hs_maps : MapsTo s (tubularNhbd M τ) (tubularNhbd M τ))
    (hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
    (hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ tubularNhbd M τ_tilde)
    (hstat : ‖landingNegField s f η xStar‖ ≤ δ) :
    ‖riemannianGrad M f (Metric.nearestPointProj M xStar)‖ ≤
      2 * (L + C + η) * ε + 2 * ((τ_tilde * invReach M) / (1 - τ_tilde * invReach M)) * C +
        δ := by
  let pStar := nearestPointProj M xStar; have hxStar_τ := tubularNhbd_mono M hτ_tilde_le hxStar
  have hτ_tilde_lt := (ENNReal.ofReal_le_ofReal hτ_tilde_le).trans_lt hτ_lt
  have hpM := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hxStar_τ
  have hrhs_nonneg : 0 ≤ (τ_tilde * invReach M) / (1 - τ_tilde * invReach M) :=
    div_nonneg (mul_nonneg hτ_tilde_pos.le (invReach_nonneg M))
      (sub_pos.mpr (mul_invReach_lt_one hτ_tilde_pos.le hτ_tilde_lt)).le
  let err : ℝ := (L + C + η) * ε + ((τ_tilde * invReach M) / (1 - τ_tilde * invReach M)) * C
  have herr : 0 ≤ err :=
    add_nonneg (mul_nonneg (add_nonneg (add_nonneg hL0 hC0) hη) hε) (mul_nonneg hrhs_nonneg hC0)
  let xVec := riemannianGrad M f pStar; let yVec := η • (pStar - xStar)
  let z₁ := (fderiv ℝ s xStar) (∇ f (s xStar)); let z₂ := η • (s xStar - xStar)
  have horth : ⟪xVec, yVec⟫ = 0 := (mem_normalSubspace_iff.mp ((normalSubspace M pStar).smul_mem η
    ((show pStar - xStar = -(xStar - pStar) by abel) ▸
      (normalSubspace M pStar).neg_mem (mem_normal_sub_nearestPointProj hM (by omega) _))))
    xVec (riemannianGrad_mem_tangentSubspace M f pStar)
  have hx_z₁ : ‖xVec - z₁‖ ≤ err := by
    rw [show xVec - z₁ = projJacobian M pStar (∇ f pStar - ∇ f (s xStar)) +
        (projJacobian M pStar - projJacobian M xStar) (∇ f (s xStar)) +
        (projJacobian M xStar - fderiv ℝ s xStar) (∇ f (s xStar)) by
      rw [show xVec = projJacobian M pStar (∇ f pStar) by rw [projJacobian_of_mem hM hr hpM]; rfl]
      simp only [z₁, map_sub, sub_apply]; module]
    have ht1 : ‖projJacobian M pStar (∇ f pStar - ∇ f (s xStar))‖ ≤ L * ε := by
      rw [projJacobian_of_mem hM hr hpM, tangentProj_def]
      refine ((tangentSubspace M pStar).norm_starProjection_apply_le _).trans ((hL pStar
        (self_subset_tubularNhbd M hτ_pos hpM) (s xStar) (hs_maps hxStar_τ)).trans ?_)
      rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hs xStar hxStar_τ).1 hL0
    have ht2 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (norm_projJacobian_nearestPointProj_sub_le_of_mem_tubularNhbd hM hr hτ_tilde_lt hxStar)
      (hC (s xStar) (hs_maps hxStar_τ)) (norm_nonneg _) hrhs_nonneg)
    have ht3 : ‖(projJacobian M xStar - fderiv ℝ s xStar) (∇ f (s xStar))‖ ≤ ε * C := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_; rw [norm_sub_rev]
      exact mul_le_mul (hs xStar hxStar_τ).2 (hC (s xStar) (hs_maps hxStar_τ)) (norm_nonneg _) hε
    linarith [(norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3), mul_nonneg hη hε]
  have hy_z₂ : ‖yVec - z₂‖ ≤ err := by
    rw [show yVec - z₂ = η • (pStar - s xStar) by dsimp [yVec, z₂]; module, norm_smul,
      Real.norm_of_nonneg hη, norm_sub_rev]
    nlinarith [mul_le_mul_of_nonneg_left (hs xStar hxStar_τ).1 hη,
      mul_nonneg (add_nonneg hL0 hC0) hε, mul_nonneg hrhs_nonneg hC0]
  have hz₁₂ : ‖z₁ - z₂‖ ≤ δ := by
    rw [show z₁ - z₂ = landingNegField s f η xStar by
      dsimp [z₁, z₂]; rw [landingNegField_def]; module]
    exact hstat
  linarith [(orthogonal_norm_le_of_dist_pair_le horth herr hδ hx_z₁ hy_z₂ hz₁₂).1]

/-- Lemma 21 (`lem:lieDerivativeDistance`): Lie derivative bound for $\mathrm{d}(x)$ along
$x \mapsto -G_s^\eta(x)$ on $\mathcal{T}(\tau)$. -/
theorem lieDerivative_sqDist_le {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε η C : ℝ} (hτ_lt : ENNReal.ofReal τ ≤ Metric.federerReachEdist M) (hη : 0 ≤ η)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hs : ProjUniformApprox M τ ε s) (hs_C : ∀ y ∈ tubularNhbd M τ, ‖∇ f (s y)‖ ≤ C)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ) :
    ⟪∇ (sqDist M) x, landingField s f η x⟫ ≤
      -2 * η * sqDist M x + ε * (C + η) * Real.sqrt (2 * sqDist M x) := by
  let p := nearestPointProj M x
  have hx_tube := ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_lt hx
  have hnorm_eq := (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx_tube).2.1
  have horth : ⟪x - p, -projJacobian M x (∇ f (s x))⟫ = 0 := by
    rw [inner_neg_right, real_inner_comm,
      inner_projJacobian_sub_nearestPointProj_eq_zero hM hr hx_tube, neg_zero]
  have h1 : -⟪x - p, (fderiv ℝ s x - projJacobian M x) (∇ f (s x))⟫ ≤ ε * C * ‖x - p‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hs x hx).2 (hs_C x hx)
        (norm_nonneg _) ((norm_nonneg _).trans (hs x hx).1))) (norm_nonneg _)).trans_eq (by ring)))
  have h2 : ⟪x - p, η • (s x - p)⟫ ≤ ε * η * ‖x - p‖ := by
    rw [real_inner_smul_right]; exact (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hs x hx).1 (norm_nonneg _))) hη).trans_eq (by ring)
  have h3 : ⟪x - p, η • (x - p)⟫ = 2 * η * sqDist M x := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sqDist_def, hnorm_eq]; ring
  have hsqrt : Real.sqrt (2 * sqDist M x) = ‖x - p‖ := by
    rw [sqDist_def, ← hnorm_eq, show 2 * ((1 / 2 : ℝ) * ‖x - p‖ ^ 2) = ‖x - p‖ ^ 2 by ring,
      Real.sqrt_sq (norm_nonneg _)]
  rw [gradient_sqDist hM.1 hM.2.1.isClosed hτ_lt hx, show landingField s f η x =
      -projJacobian M x (∇ f (s x)) - (fderiv ℝ s x - projJacobian M x) (∇ f (s x)) +
        η • (s x - p) - η • (x - p) by rw [landingField_def]; simp only [sub_apply]; module]
  dsimp [p] at horth h1 h2 h3 hsqrt; simp only [inner_sub_right, inner_add_right]
  rw [horth, h3, hsqrt]; linarith
end AppendixELemmas

/-! ### 3. Trajectory Calculus, Theorem 22 ($\sigma = 0$), and $\eta = 0$ Counterexample -/

section FlowSigma0
/-- Within-set derivative of `sqDist M ∘ x` along a curve in $\mathcal{T}(\tau)$. -/
theorem hasDerivWithinAt_sqDist_comp {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_closed : IsClosed M) {τ : ℝ}
    (hτ_le : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ}
    (hx_tube : x t ∈ tubularNhbd M τ) (hxt : HasDerivWithinAt x v s t) :
    HasDerivWithinAt (fun u ↦ sqDist M (x u))
      ⟪x t - Metric.nearestPointProj M (x t), v⟫ s t := by
  simpa only [Function.comp_def, innerSL_apply_apply] using (hasFDerivAt_sqDist_of_mem_tubularNhbd
    hM_ne hM_closed hτ_le hx_tube).comp_hasDerivWithinAt t hxt

/-- Two-sided derivative of `sqDist M ∘ x` along a curve in $\mathcal{T}(\tau)$. -/
theorem hasDerivAt_sqDist_comp {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_closed : IsClosed M) {τ : ℝ}
    (hτ_le : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hx_tube : x t ∈ tubularNhbd M τ) (hxt : HasDerivAt x v t) :
    HasDerivAt (fun u ↦ sqDist M (x u)) ⟪x t - Metric.nearestPointProj M (x t), v⟫ t :=
  hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_sqDist_comp hM_ne hM_closed hτ_le hx_tube hxt.hasDerivWithinAt)

/-- Within-set derivative of $f \circ \pi \circ x$ along a curve in $\mathcal{T}(\tau)$. -/
theorem hasDerivWithinAt_comp_nearestPointProj {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ : ℝ} (hτ_le : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ} (hx_tube : x t ∈ tubularNhbd M τ)
    (hf : DifferentiableAt ℝ f (Metric.nearestPointProj M (x t)))
    (hxt : HasDerivWithinAt x v s t) :
    HasDerivWithinAt (fun u ↦ f (Metric.nearestPointProj M (x u)))
      ⟪∇ f (Metric.nearestPointProj M (x t)), projJacobian M (x t) v⟫ s t := by
  have hπ_diff := (contDiffAt_nearestPointProj hM hr
    (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_le hx_tube)).differentiableAt
      (ENat.one_le_iff_ne_zero_withTop.mp (by exact_mod_cast (show 1 ≤ r - 1 by omega)))
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, projJacobian_def] using
    (hf.hasGradientAt.hasFDerivAt.comp (x t) hπ_diff.hasFDerivAt).comp_hasDerivWithinAt t hxt

/-- Two-sided derivative of $f \circ \pi \circ x$ along a curve in $\mathcal{T}(\tau)$. -/
theorem hasDerivAt_comp_nearestPointProj {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ : ℝ} (hτ_le : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hx_tube : x t ∈ tubularNhbd M τ)
    (hf : DifferentiableAt ℝ f (Metric.nearestPointProj M (x t))) (hxt : HasDerivAt x v t) :
    HasDerivAt (fun u ↦ f (Metric.nearestPointProj M (x u)))
      ⟪∇ f (Metric.nearestPointProj M (x t)), projJacobian M (x t) v⟫ t :=
  hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_comp_nearestPointProj hM hr hτ_le hx_tube hf hxt.hasDerivWithinAt)

private lemma isCompact_infDist_le {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_comp : IsCompact M) (r_rad : ℝ) :
    IsCompact {y | infDist y M ≤ r_rad} := by
  obtain ⟨R, hMR⟩ := hM_comp.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_rad + R)).of_isClosed_subset
    (isClosed_le (continuous_infDist_pt M) continuous_const) fun y hy ↦ ?_
  obtain ⟨p, hpM, hyp⟩ := hM_comp.isClosed.exists_infDist_eq_dist hM_ne y
  exact mem_closedBall.mpr ((dist_triangle y p 0).trans
    (by linarith [hyp, show infDist y M ≤ r_rad from hy, mem_closedBall.mp (hMR hpM)]))

private lemma eq_of_mapClusterPt_of_tendsto {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : ℝ → X} {g : X → Y} {x : X} {y : Y} (hx : MapClusterPt x atTop f)
    (hg : ContinuousAt g x) (htend : Tendsto (fun t ↦ g (f t)) atTop (𝓝 y)) : g x = y :=
  have : (𝓝 x ⊓ map f atTop).NeBot := ⟨hx.ne⟩
  tendsto_nhds_unique (hg.tendsto.mono_left inf_le_left)
    ((by rw [Tendsto, Filter.map_map]; exact htend : Tendsto g (map f atTop) (𝓝 y)).mono_left
      inf_le_right)

private lemma continuousOn_proj_and_jac {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ : ℝ} (hτ_le : ENNReal.ofReal τ ≤ federerReachEdist M) :
    ContinuousOn (nearestPointProj M) (tubularNhbd M τ) ∧
    ContinuousOn (projJacobian M) (tubularNhbd M τ) :=
  have hcd : ∀ z ∈ tubularNhbd M τ, ContDiffAt ℝ ↑(r - 1) (nearestPointProj M) z := fun _ hz ↦
    contDiffAt_nearestPointProj hM hr
      (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_le hz)
  ⟨fun z hz ↦ (hcd z hz).continuousAt.continuousWithinAt, fun z hz ↦ ((hcd z hz).of_le
    (show (1 : ℕ∞ω) ≤ ↑(r - 1) by exact_mod_cast (show 1 ≤ r - 1 by omega))
    ).continuousAt_fderiv one_ne_zero |>.continuousWithinAt⟩

private lemma continuousOn_exactLandingField_tubularNhbd {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ : ℝ} (hτ_le : ENNReal.ofReal τ ≤ federerReachEdist M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hgrad_cont : ContinuousOn (∇ f) M) (η : ℝ) :
    ContinuousOn (exactLandingField M f η) (tubularNhbd M τ) := by
  obtain ⟨hπ, hP⟩ := continuousOn_proj_and_jac hM hr hτ_le
  exact ((hP.clm_apply (hgrad_cont.comp hπ fun z hz ↦ nearestPointProj_mem_of_mem_tubularNhbd hM.1
    hM.2.1.isClosed hτ_le hz)).neg.add ((hπ.sub continuousOn_id).const_smul η)).congr
    fun z _ ↦ by rw [exactLandingField_def, landingField_def, ← projJacobian_def]; rfl

private lemma inner_sub_nearestPointProj_exactLandingField {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (infDist x M) < federerReachEdist M) :
    ⟪x - nearestPointProj M x, exactLandingField M f η x⟫ = -2 * η * sqDist M x := by
  have hnorm := (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx).2.1
  rw [exactLandingField_def, landingField_def, ← projJacobian_def, inner_add_right,
    inner_neg_right, real_inner_comm, inner_projJacobian_sub_nearestPointProj_eq_zero hM hr hx,
    neg_zero, zero_add, ← neg_sub x, smul_neg, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, sqDist_def, hnorm]; ring

private lemma infDist_comp_le_of_mem_tubularNhbd {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ η : ℝ} (hτ_le : ENNReal.ofReal τ ≤ federerReachEdist M) (hη : 0 ≤ η)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {x : ℝ → EuclideanSpace ℝ (Fin d)}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ0 : ∀ y, 0 ≤ χ y)
    (hx_deriv : ∀ t, HasDerivAt x (χ (x t) • exactLandingField M f η (x t)) t)
    {t : ℝ} (ht : 0 ≤ t) (hx_in : ∀ s ∈ Ico 0 t, x s ∈ tubularNhbd M τ) :
    infDist (x t) M ≤ infDist (x 0) M := by
  have hsq_le := image_le_of_deriv_right_le_deriv_boundary
    (((continuous_const.mul ((continuous_infDist_pt M).pow 2)).comp
      (continuous_iff_continuousAt.mpr fun s ↦ (hx_deriv s).continuousAt)).continuousOn :
        ContinuousOn (fun u ↦ sqDist M (x u)) (Icc 0 t))
    (fun s hs ↦ ((hasDerivAt_sqDist_comp hM.1 hM.2.1.isClosed hτ_le (hx_in s hs)
      (hx_deriv s)).hasDerivWithinAt).congr_deriv (by
        rw [real_inner_smul_right, inner_sub_nearestPointProj_exactLandingField hM hr f η
          (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_le (hx_in s hs))]))
    (B := fun _ ↦ sqDist M (x 0)) (B' := fun _ ↦ 0) le_rfl continuousOn_const
    (fun s _ ↦ (hasDerivAt_const s (sqDist M (x 0))).hasDerivWithinAt)
    (fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos (hχ0 (x s))
      (by nlinarith [sqDist_nonneg M (x s)])) (right_mem_Icc.mpr ht)
  change 1 / 2 * infDist (x t) M ^ 2 ≤ 1 / 2 * infDist (x 0) M ^ 2 at hsq_le
  nlinarith [sq_nonneg (infDist (x t) M), sq_nonneg (infDist (x 0) M),
    infDist_nonneg (x := x t) (s := M), infDist_nonneg (x := x 0) (s := M)]

/-- Decay and accumulation-point characterization for any forward integral curve of
`exactLandingField` staying inside $\mathcal{T}(\tau)$ (Theorem 22 analysis half). -/
theorem flowSigma0_of_hasDerivWithinAt {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ η : ℝ} (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) (hη : 0 ≤ η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
    (hgrad_cont : ContinuousOn (∇ f) M) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ tubularNhbd M τ) {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx_init : x 0 = x₀)
    (hx_ode : ∀ t ≥ 0, HasDerivWithinAt x (exactLandingField M f η (x t)) (Ici 0) t ∧
      x t ∈ tubularNhbd M τ) :
    (∀ t ≥ 0, sqDist M (x t) = Real.exp (-2 * η * t) * sqDist M x₀) ∧
    (∀ t ≥ 0, Metric.infDist (x t) M ≤ Metric.infDist x₀ M) ∧
    (∃ xStar, MapClusterPt xStar atTop x) ∧
    ∀ xStar, MapClusterPt xStar atTop x →
      xStar ∈ tubularNhbd M τ ∧ Metric.infDist xStar M ≤ τ ∧
      riemannianGrad M f (Metric.nearestPointProj M xStar) = 0 ∧
      (0 < η → xStar ∈ M ∧ Metric.nearestPointProj M xStar = xStar ∧
        riemannianGrad M f xStar = 0) := by
  have hτ_pos : 0 < τ := infDist_nonneg.trans_lt ((mem_tubularNhbd_iff_infDist_lt hM.1).mp hx₀)
  have hM_sub := self_subset_tubularNhbd M hτ_pos
  have hF_deriv : ∀ t ≥ 0, HasDerivWithinAt
      (fun s ↦ Real.exp (2 * η * s) * sqDist M (x s)) 0 (Ici 0) t := fun t ht ↦ by
    have hx_t := (hx_ode t ht).2
    refine (((Real.hasDerivAt_exp (2 * η * t)).comp t
      ((hasDerivAt_id t).const_mul (2 * η))).hasDerivWithinAt.mul
      (hasDerivWithinAt_sqDist_comp hM.1 hM.2.1.isClosed hτ_lt.le hx_t
        (hx_ode t ht).1)).congr_deriv ?_
    rw [inner_sub_nearestPointProj_exactLandingField hM hr f η
      (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_lt.le hx_t)]
    dsimp only [Function.comp_apply]; ring
  have hdecay : ∀ t ≥ 0, sqDist M (x t) = Real.exp (-2 * η * t) * sqDist M x₀ := fun t ht ↦ by
    have hF_const := constant_of_has_deriv_right_zero (a := 0) (b := t)
      (fun s hs ↦ (hF_deriv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hF_deriv s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩
    rw [mul_zero, Real.exp_zero, one_mul, hx_init] at hF_const
    rw [← one_mul (sqDist M (x t)), ← Real.exp_zero,
      show (0 : ℝ) = -2 * η * t + 2 * η * t by ring, Real.exp_add, mul_assoc, hF_const]
  have hdist_le : ∀ t ≥ 0, infDist (x t) M ≤ infDist x₀ M := fun t ht ↦ by
    have hsq_le := (hdecay t ht) ▸ mul_le_of_le_one_left (sqDist_nonneg M x₀)
      (Real.exp_le_one_iff.mpr (by nlinarith))
    rw [sqDist_def, sqDist_def] at hsq_le
    nlinarith [sq_nonneg (infDist (x t) M), sq_nonneg (infDist x₀ M),
      infDist_nonneg (x := x t) (s := M), infDist_nonneg (x := x₀) (s := M)]
  let K : Set (EuclideanSpace ℝ (Fin d)) := {y | infDist y M ≤ infDist x₀ M}
  have hK_comp : IsCompact K := isCompact_infDist_le hM.1 hM.2.1 (infDist x₀ M)
  have hKU : K ⊆ tubularNhbd M τ := fun y (hy : infDist y M ≤ infDist x₀ M) ↦
    (mem_tubularNhbd_iff_infDist_lt hM.1).mpr
      (hy.trans_lt ((mem_tubularNhbd_iff_infDist_lt hM.1).mp hx₀))
  let F_u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ‖projJacobian M z (∇ f (nearestPointProj M z))‖ ^ 2
  let u : ℝ → ℝ := fun t ↦ F_u (x t); let g : ℝ → ℝ := fun t ↦ f (nearestPointProj M (x t))
  have hg_deriv : ∀ t ≥ 0, HasDerivWithinAt g (-u t) (Ici 0) t := fun t ht ↦ by
    have hx_t := (hx_ode t ht).2
    have hxr := ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_lt.le hx_t
    have hpM := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hx_t
    refine (hasDerivWithinAt_comp_nearestPointProj hM hr hτ_lt.le hx_t
      ((hf_diff _ (hM_sub hpM)).differentiableAt ((isOpen_tubularNhbd M τ).mem_nhds (hM_sub hpM)))
      (hx_ode t ht).1).congr_deriv ?_
    have hsym := (projJacobian_isSymmetric hM hr hxr (∇ f (nearestPointProj M (x t)))
      (projJacobian M (x t) (∇ f (nearestPointProj M (x t))))).symm
    change ⟪_, projJacobian M (x t) _⟫ = ⟪projJacobian M (x t) _, _⟫ at hsym
    rw [exactLandingField_def, landingField_def, ← projJacobian_def, map_add, map_neg, map_smul,
      (projJacobian_sub_nearestPointProj_eq_zero hM hr hxr).2, smul_zero, add_zero,
      inner_neg_right, hsym, real_inner_self_eq_norm_sq]
  obtain ⟨p_min, _, hp_min⟩ := hM.2.1.exists_isMinOn hM.1 (hf_diff.continuousOn.mono hM_sub)
  have hg_lim := TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht ⊢; exact (hg_deriv t ht.le).mono Ioi_subset_Ici_self)
      (fun t _ ↦ neg_nonpos.mpr (sq_nonneg _))) ⟨f p_min, by
        rintro _ ⟨t, ht, rfl⟩; exact hp_min (nearestPointProj_mem_of_mem_tubularNhbd hM.1
          hM.2.1.isClosed hτ_lt.le (hx_ode t ht).2)⟩
  have hu_int : IntegrableOn u (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa using (integrableOn_Ioi_deriv_of_nonpos (a := 0) (g := g) (g' := fun t ↦ -u t)
      (hg_deriv 0 le_rfl).continuousWithinAt (fun t (ht : 0 < t) ↦ (hg_deriv t ht.le).hasDerivAt
        (Ici_mem_nhds ht)) (fun t _ ↦ neg_nonpos.mpr (sq_nonneg _)) hg_lim).neg
  obtain ⟨hπ_cont, hP_cont⟩ := continuousOn_proj_and_jac hM hr hτ_lt.le
  have hFu_cont_U : ContinuousOn F_u (tubularNhbd M τ) :=
    (hP_cont.clm_apply (hgrad_cont.comp hπ_cont fun z hz ↦
      nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hz)).norm.pow 2
  obtain ⟨z_max, _, hz_max⟩ := hK_comp.exists_isMaxOn ⟨x₀, (le_rfl : infDist x₀ M ≤ infDist x₀ M)⟩
    ((continuousOn_exactLandingField_tubularNhbd hM hr hτ_lt.le hgrad_cont η).mono hKU).norm
  have hu_tend : Tendsto u atTop (𝓝 0) := ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn
    hu_int ((hK_comp.uniformContinuousOn_of_continuous (hFu_cont_U.mono hKU)).comp
      ((convex_Ici 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (C := ‖exactLandingField M f η z_max‖₊) (fun t ht ↦ (hx_ode t ht).1)
        (fun t ht ↦ hz_max (hdist_le t ht))).uniformContinuousOn (fun t ht ↦ hdist_le t ht))
  refine ⟨hdecay, hdist_le, (hK_comp.exists_mapClusterPt_of_frequently
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hdist_le t ht).frequently).imp
    fun _ h ↦ h.2, fun xStar hxStar_cl ↦ ?_⟩
  have hxStar_U : xStar ∈ tubularNhbd M τ := hKU ((isClosed_le (continuous_infDist_pt M)
    continuous_const).mem_of_mapClusterPt hxStar_cl
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hdist_le t ht))
  have hFu0 : F_u xStar = 0 := eq_of_mapClusterPt_of_tendsto hxStar_cl
    (hFu_cont_U.continuousAt ((isOpen_tubularNhbd M τ).mem_nhds hxStar_U)) hu_tend
  have hP0_zero : projJacobian M xStar (∇ f (nearestPointProj M xStar)) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hFu0)
  have hriem_zero : riemannianGrad M f (nearestPointProj M xStar) = 0 := by
    have hxr := ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_lt.le hxStar_U
    rw [projJacobian_eq_sqDistHessian_inv hM hr hxr, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ZeroMemClass.coe_eq_zero] at hP0_zero
    rw [riemannianGrad_def, tangentProj_def, ← Submodule.coe_orthogonalProjectionOnto_apply,
      (sqDistHessianEquiv hM hr hxr).symm.injective (hP0_zero.trans (map_zero _).symm),
      ZeroMemClass.coe_zero]
  refine ⟨hxStar_U, ((mem_tubularNhbd_iff_infDist_lt hM.1).mp hxStar_U).le, hriem_zero,
    fun hη_pos ↦ ?_⟩
  have hinf0 : infDist xStar M = 0 := by
    have hsq0 := eq_of_mapClusterPt_of_tendsto hxStar_cl
      ((continuous_const.mul ((continuous_infDist_pt M).pow 2)).continuousAt.congr
        (.of_forall fun z ↦ (sqDist_def M z).symm))
      ((zero_mul (sqDist M x₀) ▸ (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by linarith : (0 : ℝ) < 2 * η)))).mul_const
          (sqDist M x₀)).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp only; rw [hdecay t ht]; simp only [Function.comp_apply, id_eq, neg_mul, mul_assoc]))
    rw [sqDist_def] at hsq0; nlinarith [sq_eq_zero_iff.mp (by linarith : infDist xStar M ^ 2 = 0)]
  have hxStar_M := (hM.2.1.isClosed.mem_iff_infDist_zero hM.1).mpr hinf0
  exact ⟨hxStar_M, nearestPointProj_of_mem hxStar_M,
    by simpa [nearestPointProj_of_mem hxStar_M] using hriem_zero⟩

/-- Theorem 22 (`thm:flowSigma0`): global forward existence, exact exponential distance decay,
and accumulation-point Riemannian criticality for the exact ($\sigma = 0$) landing flow starting
in $\mathcal{T}(\tau)$ ($0 < \tau < \tau_{\mathcal{M}}$). -/
theorem flowSigma0 {d k r : ℕ} {τ₀ M_bound : ℝ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : InManifoldClass k r τ₀ M_bound M) (hr : 3 ≤ r) {τ L η : ℝ}
    (hτ_pos : 0 < τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
    (hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    (hη : 0 ≤ η) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ tubularNhbd M τ) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
      x 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivAt x (exactLandingField M f η (x t)) t ∧ x t ∈ tubularNhbd M τ) ∧
      (∀ t ≥ 0, sqDist M (x t) = Real.exp (-2 * η * t) * sqDist M x₀) ∧
      (∃ xStar, MapClusterPt xStar atTop x) ∧
      ∀ xStar, MapClusterPt xStar atTop x →
        xStar ∈ tubularNhbd M τ ∧ Metric.infDist xStar M ≤ τ ∧
        riemannianGrad M f (Metric.nearestPointProj M xStar) = 0 ∧
        (0 < η → xStar ∈ M ∧ Metric.nearestPointProj M xStar = xStar ∧
          riemannianGrad M f xStar = 0) := by
  have hr2 : 2 ≤ r := by omega
  have hM_τ : InManifoldClass k r τ M_bound M :=
    ⟨hM.1, hM.2.1, hM.2.2.1, hτ_pos.le, hτ_lt, hM.2.2.2.2.2⟩
  have hM_sub := self_subset_tubularNhbd M hτ_pos
  have hgrad_cont_M : ContinuousOn (∇ f) M := (LipschitzOnWith.of_dist_le_mul
    (K := (max L 0).toNNReal) fun x hx y hy ↦ by
      rw [Real.coe_toNNReal _ (le_max_right L 0), dist_eq_norm, dist_eq_norm]
      exact (hL x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left L 0)
        (norm_nonneg _))).continuousOn.mono hM_sub
  obtain ⟨p_max, _, hp_max⟩ := hM.2.1.exists_isMaxOn hM.1 hgrad_cont_M.norm
  let C_f : ℝ := ‖∇ f p_max‖; let r₀ : ℝ := infDist x₀ M
  have hr₀_lt : r₀ < τ := (mem_tubularNhbd_iff_infDist_lt hM.1).mp hx₀
  obtain ⟨χ, hχ_cd, hχ_range, hχ_one, hχ_cpt, hχ_tsupp⟩ :=
    (isCompact_infDist_le hM.1 hM.2.1 r₀).exists_contDiff_cutoff (isOpen_tubularNhbd M τ)
      fun y (hy : infDist y M ≤ r₀) ↦ (mem_tubularNhbd_iff_infDist_lt hM.1).mpr (hy.trans_lt hr₀_lt)
  let K₁ : Set (EuclideanSpace ℝ (Fin d)) := tsupport χ
  have hx₀_K₁ : x₀ ∈ K₁ := subset_tsupport χ (Function.mem_support.mpr
    ((interior_subset (hχ_one (le_rfl : infDist x₀ M ≤ r₀)) : χ x₀ = 1) ▸ one_ne_zero))
  obtain ⟨z₁, hz₁_K₁, hz₁_max⟩ :=
    hχ_cpt.isCompact.exists_isMaxOn ⟨x₀, hx₀_K₁⟩ (continuous_infDist_pt M).continuousOn
  let τ₁ : ℝ := infDist z₁ M; let δ : ℝ := τ - τ₁
  have hδ_pos : 0 < δ := sub_pos.mpr ((mem_tubularNhbd_iff_infDist_lt hM.1).mp (hχ_tsupp hz₁_K₁))
  obtain ⟨z_V, _, hz_V_max⟩ := hχ_cpt.isCompact.exists_isMaxOn ⟨x₀, hx₀_K₁⟩
    ((continuousOn_exactLandingField_tubularNhbd hM hr2 hτ_lt.le hgrad_cont_M η).mono hχ_tsupp).norm
  obtain ⟨z_χ, _, hz_χ_max⟩ := hχ_cpt.isCompact.exists_isMaxOn ⟨x₀, hx₀_K₁⟩
    (hχ_cd.continuous_fderiv (by simp)).norm.continuousOn
  let B_V : ℝ := ‖exactLandingField M f η z_V‖; let K_χ : ℝ := ‖fderiv ℝ χ z_χ‖
  have hχ_lip : ∀ y z, |χ y - χ z| ≤ K_χ * dist y z := fun y z ↦ by
    have hlip := lipschitzWith_of_nnNorm_fderiv_le (C := K_χ.toNNReal)
      (hχ_cd.differentiable (by simp)) fun w ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal K_χ (norm_nonneg _)]
        by_cases hw : w ∈ K₁; · exact hz_χ_max hw
        · rw [← TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.gradient_of_notMem_tsupport hw,
            norm_zero]; exact norm_nonneg _
    simpa only [Real.dist_eq, Real.coe_toNNReal K_χ (norm_nonneg _)] using hlip.dist_le_mul y z
  let A : ℝ := (1 - τ * invReach M)⁻¹
  let L_P : ℝ := A ^ 2 * ((3 * invReach M + τ * M_bound) * A ^ 2 + 2 * invReach M)
  let L_V : ℝ := A ^ 2 * max L 0 + L_P * C_f + η * (A + 1)
  let K_cut : ℝ := max (K_χ * B_V + L_V) (2 * B_V / δ)
  let v_cut := fun y ↦ χ y • exactLandingField M f η y
  have hP_bd : ∀ w ∈ tubularNhbd M τ, ‖projJacobian M w‖ ≤ A := fun w hw ↦ by
    rw [norm_projJacobian_eq_norm_sqDistHessian_inv hM_τ hr2
      (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_lt.le hw)]
    exact norm_sqDistHessianEquiv_symm_le_of_mem_tubularNhbd hM_τ hr2 hτ_lt hw
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hP_bd x₀ hx₀)
  have hLP0 : 0 ≤ L_P := by have := hM.2.2.2.2.2.1.le; have := invReach_nonneg M; positivity
  have hv_cut_bd : ∀ y, ‖v_cut y‖ ≤ B_V := fun y ↦ by
    by_cases hy : y ∈ K₁
    · rw [show v_cut y = χ y • exactLandingField M f η y from rfl, norm_smul,
        Real.norm_of_nonneg (hχ_range ⟨y, rfl⟩).1]
      exact (mul_le_mul (hχ_range ⟨y, rfl⟩).2 (hz_V_max hy) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    · simp only [v_cut, image_eq_zero_of_notMem_tsupport hy, zero_smul, norm_zero]; positivity
  have hseg_V : ∀ y z, segment ℝ y z ⊆ tubularNhbd M τ →
      ‖exactLandingField M f η y - exactLandingField M f η z‖ ≤ L_V * ‖y - z‖ := fun y z hseg ↦ by
    let proj := nearestPointProj M
    have hπ_lip : ‖proj y - proj z‖ ≤ A * ‖y - z‖ := by
      simpa only [projJacobian_def] using (convex_segment z y
        ).norm_image_sub_le_of_norm_hasFDerivWithin_le (fun w hw ↦ ((contDiffAt_nearestPointProj hM
          hr2 (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_lt.le (hseg
            (segment_symm ℝ z y ▸ hw)))).differentiableAt (ENat.one_le_iff_ne_zero_withTop.mp
              (by exact_mod_cast (show 1 ≤ r - 1 by omega)))).hasFDerivAt.hasFDerivWithinAt)
        (fun w hw ↦ hP_bd w (hseg (segment_symm ℝ z y ▸ hw)))
        (left_mem_segment ℝ z y) (right_mem_segment ℝ z y)
    have hP_lip := norm_projJacobian_sub_le_of_segment hM_τ hr (segment_symm ℝ y z ▸ hseg)
    have hm : ∀ w ∈ segment ℝ y z, proj w ∈ M := fun w hw ↦
      nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le (hseg hw)
    have hq_M := hm _ (right_mem_segment ℝ y z)
    have hgrad_diff := ((hL _ (hM_sub (hm _ (left_mem_segment ℝ y z))) _ (hM_sub hq_M)).trans
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hπ_lip (le_max_right L 0))
    have h_eq : exactLandingField M f η y - exactLandingField M f η z =
        -(projJacobian M y (∇ f (proj y) - ∇ f (proj z)) + (projJacobian M y - projJacobian M z)
          (∇ f (proj z))) + η • ((proj y - proj z) - (y - z)) := by
      simp only [exactLandingField_def, landingField_def, ← projJacobian_def, map_sub, sub_apply]
      module
    have h1 := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hP_bd y (hseg (left_mem_segment ℝ y z))) hgrad_diff (norm_nonneg _) hA0)
    have h2 := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hP_lip (hp_max hq_M) (norm_nonneg _) (mul_nonneg hLP0 (norm_nonneg _)))
    have h3 : ‖η • ((proj y - proj z) - (y - z))‖ ≤ η * (A + 1) * ‖y - z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hη]; exact (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add hπ_lip le_rfl)) hη).trans_eq (by ring)
    have hnorm := h_eq.symm ▸ (norm_add_le _ _).trans (add_le_add
      ((norm_neg _).le.trans ((norm_add_le _ _).trans (add_le_add h1 h2))) h3)
    dsimp [L_V, L_P, A, C_f] at *; linarith
  have hv_lip : LipschitzWith K_cut.toNNReal v_cut := LipschitzWith.of_dist_le_mul fun y z ↦ by
    rw [Real.coe_toNNReal _ (le_trans (by positivity) (le_max_left _ _)), dist_eq_norm]
    by_cases hfar : δ ≤ dist y z
    · refine ((norm_sub_le _ _).trans (add_le_add (hv_cut_bd y) (hv_cut_bd z))).trans ?_
      rw [show B_V + B_V = (2 * B_V / δ) * δ by field_simp [hδ_pos.ne']; ring]
      exact (mul_le_mul_of_nonneg_left hfar (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    · rw [not_le] at hfar
      have hcut_aux : ∀ a b, a ∈ K₁ → dist a b < δ →
          ‖v_cut a - v_cut b‖ ≤ (K_χ * B_V + L_V) * dist a b := fun a b haK hab ↦ by
        have hseg : segment ℝ a b ⊆ tubularNhbd M τ := fun w ⟨c, e, hc, he, hce, hweq⟩ ↦ by
          rw [mem_tubularNhbd_iff_infDist_lt hM.1]
          have hwa : dist w a ≤ dist a b := by
            rw [dist_comm a b, ← hweq, dist_eq_norm, show c • a + e • b - a = e • (b - a) by
              rw [show c = 1 - e by linarith]; module, norm_smul, Real.norm_of_nonneg he,
              ← dist_eq_norm]; exact mul_le_of_le_one_left dist_nonneg (by linarith)
          obtain ⟨p, hpM, hyp⟩ := hM.2.1.isClosed.exists_infDist_eq_dist hM.1 a
          linarith [infDist_le_dist_of_mem (x := w) hpM, dist_triangle w a p, hyp,
            show infDist a M ≤ τ₁ from hz₁_max haK, show δ = τ - τ₁ from rfl]
        rw [show v_cut a - v_cut b = (χ a - χ b) • exactLandingField M f η a +
            χ b • (exactLandingField M f η a - exactLandingField M f η b) by dsimp [v_cut]; module]
        have h1 : ‖(χ a - χ b) • exactLandingField M f η a‖ ≤ K_χ * B_V * dist a b := by
          rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul (hχ_lip a b) (hz_V_max haK)
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) dist_nonneg)).trans_eq (by ring)
        have h2 : ‖χ b • (exactLandingField M f η a - exactLandingField M f η b)‖ ≤
            L_V * dist a b := by
          rw [norm_smul, Real.norm_of_nonneg (hχ_range ⟨b, rfl⟩).1]; exact (mul_le_mul
            (hχ_range ⟨b, rfl⟩).2 ((hseg_V a b hseg).trans_eq (by rw [dist_eq_norm]))
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
      by_cases hyK : y ∈ K₁
      · exact (hcut_aux y z hyK hfar).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      · by_cases hzK : z ∈ K₁
        · rw [norm_sub_rev, dist_comm]; exact (hcut_aux z y hzK (dist_comm y z ▸ hfar)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
        · rw [show v_cut y = 0 by simp [v_cut, image_eq_zero_of_notMem_tsupport hyK],
            show v_cut z = 0 by simp [v_cut, image_eq_zero_of_notMem_tsupport hzK], sub_self,
            norm_zero]; exact mul_nonneg (le_trans (by positivity) (le_max_left _ _)) dist_nonneg
  let x := fun t ↦ TauCeti.flowOfLipschitz v_cut hv_lip t x₀
  have hx0 : x 0 = x₀ := Flow.map_zero_apply _ x₀
  have hx_vcut : ∀ t, HasDerivAt x (v_cut (x t)) t :=
    fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hv_lip x₀ t
  have hx_tube : ∀ t ≥ 0, x t ∈ tubularNhbd M τ := fun T hT ↦ by
    by_contra hnot
    let E_bad : Set ℝ := {t ∈ Icc 0 T | x t ∉ tubularNhbd M τ}
    have hE_closed : IsClosed E_bad := isClosed_Icc.inter
      ((isOpen_tubularNhbd M τ).isClosed_compl.preimage
        (continuous_iff_continuousAt.mpr fun t ↦ (hx_vcut t).continuousAt))
    have hE_bdd : BddBelow E_bad := ⟨0, fun _ h ↦ h.1.1⟩
    have ht_e_mem : sInf E_bad ∈ E_bad := hE_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hnot⟩ hE_bdd
    have hinf_le := infDist_comp_le_of_mem_tubularNhbd hM hr2 hτ_lt.le hη f
      (fun y ↦ (hχ_range ⟨y, rfl⟩).1) hx_vcut ht_e_mem.1.1 fun s hs ↦ by
        by_contra hs_bad
        linarith [csInf_le hE_bdd ⟨⟨hs.1, hs.2.le.trans ht_e_mem.1.2⟩, hs_bad⟩, hs.2]
    exact ht_e_mem.2 ((mem_tubularNhbd_iff_infDist_lt hM.1).mpr ((hx0 ▸ hinf_le).trans_lt hr₀_lt))
  have hx_ode : ∀ t ≥ 0, HasDerivAt x (exactLandingField M f η (x t)) t ∧
      x t ∈ tubularNhbd M τ := fun t ht ↦ by
    have hx_K : infDist (x t) M ≤ r₀ := by
      simpa only [r₀, hx0] using infDist_comp_le_of_mem_tubularNhbd hM hr2 hτ_lt.le hη f
        (fun y ↦ (hχ_range ⟨y, rfl⟩).1) hx_vcut ht fun s hs ↦ hx_tube s hs.1
    have h1 := hx_vcut t
    rw [show v_cut (x t) = exactLandingField M f η (x t) from by
      change χ (x t) • _ = _
      rw [(interior_subset (hχ_one hx_K) : χ (x t) = 1), one_smul]] at h1
    exact ⟨h1, hx_tube t ht⟩
  obtain ⟨hdecay, -, hcl, hcrit⟩ := flowSigma0_of_hasDerivWithinAt hM hr2 hτ_lt hη hf_diff
    hgrad_cont_M hx₀ hx0 fun t ht ↦ ⟨(hx_ode t ht).1.hasDerivWithinAt, (hx_ode t ht).2⟩
  exact ⟨x, hx0, hx_ode, hdecay, hcl, hcrit⟩

/-- $\mathbb{S}^1$ counterexample witnessing the $\eta = 0$ erratum in Theorem 22
(`thm:flowSigma0`, lines 2243 and 2279–2285): starting at $x_0 = \frac{1}{2} e_1 \in
\mathcal{T}(1)$ with $f(y) =
(y_0 - 1) y_1$, the constant curve $x(t) \equiv x_0$ solves the $\sigma = 0, \eta = 0$ landing
flow and accumulates at $x_0 \notin \mathbb{S}^1$, where $\nabla f(x_0) \neq 0$ and
$\mathrm{P}_{\mathrm{T}_{\pi(x_0)}\mathbb{S}^1}\nabla f(x_0) \neq 0$. -/
theorem erratum_flowSigma0_eta_zero :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0 - 1) * y 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • unitCircleBase
    x₀ ∈ tubularNhbd unitCircle 1 ∧
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ x₀) (exactLandingField unitCircle f 0 x₀) t) ∧
    MapClusterPt x₀ atTop (fun _ : ℝ ↦ x₀) ∧ x₀ ∉ unitCircle ∧ ∇ f x₀ ≠ 0 ∧
    tangentProj unitCircle (Metric.nearestPointProj unitCircle x₀) (∇ f x₀) ≠ 0 := by
  intro f x₀
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitCircleBase, mul_one]
  have hπx₀ : nearestPointProj unitCircle x₀ = unitCircleBase := by
    rw [nearestPointProj_unitCircle
      (fun h ↦ by rw [h, norm_zero] at hx₀_norm; norm_num at hx₀_norm), hx₀_norm]
    dsimp [x₀]; rw [smul_smul]; norm_num
  have hx₀_tub : x₀ ∈ tubularNhbd unitCircle 1 := by
    rw [tubularNhbd_eq_biUnion_ball, mem_iUnion₂]
    refine ⟨unitCircleBase, unitCircleBase_mem_unitCircle, ?_⟩
    rw [mem_ball, dist_eq_norm, show x₀ - unitCircleBase = (-1 / 2 : ℝ) • unitCircleBase by
      dsimp [x₀]; module, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by norm_num),
      norm_unitCircleBase]; norm_num
  have hgrad_f : ∀ y : EuclideanSpace ℝ (Fin 2), ∇ f y = !₂[y 1, y 0 - 1] := fun y ↦ by
    refine (hasGradientAt_iff_hasFDerivAt.mpr <|
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.sub_const 1).mul
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt).congr_fderiv ?_).gradient
    ext v; simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; norm_num; ring
  have hV0 : exactLandingField unitCircle f 0 x₀ = 0 := by
    rw [exactLandingField_def, landingField_def, hπx₀, hgrad_f unitCircleBase,
      show (!₂[unitCircleBase 1, unitCircleBase 0 - 1] : EuclideanSpace ℝ (Fin 2)) = 0 by
        ext i; fin_cases i <;> simp [unitCircleBase_def], map_zero, neg_zero, zero_smul, add_zero]
  have hgrad_x₀ : ∇ f x₀ = !₂[0, -1 / 2] := by
    rw [hgrad_f x₀]; ext i; fin_cases i <;> simp [x₀, unitCircleBase_def]; norm_num
  have hgrad_ne0 : ∇ f x₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v ↦ v 1) h0; rw [hgrad_x₀] at h1; norm_num at h1
  have htan_eq : tangentProj unitCircle (nearestPointProj unitCircle x₀) (∇ f x₀) = ∇ f x₀ := by
    rw [hπx₀, tangentProj_def, Submodule.starProjection_eq_self_iff,
      mem_tangentSubspace_unitCircle_iff unitCircleBase_mem_unitCircle, hgrad_x₀, PiLp.inner_apply,
      Fin.sum_univ_two]; simp [unitCircleBase_def]
  refine ⟨hx₀_tub, fun t ↦ by simpa [hV0] using hasDerivAt_const t x₀,
    tendsto_const_nhds.mapClusterPt,
    by rw [unitCircle_def, mem_sphere, dist_zero_right, hx₀_norm]; norm_num,
    hgrad_ne0, by rwa [htan_eq]⟩
end FlowSigma0

end

end Papers.arxiv_2509_23357
