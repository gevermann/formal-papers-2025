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

public import PaperLib.Geometry.Euclidean.ReachEstimates
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.ShapeOperator
public import TauCeti.MeasureTheory.Function.AreaFormula.Integral
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Core Definitions for *Landing with the Score: Riemannian Optimization through Denoising*

This module formalizes the shared mathematical definitions, operators, and problem formulations of
`arXiv:2509.23357v2` inside `namespace Papers.«arxiv-2509.23357»`, built directly on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `tangentSubspace`, `normalSubspace`, `tangentProj`, `normalProj`: intrinsic tangent and normal
  subspaces $\mathrm{T}_p\mathcal{M}, \mathrm{N}_p\mathcal{M} \subseteq \mathbb{R}^d$ and their
  orthogonal projections $\mathrm{P}_{\mathrm{T}_p\mathcal{M}},
  \mathrm{P}_{\mathrm{N}_p\mathcal{M}}$.
- `sqDist`, `tubularNhbd`, `invReach`, `projJacobian`, `riemannianGrad`: squared distance
  $\mathrm{d}(x) = \frac{1}{2}\mathrm{dist}_{\mathcal{M}}(x)^2$, open tubular neighborhood
  $\mathcal{T}(\tau)$, totalization-safe reciprocal reach $1/\tau_{\mathcal{M}}$, closest-point
  projection Jacobian $P_0(x) = \pi'(x)$, and Riemannian gradient
  $\mathrm{grad}_{\mathcal{M}} f(p) = \mathrm{P}_{\mathrm{T}_p\mathcal{M}}\nabla f(p)$.
- `mongeProj`, `mongeSourceSet`, `mongeChart`, `mongeRadius`, `InManifoldClass`: Monge (graph)
  charts $\psi_p$ and Divol's manifold regularity class $\mathbf{\mathcal{M}}_r(\tau, M)$.
- `manifoldVolume`, `HasSmoothManifoldDensity`: submanifold volume measure
  $\mathrm{Vol}_{\mathcal{M}} = \mu_{\mathrm{H}}^k\llcorner\mathcal{M}$ and smooth Radon–Nikodym
  densities $\frac{\mathrm{d}\mu}{\mathrm{d}\mathrm{Vol}_{\mathcal{M}}} \in C^r(\mathcal{M})$.
- `gaussianNormConst`, `gaussianKernel`, `blurredDensity`, `posteriorMeasure`, `posteriorMean`,
  `posteriorCov`: Gaussian heat kernel $\phi_\sigma$, blurred density
  $p_\sigma = \phi_\sigma * \mu$, tilted posterior $\nu_{x,\sigma}$, mean
  $\mathbb{E}\nu_{x,\sigma}$, and covariance operator $\mathrm{Cov}(\nu_{x,\sigma})$.
- `smoothedSqDist`, `linkFunction`, `steinScore`, `tweedieScore`, `scoreProjector`: smoothed
  squared distance $\mathrm{d}_\sigma(x)$, link function $\ell_\sigma(x)$, Stein score
  $\nabla\log p_\sigma(x)$, Tweedie score $\pi_\sigma(x)$, and score Jacobian $P_\sigma(x)$.
- `gaussianTailG0`, `gaussianTailG2`, `csmLossScale`, `smLossScale`, `csmLoss`: Gaussian tail
  integrals $\mathrm{G}_0(R), \mathrm{G}_2(R)$ and conditional/marginal score-matching losses.
- `ScoreUniformApprox`, `ProjUniformApprox`, `ProjUniformApproxStrict`, `regularizedObjective`,
  `landingNegField`, `landingField`, `landingBackpropField`, `exactLandingField`,
  `discretizedLandingStep`, `discretizedLandingIterates`, `tubularStepBound`, `drgdStep`,
  `drgdIterates`, `drgdSmoothnessConst`: denoising landing flow (DLF) and denoising Riemannian
  gradient descent (DRGD) vector fields, iterates, and step-size constants.
- `brockettCost`, `stateRollout`, `ioBehaviorSet`, `trackingObjective`, `unitCircle`,
  `unitCircleBase`: orthogonal-group Brockett cost, discrete-time input-output behavior manifold,
  quadratic tracking cost, and the unit circle $\mathbb{S}^1 \subseteq \mathbb{R}^2$.

## Source correspondence

- Section 1 (`eq:manifoldOptimizationProblem`, `eq:linkFunction`), Section 2.1
  (`sec:manifoldsDistanceFunctions`), Section 2.2 (`sec:scoreFunctionOnManifolds`,
  `eq:approximateScoreProjection`), Section 3 (`sec:scoreRetractionProjection`,
  `eq:sigmaDistanceProjection`), Section 4 (`sec:landingGradientFlow`, `rem:computation`,
  `eq:scoreUniformBounds`–`eq:projectedFlowSigma0`), Section 5 (`sec:gradientDescent`,
  `eq:riemannianGradientDescent`), Sections 6.1–6.2 (`sec:dataDriven`, `eq:systemDynamics`,
  `eq:referenceTrackingObjective`, `eq:trackingObjective`), Appendix B (`sec:manifoldConcepts`,
  `lem:divolManifold`, `sec:densityOnManifold`), Appendix C (`sec:steinScore`), Appendix D
  (`sec:diffusionModels`, `eq:conditionalScoreMatchingLoss`), Appendix E.5
  (`cor:uniformScoreProjectionJacobian`), Appendix F
  (`eq:projectionCovarianceUniformEstimateConcrete`, `eq:projectedFlowDynamics`), Appendix G.1
  (`sec:projectedFlowDiscretized`, `eq:projectedFlowDiscretized`), and Appendix G.3
  (`lem:secondMomentGaussianDecay`) of `arXiv:2509.23357v2` (`iclr2026_conference_camera.tex`).
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function Manifold MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Manifold Matrix NNReal RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Submanifold Geometry, Distance, Reach, Monge Charts, and Surface Densities -/

/-- Intrinsic tangent subspace $\mathrm{T}_p\mathcal{M} \subseteq \mathbb{R}^d$ of a subset
$\mathcal{M} \subseteq \mathbb{R}^d$ at $p$, defined via
`Manifold.submanifoldTangentSubspace`. -/
@[expose] def tangentSubspace {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M p

/-- Definitional unfolding of `tangentSubspace`. -/
theorem tangentSubspace_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    tangentSubspace M p =
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M p := by
  rfl

/-- On Euclidean space $\mathbb{R}^d$, `tangentSubspace M p` coincides with the linear span of
`tangentConeAt ℝ M p`. -/
theorem tangentSubspace_eq_span_tangentConeAt {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    tangentSubspace M p = Submodule.span ℝ (tangentConeAt ℝ M p) := by
  simp [tangentSubspace_def, Manifold.submanifoldTangentSubspace_def]

/-- Intrinsic normal subspace $\mathrm{N}_p\mathcal{M} = (\mathrm{T}_p\mathcal{M})^\perp \subseteq
\mathbb{R}^d$ at $p$. -/
@[expose] def normalSubspace {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (tangentSubspace M p)ᗮ

/-- Definitional unfolding of `normalSubspace`. -/
theorem normalSubspace_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    normalSubspace M p = (tangentSubspace M p)ᗮ := by
  rfl

/-- Membership in `normalSubspace M p` means orthogonality to `tangentSubspace M p`. -/
@[simp]
theorem mem_normalSubspace_iff {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    {p v : EuclideanSpace ℝ (Fin d)} :
    v ∈ normalSubspace M p ↔ ∀ w ∈ tangentSubspace M p, ⟪w, v⟫ = 0 := by
  rw [normalSubspace_def]
  exact Submodule.mem_orthogonal (tangentSubspace M p) v

/-- Orthogonal projection $\mathrm{P}_{\mathrm{T}_p\mathcal{M}} : \mathbb{R}^d \toL[\mathbb{R}]
\mathbb{R}^d$ onto the tangent space $\mathrm{T}_p\mathcal{M}$. -/
@[expose] def tangentProj {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (tangentSubspace M p).starProjection

/-- Definitional unfolding of `tangentProj`. -/
theorem tangentProj_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    tangentProj M p = (tangentSubspace M p).starProjection := by
  rfl

/-- Evaluation of `tangentProj`. -/
theorem tangentProj_apply {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p v : EuclideanSpace ℝ (Fin d)) :
    tangentProj M p v = (tangentSubspace M p).starProjection v := by
  rfl

/-- Orthogonal projection $\mathrm{P}_{\mathrm{N}_p\mathcal{M}} : \mathbb{R}^d \toL[\mathbb{R}]
\mathbb{R}^d$ onto the normal space $\mathrm{N}_p\mathcal{M}$. -/
@[expose] def normalProj {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (normalSubspace M p).starProjection

/-- Definitional unfolding of `normalProj`. -/
theorem normalProj_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    normalProj M p = (normalSubspace M p).starProjection := by
  rfl

/-- Evaluation of `normalProj`. -/
theorem normalProj_apply {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p v : EuclideanSpace ℝ (Fin d)) :
    normalProj M p v = (normalSubspace M p).starProjection v := by
  rfl

/-- Orthogonal decomposition $v = \mathrm{P}_{\mathrm{T}_p\mathcal{M}} v +
\mathrm{P}_{\mathrm{N}_p\mathcal{M}} v$ on $\mathbb{R}^d$. -/
@[simp]
theorem tangentProj_add_normalProj_apply {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p v : EuclideanSpace ℝ (Fin d)) :
    tangentProj M p v + normalProj M p v = v := by
  rw [tangentProj_def, normalProj_def, normalSubspace_def]
  exact Submodule.starProjection_add_starProjection_orthogonal v

/-- Half-squared Euclidean distance $\mathrm{d}(x) = \frac{1}{2}\mathrm{dist}_{\mathcal{M}}(x)^2$
to a subset $\mathcal{M} \subseteq \mathbb{R}^d$. -/
@[expose] def sqDist {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
  : ℝ :=
  (1 / 2 : ℝ) * Metric.infDist x M ^ 2

/-- Definitional unfolding of `sqDist`. -/
theorem sqDist_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    sqDist M x = (1 / 2 : ℝ) * Metric.infDist x M ^ 2 := by
  rfl

/-- The squared distance function $\mathrm{d}(x)$ is nonnegative. -/
theorem sqDist_nonneg {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ sqDist M x := by
  rw [sqDist_def]; positivity

/-- For $p \in \mathcal{M}$, $\mathrm{d}(p) = 0$. -/
@[simp]
theorem sqDist_of_mem {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) : sqDist M p = 0 := by
  simp [sqDist_def, Metric.infDist_zero_of_mem hp]

/-- Variational formula $\mathrm{d}(x) = \inf_{p \in \mathcal{M}} \frac{1}{2}\|x - p\|^2$ when
$\mathcal{M}$ is nonempty. -/
theorem sqDist_eq_iInf {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))} (hM : M.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    sqDist M x = ⨅ p : M, (1 / 2 : ℝ) * ‖x - p.1‖ ^ 2 := by
  have : Nonempty M := hM.to_subtype
  have hbdd : BddBelow (range fun p : M ↦ (1 / 2 : ℝ) * ‖x - p.1‖ ^ 2) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; positivity⟩
  rw [sqDist_def]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun p ↦ ?_
    rw [← dist_eq_norm]
    have hle : Metric.infDist x M ≤ dist x p.1 := Metric.infDist_le_dist_of_mem p.2
    have h0 : 0 ≤ Metric.infDist x M := Metric.infDist_nonneg
    gcongr
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set r : ℝ := Metric.infDist x M
    have hr0 : 0 ≤ r := Metric.infDist_nonneg
    set δ : ℝ := min 1 (ε / (2 * (r + 1)))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    obtain ⟨p, hpM, hxp⟩ := (Metric.infDist_lt_iff hM).mp (lt_add_of_pos_right r hδ)
    have h1 : ⨅ q : M, (1 / 2 : ℝ) * ‖x - q.1‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - p‖ ^ 2 :=
      ciInf_le hbdd ⟨p, hpM⟩
    rw [← dist_eq_norm] at h1
    have hsq : dist x p ^ 2 < (r + δ) ^ 2 :=
      sq_lt_sq' (by linarith [dist_nonneg (x := x) (y := p)]) hxp
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ ε / (2 * (r + 1)) := min_le_right _ _
    have hstep : δ * (2 * r + δ) ≤ ε := by
      calc δ * (2 * r + δ) ≤ δ * (2 * (r + 1)) := by nlinarith
        _ ≤ (ε / (2 * (r + 1))) * (2 * (r + 1)) :=
            mul_le_mul_of_nonneg_right hδ2 (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    linarith

/-- Open tubular neighborhood $\mathcal{T}(\tau) = \bigcup_{p \in \mathcal{M}} B_\tau(p)$ of radius
$\tau$ around $\mathcal{M}$, realized via `Metric.thickening τ M`. -/
@[expose] def tubularNhbd {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.thickening τ M

/-- Definitional unfolding of `tubularNhbd`. -/
theorem tubularNhbd_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    tubularNhbd M τ = Metric.thickening τ M := by
  rfl

/-- Union-of-balls characterization $\mathcal{T}(\tau) = \bigcup_{p \in \mathcal{M}} B_\tau(p)$. -/
theorem tubularNhbd_eq_biUnion_ball {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    tubularNhbd M τ = ⋃ p ∈ M, Metric.ball p τ := by
  rw [tubularNhbd_def, Metric.thickening_eq_biUnion_ball]

/-- Every tubular neighborhood $\mathcal{T}(\tau)$ is open. -/
theorem isOpen_tubularNhbd {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    IsOpen (tubularNhbd M τ) := by
  rw [tubularNhbd_def]
  exact Metric.isOpen_thickening

/-- For nonempty $\mathcal{M}$, membership in $\mathcal{T}(\tau)$ is equivalent to
$\mathrm{dist}_{\mathcal{M}}(x) < \tau$. -/
theorem mem_tubularNhbd_iff_infDist_lt {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : M.Nonempty) {τ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ tubularNhbd M τ ↔ Metric.infDist x M < τ := by
  rw [tubularNhbd_eq_biUnion_ball, mem_iUnion₂, Metric.infDist_lt_iff hM]
  simp only [Metric.mem_ball, exists_prop]

/-- Monotonicity of tubular neighborhoods in the radius. -/
theorem tubularNhbd_mono {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) {τ₁ τ₂ : ℝ}
    (h : τ₁ ≤ τ₂) : tubularNhbd M τ₁ ⊆ tubularNhbd M τ₂ := by
  rw [tubularNhbd_def, tubularNhbd_def]
  exact Metric.thickening_mono h M

/-- For $\tau > 0$, $\mathcal{M} \subseteq \mathcal{T}(\tau)$. -/
theorem self_subset_tubularNhbd {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) {τ : ℝ}
    (hτ : 0 < τ) : M ⊆ tubularNhbd M τ := by
  rw [tubularNhbd_def]
  exact Metric.self_subset_thickening hτ M

/-- Closure characterization $\overline{\mathcal{T}(\tau)} = \{x \mid
\mathrm{dist}_{\mathcal{M}}(x) \le \tau\}$ for nonempty closed $\mathcal{M} \subseteq
\mathbb{R}^d$ and $\tau > 0$. -/
theorem closure_tubularNhbd_eq {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_closed : IsClosed M) {τ : ℝ} (hτ : 0 < τ) :
    closure (tubularNhbd M τ) = {x | Metric.infDist x M ≤ τ} := by
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · refine closure_minimal (fun y hy ↦ ?_)
      (isClosed_le (Metric.continuous_infDist_pt M) continuous_const)
    exact ((mem_tubularNhbd_iff_infDist_lt hM_ne).mp hy).le
  · obtain ⟨p, hpM, hxp⟩ := hM_closed.exists_infDist_eq_dist hM_ne x
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hxp0 : x = p
    · subst hxp0
      exact ⟨x, self_subset_tubularNhbd M hτ hpM, Metric.mem_ball_self hε⟩
    · have hd_pos : 0 < dist x p := dist_pos.mpr hxp0
      set t : ℝ := min (1 / 2) (ε / (2 * dist x p))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
      have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      set y : EuclideanSpace ℝ (Fin d) := (1 - t) • x + t • p
      refine ⟨y, ?_, ?_⟩
      · rw [tubularNhbd_eq_biUnion_ball, mem_iUnion₂]
        refine ⟨p, hpM, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, show y - p = (1 - t) • (x - p) by simp [y]; module,
          norm_smul, Real.norm_of_nonneg (sub_pos.mpr ht_lt).le, ← dist_eq_norm, ← hxp]
        calc (1 - t) * Metric.infDist x M ≤ (1 - t) * τ :=
              mul_le_mul_of_nonneg_left hx (sub_pos.mpr ht_lt).le
          _ < 1 * τ := mul_lt_mul_of_pos_right (sub_lt_self 1 ht_pos) hτ
          _ = τ := one_mul τ
      · rw [dist_eq_norm, show x - y = t • (x - p) by simp [y]; module,
          norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
        have htle : t ≤ ε / (2 * dist x p) := min_le_right _ _
        calc t * dist x p ≤ (ε / (2 * dist x p)) * dist x p :=
              mul_le_mul_of_nonneg_right htle hd_pos.le
          _ = ε / 2 := by field_simp [hd_pos.ne']
          _ < ε := half_lt_self hε

/-- Totalization-safe reciprocal reach $1 / \tau_{\mathcal{M}} :=
(\mathrm{reach}_{\mathrm{e}}(\mathcal{M})^{-1}).\mathrm{toReal} \in [0, \infty)$, equal to
$(\mathrm{federerReach}\mathcal{M})^{-1}$ for every subset $\mathcal{M}$ (in particular $0$
when $\mathrm{reach}_{\mathrm{e}}(\mathcal{M}) = \infty$). -/
@[expose] def invReach {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ((Metric.federerReachEdist M)⁻¹).toReal

/-- Definitional unfolding of `invReach`. -/
theorem invReach_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) :
    invReach M = ((Metric.federerReachEdist M)⁻¹).toReal := by
  rfl

/-- `invReach M` is always nonnegative. -/
theorem invReach_nonneg {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ invReach M := by
  rw [invReach_def]
  exact ENNReal.toReal_nonneg

/-- `invReach M` equals `(Metric.federerReach M)⁻¹` for every set `M`. -/
theorem invReach_eq_inv_federerReach {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) :
    invReach M = (Metric.federerReach M)⁻¹ := by
  rw [invReach_def, Metric.federerReach_def, ENNReal.toReal_inv]

/-- When $\mathrm{reach}_{\mathrm{e}}(\mathcal{M}) = \infty$, `invReach M = 0`. -/
@[simp]
theorem invReach_of_eq_top {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (htop : Metric.federerReachEdist M = ⊤) :
    invReach M = 0 := by
  simp [invReach_def, htop]

/-- If $0 \le \tau$ and $\mathrm{ENNReal.ofReal}\,\tau <
\mathrm{reach}_{\mathrm{e}}(\mathcal{M})$, then
$\tau \cdot \mathrm{invReach}(\mathcal{M}) < 1$. -/
theorem mul_invReach_lt_one {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))} {τ : ℝ}
    (hτ_nonneg : 0 ≤ τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) :
    τ * invReach M < 1 := by
  rcases eq_or_ne (Metric.federerReachEdist M) ⊤ with htop | htop
  · simp [invReach_of_eq_top htop]
  · have hpos_edist : 0 < Metric.federerReachEdist M :=
      (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ).trans_lt hτ_lt
    have hR_pos : 0 < Metric.federerReach M := by
      rw [Metric.federerReach_def]
      exact ENNReal.toReal_pos hpos_edist.ne' htop
    have hlt_real : τ < Metric.federerReach M := by
      have h1 := (ENNReal.ofReal_lt_iff_lt_toReal hτ_nonneg htop).mp hτ_lt
      rwa [← Metric.federerReach_def] at h1
    rw [invReach_eq_inv_federerReach, ← div_eq_mul_inv, div_lt_one hR_pos]
    exact hlt_real

/-- Jacobian $P_0(x) = \pi'(x)$ of the closest-point projection
`Metric.nearestPointProj M` at $x \in \mathbb{R}^d$. -/
@[expose] def projJacobian {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (Metric.nearestPointProj M) x

/-- Definitional unfolding of `projJacobian`. -/
theorem projJacobian_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    projJacobian M x = fderiv ℝ (Metric.nearestPointProj M) x := by
  rfl

/-- Riemannian gradient $\mathrm{grad}_{\mathcal{M}} f(p) =
\mathrm{P}_{\mathrm{T}_p\mathcal{M}} \nabla f(p)$ of an ambient function $f : \mathbb{R}^d \to
\mathbb{R}$ at $p$. -/
@[expose] def riemannianGrad {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  tangentProj M p (∇ f p)

/-- Definitional unfolding of `riemannianGrad`. -/
theorem riemannianGrad_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    riemannianGrad M f p = tangentProj M p (∇ f p) := by
  rfl

/-- The Riemannian gradient $\mathrm{grad}_{\mathcal{M}} f(p)$ belongs to
$\mathrm{T}_p\mathcal{M}$. -/
@[simp]
theorem riemannianGrad_mem_tangentSubspace {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    riemannianGrad M f p ∈ tangentSubspace M p := by
  rw [riemannianGrad_def, tangentProj_def]
  exact Submodule.starProjection_apply_mem (tangentSubspace M p) (∇ f p)

/-- Orthogonal tangent-space projection map $\mathrm{pr}_p : \mathbb{R}^d \to
\mathrm{T}_p\mathcal{M}$, $q \mapsto \mathrm{P}_{\mathrm{T}_p\mathcal{M}}(q - p)$. -/
@[expose] def mongeProj {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
  (p q : EuclideanSpace ℝ (Fin d)) :
    tangentSubspace M p :=
  (tangentSubspace M p).orthogonalProjectionOnto (q - p)

/-- Definitional unfolding of `mongeProj`. -/
theorem mongeProj_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p q : EuclideanSpace ℝ (Fin d)) :
    mongeProj M p q = (tangentSubspace M p).orthogonalProjectionOnto (q - p) := by
  rfl

/-- Ambient coercion of `mongeProj M p q` equals `tangentProj M p (q - p)`. -/
@[simp]
theorem coe_mongeProj_apply {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p q : EuclideanSpace ℝ (Fin d)) :
    (mongeProj M p q : EuclideanSpace ℝ (Fin d)) = tangentProj M p (q - p) := by
  simp [mongeProj_def, tangentProj_def]

/-- Canonical local domain in $\mathcal{M}$ around $p \in \mathcal{M}$ on which
$\mathrm{pr}_p$ is inverted to form the Monge (graph) chart $\psi_p$: $\mathcal{M}$ itself
when $\mathrm{reach}_{\mathrm{e}}(\mathcal{M}) = \infty$, and $\mathcal{M} \cap
B_{\tau_{\mathcal{M}}/3}(p)$ when $\mathrm{reach}_{\mathrm{e}}(\mathcal{M}) < \infty$. -/
@[expose] def mongeSourceSet {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  if Metric.federerReachEdist M = ⊤ then M
  else M ∩ Metric.ball p (Metric.federerReach M / 3)

/-- Definitional unfolding of `mongeSourceSet`. -/
theorem mongeSourceSet_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    mongeSourceSet M p =
      if Metric.federerReachEdist M = ⊤ then M
      else M ∩ Metric.ball p (Metric.federerReach M / 3) := by
  rfl

/-- When $\mathrm{reach}_{\mathrm{e}}(\mathcal{M}) = \infty$, `mongeSourceSet M p = M`. -/
@[simp]
theorem mongeSourceSet_of_eq_top {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (htop : Metric.federerReachEdist M = ⊤) (p : EuclideanSpace ℝ (Fin d)) :
    mongeSourceSet M p = M := by
  simp [mongeSourceSet_def, htop]

/-- When $\mathrm{reach}_{\mathrm{e}}(\mathcal{M}) < \infty$, `mongeSourceSet M p = M ∩
Metric.ball p (Metric.federerReach M / 3)`. -/
theorem mongeSourceSet_of_ne_top {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (htop : Metric.federerReachEdist M ≠ ⊤) (p : EuclideanSpace ℝ (Fin d)) :
    mongeSourceSet M p = M ∩ Metric.ball p (Metric.federerReach M / 3) := by
  simp [mongeSourceSet_def, htop]

/-- Monge (graph) chart $\psi_p : \mathrm{T}_p\mathcal{M} \to \mathbb{R}^d$, defined as the local
inverse of $\mathrm{pr}_p$ on `mongeSourceSet M p`. -/
@[expose] def mongeChart {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d))
  :
    tangentSubspace M p → EuclideanSpace ℝ (Fin d) :=
  Function.invFunOn (mongeProj M p) (mongeSourceSet M p)

/-- Definitional unfolding of `mongeChart`. -/
theorem mongeChart_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    mongeChart M p = Function.invFunOn (mongeProj M p) (mongeSourceSet M p) := by
  rfl

/-- Pointwise evaluation of `mongeChart`. -/
theorem mongeChart_apply {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (z : tangentSubspace M p) :
    mongeChart M p z = Function.invFunOn (mongeProj M p) (mongeSourceSet M p) z := by
  rfl

/-- Radius $\min\{\tau_{\mathcal{M}}, M_{\mathrm{bound}}\} / 4$ of the tangent ball domain
$B_{\min\{\tau_{\mathcal{M}}, M\}/4}^{\mathrm{T}_p\mathcal{M}}(0)$ of the Monge chart $\psi_p$,
handling infinite reach seamlessly via `ENNReal`. -/
@[expose] def mongeRadius {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (M_bound : ℝ) : ℝ :=
  (min (Metric.federerReachEdist M) (ENNReal.ofReal M_bound)).toReal / 4

/-- Definitional unfolding of `mongeRadius`. -/
theorem mongeRadius_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (M_bound : ℝ) :
    mongeRadius M M_bound =
      (min (Metric.federerReachEdist M) (ENNReal.ofReal M_bound)).toReal / 4 := by
  rfl

/-- Divol's manifold regularity class $\mathcal{M} \in
\mathbf{\mathcal{M}}_r(\tau, M_{\mathrm{bound}})$: $\mathcal{M} \subseteq \mathbb{R}^d$ is a
nonempty compact boundaryless $k$-dimensional $C^r$ embedded submanifold with reach
$\tau_{\mathcal{M}} > \tau \ge 0$, $M_{\mathrm{bound}} > 0$, and Monge charts $\psi_p$ that are
$C^r$ on $B_{\min\{\tau_{\mathcal{M}}, M_{\mathrm{bound}}\}/4}(0) \cap \mathrm{T}_p\mathcal{M}$
with derivatives of orders $1 \le m \le r$ uniformly bounded in operator norm by
$M_{\mathrm{bound}}$. -/
@[expose] def InManifoldClass {d : ℕ} (k r : ℕ) (τ M_bound : ℝ)
    (M : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  M.Nonempty ∧
  IsCompact M ∧
  Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M ∧
  0 ≤ τ ∧
  ENNReal.ofReal τ < Metric.federerReachEdist M ∧
  0 < M_bound ∧
  ∀ p ∈ M,
    ContDiffOn ℝ r (mongeChart M p)
      (Metric.ball (0 : tangentSubspace M p) (mongeRadius M M_bound)) ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
      ∀ z ∈ Metric.ball (0 : tangentSubspace M p) (mongeRadius M M_bound),
        ‖iteratedFDeriv ℝ m (mongeChart M p) z‖ ≤ M_bound

/-- Definitional unfolding of `InManifoldClass`. -/
theorem inManifoldClass_def {d : ℕ} (k r : ℕ) (τ M_bound : ℝ)
    (M : Set (EuclideanSpace ℝ (Fin d))) :
    InManifoldClass k r τ M_bound M ↔
      M.Nonempty ∧
      IsCompact M ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M ∧
      0 ≤ τ ∧
      ENNReal.ofReal τ < Metric.federerReachEdist M ∧
      0 < M_bound ∧
      ∀ p ∈ M,
        ContDiffOn ℝ r (mongeChart M p)
          (Metric.ball (0 : tangentSubspace M p) (mongeRadius M M_bound)) ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ r →
          ∀ z ∈ Metric.ball (0 : tangentSubspace M p) (mongeRadius M M_bound),
            ‖iteratedFDeriv ℝ m (mongeChart M p) z‖ ≤ M_bound :=
  Iff.rfl

/-- Submanifold volume measure $\mathrm{Vol}_{\mathcal{M}} = \mu_{\mathrm{H}}^k \llcorner
\mathcal{M}$ on a $k$-dimensional subset $\mathcal{M} \subseteq \mathbb{R}^d$, using `TauCeti`'s
normalized Euclidean Hausdorff measure `μHE[k]`. -/
@[expose] def manifoldVolume {d : ℕ} (k : ℕ) (M : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (μHE[k]).restrict M

/-- Definitional unfolding of `manifoldVolume`. -/
theorem manifoldVolume_def {d : ℕ} (k : ℕ) (M : Set (EuclideanSpace ℝ (Fin d))) :
    manifoldVolume k M = (μHE[k]).restrict M := by
  rfl

/-- Predicate asserting that $\mu$ has Radon–Nikodym density $\rho =
\frac{\mathrm{d}\mu}{\mathrm{d}\mathrm{Vol}_{\mathcal{M}}} \in C^r(\mathcal{M})$ with respect
to $\mathrm{Vol}_{\mathcal{M}}$: $\mu = \rho \,\mathrm{d}\mathrm{Vol}_{\mathcal{M}}$
with $\rho \ge 0$ on $\mathcal{M}$ and around every $p \in \mathcal{M}$ there is an open ambient
neighborhood $U \ni p$ and $g \in C^r(U)$ agreeing with $\rho$ on $\mathcal{M} \cap U$. -/
@[expose] def HasSmoothManifoldDensity {d : ℕ} (k : ℕ) (r : ℕ∞ω)
    (M : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  μ = (manifoldVolume k M).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) ∧
  (∀ y ∈ M, 0 ≤ ρ y) ∧
  (∀ p ∈ M, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
    IsOpen U ∧ p ∈ U ∧ ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiffOn ℝ r g U ∧ Set.EqOn ρ g (M ∩ U))

/-- Definitional unfolding of `HasSmoothManifoldDensity`. -/
theorem hasSmoothManifoldDensity_def {d : ℕ} (k : ℕ) (r : ℕ∞ω)
    (M : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasSmoothManifoldDensity k r M μ ρ ↔
      μ = (manifoldVolume k M).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) ∧
      (∀ y ∈ M, 0 ≤ ρ y) ∧
      (∀ p ∈ M, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
        IsOpen U ∧ p ∈ U ∧ ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiffOn ℝ r g U ∧ Set.EqOn ρ g (M ∩ U)) :=
  Iff.rfl

/-! ### 2. Gaussian Smoothing, Stein Score, Link Function, Posterior Moments, and CSM Loss -/

/-- Gaussian normalizing constant $Z_\sigma = (2\pi\sigma^2)^{n/2}$ in dimension $n$. -/
@[expose] def gaussianNormConst (n : ℕ) (σ : ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2)

/-- Definitional unfolding of `gaussianNormConst`. -/
theorem gaussianNormConst_def (n : ℕ) (σ : ℝ) :
    gaussianNormConst n σ = (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) := by
  rfl

/-- For $\sigma \neq 0$, $Z_\sigma > 0$. -/
theorem gaussianNormConst_pos (n : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    0 < gaussianNormConst n σ := by
  rw [gaussianNormConst_def]
  have hbase : 0 < 2 * Real.pi * σ ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hσ)
  exact Real.rpow_pos_of_pos hbase _

/-- Ambient isotropic Gaussian heat kernel $\phi_\sigma(x) = Z_\sigma^{-1}
e^{-\|x\|^2 / (2\sigma^2)}$ on $\mathbb{R}^d$. -/
@[expose] def gaussianKernel (d : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (gaussianNormConst d σ)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def (d : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel d σ x =
      (gaussianNormConst d σ)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- For $\sigma \neq 0$, the Gaussian kernel $\phi_\sigma(x)$ is strictly positive everywhere. -/
theorem gaussianKernel_pos {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianKernel d σ x := by
  rw [gaussianKernel_def]
  exact mul_pos (inv_pos.mpr (gaussianNormConst_pos d hσ)) (Real.exp_pos _)

/-- Gaussian-blurred density $p_\sigma(x) = \int_{\mathbb{R}^d}
\phi_\sigma(x - y)\,\mathrm{d}\mu(y)$ of a Borel measure $\mu$ on $\mathbb{R}^d$. -/
@[expose] def blurredDensity {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, gaussianKernel d σ (x - y) ∂μ

/-- Definitional unfolding of `blurredDensity`. -/
theorem blurredDensity_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    blurredDensity μ σ x = ∫ y, gaussianKernel d σ (x - y) ∂μ := by
  rfl

/-- Denoising posterior measure $\nu_{x,\sigma}(E) = \frac{1}{p_\sigma(x)} \int_E
\phi_\sigma(x - y)\,\mathrm{d}\mu(y)$ observing $x$ under Gaussian noise of scale $\sigma$ and
prior $\mu$, realized canonically via `MeasureTheory.Measure.tilted`. -/
@[expose] def posteriorMeasure {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  μ.tilted (fun y ↦ -‖x - y‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `posteriorMeasure`. -/
theorem posteriorMeasure_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    posteriorMeasure μ σ x = μ.tilted (fun y ↦ -‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- Posterior mean $\mathbb{E}\nu_{x,\sigma} =
\int_{\mathbb{R}^d} y\,\mathrm{d}\nu_{x,\sigma}(y)$. -/
@[expose] def posteriorMean {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ y, y ∂(posteriorMeasure μ σ x)

/-- Definitional unfolding of `posteriorMean`. -/
theorem posteriorMean_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    posteriorMean μ σ x = ∫ y, y ∂(posteriorMeasure μ σ x) := by
  rfl

/-- Posterior covariance operator $\mathrm{Cov}(\nu_{x,\sigma}) : \mathbb{R}^d
\toL[\mathbb{R}] \mathbb{R}^d$, sending $v \mapsto \int \langle y - \mathbb{E}\nu_{x,\sigma},
v\rangle (y - \mathbb{E}\nu_{x,\sigma})\,\mathrm{d}\nu_{x,\sigma}(y)$. -/
@[expose] def posteriorCov {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∫ y, (innerSL ℝ (y - posteriorMean μ σ x)).smulRight (y - posteriorMean μ σ x)
    ∂(posteriorMeasure μ σ x)

/-- Definitional unfolding of `posteriorCov`. -/
theorem posteriorCov_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    posteriorCov μ σ x =
      ∫ y, (innerSL ℝ (y - posteriorMean μ σ x)).smulRight (y - posteriorMean μ σ x)
        ∂(posteriorMeasure μ σ x) := by
  rfl

/-- Smoothed squared distance $\mathrm{d}_\sigma(x) = -\sigma^2 \log p_\sigma(x)$. -/
@[expose] def smoothedSqDist {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -σ ^ 2 * Real.log (blurredDensity μ σ x)

/-- Definitional unfolding of `smoothedSqDist`. -/
theorem smoothedSqDist_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothedSqDist μ σ x = -σ ^ 2 * Real.log (blurredDensity μ σ x) := by
  rfl

/-- Link function $\ell_\sigma(x) = \frac{1}{2}\|x\|^2 + \sigma^2 \log p_\sigma(x)$
(Section 1, `eq:linkFunction`). -/
@[expose] def linkFunction {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + σ ^ 2 * Real.log (blurredDensity μ σ x)

/-- Definitional unfolding of `linkFunction`. -/
theorem linkFunction_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linkFunction μ σ x = (1 / 2 : ℝ) * ‖x‖ ^ 2 + σ ^ 2 * Real.log (blurredDensity μ σ x) := by
  rfl

/-- Relation $\ell_\sigma(x) = \frac{1}{2}\|x\|^2 - \mathrm{d}_\sigma(x)$ between the link function
and the smoothed squared distance (`eq:linkFunction`, `eq:sigmaDistanceProjection`). -/
theorem linkFunction_eq_half_norm_sq_sub_smoothedSqDist {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linkFunction μ σ x = (1 / 2 : ℝ) * ‖x‖ ^ 2 - smoothedSqDist μ σ x := by
  simp [linkFunction_def, smoothedSqDist_def]

/-- Stein score function $\nabla \log p_\sigma(x)$ of the diffused distribution $p_\sigma$. -/
@[expose] def steinScore {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∇ (fun z ↦ Real.log (blurredDensity μ σ z)) x

/-- Definitional unfolding of `steinScore`. -/
theorem steinScore_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    steinScore μ σ x = ∇ (fun z ↦ Real.log (blurredDensity μ σ z)) x := by
  rfl

/-- Tweedie score / approximate projection
$\pi_\sigma(x) = x + \sigma^2 \nabla \log p_\sigma(x)$. -/
@[expose] def tweedieScore {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + σ ^ 2 • steinScore μ σ x

/-- Definitional unfolding of `tweedieScore`. -/
theorem tweedieScore_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tweedieScore μ σ x = x + σ ^ 2 • steinScore μ σ x := by
  rfl

/-- Approximate tangent projector / score Jacobian
$P_\sigma(x) = I + \sigma^2 \nabla^2 \log p_\sigma(x)$. -/
@[expose] def scoreProjector {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + σ ^ 2 • fderiv ℝ (steinScore μ σ) x

/-- Definitional unfolding of `scoreProjector`. -/
theorem scoreProjector_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scoreProjector μ σ x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + σ ^ 2 • fderiv ℝ (steinScore μ σ) x :=
  rfl

/-- Zeroth-moment standard Gaussian tail $\mathrm{G}_0(R) = (2\pi)^{-n/2} \int_{\mathbb{R}^n
\setminus B_R(0)} e^{-\|u\|^2/2}\,\mathrm{d}u$. -/
@[expose] def gaussianTailG0 (n : ℕ) (R : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) *
    ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, Real.exp (-‖u‖ ^ 2 / 2)

/-- Definitional unfolding of `gaussianTailG0`. -/
theorem gaussianTailG0_def (n : ℕ) (R : ℝ) :
    gaussianTailG0 n R =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, Real.exp (-‖u‖ ^ 2 / 2) := by
  rfl

/-- Second-moment standard Gaussian tail $\mathrm{G}_2(R) = (2\pi)^{-n/2} \int_{\mathbb{R}^n
\setminus B_R(0)} \|u\|^2 e^{-\|u\|^2/2}\,\mathrm{d}u$. -/
@[expose] def gaussianTailG2 (n : ℕ) (R : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) *
    ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / 2)

/-- Definitional unfolding of `gaussianTailG2`. -/
theorem gaussianTailG2_def (n : ℕ) (R : ℝ) :
    gaussianTailG2 n R =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / 2) :=
  rfl

/-- Fixed-scale conditional score-matching loss $L_{\mathrm{CSM},\sigma}(\hat{s}) =
\int_{\mathbb{R}^d} \int_{\mathbb{R}^d} \sigma^2 \|\hat{s}(x) + \frac{1}{\sigma^2}(x - x_0)\|^2
\phi_\sigma(x - x_0)\,\mathrm{d}x\,\mathrm{d}\mu(x_0)$. -/
@[expose] def csmLossScale {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x₀,
    (∫ x, σ ^ 2 * ‖sHat x + (1 / σ ^ 2) • (x - x₀)‖ ^ 2 * gaussianKernel d σ (x - x₀)) ∂μ

/-- Definitional unfolding of `csmLossScale`. -/
theorem csmLossScale_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    csmLossScale μ σ sHat =
      ∫ x₀,
        (∫ x, σ ^ 2 * ‖sHat x + (1 / σ ^ 2) • (x - x₀)‖ ^ 2 * gaussianKernel d σ (x - x₀)) ∂μ := by
  rfl

/-- Fixed-scale marginal score-matching loss
$L_{\mathrm{SM},\sigma}(\hat{s}) = \int_{\mathbb{R}^d} \sigma^2 \|\hat{s}(x) -
\nabla \log p_\sigma(x)\|^2 p_\sigma(x)\,\mathrm{d}x$. -/
@[expose] def smLossScale {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, σ ^ 2 * ‖sHat x - steinScore μ σ x‖ ^ 2 * blurredDensity μ σ x

/-- Definitional unfolding of `smLossScale`. -/
theorem smLossScale_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    smLossScale μ σ sHat =
      ∫ x, σ ^ 2 * ‖sHat x - steinScore μ σ x‖ ^ 2 * blurredDensity μ σ x := by
  rfl

/-- Time-averaged variance-exploding conditional score-matching loss $L_{\mathrm{CSM}}(\hat{s}) =
\frac{1}{T}\int_0^T L_{\mathrm{CSM}, t}(\hat{s}_t)\,\mathrm{d}t$ with VE schedule $\sigma(t) = t$
on $[0, T]$. -/
@[expose] def csmLoss {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  T⁻¹ * ∫ t in Ioc 0 T, csmLossScale μ t (sHat t)

/-- Definitional unfolding of `csmLoss`. -/
theorem csmLoss_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    csmLoss μ T sHat = T⁻¹ * ∫ t in Ioc 0 T, csmLossScale μ t (sHat t) := by
  rfl

/-! ### 3. Denoising Landing Flow (DLF) and Denoising Riemannian Gradient Descent (DRGD) -/

/-- Tubular $L^\infty$ approximation condition on a candidate Tweedie score
$s : \mathbb{R}^d \to \mathbb{R}^d$: $\|s(x) - \pi_\sigma(x)\| \le \epsilon$ and
$\|s'(x) - P_\sigma(x)\| \le \epsilon$ for all $x \in \mathcal{T}(\tau)$. -/
@[expose] def ScoreUniformApprox {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (M : Set (EuclideanSpace ℝ (Fin d))) (τ ε : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ tubularNhbd M τ,
    ‖s x - tweedieScore μ σ x‖ ≤ ε ∧ ‖fderiv ℝ s x - scoreProjector μ σ x‖ ≤ ε

/-- Definitional unfolding of `ScoreUniformApprox`. -/
theorem scoreUniformApprox_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (M : Set (EuclideanSpace ℝ (Fin d))) (τ ε : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ScoreUniformApprox μ σ M τ ε s ↔
      ∀ x ∈ tubularNhbd M τ,
        ‖s x - tweedieScore μ σ x‖ ≤ ε ∧ ‖fderiv ℝ s x - scoreProjector μ σ x‖ ≤ ε :=
  Iff.rfl

/-- Tubular $L^\infty$ approximation of the exact manifold projection $\pi$ and its Jacobian
$P_0$: $\|s(x) - \pi(x)\| \le \epsilon$ and $\|s'(x) - P_0(x)\| \le \epsilon$ on
$\mathcal{T}(\tau)$. -/
@[expose] def ProjUniformApprox {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (τ ε : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ tubularNhbd M τ,
    ‖s x - Metric.nearestPointProj M x‖ ≤ ε ∧ ‖fderiv ℝ s x - projJacobian M x‖ ≤ ε

/-- Definitional unfolding of `ProjUniformApprox`. -/
theorem projUniformApprox_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (τ ε : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ProjUniformApprox M τ ε s ↔
      ∀ x ∈ tubularNhbd M τ,
        ‖s x - Metric.nearestPointProj M x‖ ≤ ε ∧ ‖fderiv ℝ s x - projJacobian M x‖ ≤ ε :=
  Iff.rfl

/-- Strict tubular $L^\infty$ approximation $\|s(x) - \pi(x)\| < \epsilon$ and
$\|s'(x) - P_0(x)\| < \epsilon$ on $\mathcal{T}(\tau)$. -/
@[expose] def ProjUniformApproxStrict {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (τ ε : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ tubularNhbd M τ,
    ‖s x - Metric.nearestPointProj M x‖ < ε ∧ ‖fderiv ℝ s x - projJacobian M x‖ < ε

/-- Definitional unfolding of `ProjUniformApproxStrict`. -/
theorem projUniformApproxStrict_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (τ ε : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ProjUniformApproxStrict M τ ε s ↔
      ∀ x ∈ tubularNhbd M τ,
        ‖s x - Metric.nearestPointProj M x‖ < ε ∧ ‖fderiv ℝ s x - projJacobian M x‖ < ε :=
  Iff.rfl

/-- Strict tubular approximation implies nonstrict tubular approximation. -/
theorem ProjUniformApproxStrict.projUniformApprox {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} {τ ε : ℝ}
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ProjUniformApproxStrict M τ ε s) : ProjUniformApprox M τ ε s :=
  fun x hx ↦ ⟨(h x hx).1.le, (h x hx).2.le⟩

/-- Smoothed regularized landing objective $F_\sigma^\eta(x) = f(\pi_\sigma(x)) +
\eta \mathrm{d}_\sigma(x)$. -/
@[expose] def regularizedObjective {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (tweedieScore μ σ x) + η * smoothedSqDist μ σ x

/-- Definitional unfolding of `regularizedObjective`. -/
theorem regularizedObjective_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regularizedObjective μ σ f η x = f (tweedieScore μ σ x) + η * smoothedSqDist μ σ x := by
  rfl

/-- Negative landing dynamics field $G_s^\eta(x) = s'(x)\nabla f(s(x)) + \eta(x - s(x))$. -/
@[expose] def landingNegField {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (fderiv ℝ s x) (∇ f (s x)) + η • (x - s x)

/-- Definitional unfolding of `landingNegField`. -/
theorem landingNegField_def {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    landingNegField s f η x = (fderiv ℝ s x) (∇ f (s x)) + η • (x - s x) := by
  rfl

/-- Denoising landing flow (DLF) vector field $\dot{x} = -s'(x)\nabla f(s(x)) + \eta(s(x) - x) =
-G_s^\eta(x)$. -/
@[expose] def landingField {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(fderiv ℝ s x) (∇ f (s x)) + η • (s x - x)

/-- Definitional unfolding of `landingField`. -/
theorem landingField_def {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    landingField s f η x = -(fderiv ℝ s x) (∇ f (s x)) + η • (s x - x) := by
  rfl

/-- `landingField` is the negation of `landingNegField`. -/
@[simp]
theorem landingField_eq_neg_landingNegField {d : ℕ}
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    landingField s f η x = -landingNegField s f η x := by
  simp only [landingField_def, landingNegField_def]
  module

/-- Backpropagation form of the denoising landing flow vector field
$-(s'(x))^\dagger \nabla f(s(x)) + \eta(s(x) - x)$ produced by reverse-mode differentiation of
$x \mapsto \langle s(x), v\rangle$ with detached $v = \nabla f(s(x))$. Coincides with
`landingField` whenever $s'(x)$ is self-adjoint (in particular when $s = \nabla g$ or
$s = \pi_\sigma$). -/
@[expose] def landingBackpropField {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(fderiv ℝ s x).adjoint (∇ f (s x)) + η • (s x - x)

/-- Definitional unfolding of `landingBackpropField`. -/
theorem landingBackpropField_def {d : ℕ}
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    landingBackpropField s f η x = -(fderiv ℝ s x).adjoint (∇ f (s x)) + η • (s x - x) := by
  rfl

/-- Noiseless ($\sigma = 0$) exact landing flow vector field
$-P_0(x)\nabla f(\pi(x)) + \eta(\pi(x) - x)$ on $\mathcal{T}(\tau_{\mathcal{M}})$. -/
@[expose] def exactLandingField {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  landingField (Metric.nearestPointProj M) f η x

/-- Definitional unfolding of `exactLandingField`. -/
theorem exactLandingField_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    exactLandingField M f η x = landingField (Metric.nearestPointProj M) f η x := by
  rfl

/-- One Euler/gradient-descent step of the discretized landing flow
$x_{k+1} = x_k - \gamma_k G_s^\eta(x_k)$. -/
@[expose] def discretizedLandingStep {d : ℕ} (s : EuclideanSpace ℝ (Fin d) →
  EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x - γ • landingNegField s f η x

/-- Definitional unfolding of `discretizedLandingStep`. -/
theorem discretizedLandingStep_def {d : ℕ}
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    discretizedLandingStep s f η γ x = x - γ • landingNegField s f η x := by
  rfl

/-- Sequence of iterates $x_{k+1} = x_k - \gamma_k G_s^\eta(x_k)$ of the discretized landing flow
starting from $x_0$. -/
@[expose] def discretizedLandingIterates {d : ℕ}
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (γ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => discretizedLandingStep s f η (γ k) (discretizedLandingIterates s f η γ x₀ k)

/-- Initial iterate of `discretizedLandingIterates`. -/
@[simp]
theorem discretizedLandingIterates_zero {d : ℕ}
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (γ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    discretizedLandingIterates s f η γ x₀ 0 = x₀ := by
  rfl

/-- Step recurrence of `discretizedLandingIterates`. -/
@[simp]
theorem discretizedLandingIterates_succ {d : ℕ}
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (γ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    discretizedLandingIterates s f η γ x₀ (k + 1) =
      discretizedLandingStep s f η (γ k) (discretizedLandingIterates s f η γ x₀ k) := by
  rfl

/-- Tubular step-size bound $\gamma_{\mathrm{tubular}}(\epsilon, \tau, \eta) :=
\tau \cdot \min\{\frac{1}{2(C(\epsilon + 2) + 2\eta\tau)}, \frac{\frac{1}{4}\eta\tau -
\frac{1}{2}(C + \eta)\epsilon}{4(C(\epsilon + 4) + 3\eta\tau)^2}\}$ ensuring forward invariance of
$\mathcal{T}(\tau)$ under discretized landing iterations. -/
@[expose] def tubularStepBound (C ε τ η : ℝ) : ℝ :=
  τ * min (1 / (2 * (C * (ε + 2) + 2 * η * τ)))
    (((1 / 4 : ℝ) * η * τ - (1 / 2 : ℝ) * (C + η) * ε) /
      (4 * (C * (ε + 4) + 3 * η * τ) ^ 2))

/-- Definitional unfolding of `tubularStepBound`. -/
theorem tubularStepBound_def (C ε τ η : ℝ) :
    tubularStepBound C ε τ η =
      τ * min (1 / (2 * (C * (ε + 2) + 2 * η * τ)))
        (((1 / 4 : ℝ) * η * τ - (1 / 2 : ℝ) * (C + η) * ε) /
          (4 * (C * (ε + 4) + 3 * η * τ) ^ 2)) := by
  rfl

/-- One step of Denoising Riemannian Gradient Descent (DRGD):
$x_{k+1} = s(x_k - \gamma_k s'(x_k)\nabla f(x_k))$. -/
@[expose] def drgdStep {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  s (x - γ • (fderiv ℝ s x) (∇ f x))

/-- Definitional unfolding of `drgdStep`. -/
theorem drgdStep_def {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    drgdStep s f γ x = s (x - γ • (fderiv ℝ s x) (∇ f x)) := by
  rfl

/-- Iterate sequence $x_{k+1} = s(x_k - \gamma_k s'(x_k)\nabla f(x_k))$ of Denoising Riemannian
Gradient Descent starting from $x_0$. -/
@[expose] def drgdIterates {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => drgdStep s f (γ k) (drgdIterates s f γ x₀ k)

/-- Initial iterate of `drgdIterates`. -/
@[simp]
theorem drgdIterates_zero {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    drgdIterates s f γ x₀ 0 = x₀ := by
  rfl

/-- Step recurrence of `drgdIterates`. -/
@[simp]
theorem drgdIterates_succ {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    drgdIterates s f γ x₀ (k + 1) = drgdStep s f (γ k) (drgdIterates s f γ x₀ k) := by
  rfl

/-- Composite smoothness constant $L_0 = 8C(2(\frac{3}{\tau_{\mathcal{M}}} + \tau M) +
\frac{1}{\tau_{\mathcal{M}}}) + 2L$ for projected objective descent, expressed via `invReach M`. -/
@[expose] def drgdSmoothnessConst {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (C L τ M_bound : ℝ) : ℝ :=
  8 * C * (2 * (3 * invReach M + τ * M_bound) + invReach M) + 2 * L

/-- Definitional unfolding of `drgdSmoothnessConst`. -/
theorem drgdSmoothnessConst_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (C L τ M_bound : ℝ) :
    drgdSmoothnessConst M C L τ M_bound =
      8 * C * (2 * (3 * invReach M + τ * M_bound) + invReach M) + 2 * L := by
  rfl

/-! ### 4. Application Models and Unit Circle Carrier -/

/-- Brockett's cost function $f(X) = \mathrm{tr}(A X Q X^\top)$ on $n \times n$ real matrices. -/
@[expose] def brockettCost {n : ℕ} (A Q X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (A * X * Q * Xᵀ)

/-- Definitional unfolding of `brockettCost`. -/
theorem brockettCost_def {n : ℕ} (A Q X : Matrix (Fin n) (Fin n) ℝ) :
    brockettCost A Q X = Matrix.trace (A * X * Q * Xᵀ) := by
  rfl

/-- Auxiliary bounded-index recursion for deterministic state rollout. -/
@[expose] def stateRolloutAux {n_x n_u N_h : ℕ}
    (sysF : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x))
    (u : Fin N_h → EuclideanSpace ℝ (Fin n_u)) :
    (k : ℕ) → k ≤ N_h → EuclideanSpace ℝ (Fin n_x)
  | 0, _ => 0
  | k + 1, hk => sysF (stateRolloutAux sysF u k (Nat.le_of_succ_le hk),
      u ⟨k, Nat.lt_of_succ_le hk⟩)

/-- Deterministic state rollout $x_0 = 0, x_{k+1} = \mathbf{f}(x_k, u_k)$ on a finite horizon
$N_{\mathrm{h}}$. -/
@[expose] def stateRollout {n_x n_u N_h : ℕ}
    (sysF : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x))
    (u : Fin N_h → EuclideanSpace ℝ (Fin n_u)) (j : Fin (N_h + 1)) :
    EuclideanSpace ℝ (Fin n_x) :=
  stateRolloutAux sysF u j.1 (Nat.le_of_lt_succ j.2)

/-- Initial state `stateRollout sysF u 0 = 0`. -/
@[simp]
theorem stateRollout_zero {n_x n_u N_h : ℕ}
    (sysF : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x))
    (u : Fin N_h → EuclideanSpace ℝ (Fin n_u)) :
    stateRollout sysF u 0 = 0 := by
  rfl

/-- Step recurrence `stateRollout sysF u k.succ = sysF (stateRollout sysF u k.castSucc, u k)`. -/
@[simp]
theorem stateRollout_succ {n_x n_u N_h : ℕ}
    (sysF : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x))
    (u : Fin N_h → EuclideanSpace ℝ (Fin n_u)) (k : Fin N_h) :
    stateRollout sysF u k.succ = sysF (stateRollout sysF u k.castSucc, u k) := by
  rfl

/-- Feasible input-output system behavior set $\mathcal{M}_{\mathrm{IO}} \subseteq
(\mathbb{R}^{n_u})^{N_{\mathrm{h}}} \times (\mathbb{R}^{n_y})^{N_{\mathrm{h}}+1}$ for discrete-time
dynamics $x_0 = 0$, $x_{k+1} = \mathbf{f}(x_k, u_k)$, $y_k = \mathbf{g}(x_k, u_k)$. -/
@[expose] def ioBehaviorSet {n_x n_u n_y N_h : ℕ}
    (sysF : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x))
    (sysG : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_y))
    (sysGTerm : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)) :
    Set ((Fin N_h → EuclideanSpace ℝ (Fin n_u)) ×
      (Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y))) :=
  {uy | ∃ x : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_x),
    x 0 = 0 ∧
    (∀ k : Fin N_h, x k.succ = sysF (x k.castSucc, uy.1 k) ∧
      uy.2 k.castSucc = sysG (x k.castSucc, uy.1 k)) ∧
    uy.2 (Fin.last N_h) = sysGTerm (x (Fin.last N_h))}

/-- Membership unfolding of `ioBehaviorSet`. -/
theorem mem_ioBehaviorSet_iff {n_x n_u n_y N_h : ℕ}
    (sysF : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x))
    (sysG : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_y))
    (sysGTerm : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (uy : (Fin N_h → EuclideanSpace ℝ (Fin n_u)) ×
      (Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y))) :
    uy ∈ ioBehaviorSet sysF sysG sysGTerm ↔
      ∃ x : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_x),
        x 0 = 0 ∧
        (∀ k : Fin N_h, x k.succ = sysF (x k.castSucc, uy.1 k) ∧
          uy.2 k.castSucc = sysG (x k.castSucc, uy.1 k)) ∧
        uy.2 (Fin.last N_h) = sysGTerm (x (Fin.last N_h)) :=
  Iff.rfl

/-- Quadratic reference-tracking objective $f(\mathbf{u}, \mathbf{y}) =
\sum_{k=0}^{N_{\mathrm{h}}-1} (u_k^\top R u_k + (y_k - r_k)^\top Q (y_k - r_k)) +
(y_{N_{\mathrm{h}}} - r_{N_{\mathrm{h}}})^\top Q (y_{N_{\mathrm{h}}} - r_{N_{\mathrm{h}}})$. -/
@[expose] def trackingObjective {n_u n_y N_h : ℕ}
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (r : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y))
    (u : Fin N_h → EuclideanSpace ℝ (Fin n_u))
    (y : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y)) : ℝ :=
  (∑ k : Fin N_h,
      (⟪u k, R.toEuclideanLin (u k)⟫ +
        ⟪y k.castSucc - r k.castSucc, Q.toEuclideanLin (y k.castSucc - r k.castSucc)⟫)) +
    ⟪y (Fin.last N_h) - r (Fin.last N_h),
      Q.toEuclideanLin (y (Fin.last N_h) - r (Fin.last N_h))⟫

/-- Definitional unfolding of `trackingObjective`. -/
theorem trackingObjective_def {n_u n_y N_h : ℕ}
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (r : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y))
    (u : Fin N_h → EuclideanSpace ℝ (Fin n_u))
    (y : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y)) :
    trackingObjective R Q r u y =
      (∑ k : Fin N_h,
          (⟪u k, R.toEuclideanLin (u k)⟫ +
            ⟪y k.castSucc - r k.castSucc, Q.toEuclideanLin (y k.castSucc - r k.castSucc)⟫)) +
        ⟪y (Fin.last N_h) - r (Fin.last N_h),
          Q.toEuclideanLin (y (Fin.last N_h) - r (Fin.last N_h))⟫ := by
  rfl

/-- The feasible input-output behavior set $\mathcal{M}_{\mathrm{IO}}$ is always nonempty
(witnessed by the zero input trajectory and `stateRollout`). -/
theorem ioBehaviorSet_nonempty {n_x n_u n_y N_h : ℕ}
    (sysF : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x))
    (sysG : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_y))
    (sysGTerm : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)) :
    (ioBehaviorSet (N_h := N_h) sysF sysG sysGTerm).Nonempty := by
  let u0 : Fin N_h → EuclideanSpace ℝ (Fin n_u) := 0
  let x0 : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_x) := stateRollout sysF u0
  let y0 : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y) :=
    Fin.lastCases (sysGTerm (x0 (Fin.last N_h))) (fun k ↦ sysG (x0 k.castSucc, u0 k))
  refine ⟨(u0, y0), x0, ?_, fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · exact stateRollout_zero sysF u0
  · exact stateRollout_succ sysF u0 k
  · simp [y0]
  · simp [y0]

/-- The canonical unit circle $\mathbb{S}^1 = S(0, 1) \subseteq \mathbb{R}^2$, serving as our
primary concrete curved compact submanifold for intended-domain non-vacuity and sharpness
witnesses. -/
@[expose] def unitCircle : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 1

/-- Definitional unfolding of `unitCircle`. -/
theorem unitCircle_def : unitCircle = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rfl

/-- Standard point $e_1 = (1, 0) \in \mathbb{S}^1 \subseteq \mathbb{R}^2$. -/
@[expose] def unitCircleBase : EuclideanSpace ℝ (Fin 2) :=
  !₂[1, 0]

/-- Definitional unfolding of `unitCircleBase`. -/
theorem unitCircleBase_def : unitCircleBase = !₂[(1 : ℝ), 0] := by
  rfl

/-- `unitCircleBase` belongs to `unitCircle`. -/
@[simp]
theorem unitCircleBase_mem_unitCircle : unitCircleBase ∈ unitCircle := by
  rw [unitCircle_def, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, unitCircleBase_def]

/-- `unitCircle` is nonempty. -/
theorem unitCircle_nonempty : unitCircle.Nonempty :=
  ⟨unitCircleBase, unitCircleBase_mem_unitCircle⟩

/-- `unitCircle` is compact. -/
theorem isCompact_unitCircle : IsCompact unitCircle := by
  rw [unitCircle_def]
  exact isCompact_sphere 0 1

/-- `unitCircle` is closed. -/
theorem isClosed_unitCircle : IsClosed unitCircle := by
  rw [unitCircle_def]
  exact isClosed_sphere

/-- Extended Federer reach of `unitCircle` is `1`. -/
@[simp]
theorem federerReachEdist_unitCircle : Metric.federerReachEdist unitCircle = 1 := by
  have h := Metric.federerReachEdist_sphere (c := (0 : EuclideanSpace ℝ (Fin 2))) zero_lt_one
  simpa [unitCircle_def] using h

/-- Real Federer reach of `unitCircle` is `1`. -/
@[simp]
theorem federerReach_unitCircle : Metric.federerReach unitCircle = 1 := by
  simp [Metric.federerReach_def, federerReachEdist_unitCircle]

/-- Reciprocal reach `invReach unitCircle` is `1`. -/
@[simp]
theorem invReach_unitCircle : invReach unitCircle = 1 := by
  simp [invReach_def, federerReachEdist_unitCircle]

end

end Papers.arxiv_2509_23357
