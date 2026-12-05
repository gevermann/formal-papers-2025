module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Duan, Yi Guo, Jack Yang, Ming Yin,
   "Causal Discovery in Symmetric Dynamic Systems with Convergent Cross Mapping",
   arXiv:2505.04815 (v1), https://arxiv.org/abs/2505.04815. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Attractor.DifferentialReconstruction
public import PaperLib.Dynamics.Attractor.TakensEmbedding
public import PaperLib.Geometry.Manifold.WeakWhitneyEmbedding
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2505_04815.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Background: Attractor Reconstruction and Convergent Cross Mapping

Formalization of the background theory of attractor reconstruction and convergent cross mapping
from "Causal Discovery in Symmetric Dynamic Systems with Convergent Cross Mapping"
(`arXiv:2505.04815v1`).

All definitions and theorems in this module are proved under standard Lean axioms, including the
four Takens embedding instantiations (`takens_differential_embedding_generic`,
`takens_exists_flow_diffMap_embedding`, `takens_delay_embedding_generic`, and
`takens_exists_backward_delayMap_embedding`), which instantiate
`Dynamics.takens_differential_embedding` and `Dynamics.takens_delay_embedding` from
`PaperLib.Dynamics.Attractor.TakensEmbedding`.

## Main declarations

* `autonomousLiftVec`, `autonomousLift_iff`, `autonomousLift_shifted_iff`: autonomous lift of
  non-autonomous ODEs by adjoining the time coordinate with unit velocity.
* `discreteSamplingFlow`, `discreteSamplingFlow_iterate`, `discreteSamplingFlow_symm_iterate`,
  `delayMap_eq_discreteDelayMap_samplingFlow`: discrete sampling flow and delay-map bridge.
* `expDecayFlow`, `isAttractingSet_expDecayFlow_zero`, `isAttractor_expDecayFlow_zero`: concrete
  non-vacuous attractor witness `{0}` for exponential decay on `ℝ^n`.
* `weakWhitney_smoothEmbedding`, `weakWhitney_embedding_theorem`: weak Whitney embedding into
  `ℝ^(2n + 1)` under standard Lean axioms.
* `takens_differential_embedding_generic`, `takens_exists_flow_diffMap_embedding`,
  `takens_delay_embedding_generic`, `takens_exists_backward_delayMap_embedding`,
  `tendsto_backward_delay_quotient_eq_deriv`: Takens differential and delay embedding theorems,
  bridges to `flowDiffMap` and `discreteDelayMap`, and small-lag difference quotient convergence.
* `skewProductStep`, `not_injOn_fst_prod_of_nontrivial`: unidirectional skew-product coupling and
  non-injectivity of projection on nontrivial product attractors.
* `ccmBidirectionalHomeo`, `ccmBidirectionalAttractorHomeo`, `ccmUnidirectionalShadowMap`,
  `ccmUnidirectionalAttractorMap`: bidirectional and unidirectional cross-mapping diagrams.
* `ccmEstimate_tendsto_of_continuousAt`, `ccmForecastSkill`: pointwise consistency of the locally
  weighted cross-mapping estimator and Pearson-correlation forecast skill.
-/

public section

open Filter Finset Function Manifold MeasureTheory ProbabilityTheory Set Topology
open scoped Topology

namespace Papers.arxiv_2505_04815

/-! ### 1. Autonomous Lift and Discrete Sampling Flow -/

section AutonomousLift

/-- The autonomous vector-field lift of a time-dependent vector field `v : E → ℝ → E` to
`E × ℝ`, sending `(x, s)` to `(v x s, 1)`. -/
def autonomousLiftVec {E : Type*} (v : E → ℝ → E) (p : E × ℝ) : E × ℝ :=
  (v p.1 p.2, 1)

theorem autonomousLiftVec_def {E : Type*} (v : E → ℝ → E) :
    autonomousLiftVec v = fun p ↦ (v p.1 p.2, 1) := (rfl)

@[simp]
theorem autonomousLiftVec_apply {E : Type*} (v : E → ℝ → E) (p : E × ℝ) :
    autonomousLiftVec v p = (v p.1 p.2, 1) := (rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` solves the time-shifted non-autonomous ODE `x'(t) = v(x(t), t + s₀)` for
all `t` if and only if `t ↦ (x(t), t + s₀)` solves the autonomous lifted ODE on `E × ℝ`. -/
theorem autonomousLift_shifted_iff (v : E → ℝ → E) (x : ℝ → E) (s₀ : ℝ) :
    (∀ t : ℝ, HasDerivAt x (v (x t) (t + s₀)) t) ↔
      ∀ t : ℝ, HasDerivAt (fun u ↦ (x u, u + s₀)) (autonomousLiftVec v (x t, t + s₀)) t := by
  refine ⟨fun hx t ↦ ?_, fun h t ↦ ?_⟩
  · simpa only [autonomousLiftVec_apply] using (hx t).prodMk ((hasDerivAt_id' t).add_const s₀)
  · exact (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t (h t)

/-- A curve `x : ℝ → E` solves the non-autonomous ODE `x'(t) = v(x(t), t)` for all `t` if and
only if `t ↦ (x(t), t)` solves the autonomous lifted ODE on `E × ℝ`. -/
theorem autonomousLift_iff (v : E → ℝ → E) (x : ℝ → E) :
    (∀ t : ℝ, HasDerivAt x (v (x t) t) t) ↔
      ∀ t : ℝ, HasDerivAt (fun u ↦ (x u, u)) (autonomousLiftVec v (x t, t)) t := by
  simpa only [add_zero] using autonomousLift_shifted_iff v x 0

/-- Any trajectory `(x, s)` solving the autonomous lifted ODE with initial time `s 0 = s₀`
satisfies `s t = t + s₀` for every `t : ℝ`. -/
theorem autonomousLift_time_eq_add_of_zero (v : E → ℝ → E) (x : ℝ → E) (s : ℝ → ℝ) (s₀ : ℝ)
    (hs0 : s 0 = s₀)
    (hsol : ∀ t : ℝ, HasDerivAt (fun u ↦ (x u, s u)) (autonomousLiftVec v (x t, s t)) t)
    (t : ℝ) : s t = t + s₀ := by
  have hs : ∀ u : ℝ, HasDerivAt s 1 u := fun u ↦
    (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt u (hsol u)
  have hdiff : ∀ u : ℝ, HasDerivAt (fun r ↦ s r - r) 0 u := fun u ↦ by
    simpa only [sub_self] using (hs u).fun_sub (hasDerivAt_id' u)
  have hconst := is_const_of_deriv_eq_zero
    (fun u ↦ (hdiff u).differentiableAt) (fun u ↦ (hdiff u).deriv) t 0
  linarith

end AutonomousLift

section DiscreteSampling

variable {X : Type*} [TopologicalSpace X]

/-- The discrete-time sampling homeomorphism `ξ_T(x) = ψ_T(x)` obtained by evaluating a
continuous real-time flow `ψ` at a regular sampling interval `T`. -/
def discreteSamplingFlow (ψ : Flow ℝ X) (T : ℝ) : X ≃ₜ X :=
  ψ.toHomeomorph T

theorem discreteSamplingFlow_def (ψ : Flow ℝ X) (T : ℝ) :
    discreteSamplingFlow ψ T = ψ.toHomeomorph T := (rfl)

@[simp]
theorem discreteSamplingFlow_apply (ψ : Flow ℝ X) (T : ℝ) (x : X) :
    discreteSamplingFlow ψ T x = ψ T x := (rfl)

@[simp]
theorem discreteSamplingFlow_symm_apply (ψ : Flow ℝ X) (T : ℝ) (x : X) :
    (discreteSamplingFlow ψ T).symm x = ψ (-T) x := (rfl)

theorem discreteSamplingFlow_iterate (ψ : Flow ℝ X) (T : ℝ) (k : ℕ) (x : X) :
    (discreteSamplingFlow ψ T)^[k] x = ψ ((k : ℝ) * T) x := by
  induction k with
  | zero => simp [Flow.map_zero_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, discreteSamplingFlow_apply, ← ψ.map_add]
    congr 1; push_cast; ring

theorem discreteSamplingFlow_symm_iterate (ψ : Flow ℝ X) (T : ℝ) (k : ℕ) (x : X) :
    ((discreteSamplingFlow ψ T).symm)^[k] x = ψ (-(k : ℝ) * T) x := by
  induction k with
  | zero => simp [Flow.map_zero_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, discreteSamplingFlow_symm_apply, ← ψ.map_add]
    congr 1; push_cast; ring

/-- The continuous-time delay-coordinate map of a flow `ψ` at lag `τ` agrees identically with the
discrete delay-coordinate map of its sampling homeomorphism `discreteSamplingFlow ψ τ`. -/
theorem delayMap_eq_discreteDelayMap_samplingFlow (ψ : Flow ℝ X) (h : X → ℝ) (τ : ℝ) (m : ℕ) :
    delayMap ψ h τ m = discreteDelayMap (discreteSamplingFlow ψ τ).toEquiv h m :=
  delayMap_eq_discreteDelayMap ψ h τ m

end DiscreteSampling

/-! ### 2. Concrete Non-Vacuous Attractor Witness -/

section AttractorWitness

/-- The exponentially decaying radial flow `(t, x) ↦ exp(-t) • x` on `ℝ^n`. -/
noncomputable def expDecayFlow (n : ℕ) : Flow ℝ (EuclideanSpace ℝ (Fin n)) where
  toFun t x := Real.exp (-t) • x
  cont' := (Real.continuous_exp.comp continuous_fst.neg).smul continuous_snd
  map_add' x t₁ t₂ := by simp only [smul_smul, ← Real.exp_add]; congr 2; ring
  map_zero' x := by simp

theorem expDecayFlow_def (n : ℕ) :
    (expDecayFlow n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun t x ↦ Real.exp (-t) • x := (rfl)

@[simp]
theorem expDecayFlow_apply (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    expDecayFlow n t x = Real.exp (-t) • x := (rfl)

/-- The origin `{0}` is a globally attracting set for `expDecayFlow n` on `ℝ^n`. -/
theorem isAttractingSet_expDecayFlow_zero (n : ℕ) :
    IsAttractingSet (expDecayFlow n) {(0 : EuclideanSpace ℝ (Fin n))} := by
  rw [isAttractingSet_iff]
  refine ⟨Set.singleton_nonempty 0, isClosed_singleton, ?_, Set.univ, isOpen_univ,
    Set.subset_univ _, ?_⟩
  · intro t _ x hx; rcases Set.mem_singleton_iff.mp hx with rfl; simp
  · intro x₀ _
    have hdist : (fun t : ℝ ↦ Metric.infDist (expDecayFlow n t x₀) {0}) =
        fun t : ℝ ↦ Real.exp (-t) * ‖x₀‖ := funext fun t ↦ by
      rw [Metric.infDist_singleton, expDecayFlow_apply, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hdist]
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa only [zero_mul] using hexp.mul_const ‖x₀‖

/-- The origin `{0}` is a minimal attractor for `expDecayFlow n` on `ℝ^n`, witnessing
non-vacuity of `IsAttractor` in every dimension `n`. -/
theorem isAttractor_expDecayFlow_zero (n : ℕ) :
    IsAttractor (expDecayFlow n) {(0 : EuclideanSpace ℝ (Fin n))} :=
  (isAttractor_iff _ _).mpr ⟨isAttractingSet_expDecayFlow_zero n, fun _ hBsub hBattr ↦
    (Set.Nonempty.subset_singleton_iff hBattr.nonempty).mp hBsub⟩

end AttractorWitness

/-! ### 3. Weak Whitney Embedding and Takens Embedding Theorems -/

section WhitneyAndTakens

open scoped ContDiff Manifold

section CoordinateBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Pointwise equality between `flowDiffMap` for any `Flow ℝ M` agreeing with `TauCeti.flowOf X`
and the iterated time derivatives along `TauCeti.flowOf X`. -/
theorem flowDiffMap_eq_iteratedDeriv_flowOf [IsManifold I ∞ M]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯)
    (ψ : Flow ℝ M) (hψ : ∀ t x, ψ t x = TauCeti.flowOf (I := I) X t x)
    (m : ℕ) (x : M) (k : Fin m) :
    flowDiffMap ψ h m x k =
      iteratedDeriv k.1 (fun t ↦ h (TauCeti.flowOf (I := I) X t x)) 0 := by
  have hfun : (fun t ↦ h (ψ t x)) = fun t ↦ h (TauCeti.flowOf (I := I) X t x) :=
    funext fun t ↦ by rw [hψ t x]
  rw [flowDiffMap_apply, hfun]

/-- Pointwise compatibility between `Dynamics.differentialReconstruction` and `flowDiffMap` for
any `Flow ℝ M` agreeing with the complete vector field flow `TauCeti.flowOf X`. -/
theorem differentialReconstruction_ofLp_eq_flowDiffMap [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : TauCeti.IsCompleteVectorField (I := I) X)
    (h : C^∞⟮I, M; ℝ⟯) (ψ : Flow ℝ M)
    (hψ : ∀ t x, ψ t x = TauCeti.flowOf (I := I) X t x)
    (m : ℕ) (x : M) (k : Fin m) :
    (Dynamics.differentialReconstruction X h m x).ofLp k = flowDiffMap ψ h m x k := by
  rw [Dynamics.iteratedDeriv_comp_flowOf_zero_eq_differentialReconstruction X hX h m x k,
    flowDiffMap_eq_iteratedDeriv_flowOf X h ψ hψ m x k]

/-- On a compact Hausdorff boundaryless smooth manifold, the differential reconstruction map of
any smooth vector field `X` and smooth observable `h` agrees identically with the `t = 0`
iterated time-derivative map along `TauCeti.flowOf X`. -/
theorem differentialReconstruction_eq_flow_iteratedDeriv [I.Boundaryless] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) :
    Dynamics.differentialReconstruction X h m =
      fun x ↦ WithLp.toLp 2 (fun k : Fin m ↦
        iteratedDeriv k.1 (fun t ↦ h (TauCeti.flowOf (I := I) X t x)) 0) := by
  have hcomp := Dynamics.isCompleteVectorField_smooth_of_compactSpace X
  funext x; ext k
  simpa only [WithLp.ofLp_toLp] using
    Dynamics.iteratedDeriv_comp_flowOf_zero_eq_differentialReconstruction X hcomp h m x k

/-- Coordinatewise bridge identifying the backward `Dynamics.delayReconstruction φ.symm h m`
with `discreteDelayMap φ.toEquiv h m`. -/
theorem delayReconstruction_symm_ofLp_eq_discreteDelayMap
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) (x : M) (k : Fin m) :
    (Dynamics.delayReconstruction φ.symm h m x).ofLp k =
      discreteDelayMap φ.toEquiv h m x k := by
  rw [Dynamics.delayReconstruction_ofLp, discreteDelayMap_apply,
    ← Diffeomorph.toEquiv_coe_symm φ]

/-- Functional bridge identifying `Dynamics.delayReconstruction φ.symm h m` with
`x ↦ WithLp.toLp 2 (discreteDelayMap φ.toEquiv h m x)`. -/
theorem delayReconstruction_symm_eq_toLp_discreteDelayMap
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯) (m : ℕ) :
    Dynamics.delayReconstruction φ.symm h m =
      fun x ↦ WithLp.toLp 2 (discreteDelayMap φ.toEquiv h m x) := by
  funext x; ext k
  simpa only [WithLp.ofLp_toLp] using
    delayReconstruction_symm_ofLp_eq_discreteDelayMap φ h m x k

end CoordinateBridges

section EmbeddingTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- **Weak Whitney Embedding Theorem (bundled form).** Every compact Hausdorff boundaryless smooth
manifold `M` of dimension `n = Module.finrank ℝ E` admits a bundled smooth embedding into
`EuclideanSpace ℝ (Fin (2 * n + 1))`. Proved under standard Lean axioms. -/
theorem weakWhitney_smoothEmbedding :
    Nonempty (TauCeti.SmoothEmbedding I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
      M (EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1)))) :=
  Manifold.exists_smoothEmbedding_euclidean_two_mul_add_one (I := I) (M := M)

/-- **Weak Whitney Embedding Theorem.** Every compact Hausdorff boundaryless smooth manifold `M`
of dimension `n = Module.finrank ℝ E` admits a smooth embedding into
`EuclideanSpace ℝ (Fin (2 * n + 1))` that is a closed topological embedding with injective
differential at every point. Proved under standard Lean axioms. -/
theorem weakWhitney_embedding_theorem :
    ∃ e : M → EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1)),
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞ e ∧
      Topology.IsClosedEmbedding e ∧
      ∀ x : M, Function.Injective
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) e x) :=
  Manifold.exists_isSmoothEmbedding_euclidean_two_mul_add_one (I := I) (M := M)

/-- **Takens' Differential Embedding Theorem (generic form).** On a compact Hausdorff
boundaryless smooth manifold `M` of dimension `n = Module.finrank ℝ E`, the pairs `(X, h)`
whose `(2n + 1)`-dimensional flow-derivative reconstruction map is a smooth embedding form an
open and dense subset of the product space of smooth vector fields and smooth observables.
Instantiates the allowlisted `Dynamics.takens_differential_embedding` megatheorem. -/
theorem takens_differential_embedding_generic :
    let _ := Dynamics.smoothVectorFieldTopology I M
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
    IsOpen {p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (fun x ↦ WithLp.toLp 2 (fun k : Fin (2 * Module.finrank ℝ E + 1) ↦
          iteratedDeriv k.1 (fun t ↦ p.2 (TauCeti.flowOf (I := I) p.1 t x)) 0))} ∧
    Dense {p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (fun x ↦ WithLp.toLp 2 (fun k : Fin (2 * Module.finrank ℝ E + 1) ↦
          iteratedDeriv k.1 (fun t ↦ p.2 (TauCeti.flowOf (I := I) p.1 t x)) 0))} := by
  let _ := Dynamics.smoothVectorFieldTopology I M
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology
    (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
  have htak := Dynamics.takens_differential_embedding (I := I) (M := M)
  simp_rw [← differentialReconstruction_eq_flow_iteratedDeriv]
  exact htak

/-- **Takens' Differential Embedding Theorem (existence and `flowDiffMap` bridge).** Every compact
Hausdorff boundaryless smooth manifold `M` admits a complete smooth vector field `X` and smooth
observable `h` whose `(2n + 1)`-dimensional flow-derivative map is a smooth embedding, and hence
gives a smooth embedding via `flowDiffMap ψ h (2n + 1)` for every `Flow ℝ M` realizing
`TauCeti.flowOf X`. Instantiates `Dynamics.exists_flow_iteratedDeriv_isSmoothEmbedding`. -/
theorem takens_exists_flow_diffMap_embedding :
    ∃ (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (h : C^∞⟮I, M; ℝ⟯),
      TauCeti.IsCompleteVectorField (I := I) X ∧
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (fun x ↦ WithLp.toLp 2 (fun k : Fin (2 * Module.finrank ℝ E + 1) ↦
          iteratedDeriv k.1 (fun t ↦ h (TauCeti.flowOf (I := I) X t x)) 0)) ∧
      ∀ ψ : Flow ℝ M, (∀ t x, ψ t x = TauCeti.flowOf (I := I) X t x) →
        Manifold.IsSmoothEmbedding I
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
          (fun x ↦ WithLp.toLp 2 (flowDiffMap ψ h (2 * Module.finrank ℝ E + 1) x)) := by
  obtain ⟨X, h, hcomp, hemb⟩ :=
    Dynamics.exists_flow_iteratedDeriv_isSmoothEmbedding (I := I) (M := M)
  refine ⟨X, h, hcomp, hemb, fun ψ hψ ↦ ?_⟩
  have hfun : (fun x ↦ WithLp.toLp 2 (flowDiffMap ψ h (2 * Module.finrank ℝ E + 1) x)) =
      fun x ↦ WithLp.toLp 2 (fun k : Fin (2 * Module.finrank ℝ E + 1) ↦
        iteratedDeriv k.1 (fun t ↦ h (TauCeti.flowOf (I := I) X t x)) 0) := by
    funext x; ext k
    simpa only [WithLp.ofLp_toLp] using
      flowDiffMap_eq_iteratedDeriv_flowOf X h ψ hψ (2 * Module.finrank ℝ E + 1) x k
  rwa [hfun]

/-- **Takens' Discrete Delay Embedding Theorem (generic form).** On a compact Hausdorff
boundaryless smooth manifold `M` of dimension `n = Module.finrank ℝ E`, the pairs `(φ, h)`
whose `(2n + 1)`-dimensional discrete delay reconstruction map is a smooth embedding form an
open and dense subset of the product space of smooth diffeomorphisms and smooth observables.
Instantiates the allowlisted `Dynamics.takens_delay_embedding` megatheorem. -/
theorem takens_delay_embedding_generic :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (M := M) (N := M) (n := ∞)
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
    IsOpen {p : (M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (Dynamics.delayReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1))} ∧
    Dense {p : (M ≃ₘ^∞⟮I, I⟯ M) × C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (Dynamics.delayReconstruction p.1 p.2 (2 * Module.finrank ℝ E + 1))} :=
  Dynamics.takens_delay_embedding (I := I) (M := M)

/-- **Takens' Backward Delay Embedding Theorem (existence via `discreteDelayMap`).** Every compact
Hausdorff boundaryless smooth manifold `M` admits a smooth diffeomorphism `φ` and smooth
observable `h` whose backward delay-coordinate map `x ↦ (h(x), h(φ⁻¹(x)), …, h(φ^{-2n}(x)))`
given by `discreteDelayMap φ.toEquiv h (2n + 1)` is a smooth embedding into `ℝ^(2n + 1)`.
Instantiates `Dynamics.exists_backward_delayReconstruction_isSmoothEmbedding`. -/
theorem takens_exists_backward_delayMap_embedding :
    ∃ (φ : M ≃ₘ^∞⟮I, I⟯ M) (h : C^∞⟮I, M; ℝ⟯),
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (fun x ↦ WithLp.toLp 2
          (discreteDelayMap φ.toEquiv h (2 * Module.finrank ℝ E + 1) x)) := by
  obtain ⟨φ, h, hemb⟩ :=
    Dynamics.exists_backward_delayReconstruction_isSmoothEmbedding (I := I) (M := M)
  exact ⟨φ, h, by rwa [delayReconstruction_symm_eq_toLp_discreteDelayMap] at hemb⟩

end EmbeddingTheorems

end WhitneyAndTakens

section SmallLagBridge

/-- The first-order coordinate of `flowDiffMap` equals the time derivative of `t ↦ h (ψ t x)` at
`0`. -/
theorem flowDiffMap_one_coord {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) (h : X → ℝ) {m : ℕ} (hm : 1 < m) (x : X) :
    flowDiffMap ψ h m x ⟨1, hm⟩ = deriv (fun t ↦ h (ψ t x)) 0 := by
  rw [flowDiffMap_apply, iteratedDeriv_one]

/-- As the nonzero lag `τ` tends to `0`, the backward finite difference quotient formed from the
first two coordinates of `delayMap ψ h τ 2 x` converges to `deriv (fun t ↦ h (ψ t x)) 0`, which
equals the first-derivative coordinate `flowDiffMap ψ h 2 x 1`. -/
theorem tendsto_backward_delay_quotient_eq_deriv {X : Type*} [TopologicalSpace X]
    (ψ : Flow ℝ X) (h : X → ℝ) (x : X)
    (hdiff : DifferentiableAt ℝ (fun t ↦ h (ψ t x)) 0) :
    Tendsto (fun τ : ℝ ↦ (delayMap ψ h τ 2 x 0 - delayMap ψ h τ 2 x 1) / τ)
      (𝓝[≠] 0) (𝓝 (flowDiffMap ψ h 2 x 1)) := by
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (h (ψ (0 + t) x) - h (ψ 0 x)))
      (𝓝[≠] 0) (𝓝 (deriv (fun t ↦ h (ψ t x)) 0)) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt
  have hcont : Tendsto (fun τ : ℝ ↦ -τ) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
  have hneg : Tendsto (fun τ : ℝ ↦ -τ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun τ (hτ : τ ≠ 0) ↦ neg_ne_zero.mpr hτ⟩
  have hrew : (fun τ : ℝ ↦ (delayMap ψ h τ 2 x 0 - delayMap ψ h τ 2 x 1) / τ) =
      (fun t : ℝ ↦ t⁻¹ • (h (ψ (0 + t) x) - h (ψ 0 x))) ∘ fun τ : ℝ ↦ -τ := funext fun τ ↦ by
    simp only [Function.comp_apply, delayMap_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, neg_zero, zero_mul, neg_one_mul, zero_add, smul_eq_mul]
    rw [div_eq_inv_mul, inv_neg]; ring
  rw [hrew, flowDiffMap_apply, Fin.val_one, iteratedDeriv_one]
  exact hslope.comp hneg

end SmallLagBridge

/-! ### 4. Convergent Cross Mapping: Skew-Product Coupling, Commutative Diagrams, and Estimator -/

section SkewProduct

variable {X Y : Type*}

/-- One step of a unidirectionally coupled skew-product dynamical system `(x, y) ↦ (ψx x, ψy x y)`
in which the evolution of `x` is autonomous and drives the evolution of `y`. -/
def skewProductStep (ψx : X → X) (ψy : X → Y → Y) (p : X × Y) : X × Y :=
  (ψx p.1, ψy p.1 p.2)

theorem skewProductStep_def (ψx : X → X) (ψy : X → Y → Y) :
    skewProductStep ψx ψy = fun p ↦ (ψx p.1, ψy p.1 p.2) := (rfl)

@[simp]
theorem skewProductStep_apply (ψx : X → X) (ψy : X → Y → Y) (p : X × Y) :
    skewProductStep ψx ψy p = (ψx p.1, ψy p.1 p.2) := (rfl)

/-- Under a unidirectional skew-product map, the `k`-th iterate of the driver coordinate depends
solely on the driver map `ψx` and initial driver state `p.1`. -/
theorem skewProductStep_iterate_fst (ψx : X → X) (ψy : X → Y → Y) (k : ℕ) (p : X × Y) :
    ((skewProductStep ψx ψy)^[k] p).1 = ψx^[k] p.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', skewProductStep_apply, ih, Function.iterate_succ_apply']

/-- On a product `A_x ×ˢ A_y` where `A_x` is nonempty and `A_y` has at least two distinct points,
the projection `Prod.fst` onto the driver factor is surjective onto `A_x` and fails to be
injective on `A_x ×ˢ A_y`. -/
theorem not_injOn_fst_prod_of_nontrivial {A_x : Set X} {A_y : Set Y}
    (hx : A_x.Nonempty) (hy : ∃ y₁ ∈ A_y, ∃ y₂ ∈ A_y, y₁ ≠ y₂) :
    Set.SurjOn Prod.fst (A_x ×ˢ A_y) A_x ∧ ¬ Set.InjOn Prod.fst (A_x ×ˢ A_y) := by
  rcases hx with ⟨x₀, hx₀⟩
  rcases hy with ⟨y₁, hy₁, y₂, hy₂, hne⟩
  refine ⟨fun x hx ↦ ⟨(x, y₁), ⟨hx, hy₁⟩, rfl⟩, fun hinj ↦ ?_⟩
  have heq : (x₀, y₁) = (x₀, y₂) := hinj ⟨hx₀, hy₁⟩ ⟨hx₀, hy₂⟩ rfl
  exact hne (Prod.mk.inj heq).2

end SkewProduct

section BidirectionalShadowDiagram

variable {A_xy M_x M_y : Type*}
  [TopologicalSpace A_xy] [TopologicalSpace M_x] [TopologicalSpace M_y]

/-- Induced homeomorphism `f = F_y ∘ F_x⁻¹ : M_x ≃ₜ M_y` between two shadow manifolds under
bidirectional coupling when both are homeomorphic to the shared joint attractor `A_xy`. -/
def ccmBidirectionalHomeo (Fx : A_xy ≃ₜ M_x) (Fy : A_xy ≃ₜ M_y) : M_x ≃ₜ M_y :=
  Fx.symm.trans Fy

theorem ccmBidirectionalHomeo_def (Fx : A_xy ≃ₜ M_x) (Fy : A_xy ≃ₜ M_y) :
    ccmBidirectionalHomeo Fx Fy = Fx.symm.trans Fy := (rfl)

@[simp]
theorem ccmBidirectionalHomeo_apply (Fx : A_xy ≃ₜ M_x) (Fy : A_xy ≃ₜ M_y) (x : M_x) :
    ccmBidirectionalHomeo Fx Fy x = Fy (Fx.symm x) := (rfl)

@[simp]
theorem ccmBidirectionalHomeo_symm_apply (Fx : A_xy ≃ₜ M_x) (Fy : A_xy ≃ₜ M_y) (y : M_y) :
    (ccmBidirectionalHomeo Fx Fy).symm y = Fx (Fy.symm y) := (rfl)

theorem ccmBidirectionalHomeo_commutes (Fx : A_xy ≃ₜ M_x) (Fy : A_xy ≃ₜ M_y) (a : A_xy) :
    ccmBidirectionalHomeo Fx Fy (Fx a) = Fy a := by simp

end BidirectionalShadowDiagram

section BidirectionalAttractorDiagram

variable {A_x A_xy M_x M_y : Type*}
  [TopologicalSpace A_x] [TopologicalSpace A_xy]
  [TopologicalSpace M_x] [TopologicalSpace M_y]

/-- Induced homeomorphism `f' = F_y⁻¹ ∘ f ∘ F_x : A_x ≃ₜ A_xy` between attractors obtained from
a homeomorphism `f : M_x ≃ₜ M_y` between their shadow manifolds. -/
def ccmBidirectionalAttractorHomeo (Fx : A_x ≃ₜ M_x) (Fy : A_xy ≃ₜ M_y) (f : M_x ≃ₜ M_y) :
    A_x ≃ₜ A_xy :=
  (Fx.trans f).trans Fy.symm

theorem ccmBidirectionalAttractorHomeo_def (Fx : A_x ≃ₜ M_x) (Fy : A_xy ≃ₜ M_y) (f : M_x ≃ₜ M_y) :
    ccmBidirectionalAttractorHomeo Fx Fy f = (Fx.trans f).trans Fy.symm := (rfl)

@[simp]
theorem ccmBidirectionalAttractorHomeo_apply
    (Fx : A_x ≃ₜ M_x) (Fy : A_xy ≃ₜ M_y) (f : M_x ≃ₜ M_y) (a : A_x) :
    ccmBidirectionalAttractorHomeo Fx Fy f a = Fy.symm (f (Fx a)) := (rfl)

@[simp]
theorem ccmBidirectionalAttractorHomeo_symm_apply
    (Fx : A_x ≃ₜ M_x) (Fy : A_xy ≃ₜ M_y) (f : M_x ≃ₜ M_y) (b : A_xy) :
    (ccmBidirectionalAttractorHomeo Fx Fy f).symm b = Fx.symm (f.symm (Fy b)) := (rfl)

theorem ccmBidirectionalAttractorHomeo_commutes
    (Fx : A_x ≃ₜ M_x) (Fy : A_xy ≃ₜ M_y) (f : M_x ≃ₜ M_y) (a : A_x) :
    Fy (ccmBidirectionalAttractorHomeo Fx Fy f a) = f (Fx a) := by simp

end BidirectionalAttractorDiagram

section UnidirectionalDiagrams

variable {A_xy A_x M_y M_x : Type*}
  [TopologicalSpace A_xy] [TopologicalSpace A_x]
  [TopologicalSpace M_y] [TopologicalSpace M_x]

/-- Induced cross-map `P_{y,x} = F_x ∘ π_{yx} ∘ F_y⁻¹ : M_y → M_x` between shadow manifolds
determined by a projection `π_{yx} : A_xy → A_x` under unidirectional coupling. -/
def ccmUnidirectionalShadowMap (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (π_yx : A_xy → A_x) :
    M_y → M_x :=
  Fx ∘ π_yx ∘ Fy.symm

theorem ccmUnidirectionalShadowMap_def (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (π_yx : A_xy → A_x) :
    ccmUnidirectionalShadowMap Fy Fx π_yx = Fx ∘ π_yx ∘ Fy.symm := (rfl)

@[simp]
theorem ccmUnidirectionalShadowMap_apply
    (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (π_yx : A_xy → A_x) (y : M_y) :
    ccmUnidirectionalShadowMap Fy Fx π_yx y = Fx (π_yx (Fy.symm y)) := (rfl)

theorem continuous_ccmUnidirectionalShadowMap
    (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) {π_yx : A_xy → A_x} (hπ : Continuous π_yx) :
    Continuous (ccmUnidirectionalShadowMap Fy Fx π_yx) := by
  rw [ccmUnidirectionalShadowMap_def]; exact Fx.continuous.comp (hπ.comp Fy.symm.continuous)

theorem ccmUnidirectionalShadowMap_commutes
    (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (π_yx : A_xy → A_x) (a : A_xy) :
    ccmUnidirectionalShadowMap Fy Fx π_yx (Fy a) = Fx (π_yx a) := by simp

theorem injective_ccmUnidirectionalShadowMap_iff
    (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (π_yx : A_xy → A_x) :
    Function.Injective (ccmUnidirectionalShadowMap Fy Fx π_yx) ↔ Function.Injective π_yx :=
  ⟨fun h _ _ ha ↦ Fy.injective (h (by simp [ha])),
    fun h _ _ hy ↦ Fy.symm.injective (h (Fx.injective hy))⟩

theorem surjective_ccmUnidirectionalShadowMap_iff
    (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (π_yx : A_xy → A_x) :
    Function.Surjective (ccmUnidirectionalShadowMap Fy Fx π_yx) ↔ Function.Surjective π_yx :=
  ⟨fun h a ↦ let ⟨y, hy⟩ := h (Fx a); ⟨Fy.symm y, Fx.injective hy⟩,
    fun h x ↦ let ⟨a, ha⟩ := h (Fx.symm x); ⟨Fy a, by simp [ha]⟩⟩

/-- Induced attractor map `P̃_{y,x} = F_x⁻¹ ∘ P_{y,x} ∘ F_y : A_xy → A_x` determined by a shadow
cross-map `P_{y,x} : M_y → M_x` under unidirectional coupling. -/
def ccmUnidirectionalAttractorMap (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (P_yx : M_y → M_x) :
    A_xy → A_x :=
  Fx.symm ∘ P_yx ∘ Fy

theorem ccmUnidirectionalAttractorMap_def
    (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (P_yx : M_y → M_x) :
    ccmUnidirectionalAttractorMap Fy Fx P_yx = Fx.symm ∘ P_yx ∘ Fy := (rfl)

@[simp]
theorem ccmUnidirectionalAttractorMap_apply
    (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (P_yx : M_y → M_x) (a : A_xy) :
    ccmUnidirectionalAttractorMap Fy Fx P_yx a = Fx.symm (P_yx (Fy a)) := (rfl)

theorem continuous_ccmUnidirectionalAttractorMap
    (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) {P_yx : M_y → M_x} (hP : Continuous P_yx) :
    Continuous (ccmUnidirectionalAttractorMap Fy Fx P_yx) := by
  rw [ccmUnidirectionalAttractorMap_def]; exact Fx.symm.continuous.comp (hP.comp Fy.continuous)

theorem ccmUnidirectionalAttractorMap_commutes
    (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (P_yx : M_y → M_x) (a : A_xy) :
    Fx (ccmUnidirectionalAttractorMap Fy Fx P_yx a) = P_yx (Fy a) := by simp

theorem injective_ccmUnidirectionalAttractorMap_iff
    (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (P_yx : M_y → M_x) :
    Function.Injective (ccmUnidirectionalAttractorMap Fy Fx P_yx) ↔ Function.Injective P_yx :=
  ⟨fun h _ _ hy ↦ Fy.symm.injective (h (by simp [hy])),
    fun h _ _ ha ↦ Fy.injective (h (Fx.symm.injective ha))⟩

theorem surjective_ccmUnidirectionalAttractorMap_iff
    (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (P_yx : M_y → M_x) :
    Function.Surjective (ccmUnidirectionalAttractorMap Fy Fx P_yx) ↔ Function.Surjective P_yx :=
  ⟨fun h x ↦ let ⟨a, ha⟩ := h (Fx.symm x); ⟨Fy a, Fx.symm.injective ha⟩,
    fun h a ↦ let ⟨y, hy⟩ := h (Fx a); ⟨Fy.symm y, by simp [hy]⟩⟩

theorem ccmUnidirectionalAttractorMap_shadowMap
    (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (π_yx : A_xy → A_x) :
    ccmUnidirectionalAttractorMap Fy Fx (ccmUnidirectionalShadowMap Fy Fx π_yx) = π_yx := by
  funext a; simp

theorem ccmUnidirectionalShadowMap_attractorMap
    (Fy : A_xy ≃ₜ M_y) (Fx : A_x ≃ₜ M_x) (P_yx : M_y → M_x) :
    ccmUnidirectionalShadowMap Fy Fx (ccmUnidirectionalAttractorMap Fy Fx P_yx) = P_yx := by
  funext y; simp

end UnidirectionalDiagrams

section EstimatorAndForecastSkill

/-- Consistency of the locally weighted cross-mapping estimator: if the cross-map observable `g`
is continuous at `y` and every neighbor `nbrs k i` converges to `y` as library size `k → ∞`, then
`ccmEstimate y (nbrs k) (fun i ↦ g (nbrs k i))` converges to `g y`. -/
theorem ccmEstimate_tendsto_of_continuousAt {d m : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hg : ContinuousAt g y)
    {nbrs : ℕ → Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hnbrs : ∀ i, Tendsto (fun k ↦ nbrs k i) atTop (𝓝 y)) :
    Tendsto (fun k ↦ ccmEstimate y (nbrs k) (fun i ↦ g (nbrs k i))) atTop (𝓝 (g y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcomp : ∀ i : Fin (m + 1), ∀ᶠ k in atTop, |g (nbrs k i) - g y| ≤ ε / 2 := fun i ↦ by
    have hev := (Metric.tendsto_nhds.mp (hg.tendsto.comp (hnbrs i))) (ε / 2) (half_pos hε)
    filter_upwards [hev] with k hk
    exact (Real.dist_eq _ _ ▸ hk).le
  rcases Filter.eventually_atTop.mp (Filter.eventually_all.mpr hcomp) with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt
    (abs_ccmEstimate_sub_le y (nbrs k) (fun i ↦ g (nbrs k i)) (hN k hk)) (half_lt_self hε)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Convergent cross mapping forecast skill `ρ = |pearsonCorr x xHat μ|` measuring the magnitude
of the Pearson correlation between a target signal `x` and its cross-mapped estimate `xHat`. -/
noncomputable def ccmForecastSkill (x xHat : Ω → ℝ) (μ : MeasureTheory.Measure Ω) : ℝ :=
  |ProbabilityTheory.pearsonCorr x xHat μ|

theorem ccmForecastSkill_def :
    (ccmForecastSkill (Ω := Ω)) =
      fun x xHat μ ↦ |ProbabilityTheory.pearsonCorr x xHat μ| := (rfl)

@[simp]
theorem ccmForecastSkill_apply (x xHat : Ω → ℝ) (μ : MeasureTheory.Measure Ω) :
    ccmForecastSkill x xHat μ = |ProbabilityTheory.pearsonCorr x xHat μ| := (rfl)

theorem ccmForecastSkill_nonneg (x xHat : Ω → ℝ) (μ : MeasureTheory.Measure Ω) :
    0 ≤ ccmForecastSkill x xHat μ := abs_nonneg _

theorem ccmForecastSkill_comm (x xHat : Ω → ℝ) (μ : MeasureTheory.Measure Ω) :
    ccmForecastSkill x xHat μ = ccmForecastSkill xHat x μ := by
  rw [ccmForecastSkill_apply, ccmForecastSkill_apply, ProbabilityTheory.pearsonCorr_comm]

theorem ccmForecastSkill_congr {x x' xHat xHat' : Ω → ℝ} {μ : MeasureTheory.Measure Ω}
    (hx : x =ᵐ[μ] x') (hxHat : xHat =ᵐ[μ] xHat') :
    ccmForecastSkill x xHat μ = ccmForecastSkill x' xHat' μ := by
  rw [ccmForecastSkill_apply, ccmForecastSkill_apply,
    ProbabilityTheory.pearsonCorr_congr hx hxHat]

theorem ccmForecastSkill_le_one {x xHat : Ω → ℝ} {μ : MeasureTheory.Measure Ω}
    [IsFiniteMeasure μ] (hx : MemLp x 2 μ) (hxHat : MemLp xHat 2 μ) :
    ccmForecastSkill x xHat μ ≤ 1 :=
  ProbabilityTheory.abs_pearsonCorr_le_one hx hxHat

theorem ccmForecastSkill_self {x : Ω → ℝ} {μ : MeasureTheory.Measure Ω}
    (hx : MemLp x 2 μ) (hVx : 0 < Var[x; μ]) :
    ccmForecastSkill x x μ = 1 := by
  rw [ccmForecastSkill_apply, ProbabilityTheory.pearsonCorr_self hx hVx, abs_one]

theorem ccmForecastSkill_eq_one_of_affine {x : Ω → ℝ} {μ : MeasureTheory.Measure Ω}
    [IsProbabilityMeasure μ] (hx : MemLp x 2 μ) (hVx : 0 < Var[x; μ])
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ccmForecastSkill x (fun ω ↦ a * x ω + b) μ = 1 := by
  have haff : ProbabilityTheory.pearsonCorr x (fun ω ↦ a * x ω + b) μ =
      Real.sign (1 * a) * ProbabilityTheory.pearsonCorr x x μ := by
    simpa only [one_mul, add_zero] using
      ProbabilityTheory.pearsonCorr_affine hx hx one_ne_zero ha 0 b
  rw [ccmForecastSkill_apply, haff, one_mul, ProbabilityTheory.pearsonCorr_self hx hVx, mul_one]
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · rw [Real.sign_of_neg hlt]; norm_num
  · rw [Real.sign_of_pos hgt]; norm_num

theorem ccmForecastSkill_eq_zero_of_indepFun {x xHat : Ω → ℝ} {μ : MeasureTheory.Measure Ω}
    (h : x ⟂ᵢ[μ] xHat) (hx : MemLp x 2 μ) (hxHat : MemLp xHat 2 μ) :
    ccmForecastSkill x xHat μ = 0 := by
  rw [ccmForecastSkill_apply, h.pearsonCorr_eq_zero hx hxHat, abs_zero]

end EstimatorAndForecastSkill

end Papers.arxiv_2505_04815
