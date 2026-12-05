module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Izzo, Sebastien Origer, Giacomo
   Acciarini, Francesco Biscani, "High-order expansion of Neural Ordinary Differential Equations
   flows", arXiv:2504.08769 (v1), https://arxiv.org/abs/2504.08769v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2504_08769.MultiIndexTaylor
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Dynamics.Flow.TimeDependent

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Dynamics.Flow.Variational

/-!
# State Transition Tensors, Event Transition Tensors, and Time-Rescaled Augmented ODEs

This module formalizes the mathematical core of Event Transition Tensors (ETTs) for
parameterized ordinary differential equation flows, under standard Lean axioms:

1. **State Transition Tensors (STTs) and Flow Taylor Expansions**: concatenated state-parameter
   slices `flowSlice`, STT coefficients `stateTransitionTensor`, polynomial expansions
   `flowTaylorPoly`, the exact nominal-plus-sum expansion, and quantitative `(k + 1)`-st order
   Lagrange remainder bounds (`abs_flow_sub_flowTaylorPoly_le`).
2. **Event Manifolds, Trigger Times, and Event Transition Tensors**: the total time derivative
   `eventTotalDeriv`, transversality `IsTransversalNominalEvent`, implicit-function trigger time
   `eventTriggerTime` and event map `eventMap`, open-neighborhood `C^k` regularity, local
   uniqueness, first-order saltation sensitivity formulas (`hasFDerivAt_eventTriggerTime`,
   `hasFDerivAt_eventMap`), and ETT expansions with remainder bounds.
3. **Event Manifold Specializations**: fixed-time collapse (`fixedTimeEvent`) where every ETT
   equals the corresponding STT, spherical landing manifolds (`sphericalEvent`), and planar gate
   manifolds (`planarGateEvent`).
4. **Time-Rescaled Augmented ODE**: the repaired non-autonomous rescaled augmented ODE
   (`rescaledEventField`), forward and `T ≠ 0` iff trajectory equivalence
   (`rescaled_event_ode_of_orig`, `rescaled_event_ode_iff`), and a non-autonomous counterexample
   for the literal unscaled-time formula (`paperLiteralRescaled_counterexample`).

## Main declarations

* `Papers.arxiv_2504_08769.flowSlice`,
  `Papers.arxiv_2504_08769.stateTransitionTensor`,
  `Papers.arxiv_2504_08769.flowTaylorPoly`,
  `Papers.arxiv_2504_08769.flowTaylorPoly_eq_nominal_add_sum_stt`,
  `Papers.arxiv_2504_08769.abs_flow_sub_flowTaylorPoly_le`.
* `Papers.arxiv_2504_08769.eventTotalDeriv`,
  `Papers.arxiv_2504_08769.IsTransversalNominalEvent`,
  `Papers.arxiv_2504_08769.hasDerivAt_event_along_flow`,
  `Papers.arxiv_2504_08769.eventTriggerTime`,
  `Papers.arxiv_2504_08769.eventMap`,
  `Papers.arxiv_2504_08769.exists_isOpen_contDiffOn_eventMap`,
  `Papers.arxiv_2504_08769.hasFDerivAt_eventTriggerTime`,
  `Papers.arxiv_2504_08769.hasFDerivAt_eventMap`,
  `Papers.arxiv_2504_08769.eventTransitionTensor`,
  `Papers.arxiv_2504_08769.eventMapTaylorPoly`,
  `Papers.arxiv_2504_08769.abs_eventMap_sub_eventMapTaylorPoly_le`.
* `Papers.arxiv_2504_08769.fixedTimeEvent`,
  `Papers.arxiv_2504_08769.eventTransitionTensor_fixedTime_eq_stt`,
  `Papers.arxiv_2504_08769.sphericalEvent`,
  `Papers.arxiv_2504_08769.planarGateEvent`.
* `Papers.arxiv_2504_08769.rescaledEventField`,
  `Papers.arxiv_2504_08769.paperLiteralRescaledStateField`,
  `Papers.arxiv_2504_08769.rescaled_event_ode_of_orig`,
  `Papers.arxiv_2504_08769.rescaled_event_ode_iff`,
  `Papers.arxiv_2504_08769.paperLiteralRescaled_counterexample`.

## Source correspondence

From `main.tex` (`arXiv:2504.08769v1`):

* `Results: Event Transition Tensors` (lines 130–169, Eq. (3) `eq:event_map`,
  Eq. (4) `eq:ETT`): Sections 1 and 2.
* `Results: High-order analysis of the flow` (lines 205, 250–253, 300–302): Section 3.
* `Methods: Computing ETTs` (lines 318–347): Section 4.

## Formalization Notes

* `main.tex` line 339 (`arXiv:2504.08769v1`): the time-rescaled augmented ODE writes
  `T \pmb f(\pmb x, \pmb \theta, \tau)` instead of `T \pmb f(\pmb x, \pmb \theta, T \tau)`
  under `\tau = t / T` for non-autonomous `f`. Witnessed by `paperLiteralRescaled_counterexample`.
-/

public section

open Filter Set Topology
open scoped BigOperators ContDiff NNReal RealInnerProductSpace

namespace Papers.arxiv_2504_08769

/-! ### 1. State Transition Tensors and Flow Taylor Expansions -/

section StateTransitionTensors

/-- Squared Euclidean norm of `stateParamEquiv n p (x, θ)`: equals `‖x‖^2 + ‖θ‖^2`. -/
theorem norm_sq_stateParamEquiv (n p : ℕ) (x : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) :
    ‖stateParamEquiv n p (x, θ)‖ ^ 2 = ‖x‖ ^ 2 + ‖θ‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [stateParamEquiv_apply_castAdd]
  · rw [stateParamEquiv_apply_natAdd]

private lemma norm_stateParamEquiv_symm_le (n p : ℕ) (z : TauCeti.CoordinateSpace (n + p)) :
    ‖(stateParamEquiv n p).symm z‖ ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 =
      ‖((stateParamEquiv n p).symm z).1‖ ^ 2 + ‖((stateParamEquiv n p).symm z).2‖ ^ 2 := by
    conv_lhs => rw [← (stateParamEquiv n p).apply_symm_apply z]
    exact norm_sq_stateParamEquiv n p _ _
  have h1 : ‖((stateParamEquiv n p).symm z).1‖ ≤ ‖z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hsq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 : ‖((stateParamEquiv n p).symm z).2‖ ≤ ‖z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hsq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact max_le h1 h2

private lemma opNorm_stateParamEquiv_symm_le_one (n p : ℕ) :
    ‖((stateParamEquiv n p).symm :
      TauCeti.CoordinateSpace (n + p) →L[ℝ]
        TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul]
  exact norm_stateParamEquiv_symm_le n p z

private lemma opNorm_proj_le_one (q : ℕ) (j : Fin q) :
    ‖(EuclideanSpace.proj j : TauCeti.CoordinateSpace q →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j

private lemma abs_comp_stateParamEquiv_sub_mvTaylorPoly_le {n p q k : ℕ}
    {s : Set (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p)}
    {G : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace q}
    {x₀ δx₀ : TauCeti.CoordinateSpace n} {θ δθ : TauCeti.CoordinateSpace p}
    (j : Fin q) {M : ℝ} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hz₀ : (x₀, θ) ∈ s) (hz₁ : (x₀ + δx₀, θ + δθ) ∈ s)
    (hG : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) G s)
    (hM : ∀ r ∈ s, ‖iteratedFDeriv ℝ (k + 1) G r‖ ≤ M) :
    |G (x₀ + δx₀, θ + δθ) j -
      mvTaylorPoly k (fun z ↦ G ((stateParamEquiv n p).symm z) j)
        (stateParamEquiv n p (x₀, θ)) (stateParamEquiv n p (δx₀, δθ))| ≤
      M * ‖stateParamEquiv n p (δx₀, δθ)‖ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  let L₁ : TauCeti.CoordinateSpace q →L[ℝ] ℝ := EuclideanSpace.proj j
  let E := (stateParamEquiv n p).symm
  let L₂ : TauCeti.CoordinateSpace (n + p) →L[ℝ]
      TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p := E
  let s' : Set (TauCeti.CoordinateSpace (n + p)) := E ⁻¹' s
  have hs'_open : IsOpen s' := hs_open.preimage E.continuous
  have hs'_conv : Convex ℝ s' := hs_conv.linear_preimage E.toLinearMap
  have hz₀' : stateParamEquiv n p (x₀, θ) ∈ s' := by simpa [s', E] using hz₀
  have hz₁' : stateParamEquiv n p (x₀, θ) + stateParamEquiv n p (δx₀, δθ) ∈ s' := by
    rw [← map_add, Prod.mk_add_mk]
    simpa [s', E] using hz₁
  let g : TauCeti.CoordinateSpace (n + p) → ℝ := fun z ↦ G (E z) j
  have hg : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g s' :=
    L₁.contDiff.comp_contDiffOn (hG.comp_continuousLinearMap L₂)
  have hbound : ∀ z ∈ s', ‖iteratedFDeriv ℝ (k + 1) g z‖ ≤ M := by
    intro z hz
    have hcomp_eq : iteratedFDeriv ℝ (k + 1) g z =
        (iteratedFDeriv ℝ (k + 1) (L₁ ∘ G) (E z)).compContinuousLinearMap fun _ ↦ L₂ := by
      have h1 : iteratedFDerivWithin ℝ (k + 1) ((L₁ ∘ G) ∘ E) (E ⁻¹' s) z =
          (iteratedFDerivWithin ℝ (k + 1) (L₁ ∘ G) s (E z)).compContinuousLinearMap
            fun _ ↦ L₂ :=
        E.iteratedFDerivWithin_comp_right (L₁ ∘ G) hs_open.uniqueDiffOn hz (k + 1)
      have hLHS : iteratedFDerivWithin ℝ (k + 1) ((L₁ ∘ G) ∘ E) s' z =
          iteratedFDeriv ℝ (k + 1) g z :=
        iteratedFDerivWithin_eq_iteratedFDeriv hs'_open.uniqueDiffOn
          (hg.contDiffAt (hs'_open.mem_nhds hz)) hz
      have hRHS : iteratedFDerivWithin ℝ (k + 1) (L₁ ∘ G) s (E z) =
          iteratedFDeriv ℝ (k + 1) (L₁ ∘ G) (E z) :=
        iteratedFDerivWithin_eq_iteratedFDeriv hs_open.uniqueDiffOn
          ((L₁.contDiff.comp_contDiffOn hG).contDiffAt (hs_open.mem_nhds hz)) hz
      simpa only [g, s', hLHS, hRHS] using h1
    have hnorm_L1 :
        ‖iteratedFDeriv ℝ (k + 1) (L₁ ∘ G) (E z)‖ ≤ ‖iteratedFDeriv ℝ (k + 1) G (E z)‖ := by
      have hG_at : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) G (E z) :=
        hG.contDiffAt (hs_open.mem_nhds hz)
      exact (L₁.norm_iteratedFDeriv_comp_left hG_at le_rfl).trans
        (mul_le_of_le_one_left (norm_nonneg _) (opNorm_proj_le_one q j))
    rw [hcomp_eq]
    calc ‖(iteratedFDeriv ℝ (k + 1) (L₁ ∘ G) (E z)).compContinuousLinearMap fun _ ↦ L₂‖
        ≤ ‖iteratedFDeriv ℝ (k + 1) (L₁ ∘ G) (E z)‖ * ∏ _i : Fin (k + 1), ‖L₂‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDeriv ℝ (k + 1) (L₁ ∘ G) (E z)‖ * 1 := by
          gcongr
          calc ∏ _i : Fin (k + 1), ‖L₂‖ = ‖L₂‖ ^ (k + 1) := by simp
            _ ≤ 1 ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _)
                (opNorm_stateParamEquiv_symm_le_one n p) _
            _ = 1 := one_pow _
      _ = ‖iteratedFDeriv ℝ (k + 1) (L₁ ∘ G) (E z)‖ := mul_one _
      _ ≤ ‖iteratedFDeriv ℝ (k + 1) G (E z)‖ := hnorm_L1
      _ ≤ M := hM (E z) hz
  have hres := abs_sub_mvTaylorPoly_le_of_contDiffOn hs'_open hs'_conv hz₀' hz₁' hg hbound
  have heval : g (stateParamEquiv n p (x₀, θ) + stateParamEquiv n p (δx₀, δθ)) =
      G (x₀ + δx₀, θ + δθ) j := by
    rw [← map_add, Prod.mk_add_mk]
    simp [g, E]
  simpa only [heval] using hres

/-- Concatenated state-parameter flow slice `z ↦ Φ t x θ` where `z = [x, θ]`. -/
noncomputable def flowSlice {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t : ℝ) (z : TauCeti.CoordinateSpace (n + p)) : TauCeti.CoordinateSpace n :=
  Φ t ((stateParamEquiv n p).symm z).1 ((stateParamEquiv n p).symm z).2

lemma flowSlice_def {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t : ℝ) (z : TauCeti.CoordinateSpace (n + p)) :
    flowSlice Φ t z =
      Φ t ((stateParamEquiv n p).symm z).1 ((stateParamEquiv n p).symm z).2 := by
  rw [flowSlice]

@[simp, grind =]
lemma flowSlice_stateParamEquiv {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t : ℝ) (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) :
    flowSlice Φ t (stateParamEquiv n p (x, θ)) = Φ t x θ := by
  simp [flowSlice_def]

/-- State Transition Tensor (STT) coefficient `(1 / α!) ∂^α Φ_j(t; x₀, θ)` at order `α`. -/
noncomputable def stateTransitionTensor {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t : ℝ) (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (j : Fin n) (α : Fin (n + p) → ℕ) : ℝ :=
  mvTaylorCoeff α (fun z ↦ flowSlice Φ t z j) (stateParamEquiv n p (x₀, θ))

lemma stateTransitionTensor_def {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t : ℝ) (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (j : Fin n) (α : Fin (n + p) → ℕ) :
    stateTransitionTensor Φ t x₀ θ j α =
      mvTaylorCoeff α (fun z ↦ flowSlice Φ t z j) (stateParamEquiv n p (x₀, θ)) := by
  rw [stateTransitionTensor]

@[simp, grind =]
lemma stateTransitionTensor_zero {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t : ℝ) (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (j : Fin n) :
    stateTransitionTensor Φ t x₀ θ j 0 = Φ t x₀ θ j := by
  simp [stateTransitionTensor_def]

/-- Multivariate Taylor polynomial `P^k_{Φ_j}(δx₀, δθ)` of order `k` for the flow `Φ` around
`(x₀, θ)` at time `t`. -/
noncomputable def flowTaylorPoly {n p : ℕ} (k : ℕ)
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t : ℝ) (x₀ δx₀ : TauCeti.CoordinateSpace n) (θ δθ : TauCeti.CoordinateSpace p)
    (j : Fin n) : ℝ :=
  mvTaylorPoly k (fun z ↦ flowSlice Φ t z j)
    (stateParamEquiv n p (x₀, θ)) (stateParamEquiv n p (δx₀, δθ))

lemma flowTaylorPoly_def {n p : ℕ} (k : ℕ)
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t : ℝ) (x₀ δx₀ : TauCeti.CoordinateSpace n) (θ δθ : TauCeti.CoordinateSpace p)
    (j : Fin n) :
    flowTaylorPoly k Φ t x₀ δx₀ θ δθ j =
      mvTaylorPoly k (fun z ↦ flowSlice Φ t z j)
        (stateParamEquiv n p (x₀, θ)) (stateParamEquiv n p (δx₀, δθ)) := by
  rw [flowTaylorPoly]

@[simp, grind =]
lemma flowTaylorPoly_zero {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t : ℝ) (x₀ δx₀ : TauCeti.CoordinateSpace n) (θ δθ : TauCeti.CoordinateSpace p)
    (j : Fin n) :
    flowTaylorPoly 0 Φ t x₀ δx₀ θ δθ j = Φ t x₀ θ j := by
  simp [flowTaylorPoly_def]

@[simp, grind =]
lemma flowTaylorPoly_at_zero {n p : ℕ} (k : ℕ)
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t : ℝ) (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (j : Fin n) :
    flowTaylorPoly k Φ t x₀ 0 θ 0 j = Φ t x₀ θ j := by
  rw [flowTaylorPoly_def, show ((0 : TauCeti.CoordinateSpace n), (0 : TauCeti.CoordinateSpace p)) =
    0 from rfl, map_zero, mvTaylorPoly_at_zero, flowSlice_stateParamEquiv]

/-- Exact STT expansion of the flow Taylor polynomial around `(x₀, θ)`. -/
theorem flowTaylorPoly_eq_nominal_add_sum_stt {n p : ℕ} (k : ℕ)
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t : ℝ) (x₀ δx₀ : TauCeti.CoordinateSpace n) (θ δθ : TauCeti.CoordinateSpace p)
    (j : Fin n) :
    flowTaylorPoly k Φ t x₀ δx₀ θ δθ j =
      Φ t x₀ θ j + ∑ α ∈ ettMultiIndexSet (n + p) k,
        stateTransitionTensor Φ t x₀ θ j α *
          multiIndexMonomial (stateParamEquiv n p (δx₀, δθ)) α := by
  rw [flowTaylorPoly_def, mvTaylorPoly_def, flowSlice_stateParamEquiv]
  simp_rw [stateTransitionTensor_def]

/-- Quantitative `(k + 1)`-st order Lagrange remainder bound for `flowTaylorPoly` on an open
convex domain `s`. -/
theorem abs_flow_sub_flowTaylorPoly_le {n p k : ℕ}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {s : Set (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p)}
    {t : ℝ} {x₀ δx₀ : TauCeti.CoordinateSpace n} {θ δθ : TauCeti.CoordinateSpace p}
    (j : Fin n) {M : ℝ} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hz₀ : (x₀, θ) ∈ s) (hz₁ : (x₀ + δx₀, θ + δθ) ∈ s)
    (hΦ : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
      (fun q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p ↦ Φ t q.1 q.2) s)
    (hM : ∀ r ∈ s, ‖iteratedFDeriv ℝ (k + 1)
      (fun q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p ↦ Φ t q.1 q.2) r‖ ≤ M) :
    |Φ t (x₀ + δx₀) (θ + δθ) j - flowTaylorPoly k Φ t x₀ δx₀ θ δθ j| ≤
      M * ‖stateParamEquiv n p (δx₀, δθ)‖ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  rw [flowTaylorPoly_def]
  exact abs_comp_stateParamEquiv_sub_mvTaylorPoly_le j hs_open hs_conv hz₀ hz₁ hΦ hM

end StateTransitionTensors

/-! ### 2. Event Manifolds, Trigger Times, Event Maps, and Event Transition Tensors -/

section EventTransitionTensors

/-- Total time derivative `∂e/∂t + ∇_x e · f` of an event function `e` along vector field `f`. -/
noncomputable def eventTotalDeriv {n p : ℕ}
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ) : ℝ :=
  deriv (fun s ↦ e x θ s) t + fderiv ℝ (fun y ↦ e y θ t) x (f x θ t)

lemma eventTotalDeriv_def {n p : ℕ}
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ) :
    eventTotalDeriv f e x θ t =
      deriv (fun s ↦ e x θ s) t + fderiv ℝ (fun y ↦ e y θ t) x (f x θ t) := by
  rw [eventTotalDeriv]

/-- Transversal nominal event condition: `e(Φ(t_nom; x₀, θ), θ, t_nom) = 0` with nonzero total
time derivative `eventTotalDeriv f e (Φ(t_nom; x₀, θ), θ, t_nom) ≠ 0`. -/
def IsTransversalNominalEvent {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t_nom : ℝ) : Prop :=
  e (Φ t_nom x₀ θ) θ t_nom = 0 ∧
    eventTotalDeriv f e (Φ t_nom x₀ θ) θ t_nom ≠ 0

lemma isTransversalNominalEvent_def {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t_nom : ℝ) :
    IsTransversalNominalEvent Φ f e x₀ θ t_nom =
      (e (Φ t_nom x₀ θ) θ t_nom = 0 ∧
        eventTotalDeriv f e (Φ t_nom x₀ θ) θ t_nom ≠ 0) := by
  rw [IsTransversalNominalEvent]

@[simp, grind =]
lemma isTransversalNominalEvent_iff {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t_nom : ℝ) :
    IsTransversalNominalEvent Φ f e x₀ θ t_nom ↔
      e (Φ t_nom x₀ θ) θ t_nom = 0 ∧
        eventTotalDeriv f e (Φ t_nom x₀ θ) θ t_nom ≠ 0 := Iff.rfl

/-- Chain rule along a trajectory: if `t ↦ Φ t x₀ θ` has velocity `f (Φ t_nom x₀ θ) θ t_nom` at
`t_nom` and `e` is differentiable in `(x, t)` at `(Φ t_nom x₀ θ, t_nom)`, then
`t ↦ e (Φ t x₀ θ) θ t` has derivative `eventTotalDeriv f e (Φ t_nom x₀ θ) θ t_nom` at `t_nom`. -/
theorem hasDerivAt_event_along_flow {n p : ℕ}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} {t_nom : ℝ}
    (hΦ : HasDerivAt (fun t ↦ Φ t x₀ θ) (f (Φ t_nom x₀ θ) θ t_nom) t_nom)
    (he : DifferentiableAt ℝ (fun q : TauCeti.CoordinateSpace n × ℝ ↦ e q.1 θ q.2)
      (Φ t_nom x₀ θ, t_nom)) :
    HasDerivAt (fun t ↦ e (Φ t x₀ θ) θ t)
      (eventTotalDeriv f e (Φ t_nom x₀ θ) θ t_nom) t_nom := by
  let x_star := Φ t_nom x₀ θ
  let H : TauCeti.CoordinateSpace n × ℝ → ℝ := fun q ↦ e q.1 θ q.2
  have hH_fd : HasFDerivAt H (fderiv ℝ H (x_star, t_nom)) (x_star, t_nom) := he.hasFDerivAt
  have hcurve : HasDerivAt (fun t ↦ (Φ t x₀ θ, t)) (f x_star θ t_nom, 1) t_nom :=
    hΦ.prodMk (hasDerivAt_id t_nom)
  have hcomp : HasDerivAt (fun t ↦ e (Φ t x₀ θ) θ t)
      (fderiv ℝ H (x_star, t_nom) (f x_star θ t_nom, 1)) t_nom :=
    hH_fd.comp_hasDerivAt_of_eq t_nom hcurve rfl
  have hs : HasDerivAt (fun s ↦ e x_star θ s) (fderiv ℝ H (x_star, t_nom) (0, 1)) t_nom := by
    have hline : HasDerivAt (fun s : ℝ ↦ (x_star, s)) (0, 1) t_nom :=
      (hasDerivAt_const t_nom x_star).prodMk (hasDerivAt_id t_nom)
    exact hH_fd.comp_hasDerivAt_of_eq t_nom hline rfl
  have hx : HasFDerivAt (fun y ↦ e y θ t_nom)
      ((fderiv ℝ H (x_star, t_nom)).comp (ContinuousLinearMap.inl ℝ _ _)) x_star := by
    have hι : HasFDerivAt (fun y : TauCeti.CoordinateSpace n ↦ (y, t_nom))
        (ContinuousLinearMap.inl ℝ _ _) x_star :=
      ((hasFDerivAt_id x_star).prodMk (hasFDerivAt_const t_nom x_star)).congr_fderiv
        (by ext <;> simp)
    exact hH_fd.comp x_star hι
  have hsplit : (f x_star θ t_nom, (1 : ℝ)) = (0, 1) + (f x_star θ t_nom, 0) := by
    ext <;> simp
  rw [eventTotalDeriv_def, hs.deriv, hx.fderiv]
  convert hcomp using 1
  rw [hsplit, map_add]
  rfl

/-- Uncurried event condition `((x₀, θ), t) ↦ e (Φ t x₀ θ) θ t` for implicit-function inversion. -/
def eventCondition {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ) : ℝ :=
  e (Φ qt.2 qt.1.1 qt.1.2) qt.1.2 qt.2

lemma eventCondition_def {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ) :
    eventCondition Φ e qt = e (Φ qt.2 qt.1.1 qt.1.2) qt.1.2 qt.2 := by
  rw [eventCondition]

@[simp, grind =]
lemma eventCondition_apply {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ) :
    eventCondition Φ e qt = e (Φ qt.2 qt.1.1 qt.1.2) qt.1.2 qt.2 := by
  rw [eventCondition]

/-- Transfers `ContDiffAt` regularity of the slice-composed event condition at
`(stateParamEquiv n p (x₀, θ), t_nom)` to `eventCondition Φ e` at `((x₀, θ), t_nom)`. -/
lemma contDiffAt_eventCondition_of_slice {n p : ℕ} {k : WithTop ℕ∞}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} {t_nom : ℝ}
    (hslice : ContDiffAt ℝ k
      (fun q : TauCeti.CoordinateSpace (n + p) × ℝ ↦
        e (flowSlice Φ q.2 q.1) ((stateParamEquiv n p).symm q.1).2 q.2)
      (stateParamEquiv n p (x₀, θ), t_nom)) :
    ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom) := by
  let L : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ →L[ℝ]
      TauCeti.CoordinateSpace (n + p) × ℝ :=
    ((stateParamEquiv n p : _ →L[ℝ] _).prodMap (ContinuousLinearMap.id ℝ ℝ))
  have hcomp := hslice.comp ((x₀, θ), t_nom) L.contDiff.contDiffAt
  have heq : (fun q : TauCeti.CoordinateSpace (n + p) × ℝ ↦
        e (flowSlice Φ q.2 q.1) ((stateParamEquiv n p).symm q.1).2 q.2) ∘ L =
      eventCondition Φ e := by
    funext ⟨⟨x, θ'⟩, t⟩
    simp [L]
  rwa [heq] at hcomp

/-- Transfers `ContDiffOn` regularity of the slice-composed event condition on `s` to
`eventCondition Φ e` on the preimage under `Prod.map (stateParamEquiv n p) id`. -/
lemma contDiffOn_eventCondition_of_slice {n p : ℕ} {k : WithTop ℕ∞}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {s : Set (TauCeti.CoordinateSpace (n + p) × ℝ)}
    (hslice : ContDiffOn ℝ k
      (fun q : TauCeti.CoordinateSpace (n + p) × ℝ ↦
        e (flowSlice Φ q.2 q.1) ((stateParamEquiv n p).symm q.1).2 q.2) s) :
    ContDiffOn ℝ k (eventCondition Φ e)
      ((Prod.map (stateParamEquiv n p) id) ⁻¹' s) := by
  let L : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ →L[ℝ]
      TauCeti.CoordinateSpace (n + p) × ℝ :=
    ((stateParamEquiv n p : _ →L[ℝ] _).prodMap (ContinuousLinearMap.id ℝ ℝ))
  have hcomp := hslice.comp_continuousLinearMap L
  have heq : (fun q : TauCeti.CoordinateSpace (n + p) × ℝ ↦
        e (flowSlice Φ q.2 q.1) ((stateParamEquiv n p).symm q.1).2 q.2) ∘ L =
      eventCondition Φ e := by
    funext ⟨⟨x, θ'⟩, t⟩
    simp [L]
  have hpre : (L ⁻¹' s) = ((Prod.map (stateParamEquiv n p) id) ⁻¹' s) := rfl
  rwa [heq, hpre] at hcomp

/-- Partial derivative of `eventCondition Φ e` with respect to time `t` at `((x₀, θ), t_nom)` is
invertible under `IsTransversalNominalEvent`. -/
theorem isInvertible_inr_eventCondition {n p : ℕ}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} {t_nom : ℝ}
    (hΦt : HasDerivAt (fun t ↦ Φ t x₀ θ) (f (Φ t_nom x₀ θ) θ t_nom) t_nom)
    (he : DifferentiableAt ℝ (fun q : TauCeti.CoordinateSpace n × ℝ ↦ e q.1 θ q.2)
      (Φ t_nom x₀ θ, t_nom))
    (hc : DifferentiableAt ℝ (eventCondition Φ e) ((x₀, θ), t_nom))
    (htrans : IsTransversalNominalEvent Φ f e x₀ θ t_nom) :
    (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible := by
  let d := eventTotalDeriv f e (Φ t_nom x₀ θ) θ t_nom
  have hd_ne : d ≠ 0 := htrans.2
  have hι : HasFDerivAt
      (fun t : ℝ ↦ ((x₀, θ), t))
      (ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ) t_nom :=
    ((hasFDerivAt_const (x₀, θ) t_nom).prodMk (hasFDerivAt_id t_nom)).congr_fderiv
      (by ext <;> simp)
  have hd_along := (hasDerivAt_event_along_flow hΦt he).hasFDerivAt
  have hcomp : HasFDerivAt (fun t ↦ e (Φ t x₀ θ) θ t)
      (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
        ContinuousLinearMap.inr ℝ
          (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ) t_nom :=
    hc.hasFDerivAt.comp t_nom hι
  let T : ℝ →L[ℝ] ℝ :=
    fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ
  have hT_one : T 1 = d := by
    have heq := hcomp.unique hd_along
    simpa [T, d] using DFunLike.congr_fun heq 1
  have hT_mul (r : ℝ) : T r = d * r := by
    simpa [T, smul_eq_mul, mul_comm, hT_one] using map_smul T r (1 : ℝ)
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · ext1
    change T (d⁻¹ * 1) = 1
    rw [hT_mul]
    field_simp [hd_ne]
  · ext1
    change d⁻¹ * T 1 = 1
    rw [hT_one]
    field_simp [hd_ne]

/-- Implicit-function event trigger time `t*(x₀', θ')` solving `e (Φ t x₀' θ') θ' t = 0` near
`((x₀, θ), t_nom)` via `ContDiffAt.implicitFunction`. -/
noncomputable def eventTriggerTime {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t_nom : ℝ)
    {k : ℕ∞ω} (hk : k ≠ 0)
    (hc : ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom))
    (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible) :
    TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → ℝ :=
  hc.implicitFunction hk hi

lemma eventTriggerTime_def {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t_nom : ℝ)
    {k : ℕ∞ω} (hk : k ≠ 0)
    (hc : ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom))
    (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible) :
    eventTriggerTime Φ e x₀ θ t_nom hk hc hi = hc.implicitFunction hk hi := by
  rw [eventTriggerTime]

/-- Nominal value of `eventTriggerTime`: `t*(x₀, θ) = t_nom`. -/
@[simp, grind =]
theorem eventTriggerTime_nominal {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t_nom : ℝ)
    {k : ℕ∞ω} (hk : k ≠ 0)
    (hc : ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom))
    (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible) :
    eventTriggerTime Φ e x₀ θ t_nom hk hc hi (x₀, θ) = t_nom := by
  rw [eventTriggerTime_def]
  exact hc.implicitFunction_apply_self hk hi

/-- Event map `F(x₀', θ') = Φ (t*(x₀', θ')) x₀' θ'` evaluating the flow at trigger time `t*`. -/
noncomputable def eventMap {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t_star : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → ℝ)
    (q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) :
    TauCeti.CoordinateSpace n :=
  Φ (t_star q) q.1 q.2

lemma eventMap_def {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t_star : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → ℝ)
    (q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) :
    eventMap Φ t_star q = Φ (t_star q) q.1 q.2 := by
  rw [eventMap]

@[simp, grind =]
lemma eventMap_apply {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (t_star : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → ℝ)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) :
    eventMap Φ t_star (x₀, θ) = Φ (t_star (x₀, θ)) x₀ θ := by
  rw [eventMap]

/-- Nominal value of `eventMap` along `eventTriggerTime`: `F(x₀, θ) = Φ t_nom x₀ θ`. -/
@[grind =]
theorem eventMap_nominal {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t_nom : ℝ)
    {k : ℕ∞ω} (hk : k ≠ 0)
    (hc : ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom))
    (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible) :
    eventMap Φ (eventTriggerTime Φ e x₀ θ t_nom hk hc hi) (x₀, θ) = Φ t_nom x₀ θ := by
  rw [eventMap_apply, eventTriggerTime_nominal]

/-- Local uniqueness of the implicit trigger time near `((x₀, θ), t_nom)`:
`e (Φ t q.1 q.2) q.2 t = 0 ↔ t = t*(q)`. -/
theorem eventually_eq_eventTriggerTime_iff {n p : ℕ}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} {t_nom : ℝ}
    {k : ℕ∞ω} (hk : k ≠ 0)
    (hc : ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom))
    (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible)
    (hnom : e (Φ t_nom x₀ θ) θ t_nom = 0) :
    ∀ᶠ v in 𝓝 ((x₀, θ), t_nom),
      e (Φ v.2 v.1.1 v.1.2) v.1.2 v.2 = 0 ↔
        v.2 = eventTriggerTime Φ e x₀ θ t_nom hk hc hi v.1 := by
  filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hk hi] with v hv
  have hv0 : eventCondition Φ e ((x₀, θ), t_nom) = 0 := by simpa [eventCondition_def] using hnom
  rw [eventCondition_def, hv0] at hv
  rw [eventTriggerTime_def]
  exact hv.trans eq_comm

/-- Open-neighborhood `C^k` regularity and event-manifold constraint for `eventTriggerTime` and
`eventMap`, derived from `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`. -/
theorem exists_isOpen_contDiffOn_eventMap {n p : ℕ}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} {t_nom : ℝ}
    {k : ℕ∞ω} (hk : k ≠ 0)
    {s : Set (TauCeti.CoordinateSpace (n + p) × ℝ)} (hs_open : IsOpen s)
    (hs_mem : (stateParamEquiv n p (x₀, θ), t_nom) ∈ s)
    (hslice_e : ContDiffOn ℝ k
      (fun q : TauCeti.CoordinateSpace (n + p) × ℝ ↦
        e (flowSlice Φ q.2 q.1) ((stateParamEquiv n p).symm q.1).2 q.2) s)
    (hslice_Φ : ContDiffOn ℝ k
      (fun q : TauCeti.CoordinateSpace (n + p) × ℝ ↦ flowSlice Φ q.2 q.1) s)
    (hΦt : HasDerivAt (fun t ↦ Φ t x₀ θ) (f (Φ t_nom x₀ θ) θ t_nom) t_nom)
    (he : DifferentiableAt ℝ (fun q : TauCeti.CoordinateSpace n × ℝ ↦ e q.1 θ q.2)
      (Φ t_nom x₀ θ, t_nom))
    (htrans : IsTransversalNominalEvent Φ f e x₀ θ t_nom) :
    ∃ (hc : ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom))
      (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
        ContinuousLinearMap.inr ℝ
          (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible)
      (U : Set (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p)),
      IsOpen U ∧ (x₀, θ) ∈ U ∧
        ContDiffOn ℝ k (eventTriggerTime Φ e x₀ θ t_nom hk hc hi) U ∧
        ContDiffOn ℝ k (eventMap Φ (eventTriggerTime Φ e x₀ θ t_nom hk hc hi)) U ∧
        (∀ q ∈ U, e (eventMap Φ (eventTriggerTime Φ e x₀ θ t_nom hk hc hi) q) q.2
          (eventTriggerTime Φ e x₀ θ t_nom hk hc hi q) = 0) := by
  let L : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ →L[ℝ]
      TauCeti.CoordinateSpace (n + p) × ℝ :=
    ((stateParamEquiv n p : _ →L[ℝ] _).prodMap (ContinuousLinearMap.id ℝ ℝ))
  let s_prod : Set ((TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ) :=
    (Prod.map (stateParamEquiv n p) id) ⁻¹' s
  have hs_prod_open : IsOpen s_prod := hs_open.preimage L.continuous
  have hs_prod_mem : ((x₀, θ), t_nom) ∈ s_prod := by simpa [s_prod] using hs_mem
  have hc_on : ContDiffOn ℝ k (eventCondition Φ e) s_prod :=
    contDiffOn_eventCondition_of_slice hslice_e
  have hc : ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom) :=
    hc_on.contDiffAt (hs_prod_open.mem_nhds hs_prod_mem)
  have hi := isInvertible_inr_eventCondition hΦt he (hc.differentiableAt hk) htrans
  obtain ⟨U₀, hU₀_open, hU₀_mem, ht_on₀⟩ :=
    hc_on.exists_isOpen_contDiffOn_implicitFunction hs_prod_open hs_prod_mem hk hi
  let t_star := eventTriggerTime Φ e x₀ θ t_nom hk hc hi
  have hev_eq : ∀ᶠ q in 𝓝 (x₀, θ), eventCondition Φ e (q, t_star q) = 0 := by
    have h1 := hc.eventually_apply_implicitFunction hk hi
    have h0 : eventCondition Φ e ((x₀, θ), t_nom) = 0 := by
      simpa [eventCondition_def] using htrans.1
    rw [h0] at h1
    simpa only [t_star, eventTriggerTime_def] using h1
  have ht_cont : ContinuousAt t_star (x₀, θ) :=
    (hc.contDiffAt_implicitFunction hk hi).continuousAt
  have hev_mem : ∀ᶠ q in 𝓝 (x₀, θ), (q, t_star q) ∈ s_prod := by
    have hmem' : (fun q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p ↦
        (q, t_star q)) (x₀, θ) ∈ s_prod := by
      simpa [t_star, eventTriggerTime_nominal] using hs_prod_mem
    exact (continuousAt_id.prodMk ht_cont).eventually (hs_prod_open.mem_nhds hmem')
  obtain ⟨W₀, hW₀_sub, hW₀_open, hW₀_mem⟩ := eventually_nhds_iff.mp (hev_eq.and hev_mem)
  let U : Set (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) := U₀ ∩ W₀
  have hU_open : IsOpen U := hU₀_open.inter hW₀_open
  have hU_mem : (x₀, θ) ∈ U := ⟨hU₀_mem, hW₀_mem⟩
  have ht_on : ContDiffOn ℝ k t_star U := ht_on₀.mono Set.inter_subset_left
  have hΦ_prod : ContDiffOn ℝ k
      (fun qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
        Φ qt.2 qt.1.1 qt.1.2) s_prod := by
    have hcomp := hslice_Φ.comp_continuousLinearMap L
    have heq : (fun q : TauCeti.CoordinateSpace (n + p) × ℝ ↦ flowSlice Φ q.2 q.1) ∘ L =
        fun qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
          Φ qt.2 qt.1.1 qt.1.2 := by
      funext ⟨⟨x, θ'⟩, t⟩
      simp [L]
    have hpre : (L ⁻¹' s) = s_prod := rfl
    rwa [heq, hpre] at hcomp
  have hF_on : ContDiffOn ℝ k (eventMap Φ t_star) U := by
    have hmap : MapsTo (fun q ↦ (q, t_star q)) U s_prod :=
      fun q hq ↦ (hW₀_sub q hq.2).2
    have hpair : ContDiffOn ℝ k (fun q ↦ (q, t_star q)) U := contDiffOn_id.prodMk ht_on
    have hcomp := hΦ_prod.comp hpair hmap
    have heq : (fun qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
        Φ qt.2 qt.1.1 qt.1.2) ∘ (fun q ↦ (q, t_star q)) = eventMap Φ t_star := by
      funext q
      rfl
    rwa [heq] at hcomp
  refine ⟨hc, hi, U, hU_open, hU_mem, ht_on, hF_on, fun q hq ↦ ?_⟩
  have h0 := (hW₀_sub q hq.2).1
  simpa [eventMap, eventCondition_def, t_star] using h0

/-- Explicit first-order sensitivity formula for `eventTriggerTime`:
`D t*(x₀, θ) = -(eventTotalDeriv)⁻¹ • D_{(x₀, θ)}(q ↦ e (Φ t_nom q.1 q.2) q.2 t_nom)`. -/
theorem hasFDerivAt_eventTriggerTime {n p : ℕ}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} {t_nom : ℝ}
    {k : ℕ∞ω} (hk : k ≠ 0)
    (hc : ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom))
    (hΦt : HasDerivAt (fun t ↦ Φ t x₀ θ) (f (Φ t_nom x₀ θ) θ t_nom) t_nom)
    (he : DifferentiableAt ℝ (fun q : TauCeti.CoordinateSpace n × ℝ ↦ e q.1 θ q.2)
      (Φ t_nom x₀ θ, t_nom))
    (htrans : IsTransversalNominalEvent Φ f e x₀ θ t_nom)
    (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible) :
    HasFDerivAt (eventTriggerTime Φ e x₀ θ t_nom hk hc hi)
      (-(eventTotalDeriv f e (Φ t_nom x₀ θ) θ t_nom)⁻¹ •
        fderiv ℝ (fun q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p ↦
          e (Φ t_nom q.1 q.2) q.2 t_nom) (x₀, θ)) (x₀, θ) := by
  let d := eventTotalDeriv f e (Φ t_nom x₀ θ) θ t_nom
  have hd_ne : d ≠ 0 := htrans.2
  have hstrict := hc.hasStrictFDerivAt_implicitFunction hk hi
  have hfd := hstrict.hasFDerivAt
  rw [eventTriggerTime_def]
  refine hfd.congr_fderiv ?_
  let T : ℝ →L[ℝ] ℝ :=
    fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ
  have hι : HasFDerivAt
      (fun t : ℝ ↦ ((x₀, θ), t))
      (ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ) t_nom :=
    ((hasFDerivAt_const (x₀, θ) t_nom).prodMk (hasFDerivAt_id t_nom)).congr_fderiv
      (by ext <;> simp)
  have hcomp_t : HasFDerivAt (fun t ↦ e (Φ t x₀ θ) θ t) T t_nom :=
    (hc.differentiableAt hk).hasFDerivAt.comp t_nom hι
  have hd_along := (hasDerivAt_event_along_flow hΦt he).hasFDerivAt
  have hT_one : T 1 = d := by
    have heq := hcomp_t.unique hd_along
    simpa [T, d] using DFunLike.congr_fun heq 1
  have hT_mul (r : ℝ) : T r = d * r := by
    simpa [T, smul_eq_mul, mul_comm, hT_one] using map_smul T r (1 : ℝ)
  have hT_inv : T.inverse = d⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_
    · ext1
      change T (d⁻¹ * 1) = 1
      rw [hT_mul]
      field_simp [hd_ne]
    · ext1
      change d⁻¹ * T 1 = 1
      rw [hT_one]
      field_simp [hd_ne]
  have hιq : HasFDerivAt
      (fun q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p ↦ (q, t_nom))
      (ContinuousLinearMap.inl ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ) (x₀, θ) :=
    ((hasFDerivAt_id (x₀, θ)).prodMk (hasFDerivAt_const t_nom (x₀, θ))).congr_fderiv
      (by ext <;> simp)
  have hcomp_q : HasFDerivAt
      (fun q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p ↦
        e (Φ t_nom q.1 q.2) q.2 t_nom)
      (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
        ContinuousLinearMap.inl ℝ
          (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ) (x₀, θ) := by
    simpa only [Function.comp_def, eventCondition_apply] using
      (hc.differentiableAt hk).hasFDerivAt.comp (x₀, θ) hιq
  refine ContinuousLinearMap.ext fun δq ↦ ?_
  change -(T.inverse ((fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inl ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ) δq)) =
    (-(d⁻¹) • fderiv ℝ (fun q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p ↦
      e (Φ t_nom q.1 q.2) q.2 t_nom) (x₀, θ)) δq
  rw [hT_inv, smul_apply, ContinuousLinearMap.id_apply, hcomp_q.fderiv, smul_apply]
  change -(d⁻¹ * _) = (-d⁻¹) * _
  ring

/-- First-order saltation / event-variation formula for `eventMap`:
`D F(x₀, θ) = D_{(x₀, θ)}(q ↦ Φ t_nom q.1 q.2) + f (Φ t_nom x₀ θ) θ t_nom • D t*(x₀, θ)`. -/
theorem hasFDerivAt_eventMap {n p : ℕ}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} {t_nom : ℝ}
    {k : ℕ∞ω} (hk : k ≠ 0)
    (hc : ContDiffAt ℝ k (eventCondition Φ e) ((x₀, θ), t_nom))
    (hΦ_diff : DifferentiableAt ℝ
      (fun qt : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
        Φ qt.2 qt.1.1 qt.1.2) ((x₀, θ), t_nom))
    (hΦt : HasDerivAt (fun t ↦ Φ t x₀ θ) (f (Φ t_nom x₀ θ) θ t_nom) t_nom)
    (hi : (fderiv ℝ (eventCondition Φ e) ((x₀, θ), t_nom) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible) :
    HasFDerivAt (eventMap Φ (eventTriggerTime Φ e x₀ θ t_nom hk hc hi))
      (fderiv ℝ (fun q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p ↦
          Φ t_nom q.1 q.2) (x₀, θ) +
        (fderiv ℝ (eventTriggerTime Φ e x₀ θ t_nom hk hc hi) (x₀, θ)).smulRight
          (f (Φ t_nom x₀ θ) θ t_nom)) (x₀, θ) := by
  let t_star := eventTriggerTime Φ e x₀ θ t_nom hk hc hi
  let H : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ →
      TauCeti.CoordinateSpace n := fun qt ↦ Φ qt.2 qt.1.1 qt.1.2
  have ht_diff : DifferentiableAt ℝ t_star (x₀, θ) :=
    (hc.contDiffAt_implicitFunction hk hi).differentiableAt hk
  have ht_nom : t_star (x₀, θ) = t_nom := eventTriggerTime_nominal Φ e x₀ θ t_nom hk hc hi
  have hpair : HasFDerivAt (fun q ↦ (q, t_star q))
      ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ t_star (x₀, θ))) (x₀, θ) :=
    (hasFDerivAt_id (x₀, θ)).prodMk ht_diff.hasFDerivAt
  have hH_fd : HasFDerivAt H (fderiv ℝ H ((x₀, θ), t_nom)) ((x₀, θ), t_nom) :=
    hΦ_diff.hasFDerivAt
  have hcomp : HasFDerivAt (eventMap Φ t_star)
      ((fderiv ℝ H ((x₀, θ), t_nom)).comp
        ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ t_star (x₀, θ)))) (x₀, θ) := by
    have hH_fd' : HasFDerivAt H (fderiv ℝ H ((x₀, θ), t_nom)) ((x₀, θ), t_star (x₀, θ)) := by
      simpa only [ht_nom] using hH_fd
    have h1 := hH_fd'.comp (x₀, θ) hpair
    convert h1 using 1
    funext q
    rfl
  have hιq : HasFDerivAt
      (fun q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p ↦ (q, t_nom))
      (ContinuousLinearMap.inl ℝ _ _) (x₀, θ) :=
    ((hasFDerivAt_id (x₀, θ)).prodMk (hasFDerivAt_const t_nom (x₀, θ))).congr_fderiv
      (by ext <;> simp)
  have hq : fderiv ℝ (fun q : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p ↦
      Φ t_nom q.1 q.2) (x₀, θ) =
      (fderiv ℝ H ((x₀, θ), t_nom)).comp (ContinuousLinearMap.inl ℝ _ _) := by
    exact (hH_fd.comp (x₀, θ) hιq).fderiv
  have hιt : HasFDerivAt
      (fun t : ℝ ↦ ((x₀, θ), t))
      (ContinuousLinearMap.inr ℝ _ _) t_nom :=
    ((hasFDerivAt_const (x₀, θ) t_nom).prodMk (hasFDerivAt_id t_nom)).congr_fderiv
      (by ext <;> simp)
  have ht_slice : HasFDerivAt (fun t ↦ Φ t x₀ θ)
      ((fderiv ℝ H ((x₀, θ), t_nom)).comp (ContinuousLinearMap.inr ℝ _ _)) t_nom :=
    hH_fd.comp t_nom hιt
  have hHt_one : fderiv ℝ H ((x₀, θ), t_nom) (0, 1) = f (Φ t_nom x₀ θ) θ t_nom := by
    have heq := ht_slice.unique hΦt.hasFDerivAt
    simpa using DFunLike.congr_fun heq 1
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun δq ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.smulRight_apply]
  have hsplit : (δq, fderiv ℝ t_star (x₀, θ) δq) =
      (δq, 0) + fderiv ℝ t_star (x₀, θ) δq • (0, (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, hq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, hHt_one]

/-- Event Transition Tensor (ETT) coefficient `(1 / α!) ∂^α F_j(x₀, θ)` at order `α`. -/
noncomputable def eventTransitionTensor {n p : ℕ}
    (F : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (j : Fin n) (α : Fin (n + p) → ℕ) : ℝ :=
  mvTaylorCoeff α (fun z ↦ (F ((stateParamEquiv n p).symm z)) j)
    (stateParamEquiv n p (x₀, θ))

lemma eventTransitionTensor_def {n p : ℕ}
    (F : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (j : Fin n) (α : Fin (n + p) → ℕ) :
    eventTransitionTensor F x₀ θ j α =
      mvTaylorCoeff α (fun z ↦ (F ((stateParamEquiv n p).symm z)) j)
        (stateParamEquiv n p (x₀, θ)) := by
  rw [eventTransitionTensor]

@[simp, grind =]
lemma eventTransitionTensor_zero {n p : ℕ}
    (F : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (j : Fin n) :
    eventTransitionTensor F x₀ θ j 0 = F (x₀, θ) j := by
  simp [eventTransitionTensor_def]

/-- Multivariate Taylor polynomial `P^k_{F_j}(δx₀, δθ)` of order `k` for the event map `F`. -/
noncomputable def eventMapTaylorPoly {n p : ℕ} (k : ℕ)
    (F : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x₀ δx₀ : TauCeti.CoordinateSpace n) (θ δθ : TauCeti.CoordinateSpace p)
    (j : Fin n) : ℝ :=
  mvTaylorPoly k (fun z ↦ (F ((stateParamEquiv n p).symm z)) j)
    (stateParamEquiv n p (x₀, θ)) (stateParamEquiv n p (δx₀, δθ))

lemma eventMapTaylorPoly_def {n p : ℕ} (k : ℕ)
    (F : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x₀ δx₀ : TauCeti.CoordinateSpace n) (θ δθ : TauCeti.CoordinateSpace p)
    (j : Fin n) :
    eventMapTaylorPoly k F x₀ δx₀ θ δθ j =
      mvTaylorPoly k (fun z ↦ (F ((stateParamEquiv n p).symm z)) j)
        (stateParamEquiv n p (x₀, θ)) (stateParamEquiv n p (δx₀, δθ)) := by
  rw [eventMapTaylorPoly]

@[simp, grind =]
lemma eventMapTaylorPoly_zero {n p : ℕ}
    (F : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x₀ δx₀ : TauCeti.CoordinateSpace n) (θ δθ : TauCeti.CoordinateSpace p)
    (j : Fin n) :
    eventMapTaylorPoly 0 F x₀ δx₀ θ δθ j = F (x₀, θ) j := by
  simp [eventMapTaylorPoly_def]

@[simp, grind =]
lemma eventMapTaylorPoly_at_zero {n p : ℕ} (k : ℕ)
    (F : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (j : Fin n) :
    eventMapTaylorPoly k F x₀ 0 θ 0 j = F (x₀, θ) j := by
  rw [eventMapTaylorPoly_def,
    show ((0 : TauCeti.CoordinateSpace n), (0 : TauCeti.CoordinateSpace p)) = 0 from rfl,
    map_zero, mvTaylorPoly_at_zero]
  simp

/-- Vector-valued event map Taylor polynomial `P^k_F(δx₀, δθ)` in `TauCeti.CoordinateSpace n`. -/
noncomputable def eventMapTaylorPolyVec {n p : ℕ} (k : ℕ)
    (F : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x₀ δx₀ : TauCeti.CoordinateSpace n) (θ δθ : TauCeti.CoordinateSpace p) :
    TauCeti.CoordinateSpace n :=
  mvTaylorPolyVec k (fun z ↦ F ((stateParamEquiv n p).symm z))
    (stateParamEquiv n p (x₀, θ)) (stateParamEquiv n p (δx₀, δθ))

lemma eventMapTaylorPolyVec_def {n p : ℕ} (k : ℕ)
    (F : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x₀ δx₀ : TauCeti.CoordinateSpace n) (θ δθ : TauCeti.CoordinateSpace p) :
    eventMapTaylorPolyVec k F x₀ δx₀ θ δθ =
      mvTaylorPolyVec k (fun z ↦ F ((stateParamEquiv n p).symm z))
        (stateParamEquiv n p (x₀, θ)) (stateParamEquiv n p (δx₀, δθ)) := by
  rw [eventMapTaylorPolyVec]

@[simp, grind =]
lemma eventMapTaylorPolyVec_apply {n p : ℕ} (k : ℕ)
    (F : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x₀ δx₀ : TauCeti.CoordinateSpace n) (θ δθ : TauCeti.CoordinateSpace p)
    (j : Fin n) :
    eventMapTaylorPolyVec k F x₀ δx₀ θ δθ j = eventMapTaylorPoly k F x₀ δx₀ θ δθ j := by
  rw [eventMapTaylorPolyVec_def, mvTaylorPolyVec_apply, eventMapTaylorPoly_def]

/-- Exact ETT expansion of the event map Taylor polynomial around `(x₀, θ)`. -/
theorem eventMapTaylorPoly_eq_nominal_add_sum_ett {n p : ℕ} (k : ℕ)
    (F : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n)
    (x₀ δx₀ : TauCeti.CoordinateSpace n) (θ δθ : TauCeti.CoordinateSpace p)
    (j : Fin n) :
    eventMapTaylorPoly k F x₀ δx₀ θ δθ j =
      F (x₀, θ) j + ∑ α ∈ ettMultiIndexSet (n + p) k,
        eventTransitionTensor F x₀ θ j α *
          multiIndexMonomial (stateParamEquiv n p (δx₀, δθ)) α := by
  rw [eventMapTaylorPoly_def, mvTaylorPoly_def]
  simp [eventTransitionTensor_def]

/-- Quantitative `(k + 1)`-st order Lagrange remainder bound for `eventMapTaylorPoly` on an open
convex domain `s`. -/
theorem abs_eventMap_sub_eventMapTaylorPoly_le {n p k : ℕ}
    {F : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p → TauCeti.CoordinateSpace n}
    {s : Set (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p)}
    {x₀ δx₀ : TauCeti.CoordinateSpace n} {θ δθ : TauCeti.CoordinateSpace p}
    (j : Fin n) {M : ℝ} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hz₀ : (x₀, θ) ∈ s) (hz₁ : (x₀ + δx₀, θ + δθ) ∈ s)
    (hF : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F s)
    (hM : ∀ r ∈ s, ‖iteratedFDeriv ℝ (k + 1) F r‖ ≤ M) :
    |F (x₀ + δx₀, θ + δθ) j - eventMapTaylorPoly k F x₀ δx₀ θ δθ j| ≤
      M * ‖stateParamEquiv n p (δx₀, δθ)‖ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  rw [eventMapTaylorPoly_def]
  exact abs_comp_stateParamEquiv_sub_mvTaylorPoly_le j hs_open hs_conv hz₀ hz₁ hF hM

end EventTransitionTensors

/-! ### 3. Specializations of Event Manifolds -/

section EventSpecializations

/-- Fixed-time event function `e(x, θ, t) = t - T`, whose zero set is the hyperplane `t = T`. -/
def fixedTimeEvent {n p : ℕ} (T : ℝ) (_x : TauCeti.CoordinateSpace n)
    (_θ : TauCeti.CoordinateSpace p) (t : ℝ) : ℝ :=
  t - T

lemma fixedTimeEvent_def {n p : ℕ} (T : ℝ) (x : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) (t : ℝ) :
    fixedTimeEvent T x θ t = t - T := by rw [fixedTimeEvent]

@[simp, grind =]
lemma fixedTimeEvent_apply {n p : ℕ} (T : ℝ) (x : TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) (t : ℝ) :
    fixedTimeEvent T x θ t = t - T := by rw [fixedTimeEvent]

/-- Total time derivative of `fixedTimeEvent T` along any vector field `f` equals `1`. -/
@[simp, grind =]
theorem eventTotalDeriv_fixedTimeEvent {n p : ℕ}
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (T : ℝ) (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ) :
    eventTotalDeriv f (fixedTimeEvent T) x θ t = 1 := by
  have ht : HasDerivAt (fun s : ℝ ↦ s - T) 1 t := (hasDerivAt_id t).sub_const T
  have hx : HasFDerivAt (fun _ : TauCeti.CoordinateSpace n ↦ t - T)
      (0 : TauCeti.CoordinateSpace n →L[ℝ] ℝ) x :=
    hasFDerivAt_const (t - T) x
  rw [eventTotalDeriv_def]
  simp only [fixedTimeEvent_apply]
  rw [ht.deriv, hx.fderiv]
  simp

/-- Unconditional transversality of `fixedTimeEvent T` at `t_nom = T` for every flow `Φ` and
vector field `f`. -/
theorem isTransversalNominalEvent_fixedTimeEvent {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (T : ℝ) (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) :
    IsTransversalNominalEvent Φ f (fixedTimeEvent T) x₀ θ T := by
  rw [isTransversalNominalEvent_iff, fixedTimeEvent_apply, sub_self,
    eventTotalDeriv_fixedTimeEvent]
  exact ⟨rfl, one_ne_zero⟩

/-- For the constant trigger time `t*(q) = T`, the event map collapses to `q ↦ Φ T q.1 q.2`. -/
theorem eventMap_fixedTime_eq {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n) (T : ℝ) :
    eventMap Φ (fun _ ↦ T) = fun q ↦ Φ T q.1 q.2 := by
  funext q
  rw [eventMap]

/-- When the implicit trigger time for `fixedTimeEvent T` equals `T` everywhere (or locally), every
ETT coincides with the corresponding STT at time `T`. -/
theorem eventTransitionTensor_fixedTime_eq_stt {n p : ℕ}
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n) (T : ℝ)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p)
    (j : Fin n) (α : Fin (n + p) → ℕ) :
    eventTransitionTensor (eventMap Φ (fun _ ↦ T)) x₀ θ j α =
      stateTransitionTensor Φ T x₀ θ j α := by
  rw [eventTransitionTensor_def, stateTransitionTensor_def]
  simp only [eventMap, flowSlice]

/-- Local implicit-function collapse: for `fixedTimeEvent T`, the implicit trigger time
`eventTriggerTime` is identically equal to `T` in a neighborhood of `(x₀, θ)`, hence every ETT of
`eventMap Φ (eventTriggerTime ...)` equals the corresponding STT at time `T`. -/
theorem eventTransitionTensor_fixedTime_implicit_eq_stt {n p : ℕ}
    {Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n}
    {x₀ : TauCeti.CoordinateSpace n} {θ : TauCeti.CoordinateSpace p} (T : ℝ)
    {k : ℕ∞ω} (hk : k ≠ 0)
    (hc : ContDiffAt ℝ k (eventCondition Φ (fixedTimeEvent T)) ((x₀, θ), T))
    (hi : (fderiv ℝ (eventCondition Φ (fixedTimeEvent T)) ((x₀, θ), T) ∘L
      ContinuousLinearMap.inr ℝ
        (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ℝ).IsInvertible)
    (j : Fin n) (α : Fin (n + p) → ℕ) :
    eventTransitionTensor
        (eventMap Φ (eventTriggerTime Φ (fixedTimeEvent T) x₀ θ T hk hc hi)) x₀ θ j α =
      stateTransitionTensor Φ T x₀ θ j α := by
  let t_star := eventTriggerTime Φ (fixedTimeEvent T) x₀ θ T hk hc hi
  have hev_eq : ∀ᶠ q in 𝓝 (x₀, θ),
      eventCondition Φ (fixedTimeEvent T) (q, t_star q) =
        eventCondition Φ (fixedTimeEvent T) ((x₀, θ), T) :=
    hc.eventually_apply_implicitFunction hk hi
  have ht_ev : t_star =ᶠ[𝓝 (x₀, θ)] fun _ ↦ T := by
    filter_upwards [hev_eq] with q hq
    simp only [eventCondition_apply, fixedTimeEvent_apply, sub_self] at hq
    linarith
  have hF_ev : (fun z : TauCeti.CoordinateSpace (n + p) ↦
      (eventMap Φ t_star ((stateParamEquiv n p).symm z)) j) =ᶠ[𝓝 (stateParamEquiv n p (x₀, θ))]
      (fun z ↦ flowSlice Φ T z j) := by
    have hpre : Tendsto ((stateParamEquiv n p).symm)
        (𝓝 (stateParamEquiv n p (x₀, θ))) (𝓝 (x₀, θ)) := by
      have hc0 := ((stateParamEquiv n p).symm.continuous.continuousAt
        (x := stateParamEquiv n p (x₀, θ))).tendsto
      simpa using hc0
    filter_upwards [hpre.eventually ht_ev] with z hz
    simp [eventMap_def, flowSlice_def, hz]
  rw [eventTransitionTensor_def, stateTransitionTensor_def, mvTaylorCoeff_def, mvTaylorCoeff_def,
    multiIndexPartial_def, multiIndexPartial_def]
  have hcd := hF_ev.coordinateDeriv (multiIndexToWord α)
  rw [hcd.eq_of_nhds]

/-- Spherical landing event manifold `e(x, θ, t) = ‖piPos x - c_body‖^2 - R^2` (as used for the
Dimorphos surface landing analysis). -/
noncomputable def sphericalEvent {n p d_pos : ℕ}
    (piPos : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace d_pos)
    (c_body : TauCeti.CoordinateSpace d_pos) (R : ℝ)
    (x : TauCeti.CoordinateSpace n) (_θ : TauCeti.CoordinateSpace p) (_t : ℝ) : ℝ :=
  ‖piPos x - c_body‖ ^ 2 - R ^ 2

lemma sphericalEvent_def {n p d_pos : ℕ}
    (piPos : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace d_pos)
    (c_body : TauCeti.CoordinateSpace d_pos) (R : ℝ)
    (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ) :
    sphericalEvent piPos c_body R x θ t = ‖piPos x - c_body‖ ^ 2 - R ^ 2 := by
  rw [sphericalEvent]

@[simp, grind =]
lemma sphericalEvent_apply {n p d_pos : ℕ}
    (piPos : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace d_pos)
    (c_body : TauCeti.CoordinateSpace d_pos) (R : ℝ)
    (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ) :
    sphericalEvent piPos c_body R x θ t = ‖piPos x - c_body‖ ^ 2 - R ^ 2 := by
  rw [sphericalEvent]

/-- `sphericalEvent` is `ContDiff ℝ ⊤` (`C^ω`) jointly in `(x, θ, t)`. -/
theorem contDiff_sphericalEvent {n p d_pos : ℕ}
    (piPos : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace d_pos)
    (c_body : TauCeti.CoordinateSpace d_pos) (R : ℝ) :
    ContDiff ℝ ⊤ (fun q : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
      sphericalEvent (p := p) piPos c_body R q.1.1 q.1.2 q.2) := by
  have hdiff : ContDiff ℝ ⊤ (fun q : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
      piPos q.1.1 - c_body) :=
    (piPos.contDiff.comp (contDiff_fst.comp contDiff_fst)).sub contDiff_const
  simpa only [sphericalEvent_apply] using (hdiff.norm_sq ℝ).sub contDiff_const

/-- Total time derivative of `sphericalEvent` along `f`: equals
`2 * ⟪piPos x - c_body, piPos (f x θ t)⟫`. -/
@[simp, grind =]
theorem eventTotalDeriv_sphericalEvent {n p d_pos : ℕ}
    (piPos : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace d_pos)
    (c_body : TauCeti.CoordinateSpace d_pos) (R : ℝ)
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ) :
    eventTotalDeriv f (sphericalEvent piPos c_body R) x θ t =
      2 * ⟪piPos x - c_body, piPos (f x θ t)⟫ := by
  have ht : HasDerivAt (fun _ : ℝ ↦ ‖piPos x - c_body‖ ^ 2 - R ^ 2) 0 t :=
    hasDerivAt_const t _
  have hpos : HasFDerivAt (fun y : TauCeti.CoordinateSpace n ↦ piPos y - c_body) piPos x :=
    piPos.hasFDerivAt.sub_const c_body
  have hsq : HasFDerivAt (fun y : TauCeti.CoordinateSpace n ↦ ‖piPos y - c_body‖ ^ 2 - R ^ 2)
      ((2 • innerSL ℝ (piPos x - c_body)).comp piPos) x :=
    hpos.norm_sq.sub_const (R ^ 2)
  rw [eventTotalDeriv_def]
  simp only [sphericalEvent_apply]
  rw [ht.deriv, hsq.fderiv, zero_add]
  simp [inner_sub_left]

/-- Transversality for `sphericalEvent` reduces to lying on the sphere and having nonzero radial
velocity `⟪piPos (Φ t_nom x₀ θ) - c_body, piPos (f (Φ t_nom x₀ θ) θ t_nom)⟫ ≠ 0`. -/
theorem isTransversalNominalEvent_sphericalEvent_iff {n p d_pos : ℕ}
    (piPos : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace d_pos)
    (c_body : TauCeti.CoordinateSpace d_pos) (R : ℝ)
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t_nom : ℝ) :
    IsTransversalNominalEvent Φ f (sphericalEvent piPos c_body R) x₀ θ t_nom ↔
      ‖piPos (Φ t_nom x₀ θ) - c_body‖ ^ 2 = R ^ 2 ∧
        ⟪piPos (Φ t_nom x₀ θ) - c_body, piPos (f (Φ t_nom x₀ θ) θ t_nom)⟫ ≠ 0 := by
  rw [isTransversalNominalEvent_iff, sphericalEvent_apply, sub_eq_zero,
    eventTotalDeriv_sphericalEvent]
  simp

/-- Planar gate event manifold `e(x, θ, t) = ⟪n_gate, piPos x - c_gate⟫` (as used for drone
racing gate crossing). -/
noncomputable def planarGateEvent {n p d_pos : ℕ}
    (piPos : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace d_pos)
    (n_gate c_gate : TauCeti.CoordinateSpace d_pos)
    (x : TauCeti.CoordinateSpace n) (_θ : TauCeti.CoordinateSpace p) (_t : ℝ) : ℝ :=
  ⟪n_gate, piPos x - c_gate⟫

lemma planarGateEvent_def {n p d_pos : ℕ}
    (piPos : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace d_pos)
    (n_gate c_gate : TauCeti.CoordinateSpace d_pos)
    (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ) :
    planarGateEvent piPos n_gate c_gate x θ t = ⟪n_gate, piPos x - c_gate⟫ := by
  rw [planarGateEvent]

@[simp, grind =]
lemma planarGateEvent_apply {n p d_pos : ℕ}
    (piPos : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace d_pos)
    (n_gate c_gate : TauCeti.CoordinateSpace d_pos)
    (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ) :
    planarGateEvent piPos n_gate c_gate x θ t = ⟪n_gate, piPos x - c_gate⟫ := by
  rw [planarGateEvent]

/-- `planarGateEvent` is `ContDiff ℝ ⊤` (`C^ω`) jointly in `(x, θ, t)`. -/
theorem contDiff_planarGateEvent {n p d_pos : ℕ}
    (piPos : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace d_pos)
    (n_gate c_gate : TauCeti.CoordinateSpace d_pos) :
    ContDiff ℝ ⊤ (fun q : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
      planarGateEvent (p := p) piPos n_gate c_gate q.1.1 q.1.2 q.2) := by
  have hdiff : ContDiff ℝ ⊤ (fun q : (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) × ℝ ↦
      piPos q.1.1 - c_gate) :=
    (piPos.contDiff.comp (contDiff_fst.comp contDiff_fst)).sub contDiff_const
  simpa only [planarGateEvent_apply] using (contDiff_const (c := n_gate)).inner ℝ hdiff

/-- Total time derivative of `planarGateEvent` along `f`: equals `⟪n_gate, piPos (f x θ t)⟫`. -/
@[simp, grind =]
theorem eventTotalDeriv_planarGateEvent {n p d_pos : ℕ}
    (piPos : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace d_pos)
    (n_gate c_gate : TauCeti.CoordinateSpace d_pos)
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t : ℝ) :
    eventTotalDeriv f (planarGateEvent piPos n_gate c_gate) x θ t =
      ⟪n_gate, piPos (f x θ t)⟫ := by
  have ht : HasDerivAt (fun _ : ℝ ↦ ⟪n_gate, piPos x - c_gate⟫) 0 t :=
    hasDerivAt_const t _
  have hlin : HasFDerivAt (fun y : TauCeti.CoordinateSpace n ↦ ⟪n_gate, piPos y - c_gate⟫)
      ((innerSL ℝ n_gate).comp piPos) x := by
    have h1 := ((innerSL ℝ n_gate).hasFDerivAt.comp x
      (piPos.hasFDerivAt.sub_const c_gate))
    simpa only [Function.comp_def, innerSL_apply_apply] using h1
  rw [eventTotalDeriv_def]
  simp only [planarGateEvent_apply]
  rw [ht.deriv, hlin.fderiv, zero_add]
  simp

/-- Transversality for `planarGateEvent` reduces to lying on the gate plane and having nonzero
normal velocity `⟪n_gate, piPos (f (Φ t_nom x₀ θ) θ t_nom)⟫ ≠ 0`. -/
theorem isTransversalNominalEvent_planarGateEvent_iff {n p d_pos : ℕ}
    (piPos : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace d_pos)
    (n_gate c_gate : TauCeti.CoordinateSpace d_pos)
    (Φ : ℝ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p →
      TauCeti.CoordinateSpace n)
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (x₀ : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (t_nom : ℝ) :
    IsTransversalNominalEvent Φ f (planarGateEvent piPos n_gate c_gate) x₀ θ t_nom ↔
      ⟪n_gate, piPos (Φ t_nom x₀ θ) - c_gate⟫ = 0 ∧
        ⟪n_gate, piPos (f (Φ t_nom x₀ θ) θ t_nom)⟫ ≠ 0 := by
  rw [isTransversalNominalEvent_iff, planarGateEvent_apply, eventTotalDeriv_planarGateEvent]

end EventSpecializations

/-! ### 4. Time-Rescaled Augmented ODE, Non-Autonomous Counterexample, and Jet Inversion -/

section RescaledAugmentedODE

/-- Repaired non-autonomous rescaled augmented ODE vector field on `TauCeti.CoordinateSpace n × ℝ`
for normalized time `τ = t / T`:
`(T • f x θ (T * τ), T * eventTotalDeriv f e x θ (T * τ))`. -/
noncomputable def rescaledEventField {n p : ℕ}
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (θ : TauCeti.CoordinateSpace p) (T : ℝ) (τ : ℝ)
    (y : TauCeti.CoordinateSpace n × ℝ) : TauCeti.CoordinateSpace n × ℝ :=
  (T • f y.1 θ (T * τ), T * eventTotalDeriv f e y.1 θ (T * τ))

lemma rescaledEventField_def {n p : ℕ}
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (θ : TauCeti.CoordinateSpace p) (T : ℝ) (τ : ℝ)
    (y : TauCeti.CoordinateSpace n × ℝ) :
    rescaledEventField f e θ T τ y =
      (T • f y.1 θ (T * τ), T * eventTotalDeriv f e y.1 θ (T * τ)) := by
  rw [rescaledEventField]

@[simp, grind =]
lemma rescaledEventField_apply {n p : ℕ}
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (θ : TauCeti.CoordinateSpace p) (T : ℝ) (τ : ℝ)
    (x : TauCeti.CoordinateSpace n) (ε : ℝ) :
    rescaledEventField f e θ T τ (x, ε) =
      (T • f x θ (T * τ), T * eventTotalDeriv f e x θ (T * τ)) := by
  rw [rescaledEventField]

/-- Literal rescaled state RHS printed in `main.tex` line 339 (`T • f x θ τ` using unscaled `τ`
in the time slot). -/
def paperLiteralRescaledStateField {n p : ℕ}
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) (T : ℝ) (τ : ℝ)
    (x : TauCeti.CoordinateSpace n) : TauCeti.CoordinateSpace n :=
  T • f x θ τ

lemma paperLiteralRescaledStateField_def {n p : ℕ}
    (f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n)
    (θ : TauCeti.CoordinateSpace p) (T : ℝ) (τ : ℝ)
    (x : TauCeti.CoordinateSpace n) :
    paperLiteralRescaledStateField f θ T τ x = T • f x θ τ := by
  rw [paperLiteralRescaledStateField]

/-- Autonomous coincidence: when `f` is time-independent, `paperLiteralRescaledStateField` agrees
identically with the first component of `rescaledEventField`. -/
theorem paperLiteralRescaledStateField_eq_of_autonomous {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n}
    (haut : ∀ x θ t₁ t₂, f x θ t₁ = f x θ t₂)
    (e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ)
    (θ : TauCeti.CoordinateSpace p) (T τ : ℝ) (x : TauCeti.CoordinateSpace n) (ε : ℝ) :
    paperLiteralRescaledStateField f θ T τ x =
      (rescaledEventField f e θ T τ (x, ε)).1 := by
  rw [paperLiteralRescaledStateField_def, rescaledEventField_apply, haut x θ τ (T * τ)]

/-- Forward trajectory correspondence for the repaired rescaled augmented ODE: if `x_orig`
solves `x_orig'(t) = f(x_orig t, θ, t)` with `x_orig 0 = x₀` and `e` is `C^1`, then
`(x_resc τ, ε_resc τ)` with `x_resc τ = x_orig (T * τ)` and
`ε_resc τ = ε₀ + e(x_orig(T * τ), θ, T * τ) - e(x₀, θ, 0)` solves `rescaledEventField`. -/
theorem rescaled_event_ode_of_orig {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {θ : TauCeti.CoordinateSpace p} {x₀ : TauCeti.CoordinateSpace n}
    {x_orig : ℝ → TauCeti.CoordinateSpace n} {T ε₀ : ℝ}
    (hx_init : x_orig 0 = x₀)
    (hx_deriv : ∀ t : ℝ, HasDerivAt x_orig (f (x_orig t) θ t) t)
    (he_diff : ∀ x t, DifferentiableAt ℝ
      (fun q : TauCeti.CoordinateSpace n × ℝ ↦ e q.1 θ q.2) (x, t)) :
    let x_resc : ℝ → TauCeti.CoordinateSpace n := fun τ ↦ x_orig (T * τ)
    let ε_resc : ℝ → ℝ := fun τ ↦ ε₀ + e (x_orig (T * τ)) θ (T * τ) - e x₀ θ 0
    (x_resc 0 = x₀ ∧ ε_resc 0 = ε₀) ∧
      (∀ τ : ℝ, HasDerivAt (fun s ↦ (x_resc s, ε_resc s))
        (rescaledEventField f e θ T τ (x_resc τ, ε_resc τ)) τ) ∧
      (x_resc 1 = x_orig T ∧ (ε₀ = e x₀ θ 0 → ε_resc 1 = e (x_orig T) θ T)) := by
  dsimp only
  refine ⟨⟨by simp [hx_init], by simp [hx_init]⟩, fun τ ↦ ?_, ⟨by simp, fun hε ↦ by simp [hε]⟩⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ T * s) T τ := by
    have h1 := (hasDerivAt_id' τ).const_mul T
    simpa only [mul_one, id] using h1
  have hx_resc : HasDerivAt (fun s ↦ x_orig (T * s)) (T • f (x_orig (T * τ)) θ (T * τ)) τ := by
    have hcomp := (hx_deriv (T * τ)).scomp τ hlin
    simpa only [Function.comp_def] using hcomp
  have hΦ_t : HasDerivAt x_orig (f (x_orig (T * τ)) θ (T * τ)) (T * τ) := hx_deriv (T * τ)
  have he_t : HasDerivAt (fun t ↦ e (x_orig t) θ t)
      (eventTotalDeriv f e (x_orig (T * τ)) θ (T * τ)) (T * τ) := by
    let x_star := x_orig (T * τ)
    let H : TauCeti.CoordinateSpace n × ℝ → ℝ := fun q ↦ e q.1 θ q.2
    have hH_fd : HasFDerivAt H (fderiv ℝ H (x_star, T * τ)) (x_star, T * τ) :=
      (he_diff x_star (T * τ)).hasFDerivAt
    have hcurve : HasDerivAt (fun t ↦ (x_orig t, t)) (f x_star θ (T * τ), 1) (T * τ) :=
      hΦ_t.prodMk (hasDerivAt_id (T * τ))
    have hcomp := hH_fd.comp_hasDerivAt_of_eq (T * τ) hcurve rfl
    have hs : HasDerivAt (fun s ↦ e x_star θ s) (fderiv ℝ H (x_star, T * τ) (0, 1)) (T * τ) := by
      have hline : HasDerivAt (fun s : ℝ ↦ (x_star, s)) (0, 1) (T * τ) :=
        (hasDerivAt_const (T * τ) x_star).prodMk (hasDerivAt_id (T * τ))
      exact hH_fd.comp_hasDerivAt_of_eq (T * τ) hline rfl
    have hx : HasFDerivAt (fun y ↦ e y θ (T * τ))
        ((fderiv ℝ H (x_star, T * τ)).comp (ContinuousLinearMap.inl ℝ _ _)) x_star := by
      have hι : HasFDerivAt (fun y : TauCeti.CoordinateSpace n ↦ (y, T * τ))
          (ContinuousLinearMap.inl ℝ _ _) x_star :=
        ((hasFDerivAt_id x_star).prodMk (hasFDerivAt_const (T * τ) x_star)).congr_fderiv
          (by ext <;> simp)
      exact hH_fd.comp x_star hι
    have hsplit : (f x_star θ (T * τ), (1 : ℝ)) = (0, 1) + (f x_star θ (T * τ), 0) := by
      ext <;> simp
    rw [eventTotalDeriv_def, hs.deriv, hx.fderiv]
    convert hcomp using 1
    · funext t; rfl
    · rw [hsplit, map_add]; rfl
  have hε_resc : HasDerivAt (fun s ↦ ε₀ + e (x_orig (T * s)) θ (T * s) - e x₀ θ 0)
      (T * eventTotalDeriv f e (x_orig (T * τ)) θ (T * τ)) τ := by
    have hcomp := ((he_t.scomp τ hlin).const_add ε₀).sub_const (e x₀ θ 0)
    simpa only [Function.comp_def, smul_eq_mul] using hcomp
  exact hx_resc.prodMk hε_resc

/-- Two-way trajectory equivalence for the repaired rescaled augmented ODE when `T ≠ 0`:
`x_orig` solves `x_orig'(t) = f(x_orig t, θ, t)` with `x_orig 0 = x₀` if and only if
`(x_orig (T * τ), ε₀ + e(x_orig(T * τ), θ, T * τ) - e(x₀, θ, 0))` solves
`rescaledEventField`. -/
theorem rescaled_event_ode_iff {n p : ℕ}
    {f : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ →
      TauCeti.CoordinateSpace n}
    {e : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace p → ℝ → ℝ}
    {θ : TauCeti.CoordinateSpace p} {x₀ : TauCeti.CoordinateSpace n}
    {x_orig : ℝ → TauCeti.CoordinateSpace n} {T ε₀ : ℝ}
    (hT : T ≠ 0)
    (he_diff : ∀ x t, DifferentiableAt ℝ
      (fun q : TauCeti.CoordinateSpace n × ℝ ↦ e q.1 θ q.2) (x, t)) :
    (x_orig 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x_orig (f (x_orig t) θ t) t) ↔
      let x_resc : ℝ → TauCeti.CoordinateSpace n := fun τ ↦ x_orig (T * τ)
      let ε_resc : ℝ → ℝ := fun τ ↦ ε₀ + e (x_orig (T * τ)) θ (T * τ) - e x₀ θ 0
      (x_resc 0 = x₀ ∧ ε_resc 0 = ε₀) ∧
        (∀ τ : ℝ, HasDerivAt (fun s ↦ (x_resc s, ε_resc s))
          (rescaledEventField f e θ T τ (x_resc τ, ε_resc τ)) τ) ∧
        (x_resc 1 = x_orig T ∧ (ε₀ = e x₀ θ 0 → ε_resc 1 = e (x_orig T) θ T)) := by
  refine ⟨fun ⟨hx_init, hx_deriv⟩ ↦ rescaled_event_ode_of_orig hx_init hx_deriv he_diff, ?_⟩
  rintro ⟨⟨hx0, _⟩, hderiv, _⟩
  refine ⟨by simpa using hx0, fun t ↦ ?_⟩
  have hfst : HasDerivAt (fun s : ℝ ↦ x_orig (T * s))
      (T • f (x_orig t) θ t) (T⁻¹ * t) := by
    have ht : T * (T⁻¹ * t) = t := by field_simp [hT]
    simpa [rescaledEventField_apply, ht] using (hderiv (T⁻¹ * t)).hasFDerivAt.fst.hasDerivAt
  have hinv : HasDerivAt (fun u : ℝ ↦ T⁻¹ * u) T⁻¹ t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul T⁻¹
  have hcomp := hfst.scomp t hinv
  have hfn : (fun s ↦ x_orig (T * s)) ∘ (fun u ↦ T⁻¹ * u) = x_orig := by
    funext u; simp only [Function.comp_def]; congr 1; field_simp [hT]
  rw [hfn, smul_smul, inv_mul_cancel₀ hT, one_smul] at hcomp; exact hcomp

/-- Non-autonomous discrepancy counterexample for `main.tex` line 339 (`arXiv:2504.08769v1`):
for `f(x, θ, t) = (2 * t) • single 0 1`, `x₀ = 0`, `e(x, θ, t) = t - 2`, `T = 2`, the true state
at the transversal event time `T = 2` is `x_orig 2 0 = 4`, whereas the literal unscaled-time RHS
`T • f x θ τ` yields `x_lit 1 0 = 2 ≠ 4`. -/
theorem paperLiteralRescaled_counterexample :
    let f : TauCeti.CoordinateSpace 1 → TauCeti.CoordinateSpace 1 → ℝ →
        TauCeti.CoordinateSpace 1 :=
      fun _ _ t ↦ (2 * t) • EuclideanSpace.single 0 (1 : ℝ)
    let Φ : ℝ → TauCeti.CoordinateSpace 1 → TauCeti.CoordinateSpace 1 →
        TauCeti.CoordinateSpace 1 :=
      fun t x₀ _ ↦ x₀ + (t ^ 2) • EuclideanSpace.single 0 (1 : ℝ)
    let e : TauCeti.CoordinateSpace 1 → TauCeti.CoordinateSpace 1 → ℝ → ℝ :=
      fixedTimeEvent 2
    let x₀ : TauCeti.CoordinateSpace 1 := 0
    let θ : TauCeti.CoordinateSpace 1 := 0
    let x_orig : ℝ → TauCeti.CoordinateSpace 1 := fun t ↦ Φ t x₀ θ
    let x_lit : ℝ → TauCeti.CoordinateSpace 1 :=
      fun τ ↦ (2 * τ ^ 2) • EuclideanSpace.single 0 (1 : ℝ)
    (ContDiff ℝ ⊤ fun q : (TauCeti.CoordinateSpace 1 × TauCeti.CoordinateSpace 1) × ℝ ↦
        f q.1.1 q.1.2 q.2) ∧
      (∀ t, HasDerivAt x_orig (f (x_orig t) θ t) t) ∧
      IsTransversalNominalEvent Φ f e x₀ θ 2 ∧ x_orig 0 = 0 ∧ x_orig 2 0 = 4 ∧
      (x_lit 0 = 0 ∧ ∀ τ, HasDerivAt x_lit (paperLiteralRescaledStateField f θ 2 τ (x_lit τ)) τ) ∧
      x_lit 1 0 = 2 ∧ x_lit 1 0 ≠ x_orig 2 0 := by
  dsimp only
  refine ⟨(contDiff_const.mul contDiff_snd).smul contDiff_const, fun t ↦ ?_,
    isTransversalNominalEvent_fixedTimeEvent _ _ 2 0 0, by simp, by simp; norm_num,
    ⟨by simp, fun τ ↦ ?_⟩, by simp, by norm_num⟩
  · have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hsmul := hpow.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    simpa only [zero_add] using hsmul.const_add (0 : TauCeti.CoordinateSpace 1)
  · have hpow : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (2 * (2 * τ)) τ := by
      simpa using (hasDerivAt_pow 2 τ).const_mul 2
    have hsmul := hpow.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    rw [paperLiteralRescaledStateField_def, smul_smul]; exact hsmul

end RescaledAugmentedODE

end Papers.arxiv_2504_08769
