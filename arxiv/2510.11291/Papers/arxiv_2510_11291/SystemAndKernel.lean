module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, Xiaolong Xu,
   "Network-Optimised Spiking Neural Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and
   Delay-Tail Control", arXiv:2510.11291 (v2), https://arxiv.org/abs/2510.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2510_11291.Defs
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# System Model and NOS Kernel Dynamics for 6G O-RAN Scheduling

This module formalizes the system model, stochastic compound-Poisson queue kernel, Poisson
random measure shot-noise drive, and continuous/discrete Network-Optimised Spiking Neural
Network (NOS) kernel dynamics from Sections II and III of Muhammad Bilal and Xiaolong Xu,
*"Network-Optimised Spiking Neural Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and
Delay-Tail Control"* (`arXiv:2510.11291v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_11291.slotService`, `Papers.arxiv_2510_11291.nextBacklog`,
  `Papers.arxiv_2510_11291.backlogTrajectory`: per-slot service rate, backlog recursion,
  and multi-slot trajectory with non-negativity and telescoping bounds.
* `Papers.arxiv_2510_11291.compoundPoissonArrivalLaw`,
  `Papers.arxiv_2510_11291.discreteQueueStepKernel`: stochastic compound-Poisson arrival
  law (exact mean and exponential moments) and one-step Markov transition kernel for the
  discrete queue recursion.
* `Papers.arxiv_2510_11291.IsCliqueFeasible`: interference clique PRB fraction feasibility.
* `Papers.arxiv_2510_11291.scaledBacklog`, `Papers.arxiv_2510_11291.centeredLeak`,
  `Papers.arxiv_2510_11291.operatingRefV`, `Papers.arxiv_2510_11291.arrivalNoiseMean`:
  queue-scale conversion and operating-point mean drift alignment (`mean_drift_alignment`,
  `hasDerivAt_centeredLeak`, `integral_nosExcitabilityDrift_eq`).
* `Papers.arxiv_2510_11291.hasDerivAt_fSat`, `Papers.arxiv_2510_11291.abs_fSatDeriv_le_lSat`,
  `Papers.arxiv_2510_11291.fSatDeriv_at_critical`,
  `Papers.arxiv_2510_11291.sSup_abs_fSatDeriv_eq_lSat`,
  `Papers.arxiv_2510_11291.abs_fSat_sub_le_lSat`: analytic derivative, sharp Lipschitz
  constant attainment, and global Lipschitz continuity for `fSat`.
* `Papers.arxiv_2510_11291.shotNoiseDrive`, `Papers.arxiv_2510_11291.shotNoiseKernel`,
  `Papers.arxiv_2510_11291.poissonShotNoiseDrive`: finite-sum and Poisson random measure
  shot-noise arrival drives with exact Campbell mean and steady-state limit.
* `Papers.arxiv_2510_11291.nosExcitabilityDrift`,
  `Papers.arxiv_2510_11291.nosRecoveryDrift`,
  `Papers.arxiv_2510_11291.nosLocalDrift2D`: two-state NOS vector field and 2D local drift
  Lipschitz bound (`norm_nosLocalDrift2D_sub_le`).
* `Papers.arxiv_2510_11291.spikeTriggerRatio`, `Papers.arxiv_2510_11291.spikeIndicator`,
  `Papers.arxiv_2510_11291.softResetV`, `Papers.arxiv_2510_11291.softResetU`,
  `Papers.arxiv_2510_11291.nosResetState`: threshold spike generation and exponential soft
  reset contraction towards baseline `c` (`exp_neg_mul_lt_one`, `softResetV_contraction`).
* `Papers.arxiv_2510_11291.requestEWMA`, `Papers.arxiv_2510_11291.suppressedRequest`,
  `Papers.arxiv_2510_11291.rateEWMA`, `Papers.arxiv_2510_11291.pfWeight`,
  `Papers.arxiv_2510_11291.continuousCliqueAlloc`, `Papers.arxiv_2510_11291.floorPRBCount`,
  `Papers.arxiv_2510_11291.floorPRBFraction`: spike-to-PRB pipeline, proportional-fairness
  weighting, continuous clique allocation feasibility, and integer PRB flooring and
  water-fill rounding feasibility.
-/

public section

namespace Papers.arxiv_2510_11291

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory.Kernel

/-! ## Section II: System Model and Queue Dynamics -/

/-- Per-slot service delivered to a bearer with per-PRB rate `μ` and allocated PRB fraction
`x`. -/
@[expose] def slotService (μ x : ℝ) : ℝ := μ * x

lemma slotService_def (μ x : ℝ) : slotService μ x = μ * x := rfl

@[simp, grind =]
lemma slotService_apply (μ x : ℝ) : slotService μ x = μ * x := rfl

lemma slotService_nonneg {μ x : ℝ} (hμ : 0 ≤ μ) (hx : 0 ≤ x) :
    0 ≤ slotService μ x :=
  mul_nonneg hμ hx

lemma slotService_le_rate {μ x : ℝ} (hμ : 0 ≤ μ) (hx : x ≤ 1) :
    slotService μ x ≤ μ := by
  simpa [slotService] using mul_le_of_le_one_right hμ hx

/-- Vectorized per-slot service across `N` bearers. -/
@[expose] def vecSlotService {N : ℕ} (μ x : Fin N → ℝ) (i : Fin N) : ℝ :=
  slotService (μ i) (x i)

lemma vecSlotService_def {N : ℕ} (μ x : Fin N → ℝ) (i : Fin N) :
    vecSlotService μ x i = slotService (μ i) (x i) := rfl

@[simp, grind =]
lemma vecSlotService_apply {N : ℕ} (μ x : Fin N → ℝ) (i : Fin N) :
    vecSlotService μ x i = μ i * x i := rfl

lemma vecSlotService_nonneg {N : ℕ} {μ x : Fin N → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hx : ∀ i, 0 ≤ x i) (i : Fin N) :
    0 ≤ vecSlotService μ x i :=
  slotService_nonneg (hμ i) (hx i)

lemma vecSlotService_le_rate {N : ℕ} {μ x : Fin N → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hx : ∀ i, x i ≤ 1) (i : Fin N) :
    vecSlotService μ x i ≤ μ i :=
  slotService_le_rate (hμ i) (hx i)

/-- Single-slot backlog update $q(t+1) = \max(0, q(t) + a(t) - s(t))$. -/
@[expose] def nextBacklog (q a s : ℝ) : ℝ := max 0 (q + a - s)

lemma nextBacklog_def (q a s : ℝ) : nextBacklog q a s = max 0 (q + a - s) := rfl

@[simp, grind =]
lemma nextBacklog_apply (q a s : ℝ) : nextBacklog q a s = max 0 (q + a - s) := rfl

lemma nextBacklog_nonneg (q a s : ℝ) : 0 ≤ nextBacklog q a s :=
  le_max_left 0 (q + a - s)

lemma sub_le_nextBacklog (q a s : ℝ) : q + a - s ≤ nextBacklog q a s :=
  le_max_right 0 (q + a - s)

lemma nextBacklog_le_add {q a s : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    nextBacklog q a s ≤ q + a := by
  rw [nextBacklog_apply, max_le_iff]
  exact ⟨by linarith, by linarith⟩

lemma nextBacklog_eq_zero_iff (q a s : ℝ) :
    nextBacklog q a s = 0 ↔ q + a ≤ s := by
  rw [nextBacklog_apply, max_eq_left_iff, sub_nonpos]

lemma nextBacklog_eq_self_of_nonneg {q a s : ℝ} (h : 0 ≤ q + a - s) :
    nextBacklog q a s = q + a - s :=
  max_eq_right h

/-- Multi-slot queue backlog trajectory starting from initial backlog `q₀` under arrival stream
`a`, per-PRB rate stream `μ`, and PRB allocation stream `x`. -/
@[expose] def backlogTrajectory (q₀ : ℝ) (a μ x : ℕ → ℝ) : ℕ → ℝ
  | 0 => q₀
  | t + 1 => nextBacklog (backlogTrajectory q₀ a μ x t) (a t) (slotService (μ t) (x t))

@[simp, grind =]
lemma backlogTrajectory_zero (q₀ : ℝ) (a μ x : ℕ → ℝ) :
    backlogTrajectory q₀ a μ x 0 = q₀ := rfl

@[simp, grind =]
lemma backlogTrajectory_succ (q₀ : ℝ) (a μ x : ℕ → ℝ) (t : ℕ) :
    backlogTrajectory q₀ a μ x (t + 1) =
      nextBacklog (backlogTrajectory q₀ a μ x t) (a t) (slotService (μ t) (x t)) := rfl

lemma backlogTrajectory_nonneg {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (a μ x : ℕ → ℝ) (t : ℕ) :
    0 ≤ backlogTrajectory q₀ a μ x t := by
  induction t with
  | zero => exact hq₀
  | succ t _ => exact nextBacklog_nonneg _ _ _

lemma backlogTrajectory_sub_le_step (q₀ : ℝ) (a μ x : ℕ → ℝ) (t : ℕ) :
    a t - slotService (μ t) (x t) ≤
      backlogTrajectory q₀ a μ x (t + 1) - backlogTrajectory q₀ a μ x t := by
  have h := sub_le_nextBacklog (backlogTrajectory q₀ a μ x t) (a t) (slotService (μ t) (x t))
  linarith [backlogTrajectory_succ q₀ a μ x t]

/-- Multi-slot telescoping lower bound: net cumulative arrivals minus service over `T` slots
never exceeds the net change in queue backlog. -/
theorem sum_sub_le_backlogTrajectory_sub (q₀ : ℝ) (a μ x : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (a t - slotService (μ t) (x t)) ≤
      backlogTrajectory q₀ a μ x T - q₀ := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hstep := backlogTrajectory_sub_le_step q₀ a μ x T
    linarith

/-! ### Stochastic Compound-Poisson Arrivals and Discrete Queue Markov Kernel -/

/-- Compound-Poisson per-slot arrival law with Poisson arrival rate `r : ℝ≥0` and exponential
jump-size rate `γ : ℝ`: $\mathrm{CP}(r, \mathrm{Exp}(\gamma))$. -/
@[expose] noncomputable def compoundPoissonArrivalLaw (r : ℝ≥0) (γ : ℝ) : Measure ℝ :=
  TauCeti.Probability.compoundPoissonMeasure r (expMeasure γ)

lemma compoundPoissonArrivalLaw_def (r : ℝ≥0) (γ : ℝ) :
    compoundPoissonArrivalLaw r γ =
      TauCeti.Probability.compoundPoissonMeasure r (expMeasure γ) := rfl

/-- For $\gamma > 0$, the compound-Poisson arrival law is a probability measure. -/
theorem isProbabilityMeasure_compoundPoissonArrivalLaw (r : ℝ≥0) {γ : ℝ} (hγ : 0 < γ) :
    IsProbabilityMeasure (compoundPoissonArrivalLaw r γ) := by
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  exact TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure r (expMeasure γ)

/-- The identity arrival size is integrable under `compoundPoissonArrivalLaw r γ`
for $\gamma > 0$. -/
theorem integrable_id_compoundPoissonArrivalLaw (r : ℝ≥0) {γ : ℝ} (hγ : 0 < γ) :
    Integrable id (compoundPoissonArrivalLaw r γ) := by
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have h1 : Integrable (id : ℝ → ℝ) (expMeasure γ) := by
    convert TauCeti.Probability.integrable_pow_expMeasure hγ 1 using 1
    ext x; simp
  exact TauCeti.Probability.integrable_id_compoundPoissonMeasure h1 r

/-- Exact mean per-slot arrival rate $\mathbb{E}[a(t)] = r / \gamma$ under the compound-Poisson
arrival law $\mathrm{CP}(r, \mathrm{Exp}(\gamma))$. -/
theorem integral_compoundPoissonArrivalLaw (r : ℝ≥0) {γ : ℝ} (hγ : 0 < γ) :
    ∫ a, a ∂compoundPoissonArrivalLaw r γ = (r : ℝ) / γ := by
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have h1 : Integrable (id : ℝ → ℝ) (expMeasure γ) := by
    convert TauCeti.Probability.integrable_pow_expMeasure hγ 1 using 1
    ext x; simp
  rw [compoundPoissonArrivalLaw_def,
    TauCeti.Probability.integral_id_compoundPoissonMeasure r,
    TauCeti.Probability.integral_id_expMeasure hγ, smul_eq_mul, div_eq_mul_inv]

/-- Finite exponential moments of `compoundPoissonArrivalLaw r γ` for all $t < \gamma$. -/
theorem integrable_exp_mul_compoundPoissonArrivalLaw (r : ℝ≥0) {γ t : ℝ}
    (hγ : 0 < γ) (ht : t < γ) :
    Integrable (fun a ↦ Real.exp (t * a)) (compoundPoissonArrivalLaw r γ) := by
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have hexp : Integrable (fun a ↦ Real.exp (t * (AddMonoidHom.id ℝ) a)) (expMeasure γ) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hγ).mpr ht
  simpa [compoundPoissonArrivalLaw_def] using
    TauCeti.Probability.integrable_exp_mul_compoundPoissonMeasure
      (f := AddMonoidHom.id ℝ) r measurable_id hexp

lemma measurable_nextBacklog_uncurry (s : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ nextBacklog p.1 p.2 s :=
  (continuous_const.max ((continuous_fst.add continuous_snd).sub continuous_const)).measurable

/-- One-step Markov transition kernel for the discrete queue backlog recursion
$q(t+1) = \max(0, q(t) + a(t) - s)$ with service `s` and per-slot arrival law `arrLaw`. -/
@[expose] noncomputable def discreteQueueStepKernel (s : ℝ) (arrLaw : Measure ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ arrLaw).map (fun p : ℝ × ℝ ↦ nextBacklog p.1 p.2 s)

lemma discreteQueueStepKernel_def (s : ℝ) (arrLaw : Measure ℝ) :
    discreteQueueStepKernel s arrLaw =
      (Kernel.id ×ₖ Kernel.const ℝ arrLaw).map (fun p : ℝ × ℝ ↦ nextBacklog p.1 p.2 s) := rfl

/-- When `arrLaw` is a probability measure, `discreteQueueStepKernel s arrLaw` is a Markov
kernel. -/
instance isMarkovKernel_discreteQueueStepKernel (s : ℝ) (arrLaw : Measure ℝ)
    [IsProbabilityMeasure arrLaw] :
    IsMarkovKernel (discreteQueueStepKernel s arrLaw) := by
  rw [discreteQueueStepKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_nextBacklog_uncurry s)

/-- Pointwise evaluation of the discrete queue transition kernel as the pushforward of `arrLaw`
under $a \mapsto \max(0, q + a - s)$. -/
theorem discreteQueueStepKernel_apply (s : ℝ) (arrLaw : Measure ℝ) [SFinite arrLaw] (q : ℝ) :
    discreteQueueStepKernel s arrLaw q = arrLaw.map (fun a ↦ nextBacklog q a s) := by
  have hmeas : Measurable fun p : ℝ × ℝ ↦ nextBacklog p.1 p.2 s :=
    measurable_nextBacklog_uncurry s
  have hmeas_q : Measurable fun a : ℝ ↦ nextBacklog q a s :=
    hmeas.comp (measurable_const.prodMk measurable_id)
  rw [discreteQueueStepKernel_def, Kernel.map_apply _ hmeas]
  ext E hE
  rw [Measure.map_apply hmeas hE, Measure.map_apply hmeas_q hE,
    Kernel.id_prod_apply' _ q (hmeas hE), Kernel.const_apply]
  rfl

/-- The discrete queue transition kernel driven by `compoundPoissonArrivalLaw r γ` is a Markov
kernel for $\gamma > 0$. -/
theorem isMarkovKernel_discreteQueueStepKernel_compoundPoisson (s : ℝ) (r : ℝ≥0)
    {γ : ℝ} (hγ : 0 < γ) :
    IsMarkovKernel (discreteQueueStepKernel s (compoundPoissonArrivalLaw r γ)) := by
  have : IsProbabilityMeasure (compoundPoissonArrivalLaw r γ) :=
    isProbabilityMeasure_compoundPoissonArrivalLaw r hγ
  infer_instance

/-- Interference clique PRB feasibility predicate: all PRB fractions lie in `[0, 1]` and the
total PRB fraction within clique `C` is at most the clique budget `γ`. -/
@[expose] def IsCliqueFeasible {N : ℕ} (C : Finset (Fin N)) (γ : ℝ) (x : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i ∈ C, x i ≤ γ

lemma isCliqueFeasible_def {N : ℕ} (C : Finset (Fin N)) (γ : ℝ) (x : Fin N → ℝ) :
    IsCliqueFeasible C γ x = ((∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i ∈ C, x i ≤ γ) := rfl

@[simp, grind =]
lemma isCliqueFeasible_iff {N : ℕ} (C : Finset (Fin N)) (γ : ℝ) (x : Fin N → ℝ) :
    IsCliqueFeasible C γ x ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i ∈ C, x i ≤ γ := Iff.rfl

lemma IsCliqueFeasible.nonneg {N : ℕ} {C : Finset (Fin N)} {γ : ℝ} {x : Fin N → ℝ}
    (h : IsCliqueFeasible C γ x) (i : Fin N) : 0 ≤ x i :=
  (h.1 i).1

lemma IsCliqueFeasible.le_one {N : ℕ} {C : Finset (Fin N)} {γ : ℝ} {x : Fin N → ℝ}
    (h : IsCliqueFeasible C γ x) (i : Fin N) : x i ≤ 1 :=
  (h.1 i).2

lemma IsCliqueFeasible.sum_le {N : ℕ} {C : Finset (Fin N)} {γ : ℝ} {x : Fin N → ℝ}
    (h : IsCliqueFeasible C γ x) : ∑ i ∈ C, x i ≤ γ :=
  h.2

lemma sum_le_one_of_isCliqueFeasible {N : ℕ} {C : Finset (Fin N)} {γ : ℝ} {x : Fin N → ℝ}
    (h : IsCliqueFeasible C γ x) (hγ : γ ≤ 1) : ∑ i ∈ C, x i ≤ 1 :=
  h.2.trans hγ

/-! ### Queue-Scale Units and Operating-Point Mean Alignment -/

/-- Linear queue-scale conversion $q = \varsigma v$ with scale factor $\varsigma > 0$. -/
@[expose] def scaledBacklog (ς v : ℝ) : ℝ := ς * v

lemma scaledBacklog_def (ς v : ℝ) : scaledBacklog ς v = ς * v := rfl

@[simp, grind =]
lemma scaledBacklog_apply (ς v : ℝ) : scaledBacklog ς v = ς * v := rfl

lemma rectifiedBacklog_eq_scaledBacklog_of_nonneg (ς : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    rectifiedBacklog ς v = scaledBacklog ς v := by
  simp [rectifiedBacklog_apply, scaledBacklog_apply, max_eq_right hv]

/-- Centered service leak $-\chi (v - v_{\mathrm{ref}})$ around an operating reference point
$v_{\mathrm{ref}}$. -/
@[expose] def centeredLeak (χ v vRef : ℝ) : ℝ := -χ * (v - vRef)
lemma centeredLeak_def (χ v vRef : ℝ) : centeredLeak χ v vRef = -χ * (v - vRef) := rfl
@[simp, grind =] lemma centeredLeak_apply (χ v vRef : ℝ) :
    centeredLeak χ v vRef = -χ * (v - vRef) := rfl
lemma centeredLeak_self (χ vRef : ℝ) : centeredLeak χ vRef vRef = 0 := by simp [centeredLeak]

/-- Operating-point reference excitability $v_{\mathrm{ref}} = \bar{s} / (\varsigma \chi)$
matching mean service $\bar{s} = \mathbb{E}[\mu(t) x(t)]$. -/
@[expose] noncomputable def operatingRefV (ς χ meanService : ℝ) : ℝ := meanService / (ς * χ)
lemma operatingRefV_def (ς χ meanService : ℝ) :
    operatingRefV ς χ meanService = meanService / (ς * χ) := rfl
@[simp, grind =] lemma operatingRefV_apply (ς χ meanService : ℝ) :
    operatingRefV ς χ meanService = meanService / (ς * χ) := rfl

/-- Arrival shot-noise mean $\mathbb{E}[\eta(t)] = \varsigma^{-1} \lambda$ aligned with mean
slot arrival rate $\lambda$. -/
@[expose] noncomputable def arrivalNoiseMean (ς lam : ℝ) : ℝ := lam / ς
lemma arrivalNoiseMean_def (ς lam : ℝ) : arrivalNoiseMean ς lam = lam / ς := rfl
@[simp, grind =] lemma arrivalNoiseMean_apply (ς lam : ℝ) : arrivalNoiseMean ς lam = lam / ς := rfl

lemma mul_operatingRefV {ς χ meanService : ℝ} (hχ : χ ≠ 0) :
    χ * operatingRefV ς χ meanService = meanService / ς := by
  rw [operatingRefV_apply]
  have h : χ * (meanService / (ς * χ)) = (meanService * χ) / (ς * χ) := by ring
  rw [h, mul_div_mul_right _ _ hχ]

/-- Operating-point mean drift alignment: with $\mathbb{E}[\eta] = \varsigma^{-1} \lambda$ and
$\chi v_{\mathrm{ref}} = \varsigma^{-1} \bar{s}$, the net mean arrival-minus-reference-service
drift equals $\varsigma^{-1}(\lambda - \bar{s})$. -/
theorem mean_drift_alignment {ς χ lam meanService : ℝ} (hχ : χ ≠ 0) :
    arrivalNoiseMean ς lam - χ * operatingRefV ς χ meanService =
      (lam - meanService) / ς := by
  rw [arrivalNoiseMean_apply, mul_operatingRefV hχ, sub_div]

theorem centeredLeak_add_arrivalNoiseMean_at_zero {ς χ lam meanService : ℝ} (hχ : χ ≠ 0) :
    centeredLeak χ 0 (operatingRefV ς χ meanService) + arrivalNoiseMean ς lam =
      (lam + meanService) / ς := by
  have h1 : centeredLeak χ 0 (operatingRefV ς χ meanService) =
      χ * operatingRefV ς χ meanService := by simp [centeredLeak]
  rw [h1, mul_operatingRefV hχ, arrivalNoiseMean_apply, ← add_div]; ring

/-- Local linearization invariance under operating-point centering:
$\partial [-\chi(v - v_{\mathrm{ref}})] / \partial v = -\chi$. -/
theorem hasDerivAt_centeredLeak (χ v vRef : ℝ) :
    HasDerivAt (fun w ↦ centeredLeak χ w vRef) (-χ) v := by
  have h1 : HasDerivAt (fun w : ℝ ↦ w - vRef) 1 v := (hasDerivAt_id v).sub_const vRef
  simpa [centeredLeak] using h1.const_mul (-χ)

theorem deriv_centeredLeak (χ v vRef : ℝ) :
    deriv (fun w ↦ centeredLeak χ w vRef) v = -χ :=
  (hasDerivAt_centeredLeak χ v vRef).deriv

/-! ## Section III-A: NOS State Evolution and Lipschitz Bounds -/

private lemma one_add_mul_sq_pos {κ : ℝ} (hκ : 0 < κ) (v : ℝ) : 0 < 1 + κ * v ^ 2 := by positivity
private lemma one_add_mul_sq_ne_zero {κ : ℝ} (hκ : 0 < κ) (v : ℝ) : 1 + κ * v ^ 2 ≠ 0 :=
  (one_add_mul_sq_pos hκ v).ne'

lemma fSat_zero (α κ : ℝ) : fSat α κ 0 = 0 := by simp [fSat_apply]
lemma fSat_neg (α κ v : ℝ) : fSat α κ (-v) = fSat α κ v := by simp [fSat_apply]
lemma fSat_nonneg {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ) (v : ℝ) : 0 ≤ fSat α κ v := by
  rw [fSat_apply]; positivity
lemma fSat_lt_div {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (v : ℝ) : fSat α κ v < α / κ := by
  have hden : 0 < 1 + κ * v ^ 2 := one_add_mul_sq_pos hκ v
  rw [fSat_apply, div_lt_div_iff₀ hden hκ]; nlinarith
lemma fSatDeriv_zero (α κ : ℝ) : fSatDeriv α κ 0 = 0 := by simp [fSatDeriv_apply]
lemma fSatDeriv_neg (α κ v : ℝ) : fSatDeriv α κ (-v) = -fSatDeriv α κ v := by
  simp [fSatDeriv_apply]; ring

/-- The saturating nonlinearity `fSat α κ` is differentiable everywhere for $\kappa > 0$ with
derivative `fSatDeriv α κ v`. -/
theorem hasDerivAt_fSat {κ : ℝ} (hκ : 0 < κ) (α v : ℝ) :
    HasDerivAt (fSat α κ) (fSatDeriv α κ v) v := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * v) v := by simpa using (hasDerivAt_pow 2 v)
  have hnum : HasDerivAt (fun x : ℝ ↦ α * x ^ 2) (α * (2 * v)) v := hsq.const_mul α
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + κ * x ^ 2) (κ * (2 * v)) v := by
    simpa using (hsq.const_mul κ).const_add 1
  have hdiv : HasDerivAt (fSat α κ)
      ((α * (2 * v) * (1 + κ * v ^ 2) - α * v ^ 2 * (κ * (2 * v))) /
        (1 + κ * v ^ 2) ^ 2) v :=
    hnum.div hden (one_add_mul_sq_ne_zero hκ v)
  have heq :
      (α * (2 * v) * (1 + κ * v ^ 2) - α * v ^ 2 * (κ * (2 * v))) /
        (1 + κ * v ^ 2) ^ 2 = fSatDeriv α κ v := by
    rw [fSatDeriv_apply]; ring
  rwa [heq] at hdiv

theorem deriv_fSat {κ : ℝ} (hκ : 0 < κ) (α v : ℝ) :
    deriv (fSat α κ) v = fSatDeriv α κ v :=
  (hasDerivAt_fSat hκ α v).deriv

/-- Shot-noise arrival drive $\eta_i(t) = \sum_n A_{i,n} e^{-(t - t_{i,n})/\tau_s}
\mathbf{1}_{\{t \ge t_{i,n}\}}$. -/
@[expose] noncomputable def shotNoiseDrive {K : ℕ} (τs : ℝ) (amp arrivalTime : Fin K →
  ℝ) (t : ℝ) : ℝ :=
  ∑ n : Fin K,
    if arrivalTime n ≤ t then amp n * Real.exp (-(t - arrivalTime n) / τs) else 0

lemma shotNoiseDrive_def {K : ℕ} (τs : ℝ) (amp arrivalTime : Fin K → ℝ) (t : ℝ) :
    shotNoiseDrive τs amp arrivalTime t =
      ∑ n : Fin K,
        if arrivalTime n ≤ t then amp n * Real.exp (-(t - arrivalTime n) / τs) else 0 := rfl

lemma shotNoiseDrive_nonneg {K : ℕ} (τs : ℝ) {amp : Fin K → ℝ}
    (hamp : ∀ n, 0 ≤ amp n) (arrivalTime : Fin K → ℝ) (t : ℝ) :
    0 ≤ shotNoiseDrive τs amp arrivalTime t := by
  apply Finset.sum_nonneg
  intro n _
  split_ifs
  · exact mul_nonneg (hamp n) (Real.exp_pos _).le
  · exact le_rfl

lemma shotNoiseDrive_le_sum_amp {K : ℕ} {τs : ℝ} (hτ : 0 < τs) {amp : Fin K → ℝ}
    (hamp : ∀ n, 0 ≤ amp n) (arrivalTime : Fin K → ℝ) (t : ℝ) :
    shotNoiseDrive τs amp arrivalTime t ≤ ∑ n : Fin K, amp n := by
  apply Finset.sum_le_sum
  intro n _
  split_ifs with ht
  · have hexp : Real.exp (-(t - arrivalTime n) / τs) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      apply div_nonpos_of_nonpos_of_nonneg _ hτ.le
      linarith
    exact mul_le_of_le_one_right (hamp n) hexp
  · exact hamp n

/-- Causal exponential shot-noise kernel
$h_{\tau_s}((t_0, a), t) = a e^{-(t - t_0)/\tau_s} \mathbf{1}_{\{t_0 \le t\}}$ on marked
arrival points $(t_0, a) \in \mathbb{R} \times \mathbb{R}$. -/
@[expose] noncomputable def shotNoiseKernel (τs : ℝ) (x : ℝ × ℝ) (t : ℝ) : ℝ :=
  if x.1 ≤ t then x.2 * Real.exp (-(t - x.1) / τs) else 0

lemma shotNoiseKernel_def (τs : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    shotNoiseKernel τs x t =
      if x.1 ≤ t then x.2 * Real.exp (-(t - x.1) / τs) else 0 := rfl

@[simp, grind =]
lemma shotNoiseKernel_apply (τs : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    shotNoiseKernel τs x t =
      if x.1 ≤ t then x.2 * Real.exp (-(t - x.1) / τs) else 0 := rfl

lemma measurable_shotNoiseKernel (τs t : ℝ) :
    Measurable fun x : ℝ × ℝ ↦ shotNoiseKernel τs x t := by
  have hset : MeasurableSet {x : ℝ × ℝ | x.1 ≤ t} :=
    measurableSet_le measurable_fst measurable_const
  have hcont : Measurable fun x : ℝ × ℝ ↦ x.2 * Real.exp (-(t - x.1) / τs) :=
    measurable_snd.mul
      (Real.continuous_exp.measurable.comp
        (((measurable_const.sub measurable_fst).neg).div_const τs))
  exact Measurable.ite hset hcont measurable_const

/-- Poisson random measure shot-noise arrival drive
$\eta(t) = \int_{\mathbb{R} \times \mathbb{R}} a e^{-(t - s)/\tau_s} \mathbf{1}_{\{s \le t\}}
\, N(\mathrm{d}s, \mathrm{d}a)$. -/
@[expose] noncomputable def poissonShotNoiseDrive {Ω : Type*} (N : Ω → Measure (ℝ × ℝ))
    (τs : ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  ∫ x, shotNoiseKernel τs x t ∂N ω

lemma poissonShotNoiseDrive_def {Ω : Type*} (N : Ω → Measure (ℝ × ℝ))
    (τs : ℝ) (ω : Ω) (t : ℝ) :
    poissonShotNoiseDrive N τs ω t = ∫ x, shotNoiseKernel τs x t ∂N ω := rfl

/-- On any finite atomic point measure $\sum_{n} \delta_{(t_n, A_n)}$, the Poisson random
measure shot-noise drive agrees identically with the finite-sum formula `shotNoiseDrive`. -/
theorem poissonShotNoiseDrive_eq_shotNoiseDrive {Ω : Type*} {K : ℕ}
    (τs : ℝ) (amp arrivalTime : Fin K → ℝ) (ω : Ω) (t : ℝ) :
    poissonShotNoiseDrive
        (fun _ : Ω ↦ ∑ n : Fin K, Measure.dirac (arrivalTime n, amp n)) τs ω t =
      shotNoiseDrive τs amp arrivalTime t := by
  have hsm : StronglyMeasurable fun x : ℝ × ℝ ↦ shotNoiseKernel τs x t :=
    (measurable_shotNoiseKernel τs t).stronglyMeasurable
  rw [poissonShotNoiseDrive_def, shotNoiseDrive_def]
  suffices ∀ s : Finset (Fin K),
      ∫ x, shotNoiseKernel τs x t ∂(∑ n ∈ s, Measure.dirac (arrivalTime n, amp n)) =
        ∑ n ∈ s, if arrivalTime n ≤ t then
          amp n * Real.exp (-(t - arrivalTime n) / τs) else 0 from this Finset.univ
  intro s
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  have hint_a : Integrable (fun x : ℝ × ℝ ↦ shotNoiseKernel τs x t)
      (Measure.dirac (arrivalTime a, amp a)) := integrable_dirac (by simp)
  have hint_s : Integrable (fun x : ℝ × ℝ ↦ shotNoiseKernel τs x t)
      (∑ n ∈ s, Measure.dirac (arrivalTime n, amp n)) := by
    refine Finset.induction_on s (by simp) ?_
    intro b s' hb ih'
    rw [Finset.sum_insert hb]
    exact (integrable_dirac (by simp)).add_measure ih'
  rw [Finset.sum_insert ha, Finset.sum_insert ha,
    MeasureTheory.integral_add_measure hint_a hint_s, ih,
    MeasureTheory.integral_dirac' _ _ hsm, shotNoiseKernel_apply]

private lemma poisson_lintegral_natCast (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r = r := by
  have hhas := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 1
  simp only [Nat.descFactorial_one, pow_one] at hhas
  have hlint := TauCeti.Probability.lintegral_ofReal_poissonMeasure
    (fun k ↦ Nat.cast_nonneg k) r hhas
  simp_rw [ENNReal.ofReal_natCast] at hlint
  rwa [ENNReal.ofReal_coe_nnreal] at hlint

private lemma isPoissonRandomMeasure_bind_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) :
    P.bind N = Λ := by
  let := h.isProbabilityMeasure
  ext A hA
  rw [Measure.bind_apply hA h.measurable.aemeasurable]
  by_cases hfin : Λ A < ∞
  · have hcomp := (h.hasLaw hA hfin).lintegral_comp (f := fun y : ℝ≥0∞ ↦ y)
      measurable_id.aemeasurable
    have hmap : ∫⁻ y, y ∂((poissonMeasure (Λ A).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) =
        ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure (Λ A).toNNReal :=
      lintegral_map measurable_id Measurable.of_discrete
    rw [hcomp, hmap, poisson_lintegral_natCast, ENNReal.coe_toNNReal hfin.ne]
  · have hΛ : Λ A = ∞ := top_unique (not_lt.mp hfin)
    rw [hΛ, lintegral_congr_ae (h.ae_eq_top hA hΛ)]
    simp

private lemma isPoissonRandomMeasure_lintegral_lintegral_eq {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P = ∫⁻ x, f x ∂Λ := by
  have hbind := isPoissonRandomMeasure_bind_eq h
  rw [← Measure.lintegral_bind h.measurable.aemeasurable (hbind ▸ hf.aemeasurable), hbind]

private lemma isPoissonRandomMeasure_ae_integrable {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g)
    (hint : Integrable g Λ) : ∀ᵐ ω ∂P, Integrable g (N ω) := by
  have hmeas : Measurable fun ω ↦ ∫⁻ x, ‖g x‖ₑ ∂N ω :=
    (Measure.measurable_lintegral hg.eNorm).comp h.measurable
  have hlt : ∫⁻ ω, (∫⁻ x, ‖g x‖ₑ ∂N ω) ∂P < ∞ := by
    rw [isPoissonRandomMeasure_lintegral_lintegral_eq h hg.eNorm]; exact hint.2
  filter_upwards [MeasureTheory.ae_lt_top hmeas hlt.ne] with ω hω
  exact ⟨hg.aestronglyMeasurable, hω⟩

private lemma isPoissonRandomMeasure_integrable_and_integral_nonneg {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {u : X → ℝ} (hu : Measurable u)
    (hu0 : ∀ x, 0 ≤ u x) (huint : Integrable u Λ) :
    Integrable (fun ω ↦ ∫ x, u x ∂N ω) P ∧ ∫ ω, (∫ x, u x ∂N ω) ∂P = ∫ x, u x ∂Λ := by
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (u x) ∂N ω
  have hF_meas : Measurable F :=
    (Measure.measurable_lintegral hu.ennreal_ofReal).comp h.measurable
  have heq_u : ∀ x, ENNReal.ofReal (u x) = ‖u x‖ₑ := fun x ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (hu0 x)]
  have hF_lt : ∫⁻ ω, F ω ∂P < ∞ := by
    dsimp [F]; rw [isPoissonRandomMeasure_lintegral_lintegral_eq h hu.ennreal_ofReal]
    simpa only [heq_u] using (show ∫⁻ x, ‖u x‖ₑ ∂Λ < ∞ from huint.2)
  have hpoint (ω : Ω) : ∫ x, u x ∂N ω = (F ω).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hu0) hu.aestronglyMeasurable
  simp_rw [hpoint]
  refine ⟨integrable_toReal_of_lintegral_ne_top hF_meas.aemeasurable hF_lt.ne, ?_⟩
  rw [integral_toReal hF_meas.aemeasurable (MeasureTheory.ae_lt_top hF_meas hF_lt.ne)]
  dsimp [F]
  rw [isPoissonRandomMeasure_lintegral_lintegral_eq h hu.ennreal_ofReal,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hu0)
      hu.aestronglyMeasurable]

private lemma isPoissonRandomMeasure_integral_integral_eq {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g)
    (hint : Integrable g Λ) :
    ∫ ω, (∫ x, g x ∂N ω) ∂P = ∫ x, g x ∂Λ := by
  let uPos : X → ℝ := fun x ↦ max (g x) 0
  let uNeg : X → ℝ := fun x ↦ max (-g x) 0
  have huPos : Measurable uPos := hg.max measurable_const
  have huNeg : Measurable uNeg := hg.neg.max measurable_const
  have h1 := isPoissonRandomMeasure_integrable_and_integral_nonneg h huPos
    (fun _ ↦ le_max_right _ _) hint.pos_part
  have h2 := isPoissonRandomMeasure_integrable_and_integral_nonneg h huNeg
    (fun _ ↦ le_max_right _ _) hint.neg_part
  have hae : (fun ω ↦ ∫ x, g x ∂N ω) =ᵐ[P] fun ω ↦ (∫ x, uPos x ∂N ω) - ∫ x, uNeg x ∂N ω := by
    filter_upwards [isPoissonRandomMeasure_ae_integrable h huPos hint.pos_part,
      isPoissonRandomMeasure_ae_integrable h huNeg hint.neg_part] with ω hω1 hω2
    rw [← integral_sub hω1 hω2]
    congr 1 with x
    exact (max_zero_sub_max_neg_zero_eq_self (g x)).symm
  rw [integral_congr_ae hae, integral_sub h1.1 h2.1, h1.2, h2.2,
    ← integral_sub hint.pos_part hint.neg_part]
  congr 1 with x
  exact max_zero_sub_max_neg_zero_eq_self (g x)

/-- General Campbell expectation formula for the Poisson random measure shot-noise drive. -/
theorem integral_poissonShotNoiseDrive_eq_intensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {τs t : ℝ}
    (hint : Integrable (fun x : ℝ × ℝ ↦ shotNoiseKernel τs x t) Λ) :
    ∫ ω, poissonShotNoiseDrive N τs ω t ∂P = ∫ x, shotNoiseKernel τs x t ∂Λ :=
  isPoissonRandomMeasure_integral_integral_eq hN (measurable_shotNoiseKernel τs t) hint

private lemma integrable_causalExp_restrict_Ici (τs t : ℝ) :
    Integrable (fun s : ℝ ↦ if s ≤ t then Real.exp (-(t - s) / τs) else 0)
      (volume.restrict (Set.Ici (0 : ℝ))) := by
  have hcont : Continuous fun s : ℝ ↦ Real.exp (-(t - s) / τs) :=
    Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const τs)
  have hint_Icc : IntegrableOn (fun s : ℝ ↦ Real.exp (-(t - s) / τs)) (Set.Icc 0 t) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hind : Integrable (Set.indicator (Set.Iic t) (fun s : ℝ ↦ Real.exp (-(t - s) / τs)))
      (volume.restrict (Set.Ici (0 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict
      measurableSet_Iic, Set.inter_comm, Set.Ici_inter_Iic]
    exact hint_Icc
  convert hind using 1
  ext s
  by_cases hs : s ≤ t <;> simp [Set.indicator, hs]

private lemma integral_causalExp_restrict_Ici {τs t : ℝ} (hτ : 0 < τs) (ht : 0 ≤ t) :
    ∫ s in Set.Ici (0 : ℝ), (if s ≤ t then Real.exp (-(t - s) / τs) else 0) =
      τs * (1 - Real.exp (-t / τs)) := by
  have h_eq : ∫ s in Set.Ici (0 : ℝ), (if s ≤ t then Real.exp (-(t - s) / τs) else 0) =
      ∫ s in Set.Icc (0 : ℝ) t, Real.exp (-(t - s) / τs) := by
    have h1 : (fun s : ℝ ↦ if s ≤ t then Real.exp (-(t - s) / τs) else 0) =
        Set.indicator (Set.Iic t) (fun s : ℝ ↦ Real.exp (-(t - s) / τs)) := by
      ext s; by_cases hs : s ≤ t <;> simp [Set.indicator, hs]
    rw [h1, setIntegral_indicator measurableSet_Iic, Set.Ici_inter_Iic]
  rw [h_eq, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ τs * Real.exp (-(t - u) / τs))
        (Real.exp (-(t - s) / τs)) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ -(t - u) / τs) (1 / τs) s := by
      have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := (hasDerivAt_id s).const_sub t
      simpa using (hsub.neg).div_const τs
    have h2 := (h1.exp).const_mul τs
    have hmul : τs * (Real.exp (-(t - s) / τs) * (1 / τs)) = Real.exp (-(t - s) / τs) := by
      field_simp [hτ.ne']
    rwa [hmul] at h2
  have hcont : Continuous fun s : ℝ ↦ Real.exp (-(t - s) / τs) :=
    Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const τs)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, sub_zero]
  ring

/-- Exact Campbell mean of the Poisson random measure shot-noise drive with homogeneous arrival
rate `r : ℝ≥0` on $[0, \infty)$ and mark amplitude distribution `jumpLaw`:
$\mathbb{E}[\eta(t)] = r \, \mathbb{E}[A] \, \tau_s (1 - e^{-t/\tau_s})$. -/
theorem integral_poissonShotNoiseDrive_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {r : ℝ≥0} {jumpLaw : Measure ℝ}
    [SFinite jumpLaw]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      (((r : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ))).prod jumpLaw))
    (hJump : Integrable id jumpLaw) {τs t : ℝ} (hτ : 0 < τs) (ht : 0 ≤ t) :
    ∫ ω, poissonShotNoiseDrive N τs ω t ∂P =
      (r : ℝ) * (∫ a, a ∂jumpLaw) * τs * (1 - Real.exp (-t / τs)) := by
  set g : ℝ → ℝ := fun s ↦ if s ≤ t then Real.exp (-(t - s) / τs) else 0
  have hfact : (fun x : ℝ × ℝ ↦ shotNoiseKernel τs x t) = fun x : ℝ × ℝ ↦ g x.1 * id x.2 := by
    ext ⟨s, a⟩
    dsimp [g, shotNoiseKernel]
    split_ifs <;> ring
  have hg_int : Integrable g ((r : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ))) :=
    (integrable_causalExp_restrict_Ici τs t).smul_measure ENNReal.coe_ne_top
  have hint : Integrable (fun x : ℝ × ℝ ↦ shotNoiseKernel τs x t)
      (((r : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ))).prod jumpLaw) := by
    rw [hfact]
    exact hg_int.mul_prod hJump
  rw [integral_poissonShotNoiseDrive_eq_intensity hN hint, hfact,
    MeasureTheory.integral_prod_mul g id, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
    integral_causalExp_restrict_Ici hτ ht]
  simp only [id_eq]
  ring

/-- Steady-state limit of the Poisson shot-noise mean drive:
$\lim_{t \to \infty} \mathbb{E}[\eta(t)] = r \, \mathbb{E}[A] \, \tau_s$. -/
theorem tendsto_integral_poissonShotNoiseDrive {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {r : ℝ≥0} {jumpLaw : Measure ℝ}
    [SFinite jumpLaw]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      (((r : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ))).prod jumpLaw))
    (hJump : Integrable id jumpLaw) {τs : ℝ} (hτ : 0 < τs) :
    Filter.Tendsto (fun t ↦ ∫ ω, poissonShotNoiseDrive N τs ω t ∂P) Filter.atTop
      (𝓝 ((r : ℝ) * (∫ a, a ∂jumpLaw) * τs)) := by
  have hev : (fun t ↦ ∫ ω, poissonShotNoiseDrive N τs ω t ∂P) =ᶠ[Filter.atTop]
      fun t ↦ (r : ℝ) * (∫ a, a ∂jumpLaw) * τs * (1 - Real.exp (-t / τs)) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact integral_poissonShotNoiseDrive_eq hN hJump hτ ht
  rw [Filter.tendsto_congr' hev]
  have hdiv : Filter.Tendsto (fun t : ℝ ↦ -t / τs) Filter.atTop Filter.atBot := by
    have hneg : Filter.Tendsto (fun t : ℝ ↦ -t) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot
    simpa [div_eq_mul_inv] using hneg.atBot_mul_const (inv_pos.mpr hτ)
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t / τs)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hdiv
  have h1 : Filter.Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t / τs)) Filter.atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  simpa using h1.const_mul ((r : ℝ) * (∫ a, a ∂jumpLaw) * τs)

/-- Continuous-time NOS excitability drift $dv_i/dt$ combining bounded saturation, linear growth,
short-term recovery credit, centered service leak, delayed neighbor spikes, and shot-noise drive. -/
@[expose] noncomputable def nosExcitabilityDrift {N : ℕ} (α κ β χ vRef g : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (v u sDelayed η : Fin N → ℝ) (i : Fin N) : ℝ :=
  fSat α κ (v i) + β * v i - u i - χ * (v i - vRef) +
    g * ∑ j : Fin N, W i j * sDelayed j + η i

lemma nosExcitabilityDrift_def {N : ℕ} (α κ β χ vRef g : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (v u sDelayed η : Fin N → ℝ) (i : Fin N) :
    nosExcitabilityDrift α κ β χ vRef g W v u sDelayed η i =
      fSat α κ (v i) + β * v i - u i - χ * (v i - vRef) +
        g * ∑ j : Fin N, W i j * sDelayed j + η i := rfl

/-- Operating-point mean drift alignment for the NOS excitability equation: when the non-leak
internal residual has zero mean, the centered service leak offset satisfies
$\mathbb{E}[v_i - v_{\mathrm{ref}}] = v_{\mathrm{ref}}^{\mathrm{op}} = \bar{s} / (\varsigma \chi)$,
and $\mathbb{E}[\eta_i] = \lambda / \varsigma$, the mean excitability drift equals
$\varsigma^{-1}(\lambda - \bar{s})$. -/
theorem integral_nosExcitabilityDrift_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {α κ β χ vRef g ς lam meanService : ℝ} (hχ : χ ≠ 0)
    (W : Matrix (Fin N) (Fin N) ℝ) (v u sDelayed η : Ω → Fin N → ℝ) (i : Fin N)
    (hRes_int : Integrable (fun ω ↦
      fSat α κ (v ω i) + β * v ω i - u ω i + g * ∑ j : Fin N, W i j * sDelayed ω j) μ)
    (hv_int : Integrable (fun ω ↦ v ω i) μ)
    (hη_int : Integrable (fun ω ↦ η ω i) μ)
    (hRes_zero : ∫ ω, (fSat α κ (v ω i) + β * v ω i - u ω i +
      g * ∑ j : Fin N, W i j * sDelayed ω j) ∂μ = 0)
    (hLeak : ∫ ω, (v ω i - vRef) ∂μ = operatingRefV ς χ meanService)
    (hη_mean : ∫ ω, η ω i ∂μ = arrivalNoiseMean ς lam) :
    ∫ ω, nosExcitabilityDrift α κ β χ vRef g W (v ω) (u ω) (sDelayed ω) (η ω) i ∂μ =
      (lam - meanService) / ς := by
  set res : Ω → ℝ := fun ω ↦
    fSat α κ (v ω i) + β * v ω i - u ω i + g * ∑ j : Fin N, W i j * sDelayed ω j
  set leak : Ω → ℝ := fun ω ↦ -χ * (v ω i - vRef)
  have hleak_int : Integrable leak μ := (hv_int.sub (integrable_const vRef)).const_mul (-χ)
  have h12 : Integrable (fun ω ↦ res ω + leak ω) μ := hRes_int.add hleak_int
  have hsplit : (fun ω ↦ nosExcitabilityDrift α κ β χ vRef g W (v ω) (u ω)
      (sDelayed ω) (η ω) i) = fun ω ↦ (res ω + leak ω) + η ω i := by
    ext ω; simp only [nosExcitabilityDrift, res, leak]; ring
  rw [hsplit, integral_add h12 hη_int, integral_add hRes_int hleak_int,
    hRes_zero, zero_add]
  have hleak_eq : ∫ ω, leak ω ∂μ = -(χ * operatingRefV ς χ meanService) := by
    dsimp only [leak]
    rw [integral_const_mul, hLeak, neg_mul]
  rw [hleak_eq, hη_mean, ← sub_eq_neg_add, mean_drift_alignment hχ]

/-- Centered operating-point mean alignment with reference offset
$v_{\mathrm{ref}} = -\bar{s} / (\varsigma \chi)$: if the full unshifted drift residual
$f_{\mathrm{sat}}(v_i) + \beta v_i - u_i - \chi v_i + g \sum_j W_{ij} s_j$ has zero mean and
$\mathbb{E}[\eta_i] = \lambda / \varsigma$, then the mean excitability drift equals
$(\lambda - \bar{s}) / \varsigma$. -/
theorem integral_nosExcitabilityDrift_eq_of_neg_operatingRefV {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {α κ β χ g ς lam meanService : ℝ} (hχ : χ ≠ 0)
    (W : Matrix (Fin N) (Fin N) ℝ) (v u sDelayed η : Ω → Fin N → ℝ) (i : Fin N)
    (hRes_int : Integrable (fun ω ↦
      fSat α κ (v ω i) + β * v ω i - u ω i - χ * v ω i +
        g * ∑ j : Fin N, W i j * sDelayed ω j) μ)
    (hη_int : Integrable (fun ω ↦ η ω i) μ)
    (hRes_zero : ∫ ω, (fSat α κ (v ω i) + β * v ω i - u ω i - χ * v ω i +
      g * ∑ j : Fin N, W i j * sDelayed ω j) ∂μ = 0)
    (hη_mean : ∫ ω, η ω i ∂μ = arrivalNoiseMean ς lam) :
    ∫ ω, nosExcitabilityDrift α κ β χ (-operatingRefV ς χ meanService) g W
        (v ω) (u ω) (sDelayed ω) (η ω) i ∂μ =
      (lam - meanService) / ς := by
  set res : Ω → ℝ := fun ω ↦
    fSat α κ (v ω i) + β * v ω i - u ω i - χ * v ω i +
      g * ∑ j : Fin N, W i j * sDelayed ω j
  set c : ℝ := -χ * operatingRefV ς χ meanService
  have h12 : Integrable (fun ω ↦ res ω + c) μ := hRes_int.add (integrable_const c)
  have hsplit : (fun ω ↦ nosExcitabilityDrift α κ β χ (-operatingRefV ς χ meanService) g W
      (v ω) (u ω) (sDelayed ω) (η ω) i) = fun ω ↦ (res ω + c) + η ω i := by
    ext ω; simp only [nosExcitabilityDrift, res, c]; ring
  rw [hsplit, integral_add h12 hη_int, integral_add hRes_int (integrable_const c),
    hRes_zero, zero_add, integral_const, probReal_univ, one_smul, hη_mean]
  dsimp only [c]
  rw [neg_mul, ← sub_eq_neg_add, mean_drift_alignment hχ]

/-- Continuous-time NOS recovery drift $du_i/dt = a (b v_i - u_i)$. -/
@[expose] def nosRecoveryDrift (a b v u : ℝ) : ℝ := a * (b * v - u)

lemma nosRecoveryDrift_def (a b v u : ℝ) : nosRecoveryDrift a b v u = a * (b * v - u) := rfl

@[simp, grind =]
lemma nosRecoveryDrift_apply (a b v u : ℝ) : nosRecoveryDrift a b v u = a * (b * v - u) := rfl

lemma nosRecoveryDrift_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (b vStar uStar : ℝ) :
    nosRecoveryDrift a b vStar uStar = 0 ↔ uStar = b * vStar := by
  rw [nosRecoveryDrift_apply, mul_eq_zero, or_iff_right ha, sub_eq_zero, eq_comm]

/-! ### Exact Lipschitz Constant of the Saturating Nonlinearity and 2D Drift -/

lemma lSat_nonneg {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ) : 0 ≤ lSat α κ := by
  rw [lSat_apply]
  positivity

private lemma sixteen_mul_le_three_sqrt_three_sq {x : ℝ} (hx : 0 ≤ x) :
    16 * x ≤ 3 * Real.sqrt 3 * (1 + x ^ 2) ^ 2 := by
  set r := Real.sqrt 3
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h_ident :
      (r * x - 1) ^ 2 * (r * x ^ 2 + 2 * x + 3 * r) =
        3 * r * (1 + x ^ 2) ^ 2 - 16 * x := by
    calc
      (r * x - 1) ^ 2 * (r * x ^ 2 + 2 * x + 3 * r)
        = r ^ 2 * (r * x ^ 4 + 3 * r * x ^ 2 - 6 * x) +
            (-3 * r * x ^ 2 + 2 * x + 3 * r) := by ring
      _ = 3 * (r * x ^ 4 + 3 * r * x ^ 2 - 6 * x) +
            (-3 * r * x ^ 2 + 2 * x + 3 * r) := by rw [hr_sq]
      _ = 3 * r * (1 + x ^ 2) ^ 2 - 16 * x := by ring
  have h_nonneg : 0 ≤ (r * x - 1) ^ 2 * (r * x ^ 2 + 2 * x + 3 * r) := by
    positivity
  linarith

/-- For all $v \in \mathbb{R}$, $|f'_{\mathrm{sat}}(v)| \le L_{\mathrm{sat}}$. -/
theorem abs_fSatDeriv_le_lSat {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ) (v : ℝ) :
    |fSatDeriv α κ v| ≤ lSat α κ := by
  set s := Real.sqrt κ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hκ
  have hs_sq : s ^ 2 = κ := Real.sq_sqrt hκ.le
  set x := s * |v|
  have hx_nonneg : 0 ≤ x := mul_nonneg hs_pos.le (abs_nonneg v)
  have hx_sq : x ^ 2 = κ * v ^ 2 := by
    calc
      x ^ 2 = s ^ 2 * |v| ^ 2 := by ring
      _ = κ * v ^ 2 := by rw [hs_sq, sq_abs]
  have hden_pos : 0 < (1 + κ * v ^ 2) ^ 2 := sq_pos_of_pos (one_add_mul_sq_pos hκ v)
  have habs : |fSatDeriv α κ v| = (2 * α * |v|) / (1 + x ^ 2) ^ 2 := by
    rw [fSatDeriv_apply, abs_div, abs_mul, abs_mul, Nat.abs_ofNat, abs_of_nonneg hα,
      abs_of_pos hden_pos, hx_sq]
  rw [habs, lSat_apply, div_mul_div_comm]
  have hpoly := sixteen_mul_le_three_sqrt_three_sq hx_nonneg
  have hden_x : 0 < (1 + x ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden_x (by positivity)]
  have h_mul : 2 * α * |v| * (8 * s) = α * (16 * x) := by
    dsimp [x]
    ring
  rw [h_mul]
  have h_rhs : 3 * Real.sqrt 3 * α * (1 + x ^ 2) ^ 2 =
      α * (3 * Real.sqrt 3 * (1 + x ^ 2) ^ 2) := by ring
  rw [h_rhs]
  exact mul_le_mul_of_nonneg_left hpoly hα

/-- Critical point $v_{\mathrm{crit}} = 1 / \sqrt{3\kappa}$ where $f'_{\mathrm{sat}}$ attains
$L_{\mathrm{sat}}$. -/
theorem fSatDeriv_at_critical (α : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    fSatDeriv α κ (1 / Real.sqrt (3 * κ)) = lSat α κ := by
  have h3κ : 0 < 3 * κ := by positivity
  have hsqrt_mul : Real.sqrt (3 * κ) = Real.sqrt 3 * Real.sqrt κ :=
    Real.sqrt_mul (by norm_num) κ
  have hsq : (1 / Real.sqrt (3 * κ)) ^ 2 = 1 / (3 * κ) := by
    rw [div_pow, one_pow, Real.sq_sqrt h3κ.le]
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have h3_ne : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [fSatDeriv_apply, hsq]
  have hden : 1 + κ * (1 / (3 * κ)) = 4 / 3 := by
    field_simp
    ring
  rw [hden, hsqrt_mul, lSat_apply]
  field_simp
  rw [h3_sq]
  ring

theorem abs_fSatDeriv_at_critical {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ) :
    |fSatDeriv α κ (1 / Real.sqrt (3 * κ))| = lSat α κ := by
  rw [fSatDeriv_at_critical α hκ, abs_of_nonneg (lSat_nonneg hα hκ)]

/-- Exact supremum formula $\sup_{v \in \mathbb{R}} |f'_{\mathrm{sat}}(v)| = L_{\mathrm{sat}}$. -/
theorem sSup_abs_fSatDeriv_eq_lSat {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ) :
    sSup (Set.range fun v : ℝ ↦ |fSatDeriv α κ v|) = lSat α κ := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨v, rfl⟩
    exact abs_fSatDeriv_le_lSat hα hκ v
  · have hmem : lSat α κ ∈ Set.range (fun v : ℝ ↦ |fSatDeriv α κ v|) :=
      ⟨1 / Real.sqrt (3 * κ), abs_fSatDeriv_at_critical hα hκ⟩
    apply le_csSup _ hmem
    refine ⟨lSat α κ, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact abs_fSatDeriv_le_lSat hα hκ v

/-- Global Lipschitz bound for `fSat`:
$|f_{\mathrm{sat}}(v_1) - f_{\mathrm{sat}}(v_2)| \le L_{\mathrm{sat}} |v_1 - v_2|$. -/
theorem abs_fSat_sub_le_lSat {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ) (v₁ v₂ : ℝ) :
    |fSat α κ v₁ - fSat α κ v₂| ≤ lSat α κ * |v₁ - v₂| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fSat α κ) (f' := fSatDeriv α κ) (s := Set.univ) (C := lSat α κ)
    (fun x _ ↦ (hasDerivAt_fSat hκ α x).hasDerivWithinAt)
    (fun x _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_fSatDeriv_le_lSat hα hκ x)
    convex_univ (Set.mem_univ v₂) (Set.mem_univ v₁)
  simpa [Real.norm_eq_abs] using h

theorem abs_effectiveDamping_le {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ)
    (β χ vStar : ℝ) :
    |effectiveDamping α κ β χ vStar| ≤ lSat α κ + |β - χ| := by
  rw [effectiveDamping_apply, add_sub_assoc]
  have h1 := abs_add_le (fSatDeriv α κ vStar) (β - χ)
  have h2 := abs_fSatDeriv_le_lSat hα hκ vStar
  linarith

lemma one_le_driftLipConst {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ) (β χ a b : ℝ) :
    1 ≤ driftLipConst α κ β χ a b := by
  have h1 : 0 ≤ lSat α κ := lSat_nonneg hα hκ
  have h2 : 0 ≤ |β - χ| := abs_nonneg (β - χ)
  exact (by linarith : 1 ≤ lSat α κ + |β - χ| + 1).trans (le_max_left _ _)

lemma driftLipConst_pos {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ) (β χ a b : ℝ) :
    0 < driftLipConst α κ β χ a b :=
  lt_of_lt_of_le zero_lt_one (one_le_driftLipConst hα hκ β χ a b)

/-- Local 2D NOS state drift
$(v, u) \mapsto (f_{\mathrm{sat}}(v) + \beta v - u - \chi(v - v_{\mathrm{ref}}), a(b v - u))$. -/
@[expose] noncomputable def nosLocalDrift2D (α κ β χ vRef a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (fSat α κ p.1 + β * p.1 - p.2 - χ * (p.1 - vRef), a * (b * p.1 - p.2))

lemma nosLocalDrift2D_def (α κ β χ vRef a b : ℝ) (p : ℝ × ℝ) :
    nosLocalDrift2D α κ β χ vRef a b p =
      (fSat α κ p.1 + β * p.1 - p.2 - χ * (p.1 - vRef), a * (b * p.1 - p.2)) := rfl

/-- The 2D NOS local drift is globally Lipschitz with constant `driftLipConst α κ β χ a b`
under the product sup norm on $\mathbb{R} \times \mathbb{R}$. -/
theorem norm_nosLocalDrift2D_sub_le {α κ β χ vRef a b : ℝ}
    (hα : 0 ≤ α) (hκ : 0 < κ) (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : ℝ × ℝ) :
    ‖nosLocalDrift2D α κ β χ vRef a b p - nosLocalDrift2D α κ β χ vRef a b q‖ ≤
      driftLipConst α κ β χ a b * ‖p - q‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, nosLocalDrift2D]
  have h_v_le : |p.1 - q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_left _ _
  have h_u_le : |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
  have h_norm_nonneg : 0 ≤ max |p.1 - q.1| |p.2 - q.2| :=
    (abs_nonneg _).trans h_v_le
  apply max_le
  · have h_id :
        (fSat α κ p.1 + β * p.1 - p.2 - χ * (p.1 - vRef)) -
          (fSat α κ q.1 + β * q.1 - q.2 - χ * (q.1 - vRef)) =
        (fSat α κ p.1 - fSat α κ q.1) + ((β - χ) * (p.1 - q.1) - (p.2 - q.2)) := by
      ring
    rw [h_id]
    have h1a := abs_add_le (fSat α κ p.1 - fSat α κ q.1)
      ((β - χ) * (p.1 - q.1) - (p.2 - q.2))
    have h1b := abs_sub ((β - χ) * (p.1 - q.1)) (p.2 - q.2)
    have h2 : |fSat α κ p.1 - fSat α κ q.1| ≤ lSat α κ * max |p.1 - q.1| |p.2 - q.2| :=
      (abs_fSat_sub_le_lSat hα hκ p.1 q.1).trans
        (mul_le_mul_of_nonneg_left h_v_le (lSat_nonneg hα hκ))
    have h3 : |(β - χ) * (p.1 - q.1)| ≤ |β - χ| * max |p.1 - q.1| |p.2 - q.2| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h_v_le (abs_nonneg _)
    have h4 : (lSat α κ + |β - χ| + 1) * max |p.1 - q.1| |p.2 - q.2| ≤
        driftLipConst α κ β χ a b * max |p.1 - q.1| |p.2 - q.2| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) h_norm_nonneg
    linarith
  · have h_id : a * (b * p.1 - p.2) - a * (b * q.1 - q.2) =
        a * b * (p.1 - q.1) - a * (p.2 - q.2) := by ring
    rw [h_id]
    have h1 : |a * b * (p.1 - q.1) - a * (p.2 - q.2)| ≤
        |a * b * (p.1 - q.1)| + |a * (p.2 - q.2)| := abs_sub _ _
    have h2 : |a * b * (p.1 - q.1)| ≤ a * b * max |p.1 - q.1| |p.2 - q.2| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg ha hb)]
      exact mul_le_mul_of_nonneg_left h_v_le (mul_nonneg ha hb)
    have h3 : |a * (p.2 - q.2)| ≤ a * max |p.1 - q.1| |p.2 - q.2| := by
      rw [abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left h_u_le ha
    have h4 : (a * b + a) * max |p.1 - q.1| |p.2 - q.2| ≤
        driftLipConst α κ β χ a b * max |p.1 - q.1| |p.2 - q.2| :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) h_norm_nonneg
    linarith

/-! ## Section III-B: Spike Generation, Fairness, and Soft Reset -/

/-- Proportional-fairness weighted spike trigger ratio $\frac{\mu v}{\bar{r} + \varepsilon}$. -/
@[expose] noncomputable def spikeTriggerRatio (μ v rBar ε : ℝ) : ℝ := (μ * v) / (rBar + ε)
lemma spikeTriggerRatio_def (μ v rBar ε : ℝ) :
    spikeTriggerRatio μ v rBar ε = (μ * v) / (rBar + ε) := rfl
@[simp, grind =] lemma spikeTriggerRatio_apply (μ v rBar ε : ℝ) :
    spikeTriggerRatio μ v rBar ε = (μ * v) / (rBar + ε) := rfl

/-- Binary spike indicator $S_i(t) \in \{0, 1\}$ triggered when the ratio reaches threshold
$v_{\mathrm{th}}$. -/
@[expose] noncomputable def spikeIndicator (vTh μ v rBar ε : ℝ) : ℝ :=
  if vTh ≤ spikeTriggerRatio μ v rBar ε then 1 else 0
lemma spikeIndicator_def (vTh μ v rBar ε : ℝ) :
    spikeIndicator vTh μ v rBar ε =
      if vTh ≤ spikeTriggerRatio μ v rBar ε then 1 else 0 := rfl
lemma spikeIndicator_eq_zero_or_one (vTh μ v rBar ε : ℝ) :
    spikeIndicator vTh μ v rBar ε = 0 ∨ spikeIndicator vTh μ v rBar ε = 1 := by
  unfold spikeIndicator; split_ifs <;> simp
lemma spikeIndicator_nonneg (vTh μ v rBar ε : ℝ) : 0 ≤ spikeIndicator vTh μ v rBar ε := by
  rcases spikeIndicator_eq_zero_or_one vTh μ v rBar ε with h | h <;> linarith
lemma spikeIndicator_le_one (vTh μ v rBar ε : ℝ) : spikeIndicator vTh μ v rBar ε ≤ 1 := by
  rcases spikeIndicator_eq_zero_or_one vTh μ v rBar ε with h | h <;> linarith

/-- Post-spike exponential soft reset for excitability:
$v \leftarrow c + (v - c) e^{-\nu \tau_{\mathrm{rst}}}$. -/
@[expose] noncomputable def softResetV (c ν τRst v : ℝ) : ℝ := c + (v - c) * Real.exp (-ν * τRst)
lemma softResetV_def (c ν τRst v : ℝ) :
    softResetV c ν τRst v = c + (v - c) * Real.exp (-ν * τRst) := rfl
@[simp, grind =] lemma softResetV_apply (c ν τRst v : ℝ) :
    softResetV c ν τRst v = c + (v - c) * Real.exp (-ν * τRst) := rfl
lemma softResetV_self (c ν τRst : ℝ) : softResetV c ν τRst c = c := by simp [softResetV]
theorem abs_softResetV_sub_c (c ν τRst v : ℝ) :
    |softResetV c ν τRst v - c| = |v - c| * Real.exp (-ν * τRst) := by
  rw [softResetV_apply, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
theorem abs_softResetV_sub_softResetV (c ν τRst v₁ v₂ : ℝ) :
    |softResetV c ν τRst v₁ - softResetV c ν τRst v₂| =
      Real.exp (-ν * τRst) * |v₁ - v₂| := by
  have h : softResetV c ν τRst v₁ - softResetV c ν τRst v₂ =
      Real.exp (-ν * τRst) * (v₁ - v₂) := by simp only [softResetV_apply]; ring
  rw [h, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- When reset rate $\nu > 0$ and grant duration $\tau_{\mathrm{rst}} > 0$, the soft reset is a
strict contraction toward baseline $c$ with contraction factor
$e^{-\nu \tau_{\mathrm{rst}}} < 1$. -/
theorem exp_neg_mul_lt_one {ν τRst : ℝ} (hν : 0 < ν) (hτ : 0 < τRst) :
    Real.exp (-ν * τRst) < 1 := by
  rw [Real.exp_lt_one_iff]; nlinarith
theorem softResetV_contraction {c ν τRst v : ℝ} (hν : 0 < ν) (hτ : 0 < τRst) (hvc : v ≠ c) :
    |softResetV c ν τRst v - c| < |v - c| := by
  rw [abs_softResetV_sub_c]
  exact mul_lt_of_lt_one_right (abs_pos.mpr (sub_ne_zero.mpr hvc)) (exp_neg_mul_lt_one hν hτ)

/-- Post-spike additive recovery credit increment $u \leftarrow u + d$. -/
@[expose] def softResetU (d u : ℝ) : ℝ := u + d
lemma softResetU_def (d u : ℝ) : softResetU d u = u + d := rfl
@[simp, grind =] lemma softResetU_apply (d u : ℝ) : softResetU d u = u + d := rfl

/-- Combined conditional soft-reset transition on $(v, u)$ when the spike threshold is met. -/
@[expose] noncomputable def nosResetState (vTh c d ν τRst μ rBar ε v u : ℝ) : ℝ × ℝ :=
  if vTh ≤ spikeTriggerRatio μ v rBar ε then (softResetV c ν τRst v, softResetU d u) else (v, u)
lemma nosResetState_def (vTh c d ν τRst μ rBar ε v u : ℝ) :
    nosResetState vTh c d ν τRst μ rBar ε v u =
      if vTh ≤ spikeTriggerRatio μ v rBar ε then
        (softResetV c ν τRst v, softResetU d u)
      else (v, u) := rfl

/-! ## Section III-C: Spike-to-PRB Mapping with Feasibility and Rounding -/

/-- Exponentially weighted moving average (EWMA) request smoothing
$r_i(t) = (1 - \zeta) r_i(t-1) + \zeta S_i(t)$. -/
@[expose] def requestEWMA (ζ rPrev sCurr : ℝ) : ℝ := (1 - ζ) * rPrev + ζ * sCurr
lemma requestEWMA_def (ζ rPrev sCurr : ℝ) :
    requestEWMA ζ rPrev sCurr = (1 - ζ) * rPrev + ζ * sCurr := rfl
@[simp, grind =] lemma requestEWMA_apply (ζ rPrev sCurr : ℝ) :
    requestEWMA ζ rPrev sCurr = (1 - ζ) * rPrev + ζ * sCurr := rfl
lemma requestEWMA_nonneg {ζ rPrev sCurr : ℝ}
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hr : 0 ≤ rPrev) (hs : 0 ≤ sCurr) :
    0 ≤ requestEWMA ζ rPrev sCurr := by
  rw [requestEWMA_apply]; have h1 : 0 ≤ 1 - ζ := sub_nonneg.mpr hζ₁; positivity
lemma requestEWMA_le_one {ζ rPrev sCurr : ℝ}
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hr : rPrev ≤ 1) (hs : sCurr ≤ 1) :
    requestEWMA ζ rPrev sCurr ≤ 1 := by
  rw [requestEWMA_apply]
  have h1 := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hζ₁)
  have h2 := mul_le_mul_of_nonneg_left hs hζ₀
  linarith

/-- Interference-suppressed request
$\tilde{r}_i(t) = \frac{r_i(t)}{1 + \sum_j w_{ij} S_j(t-\Delta)}$. -/
@[expose] noncomputable def suppressedRequest {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (r sDelayed : Fin N → ℝ) (i : Fin N) : ℝ :=
  r i / (1 + ∑ j : Fin N, W i j * sDelayed j)
lemma suppressedRequest_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (r sDelayed : Fin N → ℝ) (i : Fin N) :
    suppressedRequest W r sDelayed i = r i / (1 + ∑ j : Fin N, W i j * sDelayed j) := rfl
@[simp, grind =] lemma suppressedRequest_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (r sDelayed : Fin N → ℝ) (i : Fin N) :
    suppressedRequest W r sDelayed i = r i / (1 + ∑ j : Fin N, W i j * sDelayed j) := rfl
lemma suppressedRequest_nonneg {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    {r sDelayed : Fin N → ℝ} {i : Fin N} (hr : 0 ≤ r i)
    (hW : ∀ j, 0 ≤ W i j) (hs : ∀ j, 0 ≤ sDelayed j) :
    0 ≤ suppressedRequest W r sDelayed i := by
  rw [suppressedRequest_apply]
  have hsum : 0 ≤ ∑ j : Fin N, W i j * sDelayed j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW j) (hs j)
  exact div_nonneg hr (by linarith)
lemma suppressedRequest_le_self {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    {r sDelayed : Fin N → ℝ} {i : Fin N} (hr : 0 ≤ r i)
    (hW : ∀ j, 0 ≤ W i j) (hs : ∀ j, 0 ≤ sDelayed j) :
    suppressedRequest W r sDelayed i ≤ r i := by
  rw [suppressedRequest_apply]
  have hsum : 0 ≤ ∑ j : Fin N, W i j * sDelayed j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW j) (hs j)
  exact div_le_self hr (by linarith)

/-- Realised-rate EWMA
$\bar{r}_i(t) = (1 - \vartheta) \bar{r}_i(t-1) + \vartheta \mu_i(t-1) x_i(t-1)$. -/
@[expose] def rateEWMA (ϑ rBarPrev μPrev xPrev : ℝ) : ℝ := (1 - ϑ) * rBarPrev + ϑ * (μPrev * xPrev)
lemma rateEWMA_def (ϑ rBarPrev μPrev xPrev : ℝ) :
    rateEWMA ϑ rBarPrev μPrev xPrev = (1 - ϑ) * rBarPrev + ϑ * (μPrev * xPrev) := rfl
@[simp, grind =] lemma rateEWMA_apply (ϑ rBarPrev μPrev xPrev : ℝ) :
    rateEWMA ϑ rBarPrev μPrev xPrev = (1 - ϑ) * rBarPrev + ϑ * (μPrev * xPrev) := rfl
lemma rateEWMA_nonneg {ϑ rBarPrev μPrev xPrev : ℝ}
    (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ ≤ 1) (hr : 0 ≤ rBarPrev) (hμ : 0 ≤ μPrev) (hx : 0 ≤ xPrev) :
    0 ≤ rateEWMA ϑ rBarPrev μPrev xPrev := by
  rw [rateEWMA_apply]; have h1 : 0 ≤ 1 - ϑ := sub_nonneg.mpr hϑ₁; positivity

/-- Proportional-fairness weight
$w_i(t) = \frac{\tilde{r}_i(t) \mu_i(t)}{\bar{r}_i(t) + \varepsilon}$. -/
@[expose] noncomputable def pfWeight {N : ℕ} (ε : ℝ) (rTilde μ rBar : Fin N → ℝ) (i : Fin N) : ℝ :=
  (rTilde i * μ i) / (rBar i + ε)
lemma pfWeight_def {N : ℕ} (ε : ℝ) (rTilde μ rBar : Fin N → ℝ) (i : Fin N) :
    pfWeight ε rTilde μ rBar i = (rTilde i * μ i) / (rBar i + ε) := rfl
@[simp, grind =] lemma pfWeight_apply {N : ℕ} (ε : ℝ) (rTilde μ rBar : Fin N → ℝ) (i : Fin N) :
    pfWeight ε rTilde μ rBar i = (rTilde i * μ i) / (rBar i + ε) := rfl
lemma pfWeight_nonneg {N : ℕ} {ε : ℝ} (hε : 0 < ε) {rTilde μ rBar : Fin N → ℝ} {i : Fin N}
    (hr : 0 ≤ rTilde i) (hμ : 0 ≤ μ i) (hbar : 0 ≤ rBar i) :
    0 ≤ pfWeight ε rTilde μ rBar i := by
  rw [pfWeight_apply]; positivity

/-- Continuous PRB fraction allocation within interference clique `C` under budget fraction `γ`:
$x_i^{\mathrm{cont}} = \min\left(1, \gamma \frac{w_i}{\sum_{j \in C} w_j + \varepsilon}\right)$
for $i \in C$ and $0$ otherwise. -/
@[expose] noncomputable def continuousCliqueAlloc {N : ℕ} (C : Finset (Fin N)) (γ ε : ℝ)
    (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i ∈ C then min 1 (γ * (w i / ((∑ j ∈ C, w j) + ε))) else 0
lemma continuousCliqueAlloc_def {N : ℕ} (C : Finset (Fin N)) (γ ε : ℝ)
    (w : Fin N → ℝ) (i : Fin N) :
    continuousCliqueAlloc C γ ε w i =
      if i ∈ C then min 1 (γ * (w i / ((∑ j ∈ C, w j) + ε))) else 0 := rfl
lemma continuousCliqueAlloc_eq_zero_of_not_mem {N : ℕ} {C : Finset (Fin N)}
    (γ ε : ℝ) (w : Fin N → ℝ) {i : Fin N} (hi : i ∉ C) :
    continuousCliqueAlloc C γ ε w i = 0 := by simp [continuousCliqueAlloc, hi]
lemma continuousCliqueAlloc_nonneg {N : ℕ} {C : Finset (Fin N)} {γ ε : ℝ} {w : Fin N → ℝ}
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hw : ∀ j ∈ C, 0 ≤ w j) (i : Fin N) :
    0 ≤ continuousCliqueAlloc C γ ε w i := by
  unfold continuousCliqueAlloc
  split_ifs with hi
  · apply le_min zero_le_one
    have hsum : 0 ≤ ∑ j ∈ C, w j := Finset.sum_nonneg hw
    have hwi : 0 ≤ w i := hw i hi
    positivity
  · exact le_rfl
lemma continuousCliqueAlloc_le_one {N : ℕ} (C : Finset (Fin N)) (γ ε : ℝ)
    (w : Fin N → ℝ) (i : Fin N) :
    continuousCliqueAlloc C γ ε w i ≤ 1 := by
  unfold continuousCliqueAlloc
  split_ifs
  · exact min_le_left 1 _
  · exact zero_le_one

/-- The sum of continuous clique allocations over `C` is strictly less than `γ` whenever
$\gamma > 0$ and $\varepsilon > 0$. -/
theorem sum_continuousCliqueAlloc_lt_budget {N : ℕ} (C : Finset (Fin N)) {γ ε : ℝ}
    {w : Fin N → ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hw : ∀ j ∈ C, 0 ≤ w j) :
    ∑ i ∈ C, continuousCliqueAlloc C γ ε w i < γ := by
  have hsum_nonneg : 0 ≤ ∑ j ∈ C, w j := Finset.sum_nonneg hw
  have hden_pos : 0 < (∑ j ∈ C, w j) + ε := by linarith
  have h_le : ∑ i ∈ C, continuousCliqueAlloc C γ ε w i ≤
      ∑ i ∈ C, γ * (w i / ((∑ j ∈ C, w j) + ε)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    dsimp only [continuousCliqueAlloc]; split_ifs; exact min_le_right 1 _
  have h_eq : (∑ i ∈ C, γ * (w i / ((∑ j ∈ C, w j) + ε))) =
      γ * ((∑ i ∈ C, w i) / ((∑ j ∈ C, w j) + ε)) := by
    rw [← Finset.mul_sum, ← Finset.sum_div]
  have h_lt : γ * ((∑ i ∈ C, w i) / ((∑ j ∈ C, w j) + ε)) < γ :=
    mul_lt_of_lt_one_right hγ ((div_lt_one hden_pos).mpr (by linarith))
  linarith

theorem sum_continuousCliqueAlloc_le_budget {N : ℕ} (C : Finset (Fin N)) {γ ε : ℝ}
    {w : Fin N → ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) (hw : ∀ j ∈ C, 0 ≤ w j) :
    ∑ i ∈ C, continuousCliqueAlloc C γ ε w i ≤ γ := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · have h0 : ∀ i ∈ C, continuousCliqueAlloc C 0 ε w i = 0 := fun i hi ↦ by
      simp [continuousCliqueAlloc, hi]
    simp [Finset.sum_eq_zero h0]
  · exact (sum_continuousCliqueAlloc_lt_budget C hγ_pos hε hw).le

/-- Continuous clique allocation always produces a clique-feasible PRB fraction vector. -/
theorem isCliqueFeasible_continuousCliqueAlloc {N : ℕ} (C : Finset (Fin N)) {γ ε : ℝ}
    {w : Fin N → ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) (hw : ∀ j ∈ C, 0 ≤ w j) :
    IsCliqueFeasible C γ (continuousCliqueAlloc C γ ε w) :=
  ⟨fun i ↦ ⟨continuousCliqueAlloc_nonneg hγ hε hw i,
      continuousCliqueAlloc_le_one C γ ε w i⟩,
    sum_continuousCliqueAlloc_le_budget C hγ hε hw⟩

/-! ### Integer PRB Flooring and Water-Fill Rounding -/

/-- Integer PRB count obtained by flooring continuous PRB fraction `x i` across `P` total PRBs:
$p_i = \lfloor x_i P \rfloor$. -/
@[expose] noncomputable def floorPRBCount {N : ℕ} (P : ℕ) (x : Fin N → ℝ) (i : Fin N) : ℕ :=
  Nat.floor (x i * (P : ℝ))
lemma floorPRBCount_def {N : ℕ} (P : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    floorPRBCount P x i = Nat.floor (x i * (P : ℝ)) := rfl

/-- Effective rational PRB share after integer flooring: $\lfloor x_i P \rfloor / P$. -/
@[expose] noncomputable def floorPRBFraction {N : ℕ} (P : ℕ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (floorPRBCount P x i : ℝ) / (P : ℝ)
lemma floorPRBFraction_def {N : ℕ} (P : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    floorPRBFraction P x i = (floorPRBCount P x i : ℝ) / (P : ℝ) := rfl
lemma floorPRBFraction_nonneg {N : ℕ} (P : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    0 ≤ floorPRBFraction P x i := by rw [floorPRBFraction_def]; positivity
lemma floorPRBFraction_le_self {N : ℕ} {P : ℕ} (hP : 0 < P) {x : Fin N → ℝ}
    {i : Fin N} (hxi : 0 ≤ x i) :
    floorPRBFraction P x i ≤ x i := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  rw [floorPRBFraction_def, floorPRBCount_def, div_le_iff₀ hP_pos]
  exact Nat.floor_le (mul_nonneg hxi hP_pos.le)
lemma sum_floorPRBCount_cast_le {N : ℕ} (C : Finset (Fin N)) (P : ℕ)
    {γ : ℝ} {x : Fin N → ℝ} (hfeas : IsCliqueFeasible C γ x) :
    (∑ i ∈ C, floorPRBCount P x i : ℝ) ≤ γ * (P : ℝ) := by
  have hP_nonneg : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  calc (∑ i ∈ C, floorPRBCount P x i : ℝ)
      ≤ ∑ i ∈ C, x i * (P : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Nat.floor_le (mul_nonneg (hfeas.nonneg i) hP_nonneg)
    _ = (∑ i ∈ C, x i) * (P : ℝ) := by rw [← Finset.sum_mul]
    _ ≤ γ * (P : ℝ) := mul_le_mul_of_nonneg_right hfeas.sum_le hP_nonneg
lemma sum_floorPRBCount_le_floor_budget {N : ℕ} (C : Finset (Fin N)) (P : ℕ)
    {γ : ℝ} {x : Fin N → ℝ} (hγ : 0 ≤ γ) (hfeas : IsCliqueFeasible C γ x) :
    ∑ i ∈ C, floorPRBCount P x i ≤ Nat.floor (γ * (P : ℝ)) := by
  rw [Nat.le_floor_iff (mul_nonneg hγ (Nat.cast_nonneg P)), Nat.cast_sum]
  exact sum_floorPRBCount_cast_le C P hfeas

/-- Integer PRB flooring preserves interference clique feasibility. -/
theorem isCliqueFeasible_floorPRBFraction {N : ℕ} (C : Finset (Fin N)) {P : ℕ}
    (hP : 0 < P) {γ : ℝ} {x : Fin N → ℝ} (hfeas : IsCliqueFeasible C γ x) :
    IsCliqueFeasible C γ (floorPRBFraction P x) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  refine ⟨fun i ↦ ⟨floorPRBFraction_nonneg P x i,
      (floorPRBFraction_le_self hP (hfeas.nonneg i)).trans (hfeas.le_one i)⟩, ?_⟩
  simp only [floorPRBFraction_def, ← Finset.sum_div]
  rw [div_le_iff₀ hP_pos]
  exact sum_floorPRBCount_cast_le C P hfeas

/-- Any water-filled integer PRB grant vector `p : Fin N → ℕ` supported on clique `C` whose
total PRB count over `C` is at most $\lfloor \gamma P \rfloor$ (with $0 \le \gamma \le 1$)
yields clique-feasible rational PRB shares $x_i = p_i / P$. -/
theorem isCliqueFeasible_waterFillPRBFraction {N : ℕ} (C : Finset (Fin N)) {P : ℕ}
    (hP : 0 < P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {p : Fin N → ℕ} (hsupp : ∀ i ∉ C, p i = 0)
    (hsum : ∑ i ∈ C, p i ≤ Nat.floor (γ * (P : ℝ))) :
    IsCliqueFeasible C γ (fun i ↦ (p i : ℝ) / (P : ℝ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have h_sum_real : (∑ i ∈ C, (p i : ℝ)) ≤ γ * (P : ℝ) := by
    have h1 : ((∑ i ∈ C, p i : ℕ) : ℝ) ≤ (Nat.floor (γ * (P : ℝ)) : ℝ) := Nat.cast_le.mpr hsum
    rw [Nat.cast_sum] at h1
    exact h1.trans (Nat.floor_le (mul_nonneg hγ₀ hP_pos.le))
  refine ⟨fun i ↦ ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one hP_pos]
    by_cases hi : i ∈ C
    · calc (p i : ℝ) ≤ ∑ j ∈ C, (p j : ℝ) :=
            Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (p j)) hi
        _ ≤ γ * (P : ℝ) := h_sum_real
        _ ≤ 1 * (P : ℝ) := mul_le_mul_of_nonneg_right hγ₁ hP_pos.le
        _ = (P : ℝ) := one_mul _
    · simp [hsupp i hi, hP_pos.le]
  · rw [← Finset.sum_div, div_le_iff₀ hP_pos]
    exact h_sum_real

end Papers.arxiv_2510_11291
