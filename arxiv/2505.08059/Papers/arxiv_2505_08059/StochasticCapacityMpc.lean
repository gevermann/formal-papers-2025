module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri,
Thomas Kjær Rasmussen, Otto Anker Nielsen, "Improving Travel Time Reliability with Variable
Speed Limits", arXiv:2505.08059 (2025-09-15), https://arxiv.org/abs/2505.08059. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2505_08059.CappedOrnsteinUhlenbeck
public import Papers.arxiv_2505_08059.KinematicWave
public import Papers.arxiv_2505_08059.StochasticDemand

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Stochastic Capacity Model Predictive Control and Corridor Synthesis

Formalization under standard Lean axioms of Sections 4, 4.1.1, and 4.2 ("Real-Time Capacity
Variations", "MPC Formulation — Control Strategy", and "Numerical Experiments", lines 630–679 and
808–824) of Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, and Otto Anker Nielsen,
*Improving Travel Time Reliability with Variable Speed Limits*, `arXiv:2505.08059` (2025-09-15),
together with a joint non-vacuity synthesis connecting the kinematic-wave, stochastic-demand, and
capped Ornstein–Uhlenbeck theories on the calibrated Interstate 880N corridor.

## Main declarations

* **Continuous-time reliability cost and total link travel time**:
  * `continuousCapacityReliabilityCost`, `continuousCapacityReliabilityCost_nonneg`,
    `continuousCapacityReliabilityCost_convex`:
    flow-weighted continuous-time reliability objective and its nonnegativity and convexity.
  * `cruiseTravelTime`, `cruiseTravelTime_antitone_speed`, `totalLinkTravelTime`,
    `memLp_two_totalLinkTravelTime`, `max_le_integral_totalLinkTravelTime`,
    `integral_totalLinkTravelTime_le_add`, `variance_totalLinkTravelTime_le`:
    cruise traversal time, total link travel time $T = \max\{\tau_c, \tau_q\}$, $L^2$ preservation,
    two-sided expectation bounds, and 1-Lipschitz variance contraction $\mathrm{Var}(\max\{\tau_c,
    \tau_q\}) \le \mathrm{Var}(\tau_q)$.
  * `totalLinkTravelTimeLaw`, `isProbabilityMeasure_totalLinkTravelTimeLaw`,
    `memLp_two_id_totalLinkTravelTimeLaw`, `max_le_integral_id_totalLinkTravelTimeLaw`,
    `integral_id_totalLinkTravelTimeLaw_le_add`, `variance_id_totalLinkTravelTimeLaw_le`:
    pushforward law of $\max\{\tau_c, \tau_q\}$ under Wald's inverse-Gaussian queue-delay law
    `queueDelayIGLaw` and its moment bounds.
* **Proportional feedback metering, posted-speed clamping, and kinematic FIFO**:
  * `feedbackMeteringRate`, `feedbackMeteringRate_le_demand`,
    `feedbackMeteringRate_le_capacity_sub`, `feedbackMeteringRate_antitone_gain`,
    `feedbackMeteringRate_eq_demand_of_le`, `feedbackMeteringRate_capped_le_cmax`:
    proportional queue-feedback metering law $q_m = \min\{d, C - K S\}$, gain antitonicity,
    unthrottled regime, and capped-capacity upper bound.
  * `clampedPostedSpeed`, `clampedPostedSpeed_eq_vf_of_le`, `clampedPostedSpeed_bounds`,
    `cruiseTravelTime_clampedPostedSpeed_bounds`:
    posted variable speed limit clamping to $[v_{\min}, v_f]$ and induced cruise-time bounds.
  * `IsKinematicFifoStep`, `isKinematicFifoStep_iff_arrival_le`, `IsKinematicFifoTrajectory`,
    `arrival_le_of_isKinematicFifoTrajectory`, `isKinematicFifoStep_iff_pace`,
    `isKinematicFifoStep_iff_mul_le`, `mem_Icc_inv_iff_of_pos`, `convex_paceFifoSet`:
    kinematic FIFO condition $l / v_c(t) - \Delta t \le l / v_c(t + \Delta t)$, exact equivalence
    to arrival-time monotonicity, multi-step trajectory monotonicity, and convex linear
    reformulation in inverse-speed (pace) coordinates $w = 1 / v_c$.
* **Discrete-horizon stochastic MPC objective and gain-grid optimization**:
  * `discreteHorizonSmpcCost`, `convexOn_discreteHorizonSmpcCost`,
    `discreteHorizonSmpcCost_convex`, `smpcGainCost`, `smpcGainCost_bounds`:
    discrete-horizon SMPC cost, convexity on $L^2(P)^N$ for $\alpha \le 1$, and analytical moment
    bounds under `totalLinkTravelTimeLaw`.
  * `uniformGainGrid`, `card_uniformGainGrid`, `exists_optimal_gain_smpcGainCost`,
    `exists_optimal_gain_mem_uniformGainGrid`:
    uniform candidate gain grid on $[K_{\min}, K_{\max}]$ and optimal feedback gain existence.
* **Joint Interstate 880N corridor non-vacuity synthesis**:
  * `calibrated_i880_corridor_joint_synthesis`:
    simultaneous verification on the calibrated Interstate 880N parameters connecting kinematic
    wave admissibility and capacity-drop prevention, multi-scenario and continuous reliability
    optimization, capped Ornstein–Uhlenbeck capacity asymptotics, and total link travel-time SMPC
    moments.

## Source correspondence

Correspondence to `elsarticle-template-harv.tex`
(`arXiv:2505.08059`, 2025-09-15):
* Section 4, lines 630–639 (`\label{eq:cost_funct_ou}`, cruise time $\tau_c = \ell /
  v_{\mathrm{vsl}}$ line 635, total link travel time $T(t) = \max\{\tau_c(t), \tau_q(t)\}$
  line 637):
  `continuousCapacityReliabilityCost`, `cruiseTravelTime`, `totalLinkTravelTime`,
  `memLp_two_totalLinkTravelTime`, `max_le_integral_totalLinkTravelTime`,
  `integral_totalLinkTravelTime_le_add`, `variance_totalLinkTravelTime_le`,
  `totalLinkTravelTimeLaw`, `isProbabilityMeasure_totalLinkTravelTimeLaw`,
  `max_le_integral_id_totalLinkTravelTimeLaw`, `variance_id_totalLinkTravelTimeLaw_le`.
* Section 4.1.1, lines 645–665 (`\label{eq:qmlaw}`, speed-limit bounds lines 653–656, kinematic
  FIFO constraint line 659):
  `feedbackMeteringRate`, `feedbackMeteringRate_antitone_gain`,
  `feedbackMeteringRate_capped_le_cmax`, `clampedPostedSpeed`, `clampedPostedSpeed_bounds`,
  `IsKinematicFifoStep`, `isKinematicFifoStep_iff_arrival_le`, `IsKinematicFifoTrajectory`,
  `arrival_le_of_isKinematicFifoTrajectory`, `isKinematicFifoStep_iff_pace`, `convex_paceFifoSet`.
* Section 4.1.1 & Section 4.2, lines 666–679 & 808–824 (`\label{eq:cost}`, 60-point uniform gain
  grid line 675, optimal gain $K^\star$ line 810):
  `discreteHorizonSmpcCost`, `convexOn_discreteHorizonSmpcCost`, `smpcGainCost`, `uniformGainGrid`,
  `card_uniformGainGrid`, `exists_optimal_gain_smpcGainCost`,
  `exists_optimal_gain_mem_uniformGainGrid`.
* Sections 2, 3, and 4 calibrated Interstate 880N synthesis (lines 556–600, 653–665, 688, 806,
  815): `calibrated_i880_corridor_joint_synthesis`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace Papers.arxiv_2505_08059

/-! ### 1. Continuous-Time Reliability Cost and Total Link Travel Time -/

section TotalLinkTravelTime

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Continuous-time flow-weighted travel-time reliability cost functional
$\int_0^T q_0(t)\,\bigl(\alpha\,\mathbb{E}_P[\tau(t)] + (1 - \alpha)\,\mathrm{Std}_P(\tau(t))\bigr)
\,\mathrm{d}t$ over horizon $[0, T]$. -/
def continuousCapacityReliabilityCost (α : ℝ) (q₀ : ℝ → ℝ) (τ : ℝ → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, q₀ t * travelReliabilityCost α (τ t) P

lemma continuousCapacityReliabilityCost_def (α : ℝ) (q₀ : ℝ → ℝ) (τ : ℝ → Ω → ℝ)
    (P : Measure Ω) (T : ℝ) :
    continuousCapacityReliabilityCost α q₀ τ P T =
      ∫ t in (0 : ℝ)..T, q₀ t * travelReliabilityCost α (τ t) P :=
  rfl

@[simp, grind =]
lemma continuousCapacityReliabilityCost_apply (α : ℝ) (q₀ : ℝ → ℝ) (τ : ℝ → Ω → ℝ)
    (P : Measure Ω) (T : ℝ) :
    continuousCapacityReliabilityCost α q₀ τ P T =
      ∫ t in (0 : ℝ)..T, q₀ t * travelReliabilityCost α (τ t) P :=
  rfl

/-- At zero horizon $T = 0$, `continuousCapacityReliabilityCost` vanishes. -/
theorem continuousCapacityReliabilityCost_zero (α : ℝ) (q₀ : ℝ → ℝ) (τ : ℝ → Ω → ℝ)
    (P : Measure Ω) :
    continuousCapacityReliabilityCost α q₀ τ P 0 = 0 := by
  rw [continuousCapacityReliabilityCost_apply, intervalIntegral.integral_same]

/-- Nonnegativity of `continuousCapacityReliabilityCost` over $[0, T]$ when $\alpha \in [0, 1]$,
$T \ge 0$, upstream inflow $q_0$ is nonnegative on $[0, T]$, and $\mathbb{E}_P[\tau(t)] \ge 0$ on
$[0, T]$. -/
theorem continuousCapacityReliabilityCost_nonneg {α T : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hT : 0 ≤ T) {q₀ : ℝ → ℝ} (hq₀ : ∀ t ∈ Icc 0 T, 0 ≤ q₀ t) {τ : ℝ → Ω → ℝ} {P : Measure Ω}
    (hmean : ∀ t ∈ Icc 0 T, 0 ≤ ∫ ω, τ t ω ∂P) :
    0 ≤ continuousCapacityReliabilityCost α q₀ τ P T := by
  rw [continuousCapacityReliabilityCost_apply]
  refine intervalIntegral.integral_nonneg hT fun t ht ↦ mul_nonneg (hq₀ t ht) ?_
  rw [travelReliabilityCost_apply]
  exact add_nonneg (mul_nonneg hα0 (hmean t ht))
    (mul_nonneg (sub_nonneg.mpr hα1) (Real.sqrt_nonneg _))

/-- Convexity of `continuousCapacityReliabilityCost` in the travel-time process $\tau$ for
$\alpha \le 1$, $T \ge 0$, and nonnegative inflow $q_0$ on $[0, T]$. -/
theorem continuousCapacityReliabilityCost_convex {P : Measure Ω} [IsFiniteMeasure P]
    {α T s : ℝ} (hα : α ≤ 1) (hT : 0 ≤ T) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {q₀ : ℝ → ℝ} (hq₀ : ∀ t ∈ Icc 0 T, 0 ≤ q₀ t) {τ₁ τ₂ : ℝ → Ω → ℝ}
    (hLp₁ : ∀ t ∈ Icc 0 T, MemLp (τ₁ t) 2 P) (hLp₂ : ∀ t ∈ Icc 0 T, MemLp (τ₂ t) 2 P)
    (hint₁ : IntervalIntegrable (fun t ↦ q₀ t * travelReliabilityCost α (τ₁ t) P) volume 0 T)
    (hint₂ : IntervalIntegrable (fun t ↦ q₀ t * travelReliabilityCost α (τ₂ t) P) volume 0 T)
    (hint_comb : IntervalIntegrable
      (fun t ↦ q₀ t * travelReliabilityCost α (fun ω ↦ s * τ₁ t ω + (1 - s) * τ₂ t ω) P)
      volume 0 T) :
    continuousCapacityReliabilityCost α q₀ (fun t ω ↦ s * τ₁ t ω + (1 - s) * τ₂ t ω) P T ≤
      s * continuousCapacityReliabilityCost α q₀ τ₁ P T +
        (1 - s) * continuousCapacityReliabilityCost α q₀ τ₂ P T := by
  rw [continuousCapacityReliabilityCost_apply, continuousCapacityReliabilityCost_apply,
    continuousCapacityReliabilityCost_apply, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hint₁.const_mul s) (hint₂.const_mul (1 - s))]
  refine intervalIntegral.integral_mono_on hT hint_comb
    ((hint₁.const_mul s).add (hint₂.const_mul (1 - s))) fun t ht ↦ ?_
  have hconv := travelReliabilityCost_convex hα hs0 hs1 (hLp₁ t ht) (hLp₂ t ht)
  have hmul := mul_le_mul_of_nonneg_left hconv (hq₀ t ht)
  linarith

/-- Unqueued link cruise travel time $\tau_c = l / v_{\mathrm{vsl}}$ over link length $l$ at posted
speed $v_{\mathrm{vsl}}$. -/
def cruiseTravelTime (l vVsl : ℝ) : ℝ :=
  l / vVsl

lemma cruiseTravelTime_def :
    cruiseTravelTime = fun l vVsl ↦ l / vVsl :=
  rfl

@[simp, grind =]
lemma cruiseTravelTime_apply (l vVsl : ℝ) :
    cruiseTravelTime l vVsl = l / vVsl :=
  rfl

/-- Cruise travel time $l / v$ is nonincreasing in positive speed $v$ for $l \ge 0$. -/
theorem cruiseTravelTime_antitone_speed {l v₁ v₂ : ℝ} (hl : 0 ≤ l) (hv₁ : 0 < v₁)
    (hv₁₂ : v₁ ≤ v₂) :
    cruiseTravelTime l v₂ ≤ cruiseTravelTime l v₁ := by
  rw [cruiseTravelTime_apply, cruiseTravelTime_apply]
  exact div_le_div_of_nonneg_left hl hv₁ hv₁₂

/-- Total link travel-time random variable $T(\omega) = \max\{\tau_c, \tau_q(\omega)\}$ combining
deterministic cruise time $\tau_c$ and stochastic bottleneck queue delay $\tau_q(\omega)$. -/
def totalLinkTravelTime {Ω₀ : Type*} (τc : ℝ) (τq : Ω₀ → ℝ) (ω : Ω₀) : ℝ :=
  max τc (τq ω)

lemma totalLinkTravelTime_def {Ω₀ : Type*} (τc : ℝ) (τq : Ω₀ → ℝ) :
    totalLinkTravelTime τc τq = fun ω ↦ max τc (τq ω) :=
  rfl

@[simp, grind =]
lemma totalLinkTravelTime_apply {Ω₀ : Type*} (τc : ℝ) (τq : Ω₀ → ℝ) (ω : Ω₀) :
    totalLinkTravelTime τc τq ω = max τc (τq ω) :=
  rfl

/-- Integrability of `totalLinkTravelTime τc τq` on a finite measure space whenever `τq` is
integrable. -/
theorem integrable_totalLinkTravelTime {P : Measure Ω} [IsFiniteMeasure P] (τc : ℝ) {τq : Ω → ℝ}
    (hτq : Integrable τq P) :
    Integrable (totalLinkTravelTime τc τq) P := by
  rw [totalLinkTravelTime_def]
  exact (integrable_const τc).sup hτq

/-- Square-integrability of `totalLinkTravelTime τc τq` on a finite measure space whenever
`MemLp τq 2 P`. -/
theorem memLp_two_totalLinkTravelTime {P : Measure Ω} [IsFiniteMeasure P] (τc : ℝ) {τq : Ω → ℝ}
    (hτq : MemLp τq 2 P) :
    MemLp (totalLinkTravelTime τc τq) 2 P := by
  rw [totalLinkTravelTime_def]
  exact (memLp_const τc).sup hτq

/-- Lower expectation bound $\max\{\tau_c, \mathbb{E}_P[\tau_q]\} \le
\mathbb{E}_P[\max\{\tau_c, \tau_q\}]$ on any probability space $(\Omega, P)$ for integrable
$\tau_q$. -/
theorem max_le_integral_totalLinkTravelTime {P : Measure Ω} [IsProbabilityMeasure P] (τc : ℝ)
    {τq : Ω → ℝ} (hτq : Integrable τq P) :
    max τc (∫ ω, τq ω ∂P) ≤ ∫ ω, totalLinkTravelTime τc τq ω ∂P := by
  have hint := integrable_totalLinkTravelTime τc hτq
  refine max_le ?_ ?_
  · calc τc = ∫ _, τc ∂P := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ ω, totalLinkTravelTime τc τq ω ∂P :=
        integral_mono (integrable_const τc) hint fun ω ↦ le_max_left τc (τq ω)
  · exact integral_mono hτq hint fun ω ↦ le_max_right τc (τq ω)

/-- Upper expectation bound $\mathbb{E}_P[\max\{\tau_c, \tau_q\}] \le \tau_c + \mathbb{E}_P[\tau_q]$
on any probability space $(\Omega, P)$ when $\tau_c \ge 0$ and $\tau_q \ge 0$ almost everywhere. -/
theorem integral_totalLinkTravelTime_le_add {P : Measure Ω} [IsProbabilityMeasure P] {τc : ℝ}
    (hτc : 0 ≤ τc) {τq : Ω → ℝ} (hτq_nn : ∀ᵐ ω ∂P, 0 ≤ τq ω) (hτq : Integrable τq P) :
    ∫ ω, totalLinkTravelTime τc τq ω ∂P ≤ τc + ∫ ω, τq ω ∂P := by
  have hae : totalLinkTravelTime τc τq ≤ᵐ[P] fun ω ↦ τc + τq ω :=
    hτq_nn.mono fun ω hω ↦ max_le (le_add_of_nonneg_right hω) (le_add_of_nonneg_left hτc)
  calc ∫ ω, totalLinkTravelTime τc τq ω ∂P
      ≤ ∫ ω, (τc + τq ω) ∂P :=
        integral_mono_ae (integrable_totalLinkTravelTime τc hτq)
          ((integrable_const τc).add hτq) hae
    _ = τc + ∫ ω, τq ω ∂P := by
        rw [integral_add (integrable_const τc) hτq, integral_const, probReal_univ, one_smul]

private lemma sq_max_sub_max_le (τc x y : ℝ) : (max τc x - max τc y) ^ 2 ≤ (x - y) ^ 2 := by
  rcases le_total τc x with hx | hx <;> rcases le_total τc y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy]; nlinarith
  · rw [max_eq_left hx, max_eq_right hy]; nlinarith
  · rw [max_eq_left hx, max_eq_left hy, sub_self, zero_pow two_ne_zero]; exact sq_nonneg (x - y)

/-- 1-Lipschitz variance contraction of `totalLinkTravelTime`: on any probability space
$(\Omega, P)$, clipping below at cruise time $\tau_c$ never increases variance,
$\mathrm{Var}_P(\max\{\tau_c, \tau_q\}) \le \mathrm{Var}_P(\tau_q)$ for $\tau_q \in L^2(P)$. -/
theorem variance_totalLinkTravelTime_le {P : Measure Ω} [IsProbabilityMeasure P] (τc : ℝ)
    {τq : Ω → ℝ} (hτq : MemLp τq 2 P) :
    variance (totalLinkTravelTime τc τq) P ≤ variance τq P := by
  let m : ℝ := ∫ ω, τq ω ∂P
  let c : ℝ := max τc m
  have hY : MemLp (totalLinkTravelTime τc τq) 2 P := memLp_two_totalLinkTravelTime τc hτq
  have hYc : MemLp (fun ω ↦ totalLinkTravelTime τc τq ω + -c) 2 P := hY.add (memLp_const (-c))
  have hshift : variance (totalLinkTravelTime τc τq) P =
      variance (fun ω ↦ totalLinkTravelTime τc τq ω + -c) P :=
    (variance_add_const hY.aestronglyMeasurable (-c)).symm
  calc variance (totalLinkTravelTime τc τq) P
      = (∫ ω, (totalLinkTravelTime τc τq ω + -c) ^ 2 ∂P) -
          (∫ ω, (totalLinkTravelTime τc τq ω + -c) ∂P) ^ 2 := by
        rw [hshift, variance_eq_sub hYc]; rfl
    _ ≤ ∫ ω, (totalLinkTravelTime τc τq ω - c) ^ 2 ∂P := by
        simp only [← sub_eq_add_neg]
        linarith [sq_nonneg (∫ ω, (totalLinkTravelTime τc τq ω - c) ∂P)]
    _ ≤ ∫ ω, (τq ω - m) ^ 2 ∂P :=
        integral_mono (hY.sub (memLp_const c)).integrable_sq
          (hτq.sub (memLp_const m)).integrable_sq fun ω ↦ sq_max_sub_max_le τc (τq ω) m
    _ = variance τq P := (variance_eq_integral hτq.aemeasurable).symm

/-- Marginal probability law on $\mathbb{R}$ of the total link travel time $\max\{\tau_c, \tau_q\}$
when the bottleneck queue delay $\tau_q$ follows `queueDelayIGLaw B cmax δ σEff`. -/
def totalLinkTravelTimeLaw (τc B cmax δ σEff : ℝ) : Measure ℝ :=
  (queueDelayIGLaw B cmax δ σEff).map (fun x ↦ max τc x)

lemma totalLinkTravelTimeLaw_def (τc B cmax δ σEff : ℝ) :
    totalLinkTravelTimeLaw τc B cmax δ σEff =
      (queueDelayIGLaw B cmax δ σEff).map (fun x ↦ max τc x) :=
  rfl

@[simp, grind =]
lemma totalLinkTravelTimeLaw_apply (τc B cmax δ σEff : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    totalLinkTravelTimeLaw τc B cmax δ σEff A =
      queueDelayIGLaw B cmax δ σEff ((fun x ↦ max τc x) ⁻¹' A) := by
  rw [totalLinkTravelTimeLaw_def, Measure.map_apply (by fun_prop) hA]

/-- `totalLinkTravelTimeLaw` is a probability measure whenever $B > 0$, $\delta < c_{\max}$, and
$\sigma_{\mathrm{eff}} > 0$. -/
theorem isProbabilityMeasure_totalLinkTravelTimeLaw {B cmax δ σEff : ℝ} (hB : 0 < B)
    (hδ : δ < cmax) (hσ : 0 < σEff) (τc : ℝ) :
    IsProbabilityMeasure (totalLinkTravelTimeLaw τc B cmax δ σEff) := by
  have : IsProbabilityMeasure (queueDelayIGLaw B cmax δ σEff) :=
    isProbabilityMeasure_queueDelayIGLaw hB hδ hσ
  rw [totalLinkTravelTimeLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private lemma memLp_two_id_queueDelayIGLaw (B cmax δ σEff : ℝ) :
    MemLp id 2 (queueDelayIGLaw B cmax δ σEff) := by
  rw [queueDelayIGLaw_def]
  simpa using TauCeti.Probability.memLp_id_inverseGaussianMeasure
    (B / (cmax - δ)) (B ^ 2 / σEff ^ 2) 2

private instance instIsFiniteMeasureQueueDelayIGLaw (B cmax δ σEff : ℝ) :
    IsFiniteMeasure (queueDelayIGLaw B cmax δ σEff) := by
  rw [queueDelayIGLaw_def]
  infer_instance

/-- The identity random variable belongs to $L^2$ under `totalLinkTravelTimeLaw` for all parameter
values. -/
theorem memLp_two_id_totalLinkTravelTimeLaw (τc B cmax δ σEff : ℝ) :
    MemLp id 2 (totalLinkTravelTimeLaw τc B cmax δ σEff) := by
  rw [totalLinkTravelTimeLaw_def]
  refine (memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable (by fun_prop)).2 ?_
  exact (memLp_const τc).sup (memLp_two_id_queueDelayIGLaw B cmax δ σEff)

/-- Lower expectation bound $\max\{\tau_c, B / (c_{\max} - \delta)\} \le \mathbb{E}[T]$ under
`totalLinkTravelTimeLaw` for $B > 0$, $\delta < c_{\max}$, and $\sigma_{\mathrm{eff}} > 0$. -/
theorem max_le_integral_id_totalLinkTravelTimeLaw {B cmax δ σEff : ℝ} (hB : 0 < B)
    (hδ : δ < cmax) (hσ : 0 < σEff) (τc : ℝ) :
    max τc (B / (cmax - δ)) ≤ ∫ x, x ∂totalLinkTravelTimeLaw τc B cmax δ σEff := by
  have : IsProbabilityMeasure (queueDelayIGLaw B cmax δ σEff) :=
    isProbabilityMeasure_queueDelayIGLaw hB hδ hσ
  have hint : Integrable id (queueDelayIGLaw B cmax δ σEff) :=
    (memLp_two_id_queueDelayIGLaw B cmax δ σEff).integrable one_le_two
  rw [totalLinkTravelTimeLaw_def, integral_map (by fun_prop) (by fun_prop),
    ← integral_id_queueDelayIGLaw hB hδ hσ]
  exact max_le_integral_totalLinkTravelTime τc hint

/-- Upper expectation bound $\mathbb{E}[T] \le \tau_c + B / (c_{\max} - \delta)$ under
`totalLinkTravelTimeLaw` for $\tau_c \ge 0$, $B > 0$, $\delta < c_{\max}$, and
$\sigma_{\mathrm{eff}} > 0$. -/
theorem integral_id_totalLinkTravelTimeLaw_le_add {τc B cmax δ σEff : ℝ} (hτc : 0 ≤ τc)
    (hB : 0 < B) (hδ : δ < cmax) (hσ : 0 < σEff) :
    ∫ x, x ∂totalLinkTravelTimeLaw τc B cmax δ σEff ≤ τc + B / (cmax - δ) := by
  have : IsProbabilityMeasure (queueDelayIGLaw B cmax δ σEff) :=
    isProbabilityMeasure_queueDelayIGLaw hB hδ hσ
  have hint : Integrable id (queueDelayIGLaw B cmax δ σEff) :=
    (memLp_two_id_queueDelayIGLaw B cmax δ σEff).integrable one_le_two
  have hae_nn : ∀ᵐ x ∂queueDelayIGLaw B cmax δ σEff, 0 ≤ id x := by
    rw [queueDelayIGLaw_def]
    exact (TauCeti.Probability.ae_pos_inverseGaussianMeasure _ _).mono fun _ hx ↦ hx.le
  rw [totalLinkTravelTimeLaw_def, integral_map (by fun_prop) (by fun_prop),
    ← integral_id_queueDelayIGLaw hB hδ hσ]
  exact integral_totalLinkTravelTime_le_add hτc hae_nn hint

/-- Variance contraction bound $\mathrm{Var}(T) \le B \sigma_{\mathrm{eff}}^2 /
(c_{\max} - \delta)^3$ under `totalLinkTravelTimeLaw` for $B > 0$, $\delta < c_{\max}$, and
$\sigma_{\mathrm{eff}} > 0$. -/
theorem variance_id_totalLinkTravelTimeLaw_le {B cmax δ σEff : ℝ} (hB : 0 < B) (hδ : δ < cmax)
    (hσ : 0 < σEff) (τc : ℝ) :
    variance id (totalLinkTravelTimeLaw τc B cmax δ σEff) ≤
      B * σEff ^ 2 / (cmax - δ) ^ 3 := by
  have : IsProbabilityMeasure (queueDelayIGLaw B cmax δ σEff) :=
    isProbabilityMeasure_queueDelayIGLaw hB hδ hσ
  rw [totalLinkTravelTimeLaw_def, variance_map aemeasurable_id (by fun_prop),
    ← variance_id_queueDelayIGLaw hB hδ hσ]
  exact variance_totalLinkTravelTime_le τc (memLp_two_id_queueDelayIGLaw B cmax δ σEff)

end TotalLinkTravelTime

/-! ### 2. Feedback Metering Law, Speed-Limit Clamping, and Kinematic FIFO -/

section MeteringAndFifo

/-- Proportional queue-feedback upstream metering rate $q_m = \min\{d, C - K S\}$ for arrival
demand $d$, bottleneck capacity $C$, feedback gain $K$, and downstream queue length $S$. -/
def feedbackMeteringRate (d C K S : ℝ) : ℝ :=
  min d (C - K * S)

lemma feedbackMeteringRate_def :
    feedbackMeteringRate = fun d C K S ↦ min d (C - K * S) :=
  rfl

@[simp, grind =]
lemma feedbackMeteringRate_apply (d C K S : ℝ) :
    feedbackMeteringRate d C K S = min d (C - K * S) :=
  rfl

/-- `feedbackMeteringRate` never exceeds arrival demand $d$. -/
theorem feedbackMeteringRate_le_demand (d C K S : ℝ) :
    feedbackMeteringRate d C K S ≤ d :=
  min_le_left d (C - K * S)

/-- `feedbackMeteringRate` never exceeds the queue-adjusted discharge target $C - K S$. -/
theorem feedbackMeteringRate_le_capacity_sub (d C K S : ℝ) :
    feedbackMeteringRate d C K S ≤ C - K * S :=
  min_le_right d (C - K * S)

/-- Antitonicity of `feedbackMeteringRate` in the feedback gain $K$ when downstream queue length
$S \ge 0$: larger feedback gain induces deeper metering restriction. -/
theorem feedbackMeteringRate_antitone_gain {S K₁ K₂ : ℝ} (hS : 0 ≤ S) (hK : K₁ ≤ K₂)
    (d C : ℝ) :
    feedbackMeteringRate d C K₂ S ≤ feedbackMeteringRate d C K₁ S := by
  rw [feedbackMeteringRate_apply, feedbackMeteringRate_apply]
  exact min_le_min_left d (sub_le_sub_left (mul_le_mul_of_nonneg_right hK hS) C)

/-- Unthrottled regime: when arrival demand $d$ does not exceed $C - K S$, `feedbackMeteringRate`
admits the full arrival demand $d$. -/
theorem feedbackMeteringRate_eq_demand_of_le {d C K S : ℝ} (hd : d ≤ C - K * S) :
    feedbackMeteringRate d C K S = d := by
  rw [feedbackMeteringRate_apply, min_eq_left hd]

/-- Under a capped capacity $C = \min\{\widetilde{C}, c_{\max}\}$ with nonnegative gain $K \ge 0$
and nonnegative queue length $S \ge 0$, `feedbackMeteringRate` never exceeds the bottleneck cap
$c_{\max}$. -/
theorem feedbackMeteringRate_capped_le_cmax {C cTilde cmax K S : ℝ} (hC : C = min cTilde cmax)
    (hK : 0 ≤ K) (hS : 0 ≤ S) (d : ℝ) :
    feedbackMeteringRate d C K S ≤ cmax :=
  calc feedbackMeteringRate d C K S
      ≤ C - K * S := feedbackMeteringRate_le_capacity_sub d C K S
    _ ≤ C := sub_le_self C (mul_nonneg hK hS)
    _ ≤ cmax := hC ▸ min_le_right cTilde cmax

/-- Posted variable speed limit clamped to $[v_{\min}, v_f]$, displaying the free-flow speed $v_f$
whenever arrival demand $d$ does not exceed the metering rate $q_m$ ($d \le q_m$). -/
def clampedPostedSpeed (vmin vf d qm vRaw : ℝ) : ℝ :=
  if d ≤ qm then vf else max vmin (min vf vRaw)

lemma clampedPostedSpeed_def :
    clampedPostedSpeed = fun vmin vf d qm vRaw ↦ if d ≤ qm then vf else max vmin (min vf vRaw) :=
  rfl

@[simp, grind =]
lemma clampedPostedSpeed_apply (vmin vf d qm vRaw : ℝ) :
    clampedPostedSpeed vmin vf d qm vRaw = if d ≤ qm then vf else max vmin (min vf vRaw) :=
  rfl

/-- Unthrottled display rule: when $d \le q_m$, the sign displays free-flow speed $v_f$. -/
theorem clampedPostedSpeed_eq_vf_of_le {d qm : ℝ} (hd : d ≤ qm) (vmin vf vRaw : ℝ) :
    clampedPostedSpeed vmin vf d qm vRaw = vf := by
  rw [clampedPostedSpeed_apply, ite_eq_left hd]

/-- Whenever $v_{\min} \le v_f$, `clampedPostedSpeed` lies in $[v_{\min}, v_f]$ for all demands,
metering rates, and raw speed targets. -/
theorem clampedPostedSpeed_bounds {vmin vf : ℝ} (hv : vmin ≤ vf) (d qm vRaw : ℝ) :
    vmin ≤ clampedPostedSpeed vmin vf d qm vRaw ∧ clampedPostedSpeed vmin vf d qm vRaw ≤ vf := by
  rw [clampedPostedSpeed_apply]
  split_ifs
  · exact ⟨hv, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le hv (min_le_left _ _)⟩

/-- Induced cruise-time bounds for `clampedPostedSpeed`: when $0 \le l$ and $0 < v_{\min} \le v_f$,
the cruise travel time lies in $[l / v_f, l / v_{\min}]$. -/
theorem cruiseTravelTime_clampedPostedSpeed_bounds {l vmin vf : ℝ} (hl : 0 ≤ l)
    (hvmin : 0 < vmin) (hv : vmin ≤ vf) (d qm vRaw : ℝ) :
    cruiseTravelTime l vf ≤ cruiseTravelTime l (clampedPostedSpeed vmin vf d qm vRaw) ∧
      cruiseTravelTime l (clampedPostedSpeed vmin vf d qm vRaw) ≤ cruiseTravelTime l vmin := by
  obtain ⟨hlow, hhigh⟩ := clampedPostedSpeed_bounds hv d qm vRaw
  exact ⟨cruiseTravelTime_antitone_speed hl (hvmin.trans_le hlow) hhigh,
    cruiseTravelTime_antitone_speed hl hvmin hlow⟩

/-- Single-step kinematic first-in-first-out (FIFO) condition
$l / v_{\mathrm{curr}} - \Delta t \le l / v_{\mathrm{next}}$ preventing backward-moving entrance
shocks across time step $\Delta t$ on a corridor of length $l$. -/
def IsKinematicFifoStep (l dt vcCurr vcNext : ℝ) : Prop :=
  l / vcCurr - dt ≤ l / vcNext

lemma isKinematicFifoStep_def (l dt vcCurr vcNext : ℝ) :
    IsKinematicFifoStep l dt vcCurr vcNext = (l / vcCurr - dt ≤ l / vcNext) :=
  rfl

@[simp, grind =]
lemma isKinematicFifoStep_iff (l dt vcCurr vcNext : ℝ) :
    IsKinematicFifoStep l dt vcCurr vcNext ↔ l / vcCurr - dt ≤ l / vcNext :=
  Iff.rfl

/-- Arrival-time monotonicity characterization of `IsKinematicFifoStep`: a vehicle entering at
$t + \Delta t$ under speed $v_{\mathrm{next}}$ never arrives before a vehicle entering at $t$
under speed $v_{\mathrm{curr}}$. -/
theorem isKinematicFifoStep_iff_arrival_le (l dt vcCurr vcNext t : ℝ) :
    IsKinematicFifoStep l dt vcCurr vcNext ↔ t + l / vcCurr ≤ (t + dt) + l / vcNext := by
  rw [isKinematicFifoStep_iff]
  constructor <;> intro h <;> linarith

/-- Multi-step kinematic FIFO condition requiring `IsKinematicFifoStep` across every transition
$k \to k + 1$ ($k < N$) of an $N$-step horizon. -/
def IsKinematicFifoTrajectory (l dt : ℝ) (vc : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ k < N, IsKinematicFifoStep l dt (vc k) (vc (k + 1))

lemma isKinematicFifoTrajectory_def (l dt : ℝ) (vc : ℕ → ℝ) (N : ℕ) :
    IsKinematicFifoTrajectory l dt vc N = ∀ k < N, IsKinematicFifoStep l dt (vc k) (vc (k + 1)) :=
  rfl

@[simp, grind =]
lemma isKinematicFifoTrajectory_iff (l dt : ℝ) (vc : ℕ → ℝ) (N : ℕ) :
    IsKinematicFifoTrajectory l dt vc N ↔ ∀ k < N, IsKinematicFifoStep l dt (vc k) (vc (k + 1)) :=
  Iff.rfl

/-- Multi-step arrival-time monotonicity: under `IsKinematicFifoTrajectory l dt vc N`, the
link exit time $k \Delta t + l / v_c(k)$ is nondecreasing over $0 \le k_1 \le k_2 \le N$. -/
theorem arrival_le_of_isKinematicFifoTrajectory {l dt : ℝ} {vc : ℕ → ℝ} {N k₁ k₂ : ℕ}
    (hfifo : IsKinematicFifoTrajectory l dt vc N) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ N) :
    (k₁ : ℝ) * dt + l / vc k₁ ≤ (k₂ : ℝ) * dt + l / vc k₂ := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.eq_zero_of_le_zero hk₁₂
    exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hk₁₂ with rfl | hlt
    · exact le_rfl
    · have hm₁ : k₁ ≤ m := Nat.lt_succ_iff.mp hlt
      have hmN : m < N := Nat.lt_of_succ_le hk₂
      have hprev := ih hm₁ hmN.le
      have hstep := (isKinematicFifoStep_iff_arrival_le l dt (vc m) (vc (m + 1))
        ((m : ℝ) * dt)).mp (hfifo m hmN)
      have hcast : ((m + 1 : ℕ) : ℝ) * dt = (m : ℝ) * dt + dt := by push_cast; ring
      linarith

/-- Inverse-speed (pace) reformulation of `IsKinematicFifoStep`: writing $w = v_c^{-1}$, the
kinematic FIFO condition becomes the linear inequality $l w_{\mathrm{curr}} - \Delta t \le
l w_{\mathrm{next}}$. -/
theorem isKinematicFifoStep_iff_pace (l dt vcCurr vcNext : ℝ) :
    IsKinematicFifoStep l dt vcCurr vcNext ↔ l * vcCurr⁻¹ - dt ≤ l * vcNext⁻¹ := by
  simp only [isKinematicFifoStep_iff, div_eq_mul_inv]

/-- Clearing positive speeds in `IsKinematicFifoStep`: for $v_{\mathrm{curr}} > 0$ and
$v_{\mathrm{next}} > 0$, `IsKinematicFifoStep l dt vcCurr vcNext` is equivalent to the bilinear
inequality $(l - \Delta t\,v_{\mathrm{curr}}) v_{\mathrm{next}} \le l v_{\mathrm{curr}}$. -/
theorem isKinematicFifoStep_iff_mul_le {vcCurr vcNext : ℝ} (hCurr : 0 < vcCurr)
    (hNext : 0 < vcNext) (l dt : ℝ) :
    IsKinematicFifoStep l dt vcCurr vcNext ↔ (l - dt * vcCurr) * vcNext ≤ l * vcCurr := by
  have hsub : l / vcCurr - dt = (l - dt * vcCurr) / vcCurr := by field_simp [hCurr.ne']
  rw [isKinematicFifoStep_iff, hsub, div_le_div_iff₀ hCurr hNext]

/-- Equivalence between speed box bounds $v_c \in [v_{\min}, v_f]$ and inverse-speed (pace) linear
box bounds $v_c^{-1} \in [v_f^{-1}, v_{\min}^{-1}]$ for positive speeds. -/
theorem mem_Icc_inv_iff_of_pos {vmin vf vc : ℝ} (hvmin : 0 < vmin) (hvf : 0 < vf) (hvc : 0 < vc) :
    vc ∈ Set.Icc vmin vf ↔ vc⁻¹ ∈ Set.Icc vf⁻¹ vmin⁻¹ := by
  simp only [Set.mem_Icc, inv_le_inv₀ hvc hvmin, inv_le_inv₀ hvf hvc, and_comm]

/-- Convexity of the multi-step kinematic FIFO constraint set in inverse-speed (pace) coordinates
$w \in \mathbb{R}^{N+1}$. -/
theorem convex_paceFifoSet (l dt : ℝ) (N : ℕ) :
    Convex ℝ {w : Fin (N + 1) → ℝ | ∀ k : Fin N, l * w k.castSucc - dt ≤ l * w k.succ} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab k
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw₁ hw₂ ⊢
  have h1 := mul_le_mul_of_nonneg_left (hw₁ k) ha
  have h2 := mul_le_mul_of_nonneg_left (hw₂ k) hb
  have hdt : (a + b) * dt = dt := by rw [hab, one_mul]
  linarith

end MeteringAndFifo

/-! ### 3. Discrete-Horizon Stochastic MPC Cost and Gain-Grid Optimization -/

section DiscreteSmpc

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Discrete-horizon stochastic MPC cost functional
$\sum_{k=0}^{N-1} d_k\,\bigl(\alpha\,\mathbb{E}_P[T_k] + (1 - \alpha)\,\mathrm{Std}_P(T_k)\bigr)
\,\Delta t$. -/
def discreteHorizonSmpcCost (α dt : ℝ) (N : ℕ) (d : Fin N → ℝ) (T : Fin N → Ω → ℝ)
    (P : Measure Ω) : ℝ :=
  ∑ k, d k * travelReliabilityCost α (T k) P * dt

lemma discreteHorizonSmpcCost_def (α dt : ℝ) (N : ℕ) (d : Fin N → ℝ) (T : Fin N → Ω → ℝ)
    (P : Measure Ω) :
    discreteHorizonSmpcCost α dt N d T P =
      ∑ k, d k * travelReliabilityCost α (T k) P * dt :=
  rfl

@[simp, grind =]
lemma discreteHorizonSmpcCost_apply (α dt : ℝ) (N : ℕ) (d : Fin N → ℝ) (T : Fin N → Ω → ℝ)
    (P : Measure Ω) :
    discreteHorizonSmpcCost α dt N d T P =
      ∑ k, d k * travelReliabilityCost α (T k) P * dt :=
  rfl

/-- Convexity of `discreteHorizonSmpcCost` on the $N$-step $L^2(P)$ travel-time cone whenever
$\alpha \le 1$, $\Delta t \ge 0$, and demands $d_k \ge 0$. -/
theorem convexOn_discreteHorizonSmpcCost {P : Measure Ω} [IsProbabilityMeasure P] {α dt : ℝ}
    (hα : α ≤ 1) (hdt : 0 ≤ dt) {N : ℕ} {d : Fin N → ℝ} (hd : ∀ k, 0 ≤ d k) :
    ConvexOn ℝ {T : Fin N → Ω → ℝ | ∀ k, MemLp (T k) 2 P}
      (fun T ↦ discreteHorizonSmpcCost α dt N d T P) := by
  refine ⟨?_, fun T₁ hT₁ T₂ hT₂ a b ha hb hab ↦ ?_⟩
  · intro T₁ hT₁ T₂ hT₂ a b _ _ _ k
    exact ((hT₁ k).const_mul a).add ((hT₂ k).const_mul b)
  · simp only [Set.mem_ofPred_eq] at hT₁ hT₂
    simp only [discreteHorizonSmpcCost_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hstep := travelReliabilityCost_convex hα ha (by linarith) (hT₁ k) (hT₂ k)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hstep (hd k)) hdt
    change d k * travelReliabilityCost α (fun ω ↦ a * T₁ k ω + (1 - a) * T₂ k ω) P * dt ≤ _
    linarith

/-- Two-profile convexity inequality for `discreteHorizonSmpcCost` when $\alpha \le 1$,
$\Delta t \ge 0$, $d_k \ge 0$, and $T_1(k), T_2(k) \in L^2(P)$ for every step $k$. -/
theorem discreteHorizonSmpcCost_convex {P : Measure Ω} [IsProbabilityMeasure P] {α dt s : ℝ}
    (hα : α ≤ 1) (hdt : 0 ≤ dt) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {N : ℕ} {d : Fin N → ℝ}
    (hd : ∀ k, 0 ≤ d k) {T₁ T₂ : Fin N → Ω → ℝ}
    (hT₁ : ∀ k, MemLp (T₁ k) 2 P) (hT₂ : ∀ k, MemLp (T₂ k) 2 P) :
    discreteHorizonSmpcCost α dt N d (fun k ω ↦ s * T₁ k ω + (1 - s) * T₂ k ω) P ≤
      s * discreteHorizonSmpcCost α dt N d T₁ P +
        (1 - s) * discreteHorizonSmpcCost α dt N d T₂ P :=
  (convexOn_discreteHorizonSmpcCost hα hdt hd).2 hT₁ hT₂ hs0 (sub_nonneg.mpr hs1) (by ring)

/-- Discrete-horizon stochastic MPC cost evaluated directly on the inverse-Gaussian pushforward
laws `totalLinkTravelTimeLaw (τc k) (B k) cmax δ σEff` across steps $k \in \{0, \dots, N - 1\}$. -/
def smpcGainCost (α dt cmax δ σEff : ℝ) (N : ℕ) (d τc B : Fin N → ℝ) : ℝ :=
  ∑ k, d k * travelReliabilityCost α id (totalLinkTravelTimeLaw (τc k) (B k) cmax δ σEff) * dt

lemma smpcGainCost_def (α dt cmax δ σEff : ℝ) (N : ℕ) (d τc B : Fin N → ℝ) :
    smpcGainCost α dt cmax δ σEff N d τc B =
      ∑ k, d k * travelReliabilityCost α id (totalLinkTravelTimeLaw (τc k) (B k) cmax δ σEff) *
        dt :=
  rfl

@[simp, grind =]
lemma smpcGainCost_apply (α dt cmax δ σEff : ℝ) (N : ℕ) (d τc B : Fin N → ℝ) :
    smpcGainCost α dt cmax δ σEff N d τc B =
      ∑ k, d k * travelReliabilityCost α id (totalLinkTravelTimeLaw (τc k) (B k) cmax δ σEff) *
        dt :=
  rfl

/-- Explicit two-sided analytical bounds on `smpcGainCost` from the inverse-Gaussian queue-delay
moments and 1-Lipschitz variance contraction of $\max\{\tau_c(k), \tau_q(k)\}$. -/
theorem smpcGainCost_bounds {α dt cmax δ σEff : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hdt : 0 ≤ dt)
    (hδ : δ < cmax) (hσ : 0 < σEff) {N : ℕ} {d τc B : Fin N → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hτc : ∀ k, 0 ≤ τc k) (hB : ∀ k, 0 < B k) :
    (∑ k, d k * (α * max (τc k) (B k / (cmax - δ))) * dt) ≤
        smpcGainCost α dt cmax δ σEff N d τc B ∧
      smpcGainCost α dt cmax δ σEff N d τc B ≤
        ∑ k, d k *
          (α * (τc k + B k / (cmax - δ)) +
            (1 - α) * Real.sqrt (B k * σEff ^ 2 / (cmax - δ) ^ 3)) * dt := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  rw [smpcGainCost_apply]
  constructor
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmean_lb := max_le_integral_id_totalLinkTravelTimeLaw (hB k) hδ hσ (τc k)
    have hrel : α * max (τc k) (B k / (cmax - δ)) ≤
        travelReliabilityCost α id (totalLinkTravelTimeLaw (τc k) (B k) cmax δ σEff) := by
      rw [travelReliabilityCost_apply]; simp only [id_eq]
      have hstd_nn : 0 ≤ (1 - α) * Real.sqrt
          (variance id (totalLinkTravelTimeLaw (τc k) (B k) cmax δ σEff)) :=
        mul_nonneg h1α (Real.sqrt_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hmean_lb hα0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrel (hd k)) hdt
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmean_ub := integral_id_totalLinkTravelTimeLaw_le_add (hτc k) (hB k) hδ hσ
    have hstd_ub : Real.sqrt (variance id (totalLinkTravelTimeLaw (τc k) (B k) cmax δ σEff)) ≤
        Real.sqrt (B k * σEff ^ 2 / (cmax - δ) ^ 3) :=
      Real.sqrt_le_sqrt (variance_id_totalLinkTravelTimeLaw_le (hB k) hδ hσ (τc k))
    have hrel : travelReliabilityCost α id (totalLinkTravelTimeLaw (τc k) (B k) cmax δ σEff) ≤
        α * (τc k + B k / (cmax - δ)) +
          (1 - α) * Real.sqrt (B k * σEff ^ 2 / (cmax - δ) ^ 3) := by
      rw [travelReliabilityCost_apply]; simp only [id_eq]
      linarith [mul_le_mul_of_nonneg_left hmean_ub hα0, mul_le_mul_of_nonneg_left hstd_ub h1α]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrel (hd k)) hdt

/-- Uniform candidate feedback-gain grid of $n$ points on $[K_{\min}, K_{\max}]$: empty for
$n = 0$, $\{K_{\min}\}$ for $n = 1$, and $\{K_{\min} + \frac{i}{n - 1}(K_{\max} - K_{\min}) :
0 \le i < n\}$ for $n \ge 2$. -/
def uniformGainGrid (Kmin Kmax : ℝ) : ℕ → Finset ℝ
  | 0 => ∅
  | 1 => {Kmin}
  | m + 2 =>
    (Finset.range (m + 2)).image
      (fun i : ℕ ↦ Kmin + ((i : ℝ) / ((m + 1 : ℕ) : ℝ)) * (Kmax - Kmin))

lemma uniformGainGrid_def (Kmin Kmax : ℝ) :
    uniformGainGrid Kmin Kmax = fun
      | 0 => ∅
      | 1 => {Kmin}
      | m + 2 =>
        (Finset.range (m + 2)).image
          (fun i : ℕ ↦ Kmin + ((i : ℝ) / ((m + 1 : ℕ) : ℝ)) * (Kmax - Kmin)) :=
  rfl

@[simp, grind =]
lemma uniformGainGrid_zero (Kmin Kmax : ℝ) :
    uniformGainGrid Kmin Kmax 0 = ∅ :=
  rfl

@[simp, grind =]
lemma uniformGainGrid_one (Kmin Kmax : ℝ) :
    uniformGainGrid Kmin Kmax 1 = {Kmin} :=
  rfl

@[simp, grind =]
lemma uniformGainGrid_add_two (Kmin Kmax : ℝ) (m : ℕ) :
    uniformGainGrid Kmin Kmax (m + 2) =
      (Finset.range (m + 2)).image
        (fun i : ℕ ↦ Kmin + ((i : ℝ) / ((m + 1 : ℕ) : ℝ)) * (Kmax - Kmin)) :=
  rfl

/-- `uniformGainGrid Kmin Kmax n` is nonempty whenever $n > 0$. -/
theorem uniformGainGrid_nonempty {n : ℕ} (hn : 0 < n) (Kmin Kmax : ℝ) :
    (uniformGainGrid Kmin Kmax n).Nonempty := by
  match n, hn with
  | 1, _ => simp
  | m + 2, _ => exact (Finset.nonempty_range_iff.mpr (by omega)).image _

/-- Every point of `uniformGainGrid Kmin Kmax n` lies in $[K_{\min}, K_{\max}]$ when
$K_{\min} \le K_{\max}$. -/
theorem mem_Icc_of_mem_uniformGainGrid {Kmin Kmax K : ℝ} {n : ℕ} (hKle : Kmin ≤ Kmax)
    (hmem : K ∈ uniformGainGrid Kmin Kmax n) :
    K ∈ Icc Kmin Kmax := by
  match n with
  | 0 => simp at hmem
  | 1 =>
    simp only [uniformGainGrid_one, Finset.mem_singleton] at hmem
    subst hmem
    exact ⟨le_rfl, hKle⟩
  | m + 2 =>
    simp only [uniformGainGrid_add_two, Finset.mem_image, Finset.mem_range] at hmem
    obtain ⟨i, hi, rfl⟩ := hmem
    have hden : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have hi_le : (i : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hi
    have hfrac0 : 0 ≤ (i : ℝ) / ((m + 1 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg i) hden.le
    have hfrac1 : (i : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hden).mpr hi_le
    have hdiff : 0 ≤ Kmax - Kmin := sub_nonneg.mpr hKle
    refine ⟨le_add_of_nonneg_right (mul_nonneg hfrac0 hdiff), ?_⟩
    have hmul : ((i : ℝ) / ((m + 1 : ℕ) : ℝ)) * (Kmax - Kmin) ≤ 1 * (Kmax - Kmin) :=
      mul_le_mul_of_nonneg_right hfrac1 hdiff
    linarith

/-- Exact cardinality of `uniformGainGrid Kmin Kmax n` when $K_{\min} < K_{\max}$. -/
theorem card_uniformGainGrid {Kmin Kmax : ℝ} (hKlt : Kmin < Kmax) (n : ℕ) :
    (uniformGainGrid Kmin Kmax n).card = n := by
  match n with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    rw [uniformGainGrid_add_two, Finset.card_image_of_injective, Finset.card_range]
    intro i j hij
    dsimp only at hij
    have hden : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiff : Kmax - Kmin ≠ 0 := (sub_pos.mpr hKlt).ne'
    have hdiv := mul_right_cancel₀ hdiff (add_left_cancel hij)
    have hcast : (i : ℝ) = (j : ℝ) := (div_left_inj₀ hden).mp hdiv
    exact Nat.cast_injective hcast

/-- Existence of an optimal feedback gain $K^\star$ minimizing `smpcGainCost` over any nonempty
finite candidate grid `grid : Finset ℝ`. -/
theorem exists_optimal_gain_smpcGainCost {grid : Finset ℝ} (hgrid : grid.Nonempty)
    (α dt cmax δ σEff : ℝ) (N : ℕ) (d : Fin N → ℝ) (τc B : ℝ → Fin N → ℝ) :
    ∃ Kstar ∈ grid, ∀ K ∈ grid,
      smpcGainCost α dt cmax δ σEff N d (τc Kstar) (B Kstar) ≤
        smpcGainCost α dt cmax δ σEff N d (τc K) (B K) :=
  grid.exists_min_image (fun K ↦ smpcGainCost α dt cmax δ σEff N d (τc K) (B K)) hgrid

/-- For $K_{\min} \le K_{\max}$ and $n > 0$ (in particular the 60-point candidate grid), any
gain-indexed horizon cost $J : \mathbb{R} \to \mathbb{R}$ attains its minimum over
`uniformGainGrid Kmin Kmax n` at an optimal feedback gain $K^\star \in [K_{\min}, K_{\max}]$. -/
theorem exists_optimal_gain_mem_uniformGainGrid {Kmin Kmax : ℝ} (hKle : Kmin ≤ Kmax)
    {n : ℕ} (hn : 0 < n) (J : ℝ → ℝ) :
    ∃ Kstar ∈ uniformGainGrid Kmin Kmax n,
      Kstar ∈ Icc Kmin Kmax ∧ ∀ K ∈ uniformGainGrid Kmin Kmax n, J Kstar ≤ J K := by
  obtain ⟨Kstar, hmem, hmin⟩ :=
    (uniformGainGrid Kmin Kmax n).exists_min_image J (uniformGainGrid_nonempty hn Kmin Kmax)
  exact ⟨Kstar, hmem, mem_Icc_of_mem_uniformGainGrid hKle hmem, hmin⟩

end DiscreteSmpc

/-! ### 4. Joint Calibrated Interstate 880N Corridor Non-Vacuity Synthesis -/

section CalibratedSynthesis

private lemma clippedStd_pos_calibrated_interval :
    0 < clippedStd (fun _ : ℝ ↦ (1 / 2 : ℝ)) 5 7 6 := by
  let φ : ℝ → ℝ := fun _ ↦ 1 / 2
  have hcont : ContinuousOn φ (Set.Icc 5 7) := continuousOn_const
  have hr : (6 : ℝ) ∈ Set.Icc 5 7 := by constructor <;> norm_num
  have hcdf : clippedCdf φ 5 6 = 1 / 2 := by
    rw [clippedCdf_apply]; simp only [φ, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hm1 : clippedUpperM1 φ 7 6 = 13 / 4 := by
    rw [clippedUpperM1_apply]
    have hfn : (fun x : ℝ ↦ x * φ x) = fun x ↦ (1 / 2 : ℝ) * x := by ext x; simp only [φ]; ring
    rw [hfn, intervalIntegral.integral_const_mul, integral_id]; norm_num
  have hm2 : clippedUpperM2 φ 7 6 = 127 / 6 := by
    rw [clippedUpperM2_apply]
    have hfn : (fun x : ℝ ↦ x ^ 2 * φ x) = fun x ↦ (1 / 2 : ℝ) * x ^ 2 := by
      ext x; simp only [φ]; ring
    rw [hfn, intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have hmean : clippedMean φ 5 7 6 = 25 / 4 := by
    rw [clippedMean_eq_add hcont hr, hcdf, hm1]; norm_num
  have hvar : clippedVar φ 5 7 6 = 5 / 48 := by
    rw [clippedVar_eq_sub hcont hr, hcdf, hm2, hmean]; norm_num
  rw [clippedStd_apply, hvar]; positivity

/-- Joint intended-domain non-vacuity synthesis on the calibrated Interstate 880N corridor
(`i880Diagram`, $l = 9.34\text{ km}$, $\Delta t = 1 / 60\text{ h}$,
$q_{\mathrm{bn}} = c_{\max} = 6240\text{ veh/h}$, $\Delta = 1 / 10$, $\kappa = 0.2\text{ min}^{-1}$,
$\sigma = 139.5$, $v_{\min} = 40\text{ km/h}$, $v_f = 112\text{ km/h}$, $\alpha = 3 / 4$,
$B = 500\text{ veh}$), verifying simultaneously:
1. Kinematic-wave admissibility of `i880Diagram` ($k_c = 70$, $Q(70) = 7840 > 6240$),
   prevention of the $10\%$ bottleneck capacity drop ($5616 < 6240$), posted-speed clamping in
   $[40, 112]$, and 1-minute kinematic FIFO feasibility on $l = 9.34\text{ km}$;
2. Multi-scenario (`Fin 3`) threshold-policy optimality and continuous (`[5, 7]`) scalar-cost
   differentiability at $\alpha = 3 / 4$;
3. Probability-measure well-posedness and stationary mean convergence $6240 - \delta \in (0, 6240)$
   of `cappedOULaw 0.2 6240 139.5 s 6240` as $s \to \infty$;
4. Square-integrable probability-measure well-posedness, strictly positive reliability cost,
   variance bound $\le 500 \cdot 139.5^2 / (6240 - \delta)^3$, and 60-point gain-grid minimizer
   existence for `totalLinkTravelTimeLaw (9.34 / 80) 500 6240 (cappedOUDriftLoss 139.5 0.2)
   139.5`. -/
theorem calibrated_i880_corridor_joint_synthesis :
    -- (1) Kinematic wave fundamental diagram, capacity drop, speed clamping, and FIFO on I-880N
    (i880Diagram.IsAdmissible ∧
      i880Diagram.critDensity = 70 ∧
      i880Diagram.flux 70 = 7840 ∧
      (6240 : ℝ) < i880Diagram.flux 70 ∧
      droppedCapacity 6240 (1 / 10) = 5616 ∧
      droppedCapacity 6240 (1 / 10) < 6240 ∧
      capacityDropFlux 6620 6240 6240 (1 / 10) <
        capacityDropFlux 6240 6240 6240 (1 / 10) ∧
      (∀ d qm vRaw, 40 ≤ clampedPostedSpeed 40 112 d qm vRaw ∧
        clampedPostedSpeed 40 112 d qm vRaw ≤ 112) ∧
      IsKinematicFifoStep 9.34 (1 / 60) 80 90) ∧
    -- (2) Multi-scenario (Fin 3) threshold policy & continuous ([5, 7]) scalar derivative
    ((let p : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
      let Tmin : Fin 3 → ℝ := ![5, 5.6, 6.4]
      ∃ (T : Fin 3 → ℝ) (jStar : Fin 4) (tStar : ℝ),
        (∀ i, Tmin i ≤ T i) ∧
        (∀ T', (∀ i, Tmin i ≤ T' i) →
          discreteReliabilityCost (3 / 4) p T ≤ discreteReliabilityCost (3 / 4) p T') ∧
        (∀ i : Fin 3, i.val < jStar.val → T i = tStar ∧ Tmin i < tStar) ∧
        (∀ i : Fin 3, jStar.val ≤ i.val → T i = Tmin i) ∧
        (∀ i : Fin 3, T i = max tStar (Tmin i)) ∧
        tStar = discreteMean p T - ((3 / 4) / (1 - 3 / 4)) * discreteStd p T) ∧
      (let φ : ℝ → ℝ := fun _ ↦ 1 / 2
       IsProbabilityMeasure (densityProbMeasure φ 5 7) ∧
        HasDerivAt (scalarReliabilityCost (3 / 4) φ 5 7)
          ((3 / 4) * clippedCdf φ 5 6 + (1 - 3 / 4) *
            ((6 - clippedMean φ 5 7 6) * clippedCdf φ 5 6) / clippedStd φ 5 7 6) 6)) ∧
    -- (3) Capped Ornstein–Uhlenbeck capacity law & long-horizon mean limit in (0, 6240)
    ((∀ s : ℝ, IsProbabilityMeasure (cappedOULaw 0.2 6240 139.5 s 6240)) ∧
      Tendsto (fun s ↦ ∫ x, x ∂cappedOULaw 0.2 6240 139.5 s 6240) atTop
        (nhds (6240 - cappedOUDriftLoss 139.5 0.2)) ∧
      6240 - cappedOUDriftLoss 139.5 0.2 ∈ Ioo (0 : ℝ) 6240) ∧
    -- (4) Total link travel-time law at B = 500, reliability positivity, variance bound & 60-grid
    (let μT := totalLinkTravelTimeLaw (9.34 / 80) 500 6240 (cappedOUDriftLoss 139.5 0.2) 139.5
     IsProbabilityMeasure μT ∧
      MemLp id 2 μT ∧
      0 < travelReliabilityCost (3 / 4) id μT ∧
      variance id μT ≤ 500 * 139.5 ^ 2 / (6240 - cappedOUDriftLoss 139.5 0.2) ^ 3 ∧
      (uniformGainGrid (1 / 100) (1 / 10) 60).card = 60) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨i880Diagram_isAdmissible, i880Diagram_critDensity,
      i880Diagram_flux_critDensity, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [i880Diagram_flux_critDensity]; norm_num
    · rw [droppedCapacity_apply]; norm_num
    · rw [droppedCapacity_apply]; norm_num
    · exact capacityDropFlux_congested_lt_metered (by norm_num) (by norm_num) (by norm_num)
    · intro d qm vRaw
      exact clampedPostedSpeed_bounds (by norm_num) d qm vRaw
    · rw [isKinematicFifoStep_iff]; norm_num
  · constructor
    · let p : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
      let Tmin : Fin 3 → ℝ := ![5, 5.6, 6.4]
      have hp : ∀ i : Fin 3, 0 < p i := by intro i; fin_cases i <;> norm_num [p]
      have hp1 : ∑ k : Fin 3, p k = 1 := by rw [Fin.sum_univ_three]; norm_num [p]
      have hmono : Monotone Tmin := by
        intro i j hij; have hv : i.val ≤ j.val := hij
        fin_cases i <;> fin_cases j <;> (dsimp only at hv ⊢; first | omega | norm_num [Tmin])
      obtain ⟨T, hfeas, hopt⟩ :=
        exists_discreteReliabilityCost_minimizer (α := 3 / 4) (by norm_num) (by norm_num) hp Tmin
      obtain ⟨jStar, tStar, hbelow, habove, hmax, htStar⟩ :=
        discreteOptimal_threshold_structure (by norm_num) (by norm_num) hp hp1 hmono hfeas hopt
      exact ⟨T, jStar, tStar, hfeas, hopt, hbelow, habove, hmax, htStar⟩
    · let φ : ℝ → ℝ := fun _ ↦ 1 / 2
      have hcont : ContinuousOn φ (Set.Icc 5 7) := continuousOn_const
      have hint1 : ∫ x in (5 : ℝ)..7, φ x = 1 := by
        simp only [φ, intervalIntegral.integral_const, smul_eq_mul]; norm_num
      refine ⟨isProbabilityMeasure_densityProbMeasure (by norm_num) hcont
        (fun _ _ ↦ by norm_num [φ]) hint1, ?_⟩
      exact hasDerivAt_scalarReliabilityCost (3 / 4) hcont (by constructor <;> norm_num)
        clippedStd_pos_calibrated_interval
  · refine ⟨fun _ ↦ inferInstance,
      tendsto_integral_id_cappedOULaw_atTop (by norm_num) (by norm_num) 6240 6240, ?_, ?_⟩
    · exact sub_pos.mpr cappedOUDriftLoss_calibrated_lt_cmax
    · have hδ_pos : 0 < cappedOUDriftLoss 139.5 0.2 := by rw [cappedOUDriftLoss_apply]; positivity
      linarith
  · dsimp only
    set μT := totalLinkTravelTimeLaw (9.34 / 80) 500 6240 (cappedOUDriftLoss 139.5 0.2) 139.5
    have hδ_lt : cappedOUDriftLoss 139.5 0.2 < 6240 := cappedOUDriftLoss_calibrated_lt_cmax
    refine ⟨isProbabilityMeasure_totalLinkTravelTimeLaw (by norm_num) hδ_lt (by norm_num) _,
      memLp_two_id_totalLinkTravelTimeLaw _ _ _ _ _, ?_,
      variance_id_totalLinkTravelTimeLaw_le (by norm_num) hδ_lt (by norm_num) _,
      card_uniformGainGrid (by norm_num) 60⟩
    rw [travelReliabilityCost_apply]; simp only [id_eq]
    have hmean_ge : (9.34 / 80 : ℝ) ≤ ∫ x, x ∂μT :=
      (le_max_left _ _).trans
        (max_le_integral_id_totalLinkTravelTimeLaw (by norm_num) hδ_lt (by norm_num) (9.34 / 80))
    have hstd_nn : 0 ≤ (1 - (3 / 4 : ℝ)) * Real.sqrt (variance id μT) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    linarith

end CalibratedSynthesis

end Papers.arxiv_2505_08059

end
