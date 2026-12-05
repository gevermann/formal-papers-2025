module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Puhalskii, "On tightness and exponential
   tightness in generalised Jackson networks", arXiv:2511.00873,
   https://arxiv.org/abs/2511.00873. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.SubstochasticRouting
public import PaperLib.Probability.Renewal.DelayedEquilibrium
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalised Jackson Network Model, Centered Primitives, and Conservation Identities

This module formalizes the stochastic primitives, conservation equations, stationary subcritical
predicate, and pathwise centered/resolvent identities for A. Puhalskii, *"On tightness and
exponential tightness in generalised Jackson networks"* (`arXiv:2511.00873`,
`\label{sec:introduction}` and `\label{sec:aux-results}`).

1. **Canonical network carrier**: `GeneralizedJacksonNetwork` packages exogenous interarrival
   delays `arrGap`, busy-time service delays `servGap`, fresh idle-start service variables
   `freshEta`, Bernoulli routing decisions `route : Fin K → ℕ → Ω → Fin (K + 1)`, queue
   lengths `Q`, and residual service times `V`, together with derived processes `A`, `S`,
   `busyTime`, `D`, `Phi`, rates `arrRate` / `servRate`, and routing matrix `routingMatrix`
   (`\eqref{eq:2}`, `\eqref{eq:1}`, `\eqref{eq:5}`).
2. **Stationary subcritical regime**: `IsStationarySubcriticalGJN` models a stationary
   subcritical network with equilibrium exogenous arrival excess delays, busy/idle service
   linkage, independent identically distributed increments, conservation, stationary `(Q, V)` laws,
   spectral radius `< 1`, and subcriticality $\hat{P}\lambda < \mu$, together with derived
   nonexplosion (`ae_tendsto_arrGap`, `ae_tendsto_servGap`), `ae_A_zero`, and
   `isSubstochasticRouting`.
3. **Centered primitives and resolvent bounds**: `centeredArr`, `centeredServ`, `centeredDep`,
   `centeredRoute`, `centeredQ`, `idleness`, `netInputIncrement`, `hatQ`, `lyapWeight`, and
   `oscillation`, proving `\eqref{eq:8}`, `\eqref{eq:9}`, and `\eqref{eq:16}` (`Q ≤ hatQ`).

## Source correspondence

* `\eqref{eq:2}`, `\eqref{eq:1}`, `\eqref{eq:5}` (`arxiv.tex` lines 306–320):
  `GeneralizedJacksonNetwork.A`, `S`, `busyTime`, `D`, `Phi`, and `conservation`.
* `\eqref{eq:8}`, `\eqref{eq:9}`, `\eqref{eq:16}` (`arxiv.tex` lines 537–602):
  `centeredQ_def`, `QVec_eq`, `QVec_sub_QVec_eq`, `hatQ_eq`, `hatQ_sub_hatQ_eq`, `Q_le_hatQ`.

## Formalization notes

See `Papers/arxiv-2511.00873/README.md` (`## Formalization Notes`),
`Papers/arxiv-2511.00873/ReflectionErrata.lean`, and
`Papers/arxiv-2511.00873/HatBoundErrata.lean` for analysis, counterexamples, and repaired
inequalities for `\eqref{eq:17}`, `\eqref{eq:15}`, `\eqref{eq:23}`, `\eqref{eq:4}`, and the
proof of `\eqref{eq:10}`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_00873

section NetworkDefinitions

/-- Canonical primitive and state processes of a $K$-station generalised Jackson network on
sample space `Ω`: exogenous interarrival delays `arrGap`, busy-time service delays `servGap`,
fresh idle-start service variables `freshEta`, Bernoulli routing decisions `route`, queue-length
processes `Q`, and residual service times `V`. -/
structure GeneralizedJacksonNetwork (K : ℕ) (Ω : Type*) where
  /-- Exogenous interarrival times (`arrGap k 0` is initial excess; `arrGap k (i + 1)` are
  subsequent interarrival gaps). -/
  arrGap : Fin K → ℕ → Ω → ℝ≥0
  /-- Busy-time service times (`servGap l 0` is initial service delay; `servGap l (i + 1)` are
  subsequent service durations). -/
  servGap : Fin K → ℕ → Ω → ℝ≥0
  /-- Fresh service variable used at `t = 0` when station `l` starts empty. -/
  freshEta : Fin K → Ω → ℝ≥0
  /-- Bernoulli routing indicator (`k.succ` routes to station `k`; `0` exits the network). -/
  route : Fin K → ℕ → Ω → Fin (K + 1)
  /-- Number of customers at each station at time `t ≥ 0`. -/
  Q : Fin K → ℝ≥0 → Ω → ℕ
  /-- Residual service time of the customer currently in service at each station (`0` if empty). -/
  V : Fin K → ℝ≥0 → Ω → ℝ≥0

namespace GeneralizedJacksonNetwork

variable {K : ℕ} {Ω : Type*} (net : GeneralizedJacksonNetwork K Ω)

/-- Cumulative exogenous arrival count $A_k(t)$ at station $k$ by time $t \ge 0$. -/
def A (k : Fin K) (t : ℝ≥0) (ω : Ω) : ℕ :=
  renewalCountNat (net.arrGap k) t ω

/-- Pointwise evaluation of `GeneralizedJacksonNetwork.A`. -/
@[simp, grind =]
lemma A_apply (k : Fin K) (t : ℝ≥0) (ω : Ω) :
    net.A k t ω = renewalCountNat (net.arrGap k) t ω := rfl

/-- Cumulative service completion count $S_l(u)$ at station $l$ during $u \ge 0$ busy time. -/
def S (l : Fin K) (u : ℝ≥0) (ω : Ω) : ℕ :=
  renewalCountNat (net.servGap l) u ω

/-- Pointwise evaluation of `GeneralizedJacksonNetwork.S`. -/
@[simp, grind =]
lemma S_apply (l : Fin K) (u : ℝ≥0) (ω : Ω) :
    net.S l u ω = renewalCountNat (net.servGap l) u ω := rfl

/-- Cumulative busy time $B_k(t) = \int_0^t \mathbf{1}_{\{Q_k(s) > 0\}}\,\mathrm{d}s$. -/
def busyTime (k : Fin K) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (∫ s in (0 : ℝ)..(t : ℝ), if 0 < net.Q k s.toNNReal ω then (1 : ℝ) else 0).toNNReal

/-- Unfolding equation for `GeneralizedJacksonNetwork.busyTime`. -/
lemma busyTime_def (k : Fin K) (t : ℝ≥0) (ω : Ω) :
    net.busyTime k t ω =
      (∫ s in (0 : ℝ)..(t : ℝ), if 0 < net.Q k s.toNNReal ω then (1 : ℝ) else 0).toNNReal := rfl

/-- Cumulative departure count $D_k(t) = S_k(B_k(t))$ from station $k$ by time $t \ge 0$. -/
def D (k : Fin K) (t : ℝ≥0) (ω : Ω) : ℕ :=
  net.S k (net.busyTime k t ω) ω

/-- Pointwise evaluation of `GeneralizedJacksonNetwork.D`. -/
@[simp, grind =]
lemma D_apply (k : Fin K) (t : ℝ≥0) (ω : Ω) :
    net.D k t ω = net.S k (net.busyTime k t ω) ω := rfl

/-- Bernoulli routing cumulative count
$\Phi_{lk}(m) = \sum_{i=0}^{m-1} \mathbf{1}_{\{\zeta_l^{(i)} = k + 1\}}$. -/
def Phi (l k : Fin K) (m : ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range m, if net.route l i ω = k.succ then 1 else 0

/-- Pointwise evaluation of `GeneralizedJacksonNetwork.Phi`. -/
@[simp, grind =]
lemma Phi_apply (l k : Fin K) (m : ℕ) (ω : Ω) :
    net.Phi l k m ω = ∑ i ∈ Finset.range m, if net.route l i ω = k.succ then 1 else 0 := rfl

/-- Zero-count identity $\Phi_{lk}(0) = 0$. -/
lemma Phi_zero (l k : Fin K) (ω : Ω) : net.Phi l k 0 ω = 0 := by simp

/-- Monotonicity of $\Phi_{lk}(m)$ in `m`. -/
lemma Phi_mono (l k : Fin K) (ω : Ω) : Monotone fun m ↦ net.Phi l k m ω := by
  intro a b hab
  simp only [Phi_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ Nat.zero_le _

/-- Upper bound $\Phi_{lk}(m) \le m$. -/
lemma Phi_le (l k : Fin K) (m : ℕ) (ω : Ω) : net.Phi l k m ω ≤ m := by
  calc net.Phi l k m ω ≤ ∑ _ ∈ Finset.range m, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs <;> decide
    _ = m := by simp

/-- Exogenous arrival rate $\lambda_k = (\mathbb{E}[\xi_k])^{-1}$ under measure `P`. -/
def arrRate [MeasurableSpace Ω] (P : Measure Ω) (k : Fin K) : ℝ :=
  (∫ ω, (net.arrGap k 1 ω : ℝ) ∂P)⁻¹

/-- Definitional equation for `GeneralizedJacksonNetwork.arrRate`. -/
lemma arrRate_def [MeasurableSpace Ω] (P : Measure Ω) (k : Fin K) :
    net.arrRate P k = (∫ ω, (net.arrGap k 1 ω : ℝ) ∂P)⁻¹ := rfl

/-- Service rate $\mu_l = (\mathbb{E}[\eta_l])^{-1}$ under measure `P`. -/
def servRate [MeasurableSpace Ω] (P : Measure Ω) (l : Fin K) : ℝ :=
  (∫ ω, (net.servGap l 1 ω : ℝ) ∂P)⁻¹

/-- Definitional equation for `GeneralizedJacksonNetwork.servRate`. -/
lemma servRate_def [MeasurableSpace Ω] (P : Measure Ω) (l : Fin K) :
    net.servRate P l = (∫ ω, (net.servGap l 1 ω : ℝ) ∂P)⁻¹ := rfl

/-- Routing matrix $P_{lk} = \mathbf{P}(\zeta_l^{(0)} = k + 1)$ under measure `P`. -/
def routingMatrix [MeasurableSpace Ω] (P : Measure Ω) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun l k ↦ P.real {ω | net.route l 0 ω = k.succ}

/-- Entrywise evaluation of `GeneralizedJacksonNetwork.routingMatrix`. -/
@[simp, grind =]
lemma routingMatrix_apply [MeasurableSpace Ω] (P : Measure Ω) (l k : Fin K) :
    net.routingMatrix P l k = P.real {ω | net.route l 0 ω = k.succ} := rfl

section BusyTimeLemmas

/-- Busy time vanishes at `t = 0`. -/
@[simp]
lemma busyTime_zero (k : Fin K) (ω : Ω) : net.busyTime k 0 ω = 0 := by
  simp [busyTime_def]

private lemma intervalIntegrable_busyIndicator {k : Fin K} {ω : Ω}
    (hQ : Measurable fun s : ℝ≥0 ↦ net.Q k s ω) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ if 0 < net.Q k s.toNNReal ω then (1 : ℝ) else 0)
      volume a b := by
  have hmeas : Measurable fun s : ℝ ↦ if 0 < net.Q k s.toNNReal ω then (1 : ℝ) else 0 := by
    have hcomp : Measurable fun s : ℝ ↦ net.Q k s.toNNReal ω :=
      hQ.comp continuous_real_toNNReal.measurable
    exact Measurable.ite (measurableSet_lt measurable_const hcomp) measurable_const measurable_const
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmeas.aestronglyMeasurable ?_
  refine ae_of_all _ fun s ↦ ?_
  by_cases h : 0 < net.Q k s.toNNReal ω <;> simp [h]

/-- Real coercion of `busyTime` equals the interval integral on `[0, t]`. -/
lemma coe_busyTime (k : Fin K) (ω : Ω) (t : ℝ≥0) :
    (net.busyTime k t ω : ℝ) =
      ∫ s in (0 : ℝ)..(t : ℝ), if 0 < net.Q k s.toNNReal ω then (1 : ℝ) else 0 := by
  have hint : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), if 0 < net.Q k s.toNNReal ω then (1 : ℝ) else 0 := by
    refine intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦ ?_
    split_ifs <;> norm_num
  simpa [busyTime_def] using Real.coe_toNNReal _ hint

/-- For any `a, b : ℝ≥0`, the busy-time difference equals the interval integral on `[a, b]`. -/
lemma coe_busyTime_sub {k : Fin K} {ω : Ω} (hQ : Measurable fun s : ℝ≥0 ↦ net.Q k s ω)
    (a b : ℝ≥0) :
    (net.busyTime k b ω : ℝ) - (net.busyTime k a ω : ℝ) =
      ∫ s in (a : ℝ)..(b : ℝ), if 0 < net.Q k s.toNNReal ω then (1 : ℝ) else 0 := by
  rw [net.coe_busyTime k ω b, net.coe_busyTime k ω a, sub_eq_iff_eq_add']
  exact (intervalIntegral.integral_add_adjacent_intervals
    (net.intervalIntegrable_busyIndicator hQ 0 (a : ℝ))
    (net.intervalIntegrable_busyIndicator hQ (a : ℝ) (b : ℝ))).symm

/-- Cumulative busy time is nondecreasing in `t`. -/
lemma busyTime_mono {k : Fin K} {ω : Ω} (hQ : Measurable fun s : ℝ≥0 ↦ net.Q k s ω) :
    Monotone fun t ↦ net.busyTime k t ω := by
  intro a b hab
  rw [← NNReal.coe_le_coe, ← sub_nonneg, net.coe_busyTime_sub hQ a b]
  exact intervalIntegral.integral_nonneg hab fun s _ ↦ by
    by_cases h : 0 < net.Q k s.toNNReal ω <;> simp [h]

/-- Cumulative busy time satisfies $B_k(t) \le t$. -/
lemma busyTime_le {k : Fin K} {ω : Ω} (hQ : Measurable fun s : ℝ≥0 ↦ net.Q k s ω) (t : ℝ≥0) :
    net.busyTime k t ω ≤ t := by
  rw [← NNReal.coe_le_coe, net.coe_busyTime k ω t]
  have hbound : ∫ s in (0 : ℝ)..(t : ℝ),
      (if 0 < net.Q k s.toNNReal ω then (1 : ℝ) else 0) ≤
        ∫ _ in (0 : ℝ)..(t : ℝ), (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on t.coe_nonneg
      (net.intervalIntegrable_busyIndicator hQ 0 (t : ℝ)) intervalIntegrable_const
      fun s _ ↦ ?_
    split_ifs <;> norm_num
  simpa using hbound

/-- Lipschitz increment bound $B_k(b) - B_k(a) \le b - a$ for $a \le b$. -/
lemma busyTime_sub_le {k : Fin K} {ω : Ω} (hQ : Measurable fun s : ℝ≥0 ↦ net.Q k s ω)
    {a b : ℝ≥0} (hab : a ≤ b) :
    (net.busyTime k b ω : ℝ) - (net.busyTime k a ω : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
  rw [net.coe_busyTime_sub hQ a b]
  have hle : (a : ℝ) ≤ (b : ℝ) := hab
  have hbound : ∫ s in (a : ℝ)..(b : ℝ),
      (if 0 < net.Q k s.toNNReal ω then (1 : ℝ) else 0) ≤
        ∫ _ in (a : ℝ)..(b : ℝ), (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hle
      (net.intervalIntegrable_busyIndicator hQ (a : ℝ) (b : ℝ)) intervalIntegrable_const
      fun s _ ↦ ?_
    split_ifs <;> norm_num
  simpa using hbound

end BusyTimeLemmas

section CenteredAndResolvent

variable [MeasurableSpace Ω] (P : Measure Ω)

/-- Centered exogenous arrival process $\overline{A}_k(t) = A_k(t) - \lambda_k t$. -/
def centeredArr (k : Fin K) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (net.A k t ω : ℝ) - net.arrRate P k * (t : ℝ)

/-- Pointwise evaluation of `centeredArr`. -/
@[simp, grind =]
lemma centeredArr_apply (k : Fin K) (t : ℝ≥0) (ω : Ω) :
    net.centeredArr P k t ω = (net.A k t ω : ℝ) - net.arrRate P k * (t : ℝ) := rfl

/-- Centered service process $\overline{S}_l(u) = S_l(u) - \mu_l u$. -/
def centeredServ (l : Fin K) (u : ℝ≥0) (ω : Ω) : ℝ :=
  (net.S l u ω : ℝ) - net.servRate P l * (u : ℝ)

/-- Pointwise evaluation of `centeredServ`. -/
@[simp, grind =]
lemma centeredServ_apply (l : Fin K) (u : ℝ≥0) (ω : Ω) :
    net.centeredServ P l u ω = (net.S l u ω : ℝ) - net.servRate P l * (u : ℝ) := rfl

/-- Centered departure process $\overline{D}_k(t) = \overline{S}_k(B_k(t))$. -/
def centeredDep (k : Fin K) (t : ℝ≥0) (ω : Ω) : ℝ :=
  net.centeredServ P k (net.busyTime k t ω) ω

/-- Pointwise evaluation of `centeredDep`. -/
@[simp, grind =]
lemma centeredDep_apply (k : Fin K) (t : ℝ≥0) (ω : Ω) :
    net.centeredDep P k t ω = net.centeredServ P k (net.busyTime k t ω) ω := rfl

/-- Centered Bernoulli routing process $\overline{\Phi}_{lk}(m) = \Phi_{lk}(m) - P_{lk} m$. -/
def centeredRoute (l k : Fin K) (m : ℕ) (ω : Ω) : ℝ :=
  (net.Phi l k m ω : ℝ) - net.routingMatrix P l k * (m : ℝ)

/-- Pointwise evaluation of `centeredRoute`. -/
@[simp, grind =]
lemma centeredRoute_apply (l k : Fin K) (m : ℕ) (ω : Ω) :
    net.centeredRoute P l k m ω =
      (net.Phi l k m ω : ℝ) - net.routingMatrix P l k * (m : ℝ) := rfl

/-- Cumulative scaled idleness $\varphi_k(t) = \mu_k (t - B_k(t))$. -/
def idleness (k : Fin K) (t : ℝ≥0) (ω : Ω) : ℝ :=
  net.servRate P k * ((t : ℝ) - (net.busyTime k t ω : ℝ))

/-- Pointwise evaluation of `idleness`. -/
@[simp, grind =]
lemma idleness_apply (k : Fin K) (t : ℝ≥0) (ω : Ω) :
    net.idleness P k t ω = net.servRate P k * ((t : ℝ) - (net.busyTime k t ω : ℝ)) := rfl

/-- Cumulative scaled idleness vanishes at `t = 0`. -/
lemma idleness_zero (k : Fin K) (ω : Ω) : net.idleness P k 0 ω = 0 := by simp

/-- For $0 \le a \le b$, $\varphi_k(b) - \varphi_k(a) =
\mu_k \int_a^b \mathbf{1}_{\{Q_k(s) = 0\}}\,\mathrm{d}s$. -/
lemma idleness_sub_eq_integral {k : Fin K} {ω : Ω}
    (hQ : Measurable fun s : ℝ≥0 ↦ net.Q k s ω) (a b : ℝ≥0) :
    net.idleness P k b ω - net.idleness P k a ω =
      net.servRate P k *
        ∫ s in (a : ℝ)..(b : ℝ), if net.Q k s.toNNReal ω = 0 then (1 : ℝ) else 0 := by
  have hstep1 : net.idleness P k b ω - net.idleness P k a ω =
      net.servRate P k * (((b : ℝ) - (a : ℝ)) -
        ((net.busyTime k b ω : ℝ) - (net.busyTime k a ω : ℝ))) := by
    simp only [idleness_apply]; ring
  rw [hstep1, net.coe_busyTime_sub hQ a b]
  congr 1
  have h1 : (b : ℝ) - (a : ℝ) = ∫ _ in (a : ℝ)..(b : ℝ), (1 : ℝ) := by simp
  rw [h1, ← intervalIntegral.integral_sub intervalIntegrable_const
    (net.intervalIntegrable_busyIndicator hQ (a : ℝ) (b : ℝ))]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  by_cases h0 : net.Q k s.toNNReal ω = 0 <;> simp [h0, Nat.pos_iff_ne_zero]

/-- Cumulative scaled idleness is nondecreasing whenever $\mu_k \ge 0$ and `s ↦ Q k s ω` is
measurable. -/
lemma idleness_mono {k : Fin K} {ω : Ω} (hmu : 0 ≤ net.servRate P k)
    (hQ : Measurable fun s : ℝ≥0 ↦ net.Q k s ω) :
    Monotone fun t ↦ net.idleness P k t ω := by
  intro a b hab
  rw [← sub_nonneg, net.idleness_sub_eq_integral P hQ a b]
  refine mul_nonneg hmu (intervalIntegral.integral_nonneg hab fun s _ ↦ ?_)
  split_ifs <;> norm_num

/-- Centered queue process $\overline{Q}_k(t)$. -/
def centeredQ (k : Fin K) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (net.Q k 0 ω : ℝ) + net.centeredArr P k t ω +
    ∑ l : Fin K, net.centeredRoute P l k (net.D l t ω) ω +
    ∑ l : Fin K, net.routingMatrix P l k * net.centeredDep P l t ω -
    net.centeredDep P k t ω

/-- Pointwise evaluation of `centeredQ`. -/
lemma centeredQ_def (k : Fin K) (t : ℝ≥0) (ω : Ω) :
    net.centeredQ P k t ω =
      (net.Q k 0 ω : ℝ) + net.centeredArr P k t ω +
        ∑ l : Fin K, net.centeredRoute P l k (net.D l t ω) ω +
        ∑ l : Fin K, net.routingMatrix P l k * net.centeredDep P l t ω -
        net.centeredDep P k t ω := rfl

/-- Centered net-input increment $\xi(a, b) \in \mathbb{R}^K$ between times $0 \le a \le b$
with coordinates
$\xi_k(a, b) = \overline{Q}_k(b) - \overline{Q}_k(a)$. -/
def netInputIncrement (a b : ℝ≥0) (ω : Ω) (k : Fin K) : ℝ :=
  (net.centeredArr P k b ω - net.centeredArr P k a ω) +
    ∑ l : Fin K, (net.centeredRoute P l k (net.D l b ω) ω -
      net.centeredRoute P l k (net.D l a ω) ω) +
    ∑ l : Fin K, net.routingMatrix P l k *
      (net.centeredDep P l b ω - net.centeredDep P l a ω) -
    (net.centeredDep P k b ω - net.centeredDep P k a ω)

/-- Definitional equation for `netInputIncrement`. -/
lemma netInputIncrement_def (a b : ℝ≥0) (ω : Ω) (k : Fin K) :
    net.netInputIncrement P a b ω k =
      (net.centeredArr P k b ω - net.centeredArr P k a ω) +
        ∑ l : Fin K, (net.centeredRoute P l k (net.D l b ω) ω -
          net.centeredRoute P l k (net.D l a ω) ω) +
        ∑ l : Fin K, net.routingMatrix P l k *
          (net.centeredDep P l b ω - net.centeredDep P l a ω) -
        (net.centeredDep P k b ω - net.centeredDep P k a ω) := rfl

/-- Additivity identity `centeredQ P k b ω - centeredQ P k a ω = netInputIncrement P a b ω k`. -/
lemma centeredQ_sub_eq_netInputIncrement (a b : ℝ≥0) (ω : Ω) (k : Fin K) :
    net.centeredQ P k b ω - net.centeredQ P k a ω = net.netInputIncrement P a b ω k := by
  simp only [centeredQ_def, netInputIncrement]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- On `[0, t]`, `netInputIncrement P 0 t ω k` equals the `[0, t]` centered increment. -/
lemma netInputIncrement_zero_eq (t : ℝ≥0) (ω : Ω) (k : Fin K) :
    net.netInputIncrement P 0 t ω k = net.centeredQ P k t ω - net.centeredQ P k 0 ω :=
  (net.centeredQ_sub_eq_netInputIncrement P 0 t ω k).symm

/-- Increment additivity `netInputIncrement P a b ω k =
netInputIncrement P 0 b ω k - netInputIncrement P 0 a ω k`. -/
lemma netInputIncrement_sub_zero (a b : ℝ≥0) (ω : Ω) (k : Fin K) :
    net.netInputIncrement P a b ω k =
      net.netInputIncrement P 0 b ω k - net.netInputIncrement P 0 a ω k := by
  rw [net.netInputIncrement_zero_eq, net.netInputIncrement_zero_eq,
    ← net.centeredQ_sub_eq_netInputIncrement]
  ring

/-- Raw vector queue length `QVec net t ω : Fin K → ℝ`. -/
def QVec (t : ℝ≥0) (ω : Ω) (k : Fin K) : ℝ := (net.Q k t ω : ℝ)

/-- Resolvent-transformed queue vector $\hat{Q}(t) = \hat{P} Q(t)$. -/
def hatQ (t : ℝ≥0) (ω : Ω) : Fin K → ℝ :=
  (net.routingMatrix P).jacksonResolv *ᵥ net.QVec t ω

/-- Unfolding equation for `GeneralizedJacksonNetwork.hatQ`. -/
lemma hatQ_def (t : ℝ≥0) (ω : Ω) :
    net.hatQ P t ω = (net.routingMatrix P).jacksonResolv *ᵥ net.QVec t ω := rfl

/-- Canonical $w$-weighted Lyapunov norm
$W(t) = \max_{k \in \mathcal{K}} \hat{Q}_k(t) / w_k$. -/
def lyapWeight [NeZero K] (t : ℝ≥0) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦
    net.hatQ P t ω k / (net.routingMatrix P).jacksonWeights k

/-- Definitional equation for `GeneralizedJacksonNetwork.lyapWeight`. -/
lemma lyapWeight_def [NeZero K] (t : ℝ≥0) (ω : Ω) :
    net.lyapWeight P t ω = Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦
      net.hatQ P t ω k / (net.routingMatrix P).jacksonWeights k := rfl

/-- Coordinatewise upper bound $\hat{Q}_k(t) \le w_k W(t)$ when weights are positive. -/
lemma hatQ_le_weights_mul_lyapWeight [NeZero K]
    (hw : ∀ k, 0 < (net.routingMatrix P).jacksonWeights k) (t : ℝ≥0) (ω : Ω) (k : Fin K) :
    net.hatQ P t ω k ≤ (net.routingMatrix P).jacksonWeights k * net.lyapWeight P t ω := by
  have hle : net.hatQ P t ω k / (net.routingMatrix P).jacksonWeights k ≤ net.lyapWeight P t ω :=
    Finset.le_sup' (fun j ↦ net.hatQ P t ω j / (net.routingMatrix P).jacksonWeights j)
      (Finset.mem_univ k)
  rw [div_le_iff₀ (hw k), mul_comm] at hle
  exact hle

/-- Finite-horizon centered oscillation $E(L) = \max_{k \in \mathcal{K}}
\sup_{0 \le t \le L} |\xi_k(0, t)|$. -/
def oscillation [NeZero K] (L : ℝ≥0) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦
    ⨆ t : Set.Icc (0 : ℝ≥0) L, |net.netInputIncrement P 0 t.1 ω k|

/-- Definitional equation for `GeneralizedJacksonNetwork.oscillation`. -/
lemma oscillation_def [NeZero K] (L : ℝ≥0) (ω : Ω) :
    net.oscillation P L ω = Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦
      ⨆ t : Set.Icc (0 : ℝ≥0) L, |net.netInputIncrement P 0 t.1 ω k| := rfl

end CenteredAndResolvent

end GeneralizedJacksonNetwork

end NetworkDefinitions

section StationarySubcritical

/-- Stationary subcritical generalised Jackson network assumptions for `net` on `(Ω, P)`
(`\label{sec:introduction}` and `\label{sec:aux-results}`). -/
structure IsStationarySubcriticalGJN {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (net : GeneralizedJacksonNetwork K Ω) (P : Measure Ω) : Prop where
  /-- Exogenous interarrival delays are measurable. -/
  arrGap_meas : ∀ k i, Measurable (net.arrGap k i)
  /-- Service durations are measurable. -/
  servGap_meas : ∀ l i, Measurable (net.servGap l i)
  /-- Fresh initial service times are measurable. -/
  freshEta_meas : ∀ l, Measurable (net.freshEta l)
  /-- Routing decisions are measurable. -/
  route_meas : ∀ l i, Measurable (net.route l i)
  /-- Queue-length trajectories are jointly measurable on `ℝ≥0 × Ω`. -/
  Q_meas : ∀ k, Measurable fun p : ℝ≥0 × Ω ↦ net.Q k p.1 p.2
  /-- Residual service trajectories are jointly measurable on `ℝ≥0 × Ω`. -/
  V_meas : ∀ l, Measurable fun p : ℝ≥0 × Ω ↦ net.V l p.1 p.2
  /-- Positive-index interarrival gaps are mutually independent at each station. -/
  arrGap_indep : ∀ k, iIndepFun (fun i ↦ net.arrGap k (i + 1)) P
  /-- Positive-index interarrival gaps are identically distributed to `arrGap k 1`. -/
  arrGap_ident : ∀ k i, IdentDistrib (net.arrGap k (i + 1)) (net.arrGap k 1) P P
  /-- Generic interarrival times have strictly positive finite mean. -/
  arrGap_mean_pos : ∀ k, 0 < ∫ ω, (net.arrGap k 1 ω : ℝ) ∂P
  /-- Generic interarrival times are integrable. -/
  arrGap_mean_int : ∀ k, Integrable (fun ω ↦ (net.arrGap k 1 ω : ℝ)) P
  /-- Exogenous arrival initial delays follow the equilibrium excess law. -/
  arrGap_zero_law : ∀ k, HasLaw (fun ω ↦ (net.arrGap k 0 ω : ℝ))
    (P.map (net.arrGap k 1)).equilibriumExcessLaw P
  /-- Positive-index service times are mutually independent at each station. -/
  servGap_indep : ∀ l, iIndepFun (fun i ↦ net.servGap l (i + 1)) P
  /-- Positive-index service times are identically distributed to `servGap l 1`. -/
  servGap_ident : ∀ l i, IdentDistrib (net.servGap l (i + 1)) (net.servGap l 1) P P
  /-- Generic service times have strictly positive finite mean. -/
  servGap_mean_pos : ∀ l, 0 < ∫ ω, (net.servGap l 1 ω : ℝ) ∂P
  /-- Generic service times are integrable. -/
  servGap_mean_int : ∀ l, Integrable (fun ω ↦ (net.servGap l 1 ω : ℝ)) P
  /-- Fresh initial service times share the generic service distribution. -/
  freshEta_ident : ∀ l, IdentDistrib (net.freshEta l) (net.servGap l 1) P P
  /-- Initial service delay equals `V l 0` when busy and `freshEta l` when empty. -/
  servGap_zero_eq : ∀ l ω, net.servGap l 0 ω =
    if 0 < net.Q l 0 ω then net.V l 0 ω else net.freshEta l ω
  /-- When station `l` is nonempty at time `s` on a nonexplosive service path, `V l s` equals the
  remaining busy time until the next service completion. -/
  residual_service_eq : ∀ l s ω, 0 < net.Q l s ω →
    Tendsto (fun n ↦ arrival (net.servGap l) n ω) atTop atTop →
    (net.V l s ω : ℝ) =
      (arrival (net.servGap l) (net.D l s ω + 1) ω : ℝ) - (net.busyTime l s ω : ℝ)
  /-- Routing decisions are mutually independent at each station. -/
  route_indep : ∀ l, iIndepFun (net.route l) P
  /-- Routing decisions are identically distributed at each station. -/
  route_ident : ∀ l i, IdentDistrib (net.route l i) (net.route l 0) P P
  /-- Pathwise conservation equation at all times `t ≥ 0`. -/
  conservation : ∀ k t ω, net.Q k t ω + net.D k t ω =
    net.Q k 0 ω + net.A k t ω + ∑ l : Fin K, net.Phi l k (net.D l t ω) ω
  /-- Joint queue-length vector `(Q_k(t))_{k}` has the same distribution as `(Q_k(0))_{k}`. -/
  Q_stationary : ∀ t : ℝ≥0,
    IdentDistrib (fun ω k ↦ net.Q k t ω) (fun ω k ↦ net.Q k 0 ω) P P
  /-- Marginal joint survival of `(Q_l(t) > 0, V_l(t) > x)` is stationary in `t`. -/
  QV_stationary : ∀ l (t : ℝ≥0) (x : ℝ),
    P {ω | 0 < net.Q l t ω ∧ x < (net.V l t ω : ℝ)} =
      P {ω | 0 < net.Q l 0 ω ∧ x < (net.V l 0 ω : ℝ)}
  /-- Routing matrix has spectral radius strictly less than `1`. -/
  routing_spectral : (net.routingMatrix P).realSpectralRadius < 1
  /-- Subcriticality condition $\hat{P}\lambda < \mu$ with positive rates. -/
  subcritical : IsSubcriticalRates (net.routingMatrix P) (net.arrRate P) (net.servRate P)

namespace IsStationarySubcriticalGJN

section BasicMeasurable

variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {net : GeneralizedJacksonNetwork K Ω}
  {P : Measure Ω} (hnet : IsStationarySubcriticalGJN net P)

include hnet

/-- For each station `k`, the trajectory `s ↦ Q k s ω` is measurable. -/
lemma Q_path_measurable (k : Fin K) (ω : Ω) : Measurable fun s : ℝ≥0 ↦ net.Q k s ω :=
  (hnet.Q_meas k).comp (measurable_id.prodMk measurable_const)

/-- For each station `k` and fixed time `t`, `ω ↦ Q k t ω` is measurable. -/
lemma Q_rv_measurable (k : Fin K) (t : ℝ≥0) : Measurable fun ω ↦ net.Q k t ω :=
  (hnet.Q_meas k).comp (measurable_const.prodMk measurable_id)

/-- For each station `l` and fixed time `t`, `ω ↦ V l t ω` is measurable. -/
lemma V_rv_measurable (l : Fin K) (t : ℝ≥0) : Measurable fun ω ↦ net.V l t ω :=
  (hnet.V_meas l).comp (measurable_const.prodMk measurable_id)

/-- Exogenous arrival count at time `0` vanishes almost surely. -/
lemma ae_A_zero (k : Fin K) : ∀ᵐ ω ∂P, net.A k 0 ω = 0 := by
  filter_upwards [ae_renewalCountNat_zero_of_equilibrium (hnet.arrGap_zero_law k)] with ω hω
  exact hω.2

/-- Exogenous arrival rate `arrRate` is strictly positive. -/
lemma arrRate_pos (k : Fin K) : 0 < net.arrRate P k :=
  inv_pos.mpr (hnet.arrGap_mean_pos k)

/-- Service rate `servRate` is strictly positive. -/
lemma servRate_pos (l : Fin K) : 0 < net.servRate P l :=
  inv_pos.mpr (hnet.servGap_mean_pos l)

end BasicMeasurable

section ProbabilityProps

variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {net : GeneralizedJacksonNetwork K Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (hnet : IsStationarySubcriticalGJN net P)

include hnet

/-- Generic interarrival times satisfy `P {ω | arrGap k 1 ω = 0} < 1`. -/
lemma arrGap_zero_lt_one (k : Fin K) : P {ω | net.arrGap k 1 ω = 0} < 1 := by
  by_contra hge
  have h1 : P {ω | net.arrGap k 1 ω = 0} = 1 :=
    le_antisymm prob_le_one (not_lt.mp hge)
  have hae : ∀ᵐ ω ∂P, (net.arrGap k 1 ω : ℝ) = 0 := by
    have hmem :=
      (mem_ae_iff_prob_eq_one ((hnet.arrGap_meas k 1) (measurableSet_singleton 0))).mpr h1
    filter_upwards [hmem] with ω hω
    have h0 : net.arrGap k 1 ω = 0 := hω
    simp [h0]
  have hint0 : ∫ ω, (net.arrGap k 1 ω : ℝ) ∂P = 0 := integral_eq_zero_of_ae hae
  linarith [hnet.arrGap_mean_pos k]

/-- Generic service times satisfy `P {ω | servGap l 1 ω = 0} < 1`. -/
lemma servGap_zero_lt_one (l : Fin K) : P {ω | net.servGap l 1 ω = 0} < 1 := by
  by_contra hge
  have h1 : P {ω | net.servGap l 1 ω = 0} = 1 :=
    le_antisymm prob_le_one (not_lt.mp hge)
  have hae : ∀ᵐ ω ∂P, (net.servGap l 1 ω : ℝ) = 0 := by
    have hmem :=
      (mem_ae_iff_prob_eq_one ((hnet.servGap_meas l 1) (measurableSet_singleton 0))).mpr h1
    filter_upwards [hmem] with ω hω
    have h0 : net.servGap l 1 ω = 0 := hω
    simp [h0]
  have hint0 : ∫ ω, (net.servGap l 1 ω : ℝ) ∂P = 0 := integral_eq_zero_of_ae hae
  linarith [hnet.servGap_mean_pos l]

/-- Exogenous arrival times diverge almost surely at every station `k`. -/
lemma ae_tendsto_arrGap (k : Fin K) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival (net.arrGap k) n ω) atTop atTop :=
  ae_tendsto_arrival_atTop_delayed (hnet.arrGap_indep k) (hnet.arrGap_ident k)
    (hnet.arrGap_zero_lt_one k)

/-- Service completion times in busy time diverge almost surely at every station `l`. -/
lemma ae_tendsto_servGap (l : Fin K) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival (net.servGap l) n ω) atTop atTop :=
  ae_tendsto_arrival_atTop_delayed (hnet.servGap_indep l) (hnet.servGap_ident l)
    (hnet.servGap_zero_lt_one l)

/-- Routing matrix `net.routingMatrix P` is a substochastic routing matrix. -/
theorem isSubstochasticRouting : (net.routingMatrix P).IsSubstochasticRouting := by
  refine ⟨fun l k ↦ measureReal_nonneg, fun l ↦ ?_, hnet.routing_spectral⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K)))
      fun k : Fin K ↦ {ω | net.route l 0 ω = k.succ} := by
    intro j _ k _ hjk
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro ω hj hk
    exact hjk (Fin.succ_inj.mp (hj.symm.trans hk))
  have hmeas : ∀ k : Fin K, MeasurableSet {ω | net.route l 0 ω = k.succ} := fun k ↦
    (hnet.route_meas l 0) (measurableSet_singleton k.succ)
  rw [show (∑ k : Fin K, net.routingMatrix P l k) =
      ∑ k : Fin K, P.real {ω | net.route l 0 ω = k.succ} from rfl,
    ← measureReal_biUnion_finset hdisj fun k _ ↦ hmeas k]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Effective drift vector $\hat{\nu} = \hat{P}\nu = \mu - \hat{P}\lambda$ is strictly
positive coordinatewise. -/
lemma effectiveDrift_pos (k : Fin K) :
    0 < jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) k :=
  ((isSubcriticalRates_iff_effectiveDrift_pos hnet.isSubstochasticRouting).mp
    hnet.subcritical).2.2 k

omit [IsProbabilityMeasure P] in
/-- Raw vector queue-length increment identity for any `a, b : ℝ≥0`:
$Q(b) - Q(a) = \xi(a, b) - \nu(b - a) + (I - P^\top)(\varphi(b) - \varphi(a))$. -/
theorem QVec_sub_QVec_eq (a b : ℝ≥0) (ω : Ω) :
    net.QVec b ω - net.QVec a ω =
      net.netInputIncrement P a b ω -
        ((b : ℝ) - (a : ℝ)) • jacksonDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) +
        (1 - (net.routingMatrix P)ᵀ) *ᵥ fun k ↦
          net.idleness P k b ω - net.idleness P k a ω := by
  ext k
  have hcons_t : ∀ t : ℝ≥0, (net.Q k t ω : ℝ) = (net.Q k 0 ω : ℝ) + (net.A k t ω : ℝ) +
      ∑ l : Fin K, (net.Phi l k (net.D l t ω) ω : ℝ) - (net.D k t ω : ℝ) := fun t ↦ by
    have hnat : (net.Q k t ω : ℝ) + (net.D k t ω : ℝ) =
        (net.Q k 0 ω : ℝ) + (net.A k t ω : ℝ) + ∑ l : Fin K, (net.Phi l k (net.D l t ω) ω : ℝ) := by
      exact_mod_cast hnet.conservation k t ω
    linarith
  have hD_decomp : ∀ l (t : ℝ≥0), (net.D l t ω : ℝ) =
      net.centeredDep P l t ω + net.servRate P l * (t : ℝ) - net.idleness P l t ω := fun l t ↦ by
    simp only [GeneralizedJacksonNetwork.D_apply, GeneralizedJacksonNetwork.centeredDep_apply,
      GeneralizedJacksonNetwork.centeredServ_apply, GeneralizedJacksonNetwork.idleness_apply]
    ring
  have hQ_t : ∀ t : ℝ≥0, (net.Q k t ω : ℝ) =
      net.centeredQ P k t ω -
        (jacksonDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) k) * (t : ℝ) +
        ((1 - (net.routingMatrix P)ᵀ) *ᵥ fun l ↦ net.idleness P l t ω) k := fun t ↦ by
    rw [hcons_t t]
    simp only [GeneralizedJacksonNetwork.centeredQ_def, jacksonDrift_apply,
      Matrix.mulVec, Matrix.transpose_apply, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      GeneralizedJacksonNetwork.centeredArr_apply, GeneralizedJacksonNetwork.centeredRoute_apply]
    have hD_k := hD_decomp k t
    have hD_sum : (∑ l : Fin K, net.routingMatrix P l k * (net.D l t ω : ℝ)) =
        (∑ l : Fin K, net.routingMatrix P l k * net.centeredDep P l t ω) +
          (∑ l : Fin K, net.routingMatrix P l k * net.servRate P l) * (t : ℝ) -
          ∑ l : Fin K, net.routingMatrix P l k * net.idleness P l t ω := by
      simp_rw [hD_decomp, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_mul, mul_assoc]
    have h_one_sum : (∑ x : Fin K, ((if k = x then (1 : ℝ) else 0) -
        net.routingMatrix P x k) * net.idleness P x t ω) =
        net.idleness P k t ω - ∑ x : Fin K, net.routingMatrix P x k * net.idleness P x t ω := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    rw [h_one_sum]
    calc (net.Q k 0 ω : ℝ) + (net.A k t ω : ℝ) +
          ∑ l : Fin K, (net.Phi l k (net.D l t ω) ω : ℝ) - (net.D k t ω : ℝ)
        = (net.Q k 0 ω : ℝ) + ((net.A k t ω : ℝ) - net.arrRate P k * (t : ℝ)) +
            ∑ l : Fin K, ((net.Phi l k (net.D l t ω) ω : ℝ) -
              net.routingMatrix P l k * (net.D l t ω : ℝ)) +
            ∑ l : Fin K, net.routingMatrix P l k * (net.D l t ω : ℝ) -
            (net.D k t ω : ℝ) + net.arrRate P k * (t : ℝ) := by
          simp only [Finset.sum_sub_distrib]; ring
      _ = _ := by
          rw [hD_sum, hD_k]
          simp only [Finset.sum_sub_distrib]
          ring
  have h_mv_sub : ((1 - (net.routingMatrix P)ᵀ) *ᵥ fun l ↦
      net.idleness P l b ω - net.idleness P l a ω) k =
      ((1 - (net.routingMatrix P)ᵀ) *ᵥ fun l ↦ net.idleness P l b ω) k -
        ((1 - (net.routingMatrix P)ᵀ) *ᵥ fun l ↦ net.idleness P l a ω) k := by
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub]; rfl
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    GeneralizedJacksonNetwork.QVec, hQ_t b, hQ_t a,
    ← net.centeredQ_sub_eq_netInputIncrement P a b ω k]
  rw [h_mv_sub]
  ring

/-- Resolvent-transformed vector increment identity for any `a, b : ℝ≥0`:
$\hat{Q}(b) - \hat{Q}(a) = \hat{P}\xi(a, b) - \hat{\nu}(b - a) + (\varphi(b) - \varphi(a))$. -/
theorem hatQ_sub_hatQ_eq (a b : ℝ≥0) (ω : Ω) :
    net.hatQ P b ω - net.hatQ P a ω =
      (net.routingMatrix P).jacksonResolv *ᵥ net.netInputIncrement P a b ω -
        ((b : ℝ) - (a : ℝ)) •
          jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) +
        fun k ↦ net.idleness P k b ω - net.idleness P k a ω := by
  have hQ := hnet.QVec_sub_QVec_eq a b ω
  calc net.hatQ P b ω - net.hatQ P a ω
      = (net.routingMatrix P).jacksonResolv *ᵥ (net.QVec b ω - net.QVec a ω) := by
          simp only [GeneralizedJacksonNetwork.hatQ_def, Matrix.mulVec_sub]
    _ = (net.routingMatrix P).jacksonResolv *ᵥ net.netInputIncrement P a b ω -
          ((b : ℝ) - (a : ℝ)) •
            jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) +
          (net.routingMatrix P).jacksonResolv *ᵥ
            ((1 - (net.routingMatrix P)ᵀ) *ᵥ fun k ↦
              net.idleness P k b ω - net.idleness P k a ω) := by
          rw [hQ, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
            jacksonEffectiveDrift_def]
    _ = _ := by
          rw [Matrix.mulVec_mulVec,
            hnet.isSubstochasticRouting.jacksonResolv_mul_one_sub_transpose, Matrix.one_mulVec]

omit [IsProbabilityMeasure P] in
/-- At $t = 0$, the centered queue length equals the initial queue length:
$\overline{Q}_k(0) = Q_k(0)$. -/
theorem centeredQ_zero_eq (k : Fin K) (ω : Ω) :
    net.centeredQ P k 0 ω = (net.Q k 0 ω : ℝ) := by
  have hcons : (net.Q k 0 ω : ℝ) + (net.S k 0 ω : ℝ) =
      (net.Q k 0 ω : ℝ) + (net.A k 0 ω : ℝ) +
        ∑ l : Fin K, (net.Phi l k (net.S l 0 ω) ω : ℝ) := by
    simpa [GeneralizedJacksonNetwork.D_apply] using
      (by exact_mod_cast hnet.conservation k 0 ω :
        (net.Q k 0 ω : ℝ) + (net.D k 0 ω : ℝ) =
          (net.Q k 0 ω : ℝ) + (net.A k 0 ω : ℝ) +
            ∑ l : Fin K, (net.Phi l k (net.D l 0 ω) ω : ℝ))
  simp only [GeneralizedJacksonNetwork.centeredQ_def,
    GeneralizedJacksonNetwork.centeredArr_apply,
    GeneralizedJacksonNetwork.centeredRoute_apply,
    GeneralizedJacksonNetwork.centeredDep_apply,
    GeneralizedJacksonNetwork.centeredServ_apply,
    GeneralizedJacksonNetwork.busyTime_zero,
    GeneralizedJacksonNetwork.D_apply, NNReal.coe_zero, mul_zero, sub_zero,
    Finset.sum_sub_distrib]
  linarith

omit [IsProbabilityMeasure P] in
/-- Single-time vector queue-length decomposition (`\eqref{eq:9}`):
$Q(t) = \overline{Q}(t) - \nu t + (I - P^\top)\varphi(t)$ for all $t \ge 0$. -/
theorem QVec_eq (t : ℝ≥0) (ω : Ω) :
    net.QVec t ω =
      (fun k ↦ net.centeredQ P k t ω) -
        (t : ℝ) • jacksonDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) +
        (1 - (net.routingMatrix P)ᵀ) *ᵥ fun k ↦ net.idleness P k t ω := by
  have h := hnet.QVec_sub_QVec_eq 0 t ω
  have h0 : net.QVec 0 ω = fun k ↦ net.centeredQ P k 0 ω := by
    ext k; exact (hnet.centeredQ_zero_eq k ω).symm
  have hinc : net.netInputIncrement P 0 t ω =
      (fun k ↦ net.centeredQ P k t ω) - net.QVec 0 ω := by
    ext k; rw [net.netInputIncrement_zero_eq, h0]; rfl
  have hid0 : (fun k ↦ net.idleness P k t ω - net.idleness P k 0 ω) =
      fun k ↦ net.idleness P k t ω := by
    ext k; simp
  rw [hinc, hid0, NNReal.coe_zero, sub_zero] at h
  calc net.QVec t ω = net.QVec 0 ω + (net.QVec t ω - net.QVec 0 ω) := by abel
    _ = _ := by rw [h]; abel

/-- Single-time resolvent queue identity:
$\hat{Q}(t) = \hat{P}\overline{Q}(t) - \hat{\nu} t + \varphi(t)$ for all $t \ge 0$. -/
theorem hatQ_eq (t : ℝ≥0) (ω : Ω) :
    net.hatQ P t ω =
      (net.routingMatrix P).jacksonResolv *ᵥ (fun k ↦ net.centeredQ P k t ω) -
        (t : ℝ) •
          jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) +
        fun k ↦ net.idleness P k t ω := by
  have h := hnet.hatQ_sub_hatQ_eq 0 t ω
  have h0 : net.hatQ P 0 ω =
      (net.routingMatrix P).jacksonResolv *ᵥ fun k ↦ net.centeredQ P k 0 ω := by
    rw [GeneralizedJacksonNetwork.hatQ_def]
    congr 1; ext k; exact (hnet.centeredQ_zero_eq k ω).symm
  have hmv : (net.routingMatrix P).jacksonResolv *ᵥ net.netInputIncrement P 0 t ω =
      (net.routingMatrix P).jacksonResolv *ᵥ (fun k ↦ net.centeredQ P k t ω) -
        net.hatQ P 0 ω := by
    rw [h0, ← Matrix.mulVec_sub]
    congr 1; ext k; exact net.netInputIncrement_zero_eq P t ω k
  have hid0 : (fun k ↦ net.idleness P k t ω - net.idleness P k 0 ω) =
      fun k ↦ net.idleness P k t ω := by
    ext k; simp
  rw [hmv, hid0, NNReal.coe_zero, sub_zero] at h
  calc net.hatQ P t ω = net.hatQ P 0 ω + (net.hatQ P t ω - net.hatQ P 0 ω) := by abel
    _ = _ := by rw [h]; abel

/-- Coordinatewise resolvent bound: $Q_k(t) \le \hat{Q}_k(t)$. -/
theorem Q_le_hatQ (t : ℝ≥0) (ω : Ω) (k : Fin K) :
    (net.Q k t ω : ℝ) ≤ net.hatQ P t ω k := by
  rw [GeneralizedJacksonNetwork.hatQ_def]
  exact hnet.isSubstochasticRouting.le_jacksonResolv_mulVec
    (fun j ↦ Nat.cast_nonneg (net.Q j t ω)) k

/-- Weighted Lyapunov control: $Q_k(t) \le \delta^{-1} W(t)$ for `[NeZero K]`. -/
theorem Q_le_inv_slack_mul_lyapWeight [NeZero K] (t : ℝ≥0) (ω : Ω) (k : Fin K) :
    (net.Q k t ω : ℝ) ≤ (net.routingMatrix P).jacksonSlack⁻¹ * net.lyapWeight P t ω := by
  have h1 := hnet.Q_le_hatQ t ω k
  have h2 := net.hatQ_le_weights_mul_lyapWeight P
    (fun j ↦ hnet.isSubstochasticRouting.jacksonWeights_pos j) t ω k
  have h3 := hnet.isSubstochasticRouting.jacksonWeights_le_inv_jacksonSlack k
  have hW_nn : 0 ≤ net.lyapWeight P t ω := by
    have hq0 : 0 ≤ net.hatQ P t ω k := by
      calc (0 : ℝ) ≤ (net.Q k t ω : ℝ) := Nat.cast_nonneg _
        _ ≤ net.hatQ P t ω k := h1
    have hdiv : 0 ≤ net.hatQ P t ω k / (net.routingMatrix P).jacksonWeights k :=
      div_nonneg hq0 (hnet.isSubstochasticRouting.jacksonWeights_pos k).le
    exact hdiv.trans (Finset.le_sup'
      (fun j ↦ net.hatQ P t ω j / (net.routingMatrix P).jacksonWeights j) (Finset.mem_univ k))
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hW_nn))

end ProbabilityProps

end IsStationarySubcriticalGJN

end StationarySubcritical

end Papers.arxiv_2511_00873
