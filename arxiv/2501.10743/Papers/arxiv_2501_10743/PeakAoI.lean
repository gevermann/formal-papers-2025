module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songita Das and Gourab Ghatak, "Analysis of Age-Energy Trade-off in IoT Networks Using Stochastic
Geometry", arXiv:2501.10743 (v1), https://arxiv.org/abs/2501.10743. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2501_10743.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Age of Information Sample Paths and Peak Age of Information Analysis

This module formalizes the discrete-time Age of Information (AoI) staircase evolution, renewal
cycle sample-path identities, Geo/Geo/1 service and idle distributions, preemptive replacement
effective service distribution, Peak Age of Information (PAoI) upper bounds, and the simultaneous
slot-partitioning optimization equivalence between JSP maximization and PAoI minimization:

- `Papers.arxiv_2501_10743.aoiStep`, `aoiStepOneIndexed`, `aoiPath`: slotted AoI update rules
  and multi-slot staircase evolution across non-delivery intervals.
- `Papers.arxiv_2501_10743.serviceSlots`, `idleSlots`, `interDeliverySlots`,
  `peakAoINonPreemptive`, `interDeliverySlots_eq_serviceSlots_add_idleSlots`,
  `peakAoINonPreemptive_eq`, `aoiPath_at_delivery`, `aoiPath_peak_before_delivery`: non-preemptive
  renewal cycle decomposition $Y_{i+1} = W_{i+1} + V_{i+1}$ and peak AoI identity
  $A_{i+1} = W_i + Y_{i+1} = W_i + V_{i+1} + W_{i+1}$.
- `Papers.arxiv_2501_10743.replacementElapsedSlots`, `effectiveServiceSlots`,
  `peakAoIPreemptive`, `peakAoIPreemptive_eq`, `aoiPath_preemptive_at_delivery`,
  `aoiPath_preemptive_peak_before_delivery`: preemptive packet replacement elapsed slots
  $X_{N_i} = \sum_{n=1}^{N_i} \tau_n$, effective service time $\hat{W}_i = W_i - X_{N_i}$, and
  preemptive peak AoI identity $A_{i+1} = \hat{W}_i + Y_{i+1} = W_i - X_{N_i} + V_{i+1} + W_{i+1}$.
- `Papers.arxiv_2501_10743.shiftedGeomPMF`, `geomIdlePMF`, `meanIdleSlots`,
  `isProbabilityMeasure_map_succ_geometricMeasure`,
  `map_succ_geometricMeasure_real_singleton_eq_shiftedGeomPMF`,
  `integral_cast_map_succ_geometricMeasure`: Geo/Geo/1 shifted-geometric service PMF
  (mean $1/\mu$) connected to `(ProbabilityTheory.geometricMeasure p).map Nat.succ` and geometric
  idle vacation PMF (mean $Z_a = 1/p_a - 1 = (1 - p_a)/p_a$) connected to
  `ProbabilityTheory.geometricMeasure`.
- `Papers.arxiv_2501_10743.preemptiveCondPMF`, `preemptiveEffectiveRate`,
  `preemptiveCondPMF_eq_of_gt`, `hasSum_preemptive_marginal_pmf`: conditional distribution of
  effective service time $\hat{W}_i$ given $W_i = s$, the binomial reduction to
  $p_a (1 - p_a)^{m-1}$, and the marginal shifted-geometric law with effective rate
  $q_s = \mu + p_a(1 - \mu)$.
- `Papers.arxiv_2501_10743.paoiNonPreemptive`, `paoiNonPreemptiveUpper`,
  `paoiNonPreemptive_le_upper`, `paoiNonPreemptive_eq_expectation`, `paoiPreemptive`,
  `paoiPreemptiveUpper`, `paoiPreemptive_le_upper`, `paoiPreemptive_eq_expectation`: non-preemptive
  and preemptive PAoI expectations and stochastic-geometry upper bounds $A_{i,\mathrm{NP}}^U$ and
  $A_{i,\mathrm{P}}^U$.
- `Papers.arxiv_2501_10743.hasDerivAt_paoiPreemptive`, `deriv_paoiPreemptive_lt_zero`,
  `isMinOn_paoiNonPreemptive_iff_isMaxOn`, `isMinOn_paoiPreemptive_iff_isMaxOn`,
  `isMinOn_paoiPreemptive_iff_isMinOn_paoiNonPreemptive`: derivative of $A_{i,\mathrm{P}}^U$ with
  respect to $\mu_{\phi,L}$, strict monotonicity, and coincidence of the optimal slot-partitioning
  factor $\xi^*$ maximizing $\mu_{\phi,L}$ with that minimizing $A_{i,\mathrm{NP}}^U$ and
  $A_{i,\mathrm{P}}^U$.

## Main declarations

- `Papers.arxiv_2501_10743.aoiStep`
- `Papers.arxiv_2501_10743.aoiStepOneIndexed`
- `Papers.arxiv_2501_10743.serviceSlots`
- `Papers.arxiv_2501_10743.idleSlots`
- `Papers.arxiv_2501_10743.interDeliverySlots`
- `Papers.arxiv_2501_10743.effectiveServiceSlots`
- `Papers.arxiv_2501_10743.shiftedGeomPMF`
- `Papers.arxiv_2501_10743.geomIdlePMF`
- `Papers.arxiv_2501_10743.meanIdleSlots`
- `Papers.arxiv_2501_10743.preemptiveCondPMF`
- `Papers.arxiv_2501_10743.preemptiveEffectiveRate`
- `Papers.arxiv_2501_10743.paoiNonPreemptive`
- `Papers.arxiv_2501_10743.paoiNonPreemptiveUpper`
- `Papers.arxiv_2501_10743.paoiPreemptive`
- `Papers.arxiv_2501_10743.paoiPreemptiveUpper`
- `Papers.arxiv_2501_10743.paoiNonPreemptive_le_upper`
- `Papers.arxiv_2501_10743.paoiNonPreemptive_eq_expectation`
- `Papers.arxiv_2501_10743.paoiPreemptive_le_upper`
- `Papers.arxiv_2501_10743.paoiPreemptive_eq_expectation`
- `Papers.arxiv_2501_10743.hasDerivAt_paoiPreemptive`
- `Papers.arxiv_2501_10743.isMinOn_paoiPreemptive_iff_isMaxOn`

## Source correspondence

All references below correspond to `Main_Document_Double_Column.tex`
(`arXiv:2501.10743v1`):

- Section II-C, Definition 2: `aoiStep`, `aoiStepOneIndexed`, `aoiPath`,
  `aoiPath_peak_before_delivery`.
- Section II-D (`\eqref{Yi}`–`\eqref{e2}`): `serviceSlots`, `idleSlots`, `interDeliverySlots`,
  `peakAoINonPreemptive`, `interDeliverySlots_eq_serviceSlots_add_idleSlots`,
  `peakAoINonPreemptive_eq`.
- Section II-E (`\eqref{Yip}`–`\eqref{e2p}`): `replacementElapsedSlots`,
  `effectiveServiceSlots`, `peakAoIPreemptive`, `peakAoIPreemptive_eq`,
  `aoiPath_preemptive_at_delivery`, `aoiPath_preemptive_peak_before_delivery`.
- Section IV, Theorem 4 (`\eqref{e16}`) and Appendix D (`\eqref{e33}`–`\eqref{e35}`):
  `shiftedGeomPMF`, `geomIdlePMF`, `meanIdleSlots`, `hasSum_mul_shiftedGeomPMF`,
  `hasSum_mul_geomIdlePMF`, `paoiNonPreemptive`, `paoiNonPreemptiveUpper`,
  `paoiNonPreemptive_le_upper`, `paoiNonPreemptive_eq_expectation`.
- Section IV, Theorem 5 (`\eqref{e16p}`) and Appendix E (`\eqref{e53p}`–`\eqref{e55p}`):
  `preemptiveCondPMF`, `preemptiveEffectiveRate`, `preemptiveCondPMF_eq_of_gt`,
  `hasSum_preemptive_marginal_pmf`, `hasSum_mul_preemptive_effective_pmf`,
  `paoiPreemptive`, `paoiPreemptiveUpper`, `paoiPreemptive_le_upper`,
  `paoiPreemptive_eq_expectation`, `paoiPreemptive_le_paoiNonPreemptive`.
- Section V (`Simulation Results`, analytical optimization equivalence):
  `hasDerivAt_paoiNonPreemptive`, `hasDerivAt_paoiPreemptive`, `deriv_paoiPreemptive_lt_zero`,
  `paoiNonPreemptive_strictAnti`, `paoiPreemptive_strictAnti`,
  `isMinOn_paoiNonPreemptive_iff_isMaxOn`, `isMinOn_paoiPreemptive_iff_isMaxOn`,
  `isMinOn_paoiPreemptive_iff_isMinOn_paoiNonPreemptive`.

## Source formalization notes

In Appendix E (`Main_Document_Double_Column.tex:790-798`), the printed display for
$\mathbb{P}[\hat{W}_i = m \mid W_i = s]$ lists three branches: $p_a$ for $(s = 1)$,
$\sum_{n=1}^{(s-m)+1} \binom{s-m}{n-1} p_a^n (1 - p_a)^{s-n}$ for $(s \ge m > 1)$ (which equals
$p_a (1 - p_a)^{m-1}$ at $s = m$), and $(1 - p_a)^{m-1}$ for $(s = m)$ (which overlap at $s = m$
and disagree whenever $p_a < 1$, while the $s = 1$ branch $p_a$ disagrees with
$(1 - p_a)^{1-1} = 1$ whenever $p_a < 1$, formalized in `paperPreemptiveBranch_overlap_ne` and
`paperPreemptiveBranch_s_one_ne`). Here `preemptiveCondPMF` uses the intended disjoint branch
partition ($s = m$, $m < s$, and $s < m$). Also in Appendix E, the simplification of the infinite
series $G$ writes
``put $l + 1 = z$ and $n = 1$'' rather than summing over $n \in \{1, \dots, l + 1\}$, though the
resulting expression $p_a (1 - p_a)^{m-1} (1 - \mu_{\phi,L})^m$ is exact because the inner
binomial sum evaluates identically to
$p_a (1 - p_a)^{m-1} (p_a + (1 - p_a))^l = p_a (1 - p_a)^{m-1}$
for every $l \ge 0$ (`preemptiveCondPMF_eq_of_gt`). In Section V, the printed derivative of
$A_{i,\mathrm{P}}^U$ with respect to $\mu_{\phi,L}$ writes
$(\mu_{\phi,L} + p_a(1 - \mu_{\phi,L})^2)^2$ in the second denominator rather than
$q_s^2 = (\mu_{\phi,L} + p_a(1 - \mu_{\phi,L}))^2$ (`hasDerivAt_paoiPreemptive`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_10743

open Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Discrete-Time Age of Information Staircase and Sample-Path Identities -/

/-- One-slot Age of Information (AoI) update rule under the zero-indexed reset convention:
if a packet generated at slot `gen` is delivered at the end of slot `t` (so delivery epoch is
`t + 1`), the AoI resets to `(t + 1) - gen`; otherwise it increments by `1`. -/
def aoiStep (Δ t gen : ℕ) (delivered : Bool) : ℕ :=
  if delivered then (t + 1 - gen) else Δ + 1

/-- Definitional equation for `aoiStep`. -/
lemma aoiStep_def (Δ t gen : ℕ) (delivered : Bool) :
    aoiStep Δ t gen delivered = if delivered then (t + 1 - gen) else Δ + 1 := rfl

@[simp, grind =]
lemma aoiStep_true (Δ t gen : ℕ) : aoiStep Δ t gen true = t + 1 - gen := rfl

@[simp, grind =]
lemma aoiStep_false (Δ t gen : ℕ) : aoiStep Δ t gen false = Δ + 1 := rfl

/-- One-slot Age of Information (AoI) update rule under the one-indexed reset convention, where
a packet generated at `gen` and delivered at `t + 1` resets the AoI to `(t + 1 - gen) + 1`. -/
def aoiStepOneIndexed (Δ t gen : ℕ) (delivered : Bool) : ℕ :=
  if delivered then (t + 1 - gen + 1) else Δ + 1

/-- Definitional equation for `aoiStepOneIndexed`. -/
lemma aoiStepOneIndexed_def (Δ t gen : ℕ) (delivered : Bool) :
    aoiStepOneIndexed Δ t gen delivered = if delivered then (t + 1 - gen + 1) else Δ + 1 := rfl

@[simp, grind =]
lemma aoiStepOneIndexed_true (Δ t gen : ℕ) :
    aoiStepOneIndexed Δ t gen true = t + 1 - gen + 1 := rfl

@[simp, grind =]
lemma aoiStepOneIndexed_false (Δ t gen : ℕ) :
    aoiStepOneIndexed Δ t gen false = Δ + 1 := rfl

/-- Multi-slot AoI sample path obtained by iterating a one-slot update rule `step` from initial
age `Δ₀` along generation-epoch sequence `gen` and delivery-indicator sequence `delivered`. -/
def aoiPath (step : ℕ → ℕ → ℕ → Bool → ℕ) (Δ₀ : ℕ) (gen : ℕ → ℕ)
    (delivered : ℕ → Bool) : ℕ → ℕ
  | 0 => Δ₀
  | t + 1 => step (aoiPath step Δ₀ gen delivered t) t (gen t) (delivered t)

@[simp, grind =]
lemma aoiPath_zero (step : ℕ → ℕ → ℕ → Bool → ℕ) (Δ₀ : ℕ) (gen : ℕ → ℕ)
    (delivered : ℕ → Bool) :
    aoiPath step Δ₀ gen delivered 0 = Δ₀ := rfl

@[simp, grind =]
lemma aoiPath_succ (step : ℕ → ℕ → ℕ → Bool → ℕ) (Δ₀ : ℕ) (gen : ℕ → ℕ)
    (delivered : ℕ → Bool) (t : ℕ) :
    aoiPath step Δ₀ gen delivered (t + 1) =
      step (aoiPath step Δ₀ gen delivered t) t (gen t) (delivered t) := rfl

/-- Along any run of `k` slots without a packet delivery, `aoiPath aoiStep` increases linearly
by `k`. -/
theorem aoiPath_add_of_not_delivered (Δ₀ : ℕ) (gen : ℕ → ℕ) (delivered : ℕ → Bool)
    {t₀ k : ℕ} (hnd : ∀ j < k, delivered (t₀ + j) = false) :
    aoiPath aoiStep Δ₀ gen delivered (t₀ + k) = aoiPath aoiStep Δ₀ gen delivered t₀ + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∀ j < k, delivered (t₀ + j) = false := fun j hj ↦ hnd j (Nat.lt_succ_of_lt hj)
    have h2 : delivered (t₀ + k) = false := hnd k (Nat.lt_succ_self k)
    rw [← Nat.add_assoc, aoiPath_succ, h2, aoiStep_false, ih h1, Nat.add_assoc]

/-- Along any run of `k` slots without a packet delivery, `aoiPath aoiStepOneIndexed` increases
linearly by `k`. -/
theorem aoiPath_oneIndexed_add_of_not_delivered (Δ₀ : ℕ) (gen : ℕ → ℕ) (delivered : ℕ → Bool)
    {t₀ k : ℕ} (hnd : ∀ j < k, delivered (t₀ + j) = false) :
    aoiPath aoiStepOneIndexed Δ₀ gen delivered (t₀ + k) =
      aoiPath aoiStepOneIndexed Δ₀ gen delivered t₀ + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∀ j < k, delivered (t₀ + j) = false := fun j hj ↦ hnd j (Nat.lt_succ_of_lt hj)
    have h2 : delivered (t₀ + k) = false := hnd k (Nat.lt_succ_self k)
    rw [← Nat.add_assoc, aoiPath_succ, h2, aoiStepOneIndexed_false, ih h1, Nat.add_assoc]

/-- System time (service plus queuing delay) $W_i = t_i - G_{t_i}$ of the `i`-th delivered
packet, generated at slot `g i` and received at slot `t i`. -/
def serviceSlots (g t : ℕ → ℕ) (i : ℕ) : ℕ :=
  t i - g i

/-- Definitional equation for `serviceSlots`. -/
lemma serviceSlots_def (g t : ℕ → ℕ) (i : ℕ) :
    serviceSlots g t i = t i - g i := rfl

/-- Idle vacation duration $V_{i+1} = G_{t_{i+1}} - t_i$ between the delivery of the `i`-th
packet at `t i` and the arrival of the `(i + 1)`-th packet at `g (i + 1)`. -/
def idleSlots (t g : ℕ → ℕ) (i : ℕ) : ℕ :=
  g (i + 1) - t i

/-- Definitional equation for `idleSlots`. -/
lemma idleSlots_def (t g : ℕ → ℕ) (i : ℕ) :
    idleSlots t g i = g (i + 1) - t i := rfl

/-- Inter-delivery time $Y_{i+1} = t_{i+1} - t_i$ between the `i`-th and `(i + 1)`-th packet
receptions. -/
def interDeliverySlots (t : ℕ → ℕ) (i : ℕ) : ℕ :=
  t (i + 1) - t i

/-- Definitional equation for `interDeliverySlots`. -/
lemma interDeliverySlots_def (t : ℕ → ℕ) (i : ℕ) :
    interDeliverySlots t i = t (i + 1) - t i := rfl

/-- Non-preemptive Peak Age of Information (PAoI) $A_{i+1} = W_i + Y_{i+1}$ immediately before
the `(i + 1)`-th delivery. -/
def peakAoINonPreemptive (g t : ℕ → ℕ) (i : ℕ) : ℕ :=
  serviceSlots g t i + interDeliverySlots t i

/-- Definitional equation for `peakAoINonPreemptive`. -/
lemma peakAoINonPreemptive_def (g t : ℕ → ℕ) (i : ℕ) :
    peakAoINonPreemptive g t i = serviceSlots g t i + interDeliverySlots t i := rfl

/-- If every packet has positive system time $g(i) < t(i)$ and the next packet arrives no
earlier than the preceding delivery $t(i) \le g(i + 1)$, then the delivery epoch sequence `t`
is strictly increasing. -/
theorem strictMono_delivery_of_epochs {g t : ℕ → ℕ}
    (hgt : ∀ i, g i < t i) (htg : ∀ i, t i ≤ g (i + 1)) : StrictMono t :=
  strictMono_nat_of_lt_succ fun i ↦ (htg i).trans_lt (hgt (i + 1))

/-- At delivery epoch `t i > 0`, `aoiPath aoiStep` resets to `serviceSlots g t i` while
`aoiPath aoiStepOneIndexed` resets to `serviceSlots g t i + 1`. -/
theorem aoiPath_at_delivery (Δ₀ : ℕ) (gen : ℕ → ℕ) (delivered : ℕ → Bool)
    {g t : ℕ → ℕ} {i : ℕ} (ht0 : 0 < t i) (hdel : delivered (t i - 1) = true)
    (hgen : gen (t i - 1) = g i) :
    aoiPath aoiStep Δ₀ gen delivered (t i) = serviceSlots g t i ∧
      aoiPath aoiStepOneIndexed Δ₀ gen delivered (t i) = serviceSlots g t i + 1 := by
  have hti : t i = (t i - 1) + 1 := (Nat.sub_add_cancel ht0).symm
  constructor
  · rw [hti, aoiPath_succ, hdel, hgen, aoiStep_true, ← hti, serviceSlots_def]
  · rw [hti, aoiPath_succ, hdel, hgen, aoiStepOneIndexed_true, ← hti, serviceSlots_def]

/-- Exact peak AoI identity along the staircase sample path: immediately before the `(i + 1)`-th
delivery at `t (i + 1)`, both the zero-indexed and one-indexed AoI processes attain the peak
value `serviceSlots g t i + interDeliverySlots t i`. -/
theorem aoiPath_peak_before_delivery (Δ₀ : ℕ) (gen : ℕ → ℕ) (delivered : ℕ → Bool)
    {g t : ℕ → ℕ} {i : ℕ} (ht0 : 0 < t i) (htt : t i < t (i + 1))
    (hdel : delivered (t i - 1) = true) (hgen : gen (t i - 1) = g i)
    (hnd : ∀ s, t i ≤ s → s < t (i + 1) - 1 → delivered s = false) :
    aoiPath aoiStep Δ₀ gen delivered (t (i + 1) - 1) + 1 =
        serviceSlots g t i + interDeliverySlots t i ∧
      aoiPath aoiStepOneIndexed Δ₀ gen delivered (t (i + 1) - 1) =
        serviceSlots g t i + interDeliverySlots t i := by
  have hti : t i = (t i - 1) + 1 := (Nat.sub_add_cancel ht0).symm
  have hdiff : t (i + 1) - 1 = t i + (t (i + 1) - t i - 1) := by omega
  have hnd' : ∀ j < t (i + 1) - t i - 1, delivered (t i + j) = false := fun j hj ↦
    hnd (t i + j) (Nat.le_add_right _ _) (by omega)
  have h0 : aoiPath aoiStep Δ₀ gen delivered (t i) = serviceSlots g t i := by
    rw [hti, aoiPath_succ, hdel, hgen, aoiStep_true, ← hti, serviceSlots_def]
  have h1 : aoiPath aoiStepOneIndexed Δ₀ gen delivered (t i) = serviceSlots g t i + 1 := by
    rw [hti, aoiPath_succ, hdel, hgen, aoiStepOneIndexed_true, ← hti, serviceSlots_def]
  constructor
  · rw [hdiff, aoiPath_add_of_not_delivered _ _ _ hnd', h0, interDeliverySlots_def]
    omega
  · rw [hdiff, aoiPath_oneIndexed_add_of_not_delivered _ _ _ hnd', h1, interDeliverySlots_def]
    omega

/-- Non-preemptive inter-delivery decomposition $Y_{i+1} = W_{i+1} + V_{i+1}$. -/
theorem interDeliverySlots_eq_serviceSlots_add_idleSlots {g t : ℕ → ℕ} {i : ℕ}
    (htg : t i ≤ g (i + 1)) (hgt : g (i + 1) ≤ t (i + 1)) :
    interDeliverySlots t i = serviceSlots g t (i + 1) + idleSlots t g i := by
  rw [interDeliverySlots_def, serviceSlots_def, idleSlots_def]
  omega

/-- Non-preemptive peak AoI decomposition
$A_{i+1} = W_i + Y_{i+1} = W_i + V_{i+1} + W_{i+1}$. -/
theorem peakAoINonPreemptive_eq {g t : ℕ → ℕ} {i : ℕ}
    (htg : t i ≤ g (i + 1)) (hgt : g (i + 1) ≤ t (i + 1)) :
    serviceSlots g t i + interDeliverySlots t i =
      serviceSlots g t i + idleSlots t g i + serviceSlots g t (i + 1) := by
  rw [interDeliverySlots_eq_serviceSlots_add_idleSlots htg hgt]
  omega

/-- Bundled form of the non-preemptive peak AoI decomposition for `peakAoINonPreemptive`. -/
theorem peakAoINonPreemptive_eq_sum {g t : ℕ → ℕ} {i : ℕ}
    (htg : t i ≤ g (i + 1)) (hgt : g (i + 1) ≤ t (i + 1)) :
    peakAoINonPreemptive g t i =
      serviceSlots g t i + idleSlots t g i + serviceSlots g t (i + 1) :=
  peakAoINonPreemptive_eq htg hgt

/-- Total elapsed slots $X_N = \sum_{n=0}^{N-1} \tau_n$ across `N` preemptive packet
replacements with inter-replacement intervals `τ`. -/
def replacementElapsedSlots (N : ℕ) (τ : ℕ → ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, τ n

/-- Definitional equation for `replacementElapsedSlots`. -/
lemma replacementElapsedSlots_def (N : ℕ) (τ : ℕ → ℕ) :
    replacementElapsedSlots N τ = ∑ n ∈ Finset.range N, τ n := rfl

@[simp, grind =]
lemma replacementElapsedSlots_zero (τ : ℕ → ℕ) :
    replacementElapsedSlots 0 τ = 0 := by
  simp [replacementElapsedSlots]

@[simp, grind =]
lemma replacementElapsedSlots_succ (N : ℕ) (τ : ℕ → ℕ) :
    replacementElapsedSlots (N + 1) τ = replacementElapsedSlots N τ + τ N := by
  simp [replacementElapsedSlots, Finset.sum_range_succ]

/-- Effective unpreempted service time $\hat{W}_i = W_i - X_{N_i}$ spent serving the final
replacement packet delivered at the end of cycle `i`. -/
def effectiveServiceSlots (W X : ℕ) : ℕ :=
  W - X

/-- Definitional equation for `effectiveServiceSlots`. -/
lemma effectiveServiceSlots_def (W X : ℕ) :
    effectiveServiceSlots W X = W - X := rfl

@[simp, grind =]
lemma effectiveServiceSlots_zero (W : ℕ) :
    effectiveServiceSlots W 0 = W := by
  simp [effectiveServiceSlots]

/-- Effective service time never exceeds total cycle service time. -/
theorem effectiveServiceSlots_le (W X : ℕ) :
    effectiveServiceSlots W X ≤ W :=
  Nat.sub_le W X

/-- Splitting identity $W = \hat{W} + X_N$ when the replacement elapsed time satisfies
$X_N \le W$. -/
theorem effectiveServiceSlots_add_replacementElapsedSlots {W N : ℕ} {τ : ℕ → ℕ}
    (hX : replacementElapsedSlots N τ ≤ W) :
    effectiveServiceSlots W (replacementElapsedSlots N τ) + replacementElapsedSlots N τ = W :=
  Nat.sub_add_cancel hX

/-- For any cycle epochs `g i`, `t i` and elapsed replacement time `X`, `effectiveServiceSlots`
equals `t i - (g i + X)`. -/
theorem effectiveServiceSlots_eq_sub_replacementEpoch (g t : ℕ → ℕ) (i X : ℕ) :
    effectiveServiceSlots (serviceSlots g t i) X = t i - (g i + X) := by
  rw [effectiveServiceSlots_def, serviceSlots_def]
  omega

/-- Preemptive Peak Age of Information $A_{i+1} = \hat{W}_i + Y_{i+1}$ immediately before the
`(i + 1)`-th delivery, where `X i` is the elapsed replacement time $X_{N_i}$ in cycle `i`. -/
def peakAoIPreemptive (g t X : ℕ → ℕ) (i : ℕ) : ℕ :=
  effectiveServiceSlots (serviceSlots g t i) (X i) + interDeliverySlots t i

/-- Definitional equation for `peakAoIPreemptive`. -/
lemma peakAoIPreemptive_def (g t X : ℕ → ℕ) (i : ℕ) :
  peakAoIPreemptive g t X i =
    effectiveServiceSlots (serviceSlots g t i) (X i) + interDeliverySlots t i := rfl

/-- Preemptive peak AoI decomposition
$A_{i+1} = \hat{W}_i + Y_{i+1} = W_i - X_{N_i} + V_{i+1} + W_{i+1}$. -/
theorem peakAoIPreemptive_eq {g t X : ℕ → ℕ} {i : ℕ}
    (htg : t i ≤ g (i + 1)) (hgt : g (i + 1) ≤ t (i + 1)) :
    effectiveServiceSlots (serviceSlots g t i) (X i) + interDeliverySlots t i =
      serviceSlots g t i - X i + idleSlots t g i + serviceSlots g t (i + 1) := by
  rw [effectiveServiceSlots_def, interDeliverySlots_eq_serviceSlots_add_idleSlots htg hgt]
  omega

/-- Abstract-sequence form of the preemptive peak AoI identity
$\hat{W}_i + Y_{i+1} = W_i - X_i + V_{i+1} + W_{i+1}$ for any sequences satisfying
$Y_{i+1} = W_{i+1} + V_{i+1}$. -/
theorem effectiveServiceSlots_add_interDelivery_eq {W X V Y : ℕ → ℕ} {i : ℕ}
    (hY : Y (i + 1) = W (i + 1) + V (i + 1)) :
    effectiveServiceSlots (W i) (X i) + Y (i + 1) =
      W i - X i + V (i + 1) + W (i + 1) := by
  rw [effectiveServiceSlots_def, hY]
  omega

/-- Pathwise dominance: preemptive replacement never increases the sample-path peak AoI
relative to non-preemptive service. -/
theorem peakAoIPreemptive_le_peakAoINonPreemptive (g t X : ℕ → ℕ) (i : ℕ) :
    peakAoIPreemptive g t X i ≤ peakAoINonPreemptive g t i := by
  rw [peakAoIPreemptive_def, peakAoINonPreemptive_def]
  exact Nat.add_le_add_right (effectiveServiceSlots_le _ _) _

/-- Preemptive AoI reset identity at delivery epoch `t i > 0`: when the delivered packet in
cycle `i` is the latest replacement generated at `gen (t i - 1) = g i + X i`, `aoiPath aoiStep`
resets to `effectiveServiceSlots (serviceSlots g t i) (X i)` and `aoiPath aoiStepOneIndexed`
resets to `effectiveServiceSlots (serviceSlots g t i) (X i) + 1`. -/
theorem aoiPath_preemptive_at_delivery (Δ₀ : ℕ) (gen : ℕ → ℕ) (delivered : ℕ → Bool)
    {g t X : ℕ → ℕ} {i : ℕ} (ht0 : 0 < t i) (hdel : delivered (t i - 1) = true)
    (hgen : gen (t i - 1) = g i + X i) :
    aoiPath aoiStep Δ₀ gen delivered (t i) =
        effectiveServiceSlots (serviceSlots g t i) (X i) ∧
      aoiPath aoiStepOneIndexed Δ₀ gen delivered (t i) =
        effectiveServiceSlots (serviceSlots g t i) (X i) + 1 := by
  have hti : t i = (t i - 1) + 1 := (Nat.sub_add_cancel ht0).symm
  constructor
  · rw [hti, aoiPath_succ, hdel, hgen, aoiStep_true, ← hti,
      effectiveServiceSlots_eq_sub_replacementEpoch]
  · rw [hti, aoiPath_succ, hdel, hgen, aoiStepOneIndexed_true, ← hti,
      effectiveServiceSlots_eq_sub_replacementEpoch]

/-- Exact preemptive peak AoI identity along the staircase sample path: immediately before the
`(i + 1)`-th delivery at `t (i + 1)`, both the zero-indexed and one-indexed AoI processes attain
`peakAoIPreemptive g t X i = effectiveServiceSlots (serviceSlots g t i) (X i) +
interDeliverySlots t i`. -/
theorem aoiPath_preemptive_peak_before_delivery (Δ₀ : ℕ) (gen : ℕ → ℕ) (delivered : ℕ → Bool)
    {g t X : ℕ → ℕ} {i : ℕ} (ht0 : 0 < t i) (htt : t i < t (i + 1))
    (hdel : delivered (t i - 1) = true) (hgen : gen (t i - 1) = g i + X i)
    (hnd : ∀ s, t i ≤ s → s < t (i + 1) - 1 → delivered s = false) :
    aoiPath aoiStep Δ₀ gen delivered (t (i + 1) - 1) + 1 = peakAoIPreemptive g t X i ∧
      aoiPath aoiStepOneIndexed Δ₀ gen delivered (t (i + 1) - 1) =
        peakAoIPreemptive g t X i := by
  have hdiff : t (i + 1) - 1 = t i + (t (i + 1) - t i - 1) := by omega
  have hnd' : ∀ j < t (i + 1) - t i - 1, delivered (t i + j) = false := fun j hj ↦
    hnd (t i + j) (Nat.le_add_right _ _) (by omega)
  obtain ⟨h0, h1⟩ := aoiPath_preemptive_at_delivery Δ₀ gen delivered ht0 hdel hgen
  constructor
  · rw [hdiff, aoiPath_add_of_not_delivered _ _ _ hnd', h0, peakAoIPreemptive_def,
      interDeliverySlots_def]
    omega
  · rw [hdiff, aoiPath_oneIndexed_add_of_not_delivered _ _ _ hnd', h1, peakAoIPreemptive_def,
      interDeliverySlots_def]
    omega

/-- Multi-delivery non-vacuity witness for `aoiPath_peak_before_delivery` and
`aoiPath_preemptive_peak_before_delivery`: on an infinite periodic trajectory with deliveries at
`t i = 3 * i + 2`, generations `g i = 3 * i`, and preemptive replacement offset `X i = 1`, every
cycle `i` satisfies all delivery, generation, strict-monotonicity, and inter-delivery
non-delivery hypotheses simultaneously (`0 < t i < t (i + 1)`, `delivered (t i - 1) = true`,
`delivered (t (i + 1) - 1) = true`, and `∀ s, t i ≤ s → s < t (i + 1) - 1 →
delivered s = false`). -/
theorem aoiPath_peak_before_delivery_multi_witness (Δ₀ i : ℕ) :
    let g : ℕ → ℕ := fun j ↦ 3 * j
    let t : ℕ → ℕ := fun j ↦ 3 * j + 2
    let delivered : ℕ → Bool := fun s ↦ decide (s % 3 = 1)
    let genNP : ℕ → ℕ := fun s ↦ s - 1
    let genP : ℕ → ℕ := fun s ↦ s
    let X : ℕ → ℕ := fun _ ↦ 1
    (∀ j, 0 < t j ∧ t j < t (j + 1) ∧ delivered (t j - 1) = true ∧
      genNP (t j - 1) = g j ∧ genP (t j - 1) = g j + X j ∧
      (∀ s, t j ≤ s → s < t (j + 1) - 1 → delivered s = false)) ∧
      (aoiPath aoiStep Δ₀ genNP delivered (t (i + 1) - 1) + 1 =
          serviceSlots g t i + interDeliverySlots t i ∧
        aoiPath aoiStepOneIndexed Δ₀ genNP delivered (t (i + 1) - 1) =
          serviceSlots g t i + interDeliverySlots t i) ∧
      (aoiPath aoiStep Δ₀ genP delivered (t (i + 1) - 1) + 1 = peakAoIPreemptive g t X i ∧
        aoiPath aoiStepOneIndexed Δ₀ genP delivered (t (i + 1) - 1) =
          peakAoIPreemptive g t X i) := by
  intro g t delivered genNP genP X
  have hhyp : ∀ j, 0 < t j ∧ t j < t (j + 1) ∧ delivered (t j - 1) = true ∧
      genNP (t j - 1) = g j ∧ genP (t j - 1) = g j + X j ∧
      (∀ s, t j ≤ s → s < t (j + 1) - 1 → delivered s = false) := by
    intro j
    refine ⟨by dsimp [t]; omega, by dsimp [t]; omega, ?_, ?_, ?_, ?_⟩
    · dsimp [t, delivered]
      exact decide_eq_true (by omega)
    · dsimp [t, genNP, g]
    · dsimp [t, genP, g, X]
    · intro s hs1 hs2
      dsimp [t, delivered] at hs1 hs2 ⊢
      exact decide_eq_false (by omega)
  obtain ⟨ht0, htt, hdel, hgenNP, hgenP, hnd⟩ := hhyp i
  exact ⟨hhyp,
    aoiPath_peak_before_delivery Δ₀ genNP delivered ht0 htt hdel hgenNP hnd,
    aoiPath_preemptive_peak_before_delivery Δ₀ genP delivered ht0 htt hdel hgenP hnd⟩

/-! ### Geo/Geo/1 Service and Idle Vacation Distributions -/

/-- Shifted-geometric probability mass function on `ℕ` supported on $\{1, 2, \dots\}$:
$\mathbb{P}[W = n] = \mu (1 - \mu)^{n - 1}$ for $n \ge 1$ and $0$ for $n = 0$. -/
def shiftedGeomPMF (μ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else μ * (1 - μ) ^ (n - 1)

/-- Definitional equation for `shiftedGeomPMF`. -/
lemma shiftedGeomPMF_def (μ : ℝ) (n : ℕ) :
    shiftedGeomPMF μ n = if n = 0 then 0 else μ * (1 - μ) ^ (n - 1) := rfl

@[simp, grind =]
lemma shiftedGeomPMF_zero (μ : ℝ) : shiftedGeomPMF μ 0 = 0 := rfl

@[simp, grind =]
lemma shiftedGeomPMF_succ (μ : ℝ) (n : ℕ) :
    shiftedGeomPMF μ (n + 1) = μ * (1 - μ) ^ n := by
  simp [shiftedGeomPMF]

/-- Value of `shiftedGeomPMF μ n` for nonzero `n`. -/
lemma shiftedGeomPMF_of_ne_zero (μ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    shiftedGeomPMF μ n = μ * (1 - μ) ^ (n - 1) :=
  ite_eq_right hn

/-- Nonnegativity of `shiftedGeomPMF μ n` for `0 ≤ μ ≤ 1`. -/
lemma shiftedGeomPMF_nonneg {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (n : ℕ) :
    0 ≤ shiftedGeomPMF μ n := by
  rcases n with _ | n
  · simp
  · rw [shiftedGeomPMF_succ]
    exact mul_nonneg hμ0 (pow_nonneg (sub_nonneg.mpr hμ1) n)

/-- Normalization of the shifted-geometric PMF: $\sum_{n=0}^{\infty} \mathbb{P}[W = n] = 1$
for $0 < \mu \le 1$. -/
theorem hasSum_shiftedGeomPMF {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    HasSum (shiftedGeomPMF μ) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, shiftedGeomPMF_zero, sub_zero,
    shiftedGeomPMF_succ]
  convert (hasSum_geometric_of_lt_one (sub_nonneg.mpr hμ1) (sub_lt_self 1 hμ0)).mul_left μ using 1
  rw [sub_sub_cancel, mul_inv_cancel₀ hμ0.ne']

/-- Summability of `shiftedGeomPMF μ` for $0 < \mu \le 1$. -/
theorem summable_shiftedGeomPMF {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    Summable (shiftedGeomPMF μ) :=
  (hasSum_shiftedGeomPMF hμ0 hμ1).summable

/-- Total probability mass of `shiftedGeomPMF μ` is `1` for $0 < \mu \le 1$. -/
theorem tsum_shiftedGeomPMF {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    ∑' n : ℕ, shiftedGeomPMF μ n = 1 :=
  (hasSum_shiftedGeomPMF hμ0 hμ1).tsum_eq

/-- First moment of the shifted-geometric service distribution:
$\sum_{n=0}^{\infty} n \cdot \mu(1 - \mu)^{n-1} = 1/\mu$ for $0 < \mu \le 1$. -/
theorem hasSum_mul_shiftedGeomPMF {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * shiftedGeomPMF μ n) (1 / μ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, shiftedGeomPMF_zero,
    mul_zero, sub_zero]
  have hnorm : ‖(1 - μ : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hμ1)]
    exact sub_lt_self 1 hμ0
  have hs1 : HasSum (fun n : ℕ ↦ μ * ((n : ℝ) * (1 - μ) ^ n))
      (μ * ((1 - μ) / (1 - (1 - μ)) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left μ
  have hs2 : HasSum (fun n : ℕ ↦ μ * (1 - μ) ^ n) (μ * (1 - (1 - μ))⁻¹) :=
    (hasSum_geometric_of_lt_one (sub_nonneg.mpr hμ1) (sub_lt_self 1 hμ0)).mul_left μ
  have hsum_eq : μ * ((1 - μ) / (1 - (1 - μ)) ^ 2) + μ * (1 - (1 - μ))⁻¹ = 1 / μ := by
    rw [sub_sub_cancel]
    have hμ_ne : μ ≠ 0 := hμ0.ne'
    field_simp
    ring
  rw [← hsum_eq]
  convert hs1.add hs2 using 1
  ext n
  push_cast
  rw [shiftedGeomPMF_succ]
  ring

/-- Summability of the first-moment series for `shiftedGeomPMF μ` when $0 < \mu \le 1$. -/
theorem summable_mul_shiftedGeomPMF {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) * shiftedGeomPMF μ n) :=
  (hasSum_mul_shiftedGeomPMF hμ0 hμ1).summable

/-- Series expectation $\sum'_{n=0}^{\infty} n \cdot \mathrm{shiftedGeomPMF}\,\mu\,n = 1/\mu$
for $0 < \mu \le 1$. -/
theorem tsum_mul_shiftedGeomPMF {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    ∑' n : ℕ, (n : ℝ) * shiftedGeomPMF μ n = 1 / μ :=
  (hasSum_mul_shiftedGeomPMF hμ0 hμ1).tsum_eq

/-- The pushed-forward shifted geometric measure
`(ProbabilityTheory.geometricMeasure p).map Nat.succ` is a probability measure. -/
lemma isProbabilityMeasure_map_succ_geometricMeasure (p : unitInterval) :
    IsProbabilityMeasure ((ProbabilityTheory.geometricMeasure p).map Nat.succ) :=
  (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete (f := Nat.succ)).aemeasurable).mpr inferInstance

/-- The shifted geometric measure `(ProbabilityTheory.geometricMeasure p).map Nat.succ` assigns
zero mass to `0`. -/
lemma map_succ_geometricMeasure_singleton_zero (p : unitInterval) :
    ((ProbabilityTheory.geometricMeasure p).map Nat.succ) {0} = 0 := by
  rw [Measure.map_apply (Measurable.of_discrete (f := Nat.succ)) (measurableSet_singleton 0),
    show Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ by ext k; simp, measure_empty]

/-- Point mass of `(ProbabilityTheory.geometricMeasure p).map Nat.succ` at `n + 1` for nonzero
`p : unitInterval`. -/
lemma map_succ_geometricMeasure_singleton {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    ((ProbabilityTheory.geometricMeasure p).map Nat.succ) {n + 1} =
      ENNReal.ofReal ((1 - (p : ℝ)) ^ n * (p : ℝ)) := by
  rw [Measure.map_apply (Measurable.of_discrete (f := Nat.succ))
      (measurableSet_singleton (n + 1)),
    show Nat.succ ⁻¹' ({n + 1} : Set ℕ) = {n} by ext k; simp [Nat.succ_eq_add_one],
    ProbabilityTheory.geometricMeasure_singleton hp n]

private lemma map_succ_geometricMeasure_real_singleton {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    ((ProbabilityTheory.geometricMeasure p).map Nat.succ).real {n + 1} =
      (1 - (p : ℝ)) ^ n * (p : ℝ) := by
  rw [measureReal_def, map_succ_geometricMeasure_singleton hp n,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) n) p.2.1)]

/-- The natural cast `ℕ → ℝ` is integrable under
`(ProbabilityTheory.geometricMeasure p).map Nat.succ`. -/
lemma integrable_cast_map_succ_geometricMeasure (p : unitInterval) :
    Integrable (Nat.cast : ℕ → ℝ) ((ProbabilityTheory.geometricMeasure p).map Nat.succ) := by
  rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (Measurable.of_discrete (f := Nat.succ)).aemeasurable,
    show ((Nat.cast : ℕ → ℝ) ∘ Nat.succ) = fun k : ℕ ↦ (k : ℝ) + 1 by
      ext k; simp [Nat.succ_eq_add_one]]
  exact TauCeti.Probability.integrable_cast_geometricMeasure.add (integrable_const 1)

private lemma integral_id_map_cast_map_succ_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    ∫ x : ℝ, x ∂(((ProbabilityTheory.geometricMeasure p).map Nat.succ).map
      (Nat.cast : ℕ → ℝ)) = 1 / (p : ℝ) := by
  have hp_ne : (p : ℝ) ≠ 0 := fun h ↦ hp (Subtype.ext h)
  have hmean := TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := p)
  rw [integral_map Measurable.of_discrete.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _)] at hmean
  rw [Measure.map_map Measurable.of_discrete (Measurable.of_discrete (f := Nat.succ)),
    integral_map Measurable.of_discrete.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _),
    show ((Nat.cast : ℕ → ℝ) ∘ Nat.succ) = fun k : ℕ ↦ (k : ℝ) + 1 by
      ext k; simp [Nat.succ_eq_add_one],
    integral_add TauCeti.Probability.integrable_cast_geometricMeasure (integrable_const 1),
    hmean, integral_const, probReal_univ, smul_eq_mul, mul_one]
  field_simp [hp_ne]; ring

/-- Singleton probability mass of `(ProbabilityTheory.geometricMeasure p).map Nat.succ` agrees
with `shiftedGeomPMF (p : ℝ)` for every nonzero parameter `p : unitInterval`. -/
theorem map_succ_geometricMeasure_real_singleton_eq_shiftedGeomPMF {p : unitInterval} (hp : p ≠ 0)
    (n : ℕ) :
    ((ProbabilityTheory.geometricMeasure p).map Nat.succ).real {n} =
      shiftedGeomPMF (p : ℝ) n := by
  rcases n with _ | n
  · rw [measureReal_def, map_succ_geometricMeasure_singleton_zero, ENNReal.toReal_zero,
      shiftedGeomPMF_zero]
  · rw [map_succ_geometricMeasure_real_singleton hp, shiftedGeomPMF_succ, mul_comm]

/-- Bochner expectation of `(Nat.cast : ℕ → ℝ)` under
`(ProbabilityTheory.geometricMeasure p).map Nat.succ` equals `1 / (p : ℝ)` for nonzero
`p : unitInterval`. -/
theorem integral_cast_map_succ_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    (∫ n : ℕ, (n : ℝ) ∂((ProbabilityTheory.geometricMeasure p).map Nat.succ)) = 1 / (p : ℝ) := by
  have hmap : (∫ n : ℕ, (n : ℝ) ∂((ProbabilityTheory.geometricMeasure p).map Nat.succ)) =
      ∫ x : ℝ, x ∂(((ProbabilityTheory.geometricMeasure p).map Nat.succ).map
        (Nat.cast : ℕ → ℝ)) :=
    (integral_map Measurable.of_discrete.aemeasurable aestronglyMeasurable_id).symm
  rw [hmap, integral_id_map_cast_map_succ_geometricMeasure hp]

/-- Any `ℕ`-valued random variable with law
`(ProbabilityTheory.geometricMeasure p).map Nat.succ` (`p ≠ 0`) has expectation `1 / (p : ℝ)`. -/
theorem integral_of_hasLaw_map_succ_geometricMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} (hp : p ≠ 0) {X : Ω → ℕ}
    (hX : ProbabilityTheory.HasLaw X ((ProbabilityTheory.geometricMeasure p).map Nat.succ) P) :
    (∫ ω, (X ω : ℝ) ∂P) = 1 / (p : ℝ) := by
  have hmap : (∫ ω, (X ω : ℝ) ∂P) = ∫ n : ℕ, (n : ℝ) ∂(P.map X) :=
    (integral_map hX.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
  rw [hmap, hX.map_eq, integral_cast_map_succ_geometricMeasure hp]

/-- Geometric idle vacation probability mass function on `ℕ`:
$\mathbb{P}[V = n] = p_a (1 - p_a)^n$ for $n \ge 0$. -/
def geomIdlePMF (pa : ℝ) (n : ℕ) : ℝ :=
  pa * (1 - pa) ^ n

/-- Definitional equation for `geomIdlePMF`. -/
lemma geomIdlePMF_def (pa : ℝ) (n : ℕ) :
    geomIdlePMF pa n = pa * (1 - pa) ^ n := rfl

@[simp, grind =]
lemma geomIdlePMF_zero (pa : ℝ) : geomIdlePMF pa 0 = pa := by
  simp [geomIdlePMF]

/-- Nonnegativity of `geomIdlePMF pa n` for `0 ≤ pa ≤ 1`. -/
lemma geomIdlePMF_nonneg {pa : ℝ} (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) (n : ℕ) :
    0 ≤ geomIdlePMF pa n :=
  mul_nonneg hpa0 (pow_nonneg (sub_nonneg.mpr hpa1) n)

/-- Mean idle vacation duration $Z_a = 1 / p_a - 1$ for Bernoulli arrivals with parameter $p_a$. -/
def meanIdleSlots (pa : ℝ) : ℝ :=
  1 / pa - 1

/-- Definitional equation for `meanIdleSlots`. -/
lemma meanIdleSlots_def (pa : ℝ) :
    meanIdleSlots pa = 1 / pa - 1 := rfl

/-- Algebraic identity $Z_a = 1/p_a - 1 = (1 - p_a)/p_a$ for $p_a \neq 0$. -/
theorem meanIdleSlots_eq_one_sub_div {pa : ℝ} (hpa : pa ≠ 0) :
    meanIdleSlots pa = (1 - pa) / pa := by
  rw [meanIdleSlots_def]
  field_simp

/-- Nonnegativity of `meanIdleSlots pa` for `0 < pa ≤ 1`. -/
theorem meanIdleSlots_nonneg {pa : ℝ} (hpa0 : 0 < pa) (hpa1 : pa ≤ 1) :
    0 ≤ meanIdleSlots pa := by
  rw [meanIdleSlots_eq_one_sub_div hpa0.ne']
  exact div_nonneg (sub_nonneg.mpr hpa1) hpa0.le

/-- Normalization of the geometric idle PMF: $\sum_{n=0}^{\infty} p_a (1 - p_a)^n = 1$
for $0 < p_a \le 1$. -/
theorem hasSum_geomIdlePMF {pa : ℝ} (hpa0 : 0 < pa) (hpa1 : pa ≤ 1) :
    HasSum (geomIdlePMF pa) 1 := by
  convert (hasSum_geometric_of_lt_one
    (sub_nonneg.mpr hpa1) (sub_lt_self 1 hpa0)).mul_left pa using 1
  · rfl
  · rw [sub_sub_cancel, mul_inv_cancel₀ hpa0.ne']

/-- First moment of the geometric idle vacation distribution:
$\sum_{n=0}^{\infty} n \cdot p_a (1 - p_a)^n = 1/p_a - 1 = Z_a$ for $0 < p_a \le 1$. -/
theorem hasSum_mul_geomIdlePMF {pa : ℝ} (hpa0 : 0 < pa) (hpa1 : pa ≤ 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * geomIdlePMF pa n) (meanIdleSlots pa) := by
  have hnorm : ‖(1 - pa : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hpa1)]
    exact sub_lt_self 1 hpa0
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left pa
  have hval : pa * ((1 - pa) / (1 - (1 - pa)) ^ 2) = meanIdleSlots pa := by
    rw [sub_sub_cancel, meanIdleSlots_eq_one_sub_div hpa0.ne']
    have hpa_ne : pa ≠ 0 := hpa0.ne'
    field_simp
  rw [hval] at hs
  convert hs using 1
  ext n
  rw [geomIdlePMF_def]
  ring

/-- Summability of the first-moment series for `geomIdlePMF pa` when $0 < p_a \le 1$. -/
theorem summable_mul_geomIdlePMF {pa : ℝ} (hpa0 : 0 < pa) (hpa1 : pa ≤ 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) * geomIdlePMF pa n) :=
  (hasSum_mul_geomIdlePMF hpa0 hpa1).summable

/-- Series expectation $\sum'_{n=0}^{\infty} n \cdot \mathrm{geomIdlePMF}\,p_a\,n = Z_a$
for $0 < p_a \le 1$. -/
theorem tsum_mul_geomIdlePMF {pa : ℝ} (hpa0 : 0 < pa) (hpa1 : pa ≤ 1) :
    ∑' n : ℕ, (n : ℝ) * geomIdlePMF pa n = meanIdleSlots pa :=
  (hasSum_mul_geomIdlePMF hpa0 hpa1).tsum_eq

/-- Singleton probability mass of `ProbabilityTheory.geometricMeasure p` agrees with
`geomIdlePMF (p : ℝ)` for nonzero `p : unitInterval`. -/
theorem geometricMeasure_real_singleton_eq_geomIdlePMF {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    (ProbabilityTheory.geometricMeasure p).real {n} = geomIdlePMF (p : ℝ) n := by
  rw [geometricMeasure_real_singleton hp, geomIdlePMF_def, mul_comm]

/-- Connection to `TauCeti.Probability.integral_id_map_cast_geometricMeasure`: the mean of the
real-cast geometric measure equals `meanIdleSlots (p : ℝ)` for `p ≠ 0`. -/
theorem integral_id_map_cast_geometricMeasure_eq_meanIdleSlots {p : unitInterval} (hp : p ≠ 0) :
    (∫ x : ℝ, x ∂((ProbabilityTheory.geometricMeasure p).map (Nat.cast : ℕ → ℝ))) =
      meanIdleSlots (p : ℝ) := by
  have hp_ne : (p : ℝ) ≠ 0 := by
    exact_mod_cast Subtype.coe_ne_coe.mpr hp
  rw [TauCeti.Probability.integral_id_map_cast_geometricMeasure, meanIdleSlots_eq_one_sub_div hp_ne]

/-- Any `ℕ`-valued random variable with law `ProbabilityTheory.geometricMeasure p` (`p ≠ 0`) has
expectation `meanIdleSlots (p : ℝ)`. -/
theorem integral_of_hasLaw_geometricMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} (hp : p ≠ 0) {V : Ω → ℕ}
    (hV : ProbabilityTheory.HasLaw V (ProbabilityTheory.geometricMeasure p) P) :
    (∫ ω, (V ω : ℝ) ∂P) = meanIdleSlots (p : ℝ) := by
  have hmap : (∫ ω, (V ω : ℝ) ∂P) =
      ∫ x : ℝ, x ∂((ProbabilityTheory.geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by
    rw [← hV.map_eq,
      integral_map (f := fun x : ℝ ↦ x) Measurable.of_discrete.aemeasurable
        aestronglyMeasurable_id,
      integral_map hV.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [hmap, integral_id_map_cast_geometricMeasure_eq_meanIdleSlots hp]

/-! ### Preemptive Replacement Conditional and Marginal Distributions -/

/-- Conditional probability mass function $\mathbb{P}[\hat{W}_i = m \mid W_i = s]$ of the
effective unpreempted service time $\hat{W}_i$ given total cycle service time $W_i = s$:
$(1 - p_a)^{m-1}$ when $s = m$, $\sum_{n=1}^{s - m + 1} \binom{s - m}{n - 1} p_a^n
(1 - p_a)^{s - n}$ when $m < s$, and $0$ when $s < m$. -/
def preemptiveCondPMF (pa : ℝ) (s m : ℕ) : ℝ :=
  if s = m then (1 - pa) ^ (m - 1)
  else if m < s then
    ∑ n ∈ Finset.Icc 1 (s - m + 1),
      (Nat.choose (s - m) (n - 1) : ℝ) * pa ^ n * (1 - pa) ^ (s - n)
  else 0

/-- Definitional equation for `preemptiveCondPMF`. -/
lemma preemptiveCondPMF_def (pa : ℝ) (s m : ℕ) :
    preemptiveCondPMF pa s m =
      if s = m then (1 - pa) ^ (m - 1)
      else if m < s then
        ∑ n ∈ Finset.Icc 1 (s - m + 1),
          (Nat.choose (s - m) (n - 1) : ℝ) * pa ^ n * (1 - pa) ^ (s - n)
      else 0 := rfl

@[simp, grind =]
lemma preemptiveCondPMF_self (pa : ℝ) (m : ℕ) :
    preemptiveCondPMF pa m m = (1 - pa) ^ (m - 1) := by
  simp [preemptiveCondPMF]

/-- For `s < m`, the conditional probability $\mathbb{P}[\hat{W}_i = m \mid W_i = s]$ vanishes. -/
lemma preemptiveCondPMF_of_lt (pa : ℝ) {s m : ℕ} (hsm : s < m) :
    preemptiveCondPMF pa s m = 0 := by
  have hne : s ≠ m := Nat.ne_of_lt hsm
  have hnot : ¬ m < s := Nat.not_lt.mpr hsm.le
  simp [preemptiveCondPMF, hne, hnot]

/-- Unfolding of `preemptiveCondPMF pa s m` in the strict replacement regime `m < s`. -/
lemma preemptiveCondPMF_of_gt (pa : ℝ) {s m : ℕ} (hms : m < s) :
    preemptiveCondPMF pa s m =
      ∑ n ∈ Finset.Icc 1 (s - m + 1),
        (Nat.choose (s - m) (n - 1) : ℝ) * pa ^ n * (1 - pa) ^ (s - n) := by
  have hne : s ≠ m := (Nat.ne_of_lt hms).symm
  simp [preemptiveCondPMF, hne, hms]

/-- Exact binomial sum reduction for the preemptive conditional PMF: whenever $1 \le m$ and
$m < s$, the sum over replacement counts $n \in \{1, \dots, s - m + 1\}$ collapses to
$p_a (1 - p_a)^{m - 1}$. -/
theorem preemptiveCondPMF_eq_of_gt (pa : ℝ) {s m : ℕ} (hm : 1 ≤ m) (hms : m < s) :
    preemptiveCondPMF pa s m = pa * (1 - pa) ^ (m - 1) := by
  rw [preemptiveCondPMF_of_gt pa hms]
  set l : ℕ := s - m
  have hsl : s = l + m := (Nat.sub_add_cancel hms.le).symm
  have hbij :
      (∑ n ∈ Finset.Icc 1 (l + 1),
        (Nat.choose l (n - 1) : ℝ) * pa ^ n * (1 - pa) ^ (s - n)) =
      ∑ k ∈ Finset.range (l + 1),
        pa * (1 - pa) ^ (m - 1) * (pa ^ k * (1 - pa) ^ (l - k) * (Nat.choose l k : ℝ)) := by
    refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_range]
      omega
    · intro n₁ hn₁ n₂ hn₂ h
      rw [Finset.mem_Icc] at hn₁ hn₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      rw [Finset.mem_Icc] at hn
      have hpow_n : pa ^ n = pa ^ (n - 1) * pa := by
        rw [← pow_succ, Nat.sub_add_cancel hn.1]
      have hpow_s : (1 - pa) ^ (s - n) = (1 - pa) ^ (l - (n - 1)) * (1 - pa) ^ (m - 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_n, hpow_s]
      ring
  rw [hbij, ← Finset.mul_sum, ← add_pow pa (1 - pa) l]
  simp

/-- Nonnegativity of `preemptiveCondPMF pa s m` for $0 \le p_a \le 1$ and $1 \le m$. -/
theorem preemptiveCondPMF_nonneg {pa : ℝ} (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1)
    {s m : ℕ} (hm : 1 ≤ m) :
    0 ≤ preemptiveCondPMF pa s m := by
  rcases lt_trichotomy s m with hlt | rfl | hgt
  · rw [preemptiveCondPMF_of_lt pa hlt]
  · rw [preemptiveCondPMF_self]
    exact pow_nonneg (sub_nonneg.mpr hpa1) _
  · rw [preemptiveCondPMF_eq_of_gt pa hm hgt]
    exact mul_nonneg hpa0 (pow_nonneg (sub_nonneg.mpr hpa1) _)

/-- Normalization of `preemptiveCondPMF pa s` over $m \in \{1, \dots, s\}$ for every $s \ge 1$. -/
theorem sum_Icc_one_preemptiveCondPMF (pa : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ m ∈ Finset.Icc 1 s, preemptiveCondPMF pa s m = 1 := by
  have hsplit : Finset.Icc 1 s = insert s (Finset.Ico 1 s) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnotmem : s ∉ Finset.Ico 1 s := by simp
  rw [hsplit, Finset.sum_insert hnotmem, preemptiveCondPMF_self]
  have hsum_ico :
      (∑ m ∈ Finset.Ico 1 s, preemptiveCondPMF pa s m) =
        ∑ k ∈ Finset.range (s - 1), pa * (1 - pa) ^ k := by
    refine Finset.sum_bij (fun m hm ↦ m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_Ico] at hm₁ hm₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Ico] at hm
      rw [preemptiveCondPMF_eq_of_gt pa hm.1 hm.2]
  rw [hsum_ico]
  have hgeom :
      (∑ k ∈ Finset.range (s - 1), pa * (1 - pa) ^ k) + (1 - pa) ^ (s - 1) = 1 := by
    induction (s - 1) with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hstep : pa * (1 - pa) ^ d + (1 - pa) ^ (d + 1) = (1 - pa) ^ d := by
        rw [pow_succ]
        ring
      rw [hstep, ih]
  linarith

/-- Effective service rate $q_s = \mu + p_a(1 - \mu)$ of the unpreempted packet under Bernoulli
preemptive arrivals with rate $p_a$ and slot service success probability $\mu$. -/
def preemptiveEffectiveRate (μ pa : ℝ) : ℝ :=
  μ + pa * (1 - μ)

/-- Definitional equation for `preemptiveEffectiveRate`. -/
lemma preemptiveEffectiveRate_def (μ pa : ℝ) :
    preemptiveEffectiveRate μ pa = μ + pa * (1 - μ) := rfl

/-- Complement factorization $1 - q_s = (1 - p_a)(1 - \mu)$. -/
theorem one_sub_preemptiveEffectiveRate (μ pa : ℝ) :
    1 - preemptiveEffectiveRate μ pa = (1 - pa) * (1 - μ) := by
  rw [preemptiveEffectiveRate_def]
  ring

/-- Positivity of `preemptiveEffectiveRate μ pa` when `0 < μ` and `0 ≤ pa ≤ 1`. -/
theorem preemptiveEffectiveRate_pos {μ pa : ℝ} (hμ : 0 < μ) (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) :
    0 < preemptiveEffectiveRate μ pa := by
  rw [preemptiveEffectiveRate_def]
  rcases eq_or_lt_of_le hpa1 with rfl | hpa_lt
  · norm_num
  · have h1 : 0 < (1 - pa) * μ := mul_pos (sub_pos.mpr hpa_lt) hμ
    linarith

/-- Upper bound `preemptiveEffectiveRate μ pa ≤ 1` when `μ ≤ 1` and `pa ≤ 1`. -/
theorem preemptiveEffectiveRate_le_one {μ pa : ℝ} (hμ : μ ≤ 1) (hpa1 : pa ≤ 1) :
    preemptiveEffectiveRate μ pa ≤ 1 := by
  have hsub : 0 ≤ 1 - preemptiveEffectiveRate μ pa := by
    rw [one_sub_preemptiveEffectiveRate]
    exact mul_nonneg (sub_nonneg.mpr hpa1) (sub_nonneg.mpr hμ)
  linarith

/-- Preemption increases the effective service rate: $\mu \le q_s$ for $\mu \le 1$ and
$0 \le p_a$. -/
theorem le_preemptiveEffectiveRate {μ pa : ℝ} (hμ : μ ≤ 1) (hpa0 : 0 ≤ pa) :
    μ ≤ preemptiveEffectiveRate μ pa := by
  rw [preemptiveEffectiveRate_def]
  linarith [mul_nonneg hpa0 (sub_nonneg.mpr hμ)]

/-- Monotonicity of `preemptiveEffectiveRate μ pa` in `μ` when `pa ≤ 1`. -/
theorem preemptiveEffectiveRate_mono {μ₁ μ₂ pa : ℝ} (hμ : μ₁ ≤ μ₂) (hpa : pa ≤ 1) :
    preemptiveEffectiveRate μ₁ pa ≤ preemptiveEffectiveRate μ₂ pa := by
  rw [preemptiveEffectiveRate_def, preemptiveEffectiveRate_def]
  have hdiff : (μ₂ + pa * (1 - μ₂)) - (μ₁ + pa * (1 - μ₁)) = (1 - pa) * (μ₂ - μ₁) := by ring
  linarith [mul_nonneg (sub_nonneg.mpr hpa) (sub_nonneg.mpr hμ)]

/-- Bundled `unitInterval` element for `preemptiveEffectiveRate (pμ : ℝ) (pa : ℝ)`. -/
def preemptiveEffectiveUnitInterval (pμ pa : unitInterval) : unitInterval :=
  ⟨preemptiveEffectiveRate (pμ : ℝ) (pa : ℝ),
    by
      rcases eq_or_lt_of_le pμ.2.1 with h0 | hpos
      · rw [preemptiveEffectiveRate_def, ← h0]
        linarith [pa.2.1]
      · exact (preemptiveEffectiveRate_pos hpos pa.2.1 pa.2.2).le,
    preemptiveEffectiveRate_le_one pμ.2.2 pa.2.2⟩

@[simp, grind =]
lemma coe_preemptiveEffectiveUnitInterval (pμ pa : unitInterval) :
    (preemptiveEffectiveUnitInterval pμ pa : ℝ) = preemptiveEffectiveRate (pμ : ℝ) (pa : ℝ) := rfl

/-- Nonzeroness of `preemptiveEffectiveUnitInterval pμ pa` whenever `pμ ≠ 0`. -/
theorem preemptiveEffectiveUnitInterval_ne_zero {pμ pa : unitInterval} (hμ : pμ ≠ 0) :
    preemptiveEffectiveUnitInterval pμ pa ≠ 0 := by
  have hμ_pos : 0 < (pμ : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hμ)
  exact Subtype.coe_ne_coe.mp (preemptiveEffectiveRate_pos hμ_pos pa.2.1 pa.2.2).ne'

/-- Marginal distribution of the effective preemptive service time $\hat{W}_i$: summing
$\mathbb{P}[\hat{W}_i = m \mid W_i = s] \cdot \mathbb{P}[W_i = s]$ over $s \ge 0$ yields the
shifted-geometric PMF with effective rate $q_s = \mu + p_a(1 - \mu)$ for every $m \ge 1$. -/
theorem hasSum_preemptive_marginal_pmf {μ pa : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun s ↦ preemptiveCondPMF pa s m * shiftedGeomPMF μ s)
      (shiftedGeomPMF (preemptiveEffectiveRate μ pa) m) := by
  rw [← hasSum_nat_add_iff' (m + 1)]
  have hfin :
      (∑ s ∈ Finset.range (m + 1), preemptiveCondPMF pa s m * shiftedGeomPMF μ s) =
        preemptiveCondPMF pa m m * shiftedGeomPMF μ m := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · ring
    · intro s hs
      rw [Finset.mem_range] at hs
      rw [preemptiveCondPMF_of_lt pa hs, zero_mul]
  rw [hfin]
  have hm_ne : m ≠ 0 := by omega
  have htail_eq :
      (fun k : ℕ ↦ preemptiveCondPMF pa (k + (m + 1)) m * shiftedGeomPMF μ (k + (m + 1))) =
      fun k : ℕ ↦ (pa * (1 - pa) ^ (m - 1) * μ * (1 - μ) ^ m) * (1 - μ) ^ k := by
    ext k
    have hgt : m < k + (m + 1) := by omega
    have hne : k + (m + 1) ≠ 0 := by omega
    have hsub : k + (m + 1) - 1 = m + k := by omega
    rw [preemptiveCondPMF_eq_of_gt pa hm hgt, shiftedGeomPMF_of_ne_zero μ hne, hsub, pow_add]
    ring
  rw [htail_eq]
  have hgeom := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hμ1) (sub_lt_self 1 hμ0)).mul_left
    (pa * (1 - pa) ^ (m - 1) * μ * (1 - μ) ^ m)
  convert hgeom using 1
  rw [preemptiveCondPMF_self, shiftedGeomPMF_of_ne_zero μ hm_ne,
    shiftedGeomPMF_of_ne_zero (preemptiveEffectiveRate μ pa) hm_ne,
    one_sub_preemptiveEffectiveRate, mul_pow, sub_sub_cancel]
  have hpow_m : (1 - μ) ^ m = (1 - μ) ^ (m - 1) * (1 - μ) := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hμ_ne : μ ≠ 0 := hμ0.ne'
  rw [hpow_m, preemptiveEffectiveRate_def]
  field_simp
  ring

/-- Mean effective service time under preemptive replacement:
$\sum_{m=0}^{\infty} m \cdot \mathbb{P}[\hat{W}_i = m] = 1 / q_s$ for $0 < \mu \le 1$ and
$0 \le p_a \le 1$. -/
theorem hasSum_mul_preemptive_effective_pmf {μ pa : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) :
    HasSum (fun m : ℕ ↦ (m : ℝ) * shiftedGeomPMF (preemptiveEffectiveRate μ pa) m)
      (1 / preemptiveEffectiveRate μ pa) :=
  hasSum_mul_shiftedGeomPMF
    (preemptiveEffectiveRate_pos hμ0 hpa0 hpa1)
    (preemptiveEffectiveRate_le_one hμ1 hpa1)

/-! ### Peak Age of Information Expectations and Upper Bounds -/

/-- Non-preemptive Peak Age of Information formula $A_{i,\mathrm{NP}}(\mu, p_a) = Z_a + 2 / \mu$
as a function of link success probability $\mu$ and packet arrival rate $p_a$. -/
def paoiNonPreemptive (μ pa : ℝ) : ℝ :=
  meanIdleSlots pa + 2 / μ

/-- Definitional equation for `paoiNonPreemptive`. -/
lemma paoiNonPreemptive_def (μ pa : ℝ) :
    paoiNonPreemptive μ pa = meanIdleSlots pa + 2 / μ := rfl

/-- Non-preemptive Peak Age of Information upper bound
$A_{i,\mathrm{NP}}^U = Z_a + 2 / \mu_{\phi,L}$ evaluated at the joint success probability
lower bound $\mu_{\phi,L}$. -/
def paoiNonPreemptiveUpper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) (pa : ℝ) : ℝ :=
  paoiNonPreemptive (jointSuccessProbLower P state p) pa

/-- Definitional equation for `paoiNonPreemptiveUpper`. -/
lemma paoiNonPreemptiveUpper_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) (pa : ℝ) :
    paoiNonPreemptiveUpper P state p pa =
      paoiNonPreemptive (jointSuccessProbLower P state p) pa := rfl

/-- Antitonicity of `paoiNonPreemptive μ pa` in `μ > 0`: a lower bound `0 < μ_L ≤ μ` yields
an upper bound on non-preemptive PAoI. -/
theorem paoiNonPreemptive_antitone {μ_L μ : ℝ} (hμL : 0 < μ_L) (hμ : μ_L ≤ μ) (pa : ℝ) :
    paoiNonPreemptive μ pa ≤ paoiNonPreemptive μ_L pa := by
  rw [paoiNonPreemptive_def, paoiNonPreemptive_def]
  exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) hμL hμ) _

/-- Non-preemptive PAoI upper bound: for any disk-supported random network state under a finite
measure `P` with positive parameters `p` and `0 < μ_{\phi,L}`, the non-preemptive PAoI at the
exact joint success probability $\mu_\phi$ is bounded above by $A_{i,\mathrm{NP}}^U$. -/
theorem paoiNonPreemptive_le_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {state : Ω → FadingDiskState} {p : NetworkParams} (hp : p.IsPositive)
    (hdisk : ∀ ω, (state ω).InDisk p.radius)
    (hμL : 0 < jointSuccessProbLower P state p) (pa : ℝ) :
    paoiNonPreemptive (jointSuccessProb P state p) pa ≤ paoiNonPreemptiveUpper P state p pa := by
  rw [paoiNonPreemptiveUpper_def]
  exact paoiNonPreemptive_antitone hμL (jointSuccessProb_sandwich hp hdisk).1 pa

/-- Series expectation identity for non-preemptive PAoI: summing the weighted terms of
$W_{i-1}$, $V_i$, and $W_i$ yields $Z_a + 2 / \mu$ for $0 < \mu \le 1$ and $0 < p_a \le 1$. -/
theorem paoiNonPreemptive_hasSum_expectation {μ pa : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hpa0 : 0 < pa) (hpa1 : pa ≤ 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * shiftedGeomPMF μ n + (n : ℝ) * geomIdlePMF pa n +
        (n : ℝ) * shiftedGeomPMF μ n)
      (paoiNonPreemptive μ pa) := by
  have hW := hasSum_mul_shiftedGeomPMF hμ0 hμ1
  have hV := hasSum_mul_geomIdlePMF hpa0 hpa1
  have heq : 1 / μ + meanIdleSlots pa + 1 / μ = paoiNonPreemptive μ pa := by
    rw [paoiNonPreemptive_def]
    ring
  rw [← heq]
  exact (hW.add hV).add hW

/-- `tsum` expectation decomposition for non-preemptive PAoI:
$\mathbb{E}[W_{i-1}] + \mathbb{E}[V_i] + \mathbb{E}[W_i] = Z_a + 2/\mu$. -/
theorem paoiNonPreemptive_tsum_expectation {μ pa : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hpa0 : 0 < pa) (hpa1 : pa ≤ 1) :
    (∑' n : ℕ, (n : ℝ) * shiftedGeomPMF μ n) +
      (∑' n : ℕ, (n : ℝ) * geomIdlePMF pa n) +
      (∑' n : ℕ, (n : ℝ) * shiftedGeomPMF μ n) = paoiNonPreemptive μ pa := by
  rw [tsum_mul_shiftedGeomPMF hμ0 hμ1, tsum_mul_geomIdlePMF hpa0 hpa1, paoiNonPreemptive_def]
  ring

/-- Random-variable expectation identity for non-preemptive PAoI: for cycle variables
`W_prev`, `V`, `W` distributed according to `(ProbabilityTheory.geometricMeasure pμ).map Nat.succ`,
`ProbabilityTheory.geometricMeasure pa`, and `(ProbabilityTheory.geometricMeasure pμ).map Nat.succ`
(`pμ ≠ 0`, `pa ≠ 0`), the Bochner expectation of `W_prev + V + W` equals
`paoiNonPreemptive (pμ : ℝ) (pa : ℝ)`. -/
theorem paoiNonPreemptive_eq_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {pμ pa : unitInterval} (hμ : pμ ≠ 0) (hpa : pa ≠ 0) {W_prev V W : Ω → ℕ}
    (hW_prev : ProbabilityTheory.HasLaw W_prev
      ((ProbabilityTheory.geometricMeasure pμ).map Nat.succ) P)
    (hV : ProbabilityTheory.HasLaw V (ProbabilityTheory.geometricMeasure pa) P)
    (hW : ProbabilityTheory.HasLaw W
      ((ProbabilityTheory.geometricMeasure pμ).map Nat.succ) P) :
    (∫ ω, ((W_prev ω + V ω + W ω : ℕ) : ℝ) ∂P) = paoiNonPreemptive (pμ : ℝ) (pa : ℝ) := by
  have hint_Wp : Integrable (fun ω ↦ (W_prev ω : ℝ)) P := by
    have h := integrable_cast_map_succ_geometricMeasure pμ
    rw [← hW_prev.map_eq,
      integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hW_prev.aemeasurable] at h
    exact h
  have hint_V : Integrable (fun ω ↦ (V ω : ℝ)) P := by
    have h : Integrable (Nat.cast : ℕ → ℝ) (ProbabilityTheory.geometricMeasure pa) :=
      TauCeti.Probability.integrable_cast_geometricMeasure
    rw [← hV.map_eq,
      integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hV.aemeasurable] at h
    exact h
  have hint_W : Integrable (fun ω ↦ (W ω : ℝ)) P := by
    have h := integrable_cast_map_succ_geometricMeasure pμ
    rw [← hW.map_eq,
      integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hW.aemeasurable] at h
    exact h
  have hcast : (fun ω ↦ ((W_prev ω + V ω + W ω : ℕ) : ℝ)) =
      fun ω ↦ ((W_prev ω : ℝ) + (V ω : ℝ)) + (W ω : ℝ) := by
    ext ω
    push_cast
    ring
  have h1 : (∫ ω, ((W_prev ω : ℝ) + (V ω : ℝ)) + (W ω : ℝ) ∂P) =
      (∫ ω, (W_prev ω : ℝ) + (V ω : ℝ) ∂P) + ∫ ω, (W ω : ℝ) ∂P :=
    integral_add (hint_Wp.add hint_V) hint_W
  have h2 : (∫ ω, (W_prev ω : ℝ) + (V ω : ℝ) ∂P) =
      (∫ ω, (W_prev ω : ℝ) ∂P) + ∫ ω, (V ω : ℝ) ∂P :=
    integral_add hint_Wp hint_V
  rw [hcast, h1, h2,
    integral_of_hasLaw_map_succ_geometricMeasure hμ hW_prev,
    integral_of_hasLaw_geometricMeasure hpa hV,
    integral_of_hasLaw_map_succ_geometricMeasure hμ hW, paoiNonPreemptive_def]
  ring

/-- Preemptive Peak Age of Information formula
$A_{i,\mathrm{P}}(\mu, p_a) = Z_a + 1 / \mu + 1 / q_s$ where
$q_s = \mu + p_a(1 - \mu)$. -/
def paoiPreemptive (μ pa : ℝ) : ℝ :=
  meanIdleSlots pa + 1 / μ + 1 / preemptiveEffectiveRate μ pa

/-- Definitional equation for `paoiPreemptive`. -/
lemma paoiPreemptive_def (μ pa : ℝ) :
    paoiPreemptive μ pa = meanIdleSlots pa + 1 / μ + 1 / preemptiveEffectiveRate μ pa := rfl

/-- Preemptive Peak Age of Information upper bound
$A_{i,\mathrm{P}}^U = Z_a + 1 / \mu_{\phi,L} + 1 / q_{s,L}$ evaluated at the joint success
probability lower bound $\mu_{\phi,L}$. -/
def paoiPreemptiveUpper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) (pa : ℝ) : ℝ :=
  paoiPreemptive (jointSuccessProbLower P state p) pa

/-- Definitional equation for `paoiPreemptiveUpper`. -/
lemma paoiPreemptiveUpper_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) (pa : ℝ) :
    paoiPreemptiveUpper P state p pa =
      paoiPreemptive (jointSuccessProbLower P state p) pa := rfl

/-- Antitonicity of `paoiPreemptive μ pa` in `μ > 0` for `0 ≤ pa ≤ 1`: a lower bound
`0 < μ_L ≤ μ` yields an upper bound on preemptive PAoI. -/
theorem paoiPreemptive_antitone {μ_L μ pa : ℝ} (hμL : 0 < μ_L) (hμ : μ_L ≤ μ)
    (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) :
    paoiPreemptive μ pa ≤ paoiPreemptive μ_L pa := by
  rw [paoiPreemptive_def, paoiPreemptive_def]
  have h1 : 1 / μ ≤ 1 / μ_L := one_div_le_one_div_of_le hμL hμ
  have hqs_pos : 0 < preemptiveEffectiveRate μ_L pa := preemptiveEffectiveRate_pos hμL hpa0 hpa1
  have hqs_le : preemptiveEffectiveRate μ_L pa ≤ preemptiveEffectiveRate μ pa :=
    preemptiveEffectiveRate_mono hμ hpa1
  have h2 : 1 / preemptiveEffectiveRate μ pa ≤ 1 / preemptiveEffectiveRate μ_L pa :=
    one_div_le_one_div_of_le hqs_pos hqs_le
  linarith

/-- Preemptive PAoI upper bound: for any disk-supported random network state under a finite
measure `P` with positive parameters `p`, `0 < μ_{\phi,L}`, and `0 ≤ p_a ≤ 1`, the preemptive
PAoI at the exact joint success probability $\mu_\phi$ is bounded above by $A_{i,\mathrm{P}}^U$. -/
theorem paoiPreemptive_le_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {state : Ω → FadingDiskState} {p : NetworkParams} (hp : p.IsPositive)
    (hdisk : ∀ ω, (state ω).InDisk p.radius)
    (hμL : 0 < jointSuccessProbLower P state p) {pa : ℝ} (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) :
    paoiPreemptive (jointSuccessProb P state p) pa ≤ paoiPreemptiveUpper P state p pa := by
  rw [paoiPreemptiveUpper_def]
  exact paoiPreemptive_antitone hμL (jointSuccessProb_sandwich hp hdisk).1 hpa0 hpa1

/-- Series expectation identity for preemptive PAoI: summing the weighted terms of
$\hat{W}_{i-1}$, $V_i$, and $W_i$ yields $Z_a + 1 / \mu + 1 / q_s$ for $0 < \mu \le 1$ and
$0 < p_a \le 1$. -/
theorem paoiPreemptive_hasSum_expectation {μ pa : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hpa0 : 0 < pa) (hpa1 : pa ≤ 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * shiftedGeomPMF (preemptiveEffectiveRate μ pa) n +
        (n : ℝ) * geomIdlePMF pa n + (n : ℝ) * shiftedGeomPMF μ n)
      (paoiPreemptive μ pa) := by
  have hWhat := hasSum_mul_preemptive_effective_pmf hμ0 hμ1 hpa0.le hpa1
  have hV := hasSum_mul_geomIdlePMF hpa0 hpa1
  have hW := hasSum_mul_shiftedGeomPMF hμ0 hμ1
  have heq : 1 / preemptiveEffectiveRate μ pa + meanIdleSlots pa + 1 / μ =
      paoiPreemptive μ pa := by
    rw [paoiPreemptive_def]
    ring
  rw [← heq]
  exact (hWhat.add hV).add hW

/-- `tsum` expectation decomposition for preemptive PAoI:
$\mathbb{E}[\hat{W}_{i-1}] + \mathbb{E}[V_i] + \mathbb{E}[W_i] = Z_a + 1/\mu + 1/q_s$. -/
theorem paoiPreemptive_tsum_expectation {μ pa : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hpa0 : 0 < pa) (hpa1 : pa ≤ 1) :
    (∑' n : ℕ, (n : ℝ) * shiftedGeomPMF (preemptiveEffectiveRate μ pa) n) +
      (∑' n : ℕ, (n : ℝ) * geomIdlePMF pa n) +
      (∑' n : ℕ, (n : ℝ) * shiftedGeomPMF μ n) = paoiPreemptive μ pa := by
  rw [(hasSum_mul_preemptive_effective_pmf hμ0 hμ1 hpa0.le hpa1).tsum_eq,
    tsum_mul_geomIdlePMF hpa0 hpa1, tsum_mul_shiftedGeomPMF hμ0 hμ1, paoiPreemptive_def]
  ring

/-- Random-variable expectation identity for preemptive PAoI: for cycle variables
`W_hat`, `V`, `W` distributed according to
`(ProbabilityTheory.geometricMeasure (preemptiveEffectiveUnitInterval pμ pa)).map Nat.succ`,
`ProbabilityTheory.geometricMeasure pa`, and
`(ProbabilityTheory.geometricMeasure pμ).map Nat.succ` (`pμ ≠ 0`, `pa ≠ 0`), the Bochner
expectation of `W_hat + V + W` equals `paoiPreemptive (pμ : ℝ) (pa : ℝ)`. -/
theorem paoiPreemptive_eq_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {pμ pa : unitInterval} (hμ : pμ ≠ 0) (hpa : pa ≠ 0) {W_hat V W : Ω → ℕ}
    (hW_hat : ProbabilityTheory.HasLaw W_hat
      ((ProbabilityTheory.geometricMeasure (preemptiveEffectiveUnitInterval pμ pa)).map Nat.succ)
      P)
    (hV : ProbabilityTheory.HasLaw V (ProbabilityTheory.geometricMeasure pa) P)
    (hW : ProbabilityTheory.HasLaw W
      ((ProbabilityTheory.geometricMeasure pμ).map Nat.succ) P) :
    (∫ ω, ((W_hat ω + V ω + W ω : ℕ) : ℝ) ∂P) = paoiPreemptive (pμ : ℝ) (pa : ℝ) := by
  have hint_What : Integrable (fun ω ↦ (W_hat ω : ℝ)) P := by
    have h :=
      integrable_cast_map_succ_geometricMeasure (preemptiveEffectiveUnitInterval pμ pa)
    rw [← hW_hat.map_eq,
      integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hW_hat.aemeasurable] at h
    exact h
  have hint_V : Integrable (fun ω ↦ (V ω : ℝ)) P := by
    have h : Integrable (Nat.cast : ℕ → ℝ) (ProbabilityTheory.geometricMeasure pa) :=
      TauCeti.Probability.integrable_cast_geometricMeasure
    rw [← hV.map_eq,
      integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hV.aemeasurable] at h
    exact h
  have hint_W : Integrable (fun ω ↦ (W ω : ℝ)) P := by
    have h := integrable_cast_map_succ_geometricMeasure pμ
    rw [← hW.map_eq,
      integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hW.aemeasurable] at h
    exact h
  have hcast : (fun ω ↦ ((W_hat ω + V ω + W ω : ℕ) : ℝ)) =
      fun ω ↦ ((W_hat ω : ℝ) + (V ω : ℝ)) + (W ω : ℝ) := by
    ext ω
    push_cast
    ring
  have h1 : (∫ ω, ((W_hat ω : ℝ) + (V ω : ℝ)) + (W ω : ℝ) ∂P) =
      (∫ ω, (W_hat ω : ℝ) + (V ω : ℝ) ∂P) + ∫ ω, (W ω : ℝ) ∂P :=
    integral_add (hint_What.add hint_V) hint_W
  have h2 : (∫ ω, (W_hat ω : ℝ) + (V ω : ℝ) ∂P) =
      (∫ ω, (W_hat ω : ℝ) ∂P) + ∫ ω, (V ω : ℝ) ∂P :=
    integral_add hint_What hint_V
  rw [hcast, h1, h2,
    integral_of_hasLaw_map_succ_geometricMeasure (preemptiveEffectiveUnitInterval_ne_zero hμ)
      hW_hat,
    coe_preemptiveEffectiveUnitInterval,
    integral_of_hasLaw_geometricMeasure hpa hV,
    integral_of_hasLaw_map_succ_geometricMeasure hμ hW, paoiPreemptive_def]
  ring

/-- Preemptive queueing outperforms non-preemptive queueing in expected peak AoI:
$A_{i,\mathrm{P}}(\mu, p_a) \le A_{i,\mathrm{NP}}(\mu, p_a)$ for all $0 < \mu \le 1$ and
$0 \le p_a$. -/
theorem paoiPreemptive_le_paoiNonPreemptive {μ pa : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hpa0 : 0 ≤ pa) :
    paoiPreemptive μ pa ≤ paoiNonPreemptive μ pa := by
  rw [paoiPreemptive_def, paoiNonPreemptive_def]
  have hle : 1 / preemptiveEffectiveRate μ pa ≤ 1 / μ :=
    one_div_le_one_div_of_le hμ0 (le_preemptiveEffectiveRate hμ1 hpa0)
  have htwo : 2 / μ = 1 / μ + 1 / μ := by ring
  linarith

/-- Preemptive PAoI upper bound is at most the non-preemptive PAoI upper bound under any
probability measure `P` with positive `jointSuccessProbLower P state p` and `0 ≤ pa`. -/
theorem paoiPreemptiveUpper_le_paoiNonPreemptiveUpper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {state : Ω → FadingDiskState} {p : NetworkParams}
    (hμL : 0 < jointSuccessProbLower P state p) {pa : ℝ} (hpa0 : 0 ≤ pa) :
    paoiPreemptiveUpper P state p pa ≤ paoiNonPreemptiveUpper P state p pa := by
  rw [paoiPreemptiveUpper_def, paoiNonPreemptiveUpper_def]
  have hμ1 : jointSuccessProbLower P state p ≤ 1 := by
    rw [jointSuccessProbLower_def]
    exact measureReal_le_one
  exact paoiPreemptive_le_paoiNonPreemptive hμL hμ1 hpa0

/-- Non-vacuity witness for `paoiNonPreemptive_le_upper` and `paoiPreemptive_le_upper` on the
deterministic baseline configuration `defaultFadingDiskState` and `defaultNetworkParams`. -/
theorem paoi_upper_defaultFadingDiskState_witness {pa : ℝ} (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) :
    let P : Measure Unit := Measure.dirac ()
    let state : Unit → FadingDiskState := fun _ ↦ defaultFadingDiskState
    (∀ ω, (state ω).InDisk defaultNetworkParams.radius) ∧
      0 < jointSuccessProbLower P state defaultNetworkParams ∧
      paoiNonPreemptive (jointSuccessProb P state defaultNetworkParams) pa ≤
        paoiNonPreemptiveUpper P state defaultNetworkParams pa ∧
      paoiPreemptive (jointSuccessProb P state defaultNetworkParams) pa ≤
        paoiPreemptiveUpper P state defaultNetworkParams pa := by
  intro P state
  have hfin : IsFiniteMeasure (Measure.dirac ()) :=
    ⟨by rw [Measure.dirac_apply () Set.univ]; simp⟩
  have : IsFiniteMeasure P := hfin
  have hdisk : ∀ ω, (state ω).InDisk defaultNetworkParams.radius :=
    fun _ ↦ defaultFadingDiskState_inDisk
  have hμL : 0 < jointSuccessProbLower P state defaultNetworkParams :=
    jointSuccessProbLower_defaultFadingDiskState_pos
  exact ⟨hdisk, hμL,
    paoiNonPreemptive_le_upper defaultNetworkParams_isPositive hdisk hμL pa,
    paoiPreemptive_le_upper defaultNetworkParams_isPositive hdisk hμL hpa0 hpa1⟩

/-! ### Derivatives and Simultaneous Slot-Partitioning Optimization Equivalence -/

/-- Derivative of non-preemptive PAoI $A_{i,\mathrm{NP}}(\mu, p_a)$ with respect to $\mu \neq 0$:
$\frac{d}{d\mu} A_{i,\mathrm{NP}}(\mu, p_a) = -2 / \mu^2$. -/
theorem hasDerivAt_paoiNonPreemptive {μ : ℝ} (hμ : μ ≠ 0) (pa : ℝ) :
    HasDerivAt (fun x ↦ paoiNonPreemptive x pa) (-2 / μ ^ 2) μ := by
  have hd : HasDerivAt (fun x : ℝ ↦ meanIdleSlots pa + 2 * x⁻¹) (0 + 2 * (-(μ ^ 2)⁻¹)) μ :=
    (hasDerivAt_const μ (meanIdleSlots pa)).add ((hasDerivAt_inv hμ).const_mul 2)
  convert hd using 1
  · ext x
    rw [paoiNonPreemptive_def, div_eq_mul_inv]
  · ring

/-- Derivative of preemptive PAoI $A_{i,\mathrm{P}}(\mu, p_a)$ with respect to $\mu$:
$\frac{d}{d\mu} A_{i,\mathrm{P}}(\mu, p_a) = -1 / \mu^2 - (1 - p_a) / (\mu + p_a(1 - \mu))^2$
whenever $\mu \neq 0$ and $q_s = \mu + p_a(1 - \mu) \neq 0$. -/
theorem hasDerivAt_paoiPreemptive {μ pa : ℝ} (hμ : μ ≠ 0)
    (hqs : preemptiveEffectiveRate μ pa ≠ 0) :
    HasDerivAt (fun x ↦ paoiPreemptive x pa)
      (-1 / μ ^ 2 - (1 - pa) / (preemptiveEffectiveRate μ pa) ^ 2) μ := by
  have hd_qs : HasDerivAt (fun x : ℝ ↦ preemptiveEffectiveRate x pa) (1 - pa) μ := by
    convert ((hasDerivAt_id μ).const_mul (1 - pa)).add_const pa using 1
    · ext x
      rw [preemptiveEffectiveRate_def]
      dsimp
      ring
    · ring
  have hd_inv_qs : HasDerivAt (fun x : ℝ ↦ (preemptiveEffectiveRate x pa)⁻¹)
      (-(1 - pa) / (preemptiveEffectiveRate μ pa) ^ 2) μ :=
    hd_qs.inv hqs
  have hd : HasDerivAt
      (fun x : ℝ ↦ meanIdleSlots pa + x⁻¹ + (preemptiveEffectiveRate x pa)⁻¹)
      (0 + -(μ ^ 2)⁻¹ + -(1 - pa) / (preemptiveEffectiveRate μ pa) ^ 2) μ :=
    ((hasDerivAt_const μ (meanIdleSlots pa)).add (hasDerivAt_inv hμ)).add hd_inv_qs
  convert hd using 1
  · ext x
    rw [paoiPreemptive_def, one_div, one_div]
  · ring

/-- For any $\mu > 0$ and $p_a \le 1$, the derivative of $A_{i,\mathrm{P}}(\mu, p_a)$ with
respect to $\mu$ is strictly negative:
$-1 / \mu^2 - (1 - p_a) / (\mu + p_a(1 - \mu))^2 < 0$. -/
theorem deriv_paoiPreemptive_lt_zero {μ pa : ℝ} (hμ : 0 < μ) (hpa1 : pa ≤ 1) :
    -1 / μ ^ 2 - (1 - pa) / (preemptiveEffectiveRate μ pa) ^ 2 < 0 := by
  have h1 : 0 < 1 / μ ^ 2 := div_pos one_pos (sq_pos_of_pos hμ)
  have h2 : 0 ≤ (1 - pa) / (preemptiveEffectiveRate μ pa) ^ 2 :=
    div_nonneg (sub_nonneg.mpr hpa1) (sq_nonneg _)
  have hrew : -1 / μ ^ 2 - (1 - pa) / (preemptiveEffectiveRate μ pa) ^ 2 =
      -(1 / μ ^ 2 + (1 - pa) / (preemptiveEffectiveRate μ pa) ^ 2) := by ring
  linarith

/-- Strict antitonicity of non-preemptive PAoI in $\mu > 0$:
$0 < \mu_1 < \mu_2 \implies A_{i,\mathrm{NP}}(\mu_2, p_a) < A_{i,\mathrm{NP}}(\mu_1, p_a)$. -/
theorem paoiNonPreemptive_strictAnti {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (h12 : μ₁ < μ₂) (pa : ℝ) :
    paoiNonPreemptive μ₂ pa < paoiNonPreemptive μ₁ pa := by
  rw [paoiNonPreemptive_def, paoiNonPreemptive_def]
  exact add_lt_add_right (div_lt_div_of_pos_left two_pos hμ₁ h12) _

/-- Strict antitonicity of preemptive PAoI in $\mu > 0$ for $p_a \in [0, 1]$:
$0 < \mu_1 < \mu_2 \implies A_{i,\mathrm{P}}(\mu_2, p_a) < A_{i,\mathrm{P}}(\mu_1, p_a)$. -/
theorem paoiPreemptive_strictAnti {μ₁ μ₂ pa : ℝ} (hμ₁ : 0 < μ₁) (h12 : μ₁ < μ₂)
    (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) :
    paoiPreemptive μ₂ pa < paoiPreemptive μ₁ pa := by
  rw [paoiPreemptive_def, paoiPreemptive_def]
  have h1 : 1 / μ₂ < 1 / μ₁ := one_div_lt_one_div_of_lt hμ₁ h12
  have hqs_pos : 0 < preemptiveEffectiveRate μ₁ pa := preemptiveEffectiveRate_pos hμ₁ hpa0 hpa1
  have hqs_le : preemptiveEffectiveRate μ₁ pa ≤ preemptiveEffectiveRate μ₂ pa :=
    preemptiveEffectiveRate_mono h12.le hpa1
  have h2 : 1 / preemptiveEffectiveRate μ₂ pa ≤ 1 / preemptiveEffectiveRate μ₁ pa :=
    one_div_le_one_div_of_le hqs_pos hqs_le
  linarith

/-- A slot-partitioning factor $\xi^* \in S$ minimizes the non-preemptive PAoI upper bound
$A_{i,\mathrm{NP}}(\mu_L(\xi), p_a)$ on $S$ if and only if $\xi^*$ maximizes the JSP lower bound
$\mu_L(\xi)$ on $S$. -/
theorem isMinOn_paoiNonPreemptive_iff_isMaxOn {S : Set ℝ} {μL : ℝ → ℝ}
    (hpos : ∀ ξ ∈ S, 0 < μL ξ) {ξ_star : ℝ} (hstar : ξ_star ∈ S) (pa : ℝ) :
    (∀ ξ ∈ S, paoiNonPreemptive (μL ξ_star) pa ≤ paoiNonPreemptive (μL ξ) pa) ↔
      (∀ ξ ∈ S, μL ξ ≤ μL ξ_star) := by
  constructor
  · intro hmin ξ hξ
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge (hmin ξ hξ) (paoiNonPreemptive_strictAnti (hpos ξ_star hstar) hlt pa)
  · intro hmax ξ hξ
    exact paoiNonPreemptive_antitone (hpos ξ hξ) (hmax ξ hξ) pa

/-- A slot-partitioning factor $\xi^* \in S$ minimizes the preemptive PAoI upper bound
$A_{i,\mathrm{P}}(\mu_L(\xi), p_a)$ on $S$ ($p_a \in [0, 1]$) if and only if $\xi^*$ maximizes
the JSP lower bound $\mu_L(\xi)$ on $S$. -/
theorem isMinOn_paoiPreemptive_iff_isMaxOn {S : Set ℝ} {μL : ℝ → ℝ}
    (hpos : ∀ ξ ∈ S, 0 < μL ξ) {ξ_star : ℝ} (hstar : ξ_star ∈ S)
    {pa : ℝ} (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) :
    (∀ ξ ∈ S, paoiPreemptive (μL ξ_star) pa ≤ paoiPreemptive (μL ξ) pa) ↔
      (∀ ξ ∈ S, μL ξ ≤ μL ξ_star) := by
  constructor
  · intro hmin ξ hξ
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge (hmin ξ hξ)
      (paoiPreemptive_strictAnti (hpos ξ_star hstar) hlt hpa0 hpa1)
  · intro hmax ξ hξ
    exact paoiPreemptive_antitone (hpos ξ hξ) (hmax ξ hξ) hpa0 hpa1

/-- Simultaneous slot-partitioning optimization equivalence across queuing disciplines: for any
positive JSP lower bound $\mu_L$ on $S$ and arrival probability $p_a \in [0, 1]$, the optimal
slot-partitioning factors $\xi^* \in S$ minimizing $A_{i,\mathrm{P}}(\mu_L(\xi), p_a)$ coincide
with those minimizing $A_{i,\mathrm{NP}}(\mu_L(\xi), p_a)$. -/
theorem isMinOn_paoiPreemptive_iff_isMinOn_paoiNonPreemptive {S : Set ℝ} {μL : ℝ → ℝ}
    (hpos : ∀ ξ ∈ S, 0 < μL ξ) {ξ_star : ℝ} (hstar : ξ_star ∈ S)
    {pa : ℝ} (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) :
    (∀ ξ ∈ S, paoiPreemptive (μL ξ_star) pa ≤ paoiPreemptive (μL ξ) pa) ↔
      (∀ ξ ∈ S, paoiNonPreemptive (μL ξ_star) pa ≤ paoiNonPreemptive (μL ξ) pa) :=
  (isMinOn_paoiPreemptive_iff_isMaxOn hpos hstar hpa0 hpa1).trans
    (isMinOn_paoiNonPreemptive_iff_isMaxOn hpos hstar pa).symm

/-- Appendix E boundary-overlap discrepancy (`arXiv:2501.10743v1`, Appendix E,
`Main_Document_Double_Column.tex:790-798`): the printed display lists three branches: $p_a$ for
$(s = 1)$, $\sum_{n=1}^{(s-m)+1} \binom{s-m}{n-1} p_a^n (1 - p_a)^{s-n}$ for $(s \ge m > 1)$
(which equals $p_a (1 - p_a)^{m-1}$ at $s = m$), and $(1 - p_a)^{m-1}$ for $(s = m)$, which
overlap at $s = m$ and disagree whenever $p_a < 1$, while the $s = 1$ branch $p_a$ disagrees
with $(1 - p_a)^{1-1} = 1$ whenever $p_a < 1$. -/
theorem paperPreemptiveBranch_overlap_ne {pa : ℝ} (hpa1 : pa < 1) (m : ℕ) :
    pa * (1 - pa) ^ (m - 1) ≠ (1 - pa) ^ (m - 1) := by
  intro heq
  have hpow : 0 < (1 - pa) ^ (m - 1) := pow_pos (sub_pos.mpr hpa1) (m - 1)
  have hpa_eq : pa = 1 := by
    apply mul_right_cancel₀ hpow.ne'
    rw [heq, one_mul]
  linarith

/-- Appendix E $s = 1$ branch discrepancy (`arXiv:2501.10743v1`, Appendix E,
`Main_Document_Double_Column.tex:790-798`): the printed $s = 1$ branch assigns $p_a$, whereas
`preemptiveCondPMF pa 1 1 = (1 - pa) ^ 0 = 1`, so the two values disagree whenever $p_a < 1$. -/
theorem paperPreemptiveBranch_s_one_ne {pa : ℝ} (hpa1 : pa < 1) :
    pa ≠ preemptiveCondPMF pa 1 1 := by
  rw [preemptiveCondPMF_self, Nat.sub_self, pow_zero]
  exact hpa1.ne

/-- Section V derivative denominator discrepancy (`arXiv:2501.10743v1`, Section V, lines 460–461):
the displayed expression
$-\frac{1}{\mu_{\phi,L}^2} - \frac{1 - p_a}{(\mu_{\phi,L} + p_a(1 - \mu_{\phi,L})^2)^2}$
with $(1 - \mu_{\phi,L})^2$ inside the denominator differs from the exact derivative
$-\frac{1}{\mu_{\phi,L}^2} - \frac{1 - p_a}{(\mu_{\phi,L} + p_a(1 - \mu_{\phi,L}))^2}$ of
`paoiPreemptive · pa` (`hasDerivAt_paoiPreemptive`) for every $\mu \in (0, 1)$ and
$p_a \in (0, 1)$. -/
theorem paperDerivPaoiPreemptive_ne_deriv {μ pa : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hpa0 : 0 < pa) (hpa1 : pa < 1) :
    -1 / μ ^ 2 - (1 - pa) / (μ + pa * (1 - μ) ^ 2) ^ 2 ≠
      -1 / μ ^ 2 - (1 - pa) / (preemptiveEffectiveRate μ pa) ^ 2 := by
  intro heq
  rw [preemptiveEffectiveRate_def] at heq
  have hdiv : (1 - pa) / (μ + pa * (1 - μ) ^ 2) ^ 2 =
      (1 - pa) / (μ + pa * (1 - μ)) ^ 2 := by linarith
  have h1mμ : 0 < 1 - μ := sub_pos.mpr hμ1
  have h1mpa : 0 < 1 - pa := sub_pos.mpr hpa1
  have hden1 : 0 < μ + pa * (1 - μ) ^ 2 := by positivity
  have hden2 : 0 < μ + pa * (1 - μ) := by positivity
  have hlt_den : μ + pa * (1 - μ) ^ 2 < μ + pa * (1 - μ) := by
    have hsq : (1 - μ) ^ 2 < 1 - μ := by
      calc (1 - μ) ^ 2 = (1 - μ) * (1 - μ) := sq (1 - μ)
        _ < 1 * (1 - μ) := mul_lt_mul_of_pos_right (by linarith) h1mμ
        _ = 1 - μ := one_mul (1 - μ)
    linarith [mul_lt_mul_of_pos_left hsq hpa0]
  have hlt_sq : (μ + pa * (1 - μ) ^ 2) ^ 2 < (μ + pa * (1 - μ)) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos hden1, abs_of_pos hden2]; exact hlt_den)
  have hgt_div : (1 - pa) / (μ + pa * (1 - μ)) ^ 2 <
      (1 - pa) / (μ + pa * (1 - μ) ^ 2) ^ 2 :=
    div_lt_div_of_pos_left h1mpa (sq_pos_of_pos hden1) hlt_sq
  linarith

end Papers.arxiv_2501_10743
