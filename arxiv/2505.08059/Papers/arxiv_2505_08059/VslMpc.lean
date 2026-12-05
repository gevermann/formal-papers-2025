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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_08059.KinematicWave

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable Speed Limit Model Predictive Control and I-880N Calibration

Formalization under standard Lean axioms of the Model Predictive Control (MPC) tracking
objective, upstream point-queue conservation law, discrete-time delay-budget dynamics, binary
feasibility reduction, triangular fundamental diagram speed-limit inversion, and Interstate 880N
empirical calibration from Sections 3.3 and 3.4 of Hammerl, Seshadri, Rasmussen, and Nielsen
(`arXiv:2505.08059`).

## Main declarations

- **Tracking objective and point-queue dynamics**:
  `vslTrackingObjective`, `vslTrackingObjective_nonneg`, `vslTrackingObjective_eq_zero`,
  `convexOn_vslTrackingObjective`, `pointQueueInflow`, `pointQueueDrift`,
  `pointQueue_nonneg_of_hasDerivAt`, `pointQueue_integral_balance`, `pointQueueDrift_eq_zero_of_le`.
- **Discrete-time MPC recursion and delay-budget trajectory**:
  `nextQueueLen`, `nextCumDelay`, `nextCumVehicles`, `vslQueueSeq`, `vslDelaySeq`,
  `vslVehiclesSeq`, `vslQueueSeq_nonneg`, `vslVehiclesSeq_eq_sum`, `totalExcessDelay`,
  `maxAdmittedVolume`, `delayBudgetAt`, `delayBudgetAt_zero`, `delayBudgetAt_self`,
  `delayBudgetAt_monotone`, `delayBudgetAt_antitone_exponent`.
- **Per-step MPC optimization, speed-limit inversion, and low-demand override**:
  `predictedNextDelay`, `binaryMpcControl`, `binaryMpcControl_optimal_of_max_feasible`,
  `binaryMpcControl_optimal_binarySet`, `not_binaryMpcControl_optimal_interval`,
  `triangularDiagram_maxDensity_of_flux_eq`, `triangularDiagram_vslSpeed_eq`, `vslMpcControl`,
  `vslLowDemand_eq`.
- **Section 3.4 I-880N calibration and verified formula discrepancies**:
  `detUpstreamFlow`, `not_continuousAt_detUpstreamFlow`, `stochUpstreamFlowPrinted`,
  `not_stochUpstreamFlowPrinted_consistent`, `repairedTriangularDemand`,
  `continuous_repairedTriangularDemand`, `calibratedVslSpeed`, `calibratedVslTravelTime`,
  `not_monotoneOn_predictedNextDelay_calibrated`.

## Source correspondence

Correspondence to `elsarticle-template-harv.tex`
(`arXiv:2505.08059`):
- Section 3.3, lines 412–433:
  `vslTrackingObjective`, `convexOn_vslTrackingObjective`, `pointQueueInflow`, `pointQueueDrift`,
  `pointQueue_nonneg_of_hasDerivAt`, `pointQueue_integral_balance`, `pointQueueDrift_eq_zero_of_le`.
- Section 3.3, lines 434–514: `nextQueueLen`, `nextCumDelay`, `nextCumVehicles`, `vslQueueSeq`,
  `vslDelaySeq`, `vslVehiclesSeq`, `totalExcessDelay`, `maxAdmittedVolume`, `delayBudgetAt`,
  `delayBudgetAt_antitone_exponent`, `predictedNextDelay`, `binaryMpcControl`,
  `binaryMpcControl_optimal_of_max_feasible`, `binaryMpcControl_optimal_binarySet`,
  `not_binaryMpcControl_optimal_interval`, `triangularDiagram_maxDensity_of_flux_eq`,
  `triangularDiagram_vslSpeed_eq`, `vslMpcControl`, `vslLowDemand_eq`.
- Section 3.4, lines 536–574: `detUpstreamFlow`, `not_continuousAt_detUpstreamFlow`,
  `stochUpstreamFlowPrinted`, `not_stochUpstreamFlowPrinted_consistent`,
  `repairedTriangularDemand`, `calibratedVslSpeed`, `calibratedVslTravelTime`,
  `not_monotoneOn_predictedNextDelay_calibrated`.

## Formalization Notes

Four discrepancies in Section 3.3–3.4 of `elsarticle-template-harv.tex` (`arXiv:2505.08059`):
1. Section 3.3, lines 494–501: when $\tilde{D}_{k+1}(u^{\max}) > D_{k+1}^{\max}$, the binary
   rule falls back to $u^{\min}$ instead of solving the interval program over $[u^{\min},
   u^{\max}]$ (`not_binaryMpcControl_optimal_interval`).
2. Section 3.4, Equation `\label{eq:det_up}` (lines 536–543): the printed SLSQP segments do not
   meet continuously at $t_p = 1.5$ ($6466.305 \ne 6778.255$, `not_continuousAt_detUpstreamFlow`).
3. Section 3.4, Equation `\label{eq:stoch_up}` (lines 545–554): at $q_p = 6620$, the printed
   formula misses $q_p$ at $x = 1.5$, jumps at $x = 1.5$, and misses $5227.33$ at $x = 3$
   (`not_stochUpstreamFlowPrinted_consistent`).
4. Section 3.3, line 494 & Section 3.4, Equation `\label{eq:meter_to_vsl}` (lines 565–574): under
   the calibrated travel time, $\tilde{D}_{k+1}$ has slope $-5/3600$ on $[5800, 6240]$ at
   $d = 6500$ rather than being monotone (`not_monotoneOn_predictedNextDelay_calibrated`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2505_08059

/-! ### Section 3.3: L¹ Tracking Objective and Point-Queue Dynamics -/

/-- $L^1$ Model Predictive Control tracking objective $|T_{\mathrm{avg}} - T^*_{\mathrm{avg}}|$
measuring the absolute deviation from the target average travel time. -/
def vslTrackingObjective (Tavg Tstar : ℝ) : ℝ :=
  |Tavg - Tstar|

lemma vslTrackingObjective_def :
    vslTrackingObjective = fun Tavg Tstar ↦ |Tavg - Tstar| :=
  rfl

@[simp, grind =]
lemma vslTrackingObjective_apply (Tavg Tstar : ℝ) :
    vslTrackingObjective Tavg Tstar = |Tavg - Tstar| :=
  rfl

/-- Nonnegativity of the $L^1$ tracking objective. -/
theorem vslTrackingObjective_nonneg (Tavg Tstar : ℝ) :
    0 ≤ vslTrackingObjective Tavg Tstar :=
  abs_nonneg _

/-- Zero characterization of the $L^1$ tracking objective. -/
theorem vslTrackingObjective_eq_zero (Tavg Tstar : ℝ) :
    vslTrackingObjective Tavg Tstar = 0 ↔ Tavg = Tstar := by
  rw [vslTrackingObjective_apply, abs_eq_zero, sub_eq_zero]

/-- Symmetry of the $L^1$ tracking objective. -/
theorem vslTrackingObjective_symm (Tavg Tstar : ℝ) :
    vslTrackingObjective Tavg Tstar = vslTrackingObjective Tstar Tavg :=
  abs_sub_comm Tavg Tstar

/-- Convexity of the $L^1$ tracking objective $T_{\mathrm{avg}} \mapsto
|T_{\mathrm{avg}} - T^*|$ on all of $\mathbb{R}$. -/
theorem convexOn_vslTrackingObjective (Tstar : ℝ) :
    ConvexOn ℝ Set.univ (fun Tavg ↦ vslTrackingObjective Tavg Tstar) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [vslTrackingObjective_apply, smul_eq_mul]
  have hsub : a * x + b * y - Tstar = a * (x - Tstar) + b * (y - Tstar) := by
    calc
      a * x + b * y - Tstar = a * x + b * y - (a + b) * Tstar := by rw [hab, one_mul]
      _ = a * (x - Tstar) + b * (y - Tstar) := by ring
  calc
    |a * x + b * y - Tstar| = |a * (x - Tstar) + b * (y - Tstar)| := by rw [hsub]
    _ ≤ |a * (x - Tstar)| + |b * (y - Tstar)| := abs_add_le _ _
    _ = a * |x - Tstar| + b * |y - Tstar| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Upstream point-queue boundary inflow $q(0, t)$ given downstream corridor supply `sCap`,
exogenous demand `D`, and point-queue length `ℓ`. -/
def pointQueueInflow (sCap D ℓ : ℝ) : ℝ :=
  if 0 < ℓ then sCap else min sCap D

lemma pointQueueInflow_def :
    pointQueueInflow = fun sCap D ℓ ↦ if 0 < ℓ then sCap else min sCap D :=
  rfl

@[simp, grind =]
lemma pointQueueInflow_apply (sCap D ℓ : ℝ) :
    pointQueueInflow sCap D ℓ = if 0 < ℓ then sCap else min sCap D :=
  rfl

/-- When a positive upstream point queue is present ($\ell > 0$), corridor inflow equals downstream
supply `sCap`. -/
lemma pointQueueInflow_of_pos {sCap D ℓ : ℝ} (hℓ : 0 < ℓ) :
    pointQueueInflow sCap D ℓ = sCap := by
  simp only [pointQueueInflow_apply, hℓ, ↓reduceIte]

/-- When the upstream point queue is empty ($\ell = 0$), corridor inflow equals
$\min\{s_{\mathrm{cap}}, D\}$. -/
lemma pointQueueInflow_of_eq_zero {sCap D ℓ : ℝ} (hℓ : ℓ = 0) :
    pointQueueInflow sCap D ℓ = min sCap D := by
  simp only [pointQueueInflow_apply, hℓ, lt_self_iff_false, ↓reduceIte]

/-- When $\ell \le 0$, corridor inflow equals $\min\{s_{\mathrm{cap}}, D\}$. -/
lemma pointQueueInflow_of_nonpos {sCap D ℓ : ℝ} (hℓ : ℓ ≤ 0) :
    pointQueueInflow sCap D ℓ = min sCap D := by
  have hnot : ¬ 0 < ℓ := not_lt.mpr hℓ
  simp only [pointQueueInflow_apply, hnot, ↓reduceIte]

/-- Corridor inflow never exceeds downstream supply `sCap`. -/
theorem pointQueueInflow_le_supply (sCap D ℓ : ℝ) :
    pointQueueInflow sCap D ℓ ≤ sCap := by
  rw [pointQueueInflow_apply]
  split_ifs
  · exact le_rfl
  · exact min_le_left sCap D

/-- Nonnegativity of `pointQueueInflow` when supply and demand are nonnegative. -/
theorem pointQueueInflow_nonneg {sCap D : ℝ} (hs : 0 ≤ sCap) (hD : 0 ≤ D) (ℓ : ℝ) :
    0 ≤ pointQueueInflow sCap D ℓ := by
  rw [pointQueueInflow_apply]
  split_ifs
  · exact hs
  · exact le_min hs hD

/-- Point-queue conservation drift $D - q(0, t)$ governing $d\ell/dt$. -/
def pointQueueDrift (sCap D ℓ : ℝ) : ℝ :=
  D - pointQueueInflow sCap D ℓ

lemma pointQueueDrift_def :
    pointQueueDrift = fun sCap D ℓ ↦ D - pointQueueInflow sCap D ℓ :=
  rfl

@[simp, grind =]
lemma pointQueueDrift_apply (sCap D ℓ : ℝ) :
    pointQueueDrift sCap D ℓ = D - pointQueueInflow sCap D ℓ :=
  rfl

/-- When $\ell > 0$, the point-queue drift equals $D - s_{\mathrm{cap}}$. -/
lemma pointQueueDrift_of_pos {sCap D ℓ : ℝ} (hℓ : 0 < ℓ) :
    pointQueueDrift sCap D ℓ = D - sCap := by
  rw [pointQueueDrift_apply, pointQueueInflow_of_pos hℓ]

/-- When $\ell \le 0$, the point-queue drift is nonnegative (`0 ≤ pointQueueDrift sCap D ℓ`). -/
theorem pointQueueDrift_nonneg_of_nonpos {sCap D ℓ : ℝ} (hℓ : ℓ ≤ 0) :
    0 ≤ pointQueueDrift sCap D ℓ := by
  rw [pointQueueDrift_apply, pointQueueInflow_of_nonpos hℓ]
  exact sub_nonneg.mpr (min_le_right sCap D)

/-- Forward nonnegativity invariance for the upstream point-queue ODE: starting from
$\ell(0) \ge 0$, any continuous solution to $\ell'(t) = D(t) - q(0, t)$ on $[0, T]$ remains
nonnegative throughout $[0, T]$. -/
theorem pointQueue_nonneg_of_hasDerivAt {sCap D ℓ : ℝ → ℝ} {T : ℝ}
    (hℓ0 : 0 ≤ ℓ 0) (hcont : ContinuousOn ℓ (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt ℓ (pointQueueDrift (sCap t) (D t) (ℓ t)) t) :
    ∀ t ∈ Set.Icc 0 T, 0 ≤ ℓ t := by
  by_contra hneg
  push Not at hneg
  obtain ⟨t₁, ht₁, hlt₁⟩ := hneg
  let S : Set ℝ := Set.Icc 0 t₁ ∩ ℓ ⁻¹' Set.Ici 0
  have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, ht₁.1⟩, hℓ0⟩⟩
  have hcont₁ : ContinuousOn ℓ (Set.Icc 0 t₁) :=
    hcont.mono (Set.Icc_subset_Icc_right ht₁.2)
  have hS_closed : IsClosed S :=
    hcont₁.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_compact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_compact.sSup_mem hS_ne
  have ht₀_lt : t₀ < t₁ := by
    refine lt_of_le_of_ne ht₀_mem.1.2 ?_
    intro heq
    have hnonneg : 0 ≤ ℓ t₁ := by
      rw [← heq]
      exact ht₀_mem.2
    linarith
  have hcont₀₁ : ContinuousOn ℓ (Set.Icc t₀ t₁) :=
    hcont.mono (Set.Icc_subset_Icc ht₀_mem.1.1 ht₁.2)
  have hderiv₀₁ : ∀ t ∈ Set.Ioo t₀ t₁,
      HasDerivAt ℓ (pointQueueDrift (sCap t) (D t) (ℓ t)) t :=
    fun t ht ↦ hderiv t ⟨ht₀_mem.1.1.trans_lt ht.1, ht.2.trans_le ht₁.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ℓ
    (fun t ↦ pointQueueDrift (sCap t) (D t) (ℓ t)) ht₀_lt hcont₀₁ hderiv₀₁
  have hc_not_mem : c ∉ S := by
    intro hmem
    have hc_le : c ≤ t₀ := le_csSup hS_compact.bddAbove hmem
    linarith [hc.1]
  have hc_Icc : c ∈ Set.Icc 0 t₁ := ⟨ht₀_mem.1.1.trans hc.1.le, hc.2.le⟩
  have hc_nonpos : ℓ c ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact hc_not_mem ⟨hc_Icc, hpos.le⟩
  have hdrift_nonneg : 0 ≤ pointQueueDrift (sCap c) (D c) (ℓ c) :=
    pointQueueDrift_nonneg_of_nonpos hc_nonpos
  have ht₀_nonneg : 0 ≤ ℓ t₀ := ht₀_mem.2
  have hslope_neg : (ℓ t₁ - ℓ t₀) / (t₁ - t₀) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ht₀_lt)
  linarith

/-- Endpoint nonnegativity of the upstream point-queue length at $t = T$ for $T \ge 0$. -/
theorem pointQueue_nonneg_at_end {sCap D ℓ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hℓ0 : 0 ≤ ℓ 0) (hcont : ContinuousOn ℓ (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt ℓ (pointQueueDrift (sCap t) (D t) (ℓ t)) t) :
    0 ≤ ℓ T :=
  pointQueue_nonneg_of_hasDerivAt hℓ0 hcont hderiv T ⟨hT, le_rfl⟩

/-- Integral mass balance for the upstream point-queue ODE on $[0, T]$. -/
theorem pointQueue_integral_balance {sCap D ℓ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn ℓ (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt ℓ (pointQueueDrift (sCap t) (D t) (ℓ t)) t)
    (hD : IntervalIntegrable D MeasureTheory.volume 0 T)
    (hq : IntervalIntegrable (fun t ↦ pointQueueInflow (sCap t) (D t) (ℓ t))
      MeasureTheory.volume 0 T) :
    ℓ T - ℓ 0 =
      (∫ t in (0 : ℝ)..T, D t) -
        ∫ t in (0 : ℝ)..T, pointQueueInflow (sCap t) (D t) (ℓ t) := by
  have hint_drift : IntervalIntegrable (fun t ↦ pointQueueDrift (sCap t) (D t) (ℓ t))
      MeasureTheory.volume 0 T := by
    simpa only [pointQueueDrift_apply] using hD.sub hq
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont hderiv hint_drift
  rw [← hftc]
  simp only [pointQueueDrift_apply]
  exact intervalIntegral.integral_sub hD hq

/-- Free-flow equilibrium of the point-queue ODE: when the queue is empty ($\ell \le 0$) and
demand does not exceed downstream supply ($D \le s_{\mathrm{cap}}$), the queue drift vanishes. -/
theorem pointQueueDrift_eq_zero_of_le {sCap D ℓ : ℝ} (hℓ : ℓ ≤ 0) (hD : D ≤ sCap) :
    pointQueueDrift sCap D ℓ = 0 := by
  rw [pointQueueDrift_apply, pointQueueInflow_of_nonpos hℓ, min_eq_right hD, sub_self]

/-! ### Section 3.3: Discrete-Time MPC Dynamics and Delay Budget -/

/-- One-step discrete point-queue length update
$L_{k+1} = \max\{L_k + u_k - q_{\mathrm{bn}}\Delta t, 0\}$. -/
def nextQueueLen (L u qbn dt : ℝ) : ℝ :=
  max (L + u - qbn * dt) 0

lemma nextQueueLen_def :
    nextQueueLen = fun L u qbn dt ↦ max (L + u - qbn * dt) 0 :=
  rfl

@[simp, grind =]
lemma nextQueueLen_apply (L u qbn dt : ℝ) :
    nextQueueLen L u qbn dt = max (L + u - qbn * dt) 0 :=
  rfl

/-- Every updated queue length is nonnegative. -/
theorem nextQueueLen_nonneg (L u qbn dt : ℝ) :
    0 ≤ nextQueueLen L u qbn dt :=
  le_max_right _ _

/-- One-step cumulative delay update
$D_{k+1} = D_k + L_k \Delta t + \frac{u_k}{3600}(\tau_k - T_0)$. -/
def nextCumDelay (dt D L u τ T₀ : ℝ) : ℝ :=
  D + L * dt + (u / 3600) * (τ - T₀)

lemma nextCumDelay_def :
    nextCumDelay = fun dt D L u τ T₀ ↦ D + L * dt + (u / 3600) * (τ - T₀) :=
  rfl

@[simp, grind =]
lemma nextCumDelay_apply (dt D L u τ T₀ : ℝ) :
    nextCumDelay dt D L u τ T₀ = D + L * dt + (u / 3600) * (τ - T₀) :=
  rfl

/-- One-step cumulative admitted vehicle count update $V_{k+1} = V_k + u_k$. -/
def nextCumVehicles (V u : ℝ) : ℝ :=
  V + u

lemma nextCumVehicles_def :
    nextCumVehicles = fun V u ↦ V + u :=
  rfl

@[simp, grind =]
lemma nextCumVehicles_apply (V u : ℝ) :
    nextCumVehicles V u = V + u :=
  rfl

/-- Recursive discrete-time queue-length trajectory $(L_k)_{k \ge 0}$ initialized at $L_0 = 0$. -/
def vslQueueSeq (qbn dt : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  Nat.rec 0 (fun j L ↦ nextQueueLen L (u j) qbn dt) k

lemma vslQueueSeq_def (qbn dt : ℝ) (u : ℕ → ℝ) :
    vslQueueSeq qbn dt u = fun k ↦ Nat.rec 0 (fun j L ↦ nextQueueLen L (u j) qbn dt) k :=
  rfl

@[simp, grind =]
lemma vslQueueSeq_zero (qbn dt : ℝ) (u : ℕ → ℝ) :
    vslQueueSeq qbn dt u 0 = 0 :=
  rfl

@[simp, grind =]
lemma vslQueueSeq_succ (qbn dt : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    vslQueueSeq qbn dt u (k + 1) = nextQueueLen (vslQueueSeq qbn dt u k) (u k) qbn dt :=
  rfl

/-- Nonnegativity of the discrete-time queue-length trajectory for all steps $k \in \mathbb{N}$. -/
theorem vslQueueSeq_nonneg (qbn dt : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    0 ≤ vslQueueSeq qbn dt u k := by
  cases k with
  | zero => simp
  | succ k => exact nextQueueLen_nonneg _ _ _ _

/-- Recursive discrete-time cumulative total delay trajectory $(D_k)_{k \ge 0}$ initialized at
$D_0 = 0$. -/
def vslDelaySeq (dt qbn T₀ : ℝ) (τ : ℕ → ℝ → ℝ → ℝ) (d u : ℕ → ℝ) (k : ℕ) : ℝ :=
  Nat.rec 0 (fun j D ↦
    nextCumDelay dt D (vslQueueSeq qbn dt u j) (u j) (τ j (u j) (d j)) T₀) k

lemma vslDelaySeq_def (dt qbn T₀ : ℝ) (τ : ℕ → ℝ → ℝ → ℝ) (d u : ℕ → ℝ) :
    vslDelaySeq dt qbn T₀ τ d u = fun k ↦
      Nat.rec 0 (fun j D ↦
        nextCumDelay dt D (vslQueueSeq qbn dt u j) (u j) (τ j (u j) (d j)) T₀) k :=
  rfl

@[simp, grind =]
lemma vslDelaySeq_zero (dt qbn T₀ : ℝ) (τ : ℕ → ℝ → ℝ → ℝ) (d u : ℕ → ℝ) :
    vslDelaySeq dt qbn T₀ τ d u 0 = 0 :=
  rfl

@[simp, grind =]
lemma vslDelaySeq_succ (dt qbn T₀ : ℝ) (τ : ℕ → ℝ → ℝ → ℝ) (d u : ℕ → ℝ) (k : ℕ) :
    vslDelaySeq dt qbn T₀ τ d u (k + 1) =
      nextCumDelay dt (vslDelaySeq dt qbn T₀ τ d u k) (vslQueueSeq qbn dt u k)
        (u k) (τ k (u k) (d k)) T₀ :=
  rfl

/-- Closed-form sum representation of `vslDelaySeq` over steps $0, \dots, k - 1$. -/
theorem vslDelaySeq_eq_sum (dt qbn T₀ : ℝ) (τ : ℕ → ℝ → ℝ → ℝ) (d u : ℕ → ℝ) (k : ℕ) :
    vslDelaySeq dt qbn T₀ τ d u k =
      ∑ j ∈ Finset.range k,
        (vslQueueSeq qbn dt u j * dt + (u j / 3600) * (τ j (u j) (d j) - T₀)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [vslDelaySeq_succ, nextCumDelay_apply, Finset.sum_range_succ, ih]
    ring

/-- Recursive discrete-time cumulative admitted vehicle sequence $(V_k)_{k \ge 0}$ initialized at
$V_0 = 0$. -/
def vslVehiclesSeq (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  Nat.rec 0 (fun j V ↦ nextCumVehicles V (u j)) k

lemma vslVehiclesSeq_def (u : ℕ → ℝ) :
    vslVehiclesSeq u = fun k ↦ Nat.rec 0 (fun j V ↦ nextCumVehicles V (u j)) k :=
  rfl

@[simp, grind =]
lemma vslVehiclesSeq_zero (u : ℕ → ℝ) :
    vslVehiclesSeq u 0 = 0 :=
  rfl

@[simp, grind =]
lemma vslVehiclesSeq_succ (u : ℕ → ℝ) (k : ℕ) :
    vslVehiclesSeq u (k + 1) = nextCumVehicles (vslVehiclesSeq u k) (u k) :=
  rfl

/-- Telescoping sum identity for cumulative admitted vehicles: $V_k = \sum_{j=0}^{k-1} u_j$. -/
theorem vslVehiclesSeq_eq_sum (u : ℕ → ℝ) (k : ℕ) :
    vslVehiclesSeq u k = ∑ j ∈ Finset.range k, u j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [vslVehiclesSeq_succ, nextCumVehicles_apply, Finset.sum_range_succ, ih]

/-- Total excess delay budget $D_{\mathrm{tot}} = \frac{T_{\mathrm{tar}} - T_0}{60} V_{\max}$
corresponding to target average travel time $T_{\mathrm{tar}}$ and free-flow time $T_0$. -/
def totalExcessDelay (Ttar T₀ Vmax : ℝ) : ℝ :=
  ((Ttar - T₀) / 60) * Vmax

lemma totalExcessDelay_def :
    totalExcessDelay = fun Ttar T₀ Vmax ↦ ((Ttar - T₀) / 60) * Vmax :=
  rfl

@[simp, grind =]
lemma totalExcessDelay_apply (Ttar T₀ Vmax : ℝ) :
    totalExcessDelay Ttar T₀ Vmax = ((Ttar - T₀) / 60) * Vmax :=
  rfl

/-- Total exogenous horizon demand $V_N^{\max} = \sum_{k=0}^{N-1} d_k$. -/
def maxAdmittedVolume (d : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, d k

lemma maxAdmittedVolume_def (d : ℕ → ℝ) :
    maxAdmittedVolume d = fun N ↦ ∑ k ∈ Finset.range N, d k :=
  rfl

@[simp, grind =]
lemma maxAdmittedVolume_apply (d : ℕ → ℝ) (N : ℕ) :
    maxAdmittedVolume d N = ∑ k ∈ Finset.range N, d k :=
  rfl

/-- Power-law cumulative delay budget trajectory $D_k^{\max} = D_{\mathrm{tot}} (k / N)^\gamma$
at step $k$ over horizon $N$. -/
def delayBudgetAt (dtot γ : ℝ) (N k : ℕ) : ℝ :=
  dtot * ((k : ℝ) / (N : ℝ)) ^ γ

lemma delayBudgetAt_def :
    delayBudgetAt = fun dtot γ (N k : ℕ) ↦ dtot * ((k : ℝ) / (N : ℝ)) ^ γ :=
  rfl

@[simp, grind =]
lemma delayBudgetAt_apply (dtot γ : ℝ) (N k : ℕ) :
    delayBudgetAt dtot γ N k = dtot * ((k : ℝ) / (N : ℝ)) ^ γ :=
  rfl

/-- At step $k = 0$, the cumulative delay budget vanishes whenever $\gamma \ne 0$. -/
theorem delayBudgetAt_zero (dtot : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (N : ℕ) :
    delayBudgetAt dtot γ N 0 = 0 := by
  rw [delayBudgetAt_apply, Nat.cast_zero, zero_div, Real.zero_rpow hγ, mul_zero]

/-- At the terminal step $k = N$ with $N > 0$, the delay budget recovers $D_{\mathrm{tot}}$. -/
theorem delayBudgetAt_self (dtot γ : ℝ) {N : ℕ} (hN : 0 < N) :
    delayBudgetAt dtot γ N N = dtot := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [delayBudgetAt_apply, div_self hN_ne, Real.one_rpow, mul_one]

/-- Nonnegativity of the delay budget when $D_{\mathrm{tot}} \ge 0$. -/
theorem delayBudgetAt_nonneg {dtot : ℝ} (hdtot : 0 ≤ dtot) (γ : ℝ) (N k : ℕ) :
    0 ≤ delayBudgetAt dtot γ N k := by
  rw [delayBudgetAt_apply]
  exact mul_nonneg hdtot (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)) γ)

/-- Monotonicity of the cumulative delay budget $k \mapsto D_k^{\max}$ for $D_{\mathrm{tot}} \ge 0$
and $\gamma \ge 0$. -/
theorem delayBudgetAt_monotone {dtot γ : ℝ} (hdtot : 0 ≤ dtot) (hγ : 0 ≤ γ) (N : ℕ) :
    Monotone (delayBudgetAt dtot γ N) := by
  intro k₁ k₂ hk₁₂
  rw [delayBudgetAt_apply, delayBudgetAt_apply]
  refine mul_le_mul_of_nonneg_left ?_ hdtot
  refine Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg k₁) (Nat.cast_nonneg N)) ?_ hγ
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁₂) (Nat.cast_nonneg N)

/-- Larger exponent $\gamma$ concentrates more of the delay budget toward the end of the horizon:
for $k \le N$ and $0 < \gamma_1 \le \gamma_2$, $D_k^{\max}(\gamma_2) \le D_k^{\max}(\gamma_1)$. -/
theorem delayBudgetAt_antitone_exponent {dtot γ₁ γ₂ : ℝ} {N k : ℕ}
    (hdtot : 0 ≤ dtot) (hN : 0 < N) (hkN : k ≤ N) (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    delayBudgetAt dtot γ₂ N k ≤ delayBudgetAt dtot γ₁ N k := by
  by_cases hk0 : k = 0
  · subst hk0
    have hγ₂ : γ₂ ≠ 0 := (lt_of_lt_of_le hγ₁ hγ₁₂).ne'
    rw [delayBudgetAt_zero dtot hγ₂ N, delayBudgetAt_zero dtot hγ₁.ne' N]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hfrac_pos : 0 < (k : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hk_pos) hN_pos
    have hfrac_le : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hkN)
    rw [delayBudgetAt_apply, delayBudgetAt_apply]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hfrac_pos hfrac_le hγ₁₂) hdtot

/-! ### Section 3.3: Per-Step MPC Optimization, Speed Inversion, and Low-Demand Override -/

/-- One-step ahead predicted cumulative delay $\tilde{D}_{k+1}(u)$ at candidate metering volume
$u$ given current state $(D, L)$, link capacity $C$, time step $\Delta t$, free-flow travel time
$T_0$, travel-time function $\tau$, and demand $d$. -/
def predictedNextDelay (dt D L C T₀ : ℝ) (τ : ℝ → ℝ → ℝ) (d u : ℝ) : ℝ :=
  D + L * dt + (u / 3600) * (τ u d - T₀) + max (L + u - C * dt) 0 * dt

lemma predictedNextDelay_def :
    predictedNextDelay = fun dt D L C T₀ τ d u ↦
      D + L * dt + (u / 3600) * (τ u d - T₀) + max (L + u - C * dt) 0 * dt :=
  rfl

@[simp, grind =]
lemma predictedNextDelay_apply (dt D L C T₀ : ℝ) (τ : ℝ → ℝ → ℝ) (d u : ℝ) :
    predictedNextDelay dt D L C T₀ τ d u =
      D + L * dt + (u / 3600) * (τ u d - T₀) + max (L + u - C * dt) 0 * dt :=
  rfl

/-- Binary feasibility control rule choosing $u^{\max}$ when the predicted delay at $u^{\max}$
satisfies the budget $D^{\max}$, and falling back to $u^{\min}$ otherwise. -/
def binaryMpcControl (umin umax DpredMax Dmax : ℝ) : ℝ :=
  if DpredMax ≤ Dmax then umax else umin

lemma binaryMpcControl_def :
    binaryMpcControl = fun umin umax DpredMax Dmax ↦
      if DpredMax ≤ Dmax then umax else umin :=
  rfl

@[simp, grind =]
lemma binaryMpcControl_apply (umin umax DpredMax Dmax : ℝ) :
    binaryMpcControl umin umax DpredMax Dmax = if DpredMax ≤ Dmax then umax else umin :=
  rfl

/-- When $u^{\max}$ satisfies the one-step delay budget, `binaryMpcControl` selects $u^{\max}$ and
solves the interval maximization problem over $[u^{\min}, u^{\max}]$. -/
theorem binaryMpcControl_optimal_of_max_feasible {umin umax Dmax : ℝ} (Dpred : ℝ → ℝ)
    (hlu : umin ≤ umax) (hmax : Dpred umax ≤ Dmax) :
    let uStar := binaryMpcControl umin umax (Dpred umax) Dmax
    uStar = umax ∧ uStar ∈ Set.Icc umin umax ∧ Dpred uStar ≤ Dmax ∧
      ∀ u ∈ Set.Icc umin umax, Dpred u ≤ Dmax → u ≤ uStar := by
  dsimp only
  have hu : binaryMpcControl umin umax (Dpred umax) Dmax = umax := by
    simp only [binaryMpcControl_apply, hmax, ↓reduceIte]
  rw [hu]
  exact ⟨rfl, ⟨hlu, le_rfl⟩, hmax, fun u hu_mem _ ↦ hu_mem.2⟩

/-- Whenever $u^{\min}$ is feasible, `binaryMpcControl` is an exact argmax over the binary candidate
set $\{u^{\min}, u^{\max}\}$. -/
theorem binaryMpcControl_optimal_binarySet {umin umax Dmax : ℝ} (Dpred : ℝ → ℝ)
    (hlu : umin ≤ umax) (hmin : Dpred umin ≤ Dmax) :
    let uStar := binaryMpcControl umin umax (Dpred umax) Dmax
    uStar ∈ ({umin, umax} : Set ℝ) ∧ Dpred uStar ≤ Dmax ∧
      ∀ u ∈ ({umin, umax} : Set ℝ), Dpred u ≤ Dmax → u ≤ uStar := by
  dsimp only
  by_cases hmax : Dpred umax ≤ Dmax
  · have hu : binaryMpcControl umin umax (Dpred umax) Dmax = umax := by
      simp only [binaryMpcControl_apply, hmax, ↓reduceIte]
    rw [hu]
    refine ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), hmax, ?_⟩
    rintro u (rfl | rfl) _
    · exact hlu
    · exact le_rfl
  · have hu : binaryMpcControl umin umax (Dpred umax) Dmax = umin := by
      simp only [binaryMpcControl_apply, hmax, ↓reduceIte]
    rw [hu]
    refine ⟨Set.mem_insert _ _, hmin, ?_⟩
    rintro u (rfl | rfl) hu_le
    · exact le_rfl
    · exact absurd hu_le hmax

/-- Counterexample showing that the binary rule `binaryMpcControl` does not in general solve the
full-interval optimization over $[u^{\min}, u^{\max}]$ even for a monotone predicted delay
$D_{\mathrm{pred}}(u) = u$: on $[0, 2]$ with budget $D^{\max} = 1$, `binaryMpcControl` returns
$0$, whereas $u = 1 \in [0, 2]$ is feasible and strictly larger. -/
theorem not_binaryMpcControl_optimal_interval :
    let umin : ℝ := 0
    let umax : ℝ := 2
    let Dmax : ℝ := 1
    let Dpred : ℝ → ℝ := id
    let uStar := binaryMpcControl umin umax (Dpred umax) Dmax
    MonotoneOn Dpred (Set.Icc umin umax) ∧
      uStar = 0 ∧ (1 : ℝ) ∈ Set.Icc umin umax ∧ Dpred 1 ≤ Dmax ∧ uStar < 1 ∧
      ¬ (∀ u ∈ Set.Icc umin umax, Dpred u ≤ Dmax → u ≤ uStar) := by
  dsimp only
  have hu : binaryMpcControl 0 2 (id (2 : ℝ)) 1 = 0 := by
    rw [binaryMpcControl_apply]
    norm_num
  refine ⟨fun _ _ _ _ h ↦ h, hu, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩
  · rw [hu]
    norm_num
  · intro hopt
    have h1 : (1 : ℝ) ≤ binaryMpcControl 0 2 (id (2 : ℝ)) 1 :=
      hopt 1 ⟨by norm_num, by norm_num⟩ (by norm_num)
    rw [hu] at h1
    norm_num at h1

/-- Speed-limit density inversion on a triangular fundamental diagram: for any positive target
metering flow $0 < q_m \le v_f w k_j / (v_f + w)$, the largest density $k^+ \in [0, k_j]$ with
$Q(k^+) = q_m$ is $k^+ = k_j - q_m / w$. -/
theorem triangularDiagram_maxDensity_of_flux_eq {vf w kj qm : ℝ} (hvf : 0 < vf) (hw : 0 < w)
    (hkj : 0 < kj) (hqm₀ : 0 < qm) (hqm₁ : qm ≤ vf * w * kj / (vf + w)) :
    let kPlus := kj - qm / w
    kPlus ∈ Set.Icc 0 kj ∧
      (triangularDiagram vf w kj).flux kPlus = qm ∧
      ∀ k ∈ Set.Icc 0 kj, (triangularDiagram vf w kj).flux k = qm → k ≤ kPlus := by
  dsimp only
  have hvfw : 0 < vf + w := by linarith
  have hwwkj : 0 < w * w * kj := by positivity
  have hcap_lt : vf * w * kj / (vf + w) < w * kj := by
    rw [div_lt_iff₀ hvfw]
    nlinarith
  have hqm_lt : qm < w * kj := lt_of_le_of_lt hqm₁ hcap_lt
  have hk_pos : 0 < kj - qm / w := by
    rw [sub_pos, div_lt_iff₀ hw]
    linarith
  have hk_le : kj - qm / w ≤ kj := by
    have hdiv_nonneg : 0 ≤ qm / w := div_nonneg hqm₀.le hw.le
    linarith
  have hkc_le : (triangularDiagram vf w kj).critDensity ≤ kj - qm / w := by
    rw [triangularDiagram_critDensity, le_sub_iff_add_le]
    have hdiv : qm / w ≤ vf * kj / (vf + w) := by
      rw [div_le_iff₀ hw]
      calc
        qm ≤ vf * w * kj / (vf + w) := hqm₁
        _ = (vf * kj / (vf + w)) * w := by ring
    have hsum : w * kj / (vf + w) + vf * kj / (vf + w) = kj := by
      field_simp [hvfw.ne']
      ring
    linarith
  have hflux : (triangularDiagram vf w kj).flux (kj - qm / w) = qm := by
    rw [triangularDiagram_flux_of_critDensity_le hvf hw hkc_le]
    field_simp [hw.ne']
    ring
  refine ⟨⟨hk_pos.le, hk_le⟩, hflux, ?_⟩
  intro k _ hkflux
  rw [triangularDiagram_flux] at hkflux
  have hle_right : qm ≤ w * (kj - k) := by
    rw [← hkflux]
    exact min_le_right _ _
  have hdiv : qm / w ≤ kj - k := (div_le_iff₀ hw).mpr (by linarith)
  linarith

/-- Speed-limit inversion formula on a triangular fundamental diagram: the space-mean traffic speed
at the maximal density $k^+ = k_j - q_m / w$ equals $\frac{w q_m}{w k_j - q_m}$. -/
theorem triangularDiagram_vslSpeed_eq {vf w kj qm : ℝ} (hvf : 0 < vf) (hw : 0 < w)
    (hkj : 0 < kj) (hqm₁ : qm ≤ vf * w * kj / (vf + w)) :
    avgTrafficSpeed qm (kj - qm / w) = w * qm / (w * kj - qm) := by
  have hvfw : 0 < vf + w := by linarith
  have hwwkj : 0 < w * w * kj := by positivity
  have hcap_lt : vf * w * kj / (vf + w) < w * kj := by
    rw [div_lt_iff₀ hvfw]
    nlinarith
  have hdenom_pos : 0 < w * kj - qm := sub_pos.mpr (lt_of_le_of_lt hqm₁ hcap_lt)
  rw [avgTrafficSpeed_apply]
  field_simp [hw.ne', hdenom_pos.ne']

/-- Full per-step VSL MPC metering control incorporating the low-demand override when
instantaneous demand falls below the soft floor $u^{\min}$. -/
def vslMpcControl (umin C dt d DpredMax Dmax : ℝ) : ℝ :=
  if d < umin then d else binaryMpcControl umin (min d (C * dt)) DpredMax Dmax

lemma vslMpcControl_def :
    vslMpcControl = fun umin C dt d DpredMax Dmax ↦
      if d < umin then d else binaryMpcControl umin (min d (C * dt)) DpredMax Dmax :=
  rfl

@[simp, grind =]
lemma vslMpcControl_apply (umin C dt d DpredMax Dmax : ℝ) :
    vslMpcControl umin C dt d DpredMax Dmax =
      if d < umin then d else binaryMpcControl umin (min d (C * dt)) DpredMax Dmax :=
  rfl

/-- Low-demand override: when $d < u^{\min}$ and $\Delta t > 0$, no throttling is needed
($u_k^\star = d$), the upper bound $\min\{d, C \Delta t\}$ falls strictly below $u^{\min}$ (so
the constrained interval $[u^{\min}, \min\{d, C \Delta t\}]$ is empty), and the resulting metering
flow rate $d / \Delta t$ lies strictly below $u^{\min} / \Delta t$. -/
theorem vslLowDemand_eq {umin C dt d DpredMax Dmax : ℝ} (hd : d < umin) (hdt : 0 < dt) :
    vslMpcControl umin C dt d DpredMax Dmax = d ∧
      min d (C * dt) < umin ∧
      Set.Icc umin (min d (C * dt)) = ∅ ∧
      d / dt < umin / dt := by
  have hmin : min d (C * dt) < umin := lt_of_le_of_lt (min_le_left d (C * dt)) hd
  refine ⟨by simp only [vslMpcControl_apply, hd, ↓reduceIte], hmin, ?_, ?_⟩
  · exact Set.Icc_eq_empty (not_le.mpr hmin)
  · exact div_lt_div_of_pos_right hd hdt

/-! ### Section 3.4: Calibration of I-880N Parameters and Verified Discrepancies -/

/-- Calibrated deterministic piecewise linear upstream demand profile on I-880N from the printed
SLSQP regression parameters. -/
def detUpstreamFlow (t : ℝ) : ℝ :=
  if t ≤ 1.5 then 447.23 * t + 5795.46 else -620.37 * t + 7708.81

lemma detUpstreamFlow_def :
    detUpstreamFlow =
      fun t ↦ if t ≤ 1.5 then 447.23 * t + 5795.46 else -620.37 * t + 7708.81 :=
  rfl

@[simp, grind =]
lemma detUpstreamFlow_apply (t : ℝ) :
    detUpstreamFlow t = if t ≤ 1.5 then 447.23 * t + 5795.46 else -620.37 * t + 7708.81 :=
  rfl

/-- Right-hand limit of `detUpstreamFlow` at the breakpoint $t_p = 1.5$. -/
theorem tendsto_detUpstreamFlow_right :
    Filter.Tendsto detUpstreamFlow (nhdsWithin 1.5 (Set.Ioi 1.5)) (nhds 6778.255) := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ -620.37 * t + 7708.81)
      (nhdsWithin 1.5 (Set.Ioi 1.5)) (nhds (-620.37 * 1.5 + 7708.81)) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.continuousWithinAt
  have hval : (-620.37 : ℝ) * 1.5 + 7708.81 = 6778.255 := by norm_num
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : (1.5 : ℝ) < t)
  simp only [detUpstreamFlow_apply, not_le.mpr ht, ↓reduceIte]

/-- Refutation of continuity at the breakpoint $t_p = 1.5$ for the printed deterministic upstream
flow `detUpstreamFlow`: the left value is $6466.305$ while the right limit is $6778.255$. -/
theorem not_continuousAt_detUpstreamFlow :
    detUpstreamFlow 1.5 = 6466.305 ∧
      Filter.Tendsto detUpstreamFlow (nhdsWithin 1.5 (Set.Ioi 1.5)) (nhds 6778.255) ∧
      ¬ ContinuousAt detUpstreamFlow 1.5 := by
  have hleft : detUpstreamFlow 1.5 = 6466.305 := by
    simp only [detUpstreamFlow_apply, le_rfl, ↓reduceIte]
    norm_num
  have hright := tendsto_detUpstreamFlow_right
  refine ⟨hleft, hright, ?_⟩
  intro hcont
  have hne : (nhdsWithin (1.5 : ℝ) (Set.Ioi 1.5)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
  have heq : detUpstreamFlow 1.5 = 6778.255 :=
    tendsto_nhds_unique hcont.continuousWithinAt.tendsto hright
  linarith

/-- Printed stochastic upstream boundary flow formula parameterized by peak flow `qp` and time `x`
over $[0, 3]$. -/
def stochUpstreamFlowPrinted (qp x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 1.5 then ((qp - 5795.46) / 1.5) * x + 5571.84
  else if 1.5 < x ∧ x ≤ 3 then
    ((5227.33 - qp) / 1.5) * x + (qp - 2 * ((5847.7 - qp) / 1.5))
  else 0

lemma stochUpstreamFlowPrinted_def :
    stochUpstreamFlowPrinted = fun qp x ↦
      if 0 ≤ x ∧ x ≤ 1.5 then ((qp - 5795.46) / 1.5) * x + 5571.84
      else if 1.5 < x ∧ x ≤ 3 then
        ((5227.33 - qp) / 1.5) * x + (qp - 2 * ((5847.7 - qp) / 1.5))
      else 0 :=
  rfl

@[simp, grind =]
lemma stochUpstreamFlowPrinted_apply (qp x : ℝ) :
    stochUpstreamFlowPrinted qp x =
      if 0 ≤ x ∧ x ≤ 1.5 then ((qp - 5795.46) / 1.5) * x + 5571.84
      else if 1.5 < x ∧ x ≤ 3 then
        ((5227.33 - qp) / 1.5) * x + (qp - 2 * ((5847.7 - qp) / 1.5))
      else 0 :=
  rfl

/-- Inconsistency witness for `stochUpstreamFlowPrinted` at the calibrated mean peak $q_p = 6620$:
it evaluates to $6396.38 \ne 6620$ at $x = 1.5$, is discontinuous at $x = 1.5$, and fails to match
$5227.33$ at $x = 3$. -/
theorem not_stochUpstreamFlowPrinted_consistent :
    stochUpstreamFlowPrinted 6620 1.5 = 6396.38 ∧
      stochUpstreamFlowPrinted 6620 1.5 ≠ 6620 ∧
      ¬ ContinuousAt (stochUpstreamFlowPrinted 6620) 1.5 ∧
      stochUpstreamFlowPrinted 6620 3 ≠ 5227.33 := by
  have hx15 : stochUpstreamFlowPrinted 6620 1.5 = 6396.38 := by
    rw [stochUpstreamFlowPrinted_apply]
    split_ifs with h1
    · norm_num
    · exact False.elim (h1 ⟨by norm_num, le_rfl⟩)
    · exact False.elim (h1 ⟨by norm_num, le_rfl⟩)
  have hx15_ne : stochUpstreamFlowPrinted 6620 1.5 ≠ 6620 := by
    rw [hx15]
    norm_num
  have hx3 : stochUpstreamFlowPrinted 6620 3 ≠ 5227.33 := by
    rw [stochUpstreamFlowPrinted_apply]
    split_ifs with h1 h2
    · linarith [h1.2]
    · norm_num
    · exact False.elim (h2 ⟨by norm_num, le_rfl⟩)
  refine ⟨hx15, hx15_ne, ?_, hx3⟩
  intro hcont
  let rhs : ℝ → ℝ := fun x ↦
    ((5227.33 - 6620) / 1.5) * x + (6620 - 2 * ((5847.7 - 6620) / 1.5))
  have hlim : Filter.Tendsto rhs (nhdsWithin 1.5 (Set.Ioo 1.5 3)) (nhds (rhs 1.5)) :=
    (((continuous_const.mul continuous_id).add continuous_const).continuousAt).continuousWithinAt
  have hlim_stoch : Filter.Tendsto (stochUpstreamFlowPrinted 6620)
      (nhdsWithin 1.5 (Set.Ioo 1.5 3)) (nhds (rhs 1.5)) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ∈ Set.Ioo (1.5 : ℝ) 3)
    rw [stochUpstreamFlowPrinted_apply]
    split_ifs with h1 h2
    · linarith [hx.1, h1.2]
    · rfl
    · exact False.elim (h2 ⟨hx.1, hx.2.le⟩)
  have hne : (nhdsWithin (1.5 : ℝ) (Set.Ioo 1.5 3)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (by norm_num : (1.5 : ℝ) ≠ 3)]
      exact ⟨le_rfl, by norm_num⟩)
  have heq : stochUpstreamFlowPrinted 6620 1.5 = rhs 1.5 :=
    tendsto_nhds_unique hcont.continuousWithinAt.tendsto hlim_stoch
  dsimp only [rhs] at heq
  rw [hx15] at heq
  norm_num at heq

/-- Repaired continuous piecewise linear triangular demand profile interpolating linearly from
$(0, a)$ to $(t_{\mathrm{peak}}, q_p)$ and then to $(t_{\mathrm{end}}, b)$. -/
def repairedTriangularDemand (a b tPeak tEnd qp t : ℝ) : ℝ :=
  if t ≤ tPeak then a + ((qp - a) / tPeak) * t
  else qp - ((qp - b) / (tEnd - tPeak)) * (t - tPeak)

lemma repairedTriangularDemand_def :
    repairedTriangularDemand = fun a b tPeak tEnd qp t ↦
      if t ≤ tPeak then a + ((qp - a) / tPeak) * t
      else qp - ((qp - b) / (tEnd - tPeak)) * (t - tPeak) :=
  rfl

@[simp, grind =]
lemma repairedTriangularDemand_apply (a b tPeak tEnd qp t : ℝ) :
    repairedTriangularDemand a b tPeak tEnd qp t =
      if t ≤ tPeak then a + ((qp - a) / tPeak) * t
      else qp - ((qp - b) / (tEnd - tPeak)) * (t - tPeak) :=
  rfl

/-- At $t = 0$ with $t_{\mathrm{peak}} \ge 0$, `repairedTriangularDemand` equals $a$. -/
theorem repairedTriangularDemand_zero (a b : ℝ) {tPeak : ℝ} (htPeak : 0 ≤ tPeak)
    (tEnd qp : ℝ) :
    repairedTriangularDemand a b tPeak tEnd qp 0 = a := by
  simp only [repairedTriangularDemand_apply, htPeak, ↓reduceIte, mul_zero, add_zero]

/-- At $t = t_{\mathrm{peak}}$ with $t_{\mathrm{peak}} \ne 0$, `repairedTriangularDemand` equals
the peak flow $q_p$. -/
theorem repairedTriangularDemand_peak (a b : ℝ) {tPeak : ℝ} (htPeak : tPeak ≠ 0)
    (tEnd qp : ℝ) :
    repairedTriangularDemand a b tPeak tEnd qp tPeak = qp := by
  simp only [repairedTriangularDemand_apply, le_rfl, ↓reduceIte]
  field_simp [htPeak]
  ring

/-- At $t = t_{\mathrm{end}}$ with $t_{\mathrm{peak}} < t_{\mathrm{end}}$,
`repairedTriangularDemand` equals $b$. -/
theorem repairedTriangularDemand_end (a b : ℝ) {tPeak tEnd : ℝ} (htEnd : tPeak < tEnd) (qp : ℝ) :
    repairedTriangularDemand a b tPeak tEnd qp tEnd = b := by
  have hsub : tEnd - tPeak ≠ 0 := sub_ne_zero.mpr htEnd.ne'
  simp only [repairedTriangularDemand_apply, not_le.mpr htEnd, ↓reduceIte]
  field_simp [hsub]
  ring

/-- Global continuity of `repairedTriangularDemand` whenever $t_{\mathrm{peak}} \ne 0$. -/
theorem continuous_repairedTriangularDemand (a b : ℝ) {tPeak : ℝ} (htPeak : tPeak ≠ 0)
    (tEnd qp : ℝ) :
    Continuous (repairedTriangularDemand a b tPeak tEnd qp) := by
  have hcont₁ : Continuous (fun t : ℝ ↦ a + ((qp - a) / tPeak) * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hcont₂ : Continuous (fun t : ℝ ↦ qp - ((qp - b) / (tEnd - tPeak)) * (t - tPeak)) :=
    continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))
  refine Continuous.if_le hcont₁ hcont₂ continuous_id continuous_const ?_
  intro t ht
  rw [ht]
  have hleft : a + ((qp - a) / tPeak) * tPeak = qp := by
    field_simp [htPeak]
    ring
  rw [hleft, sub_self, mul_zero, sub_zero]

/-- Monotonicity of `repairedTriangularDemand` on the rising segment $[0, t_{\mathrm{peak}}]$ when
$a \le q_p$ and $0 < t_{\mathrm{peak}}$. -/
theorem monotoneOn_repairedTriangularDemand_left {a b tPeak tEnd qp : ℝ} (htPeak : 0 < tPeak)
    (ha : a ≤ qp) :
    MonotoneOn (repairedTriangularDemand a b tPeak tEnd qp) (Set.Icc 0 tPeak) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  simp only [repairedTriangularDemand_apply, ht₁.2, ht₂.2, ↓reduceIte]
  have hslope : 0 ≤ (qp - a) / tPeak := div_nonneg (sub_nonneg.mpr ha) htPeak.le
  linarith [mul_le_mul_of_nonneg_left ht₁₂ hslope]

/-- Antitonicity of `repairedTriangularDemand` on the falling segment
$[t_{\mathrm{peak}}, t_{\mathrm{end}}]$ when $t_{\mathrm{peak}} \ne 0$,
$t_{\mathrm{peak}} < t_{\mathrm{end}}$, and $b \le q_p$. -/
theorem antitoneOn_repairedTriangularDemand_right {a b tPeak tEnd qp : ℝ}
    (htPeak : tPeak ≠ 0) (htEnd : tPeak < tEnd) (hb : b ≤ qp) :
    AntitoneOn (repairedTriangularDemand a b tPeak tEnd qp) (Set.Icc tPeak tEnd) := by
  have hval : ∀ t ∈ Set.Icc tPeak tEnd,
      repairedTriangularDemand a b tPeak tEnd qp t =
        qp - ((qp - b) / (tEnd - tPeak)) * (t - tPeak) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · rw [repairedTriangularDemand_peak a b htPeak tEnd qp, sub_self, mul_zero, sub_zero]
    · simp only [repairedTriangularDemand_apply, not_le.mpr hlt, ↓reduceIte]
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rw [hval t₁ ht₁, hval t₂ ht₂]
  have hslope : 0 ≤ (qp - b) / (tEnd - tPeak) :=
    div_nonneg (sub_nonneg.mpr hb) (sub_pos.mpr htEnd).le
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right ht₁₂ tPeak) hslope]

/-- Calibrated speed-metering relation $v_k(u, d)$ on I-880N converting metering flow `u` and
demand `d` to a posted speed limit in km/h. -/
def calibratedVslSpeed (u d : ℝ) : ℝ :=
  if d ≤ u then 112 else u / ((350 / 7640) * (7640 - d) + 70)

lemma calibratedVslSpeed_def :
    calibratedVslSpeed =
      fun u d ↦ if d ≤ u then 112 else u / ((350 / 7640) * (7640 - d) + 70) :=
  rfl

@[simp, grind =]
lemma calibratedVslSpeed_apply (u d : ℝ) :
    calibratedVslSpeed u d =
      if d ≤ u then 112 else u / ((350 / 7640) * (7640 - d) + 70) :=
  rfl

/-- Calibrated link travel-time function $\tau_k(u, d) = \frac{\ell}{v_k(u, d)} \cdot 60$ in
minutes for link length $\ell$ (km). -/
def calibratedVslTravelTime (ℓ u d : ℝ) : ℝ :=
  ℓ / calibratedVslSpeed u d * 60

lemma calibratedVslTravelTime_def (ℓ : ℝ) :
    calibratedVslTravelTime ℓ = fun u d ↦ ℓ / calibratedVslSpeed u d * 60 :=
  rfl

@[simp, grind =]
lemma calibratedVslTravelTime_apply (ℓ u d : ℝ) :
    calibratedVslTravelTime ℓ u d = ℓ / calibratedVslSpeed u d * 60 :=
  rfl

/-- Closed-form affine evaluation of the calibrated one-step predicted delay on $[5800, 6240]$ at
$L = 0, D = 0, C = 6240, \Delta t = 1, T_0 = 5, \ell = 9.3, d = 6500$, showing constant linear
slope $-5 / 3600$. -/
theorem predictedNextDelay_calibrated_eq {u : ℝ} (hu : u ∈ Set.Icc 5800 6240) :
    predictedNextDelay 1 0 0 6240 5 (calibratedVslTravelTime 9.3) 6500 u =
      (9.3 * 60 * ((350 / 7640) * (7640 - 6500) + 70)) / 3600 - (5 / 3600) * u := by
  have hu_pos : (0 : ℝ) < u := by linarith [hu.1]
  have hdu : ¬ (6500 : ℝ) ≤ u := by linarith [hu.2]
  have hq : max (0 + u - 6240 * 1) 0 = 0 := max_eq_right (by linarith [hu.2])
  have hK : (350 / 7640 : ℝ) * (7640 - 6500) + 70 ≠ 0 := by norm_num
  simp only [predictedNextDelay_apply, calibratedVslTravelTime_apply, calibratedVslSpeed_apply,
    hdu, ↓reduceIte, hq]
  field_simp [hu_pos.ne', hK]
  ring

/-- Counterexample refuting monotonicity of the one-step predicted delay $\tilde{D}_{k+1}(u)$
under the calibrated I-880N travel-time relation: for $L = 0, D = 0, C = 6240, \Delta t = 1,
T_0 = 5, \ell = 9.3, d = 6500$, the map $u \mapsto \tilde{D}_{k+1}(u)$ is strictly antitone with
slope $-5/3600 < 0$ on $[5800, 6240]$, and fails `MonotoneOn` on $[5800, 6240]$. -/
theorem not_monotoneOn_predictedNextDelay_calibrated :
    let f : ℝ → ℝ := fun u ↦
      predictedNextDelay 1 0 0 6240 5 (calibratedVslTravelTime 9.3) 6500 u
    StrictAntiOn f (Set.Icc 5800 6240) ∧
      f 6240 < f 5800 ∧
      ¬ MonotoneOn f (Set.Icc 5800 6240) := by
  dsimp only
  have hstrict : StrictAntiOn
      (fun u ↦ predictedNextDelay 1 0 0 6240 5 (calibratedVslTravelTime 9.3) 6500 u)
      (Set.Icc 5800 6240) := by
    intro u₁ hu₁ u₂ hu₂ hu₁₂
    dsimp only
    rw [predictedNextDelay_calibrated_eq hu₁, predictedNextDelay_calibrated_eq hu₂]
    linarith
  have hlt : predictedNextDelay 1 0 0 6240 5 (calibratedVslTravelTime 9.3) 6500 6240 <
      predictedNextDelay 1 0 0 6240 5 (calibratedVslTravelTime 9.3) 6500 5800 :=
    hstrict ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  refine ⟨hstrict, hlt, ?_⟩
  intro hmono
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (5800 : ℝ) ≤ 6240)
  linarith

end Papers.arxiv_2505_08059
end
end
