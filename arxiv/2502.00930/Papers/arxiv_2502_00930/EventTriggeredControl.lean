/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstic, Paulo Tabuada, "Event-Triggered Newton-Based Extremum Seeking
   Control", arXiv:2502.00930, https://arxiv.org/abs/2502.00930v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00930.ProblemFormulation
public import PaperLib.Dynamics.HybridSystem.TimeDomain
public import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Event-Triggered Control Emulation and Average Event-Triggering

Formalizes static event-triggered Newton-based extremum seeking (`SET-NewtonES`) and its
time-scaled average event-triggering mechanism (`arXiv:2502.00930v1`, Section 3 and Definition 2).

## Main declarations

- Sampling & ZOH control: `samplingEpoch`, `epochError`, `zohControl`, `samplingError`,
  `samplingError_at_event`, `zohControl_eq_continuous_add_error`.
- Trigger & schedule: `triggerFunction`, `triggerFunction_zero_right`,
  `abs_error_le_of_trigger_nonneg`, `IsStaticEventTriggeredSchedule`,
  `IsStaticEventTriggeredSchedule.isEventSchedule`,
  `IsStaticEventTriggeredSchedule.abs_error_le_of_nonneg`,
  `IsStaticEventTriggeredSchedule.abs_error_le_of_dwellTime`,
  `IsStaticEventTriggeredSchedule.abs_error_le_of_terminal`.
- Closed-loop trajectory & ISS: `IsClosedLoopSETNewtonESSol`, `gradEstimateLinearISSDeriv`,
  `gradEstimateISSDeriv`, `thetaTildeLinearISSRHS`, `hasDerivWithinAt_gradEstimateLinear_iss`,
  `IsClosedLoopSETNewtonESSol.hasDerivWithinAt_gradEstimate_iss`,
  `IsClosedLoopSETNewtonESSol.hasDerivWithinAt_thetaTilde_iss`,
  `hasDerivWithinAt_thetaTilde_linear_iss`.
- Averaged schedule: `IsAveragedSETNewtonESSchedule`,
  `isAveragedSETNewtonESSchedule_zohControl_iff`, `averageTrigger_pos_set_nonempty_of_ne_zero`.
- Witnesses: `expDecayDwellTime`, `expDecaySchedule`, `expDecayGrad`,
  `hasDwellTime_expDecaySchedule`, `isStaticEventTriggeredSchedule_expDecay`,
  `isAveragedSETNewtonESSchedule_expDecay`, `benchmarkExpDecaySchedule_witness`,
  `equilibriumClosedLoopSETNewtonESSol_witness`.
- Practical static trigger deadband & unconditional Zeno exclusion: `practicalTriggerFunction`,
  `IsPracticalEventTriggeredSchedule`, `IsPracticalEventTriggeredSchedule.not_zeno_or_terminal`,
  `IsPracticalEventTriggeredSchedule.finite_active_on_Iic`,
  `IsPracticalEventTriggeredSchedule.abs_samplingError_le`,
  `IsPracticalClosedLoopSETNewtonESSol`,
  `IsPracticalClosedLoopSETNewtonESSol.not_zeno_or_terminal`,
  `IsPracticalClosedLoopSETNewtonESSol.finite_active_on_Iic`,
  `IsPracticalClosedLoopSETNewtonESSol.abs_samplingError_le`.

## Source correspondence

- `alcos2025.tex` (`arXiv:2502.00930v1`):
  - Section 3 (`(eq:s_k_event_siso)`–`(eq:U_MD2)`): `samplingEpoch`, `zohControl`, `epochError`,
    `samplingError`, `samplingError_at_event`, `zohControl_eq_continuous_add_error`,
    `gradEstimateLinearISSDeriv`, `gradEstimateISSDeriv`, `thetaTildeLinearISSRHS`,
    `hasDerivWithinAt_gradEstimateLinear_iss`, `hasDerivWithinAt_thetaTilde_iss`,
    `triggerFunction`, `IsStaticEventTriggeredSchedule`, `IsClosedLoopSETNewtonESSol`,
    `practicalTriggerFunction`, `IsPracticalEventTriggeredSchedule`,
    `IsPracticalClosedLoopSETNewtonESSol`.
  - Section 4, Definition `\label{def:averageStaticEvent}` (`(eq:Psi_event_1_siso)`–`(eq:U_MD3)`):
    `IsAveragedSETNewtonESSchedule`, `isAveragedSETNewtonESSchedule_zohControl_iff`.

## Formalization Notes

- Definition `\label{def:averageStaticEvent}` (`alcos2025.tex` line 427, `arXiv:2502.00930v1`):
  prints `{t̄ ∈ ℝ^+ : t̄ > t̄_k ∧ Ξ(Ĝ_av, e_av) > 0} = ∅` with `> 0` instead of `< 0` (unlike
  line 428, `(eq:tk+1_event_av_siso)`, and Definition `\label{def:staticEvent_siso}`); continuity
  makes the `> 0` set nonempty with infimum `t̄_k` (`averageTrigger_pos_set_nonempty_of_ne_zero`).
- Equation `(eq:dotHatGav_event_3_siso)` (`alcos2025.tex` lines 284–286, `arXiv:2502.00930v1`):
  differentiating `(3 a^3 H^* / 8) sin(ω t) - (a^3 H^* / 8) sin(3 ω t)` yields `a^3` rather than
  `a^2` (`gradEstimateLinearISSDeriv` vs `paperPrintedGradISSDeriv`).
- Definition `\label{def:staticEvent_siso}` (`(eq:Psi_event_siso)`, `alcos2025.tex` line 300,
  `arXiv:2502.00930v1`): in the unaveraged loop, `Ĝ(t) = a sin(ω t) y(t)` vanishes at `t_0 = 0`
  and at every carrier zero `t = n π / ω`, causing zero-deadband static triggering (`ν = 0`) to
  exhibit Zeno accumulation before the next carrier zero; adding a positive practical deadband
  `ν > 0` (`practicalTriggerFunction`) excludes Zeno accumulation unconditionally
  (`IsPracticalClosedLoopSETNewtonESSol.not_zeno_or_terminal`).
-/

@[expose] public section

open Filter Set Topology
open scoped Real

namespace Papers.arxiv_2502_00930

/-! ### 1. Active Sampling Epoch, Zero-Order Hold Control, and Sampling Error -/

/-- Active sampling epoch index `k` at time `t` along `ts : ℕ → ℝ`: returns
`ODE.gluedSwitchIndex ts t` when `t < ts (j + 1)` for some `j` (matching `k` on
`[ts k, ts (k + 1))`), or the minimal stabilizing index `K` when `∀ m ≥ K, ts m = ts K`. -/
noncomputable def samplingEpoch (ts : ℕ → ℝ) (t : ℝ) : ℕ := by
  classical
  exact if ∃ k : ℕ, t < ts (k + 1) then ODE.gluedSwitchIndex ts t
    else if hterm : ∃ K : ℕ, ∀ m ≥ K, ts m = ts K then Nat.find hterm else 0

/-- Definitional equation for `samplingEpoch`. -/
theorem samplingEpoch_def (ts : ℕ → ℝ) (t : ℝ) :
    samplingEpoch ts t = by
      classical
      exact if ∃ k : ℕ, t < ts (k + 1) then ODE.gluedSwitchIndex ts t
        else if hterm : ∃ K : ℕ, ∀ m ≥ K, ts m = ts K then Nat.find hterm else 0 := rfl

/-- Whenever `t < ts (k + 1)` for some `k`, `samplingEpoch ts t = ODE.gluedSwitchIndex ts t`. -/
theorem samplingEpoch_eq_gluedSwitchIndex {ts : ℕ → ℝ} {t : ℝ} (h : ∃ k : ℕ, t < ts (k + 1)) :
    samplingEpoch ts t = ODE.gluedSwitchIndex ts t := by
  classical simp [samplingEpoch_def, h]

/-- On `[ts k, ts (k + 1))` of a monotone schedule `ts`, `samplingEpoch ts t = k`. -/
theorem samplingEpoch_eq_of_mem_Ico {ts : ℕ → ℝ} (hts : Monotone ts) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico (ts k) (ts (k + 1))) : samplingEpoch ts t = k := by
  classical
  have hex : ∃ j : ℕ, t < ts (j + 1) := ⟨k, ht.2⟩
  rw [samplingEpoch_eq_gluedSwitchIndex hex, ODE.gluedSwitchIndex_def]
  simp only [hex, ↓reduceDIte]
  refine le_antisymm (Nat.find_le ht.2) (not_lt.mp fun hlt ↦
    (not_le_of_gt (Nat.find_spec hex)) (ht.1.trans' (hts hlt)))

/-- Along a monotone schedule with constant tail `∀ m ≥ K, ts m = ts K`, `ts (samplingEpoch ts t)
= ts K` for all `t ≥ ts K`. -/
theorem ts_samplingEpoch_of_terminal {ts : ℕ → ℝ} (hts : Monotone ts) {K : ℕ}
    (hterm : ∀ m ≥ K, ts m = ts K) {t : ℝ} (ht : ts K ≤ t) :
    ts (samplingEpoch ts t) = ts K := by
  classical
  have hnot : ¬ ∃ j : ℕ, t < ts (j + 1) := fun ⟨j, hj⟩ ↦ (not_le_of_gt hj)
    ((le_total (j + 1) K).elim (fun h ↦ (hts h).trans ht) (fun h ↦ (hterm (j + 1) h).le.trans ht))
  have hexTerm : ∃ N : ℕ, ∀ m ≥ N, ts m = ts N := ⟨K, hterm⟩
  rw [show samplingEpoch ts t = Nat.find hexTerm by simp [samplingEpoch_def, hnot, hexTerm]]
  exact (Nat.find_spec hexTerm K (Nat.find_le hterm)).symm

private lemma succ_pred_of_lt {k m : ℕ} (h : k < m) : ∃ m', m = m' + 1 :=
  Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k) h))

/-- At every event instant `ts k` of a monotone schedule `ts`, `ts (samplingEpoch ts (ts k)) =
ts k`. -/
theorem ts_samplingEpoch_at_event {ts : ℕ → ℝ} (hts : Monotone ts) (k : ℕ) :
    ts (samplingEpoch ts (ts k)) = ts k := by
  classical
  by_cases hex : ∃ j : ℕ, ts k < ts (j + 1)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, Nat.find hex = m := ⟨_, rfl⟩
    have hkm : k ≤ m := not_lt.mp fun hnot ↦
      (not_le_of_gt (hm ▸ Nat.find_spec hex)) (hts hnot)
    rw [samplingEpoch_eq_gluedSwitchIndex hex, ODE.gluedSwitchIndex_def]
    simp only [hex, ↓reduceDIte, hm]
    rcases eq_or_lt_of_le hkm with rfl | hlt_km
    · rfl
    · obtain ⟨m', rfl⟩ := succ_pred_of_lt hlt_km
      exact le_antisymm (not_lt.mp (Nat.find_min hex (hm ▸ Nat.lt_succ_self m'))) (hts hkm)
  · refine ts_samplingEpoch_of_terminal hts (fun m hm ↦ ?_) le_rfl
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · obtain ⟨m', rfl⟩ := succ_pred_of_lt hlt
      exact le_antisymm (not_lt.mp (not_exists.mp hex m')) (hts hm)

/-- Epoch-`k` sampling error `e_k(t) = Γ(t_k) * Ĝ(t_k) - Γ(t) * Ĝ(t)` relative to `ts k`. -/
noncomputable def epochError (ts : ℕ → ℝ) (gamma gHat : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  gamma (ts k) * gHat (ts k) - gamma t * gHat t

/-- Definitional equation for `epochError`. -/
theorem epochError_def (ts : ℕ → ℝ) (gamma gHat : ℝ → ℝ) (k : ℕ) :
    epochError ts gamma gHat k = fun t ↦ gamma (ts k) * gHat (ts k) - gamma t * gHat t := rfl

/-- Pointwise evaluation formula for `epochError`. -/
@[simp, grind =]
theorem epochError_apply (ts : ℕ → ℝ) (gamma gHat : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    epochError ts gamma gHat k t = gamma (ts k) * gHat (ts k) - gamma t * gHat t := rfl

/-- The epoch-`k` sampling error vanishes at `t = ts k`. -/
@[grind =]
theorem epochError_self (ts : ℕ → ℝ) (gamma gHat : ℝ → ℝ) (k : ℕ) :
    epochError ts gamma gHat k (ts k) = 0 := sub_self _

/-- Zero-order hold (ZOH) event-triggered Newton control law `u(t) = -K * Γ(t_k) * Ĝ(t_k)` on
`[t_k, t_{k+1})`. -/
noncomputable def zohControl (gain : ℝ) (ts : ℕ → ℝ) (gamma gHat : ℝ → ℝ) (t : ℝ) : ℝ :=
  (-gain) * gamma (ts (samplingEpoch ts t)) * gHat (ts (samplingEpoch ts t))

/-- Definitional equation for `zohControl`. -/
theorem zohControl_def (gain : ℝ) (ts : ℕ → ℝ) (gamma gHat : ℝ → ℝ) :
    zohControl gain ts gamma gHat =
      fun t ↦ (-gain) * gamma (ts (samplingEpoch ts t)) * gHat (ts (samplingEpoch ts t)) := rfl

/-- Pointwise evaluation formula for `zohControl`. -/
@[simp, grind =]
theorem zohControl_apply (gain : ℝ) (ts : ℕ → ℝ) (gamma gHat : ℝ → ℝ) (t : ℝ) :
    zohControl gain ts gamma gHat t =
      -gain * gamma (ts (samplingEpoch ts t)) * gHat (ts (samplingEpoch ts t)) := rfl

/-- On `[ts k, ts (k + 1))` of a monotone schedule, `zohControl` equals
`-gain * gamma (ts k) * gHat (ts k)`. -/
theorem zohControl_eq_of_mem_Ico {gain : ℝ} {ts : ℕ → ℝ} (hts : Monotone ts) (gamma gHat : ℝ → ℝ)
    {k : ℕ} {t : ℝ} (ht : t ∈ Ico (ts k) (ts (k + 1))) :
    zohControl gain ts gamma gHat t = -gain * gamma (ts k) * gHat (ts k) := by
  rw [zohControl_apply, samplingEpoch_eq_of_mem_Ico hts ht]

/-- On `[ts K, ∞)` of a monotone schedule with constant tail `∀ m ≥ K, ts m = ts K`, `zohControl`
equals `-gain * gamma (ts K) * gHat (ts K)`. -/
theorem zohControl_eq_of_terminal {gain : ℝ} {ts : ℕ → ℝ} (hts : Monotone ts) (gamma gHat : ℝ → ℝ)
    {K : ℕ} (hterm : ∀ m ≥ K, ts m = ts K) {t : ℝ} (ht : ts K ≤ t) :
    zohControl gain ts gamma gHat t = -gain * gamma (ts K) * gHat (ts K) := by
  rw [zohControl_apply, ts_samplingEpoch_of_terminal hts hterm ht]

/-- Closed-loop event-triggered sampling error `e(t) = Γ(t_k) * Ĝ(t_k) - Γ(t) * Ĝ(t)` on
`[t_k, t_{k+1})`. -/
noncomputable def samplingError (ts : ℕ → ℝ) (gamma gHat : ℝ → ℝ) (t : ℝ) : ℝ :=
  gamma (ts (samplingEpoch ts t)) * gHat (ts (samplingEpoch ts t)) - gamma t * gHat t

/-- Definitional equation for `samplingError`. -/
theorem samplingError_def (ts : ℕ → ℝ) (gamma gHat : ℝ → ℝ) :
    samplingError ts gamma gHat =
      fun t ↦ gamma (ts (samplingEpoch ts t)) * gHat (ts (samplingEpoch ts t)) -
        gamma t * gHat t := rfl

/-- Pointwise evaluation formula for `samplingError`. -/
@[simp, grind =]
theorem samplingError_apply (ts : ℕ → ℝ) (gamma gHat : ℝ → ℝ) (t : ℝ) :
    samplingError ts gamma gHat t =
      gamma (ts (samplingEpoch ts t)) * gHat (ts (samplingEpoch ts t)) - gamma t * gHat t := rfl

/-- On `[ts k, ts (k + 1))` of a monotone schedule, `samplingError` equals
`gamma (ts k) * gHat (ts k) - gamma t * gHat t`. -/
theorem samplingError_eq_of_mem_Ico {ts : ℕ → ℝ} (hts : Monotone ts) (gamma gHat : ℝ → ℝ)
    {k : ℕ} {t : ℝ} (ht : t ∈ Ico (ts k) (ts (k + 1))) :
    samplingError ts gamma gHat t = gamma (ts k) * gHat (ts k) - gamma t * gHat t := by
  rw [samplingError_apply, samplingEpoch_eq_of_mem_Ico hts ht]

/-- On `[ts K, ∞)` of a monotone schedule with constant tail `∀ m ≥ K, ts m = ts K`,
`samplingError` equals `gamma (ts K) * gHat (ts K) - gamma t * gHat t`. -/
theorem samplingError_eq_of_terminal {ts : ℕ → ℝ} (hts : Monotone ts) (gamma gHat : ℝ → ℝ)
    {K : ℕ} (hterm : ∀ m ≥ K, ts m = ts K) {t : ℝ} (ht : ts K ≤ t) :
    samplingError ts gamma gHat t = gamma (ts K) * gHat (ts K) - gamma t * gHat t := by
  rw [samplingError_apply, ts_samplingEpoch_of_terminal hts hterm ht]

/-- At every event instant `ts k` of a monotone schedule `ts`, `samplingError` vanishes. -/
theorem samplingError_at_event {ts : ℕ → ℝ} (hts : Monotone ts) (gamma gHat : ℝ → ℝ) (k : ℕ) :
    samplingError ts gamma gHat (ts k) = 0 := by
  rw [samplingError_apply, ts_samplingEpoch_at_event hts k, sub_self]

/-- Exact ISS decomposition `u(t) = -K * Γ(t) * Ĝ(t) - K * e(t)` of the ZOH control input. -/
theorem zohControl_eq_continuous_add_error (gain : ℝ) (ts : ℕ → ℝ) (gamma gHat : ℝ → ℝ) (t : ℝ) :
    zohControl gain ts gamma gHat t =
      -gain * gamma t * gHat t - gain * samplingError ts gamma gHat t := by
  simp only [zohControl_apply, samplingError_apply]; ring

/-! ### 2. Nonlinear Triggering Mapping and Static Event-Triggered Schedule -/

/-- Nonlinear static event-triggering function `Ξ(Ĝ, e) = σ * |Ĝ| - β * |e|`. -/
def triggerFunction (sigma beta gHat e : ℝ) : ℝ := sigma * |gHat| - beta * |e|

/-- Definitional equation for `triggerFunction`. -/
theorem triggerFunction_def (sigma beta : ℝ) :
    triggerFunction sigma beta = fun gHat e ↦ sigma * |gHat| - beta * |e| := rfl

/-- Pointwise evaluation formula for `triggerFunction`. -/
@[simp, grind =]
theorem triggerFunction_apply (sigma beta gHat e : ℝ) :
    triggerFunction sigma beta gHat e = sigma * |gHat| - beta * |e| := rfl

/-- At zero error `e = 0`, `Ξ(Ĝ, 0) = σ * |Ĝ|`. -/
@[grind =]
theorem triggerFunction_zero_right (sigma beta gHat : ℝ) :
    triggerFunction sigma beta gHat 0 = sigma * |gHat| := by simp [triggerFunction_apply]

/-- At zero error `e = 0`, `Ξ(Ĝ, 0) ≥ 0` whenever `0 ≤ σ`. -/
theorem triggerFunction_zero_right_nonneg {sigma : ℝ} (hσ : 0 ≤ sigma) (beta gHat : ℝ) :
    0 ≤ triggerFunction sigma beta gHat 0 :=
  (triggerFunction_zero_right sigma beta gHat).symm ▸ mul_nonneg hσ (abs_nonneg gHat)

/-- Whenever `0 ≤ Ξ(Ĝ, e)` and `0 < β`, the sampling error satisfies `|e| ≤ (σ / β) * |Ĝ|`. -/
theorem abs_error_le_of_trigger_nonneg {sigma beta gHat e : ℝ}
    (h : 0 ≤ triggerFunction sigma beta gHat e) (hβ : 0 < beta) :
    |e| ≤ (sigma / beta) * |gHat| := by
  rw [triggerFunction_apply] at h; rw [div_mul_eq_mul_div, le_div_iff₀ hβ]; linarith

/-- Static event-triggered schedule predicate: `ts 0 = 0`, `ts` is monotone, at each step `k`
either `{t : ℝ | ts k < t ∧ Ξ(Ĝ(t), e_k(t)) < 0}` is empty (`ts (k + 1) = ts k`) or nonempty
(`ts k < ts (k + 1)` and `ts (k + 1) = sInf S_k`), and `0 ≤ Ξ(Ĝ(t), e_k(t))` holds on every
active interval `[ts k, ts (k + 1))`. -/
def IsStaticEventTriggeredSchedule (sigma beta : ℝ) (gHat : ℝ → ℝ)
    (e : ℕ → ℝ → ℝ) (ts : ℕ → ℝ) : Prop :=
  ts 0 = 0 ∧ Monotone ts ∧
  (∀ k : ℕ,
    let S := {t : ℝ | ts k < t ∧ triggerFunction sigma beta (gHat t) (e k t) < 0}
    (S = ∅ → ts (k + 1) = ts k) ∧ (S.Nonempty → ts k < ts (k + 1) ∧ ts (k + 1) = sInf S)) ∧
  (∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)), 0 ≤ triggerFunction sigma beta (gHat t) (e k t))

/-- Characterization of `IsStaticEventTriggeredSchedule`. -/
@[simp, grind =]
theorem isStaticEventTriggeredSchedule_iff {sigma beta : ℝ} {gHat : ℝ → ℝ} {e : ℕ → ℝ → ℝ}
    {ts : ℕ → ℝ} : IsStaticEventTriggeredSchedule sigma beta gHat e ts ↔
      ts 0 = 0 ∧ Monotone ts ∧
      (∀ k : ℕ,
        let S := {t : ℝ | ts k < t ∧ triggerFunction sigma beta (gHat t) (e k t) < 0}
        (S = ∅ → ts (k + 1) = ts k) ∧ (S.Nonempty → ts k < ts (k + 1) ∧ ts (k + 1) = sInf S)) ∧
      (∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
        0 ≤ triggerFunction sigma beta (gHat t) (e k t)) := Iff.rfl

section StaticScheduleAPI

variable {sigma beta : ℝ} {gHat : ℝ → ℝ} {e : ℕ → ℝ → ℝ} {ts : ℕ → ℝ}

/-- Initial event time `ts 0 = 0` of a static event-triggered schedule. -/
theorem IsStaticEventTriggeredSchedule.zero_eq
    (h : IsStaticEventTriggeredSchedule sigma beta gHat e ts) : ts 0 = 0 := h.1

/-- Monotonicity of a static event-triggered schedule. -/
theorem IsStaticEventTriggeredSchedule.monotone
    (h : IsStaticEventTriggeredSchedule sigma beta gHat e ts) : Monotone ts := h.2.1

/-- Every static event-triggered schedule is a `Dynamics.IsEventSchedule`. -/
theorem IsStaticEventTriggeredSchedule.isEventSchedule
    (h : IsStaticEventTriggeredSchedule sigma beta gHat e ts) :
    Dynamics.IsEventSchedule ts := Dynamics.isEventSchedule_iff.mpr ⟨h.zero_eq, h.monotone⟩

/-- Terminal constant-tail step rule when the violation set is empty. -/
theorem IsStaticEventTriggeredSchedule.step_of_empty
    (h : IsStaticEventTriggeredSchedule sigma beta gHat e ts) {k : ℕ}
    (hempty : {t : ℝ | ts k < t ∧ triggerFunction sigma beta (gHat t) (e k t) < 0} = ∅) :
    ts (k + 1) = ts k := (h.2.2.1 k).1 hempty

/-- First-crossing infimum step rule when the violation set is nonempty. -/
theorem IsStaticEventTriggeredSchedule.step_of_nonempty
    (h : IsStaticEventTriggeredSchedule sigma beta gHat e ts) {k : ℕ}
    (hne : {t : ℝ | ts k < t ∧ triggerFunction sigma beta (gHat t) (e k t) < 0}.Nonempty) :
    ts k < ts (k + 1) ∧
      ts (k + 1) = sInf {t : ℝ | ts k < t ∧ triggerFunction sigma beta (gHat t) (e k t) < 0} :=
  (h.2.2.1 k).2 hne

/-- Nonnegativity of `Ξ(Ĝ(t), e_k(t))` on every active interval `[ts k, ts (k + 1))`. -/
theorem IsStaticEventTriggeredSchedule.trigger_nonneg_on_Ico
    (h : IsStaticEventTriggeredSchedule sigma beta gHat e ts) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ico (ts k) (ts (k + 1))) :
    0 ≤ triggerFunction sigma beta (gHat t) (e k t) := h.2.2.2 k t ht

/-- When every epoch's violation set is nonempty, the schedule is strictly increasing. -/
theorem IsStaticEventTriggeredSchedule.strictMono_of_nonempty
    (h : IsStaticEventTriggeredSchedule sigma beta gHat e ts)
    (hne : ∀ k : ℕ, {t : ℝ | ts k < t ∧ triggerFunction sigma beta (gHat t) (e k t) < 0}.Nonempty) :
    StrictMono ts := strictMono_nat_of_lt_succ fun k ↦ (h.step_of_nonempty (hne k)).1

end StaticScheduleAPI

section StaticEpochAPI

variable {sigma beta : ℝ} {gamma gHat : ℝ → ℝ} {ts : ℕ → ℝ}

/-- For an unbounded strictly increasing static event-triggered schedule driven by `epochError`,
`0 ≤ Ξ(Ĝ(t), samplingError ts gamma gHat t)` holds for all `t ≥ 0`. -/
theorem IsStaticEventTriggeredSchedule.samplingError_trigger_nonneg_of_nonneg
    (h : IsStaticEventTriggeredSchedule sigma beta gHat (epochError ts gamma gHat) ts)
    (hstrict : StrictMono ts) (htop : Tendsto ts atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ triggerFunction sigma beta (gHat t) (samplingError ts gamma gHat t) := by
  have hmem := ODE.mem_Ico_gluedSwitchIndex h.zero_eq hstrict htop ht
  rw [samplingError_eq_of_mem_Ico h.monotone gamma gHat hmem]
  exact h.trigger_nonneg_on_Ico (ODE.gluedSwitchIndex ts t) hmem

/-- For an unbounded strictly increasing static event-triggered schedule driven by `epochError`
with `0 < β`, `|e(t)| ≤ (σ / β) * |Ĝ(t)|` holds for all `t ≥ 0`. -/
theorem IsStaticEventTriggeredSchedule.abs_error_le_of_nonneg
    (h : IsStaticEventTriggeredSchedule sigma beta gHat (epochError ts gamma gHat) ts)
    (hstrict : StrictMono ts) (htop : Tendsto ts atTop atTop) (hβ : 0 < beta) {t : ℝ}
    (ht : 0 ≤ t) : |samplingError ts gamma gHat t| ≤ (sigma / beta) * |gHat t| :=
  abs_error_le_of_trigger_nonneg (h.samplingError_trigger_nonneg_of_nonneg hstrict htop ht) hβ

/-- When a static event-triggered schedule admits a uniform dwell time `τ_d > 0`, it avoids Zeno
behavior and enforces `|e(t)| ≤ (σ / β) * |Ĝ(t)|` for all `t ≥ 0`. -/
theorem IsStaticEventTriggeredSchedule.abs_error_le_of_dwellTime {tauD : ℝ}
    (h : IsStaticEventTriggeredSchedule sigma beta gHat (epochError ts gamma gHat) ts)
    (hdwell : Dynamics.HasDwellTime ts tauD) (hβ : 0 < beta) :
    ¬ Dynamics.IsZenoSchedule ts ∧
      ∀ t ≥ 0, |samplingError ts gamma gHat t| ≤ (sigma / beta) * |gHat t| :=
  ⟨hdwell.not_isZenoSchedule, fun _ ht ↦ h.abs_error_le_of_nonneg
    (strictMono_nat_of_lt_succ fun k ↦ by linarith [hdwell.pos, hdwell.step_ge k])
    hdwell.tendsto_atTop hβ ht⟩

/-- Once a static event-triggered schedule driven by `epochError` repeats `ts (K + 1) = ts K`,
all subsequent event times equal `ts K`. -/
theorem IsStaticEventTriggeredSchedule.terminal_of_step_eq
    (h : IsStaticEventTriggeredSchedule sigma beta gHat (epochError ts gamma gHat) ts)
    {K : ℕ} (hstep : ts (K + 1) = ts K) : ∀ m ≥ K, ts m = ts K := by
  have hempty : ∀ j ≥ K, {t : ℝ | ts j < t ∧
      triggerFunction sigma beta (gHat t) (epochError ts gamma gHat j t) < 0} = ∅ ∧
      ts (j + 1) = ts j := fun j hj ↦ Nat.le_induction
    ⟨by by_contra hne; linarith [(h.step_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne)).1],
      hstep⟩
    (fun j _ ih ↦
      have hS : {t : ℝ | ts (j + 1) < t ∧ triggerFunction sigma beta (gHat t)
          (epochError ts gamma gHat (j + 1) t) < 0} = ∅ := by
        convert ih.1 using 2; ext t; simp [ih.2, epochError_apply]
      ⟨hS, h.step_of_empty hS⟩) j hj
  exact fun m hm ↦ Nat.le_induction rfl (fun m hm' ih ↦ (hempty m hm').2.trans ih) m hm

/-- For a finite terminal static event-triggered schedule (`ts (K + 1) = ts K`) with `0 ≤ σ` and
`0 < β`, `|e(t)| ≤ (σ / β) * |Ĝ(t)|` holds for all `t ≥ 0`. -/
theorem IsStaticEventTriggeredSchedule.abs_error_le_of_terminal
    (h : IsStaticEventTriggeredSchedule sigma beta gHat (epochError ts gamma gHat) ts)
    {K : ℕ} (hstep : ts (K + 1) = ts K) (hσ : 0 ≤ sigma) (hβ : 0 < beta) {t : ℝ}
    (ht : 0 ≤ t) : |samplingError ts gamma gHat t| ≤ (sigma / beta) * |gHat t| := by
  refine abs_error_le_of_trigger_nonneg ?_ hβ
  rcases lt_or_ge t (ts K) with hlt | hge
  · have hex : ∃ j : ℕ, t < ts j := ⟨K, hlt⟩
    classical
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
      have hfind := Nat.find_spec hex; rw [h0, h.zero_eq] at hfind; linarith
    have hmem : t ∈ Ico (ts m) (ts (m + 1)) :=
      ⟨not_lt.mp (Nat.find_min hex (hm ▸ Nat.lt_succ_self m)), hm ▸ Nat.find_spec hex⟩
    rw [samplingError_eq_of_mem_Ico h.monotone gamma gHat hmem]
    exact h.trigger_nonneg_on_Ico m hmem
  · rw [samplingError_eq_of_terminal h.monotone gamma gHat (h.terminal_of_step_eq hstep) hge]
    rcases hge.eq_or_lt with rfl | hgt
    · rw [sub_self]; exact triggerFunction_zero_right_nonneg hσ beta (gHat (ts K))
    · by_contra hneg; linarith [(h.step_of_nonempty ⟨t, hgt, not_le.mp hneg⟩).1]

end StaticEpochAPI

/-! ### 3. Closed-Loop Sampled-Data SET-NewtonES Trajectory and ISS Identities -/

private lemma gradEstimateLinear_eq (m : ExtremumMap) (d : DitherSignal) (θtilde t : ℝ) :
    gradEstimateLinear m d θtilde t =
      (d.amp ^ 2 * m.hStar / 2) * (1 - Real.cos (2 * d.omega * t)) * θtilde +
        (d.amp * m.qStar + 3 * d.amp ^ 3 * m.hStar / 8) * Real.sin (d.omega * t) -
        (d.amp ^ 3 * m.hStar / 8) * Real.sin (3 * d.omega * t) := rfl

private lemma gradEstimateLinearDeriv_eq (m : ExtremumMap) (d : DitherSignal) (θtilde u t : ℝ) :
    gradEstimateLinearDeriv m d θtilde u t =
      (d.amp ^ 2 * m.hStar / 2) * (1 - Real.cos (2 * d.omega * t)) * u +
        d.amp ^ 2 * d.omega * m.hStar * Real.sin (2 * d.omega * t) * θtilde +
        (d.amp * d.omega * m.qStar + 3 * d.amp ^ 3 * d.omega * m.hStar / 8) *
          Real.cos (d.omega * t) -
        (3 * d.amp ^ 3 * d.omega * m.hStar / 8) * Real.cos (3 * d.omega * t) := rfl

private lemma riccatiFilterRHS_eq (omegaR hHat gamma : ℝ) :
    riccatiFilterRHS omegaR hHat gamma = omegaR * gamma - omegaR * hHat * gamma ^ 2 := rfl

private lemma isRiccatiFilterSolOn_iff (omegaR : ℝ) (hHat gamma : ℝ → ℝ) (S : Set ℝ) :
    IsRiccatiFilterSolOn omegaR hHat gamma S ↔
      ∀ t ∈ S, HasDerivWithinAt gamma (riccatiFilterRHS omegaR (hHat t) (gamma t)) S t := Iff.rfl

/-- Closed-loop sampled-data static event-triggered Newton-based extremum seeking
(`SET-NewtonES`) trajectory predicate on `[0, ∞)`: `θhat` is continuous on `[0, ∞)` with
right-derivative equal to the ZOH control `u(t) = -K * Γ(t_k) * Ĝ(t_k)` on `[t_k, t_{k+1})`,
`gamma` solves the dynamic Riccati inverse-Hessian filter ODE on `[0, ∞)`, and `ts` satisfies
`IsStaticEventTriggeredSchedule` for `Ĝ` and `epochError ts gamma gHat`. -/
def IsClosedLoopSETNewtonESSol (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (θhat gamma : ℝ → ℝ) (ts : ℕ → ℝ) : Prop :=
  let gHat := fun t ↦ gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
  let hHat := fun t ↦
    hessianEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
  ContinuousOn θhat (Ici 0) ∧
    (∀ t ≥ 0, HasDerivWithinAt θhat (zohControl c.gain ts gamma gHat t) (Ici t) t) ∧
    IsRiccatiFilterSolOn c.omegaR hHat gamma (Ici 0) ∧
    IsStaticEventTriggeredSchedule c.sigma c.beta gHat (epochError ts gamma gHat) ts

/-- Characterization of `IsClosedLoopSETNewtonESSol`. -/
@[simp, grind =]
theorem isClosedLoopSETNewtonESSol_iff {m : ExtremumMap} {d : DitherSignal} {c : NewtonController}
    {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ} : IsClosedLoopSETNewtonESSol m d c θhat gamma ts ↔
      let gHat := fun t ↦
        gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
      let hHat := fun t ↦
        hessianEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
      ContinuousOn θhat (Ici 0) ∧
        (∀ t ≥ 0, HasDerivWithinAt θhat (zohControl c.gain ts gamma gHat t) (Ici t) t) ∧
        IsRiccatiFilterSolOn c.omegaR hHat gamma (Ici 0) ∧
        IsStaticEventTriggeredSchedule c.sigma c.beta gHat (epochError ts gamma gHat) ts := Iff.rfl

section ClosedLoopAPI

variable {m : ExtremumMap} {d : DitherSignal} {c : NewtonController}
  {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ}

/-- Continuity of `θhat` on `[0, ∞)` for any `IsClosedLoopSETNewtonESSol`. -/
theorem IsClosedLoopSETNewtonESSol.continuousOn_thetaHat
    (h : IsClosedLoopSETNewtonESSol m d c θhat gamma ts) :
    ContinuousOn θhat (Ici 0) := h.1

/-- Continuity of `gamma` on `[0, ∞)` for any `IsClosedLoopSETNewtonESSol`. -/
theorem IsClosedLoopSETNewtonESSol.continuousOn_gamma
    (h : IsClosedLoopSETNewtonESSol m d c θhat gamma ts) : ContinuousOn gamma (Ici 0) := fun t ht ↦
  ((isRiccatiFilterSolOn_iff _ _ _ _).mp h.2.2.1 t ht).continuousWithinAt

/-- Continuity of the closed-loop demodulated gradient estimate `Ĝ` on `[0, ∞)`. -/
theorem IsClosedLoopSETNewtonESSol.continuousOn_gradEstimate
    (h : IsClosedLoopSETNewtonESSol m d c θhat gamma ts) :
    ContinuousOn
      (fun t ↦ gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t)
      (Ici 0) := by
  have hθ := h.continuousOn_thetaHat
  simp only [gradEstimate_apply, plantOutput_apply, inputFromError_apply]
  have hsin : ContinuousOn (fun t ↦ Real.sin (d.omega * t)) (Ici 0) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  exact (continuousOn_const.mul hsin).mul
    (continuousOn_const.add (continuousOn_const.mul
      (ContinuousOn.pow ((((hθ.sub continuousOn_const).add
        (continuousOn_const.mul hsin)).add continuousOn_const).sub continuousOn_const) 2)))

/-- The switching schedule of a closed-loop `SET-NewtonES` trajectory satisfies
`IsStaticEventTriggeredSchedule`. -/
theorem IsClosedLoopSETNewtonESSol.isStaticEventTriggeredSchedule
    (h : IsClosedLoopSETNewtonESSol m d c θhat gamma ts) :
    let gHat := fun t ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
    IsStaticEventTriggeredSchedule c.sigma c.beta gHat (epochError ts gamma gHat) ts := h.2.2.2

/-- The switching schedule of a closed-loop `SET-NewtonES` trajectory is a
`Dynamics.IsEventSchedule`. -/
theorem IsClosedLoopSETNewtonESSol.isEventSchedule
    (h : IsClosedLoopSETNewtonESSol m d c θhat gamma ts) :
    Dynamics.IsEventSchedule ts := h.isStaticEventTriggeredSchedule.isEventSchedule

/-- On `[ts k, ts (k + 1))`, `θhat` has right-derivative `-K * Γ(ts k) * Ĝ(ts k)`. -/
theorem IsClosedLoopSETNewtonESSol.hasDerivWithinAt_thetaHat_of_mem_Ico
    (h : IsClosedLoopSETNewtonESSol m d c θhat gamma ts) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ico (ts k) (ts (k + 1))) : HasDerivWithinAt θhat (-c.gain * gamma (ts k) *
      gradEstimate d (plantOutput m (inputFromError m d (θhat (ts k) - m.thetaStar) (ts k)))
        (ts k)) (Ici t) t := by
  have hd := h.2.1 t ((h.isEventSchedule.nonneg k).trans ht.1)
  rwa [zohControl_eq_of_mem_Ico h.isEventSchedule.monotone gamma _ ht] at hd

/-- For every `t ≥ 0`, `θhat` has right-derivative `-K * Γ(t) * Ĝ(t) - K * e(t)`. -/
theorem IsClosedLoopSETNewtonESSol.hasDerivWithinAt_thetaHat_iss
    (h : IsClosedLoopSETNewtonESSol m d c θhat gamma ts) {t : ℝ} (ht : 0 ≤ t) :
    let gHat := fun s ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat s - m.thetaStar) s)) s
    HasDerivWithinAt θhat (-c.gain * gamma t * gHat t - c.gain * samplingError ts gamma gHat t)
      (Ici t) t := by
  dsimp only; have hd := h.2.1 t ht; rwa [zohControl_eq_continuous_add_error] at hd

/-- For every `t ≥ 0`, `gamma` solves `Γ'(t) = ω_r * Γ(t) - ω_r * Ĥ(t) * Γ(t)^2`. -/
theorem IsClosedLoopSETNewtonESSol.hasDerivWithinAt_gamma
    (h : IsClosedLoopSETNewtonESSol m d c θhat gamma ts) {t : ℝ} (ht : 0 ≤ t) :
    let hHat := fun s ↦
      hessianEstimate d (plantOutput m (inputFromError m d (θhat s - m.thetaStar) s)) s
    HasDerivWithinAt gamma (riccatiFilterRHS c.omegaR (hHat t) (gamma t)) (Ici t) t :=
  ((isRiccatiFilterSolOn_iff _ _ _ _).mp h.2.2.1 t ht).mono (Ici_subset_Ici.mpr ht)

/-- When `ts` is strictly increasing and unbounded, `|e(t)| ≤ (σ / β) * |Ĝ(t)|` for `t ≥ 0`. -/
theorem IsClosedLoopSETNewtonESSol.abs_samplingError_le
    (h : IsClosedLoopSETNewtonESSol m d c θhat gamma ts) (hstrict : StrictMono ts)
    (htop : Tendsto ts atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    let gHat := fun s ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat s - m.thetaStar) s)) s
    |samplingError ts gamma gHat t| ≤ (c.sigma / c.beta) * |gHat t| :=
  h.isStaticEventTriggeredSchedule.abs_error_le_of_nonneg hstrict htop c.beta_pos ht

end ClosedLoopAPI

private lemma hasDerivWithinAt_sin_mul (k t : ℝ) (S : Set ℝ) :
    HasDerivWithinAt (fun s ↦ Real.sin (k * s)) (k * Real.cos (k * t)) S t :=
  ((Real.hasDerivAt_sin (k * t)).comp t
    ((hasDerivAt_id' t).const_mul k)).hasDerivWithinAt.congr_deriv (by ring)

private lemma hasDerivWithinAt_cos_mul (k t : ℝ) (S : Set ℝ) :
    HasDerivWithinAt (fun s ↦ Real.cos (k * s)) (-(k * Real.sin (k * t))) S t :=
  ((Real.hasDerivAt_cos (k * t)).comp t
    ((hasDerivAt_id' t).const_mul k)).hasDerivWithinAt.congr_deriv (by ring)

/-- Exact within-set chain-rule time derivative of `s ↦ gradEstimateLinear m d (θtilde s) s`. -/
theorem hasDerivWithinAt_gradEstimateLinear (m : ExtremumMap) (d : DitherSignal)
    {θtilde : ℝ → ℝ} {u t : ℝ} {S : Set ℝ} (hθ : HasDerivWithinAt θtilde u S t) :
    HasDerivWithinAt (fun s ↦ gradEstimateLinear m d (θtilde s) s)
      (gradEstimateLinearDeriv m d (θtilde t) u t) S t := by
  simp only [gradEstimateLinear_eq, gradEstimateLinearDeriv_eq]
  have h1 := ((hasDerivWithinAt_cos_mul (2 * d.omega) t S).const_sub 1).const_mul
    (d.amp ^ 2 * m.hStar / 2) |>.mul hθ
  have h2 := (hasDerivWithinAt_sin_mul d.omega t S).const_mul
    (d.amp * m.qStar + 3 * d.amp ^ 3 * m.hStar / 8)
  have h3 := (hasDerivWithinAt_sin_mul (3 * d.omega) t S).const_mul
    (d.amp ^ 3 * m.hStar / 8)
  exact ((h1.add h2).sub h3).congr_deriv (by ring)

/-- Exact within-set time derivative of the un-truncated gradient estimate
`s ↦ gradEstimate d (plantOutput m (inputFromError m d (θtilde s) s)) s`. -/
theorem hasDerivWithinAt_gradEstimate (m : ExtremumMap) (d : DitherSignal)
    {θtilde : ℝ → ℝ} {u t : ℝ} {S : Set ℝ} (hθ : HasDerivWithinAt θtilde u S t) :
    HasDerivWithinAt (fun s ↦ gradEstimate d (plantOutput m (inputFromError m d (θtilde s) s)) s)
      (gradEstimateLinearDeriv m d (θtilde t) u t +
        (d.amp * d.omega * m.hStar / 2) * Real.cos (d.omega * t) * θtilde t ^ 2 +
        d.amp * m.hStar * Real.sin (d.omega * t) * θtilde t * u) S t := by
  rw [show (fun s ↦ gradEstimate d (plantOutput m (inputFromError m d (θtilde s) s)) s) =
      fun s ↦ gradEstimateLinear m d (θtilde s) s +
        (d.amp * m.hStar / 2) * Real.sin (d.omega * s) * θtilde s ^ 2 by
    ext s; linarith [gradEstimate_sub_gradEstimateLinear m d (θtilde s) s]]
  have hquad := ((hasDerivWithinAt_sin_mul d.omega t S).const_mul
    (d.amp * m.hStar / 2)).mul (hθ.pow 2)
  refine ((hasDerivWithinAt_gradEstimateLinear m d hθ).add hquad).congr_deriv ?_
  dsimp only [Pi.pow_apply]; ring

/-- Exact ISS differential right-hand side for `gradEstimateLinear` under
`u = -K * Γ * Ĝ - K * e`. -/
noncomputable def gradEstimateLinearISSDeriv (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (θtilde gamma gHat e t : ℝ) : ℝ :=
  -(d.amp ^ 2 / 2) * (1 - Real.cos (2 * d.omega * t)) * m.hStar * c.gain * gamma * gHat -
    (d.amp ^ 2 / 2) * (1 - Real.cos (2 * d.omega * t)) * m.hStar * c.gain * e -
    (3 * d.amp ^ 3 * d.omega * m.hStar / 8) * Real.cos (3 * d.omega * t) +
    d.amp ^ 2 * d.omega * m.hStar * Real.sin (2 * d.omega * t) * θtilde +
    (d.amp * d.omega * m.qStar + 3 * d.amp ^ 3 * d.omega * m.hStar / 8) * Real.cos (d.omega * t)

/-- Definitional equation for `gradEstimateLinearISSDeriv`. -/
theorem gradEstimateLinearISSDeriv_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (θtilde gamma gHat e t : ℝ) : gradEstimateLinearISSDeriv m d c θtilde gamma gHat e t =
      -(d.amp ^ 2 / 2) * (1 - Real.cos (2 * d.omega * t)) * m.hStar * c.gain * gamma * gHat -
        (d.amp ^ 2 / 2) * (1 - Real.cos (2 * d.omega * t)) * m.hStar * c.gain * e -
        (3 * d.amp ^ 3 * d.omega * m.hStar / 8) * Real.cos (3 * d.omega * t) +
        d.amp ^ 2 * d.omega * m.hStar * Real.sin (2 * d.omega * t) * θtilde +
        (d.amp * d.omega * m.qStar + 3 * d.amp ^ 3 * d.omega * m.hStar / 8) *
          Real.cos (d.omega * t) := rfl

/-- Printed ISS differential right-hand side for `dĜ/dt` in `arXiv:2502.00930v1`, carrying `a^2`
instead of `a^3` on the `cos(ω * t)` and `cos(3 * ω * t)` terms. -/
noncomputable def paperPrintedGradISSDeriv (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (θtilde gamma gHat e t : ℝ) : ℝ :=
  -(d.amp ^ 2 / 2) * (1 - Real.cos (2 * d.omega * t)) * m.hStar * c.gain * gamma * gHat -
    (d.amp ^ 2 / 2) * (1 - Real.cos (2 * d.omega * t)) * m.hStar * c.gain * e -
    (3 * d.amp ^ 2 * d.omega * m.hStar / 8) * Real.cos (3 * d.omega * t) +
    d.amp ^ 2 * d.omega * m.hStar * Real.sin (2 * d.omega * t) * θtilde +
    (d.amp * d.omega * m.qStar + 3 * d.amp ^ 2 * d.omega * m.hStar / 8) * Real.cos (d.omega * t)

/-- Definitional equation for `paperPrintedGradISSDeriv`. -/
theorem paperPrintedGradISSDeriv_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (θtilde gamma gHat e t : ℝ) : paperPrintedGradISSDeriv m d c θtilde gamma gHat e t =
      -(d.amp ^ 2 / 2) * (1 - Real.cos (2 * d.omega * t)) * m.hStar * c.gain * gamma * gHat -
        (d.amp ^ 2 / 2) * (1 - Real.cos (2 * d.omega * t)) * m.hStar * c.gain * e -
        (3 * d.amp ^ 2 * d.omega * m.hStar / 8) * Real.cos (3 * d.omega * t) +
        d.amp ^ 2 * d.omega * m.hStar * Real.sin (2 * d.omega * t) * θtilde +
        (d.amp * d.omega * m.qStar + 3 * d.amp ^ 2 * d.omega * m.hStar / 8) *
          Real.cos (d.omega * t) := rfl

/-- Exact ISS differential right-hand side for `gradEstimate` under `u = -K * Γ * Ĝ - K * e`. -/
noncomputable def gradEstimateISSDeriv (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (θtilde gamma gHat e t : ℝ) : ℝ :=
  gradEstimateLinearISSDeriv m d c θtilde gamma gHat e t +
    (d.amp * d.omega * m.hStar / 2) * Real.cos (d.omega * t) * θtilde ^ 2 -
    d.amp * m.hStar * Real.sin (d.omega * t) * θtilde * (c.gain * gamma * gHat + c.gain * e)

/-- Definitional equation for `gradEstimateISSDeriv`. -/
theorem gradEstimateISSDeriv_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (θtilde gamma gHat e t : ℝ) : gradEstimateISSDeriv m d c θtilde gamma gHat e t =
      gradEstimateLinearISSDeriv m d c θtilde gamma gHat e t +
        (d.amp * d.omega * m.hStar / 2) * Real.cos (d.omega * t) * θtilde ^ 2 -
        d.amp * m.hStar * Real.sin (d.omega * t) * θtilde * (c.gain * gamma * gHat + c.gain * e) :=
  rfl

/-- Exact ISS differential right-hand side for `θtilde'(t) = -K * Γ(t) * Ĝ_lin(t) - K * e(t)`. -/
noncomputable def thetaTildeLinearISSRHS (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (θtilde gamma e t : ℝ) : ℝ :=
  -(d.amp ^ 2 / 2) * (1 - Real.cos (2 * d.omega * t)) * c.gain * gamma * m.hStar * θtilde -
    c.gain * e +
    (-(d.amp * m.qStar + 3 * d.amp ^ 3 * m.hStar / 8) * Real.sin (d.omega * t) +
      (d.amp ^ 3 * m.hStar / 8) * Real.sin (3 * d.omega * t)) * c.gain * gamma

/-- Definitional equation for `thetaTildeLinearISSRHS`. -/
theorem thetaTildeLinearISSRHS_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (θtilde gamma e t : ℝ) : thetaTildeLinearISSRHS m d c θtilde gamma e t =
      -(d.amp ^ 2 / 2) * (1 - Real.cos (2 * d.omega * t)) * c.gain * gamma * m.hStar * θtilde -
        c.gain * e +
        (-(d.amp * m.qStar + 3 * d.amp ^ 3 * m.hStar / 8) * Real.sin (d.omega * t) +
          (d.amp ^ 3 * m.hStar / 8) * Real.sin (3 * d.omega * t)) * c.gain * gamma := rfl

private lemma gradEstimateLinearDeriv_iss_eq (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (θtilde gamma gHat e t : ℝ) :
    gradEstimateLinearDeriv m d θtilde (-c.gain * gamma * gHat - c.gain * e) t =
      gradEstimateLinearISSDeriv m d c θtilde gamma gHat e t := by
  rw [gradEstimateLinearDeriv_eq, gradEstimateLinearISSDeriv_def]; ring

/-- Exact ISS differential identity for `gradEstimateLinear` along any trajectory driven by
`zohControl c.gain ts gamma gHat`. -/
theorem hasDerivWithinAt_gradEstimateLinear_iss (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (ts : ℕ → ℝ) {θhat gamma gHat : ℝ → ℝ} {t : ℝ} {S : Set ℝ}
    (hθ : HasDerivWithinAt θhat (zohControl c.gain ts gamma gHat t) S t) :
    HasDerivWithinAt (fun s ↦ gradEstimateLinear m d (θhat s - m.thetaStar) s)
      (gradEstimateLinearISSDeriv m d c (θhat t - m.thetaStar) (gamma t) (gHat t)
        (samplingError ts gamma gHat t) t) S t := by
  have hθtilde : HasDerivWithinAt (fun s ↦ θhat s - m.thetaStar)
      (-c.gain * gamma t * gHat t - c.gain * samplingError ts gamma gHat t) S t := by
    simpa only [zohControl_eq_continuous_add_error] using hθ.sub_const m.thetaStar
  simpa only [gradEstimateLinearDeriv_iss_eq] using hasDerivWithinAt_gradEstimateLinear m d hθtilde

/-- Algebraic expansion `-K * Γ * gradEstimateLinear m d θtilde t - K * e =
thetaTildeLinearISSRHS m d c θtilde Γ e t`. -/
theorem neg_gain_mul_gradEstimateLinear_sub_eq (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (θtilde gamma e t : ℝ) :
    -c.gain * gamma * gradEstimateLinear m d θtilde t - c.gain * e =
      thetaTildeLinearISSRHS m d c θtilde gamma e t := by
  rw [gradEstimateLinear_eq, thetaTildeLinearISSRHS_def]; ring

/-- Algebraic expansion of `-K * Γ * gradEstimate - K * e` into `thetaTildeLinearISSRHS` plus
the quadratic residual `-(a * H^* / 2) * sin(ω * t) * K * Γ * θtilde^2`. -/
theorem neg_gain_mul_gradEstimate_sub_eq (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (θtilde gamma e t : ℝ) :
    -c.gain * gamma * gradEstimate d (plantOutput m (inputFromError m d θtilde t)) t -
        c.gain * e =
      thetaTildeLinearISSRHS m d c θtilde gamma e t -
        (d.amp * m.hStar / 2) * Real.sin (d.omega * t) * c.gain * gamma * θtilde ^ 2 := by
  have hlin := neg_gain_mul_gradEstimateLinear_sub_eq m d c θtilde gamma e t
  have hsub := gradEstimate_sub_gradEstimateLinear m d θtilde t
  linear_combination hlin - c.gain * gamma * hsub

/-- Exact ISS differential identity for `θtilde(t) = θhat(t) - θ^*` when driven by
`gradEstimateLinear`. -/
theorem hasDerivWithinAt_thetaTilde_linear_iss (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (ts : ℕ → ℝ) {θhat gamma : ℝ → ℝ} {t : ℝ} {S : Set ℝ}
    (hθ : HasDerivWithinAt θhat (zohControl c.gain ts gamma
      (fun s ↦ gradEstimateLinear m d (θhat s - m.thetaStar) s) t) S t) :
    HasDerivWithinAt (fun s ↦ θhat s - m.thetaStar)
      (thetaTildeLinearISSRHS m d c (θhat t - m.thetaStar) (gamma t)
        (samplingError ts gamma (fun s ↦ gradEstimateLinear m d (θhat s - m.thetaStar) s) t) t)
      S t := by
  simpa only [zohControl_eq_continuous_add_error, neg_gain_mul_gradEstimateLinear_sub_eq] using
    hθ.sub_const m.thetaStar

section ClosedLoopISS

variable {m : ExtremumMap} {d : DitherSignal} {c : NewtonController}
  {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ}

/-- Exact ISS differential identity for `gradEstimateLinear` along any closed-loop `SET-NewtonES`
trajectory. -/
theorem IsClosedLoopSETNewtonESSol.hasDerivWithinAt_gradEstimateLinear_iss
    (h : IsClosedLoopSETNewtonESSol m d c θhat gamma ts) {t : ℝ} (ht : 0 ≤ t) :
    let gHat := fun s ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat s - m.thetaStar) s)) s
    HasDerivWithinAt (fun s ↦ gradEstimateLinear m d (θhat s - m.thetaStar) s)
      (gradEstimateLinearISSDeriv m d c (θhat t - m.thetaStar) (gamma t) (gHat t)
        (samplingError ts gamma gHat t) t) (Ici t) t :=
  Papers.arxiv_2502_00930.hasDerivWithinAt_gradEstimateLinear_iss m d c ts (h.2.1 t ht)

/-- Exact ISS differential identity for the un-truncated gradient estimate `gradEstimate` along
any closed-loop `SET-NewtonES` trajectory. -/
theorem IsClosedLoopSETNewtonESSol.hasDerivWithinAt_gradEstimate_iss
    (h : IsClosedLoopSETNewtonESSol m d c θhat gamma ts) {t : ℝ} (ht : 0 ≤ t) :
    let gHat := fun s ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat s - m.thetaStar) s)) s
    HasDerivWithinAt gHat (gradEstimateISSDeriv m d c (θhat t - m.thetaStar) (gamma t) (gHat t)
      (samplingError ts gamma gHat t) t) (Ici t) t := by
  dsimp only
  refine (hasDerivWithinAt_gradEstimate m d
    ((h.hasDerivWithinAt_thetaHat_iss ht).sub_const m.thetaStar)).congr_deriv ?_
  rw [gradEstimateISSDeriv_def, gradEstimateLinearDeriv_iss_eq]; ring

/-- Exact ISS differential identity for `θtilde(t) = θhat(t) - θ^*` along any closed-loop
`SET-NewtonES` trajectory. -/
theorem IsClosedLoopSETNewtonESSol.hasDerivWithinAt_thetaTilde_iss
    (h : IsClosedLoopSETNewtonESSol m d c θhat gamma ts) {t : ℝ} (ht : 0 ≤ t) :
    let θtilde := fun s ↦ θhat s - m.thetaStar
    let gHat := fun s ↦ gradEstimate d (plantOutput m (inputFromError m d (θtilde s) s)) s
    HasDerivWithinAt θtilde (thetaTildeLinearISSRHS m d c (θtilde t) (gamma t)
      (samplingError ts gamma gHat t) t - (d.amp * m.hStar / 2) * Real.sin (d.omega * t) *
        c.gain * gamma t * θtilde t ^ 2) (Ici t) t := by
  dsimp only
  simpa only [neg_gain_mul_gradEstimate_sub_eq] using
    (h.hasDerivWithinAt_thetaHat_iss ht).sub_const m.thetaStar

end ClosedLoopISS

/-! ### 4. Averaged Event-Triggered Schedule and Control Law -/

/-- Averaged static event-triggered schedule and piecewise-constant control predicate on rescaled
time `tBar`: `tBar` satisfies `IsStaticEventTriggeredSchedule` for `gHatAv` and
`epochError tBar gammaAv gHatAv`, and `uAv t = -K * Γ_av(tBar_k) * Ĝ_av(tBar_k)` on each active
interval `[tBar_k, tBar_{k+1})`. -/
def IsAveragedSETNewtonESSchedule (c : NewtonController) (gammaAv gHatAv uAv : ℝ → ℝ)
    (tBar : ℕ → ℝ) : Prop :=
  IsStaticEventTriggeredSchedule c.sigma c.beta gHatAv (epochError tBar gammaAv gHatAv) tBar ∧
    ∀ k : ℕ, ∀ t ∈ Ico (tBar k) (tBar (k + 1)), uAv t = -c.gain * gammaAv (tBar k) * gHatAv (tBar k)

/-- Characterization of `IsAveragedSETNewtonESSchedule`. -/
@[simp, grind =]
theorem isAveragedSETNewtonESSchedule_iff {c : NewtonController} {gammaAv gHatAv uAv : ℝ → ℝ}
    {tBar : ℕ → ℝ} : IsAveragedSETNewtonESSchedule c gammaAv gHatAv uAv tBar ↔
      IsStaticEventTriggeredSchedule c.sigma c.beta gHatAv (epochError tBar gammaAv gHatAv) tBar ∧
        ∀ k : ℕ, ∀ t ∈ Ico (tBar k) (tBar (k + 1)),
          uAv t = -c.gain * gammaAv (tBar k) * gHatAv (tBar k) := Iff.rfl

section AveragedScheduleAPI

variable {c : NewtonController} {gammaAv gHatAv uAv : ℝ → ℝ} {tBar : ℕ → ℝ}

/-- An averaged `SET-NewtonES` schedule induces a `IsStaticEventTriggeredSchedule`. -/
theorem IsAveragedSETNewtonESSchedule.isStaticEventTriggeredSchedule
    (h : IsAveragedSETNewtonESSchedule c gammaAv gHatAv uAv tBar) :
    IsStaticEventTriggeredSchedule c.sigma c.beta gHatAv (epochError tBar gammaAv gHatAv) tBar :=
  h.1

/-- An averaged `SET-NewtonES` schedule is a `Dynamics.IsEventSchedule`. -/
theorem IsAveragedSETNewtonESSchedule.isEventSchedule
    (h : IsAveragedSETNewtonESSchedule c gammaAv gHatAv uAv tBar) : Dynamics.IsEventSchedule tBar :=
  h.1.isEventSchedule

/-- On `[tBar k, tBar (k + 1))`, `uAv` agrees with `zohControl c.gain tBar gammaAv gHatAv`. -/
theorem IsAveragedSETNewtonESSchedule.uAv_eq_zohControl_of_mem_Ico
    (h : IsAveragedSETNewtonESSchedule c gammaAv gHatAv uAv tBar) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico (tBar k) (tBar (k + 1))) : uAv t = zohControl c.gain tBar gammaAv gHatAv t :=
  (h.2 k t ht).trans (zohControl_eq_of_mem_Ico h.isEventSchedule.monotone gammaAv gHatAv ht).symm

/-- On `[tBar k, tBar (k + 1))`, `uAv t = -K * Γ_av(t) * Ĝ_av(t) - K * e_av(t)`. -/
theorem IsAveragedSETNewtonESSchedule.uAv_eq_continuous_add_error
    (h : IsAveragedSETNewtonESSchedule c gammaAv gHatAv uAv tBar) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico (tBar k) (tBar (k + 1))) :
    uAv t = -c.gain * gammaAv t * gHatAv t - c.gain * samplingError tBar gammaAv gHatAv t :=
  (h.uAv_eq_zohControl_of_mem_Ico ht).trans (zohControl_eq_continuous_add_error _ _ _ _ _)

/-- For an unbounded strictly increasing averaged schedule, `|e_av(t)| ≤ (σ / β) * |Ĝ_av(t)|`
for all `t ≥ 0`. -/
theorem IsAveragedSETNewtonESSchedule.abs_error_le_of_nonneg
    (h : IsAveragedSETNewtonESSchedule c gammaAv gHatAv uAv tBar) (hstrict : StrictMono tBar)
    (htop : Tendsto tBar atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    |samplingError tBar gammaAv gHatAv t| ≤ (c.sigma / c.beta) * |gHatAv t| :=
  h.1.abs_error_le_of_nonneg hstrict htop c.beta_pos ht

end AveragedScheduleAPI

/-- Equivalence between `IsAveragedSETNewtonESSchedule` with `uAv = zohControl c.gain tBar ...`
and `IsStaticEventTriggeredSchedule`. -/
theorem isAveragedSETNewtonESSchedule_zohControl_iff (c : NewtonController)
    (gammaAv gHatAv : ℝ → ℝ) (tBar : ℕ → ℝ) :
    IsAveragedSETNewtonESSchedule c gammaAv gHatAv (zohControl c.gain tBar gammaAv gHatAv) tBar ↔
      IsStaticEventTriggeredSchedule c.sigma c.beta gHatAv (epochError tBar gammaAv gHatAv) tBar :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ ht ↦ zohControl_eq_of_mem_Ico h.monotone gammaAv gHatAv ht⟩⟩

/-- Erratum witness for the printed `> 0` empty-violation condition in the averaged trigger:
when `gHatAv` and `eAv k` are continuous with `eAv k (tBar k) = 0` and `gHatAv (tBar k) ≠ 0`,
`{t > tBar k | 0 < Ξ(Ĝ_av(t), e_av(t))}` is nonempty with infimum `tBar k`, whereas the
first-crossing set `{t > tBar k | Ξ(Ĝ_av(t), e_av(t)) < 0}` is separated from `tBar k`. -/
theorem averageTrigger_pos_set_nonempty_of_ne_zero (c : NewtonController)
    {gHatAv : ℝ → ℝ} {eAv : ℕ → ℝ → ℝ} {tBar : ℕ → ℝ} {k : ℕ}
    (hgCont : Continuous gHatAv) (heCont : Continuous (eAv k))
    (he0 : eAv k (tBar k) = 0) (hg0 : gHatAv (tBar k) ≠ 0) :
    let S_pos := {t : ℝ | tBar k < t ∧ 0 < triggerFunction c.sigma c.beta (gHatAv t) (eAv k t)}
    let S_neg := {t : ℝ | tBar k < t ∧ triggerFunction c.sigma c.beta (gHatAv t) (eAv k t) < 0}
    S_pos.Nonempty ∧ sInf S_pos = tBar k ∧
      ∃ δ > 0, ∀ t ∈ Ioo (tBar k) (tBar k + δ), t ∉ S_neg := by
  dsimp only
  let φ : ℝ → ℝ := fun t ↦ triggerFunction c.sigma c.beta (gHatAv t) (eAv k t)
  have hφCont : Continuous φ :=
    (continuous_const.mul hgCont.abs).sub (continuous_const.mul heCont.abs)
  have hφ0 : 0 < φ (tBar k) := by
    simp only [φ, triggerFunction_apply, he0, abs_zero, mul_zero, sub_zero]
    exact mul_pos c.sigma_pos (abs_pos.mpr hg0)
  obtain ⟨δ, hδ, hBall⟩ :=
    Metric.continuousAt_iff.mp hφCont.continuousAt (φ (tBar k) / 2) (half_pos hφ0)
  have hpos : ∀ t ∈ Ioo (tBar k) (tBar k + δ), 0 < φ t := fun t ht ↦ by
    have hφdist := hBall (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2])
    rw [Real.dist_eq] at hφdist; linarith [(abs_lt.mp hφdist).1]
  have hne : {t : ℝ | tBar k < t ∧ 0 < φ t}.Nonempty :=
    ⟨tBar k + δ / 2, by linarith, hpos (tBar k + δ / 2) ⟨by linarith, by linarith⟩⟩
  have hBdd : BddBelow {t : ℝ | tBar k < t ∧ 0 < φ t} :=
    ⟨tBar k, fun _ ht ↦ (Set.mem_ofPred_eq.mp ht).1.le⟩
  refine ⟨hne, le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf hne fun _ ht ↦ (Set.mem_ofPred_eq.mp ht).1.le),
    δ, hδ, fun t ht hmem ↦ (not_lt_of_gt (hpos t ht)) hmem.2⟩
  let r := min (δ / 2) ε
  have hr_pos : 0 < r := lt_min (half_pos hδ) hε
  exact (csInf_le hBdd
    ⟨by linarith, hpos (tBar k + r) ⟨by linarith, by linarith [min_le_left (δ / 2) ε]⟩⟩).trans
    (by linarith [min_le_right (δ / 2) ε])

/-! ### 5. Nontrivial Dwell-Time and Closed-Loop Witnesses -/

/-- Uniform inter-event dwell time `τ* = c⁻¹ * log(1 + σ / β)` for `Ĝ(t) = exp(-c * t)` and
`Γ ≡ 1`. -/
noncomputable def expDecayDwellTime (cRate sigma beta : ℝ) : ℝ :=
  cRate⁻¹ * Real.log (1 + sigma / beta)

/-- Definitional equation for `expDecayDwellTime`. -/
theorem expDecayDwellTime_def (cRate sigma beta : ℝ) :
    expDecayDwellTime cRate sigma beta = cRate⁻¹ * Real.log (1 + sigma / beta) := rfl

/-- Uniformly spaced event schedule `t_k = k * τ*` generated by `Ĝ(t) = exp(-c * t)` and
`Γ ≡ 1`. -/
noncomputable def expDecaySchedule (cRate sigma beta : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * expDecayDwellTime cRate sigma beta

/-- Definitional equation for `expDecaySchedule`. -/
theorem expDecaySchedule_def (cRate sigma beta : ℝ) (k : ℕ) :
    expDecaySchedule cRate sigma beta k = (k : ℝ) * expDecayDwellTime cRate sigma beta := rfl

/-- Initial event instant `expDecaySchedule cRate sigma beta 0 = 0`. -/
@[simp, grind =]
theorem expDecaySchedule_zero (cRate sigma beta : ℝ) :
    expDecaySchedule cRate sigma beta 0 = 0 := by simp [expDecaySchedule_def]

/-- Recurrence `t_{k+1} = t_k + τ*` for `expDecaySchedule`. -/
theorem expDecaySchedule_succ (cRate sigma beta : ℝ) (k : ℕ) :
    expDecaySchedule cRate sigma beta (k + 1) =
      expDecaySchedule cRate sigma beta k + expDecayDwellTime cRate sigma beta := by
  simp only [expDecaySchedule_def, Nat.cast_add, Nat.cast_one]; ring

/-- Constant-sign exponentially decaying gradient signal `Ĝ(t) = exp(-c * t)`. -/
noncomputable def expDecayGrad (cRate t : ℝ) : ℝ := Real.exp (-cRate * t)

/-- Definitional equation for `expDecayGrad`. -/
theorem expDecayGrad_def (cRate : ℝ) : expDecayGrad cRate = fun t ↦ Real.exp (-cRate * t) := rfl

/-- Pointwise evaluation formula for `expDecayGrad`. -/
@[simp, grind =]
theorem expDecayGrad_apply (cRate t : ℝ) : expDecayGrad cRate t = Real.exp (-cRate * t) := rfl

section ExpDecayWitness

variable {cRate sigma beta : ℝ}

/-- Positivity of `expDecayDwellTime cRate sigma beta` for `0 < cRate`, `0 < σ`, `0 < β`. -/
theorem expDecayDwellTime_pos (hc : 0 < cRate) (hσ : 0 < sigma) (hβ : 0 < beta) :
    0 < expDecayDwellTime cRate sigma beta :=
  mul_pos (inv_pos.mpr hc) (Real.log_pos (lt_add_of_pos_right 1 (div_pos hσ hβ)))

/-- `expDecaySchedule` is strictly increasing for `0 < cRate`, `0 < σ`, `0 < β`. -/
theorem strictMono_expDecaySchedule (hc : 0 < cRate) (hσ : 0 < sigma) (hβ : 0 < beta) :
    StrictMono (expDecaySchedule cRate sigma beta) := strictMono_nat_of_lt_succ fun k ↦ by
  rw [expDecaySchedule_succ]; exact lt_add_of_pos_right _ (expDecayDwellTime_pos hc hσ hβ)

/-- `expDecaySchedule` satisfies `Dynamics.HasDwellTime` with dwell time `expDecayDwellTime`. -/
theorem hasDwellTime_expDecaySchedule (hc : 0 < cRate) (hσ : 0 < sigma) (hβ : 0 < beta) :
    Dynamics.HasDwellTime (expDecaySchedule cRate sigma beta)
      (expDecayDwellTime cRate sigma beta) :=
  Dynamics.hasDwellTime_iff.mpr ⟨Dynamics.isEventSchedule_iff.mpr ⟨expDecaySchedule_zero _ _ _,
    (strictMono_expDecaySchedule hc hσ hβ).monotone⟩, expDecayDwellTime_pos hc hσ hβ,
    fun k ↦ by rw [expDecaySchedule_succ, add_sub_cancel_left]⟩

/-- `expDecaySchedule` diverges to `+∞` as `k → ∞`. -/
theorem tendsto_expDecaySchedule_atTop (hc : 0 < cRate) (hσ : 0 < sigma) (hβ : 0 < beta) :
    Tendsto (expDecaySchedule cRate sigma beta) atTop atTop :=
  (hasDwellTime_expDecaySchedule hc hσ hβ).tendsto_atTop

/-- `expDecaySchedule` is not Zeno (`¬ Dynamics.IsZenoSchedule`). -/
theorem not_isZenoSchedule_expDecaySchedule (hc : 0 < cRate) (hσ : 0 < sigma) (hβ : 0 < beta) :
    ¬ Dynamics.IsZenoSchedule (expDecaySchedule cRate sigma beta) :=
  (hasDwellTime_expDecaySchedule hc hσ hβ).not_isZenoSchedule

private lemma exp_neg_mul_expDecaySchedule_succ (hc : 0 < cRate) (hσ : 0 < sigma) (hβ : 0 < beta)
    (k : ℕ) : Real.exp (-cRate * expDecaySchedule cRate sigma beta (k + 1)) =
      (beta / (sigma + beta)) * Real.exp (-cRate * expDecaySchedule cRate sigma beta k) := by
  have h1 : 0 < 1 + sigma / beta := by positivity
  have h2 : 0 < sigma + beta := by positivity
  rw [expDecaySchedule_succ, mul_add, Real.exp_add, mul_comm, expDecayDwellTime_def, show -cRate *
    (cRate⁻¹ * Real.log (1 + sigma / beta)) = -Real.log (1 + sigma / beta) by field_simp [hc.ne'],
    Real.exp_neg, Real.exp_log h1]
  field_simp [hβ.ne', h2.ne']; ring

private lemma triggerFunction_expDecay_eq (hc : 0 < cRate) (hσ : 0 < sigma) (hβ : 0 < beta)
    (k : ℕ) {t : ℝ} (ht : expDecaySchedule cRate sigma beta k ≤ t) :
    triggerFunction sigma beta (expDecayGrad cRate t) (epochError
      (expDecaySchedule cRate sigma beta) (fun _ ↦ 1) (expDecayGrad cRate) k t) = (sigma + beta) *
        (Real.exp (-cRate * t) -
          Real.exp (-cRate * expDecaySchedule cRate sigma beta (k + 1))) := by
  have h2 : 0 < sigma + beta := by positivity
  simp only [triggerFunction_apply, epochError_apply, expDecayGrad_apply, one_mul]
  rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
    (by nlinarith))), exp_neg_mul_expDecaySchedule_succ hc hσ hβ k]
  field_simp [h2.ne']; ring

/-- Nontrivial witness instantiating `IsStaticEventTriggeredSchedule`: for any `cRate > 0`,
`σ > 0`, and `β > 0`, `Ĝ(t) = exp(-cRate * t)` with `Γ ≡ 1` generates the strictly increasing,
unbounded, uniform-dwell-time schedule `expDecaySchedule cRate sigma beta`. -/
theorem isStaticEventTriggeredSchedule_expDecay (hc : 0 < cRate) (hσ : 0 < sigma) (hβ : 0 < beta) :
    IsStaticEventTriggeredSchedule sigma beta (expDecayGrad cRate)
      (epochError (expDecaySchedule cRate sigma beta) (fun _ ↦ 1) (expDecayGrad cRate))
      (expDecaySchedule cRate sigma beta) := by
  let ts := expDecaySchedule cRate sigma beta
  have hstrict := strictMono_expDecaySchedule hc hσ hβ
  have hSet : ∀ k : ℕ, {t : ℝ | ts k < t ∧ triggerFunction sigma beta (expDecayGrad cRate t)
      (epochError ts (fun _ ↦ 1) (expDecayGrad cRate) k t) < 0} = Ioi (ts (k + 1)) := fun k ↦ by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    refine ⟨fun ⟨htk, hneg⟩ ↦ ?_, fun htk1 ↦ ⟨(hstrict (Nat.lt_succ_self k)).trans htk1, ?_⟩⟩
    · rw [triggerFunction_expDecay_eq hc hσ hβ k htk.le] at hneg
      nlinarith [Real.exp_lt_exp.mp (by nlinarith : Real.exp (-cRate * t) < _)]
    · rw [triggerFunction_expDecay_eq hc hσ hβ k ((hstrict (Nat.lt_succ_self k)).trans htk1).le]
      nlinarith [Real.exp_lt_exp.mpr (show -cRate * t < -cRate * ts (k + 1) by nlinarith)]
  refine isStaticEventTriggeredSchedule_iff.mpr ⟨expDecaySchedule_zero cRate sigma beta,
    hstrict.monotone, fun k ↦ ⟨fun hempty ↦ False.elim (Set.nonempty_Ioi.ne_empty
      (hSet k ▸ hempty)), fun _ ↦ ⟨hstrict (Nat.lt_succ_self k), by rw [hSet k, csInf_Ioi]⟩⟩,
    fun k t ht ↦ ?_⟩
  rw [triggerFunction_expDecay_eq hc hσ hβ k ht.1]
  nlinarith [Real.exp_le_exp.mpr (show -cRate * ts (k + 1) ≤ -cRate * t by nlinarith [ht.2])]

end ExpDecayWitness

/-- Instantiation of `IsAveragedSETNewtonESSchedule` on `expDecayGrad cRate` and
`expDecaySchedule cRate c.sigma c.beta` for any `c : NewtonController` and `cRate > 0`. -/
theorem isAveragedSETNewtonESSchedule_expDecay (c : NewtonController) {cRate : ℝ} (hc : 0 < cRate) :
    IsAveragedSETNewtonESSchedule c (fun _ ↦ 1) (expDecayGrad cRate)
      (zohControl c.gain (expDecaySchedule cRate c.sigma c.beta) (fun _ ↦ 1) (expDecayGrad cRate))
      (expDecaySchedule cRate c.sigma c.beta) := (isAveragedSETNewtonESSchedule_zohControl_iff c _
        _ _).mpr (isStaticEventTriggeredSchedule_expDecay hc c.sigma_pos c.beta_pos)

/-- Concrete benchmark witness instantiating `IsStaticEventTriggeredSchedule`,
`Dynamics.HasDwellTime`, `¬ Dynamics.IsZenoSchedule`, and `IsAveragedSETNewtonESSchedule` on
`benchmarkNewtonController` (`σ = 0.9`, `β = 1`, `K = 18`) with `Ĝ(t) = exp(-t)` and `Γ ≡ 1`,
exhibiting uniform dwell time `τ* = log(19 / 10) > 0`. -/
theorem benchmarkExpDecaySchedule_witness :
    let c := benchmarkNewtonController; let ts := expDecaySchedule 1 c.sigma c.beta
    expDecayDwellTime 1 c.sigma c.beta = Real.log (19 / 10) ∧ 0 < expDecayDwellTime 1 c.sigma
      c.beta ∧ StrictMono ts ∧ Dynamics.HasDwellTime ts (expDecayDwellTime 1 c.sigma c.beta) ∧
      Tendsto ts atTop atTop ∧ ¬ Dynamics.IsZenoSchedule ts ∧
      IsStaticEventTriggeredSchedule c.sigma c.beta (expDecayGrad 1)
        (epochError ts (fun _ ↦ 1) (expDecayGrad 1)) ts ∧
      IsAveragedSETNewtonESSchedule c (fun _ ↦ 1) (expDecayGrad 1)
        (zohControl c.gain ts (fun _ ↦ 1) (expDecayGrad 1)) ts := by
  dsimp only; have hsp := benchmarkNewtonController.sigma_pos
  have hbp := benchmarkNewtonController.beta_pos
  have hdwell := hasDwellTime_expDecaySchedule zero_lt_one hsp hbp
  refine ⟨by change (1 : ℝ)⁻¹ * Real.log (1 + (9 / 10 : ℝ) / 1) = _; norm_num,
    expDecayDwellTime_pos zero_lt_one hsp hbp, strictMono_expDecaySchedule zero_lt_one hsp hbp,
    hdwell, hdwell.tendsto_atTop, hdwell.not_isZenoSchedule,
    isStaticEventTriggeredSchedule_expDecay zero_lt_one hsp hbp,
    isAveragedSETNewtonESSchedule_expDecay benchmarkNewtonController zero_lt_one⟩

/-- Equilibrium trajectory witness instantiating `IsClosedLoopSETNewtonESSol` on the benchmark
plant, dither, and controller parameters (`θhat ≡ θ^*`, `Γ ≡ 0`, `ts ≡ 0`). -/
theorem equilibriumClosedLoopSETNewtonESSol_witness :
    IsClosedLoopSETNewtonESSol benchmarkExtremumMap benchmarkDitherSignal benchmarkNewtonController
      (fun _ ↦ benchmarkExtremumMap.thetaStar) (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine isClosedLoopSETNewtonESSol_iff.mpr ⟨continuousOn_const, fun t _ ↦ ?_, fun t _ ↦ ?_,
    isStaticEventTriggeredSchedule_iff.mpr ⟨rfl, monotone_const, fun _ ↦ ⟨fun _ ↦ rfl,
      fun ⟨_, _, hneg⟩ ↦ ?_⟩, fun _ _ ht ↦ absurd ht.2 (not_lt_of_ge ht.1)⟩⟩
  · simpa [zohControl_apply] using hasDerivWithinAt_const t (Ici t) benchmarkExtremumMap.thetaStar
  · simpa [riccatiFilterRHS_eq] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  · simp only [triggerFunction_apply, epochError_apply, zero_mul, sub_self, abs_zero, mul_zero,
      sub_zero] at hneg
    exact absurd hneg (not_lt_of_ge (mul_nonneg benchmarkNewtonController.sigma_pos.le
      (abs_nonneg _)))

/-! ### 6. Practical Static Trigger Deadband and Unconditional Zeno Exclusion -/

/-- Practical static event-triggering mapping `Ξ_ν(Ĝ, e) = σ * |Ĝ| + ν - β * |e|` with scalar
deadband `ν ≥ 0` repairing Zeno accumulation at carrier zeros `Ĝ(t) = 0`. -/
def practicalTriggerFunction (sigma beta nu gHat e : ℝ) : ℝ := sigma * |gHat| + nu - beta * |e|

/-- Definitional equation for `practicalTriggerFunction`. -/
theorem practicalTriggerFunction_def (sigma beta nu : ℝ) :
    practicalTriggerFunction sigma beta nu = fun gHat e ↦ sigma * |gHat| + nu - beta * |e| := rfl

/-- Pointwise evaluation formula for `practicalTriggerFunction`. -/
@[simp, grind =]
theorem practicalTriggerFunction_apply (sigma beta nu gHat e : ℝ) :
    practicalTriggerFunction sigma beta nu gHat e = sigma * |gHat| + nu - beta * |e| := rfl

/-- At zero deadband `ν = 0`, `practicalTriggerFunction` reduces to `triggerFunction`. -/
theorem practicalTriggerFunction_zero_nu (sigma beta gHat e : ℝ) :
    practicalTriggerFunction sigma beta 0 gHat e = triggerFunction sigma beta gHat e := by
  simp [practicalTriggerFunction_apply, triggerFunction_apply]

/-- At zero error `e = 0`, `Ξ_ν(Ĝ, 0) = σ * |Ĝ| + ν`. -/
theorem practicalTriggerFunction_zero_right (sigma beta nu gHat : ℝ) :
    practicalTriggerFunction sigma beta nu gHat 0 = sigma * |gHat| + nu := by
  simp [practicalTriggerFunction_apply]

/-- Whenever `0 ≤ Ξ_ν(Ĝ, e)` and `0 < β`, `|e| ≤ (σ / β) * |Ĝ| + ν / β`. -/
theorem abs_error_le_of_practicalTrigger_nonneg {sigma beta nu gHat e : ℝ}
    (h : 0 ≤ practicalTriggerFunction sigma beta nu gHat e) (hβ : 0 < beta) :
    |e| ≤ (sigma / beta) * |gHat| + nu / beta := by
  rw [practicalTriggerFunction_apply] at h
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hβ]
  linarith

/-- Practical static event-triggered schedule predicate with scalar deadband `ν`: `ts 0 = 0`, `ts`
is monotone, at each step `k` either `{t : ℝ | ts k < t ∧ Ξ_ν(Ĝ(t), e_k(t)) ≤ 0}` is empty
(`ts (k + 1) = ts k`) or nonempty (`ts k < ts (k + 1)` and `ts (k + 1) = sInf S_k`), and
`0 ≤ Ξ_ν(Ĝ(t), e_k(t))` holds on every active interval `[ts k, ts (k + 1))`. -/
def IsPracticalEventTriggeredSchedule (sigma beta nu : ℝ) (gHat : ℝ → ℝ)
    (e : ℕ → ℝ → ℝ) (ts : ℕ → ℝ) : Prop :=
  ts 0 = 0 ∧ Monotone ts ∧
  (∀ k : ℕ,
    let S := {t : ℝ | ts k < t ∧ practicalTriggerFunction sigma beta nu (gHat t) (e k t) ≤ 0}
    (S = ∅ → ts (k + 1) = ts k) ∧ (S.Nonempty → ts k < ts (k + 1) ∧ ts (k + 1) = sInf S)) ∧
  (∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
    0 ≤ practicalTriggerFunction sigma beta nu (gHat t) (e k t))

/-- Characterization of `IsPracticalEventTriggeredSchedule`. -/
@[simp, grind =]
theorem isPracticalEventTriggeredSchedule_iff {sigma beta nu : ℝ} {gHat : ℝ → ℝ} {e : ℕ → ℝ → ℝ}
    {ts : ℕ → ℝ} : IsPracticalEventTriggeredSchedule sigma beta nu gHat e ts ↔
      ts 0 = 0 ∧ Monotone ts ∧
      (∀ k : ℕ,
        let S := {t : ℝ | ts k < t ∧ practicalTriggerFunction sigma beta nu (gHat t) (e k t) ≤ 0}
        (S = ∅ → ts (k + 1) = ts k) ∧ (S.Nonempty → ts k < ts (k + 1) ∧ ts (k + 1) = sInf S)) ∧
      (∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
        0 ≤ practicalTriggerFunction sigma beta nu (gHat t) (e k t)) := Iff.rfl

section PracticalScheduleAPI

variable {sigma beta nu : ℝ} {gamma gHat : ℝ → ℝ} {e : ℕ → ℝ → ℝ} {ts : ℕ → ℝ}

/-- Initial event time `ts 0 = 0` of a practical event-triggered schedule. -/
theorem IsPracticalEventTriggeredSchedule.zero_eq
    (h : IsPracticalEventTriggeredSchedule sigma beta nu gHat e ts) : ts 0 = 0 := h.1

/-- Monotonicity of a practical event-triggered schedule. -/
theorem IsPracticalEventTriggeredSchedule.monotone
    (h : IsPracticalEventTriggeredSchedule sigma beta nu gHat e ts) : Monotone ts := h.2.1

/-- Every practical event-triggered schedule is a `Dynamics.IsEventSchedule`. -/
theorem IsPracticalEventTriggeredSchedule.isEventSchedule
    (h : IsPracticalEventTriggeredSchedule sigma beta nu gHat e ts) :
    Dynamics.IsEventSchedule ts := Dynamics.isEventSchedule_iff.mpr ⟨h.zero_eq, h.monotone⟩

/-- Terminal constant-tail step rule when the practical violation set is empty. -/
theorem IsPracticalEventTriggeredSchedule.step_of_empty
    (h : IsPracticalEventTriggeredSchedule sigma beta nu gHat e ts) {k : ℕ}
    (hempty :
      {t : ℝ | ts k < t ∧ practicalTriggerFunction sigma beta nu (gHat t) (e k t) ≤ 0} = ∅) :
    ts (k + 1) = ts k := (h.2.2.1 k).1 hempty

/-- First-crossing infimum step rule when the practical violation set is nonempty. -/
theorem IsPracticalEventTriggeredSchedule.step_of_nonempty
    (h : IsPracticalEventTriggeredSchedule sigma beta nu gHat e ts) {k : ℕ}
    (hne :
      {t : ℝ | ts k < t ∧ practicalTriggerFunction sigma beta nu (gHat t) (e k t) ≤ 0}.Nonempty) :
    ts k < ts (k + 1) ∧
      ts (k + 1) =
        sInf {t : ℝ | ts k < t ∧ practicalTriggerFunction sigma beta nu (gHat t) (e k t) ≤ 0} :=
  (h.2.2.1 k).2 hne

/-- Nonnegativity of `Ξ_ν(Ĝ(t), e_k(t))` on every active interval `[ts k, ts (k + 1))`. -/
theorem IsPracticalEventTriggeredSchedule.trigger_nonneg_on_Ico
    (h : IsPracticalEventTriggeredSchedule sigma beta nu gHat e ts) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ico (ts k) (ts (k + 1))) :
    0 ≤ practicalTriggerFunction sigma beta nu (gHat t) (e k t) := h.2.2.2 k t ht

/-- Once a practical event-triggered schedule driven by `epochError` repeats `ts (K + 1) = ts K`,
all subsequent event times equal `ts K`. -/
theorem IsPracticalEventTriggeredSchedule.terminal_of_step_eq
    (h : IsPracticalEventTriggeredSchedule sigma beta nu gHat (epochError ts gamma gHat) ts)
    {K : ℕ} (hstep : ts (K + 1) = ts K) : ∀ m ≥ K, ts m = ts K := by
  have hempty : ∀ j ≥ K, {t : ℝ | ts j < t ∧
      practicalTriggerFunction sigma beta nu (gHat t) (epochError ts gamma gHat j t) ≤ 0} = ∅ ∧
      ts (j + 1) = ts j := fun j hj ↦ Nat.le_induction
    ⟨by by_contra hne; linarith [(h.step_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne)).1],
      hstep⟩
    (fun j _ ih ↦
      have hS : {t : ℝ | ts (j + 1) < t ∧ practicalTriggerFunction sigma beta nu (gHat t)
          (epochError ts gamma gHat (j + 1) t) ≤ 0} = ∅ := by
        convert ih.1 using 2; ext t; simp [ih.2, epochError_apply]
      ⟨hS, h.step_of_empty hS⟩) j hj
  exact fun m hm ↦ Nat.le_induction rfl (fun m hm' ih ↦ (hempty m hm').2.trans ih) m hm

/-- **Unconditional Zeno exclusion for positive practical deadband `0 < ν`**: whenever `gamma` and
`gHat` are continuous on `[0, ∞)` with `0 ≤ σ` and `0 < ν`, any schedule satisfying
`IsPracticalEventTriggeredSchedule` either is strictly increasing and unbounded (`¬ IsZenoSchedule`,
`StrictMono ts`, `ts k → +∞`) or terminates after finitely many events (`∀ m ≥ K, ts m = ts K`). -/
theorem IsPracticalEventTriggeredSchedule.not_zeno_or_terminal
    (h : IsPracticalEventTriggeredSchedule sigma beta nu gHat (epochError ts gamma gHat) ts)
    (hσ : 0 ≤ sigma) (hν : 0 < nu)
    (hγ : ContinuousOn gamma (Ici 0)) (hg : ContinuousOn gHat (Ici 0)) :
    (¬ Dynamics.IsZenoSchedule ts ∧ StrictMono ts ∧ Tendsto ts atTop atTop) ∨
      ∃ K : ℕ, ∀ m ≥ K, ts m = ts K := by
  by_cases hex : ∃ K : ℕ, ts (K + 1) = ts K
  · obtain ⟨K, hK⟩ := hex
    exact Or.inr ⟨K, h.terminal_of_step_eq hK⟩
  · refine Or.inl ?_
    have hstrict : StrictMono ts := strictMono_nat_of_lt_succ fun k ↦
      lt_of_le_of_ne (h.monotone (Nat.le_succ k)) fun heq ↦ hex ⟨k, heq.symm⟩
    have hNZ : ¬ Dynamics.IsZenoSchedule ts := by
      intro hzeno
      let B := Dynamics.zenoTime ts
      have hB0 : 0 ≤ B := hzeno.zenoTime_nonneg
      have htend : Tendsto ts atTop (𝓝 B) := hzeno.tendsto_zenoTime
      have hex_t : ∀ k : ℕ, ∃ t' : ℝ,
          (ts k < t' ∧ practicalTriggerFunction sigma beta nu (gHat t')
            (epochError ts gamma gHat k t') ≤ 0) ∧
          ts (k + 1) ≤ t' ∧ t' ≤ ts (k + 1) + 1 / ((k : ℝ) + 1) := fun k ↦ by
        let S := {t : ℝ | ts k < t ∧
          practicalTriggerFunction sigma beta nu (gHat t) (epochError ts gamma gHat k t) ≤ 0}
        have hne : S.Nonempty := by
          by_contra hempty
          exact (hstrict (Nat.lt_succ_self k)).ne'
            (h.step_of_empty (Set.not_nonempty_iff_eq_empty.mp hempty))
        have hstep := (h.step_of_nonempty hne).2
        have hlt : sInf S < ts (k + 1) + 1 / ((k : ℝ) + 1) := by
          rw [← hstep]; exact lt_add_of_pos_right _ (by positivity)
        obtain ⟨t', ht'S, ht'lt⟩ := exists_lt_of_csInf_lt hne hlt
        exact ⟨t', ht'S, hstep ▸ csInf_le ⟨ts k, fun _ ht ↦ ht.1.le⟩ ht'S, ht'lt.le⟩
      choose τ' hτ'S hτ'lo hτ'hi using hex_t
      have hts_succ : Tendsto (fun k ↦ ts (k + 1)) atTop (𝓝 B) :=
        htend.comp (tendsto_add_atTop_nat 1)
      have hτ'_tend : Tendsto τ' atTop (𝓝 B) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le hts_succ
          (by simpa only [add_zero] using hts_succ.add tendsto_one_div_add_atTop_nhds_zero_nat)
          hτ'lo hτ'hi
      let p : ℝ → ℝ := fun t ↦ gamma t * gHat t
      have hp_cont : ContinuousWithinAt p (Ici 0) B := (hγ B hB0).mul (hg B hB0)
      have hp_ts : Tendsto (fun k ↦ p (ts k)) atTop (𝓝 (p B)) :=
        hp_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
          (Eventually.of_forall h.isEventSchedule.nonneg))
      have hp_τ' : Tendsto (fun k ↦ p (τ' k)) atTop (𝓝 (p B)) :=
        hp_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ'_tend
          (Eventually.of_forall fun k ↦ (h.isEventSchedule.nonneg (k + 1)).trans (hτ'lo k)))
      have herr_zero : Tendsto (fun k ↦ beta * |p (ts k) - p (τ' k)|) atTop (𝓝 0) := by
        simpa [sub_self] using ((hp_ts.sub hp_τ').abs).const_mul beta
      have hgt_nu : ∀ k : ℕ, nu ≤ beta * |p (ts k) - p (τ' k)| := fun k ↦ by
        have hneg := (hτ'S k).2
        rw [practicalTriggerFunction_apply, epochError_apply] at hneg
        have h_nn : 0 ≤ sigma * |gHat (τ' k)| := mul_nonneg hσ (abs_nonneg _)
        linarith
      linarith [ge_of_tendsto' herr_zero hgt_nu]
    exact ⟨hNZ, hstrict, h.isEventSchedule.tendsto_atTop_iff_not_isZenoSchedule.mpr hNZ⟩

/-- Bounded-horizon event finiteness under `0 < ν`: only finitely many active controller updates
`ts k < ts (k + 1)` occur on any interval `(-∞, B]`. -/
theorem IsPracticalEventTriggeredSchedule.finite_active_on_Iic
    (h : IsPracticalEventTriggeredSchedule sigma beta nu gHat (epochError ts gamma gHat) ts)
    (hσ : 0 ≤ sigma) (hν : 0 < nu)
    (hγ : ContinuousOn gamma (Ici 0)) (hg : ContinuousOn gHat (Ici 0)) (B : ℝ) :
    {k : ℕ | ts k < ts (k + 1) ∧ ts k ≤ B}.Finite := by
  rcases h.not_zeno_or_terminal hσ hν hγ hg with ⟨_, _, htop⟩ | ⟨K, hterm⟩
  · obtain ⟨N, hN⟩ := (tendsto_atTop.mp htop (B + 1)).exists
    refine (Finset.finite_toSet (Finset.range N)).subset fun k hk ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    linarith [hk.2, h.monotone (not_lt.mp hge), hN]
  · refine (Finset.finite_toSet (Finset.range K)).subset fun k hk ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hge' : K ≤ k := not_lt.mp hge
    linarith [hk.1, hterm k hge', hterm (k + 1) (Nat.le_succ_of_le hge')]

/-- Unconditional global sampling-error bound under `0 < ν`: for every `t ≥ 0`,
`|samplingError ts gamma gHat t| ≤ (σ / β) * |gHat t| + ν / β`. -/
theorem IsPracticalEventTriggeredSchedule.abs_samplingError_le
    (h : IsPracticalEventTriggeredSchedule sigma beta nu gHat (epochError ts gamma gHat) ts)
    (hσ : 0 ≤ sigma) (hβ : 0 < beta) (hν : 0 < nu)
    (hγ : ContinuousOn gamma (Ici 0)) (hg : ContinuousOn gHat (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    |samplingError ts gamma gHat t| ≤ (sigma / beta) * |gHat t| + nu / beta := by
  refine abs_error_le_of_practicalTrigger_nonneg ?_ hβ
  rcases h.not_zeno_or_terminal hσ hν hγ hg with ⟨_, hstrict, htop⟩ | ⟨K, hterm⟩
  · have hmem := ODE.mem_Ico_gluedSwitchIndex h.zero_eq hstrict htop ht
    rw [samplingError_eq_of_mem_Ico h.monotone gamma gHat hmem]
    exact h.trigger_nonneg_on_Ico (ODE.gluedSwitchIndex ts t) hmem
  · rcases lt_or_ge t (ts K) with hlt | hge
    · have hex : ∃ j : ℕ, t < ts j := ⟨K, hlt⟩
      classical
      obtain ⟨m, hm⟩ : ∃ m : ℕ, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
        have hfind := Nat.find_spec hex; rw [h0, h.zero_eq] at hfind; linarith
      have hmem : t ∈ Ico (ts m) (ts (m + 1)) :=
        ⟨not_lt.mp (Nat.find_min hex (hm ▸ Nat.lt_succ_self m)), hm ▸ Nat.find_spec hex⟩
      rw [samplingError_eq_of_mem_Ico h.monotone gamma gHat hmem]
      exact h.trigger_nonneg_on_Ico m hmem
    · rw [samplingError_eq_of_terminal h.monotone gamma gHat hterm hge]
      rcases hge.eq_or_lt with rfl | hgt
      · rw [sub_self, practicalTriggerFunction_zero_right]
        exact add_nonneg (mul_nonneg hσ (abs_nonneg _)) hν.le
      · by_contra hneg
        linarith [(h.step_of_nonempty ⟨t, hgt, (not_le.mp hneg).le⟩).1,
          hterm (K + 1) (Nat.le_succ K)]

end PracticalScheduleAPI

/-- Closed-loop sampled-data `SET-NewtonES` trajectory predicate on `[0, ∞)` under the practical
static event trigger `Ξ_ν(Ĝ, e) = σ * |Ĝ| + ν - β * |e|`. -/
def IsPracticalClosedLoopSETNewtonESSol (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (nu : ℝ) (θhat gamma : ℝ → ℝ) (ts : ℕ → ℝ) : Prop :=
  let gHat := fun t ↦ gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
  let hHat := fun t ↦
    hessianEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
  ContinuousOn θhat (Ici 0) ∧
    (∀ t ≥ 0, HasDerivWithinAt θhat (zohControl c.gain ts gamma gHat t) (Ici t) t) ∧
    IsRiccatiFilterSolOn c.omegaR hHat gamma (Ici 0) ∧
    IsPracticalEventTriggeredSchedule c.sigma c.beta nu gHat (epochError ts gamma gHat) ts

/-- Characterization of `IsPracticalClosedLoopSETNewtonESSol`. -/
@[simp, grind =]
theorem isPracticalClosedLoopSETNewtonESSol_iff {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {nu : ℝ} {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ} :
    IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts ↔
      let gHat := fun t ↦
        gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
      let hHat := fun t ↦
        hessianEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
      ContinuousOn θhat (Ici 0) ∧
        (∀ t ≥ 0, HasDerivWithinAt θhat (zohControl c.gain ts gamma gHat t) (Ici t) t) ∧
        IsRiccatiFilterSolOn c.omegaR hHat gamma (Ici 0) ∧
        IsPracticalEventTriggeredSchedule c.sigma c.beta nu gHat
          (epochError ts gamma gHat) ts := Iff.rfl

section PracticalClosedLoopAPI

variable {m : ExtremumMap} {d : DitherSignal} {c : NewtonController} {nu : ℝ}
  {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ}

/-- Continuity of `θhat` on `[0, ∞)` for `IsPracticalClosedLoopSETNewtonESSol`. -/
theorem IsPracticalClosedLoopSETNewtonESSol.continuousOn_thetaHat
    (h : IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts) :
    ContinuousOn θhat (Ici 0) := h.1

/-- Continuity of `gamma` on `[0, ∞)` for `IsPracticalClosedLoopSETNewtonESSol`. -/
theorem IsPracticalClosedLoopSETNewtonESSol.continuousOn_gamma
    (h : IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts) :
    ContinuousOn gamma (Ici 0) := fun t ht ↦
  ((isRiccatiFilterSolOn_iff _ _ _ _).mp h.2.2.1 t ht).continuousWithinAt

/-- Continuity of the closed-loop demodulated gradient estimate `Ĝ` on `[0, ∞)`. -/
theorem IsPracticalClosedLoopSETNewtonESSol.continuousOn_gradEstimate
    (h : IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts) :
    ContinuousOn
      (fun t ↦ gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t)
      (Ici 0) := by
  have hθ := h.continuousOn_thetaHat
  simp only [gradEstimate_apply, plantOutput_apply, inputFromError_apply]
  have hsin : ContinuousOn (fun t ↦ Real.sin (d.omega * t)) (Ici 0) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  exact (continuousOn_const.mul hsin).mul
    (continuousOn_const.add (continuousOn_const.mul
      (ContinuousOn.pow ((((hθ.sub continuousOn_const).add
        (continuousOn_const.mul hsin)).add continuousOn_const).sub continuousOn_const) 2)))

/-- Schedule projection for `IsPracticalClosedLoopSETNewtonESSol`. -/
theorem IsPracticalClosedLoopSETNewtonESSol.isPracticalEventTriggeredSchedule
    (h : IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts) :
    let gHat := fun t ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
    IsPracticalEventTriggeredSchedule c.sigma c.beta nu gHat (epochError ts gamma gHat) ts :=
  h.2.2.2

/-- Event-schedule projection for `IsPracticalClosedLoopSETNewtonESSol`. -/
theorem IsPracticalClosedLoopSETNewtonESSol.isEventSchedule
    (h : IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts) :
    Dynamics.IsEventSchedule ts := h.isPracticalEventTriggeredSchedule.isEventSchedule

/-- ISS right-derivative of `θhat` for `IsPracticalClosedLoopSETNewtonESSol`. -/
theorem IsPracticalClosedLoopSETNewtonESSol.hasDerivWithinAt_thetaHat_iss
    (h : IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts) {t : ℝ} (ht : 0 ≤ t) :
    let gHat := fun s ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat s - m.thetaStar) s)) s
    HasDerivWithinAt θhat (-c.gain * gamma t * gHat t - c.gain * samplingError ts gamma gHat t)
      (Ici t) t := by
  dsimp only; have hd := h.2.1 t ht; rwa [zohControl_eq_continuous_add_error] at hd

/-- Riccati right-derivative of `gamma` for `IsPracticalClosedLoopSETNewtonESSol`. -/
theorem IsPracticalClosedLoopSETNewtonESSol.hasDerivWithinAt_gamma
    (h : IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts) {t : ℝ} (ht : 0 ≤ t) :
    let hHat := fun s ↦
      hessianEstimate d (plantOutput m (inputFromError m d (θhat s - m.thetaStar) s)) s
    HasDerivWithinAt gamma (riccatiFilterRHS c.omegaR (hHat t) (gamma t)) (Ici t) t :=
  ((isRiccatiFilterSolOn_iff _ _ _ _).mp h.2.2.1 t ht).mono (Ici_subset_Ici.mpr ht)

/-- **Unconditional closed-loop Zeno exclusion** for `IsPracticalClosedLoopSETNewtonESSol` whenever
`0 < ν`. -/
theorem IsPracticalClosedLoopSETNewtonESSol.not_zeno_or_terminal
    (h : IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts) (hν : 0 < nu) :
    (¬ Dynamics.IsZenoSchedule ts ∧ StrictMono ts ∧ Tendsto ts atTop atTop) ∨
      ∃ K : ℕ, ∀ m ≥ K, ts m = ts K :=
  h.isPracticalEventTriggeredSchedule.not_zeno_or_terminal c.sigma_pos.le hν
    h.continuousOn_gamma h.continuousOn_gradEstimate

/-- Bounded-horizon event finiteness for `IsPracticalClosedLoopSETNewtonESSol` whenever `0 < ν`. -/
theorem IsPracticalClosedLoopSETNewtonESSol.finite_active_on_Iic
    (h : IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts) (hν : 0 < nu) (B : ℝ) :
    {k : ℕ | ts k < ts (k + 1) ∧ ts k ≤ B}.Finite :=
  h.isPracticalEventTriggeredSchedule.finite_active_on_Iic c.sigma_pos.le hν
    h.continuousOn_gamma h.continuousOn_gradEstimate B

/-- Unconditional global sampling-error bound for `IsPracticalClosedLoopSETNewtonESSol` whenever
`0 < ν`. -/
theorem IsPracticalClosedLoopSETNewtonESSol.abs_samplingError_le
    (h : IsPracticalClosedLoopSETNewtonESSol m d c nu θhat gamma ts) (hν : 0 < nu) {t : ℝ}
    (ht : 0 ≤ t) :
    let gHat := fun s ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat s - m.thetaStar) s)) s
    |samplingError ts gamma gHat t| ≤ (c.sigma / c.beta) * |gHat t| + nu / c.beta :=
  h.isPracticalEventTriggeredSchedule.abs_samplingError_le c.sigma_pos.le c.beta_pos hν
    h.continuousOn_gamma h.continuousOn_gradEstimate ht

end PracticalClosedLoopAPI

end Papers.arxiv_2502_00930
