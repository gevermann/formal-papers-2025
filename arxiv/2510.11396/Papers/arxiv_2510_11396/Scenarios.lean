module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Othman Cherkaoui Dekkaki,
   "Hamilton-Jacobi Reachability for Viability Analysis of Constrained Waste-to-Energy Systems
   under Adversarial Uncertainty", arXiv:2510.11396, https://arxiv.org/abs/2510.11396, DOI:
   https://doi.org/10.1016/j.ejcon.2026.101501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11396.Reachability

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Waste-to-Energy Simulation Scenarios, BRS Contraction, and Feasibility Analysis

Concrete parameter configurations, deterministic and uncertain waste inflow disturbance profiles,
backward reachable set contraction chains, value-function monotonicity, positive reachability
certificates, strict uncertainty-induced contraction, and energy-ceiling feasibility analysis for
the three Waste-to-Energy (WtE) simulation scenarios of Bouhmady and Cherkaoui Dekkaki
(`arXiv:2510.11396`, Section 4 and Section 4.6).

## Main declarations (all inside `namespace Papers.arxiv_2510_11396`)

- **Scenario parameter configurations**:
  `scenarioHorizon`, `scenarioParams`, `scenario1Params`, `scenario2Params`, `scenario3Params`,
  `table2WideParams`, `table2WideScenario1Params`, `table2WideScenario3Params`.
- **Representative inflow disturbance profiles**:
  `etaConst`, `isAdmissibleDisturb_etaConst_scenario1`, `isAdmissibleDisturb_etaConst_scenario2`,
  `isAdmissibleDisturb_etaConst_scenario3`, `integral_etaConst_eq_750`, `etaStep1`, `etaStep2`,
  `etaStep3`, `isAdmissibleDisturb_etaStep1`, `isAdmissibleDisturb_etaStep2`,
  `isAdmissibleDisturb_etaStep3`, `integral_etaStep1_eq_750`, `integral_etaStep2_eq_750`,
  `integral_etaStep3_eq_750`, `etaJump`, `etaPeriodic`, `isAdmissibleDisturb_etaPeriodic`,
  `etaPeriodic_at_peak`, `etaPeriodic_at_trough`.
- **Backward reachable set contraction chain and value monotonicity**:
  `openLoopBRS_scenario3_subset_scenario2`, `openLoopBRS_scenario2_subset_scenario1`,
  `nonAnticipativeBRS_scenario3_subset_scenario2`, `nonAnticipativeBRS_scenario2_subset_scenario1`,
  `openLoopValue_scenario1_le_scenario2`, `openLoopValue_scenario2_le_scenario3`,
  `nonAnticipativeValue_scenario1_le_scenario2`, `nonAnticipativeValue_scenario2_le_scenario3`.
- **Initial states, positive reachability, strict contraction, and domain-ceiling analysis**:
  `stateTable3A`, `stateTable3B`, `stateTable3C`, `stateSec46Init`, `stateSec46Scen2`,
  `stateTable3A_mem_openLoopBRS_scenario1`, `stateTable3B_mem_openLoopBRS_scenario1`,
  `stateTable3C_mem_openLoopBRS_scenario1`, `stateSec46Init_mem_openLoopBRS_scenario1`,
  `stateSec46Scen2_mem_openLoopBRS_scenario1`,
  `stateSec46Init_not_mem_nonAnticipativeBRS_scenario2`,
  `stateSec46Scen2_not_mem_nonAnticipativeBRS_scenario2`,
  `stateTable3B_not_mem_nonAnticipativeBRS_scenario3`, `openLoopBRS_scenario2_ssubset_scenario1`,
  `nonAnticipativeBRS_scenario2_ssubset_scenario1`,
  `stateSec46Scen2_mem_openLoopBRS_table2WideScenario3`,
  `stateTable3B_mem_openLoopBRS_table2WideScenario3`,
  `table2Params_T30_stateTable3A_not_mem_nonAnticipativeBRS`.

## Source correspondence

Formalizes `elsarticle-template-num.tex`:
- Section 4: baseline model rates and target waste threshold `Q = 15`.
- Section 4.6: 30-year simulation horizon `T = 30`, target set
  `\mathcal{M}_Q` (`Q = 5`, `K_{\mathrm{eff}} = 10`, `E_{\min} = 0`), and uncertainty-induced
  contraction of the backward reachable set.
- Section 4.6.1: deterministic baseline
  inflow `\eta(t) = 25` (`scenario1Params`, `etaConst`) and reachability of `(10, 5, 50)` and the
  benchmark states `(40, 10, 0)`, `(5, 12, 0)`, `(35, 20, 0)`.
- Section 4.6.2: `\pm 10\%` uncertain inflow `[22.5, 27.5]`
  (`scenario2Params`), equal-cumulative-inflow stepwise profiles `\eta_1, \eta_2, \eta_3`
  (`etaStep1`, `etaStep2`, `etaStep3`), and initial state `(40, 12, 0)`.
- Section 4.6.3: sinusoidal inflow with jump shocks (`etaJump`,
  `etaPeriodic`) taking values in `[12, 40]` (`scenario3Params`) from initial state `(5, 12, 0)`.

## Formalization Notes

- Table 2 specifies target threshold `Q = 15`, whereas Section 4.6 writes `\mathcal{M}_Q = \{x
  \le 5, K \le 10, E \ge 0\}` (`Q = 5`).
  Under `Q = 5` on `T = 30`, capital decays toward `I_{\max}/\gamma = 5` (`K(s) \le 5 + (K_0 - 5)
  e^{-0.2 s}`), so constant worst-case inflow `\eta \equiv 27.5` (Scenario 2) or `\eta \equiv 40`
  (Scenario 3) forces `x(30) > 5` (`stateSec46Scen2_not_mem_nonAnticipativeBRS_scenario2`,
  `stateTable3B_not_mem_nonAnticipativeBRS_scenario3`); under Table 2's `Q = 15`
  (`table2WideParams`), all five benchmark initial states lie in the robust backward reachable sets
  across all three scenarios.
- On the compact domain ceiling `E_{\max} = 50` (`table2Params`), horizon `T = 30` forces
  `E(30) > 50` from `(40, 10, 0)` whenever `x(30) \le 15`
  (`table2Params_T30_stateTable3A_not_mem_nonAnticipativeBRS`), matching the simulated energy scale
  `E(t) \in [0, 120]` in Section 4.6 (`EMax = 160` in `scenarioParams` and `table2WideParams`).
-/

@[expose] public section

namespace Papers.arxiv_2510_11396

open MeasureTheory Set

/-! ### 1. Scenario Parameter Configurations -/

/-- Thirty-year planning horizon `T = 30` for the Waste-to-Energy simulation scenarios. -/
def scenarioHorizon : ℝ := 30

/-- Definitional formula for `scenarioHorizon`. -/
theorem scenarioHorizon_def : scenarioHorizon = 30 := rfl

/-- Baseline simulation parameter configuration with target waste threshold `Q = 5`, sustainable
capital limit `Keff = 10`, minimum energy `Emin = 0`, inflow uncertainty `[22.5, 27.5]`, and
operational domain `[0, 50] × [0, 50] × [0, 160]`. -/
def scenarioParams : WteParams where
  etaMin := 22.5
  etaMax := 27.5
  etaMin_pos := by norm_num
  etaMin_le_etaMax := by norm_num
  qMax := 1
  IMax := 1
  qMax_nonneg := by norm_num
  IMax_nonneg := by norm_num
  beta := 0.2
  gamma := 0.2
  mu := 0.8
  alpha := 0.2
  alphaK := 0.2
  beta_nonneg := by norm_num
  gamma_pos := by norm_num
  mu_pos := by norm_num
  alpha_pos := by norm_num
  alphaK_nonneg := by norm_num
  xMax := 50
  KMax := 50
  EMax := 160
  xMax_pos := by norm_num
  KMax_pos := by norm_num
  EMax_pos := by norm_num
  Q := 5
  Keff := 10
  Emin := 0
  Q_pos := by norm_num
  Keff_nonneg := by norm_num
  Keff_le_KMax := by norm_num
  Emin_nonneg := by norm_num
  Emin_le_EMax := by norm_num

/-- Deterministic constant-inflow parameter configuration (`η ∈ [25, 25]`, `Q = 5`). -/
def scenario1Params : WteParams :=
  scenarioParams.withEta 25 25 (by norm_num) le_rfl

/-- Definitional formula for `scenario1Params`. -/
theorem scenario1Params_def :
    scenario1Params = scenarioParams.withEta 25 25 (by norm_num) le_rfl := rfl

/-- Bounded `±10%` inflow-uncertainty parameter configuration (`η ∈ [22.5, 27.5]`, `Q = 5`). -/
def scenario2Params : WteParams := scenarioParams

/-- Definitional formula for `scenario2Params`. -/
theorem scenario2Params_def : scenario2Params = scenarioParams := rfl

/-- Wide seasonal-and-jump inflow parameter configuration (`η ∈ [12, 40]`, `Q = 5`). -/
def scenario3Params : WteParams :=
  scenarioParams.withEta 12 40 (by norm_num) (by norm_num)

/-- Definitional formula for `scenario3Params`. -/
theorem scenario3Params_def :
    scenario3Params = scenarioParams.withEta 12 40 (by norm_num) (by norm_num) := rfl

/-- Wide-threshold simulation parameter configuration (`Q = 15`, `EMax = 160`,
`η ∈ [22.5, 27.5]`). -/
def table2WideParams : WteParams :=
  { scenarioParams with Q := 15, Q_pos := by norm_num }

/-- Definitional formula for `table2WideParams`. -/
theorem table2WideParams_def :
    table2WideParams = { scenarioParams with Q := 15, Q_pos := by norm_num } := rfl

/-- Deterministic constant-inflow variant of `table2WideParams` (`η ∈ [25, 25]`, `Q = 15`). -/
def table2WideScenario1Params : WteParams :=
  table2WideParams.withEta 25 25 (by norm_num) le_rfl

/-- Definitional formula for `table2WideScenario1Params`. -/
theorem table2WideScenario1Params_def :
    table2WideScenario1Params = table2WideParams.withEta 25 25 (by norm_num) le_rfl := rfl

/-- Seasonal-and-jump inflow variant of `table2WideParams` (`η ∈ [12, 40]`, `Q = 15`). -/
def table2WideScenario3Params : WteParams :=
  table2WideParams.withEta 12 40 (by norm_num) (by norm_num)

/-- Definitional formula for `table2WideScenario3Params`. -/
theorem table2WideScenario3Params_def :
    table2WideScenario3Params = table2WideParams.withEta 12 40 (by norm_num) (by norm_num) := rfl

/-! ### 2. Representative Inflow Disturbance Profiles -/

/-- Nominal constant waste inflow profile `η(t) = 25`. -/
def etaConst : ℝ → ℝ := fun _ ↦ 25

/-- Definitional formula for `etaConst`. -/
theorem etaConst_def : etaConst = fun _ ↦ 25 := rfl

@[simp, grind =]
theorem etaConst_apply (t : ℝ) : etaConst t = 25 := rfl

/-- `etaConst` is an admissible disturbance for `scenario1Params`. -/
theorem isAdmissibleDisturb_etaConst_scenario1 :
    IsAdmissibleDisturb scenario1Params etaConst := by
  rw [etaConst_def]
  exact isAdmissibleDisturb_const scenario1Params
    (by rw [scenario1Params_def, disturbBox_withEta, mem_Icc]; norm_num)

/-- `etaConst` is an admissible disturbance for `scenario2Params`. -/
theorem isAdmissibleDisturb_etaConst_scenario2 :
    IsAdmissibleDisturb scenario2Params etaConst := by
  rw [etaConst_def]
  exact isAdmissibleDisturb_const scenario2Params (by
    rw [mem_disturbBox_iff]
    exact ⟨by change (22.5 : ℝ) ≤ 25; norm_num, by change (25 : ℝ) ≤ 27.5; norm_num⟩)

/-- `etaConst` is an admissible disturbance for `scenario3Params`. -/
theorem isAdmissibleDisturb_etaConst_scenario3 :
    IsAdmissibleDisturb scenario3Params etaConst := by
  rw [etaConst_def]
  exact isAdmissibleDisturb_const scenario3Params
    (by rw [scenario3Params_def, disturbBox_withEta, mem_Icc]; norm_num)

/-- Exact cumulative inflow of `etaConst` over `[0, 30]` equals `750`. -/
theorem integral_etaConst_eq_750 : ∫ t in (0 : ℝ)..30, etaConst t = 750 := by
  simp only [etaConst_apply, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Front-loaded piecewise-constant inflow profile `{27.5, 25, 22.5}` across `[0, 10)`,
`[10, 20)`, and `[20, 30]`. -/
noncomputable def etaStep1 (t : ℝ) : ℝ :=
  if t < 10 then 27.5 else if t < 20 then 25 else 22.5

/-- Definitional formula for `etaStep1`. -/
theorem etaStep1_def (t : ℝ) :
    etaStep1 t = if t < 10 then 27.5 else if t < 20 then 25 else 22.5 := rfl

/-- Mid-peaked piecewise-constant inflow profile `{25, 27.5, 22.5}` across `[0, 10)`, `[10, 20)`,
and `[20, 30]`. -/
noncomputable def etaStep2 (t : ℝ) : ℝ :=
  if t < 10 then 25 else if t < 20 then 27.5 else 22.5

/-- Definitional formula for `etaStep2`. -/
theorem etaStep2_def (t : ℝ) :
    etaStep2 t = if t < 10 then 25 else if t < 20 then 27.5 else 22.5 := rfl

/-- Delayed-peak piecewise-constant inflow profile `{22.5, 27.5, 25}` across `[0, 10)`,
`[10, 20)`, and `[20, 30]`. -/
noncomputable def etaStep3 (t : ℝ) : ℝ :=
  if t < 10 then 22.5 else if t < 20 then 27.5 else 25

/-- Definitional formula for `etaStep3`. -/
theorem etaStep3_def (t : ℝ) :
    etaStep3 t = if t < 10 then 22.5 else if t < 20 then 27.5 else 25 := rfl

private lemma isAdmissibleDisturb_piecewise_ten_twenty {a b c : ℝ}
    (ha : a ∈ disturbBox scenario2Params) (hb : b ∈ disturbBox scenario2Params)
    (hc : c ∈ disturbBox scenario2Params) :
    IsAdmissibleDisturb scenario2Params
      (fun t ↦ if t < 10 then a else if t < 20 then b else c) := by
  rw [isAdmissibleDisturb_iff]
  refine ⟨Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const), fun t _ ↦ ?_⟩
  split_ifs
  · exact ha
  · exact hb
  · exact hc

private lemma integral_piecewise_ten_twenty (a b c : ℝ) :
    ∫ t in (0 : ℝ)..30, (if t < 10 then a else if t < 20 then b else c) =
      10 * (a + b + c) := by
  let f : ℝ → ℝ := fun t ↦ if t < 10 then a else if t < 20 then b else c
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hf_int : ∀ u v : ℝ, u ≤ v → IntervalIntegrable f volume u v := fun u v huv ↦ by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
      (C := |a| + |b| + |c|)).mono' hf_meas.aestronglyMeasurable.restrict ?_
    filter_upwards with t
    dsimp only [f]
    split_ifs <;> rw [Real.norm_eq_abs] <;> linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have h1 : ∫ t in (0 : ℝ)..10, f t = 10 * a := by
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 10 → f t = a := by
      have hne : ∀ᵐ t : ℝ, t ≠ 10 := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t ht hmem
      rw [uIoc_of_le (by norm_num)] at hmem
      have hlt : t < 10 := hmem.2.lt_of_ne ht
      simp only [f, hlt, ↓reduceIte]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]; ring
  have h2 : ∫ t in (10 : ℝ)..20, f t = 10 * b := by
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc (10 : ℝ) 20 → f t = b := by
      have hne : ∀ᵐ t : ℝ, t ≠ 20 := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t ht hmem
      rw [uIoc_of_le (by norm_num)] at hmem
      have hnot : ¬ t < 10 := not_lt.mpr hmem.1.le
      have hlt : t < 20 := hmem.2.lt_of_ne ht
      simp only [f, hnot, ↓reduceIte, hlt]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]; ring
  have h3 : ∫ t in (20 : ℝ)..30, f t = 10 * c := by
    have hcongr : ∫ t in (20 : ℝ)..30, f t = ∫ _ in (20 : ℝ)..30, c := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      have h10 : ¬ t < 10 := by linarith [ht.1]
      have h20 : ¬ t < 20 := by linarith [ht.1]
      simp only [f, h10, h20, ↓reduceIte]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hf_int 0 10 (by norm_num)) (hf_int 10 20 (by norm_num))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hf_int 0 20 (by norm_num)) (hf_int 20 30 (by norm_num))
  change ∫ t in (0 : ℝ)..30, f t = 10 * (a + b + c)
  linarith

private lemma mem_disturbBox_scenario2_225 : (22.5 : ℝ) ∈ disturbBox scenario2Params := by
  rw [mem_disturbBox_iff]
  exact ⟨by change (22.5 : ℝ) ≤ 22.5; norm_num, by change (22.5 : ℝ) ≤ 27.5; norm_num⟩

private lemma mem_disturbBox_scenario2_250 : (25 : ℝ) ∈ disturbBox scenario2Params := by
  rw [mem_disturbBox_iff]
  exact ⟨by change (22.5 : ℝ) ≤ 25; norm_num, by change (25 : ℝ) ≤ 27.5; norm_num⟩

private lemma mem_disturbBox_scenario2_275 : (27.5 : ℝ) ∈ disturbBox scenario2Params := by
  rw [mem_disturbBox_iff]
  exact ⟨by change (22.5 : ℝ) ≤ 27.5; norm_num, by change (27.5 : ℝ) ≤ 27.5; norm_num⟩

/-- `etaStep1` is an admissible disturbance for `scenario2Params`. -/
theorem isAdmissibleDisturb_etaStep1 : IsAdmissibleDisturb scenario2Params etaStep1 :=
  isAdmissibleDisturb_piecewise_ten_twenty
    mem_disturbBox_scenario2_275 mem_disturbBox_scenario2_250 mem_disturbBox_scenario2_225

/-- `etaStep2` is an admissible disturbance for `scenario2Params`. -/
theorem isAdmissibleDisturb_etaStep2 : IsAdmissibleDisturb scenario2Params etaStep2 :=
  isAdmissibleDisturb_piecewise_ten_twenty
    mem_disturbBox_scenario2_250 mem_disturbBox_scenario2_275 mem_disturbBox_scenario2_225

/-- `etaStep3` is an admissible disturbance for `scenario2Params`. -/
theorem isAdmissibleDisturb_etaStep3 : IsAdmissibleDisturb scenario2Params etaStep3 :=
  isAdmissibleDisturb_piecewise_ten_twenty
    mem_disturbBox_scenario2_225 mem_disturbBox_scenario2_275 mem_disturbBox_scenario2_250

/-- Exact cumulative inflow of `etaStep1` over `[0, 30]` equals `750`. -/
theorem integral_etaStep1_eq_750 : ∫ t in (0 : ℝ)..30, etaStep1 t = 750 := by
  have h := integral_piecewise_ten_twenty 27.5 25 22.5
  simpa only [etaStep1_def] using h.trans (by norm_num)

/-- Exact cumulative inflow of `etaStep2` over `[0, 30]` equals `750`. -/
theorem integral_etaStep2_eq_750 : ∫ t in (0 : ℝ)..30, etaStep2 t = 750 := by
  have h := integral_piecewise_ten_twenty 25 27.5 22.5
  simpa only [etaStep2_def] using h.trans (by norm_num)

/-- Exact cumulative inflow of `etaStep3` over `[0, 30]` equals `750`. -/
theorem integral_etaStep3_eq_750 : ∫ t in (0 : ℝ)..30, etaStep3 t = 750 := by
  have h := integral_piecewise_ten_twenty 22.5 27.5 25
  simpa only [etaStep3_def] using h.trans (by norm_num)

/-- Piecewise-constant jump disturbance `J(t)` taking value `+5` on `[10, 20)`, `-3` on
`[20, 30)`, and `0` elsewhere. -/
noncomputable def etaJump (t : ℝ) : ℝ :=
  if 10 ≤ t ∧ t < 20 then 5 else if 20 ≤ t ∧ t < 30 then -3 else 0

/-- Definitional formula for `etaJump`. -/
theorem etaJump_def (t : ℝ) :
    etaJump t = if 10 ≤ t ∧ t < 20 then 5 else if 20 ≤ t ∧ t < 30 then -3 else 0 := rfl

/-- Hybrid periodic-plus-jump waste inflow profile
`η(t) = 20 sin²(π t / 5) + 15 + etaJump t`. -/
noncomputable def etaPeriodic (t : ℝ) : ℝ :=
  20 * (Real.sin (Real.pi * t / 5)) ^ 2 + 15 + etaJump t

/-- Definitional formula for `etaPeriodic`. -/
theorem etaPeriodic_def (t : ℝ) :
    etaPeriodic t = 20 * (Real.sin (Real.pi * t / 5)) ^ 2 + 15 + etaJump t := rfl

/-- `etaPeriodic` is an admissible disturbance for `scenario3Params`, valued in `[12, 40]`. -/
theorem isAdmissibleDisturb_etaPeriodic : IsAdmissibleDisturb scenario3Params etaPeriodic := by
  rw [isAdmissibleDisturb_iff]
  have hJ_meas : Measurable etaJump := by
    have h1 : MeasurableSet {t : ℝ | 10 ≤ t ∧ t < 20} := measurableSet_Ico
    have h2 : MeasurableSet {t : ℝ | 20 ≤ t ∧ t < 30} := measurableSet_Ico
    exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)
  have hsin_meas : Measurable (fun t : ℝ ↦ 20 * (Real.sin (Real.pi * t / 5)) ^ 2 + 15) :=
    (Continuous.measurable (by fun_prop))
  refine ⟨hsin_meas.add hJ_meas, fun t _ ↦ ?_⟩
  rw [scenario3Params_def, disturbBox_withEta, mem_Icc, etaPeriodic_def]
  have hsin_lo : 0 ≤ (Real.sin (Real.pi * t / 5)) ^ 2 := sq_nonneg _
  have hsin_hi : (Real.sin (Real.pi * t / 5)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hJ_bd : -3 ≤ etaJump t ∧ etaJump t ≤ 5 := by
    rw [etaJump_def]
    split_ifs <;> constructor <;> norm_num
  exact ⟨by linarith [hJ_bd.1], by linarith [hJ_bd.2]⟩

/-- `etaPeriodic` attains the upper inflow bound `40` at `t = 12.5`. -/
theorem etaPeriodic_at_peak : etaPeriodic 12.5 = 40 := by
  rw [etaPeriodic_def, etaJump_def]
  have harg : Real.pi * 12.5 / 5 = Real.pi / 2 + 2 * Real.pi := by ring
  have hsin : Real.sin (Real.pi * 12.5 / 5) = 1 := by
    rw [harg, Real.sin_periodic (Real.pi / 2), Real.sin_pi_div_two]
  rw [hsin]
  norm_num

/-- `etaPeriodic` attains the lower inflow bound `12` at `t = 20`. -/
theorem etaPeriodic_at_trough : etaPeriodic 20 = 12 := by
  rw [etaPeriodic_def, etaJump_def]
  have harg : Real.pi * 20 / 5 = (4 : ℕ) * Real.pi := by push_cast; ring
  have hsin : Real.sin (Real.pi * 20 / 5) = 0 := by
    rw [harg, Real.sin_nat_mul_pi]
  rw [hsin]
  norm_num

/-! ### 3. Backward Reachable Set Contraction Chain and Value Monotonicity -/

private lemma disturbBox_scenario1_subset_scenario2 :
    disturbBox scenario1Params ⊆ disturbBox scenario2Params := by
  rw [scenario1Params_def, disturbBox_withEta, scenario2Params_def, disturbBox_def]
  exact Icc_subset_Icc (by change (22.5 : ℝ) ≤ 25; norm_num)
    (by change (25 : ℝ) ≤ 27.5; norm_num)

/-- Open-loop backward reachable set contraction from `[22.5, 27.5]` (`scenario2Params`) to
`[12, 40]` (`scenario3Params`). -/
theorem openLoopBRS_scenario3_subset_scenario2 (T t : ℝ) :
    openLoopBRS scenario3Params T t ⊆ openLoopBRS scenario2Params T t := by
  rw [scenario3Params_def, scenario2Params_def]
  exact openLoopBRS_withEta_subset scenarioParams (by norm_num) (by norm_num)
    (by change (12 : ℝ) ≤ 22.5; norm_num) (by change (27.5 : ℝ) ≤ 40; norm_num) T t

/-- Open-loop backward reachable set contraction from constant inflow `25` (`scenario1Params`) to
`[22.5, 27.5]` (`scenario2Params`). -/
theorem openLoopBRS_scenario2_subset_scenario1 (T t : ℝ) :
    openLoopBRS scenario2Params T t ⊆ openLoopBRS scenario1Params T t :=
  openLoopBRS_subset_of_disturbBox_subset T t disturbBox_scenario1_subset_scenario2
    rfl rfl rfl rfl

/-- Non-anticipative backward reachable set contraction from `[22.5, 27.5]` (`scenario2Params`) to
`[12, 40]` (`scenario3Params`). -/
theorem nonAnticipativeBRS_scenario3_subset_scenario2 (T t : ℝ) :
    nonAnticipativeBRS scenario3Params T t ⊆ nonAnticipativeBRS scenario2Params T t := by
  rw [scenario3Params_def, scenario2Params_def]
  exact nonAnticipativeBRS_withEta_subset scenarioParams (by norm_num) (by norm_num)
    (by change (12 : ℝ) ≤ 22.5; norm_num) (by change (27.5 : ℝ) ≤ 40; norm_num) T t

/-- Non-anticipative backward reachable set contraction from constant inflow `25`
(`scenario1Params`) to `[22.5, 27.5]` (`scenario2Params`). -/
theorem nonAnticipativeBRS_scenario2_subset_scenario1 (T t : ℝ) :
    nonAnticipativeBRS scenario2Params T t ⊆ nonAnticipativeBRS scenario1Params T t :=
  nonAnticipativeBRS_subset_of_disturbBox_subset T t disturbBox_scenario1_subset_scenario2
    rfl rfl rfl rfl

/-- Monotonicity of `openLoopValue` from `scenario1Params` to `scenario2Params`. -/
theorem openLoopValue_scenario1_le_scenario2 {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T) (y : State3) :
    openLoopValue scenario1Params T t y ≤ openLoopValue scenario2Params T t y :=
  openLoopValue_le_of_disturbBox_subset ht₀ ht y disturbBox_scenario1_subset_scenario2
    rfl rfl rfl rfl

/-- Monotonicity of `openLoopValue` from `scenario2Params` to `scenario3Params`. -/
theorem openLoopValue_scenario2_le_scenario3 {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T) (y : State3) :
    openLoopValue scenario2Params T t y ≤ openLoopValue scenario3Params T t y := by
  rw [scenario2Params_def, scenario3Params_def]
  exact openLoopValue_le_withEta scenarioParams (by norm_num) (by norm_num)
    (by change (12 : ℝ) ≤ 22.5; norm_num) (by change (27.5 : ℝ) ≤ 40; norm_num) ht₀ ht y

/-- Monotonicity of `nonAnticipativeValue` from `scenario1Params` to `scenario2Params`. -/
theorem nonAnticipativeValue_scenario1_le_scenario2 {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T)
    (y : State3) :
    nonAnticipativeValue scenario1Params T t y ≤ nonAnticipativeValue scenario2Params T t y :=
  nonAnticipativeValue_le_of_disturbBox_subset ht₀ ht y disturbBox_scenario1_subset_scenario2
    rfl rfl rfl rfl

/-- Monotonicity of `nonAnticipativeValue` from `scenario2Params` to `scenario3Params`. -/
theorem nonAnticipativeValue_scenario2_le_scenario3 {t T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T)
    (y : State3) :
    nonAnticipativeValue scenario2Params T t y ≤ nonAnticipativeValue scenario3Params T t y := by
  rw [scenario2Params_def, scenario3Params_def]
  exact nonAnticipativeValue_le_withEta scenarioParams (by norm_num) (by norm_num)
    (by change (12 : ℝ) ≤ 22.5; norm_num) (by change (27.5 : ℝ) ≤ 40; norm_num) ht₀ ht y

/-! ### 4. Benchmark Initial States, Reachability, Strict Contraction, and Ceiling Obstruction -/

/-- Benchmark initial state `(40, 10, 0)` with high initial waste stock and sustainable capital. -/
noncomputable def stateTable3A : State3 := mkState3 40 10 0

/-- Definitional formula for `stateTable3A`. -/
theorem stateTable3A_def : stateTable3A = mkState3 40 10 0 := rfl

/-- Benchmark initial state `(5, 12, 0)` with threshold waste stock and elevated capital. -/
noncomputable def stateTable3B : State3 := mkState3 5 12 0

/-- Definitional formula for `stateTable3B`. -/
theorem stateTable3B_def : stateTable3B = mkState3 5 12 0 := rfl

/-- Benchmark initial state `(35, 20, 0)` with high waste stock and elevated processing capital. -/
noncomputable def stateTable3C : State3 := mkState3 35 20 0

/-- Definitional formula for `stateTable3C`. -/
theorem stateTable3C_def : stateTable3C = mkState3 35 20 0 := rfl

/-- Benchmark initial state `(10, 5, 50)` with moderate waste, low capital, and positive energy. -/
noncomputable def stateSec46Init : State3 := mkState3 10 5 50

/-- Definitional formula for `stateSec46Init`. -/
theorem stateSec46Init_def : stateSec46Init = mkState3 10 5 50 := rfl

/-- Benchmark initial state `(40, 12, 0)` with high waste stock and above-target capital. -/
noncomputable def stateSec46Scen2 : State3 := mkState3 40 12 0

/-- Definitional formula for `stateSec46Scen2`. -/
theorem stateSec46Scen2_def : stateSec46Scen2 = mkState3 40 12 0 := rfl

section BarrierMachinery

private lemma exp_neg_le_inv_add_one_pow {x y : ℝ} (n : ℕ) (hx : 0 ≤ x)
    (hy : (n : ℝ) * x ≤ y) : Real.exp (-y) ≤ 1 / (x + 1) ^ n := by
  have h1 : (x + 1) ^ n ≤ Real.exp ((n : ℝ) * x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) n
  have h2 : (x + 1) ^ n ≤ Real.exp y := h1.trans (Real.exp_le_exp.mpr hy)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (pow_pos (by linarith) n) h2

private lemma exp_mul_picard_identity {a b : ℝ} (k : ℝ) {f w : ℝ → ℝ}
    (hab : a ≤ b) (hf : IntegrableOn f (Icc a b))
    (heq : ∀ s ∈ Icc a b, w s = w a + ∫ τ in a..s, f τ) :
    Real.exp (k * (b - a)) * w b - w a =
      ∫ τ in a..b, Real.exp (k * (τ - a)) * (f τ + k * w τ) := by
  have hf_i : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf
  let Efn : ℝ → ℝ := fun s ↦ Real.exp (k * (s - a))
  have hE_ac : AbsolutelyContinuousOnInterval Efn a b :=
    ((((intervalIntegrable_const (c := k)).absolutelyContinuousOnInterval_intervalIntegral'
      left_mem_uIcc).comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt).congr
      fun s _ ↦ by
        simp only [Efn, Function.comp_apply, intervalIntegral.integral_const, smul_eq_mul,
          mul_comm])
  have hw_ac : AbsolutelyContinuousOnInterval w a b :=
    (((LipschitzWith.const (w a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hf_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
      fun s hs ↦ (heq s (uIcc_of_le hab ▸ hs)).symm
  have hprod_ac : AbsolutelyContinuousOnInterval (fun s ↦ Efn s * w s) a b := hE_ac.mul hw_ac
  have hne_a : ∀ᵐ τ : ℝ, τ ≠ a := by simp [ae_iff, measure_singleton]
  have hne_b : ∀ᵐ τ : ℝ, τ ≠ b := by simp [ae_iff, measure_singleton]
  have hderiv_ae : ∀ᵐ τ, τ ∈ uIoc a b →
      HasDerivAt (fun s ↦ Efn s * w s) (Efn τ * (f τ + k * w τ)) τ := by
    filter_upwards [hf_i.ae_hasDerivAt_integral, hne_a, hne_b] with τ hτf hτa hτb hmem
    have hτ : τ ∈ Icc a b := (uIcc_of_le hab) ▸ (uIoc_subset_uIcc hmem)
    have hdw : HasDerivAt w (f τ) τ := by
      refine ((hτf (uIcc_of_le hab ▸ hτ) a left_mem_uIcc).const_add (w a)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (hτ.1.lt_of_ne' hτa) (hτ.2.lt_of_ne hτb)] with r hr
      exact heq r (Ioo_subset_Icc_self hr)
    have hdE : HasDerivAt Efn (Efn τ * k) τ :=
      ((((hasDerivAt_id' τ).sub_const a).const_mul k).congr_deriv (by ring)).exp
    exact (hdE.mul hdw).congr_deriv (by ring)
  have hftc := hprod_ac.integral_eq_sub_of_ae_hasDerivAt hderiv_ae
  have hinit : Efn a * w a = w a := by simp [Efn]
  linarith

private lemma picard_le_of_add_mul_le {a b k M : ℝ} {f w : ℝ → ℝ}
    (hab : a ≤ b) (hk : 0 < k) (hf : IntegrableOn f (Icc a b))
    (hw : ContinuousOn w (Icc a b))
    (heq : ∀ s ∈ Icc a b, w s = w a + ∫ τ in a..s, f τ)
    (hbound : ∀ τ ∈ Icc a b, f τ + k * w τ ≤ M) :
    w b ≤ Real.exp (-k * (b - a)) * w a + M / k * (1 - Real.exp (-k * (b - a))) := by
  have hid := exp_mul_picard_identity k hab hf heq
  have hg_int : IntegrableOn (fun τ ↦ f τ + k * w τ) (Icc a b) :=
    hf.add (hw.integrableOn_Icc.const_mul k)
  have hlhs_i : IntervalIntegrable (fun τ ↦ Real.exp (k * (τ - a)) * (f τ + k * w τ))
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (hg_int.norm.const_mul (Real.exp (k * (b - a)))).mono'
      (((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Icc).mul
        hg_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2 a) hk.le))
      (norm_nonneg _)
  have hint_le : ∫ τ in a..b, Real.exp (k * (τ - a)) * (f τ + k * w τ) ≤
      (Real.exp (k * (b - a)) - 1) * (M / k) := by
    refine (intervalIntegral.integral_mono_on hab hlhs_i
      (Continuous.intervalIntegrable (by fun_prop) a b) fun τ hτ ↦
        mul_le_mul_of_nonneg_left (hbound τ hτ) (Real.exp_nonneg _)).trans_eq ?_
    have hd : ∀ τ, HasDerivAt (fun r ↦ Real.exp (k * (r - a)) * (M / k))
        (Real.exp (k * (τ - a)) * M) τ := fun τ ↦
      (((((hasDerivAt_id' τ).sub_const a).const_mul k).congr_deriv (by ring)).exp.mul_const
        (M / k)).congr_deriv (by field_simp [hk.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
      (Continuous.intervalIntegrable (by fun_prop) a b), sub_self, mul_zero, Real.exp_zero]
    ring
  have hcomb : Real.exp (k * (b - a)) * w b ≤
      w a + (Real.exp (k * (b - a)) - 1) * (M / k) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg (-k * (b - a)))
  have hcancel : Real.exp (-k * (b - a)) * (Real.exp (k * (b - a)) * w b) = w b := by
    rw [← mul_assoc, ← Real.exp_add, show -k * (b - a) + k * (b - a) = 0 by ring,
      Real.exp_zero, one_mul]
  have hrhs : Real.exp (-k * (b - a)) * (w a + (Real.exp (k * (b - a)) - 1) * (M / k)) =
      Real.exp (-k * (b - a)) * w a + M / k * (1 - Real.exp (-k * (b - a))) := by
    have hexp : Real.exp (-k * (b - a)) * Real.exp (k * (b - a)) = 1 := by
      rw [← Real.exp_add, show -k * (b - a) + k * (b - a) = 0 by ring, Real.exp_zero]
    calc Real.exp (-k * (b - a)) * (w a + (Real.exp (k * (b - a)) - 1) * (M / k))
        = Real.exp (-k * (b - a)) * w a +
            (Real.exp (-k * (b - a)) * Real.exp (k * (b - a)) - Real.exp (-k * (b - a))) *
              (M / k) := by ring
      _ = Real.exp (-k * (b - a)) * w a + M / k * (1 - Real.exp (-k * (b - a))) := by
          rw [hexp]; ring
  linarith

private lemma le_picard_of_le_add_mul {a b k M : ℝ} {f w : ℝ → ℝ}
    (hab : a ≤ b) (hk : 0 < k) (hf : IntegrableOn f (Icc a b))
    (hw : ContinuousOn w (Icc a b))
    (heq : ∀ s ∈ Icc a b, w s = w a + ∫ τ in a..s, f τ)
    (hbound : ∀ τ ∈ Icc a b, M ≤ f τ + k * w τ) :
    Real.exp (-k * (b - a)) * w a + M / k * (1 - Real.exp (-k * (b - a))) ≤ w b := by
  have hneg := picard_le_of_add_mul_le (f := fun τ ↦ -f τ) (w := fun τ ↦ -w τ) (M := -M)
    hab hk hf.neg hw.neg
    (fun s hs ↦ by rw [heq s hs, intervalIntegral.integral_neg]; ring)
    (fun τ hτ ↦ by linarith [hbound τ hτ])
  have hrw : Real.exp (-k * (b - a)) * -w a + -M / k * (1 - Real.exp (-k * (b - a))) =
      -(Real.exp (-k * (b - a)) * w a + M / k * (1 - Real.exp (-k * (b - a)))) := by ring
  rw [hrw] at hneg
  linarith

private lemma integrableOn_wteField_on_Icc (p : WteParams) {T : ℝ} (hT : 0 ≤ T)
    (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    IntegrableOn (fun τ ↦ wteField p (wteTraj p 0 T y u η τ) (η τ) (u τ)) (Icc 0 T) := by
  have hz_cont := continuousOn_wteTraj p le_rfl hT y hu hη
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
    (C := wteClampedBound p (max C 0))).mono'
    ((continuous_wteField p).comp_aestronglyMeasurable
      ((hz_cont.aestronglyMeasurable measurableSet_Icc).prodMk
        (((isAdmissibleDisturb_iff p η).mp hη).1.aestronglyMeasurable.restrict.prodMk
          ((isAdmissibleControl_iff p u).mp hu).1.aestronglyMeasurable.restrict))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  rw [wteField_eq_wteClampedField_of_norm_le p (le_max_right C 0)
    ((hC τ hτ).trans (le_max_left C 0))]
  exact norm_wteClampedField_le p (le_max_right C 0) _
    (((isAdmissibleDisturb_iff p η).mp hη).2 τ hτ.1)
    (((isAdmissibleControl_iff p u).mp hu).2 τ hτ.1)

private lemma wteTraj_coord_sub_picard (p : WteParams) {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    (i : Fin 3) {s : ℝ} (hs : s ∈ Icc a T) :
    wteTraj p 0 T y u η s i =
      wteTraj p 0 T y u η a i +
        ∫ τ in a..s, wteField p (wteTraj p 0 T y u η τ) (η τ) (u τ) i := by
  have hT : 0 ≤ T := ha.trans haT
  have hint_all : IntegrableOn (fun τ ↦ wteField p (wteTraj p 0 T y u η τ) (η τ) (u τ))
      (Icc 0 T) := integrableOn_wteField_on_Icc p hT y hu hη
  have h0_coord : ∀ r ∈ Icc 0 T, wteTraj p 0 T y u η r i =
      y i + ∫ τ in 0..r, wteField p (wteTraj p 0 T y u η τ) (η τ) (u τ) i := fun r hr ↦ by
    have hint_r := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      (hint_all.mono_set (Icc_subset_Icc_right hr.2))
    have hcomm : (∫ τ in 0..r, wteField p (wteTraj p 0 T y u η τ) (η τ) (u τ)) i =
        ∫ τ in 0..r, wteField p (wteTraj p 0 T y u η τ) (η τ) (u τ) i :=
      (ContinuousLinearMap.intervalIntegral_comp_comm
        (L := (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i : State3 →L[ℝ] ℝ)) hint_r).symm
    have hpic := congrArg (fun w : State3 ↦ w i) (wteTraj_eq_picard p le_rfl hT y hu hη r hr)
    rwa [ODE.picard_apply, PiLp.add_apply, hcomm] at hpic
  have hint_coord : IntegrableOn (fun τ ↦ wteField p (wteTraj p 0 T y u η τ) (η τ) (u τ) i)
      (Icc 0 T) :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i : State3 →L[ℝ] ℝ).integrable_comp hint_all
  have h0a := (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
    (hint_coord.mono_set (Icc_subset_Icc_right haT))
  have has := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    (hint_coord.mono_set (Icc_subset_Icc ha hs.2))
  have hadj := intervalIntegral.integral_add_adjacent_intervals h0a has
  have eq_a := h0_coord a ⟨ha, haT⟩
  have eq_s := h0_coord s ⟨ha.trans hs.1, hs.2⟩
  linarith

private lemma mem_openLoopBRS_thirty_of_full_control {p : WteParams}
    (hxM : p.xMax = 50) (hKM : p.KMax = 50) (hEM : p.EMax = 160)
    (hKeff : p.Keff = 10) (hEmin : p.Emin = 0)
    (hβ : p.beta = 0.2) (hγ : p.gamma = 0.2) (hμ : p.mu = 0.8)
    (hα : p.alpha = 0.2) (hαK : p.alphaK = 0.2)
    (hqM : p.qMax = 1) (hIM : p.IMax = 1)
    (hη_lo : 12 ≤ p.etaMin) (hη_hi : p.etaMax ≤ 40)
    (hQ_bd : 40 / 6241 + p.etaMax / 5.2 ≤ p.Q)
    {y : State3} (hy0 : y 0 ∈ Icc 0.5 40) (hy1 : y 1 ∈ Icc 5 20)
    (hy2_lo : 0 ≤ y 2) (hy2_hi : y 2 ≤ 160) (hL0 : y 2 + 0.8 * y 0 ≤ 160) :
    y ∈ openLoopBRS p 30 0 := by
  have hT : (0 : ℝ) ≤ 30 := by norm_num
  have hyD : y ∈ feasibleDomain p := by
    rw [mem_feasibleDomain_iff, hxM, hKM, hEM]
    exact ⟨⟨by linarith [hy0.1], by linarith [hy0.2]⟩,
      ⟨by linarith [hy1.1], by linarith [hy1.2]⟩, ⟨hy2_lo, hy2_hi⟩⟩
  let u : ℝ → ℝ × ℝ := fun _ ↦ (1, 1)
  have hu : IsAdmissibleControl p u :=
    isAdmissibleControl_const p (by rw [mem_controlBox_iff, hqM, hIM]; norm_num)
  refine ⟨hyD, u, hu, fun η hη ↦ ?_⟩
  let z := wteTraj p 0 30 y u η
  have hz_cont := continuousOn_wteTraj p le_rfl hT y hu hη
  have hcoord_cont : ∀ i : Fin 3, ContinuousOn (fun τ ↦ z τ i) (Icc 0 30) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp_continuousOn hz_cont
  have hf_int : ∀ i : Fin 3,
      IntegrableOn (fun τ ↦ wteField p (z τ) (η τ) (u τ) i) (Icc 0 30) := fun i ↦
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i : State3 →L[ℝ] ℝ).integrable_comp
      (integrableOn_wteField_on_Icc p hT y hu hη)
  have hK_mem : ∀ s ∈ Icc 0 30, z s 1 ∈ Icc 5 20 :=
    wteTraj_one_mem_Icc_of_bounds p le_rfl hT hy1 hu hη fun _ _ ↦ by
      change 5 * p.gamma ≤ 1 ∧ (1 : ℝ) ≤ 20 * p.gamma
      rw [hγ]; norm_num
  have hx_mem : ∀ s ∈ Icc 0 30, z s 0 ∈ Icc 0.5 40 :=
    wteTraj_zero_mem_Icc_of_bounds p le_rfl hT hy0 hu hη fun τ hτ ↦ by
      have hηb := (mem_disturbBox_iff p (η τ)).mp (((isAdmissibleDisturb_iff p η).mp hη).2 τ hτ.1)
      have hKτ := hK_mem τ hτ
      change 0.5 * (p.beta + 1 * z τ 1) ≤ η τ ∧ η τ ≤ 40 * (p.beta + 1 * z τ 1)
      rw [hβ]
      exact ⟨by linarith [hKτ.2, hη_lo, hηb.1], by linarith [hKτ.1, hη_hi, hηb.2]⟩
  have hE_nonneg : ∀ s ∈ Icc 0 30, 0 ≤ z s 2 := fun s hs ↦
    (wteTraj_two_mem_Icc_of_bounds p le_rfl hT
      ⟨hy2_lo, show y 2 ≤ 4000 by linarith [hy2_hi]⟩ hu hη (fun τ hτ ↦ by
        have hKτ := hK_mem τ hτ; have hxτ := hx_mem τ hτ
        change 0 * p.alpha ≤ p.mu * 1 * z τ 1 * z τ 0 - p.alphaK * z τ 1 ∧
          p.mu * 1 * z τ 1 * z τ 0 - p.alphaK * z τ 1 ≤ 4000 * p.alpha
        rw [hμ, hα, hαK]
        exact ⟨by nlinarith [hKτ.1, hxτ.1], by nlinarith [hKτ.1, hKτ.2, hxτ.2]⟩) s hs).1
  have hE_le : ∀ s ∈ Icc 0 30, z s 2 ≤ 160 := fun s hs ↦ by
    let L : ℝ → ℝ := fun τ ↦ z τ 2 + 0.8 * z τ 0
    let fL : ℝ → ℝ := fun τ ↦
      wteField p (z τ) (η τ) (u τ) 2 + 0.8 * wteField p (z τ) (η τ) (u τ) 0
    have hL_le : L s ≤ Real.exp (-0.2 * (s - 0)) * L 0 +
        32 / 0.2 * (1 - Real.exp (-0.2 * (s - 0))) := by
      refine picard_le_of_add_mul_le (f := fL) (w := L) hs.1 (by norm_num)
        (((hf_int 2).add ((hf_int 0).const_mul 0.8)).mono_set (Icc_subset_Icc_right hs.2))
        (((hcoord_cont 2).add ((hcoord_cont 0).const_mul 0.8)).mono (Icc_subset_Icc_right hs.2))
        (fun r hr ↦ ?_) (fun τ hτ ↦ ?_)
      · have hr' : r ∈ Icc 0 30 := ⟨hr.1, hr.2.trans hs.2⟩
        have h2 := wteTraj_coord_sub_picard p le_rfl hT y hu hη 2 hr'
        have h0 := wteTraj_coord_sub_picard p le_rfl hT y hu hη 0 hr'
        have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hf_int 2).mono_set (Icc_subset_Icc_right hr'.2))
        have hi0 := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hf_int 0).mono_set (Icc_subset_Icc_right hr'.2))
        dsimp only [L, fL]
        rw [intervalIntegral.integral_add hi2 (hi0.const_mul 0.8),
          intervalIntegral.integral_const_mul]
        linarith
      · have hτ' : τ ∈ Icc 0 30 := ⟨hτ.1, hτ.2.trans hs.2⟩
        have hηb := (mem_disturbBox_iff p (η τ)).mp
          (((isAdmissibleDisturb_iff p η).mp hη).2 τ hτ'.1)
        have hKτ := hK_mem τ hτ'
        have hid_τ : fL τ + 0.2 * L τ = 0.8 * η τ - 0.2 * z τ 1 := by
          dsimp only [L, fL, z]
          rw [wteField_two, wteField_zero, hμ, hα, hαK, hβ]
          ring
        rw [hid_τ]
        linarith [hηb.2, hη_hi, hKτ.1]
    have hL0_le : L 0 ≤ 160 := by
      dsimp only [L, z]; rw [wteTraj_self]; exact hL0
    have hexp_nn : 0 ≤ Real.exp (-0.2 * (s - 0)) := Real.exp_nonneg _
    have hL_160 : L s ≤ 160 := by nlinarith [hL_le, hL0_le, hexp_nn]
    have hx_nn : 0 ≤ z s 0 := by linarith [(hx_mem s hs).1]
    dsimp only [L] at hL_160
    linarith
  have h30 : (30 : ℝ) ∈ Icc (0 : ℝ) 30 := right_mem_Icc.mpr hT
  have hK30_le : z 30 1 ≤ p.Keff := by
    have hK_bd := picard_le_of_add_mul_le hT (k := 0.2) (M := 1) (by norm_num)
      (hf_int 1) (hcoord_cont 1)
      (fun r hr ↦ wteTraj_coord_sub_picard p le_rfl hT y hu hη 1 hr)
      (fun τ _ ↦ by
        change wteField p (z τ) (η τ) (1, 1) 1 + 0.2 * z τ 1 ≤ 1
        rw [wteField_one, hγ]; linarith)
    have hK0 : z 0 1 = y 1 := by dsimp only [z]; rw [wteTraj_self]
    have hexp6 : Real.exp (-0.2 * (30 - 0)) ≤ 1 / 27 := by
      have h := exp_neg_le_inv_add_one_pow (x := 2) (y := 6) 3 (by norm_num) (by norm_num)
      simpa only [show -0.2 * ((30 : ℝ) - 0) = -6 by norm_num] using
        h.trans_eq (by norm_num)
    rw [hK0] at hK_bd
    rw [hKeff]
    nlinarith [hK_bd, hy1.1, hy1.2, hexp6, Real.exp_nonneg (-0.2 * ((30 : ℝ) - 0))]
  have hx30_le : z 30 0 ≤ p.Q := by
    have hx_bd := picard_le_of_add_mul_le hT (k := 5.2) (M := p.etaMax) (by norm_num)
      (hf_int 0) (hcoord_cont 0)
      (fun r hr ↦ wteTraj_coord_sub_picard p le_rfl hT y hu hη 0 hr)
      (fun τ hτ ↦ by
        have hηb := (mem_disturbBox_iff p (η τ)).mp
          (((isAdmissibleDisturb_iff p η).mp hη).2 τ hτ.1)
        have hKτ := (hK_mem τ hτ).1
        have hxτ : 0 ≤ z τ 0 := by linarith [(hx_mem τ hτ).1]
        change wteField p (z τ) (η τ) (1, 1) 0 + 5.2 * z τ 0 ≤ p.etaMax
        rw [wteField_zero, hβ]
        nlinarith [hηb.2, hKτ, hxτ])
    have hx0 : z 0 0 = y 0 := by dsimp only [z]; rw [wteTraj_self]
    have hexp156 : Real.exp (-5.2 * (30 - 0)) ≤ 1 / 6241 := by
      have h := exp_neg_le_inv_add_one_pow (x := 78) (y := 156) 2 (by norm_num) (by norm_num)
      simpa only [show -5.2 * ((30 : ℝ) - 0) = -156 by norm_num] using
        h.trans_eq (by norm_num)
    rw [hx0] at hx_bd
    have hterm1 : Real.exp (-5.2 * (30 - 0)) * y 0 ≤ 40 / 6241 := by
      nlinarith [hexp156, hy0.1, hy0.2, Real.exp_nonneg (-5.2 * ((30 : ℝ) - 0))]
    have hterm2 : p.etaMax / 5.2 * (1 - Real.exp (-5.2 * (30 - 0))) ≤ p.etaMax / 5.2 :=
      mul_le_of_le_one_right (div_nonneg p.etaMax_nonneg (by norm_num))
        (by linarith [Real.exp_nonneg (-5.2 * ((30 : ℝ) - 0))])
    linarith [hx_bd, hterm1, hterm2, hQ_bd]
  have hfeas : ∀ s ∈ Icc 0 30, z s ∈ feasibleDomain p := fun s hs ↦ by
    rw [mem_feasibleDomain_iff, hxM, hKM, hEM]
    exact ⟨⟨by linarith [(hx_mem s hs).1], by linarith [(hx_mem s hs).2]⟩,
      ⟨by linarith [(hK_mem s hs).1], by linarith [(hK_mem s hs).2]⟩,
      ⟨hE_nonneg s hs, hE_le s hs⟩⟩
  exact ⟨hfeas, hfeas 30 h30, hx30_le, hK30_le, by rw [hEmin]; exact hE_nonneg 30 h30⟩

private lemma not_mem_nonAnticipativeBRS_thirty_of_etaMax_ge_275 {p : WteParams}
    (hQ : p.Q = 5) (hβ : p.beta = 0.2) (hγ : p.gamma = 0.2)
    (hqM : p.qMax = 1) (hIM : p.IMax = 1) (hη_hi : 27.5 ≤ p.etaMax)
    {y : State3} (hy0 : 0 ≤ y 0) (hy1 : y 1 ≤ 12) :
    y ∉ nonAnticipativeBRS p 30 0 := by
  rintro ⟨_, α, hreach⟩
  have hT : (0 : ℝ) ≤ 30 := by norm_num
  let ηw : ℝ → ℝ := fun _ ↦ p.etaMax
  have hηw : IsAdmissibleDisturb p ηw := isAdmissibleDisturb_const p (etaMax_mem_disturbBox p)
  let u := α ηw
  have hu : IsAdmissibleControl p u := α.admissible ηw hηw
  have htarg := (hreach ηw hηw).2
  have hx30_targ : wteTraj p 0 30 y u ηw 30 0 ≤ 5 := by
    have h := ((mem_targetRegion_iff p _).mp htarg).2.1
    rwa [hQ] at h
  let z := wteTraj p 0 30 y u ηw
  have hz_cont := continuousOn_wteTraj p le_rfl hT y hu hηw
  have hcoord_cont : ∀ i : Fin 3, ContinuousOn (fun τ ↦ z τ i) (Icc 0 30) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp_continuousOn hz_cont
  have hf_int : ∀ i : Fin 3,
      IntegrableOn (fun τ ↦ wteField p (z τ) (ηw τ) (u τ) i) (Icc 0 30) := fun i ↦
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i : State3 →L[ℝ] ℝ).integrable_comp
      (integrableOn_wteField_on_Icc p hT y hu hηw)
  have hK_le_522 : ∀ s ∈ Icc (25 : ℝ) 30, z s 1 ≤ 5.22 := fun s hs ↦ by
    have hs0 : (0 : ℝ) ≤ s := by linarith [hs.1]
    have hK_bd := picard_le_of_add_mul_le hs0 (k := 0.2) (M := 1) (by norm_num)
      ((hf_int 1).mono_set (Icc_subset_Icc_right hs.2))
      ((hcoord_cont 1).mono (Icc_subset_Icc_right hs.2))
      (fun r hr ↦ wteTraj_coord_sub_picard p le_rfl hT y hu hηw 1 ⟨hr.1, hr.2.trans hs.2⟩)
      (fun τ hτ ↦ by
        have hu2 := ((mem_controlBox_iff p (u τ)).mp
          (((isAdmissibleControl_iff p u).mp hu).2 τ hτ.1)).2.2
        rw [hIM] at hu2
        rw [wteField_one, hγ]
        linarith)
    have hK0 : z 0 1 = y 1 := by dsimp only [z]; rw [wteTraj_self]
    have hexp_s : Real.exp (-0.2 * (s - 0)) ≤ 1 / 32 := by
      have hle5 : Real.exp (-0.2 * (s - 0)) ≤ Real.exp (-5) :=
        Real.exp_le_exp.mpr (by linarith [hs.1])
      exact hle5.trans
        ((exp_neg_le_inv_add_one_pow (x := 1) (y := 5) 5 (by norm_num) (by norm_num)).trans_eq
          (by norm_num))
    rw [hK0] at hK_bd
    by_cases hy1_5 : y 1 ≤ 5
    · nlinarith [hK_bd, hy1_5, Real.exp_nonneg (-0.2 * (s - 0))]
    · nlinarith [hK_bd, hy1, hy1_5, hexp_s, Real.exp_nonneg (-0.2 * (s - 0))]
  have hx_nn : ∀ τ ∈ Icc (0 : ℝ) 30, 0 ≤ z τ 0 :=
    wteTraj_zero_nonneg p le_rfl hT hy0 hu hηw
  have hK_nn : ∀ τ ∈ Icc (0 : ℝ) 30, 0 ≤ z τ 1 := fun τ hτ ↦ by
    have hfeas := (hreach ηw hηw).1 τ hτ
    exact ((mem_feasibleDomain_iff p (z τ)).mp hfeas).2.1.1
  have hx30_lo : Real.exp (-5.42 * (30 - 25)) * z 25 0 +
      27.5 / 5.42 * (1 - Real.exp (-5.42 * (30 - 25))) ≤ z 30 0 := by
    refine le_picard_of_le_add_mul (by norm_num : (25 : ℝ) ≤ 30) (by norm_num)
      ((hf_int 0).mono_set (Icc_subset_Icc_left (by norm_num)))
      ((hcoord_cont 0).mono (Icc_subset_Icc_left (by norm_num)))
      (fun r hr ↦ wteTraj_coord_sub_picard p (by norm_num) (by norm_num) y hu hηw 0 hr)
      (fun τ hτ ↦ ?_)
    have hτ0 : τ ∈ Icc (0 : ℝ) 30 := ⟨by linarith [hτ.1], hτ.2⟩
    have hu1 := ((mem_controlBox_iff p (u τ)).mp
      (((isAdmissibleControl_iff p u).mp hu).2 τ hτ0.1)).1
    rw [hqM] at hu1
    have hKτ := hK_le_522 τ hτ
    have hKτ_nn := hK_nn τ hτ0
    have hxτ_nn := hx_nn τ hτ0
    have hqK : (u τ).1 * z τ 1 ≤ 5.22 := by nlinarith [hu1.1, hu1.2, hKτ, hKτ_nn]
    change 27.5 ≤ wteField p (z τ) p.etaMax (u τ) 0 + 5.42 * z τ 0
    rw [wteField_zero, hβ]
    nlinarith [hη_hi, hqK, hxτ_nn]
  have hexp271 : Real.exp (-5.42 * (30 - 25)) ≤ 1 / 196 := by
    have hle26 : Real.exp (-5.42 * ((30 : ℝ) - 25)) ≤ Real.exp (-26) :=
      Real.exp_le_exp.mpr (by norm_num)
    exact hle26.trans
      ((exp_neg_le_inv_add_one_pow (x := 13) (y := 26) 2 (by norm_num) (by norm_num)).trans_eq
        (by norm_num))
  have hz25_nn : 0 ≤ z 25 0 := hx_nn 25 ⟨by norm_num, by norm_num⟩
  have hgt5 : 5 < z 30 0 := by
    nlinarith [hx30_lo, hexp271, hz25_nn, Real.exp_nonneg (-5.42 * ((30 : ℝ) - 25))]
  linarith

end BarrierMachinery

/-! #### 4.1 Positive Reachability in Scenario 1 (`Q = 5`, `η ≡ 25`) -/

private lemma mem_openLoopBRS_scenario1_of_bounds {y : State3}
    (hy0 : y 0 ∈ Icc 0.5 40) (hy1 : y 1 ∈ Icc 5 20)
    (hy2_lo : 0 ≤ y 2) (hy2_hi : y 2 ≤ 160) (hL0 : y 2 + 0.8 * y 0 ≤ 160) :
    y ∈ openLoopBRS scenario1Params 30 0 :=
  mem_openLoopBRS_thirty_of_full_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by change (12 : ℝ) ≤ 25; norm_num) (by change (25 : ℝ) ≤ 40; norm_num)
    (by change (40 : ℝ) / 6241 + 25 / 5.2 ≤ 5; norm_num)
    hy0 hy1 hy2_lo hy2_hi hL0

/-- `stateTable3A` (`(40, 10, 0)`) lies in `openLoopBRS scenario1Params 30 0`. -/
theorem stateTable3A_mem_openLoopBRS_scenario1 :
    stateTable3A ∈ openLoopBRS scenario1Params 30 0 := by
  refine mem_openLoopBRS_scenario1_of_bounds ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stateTable3A_def, mkState3_zero, mkState3_one, mkState3_two, mem_Icc] <;> norm_num

/-- `stateTable3A` (`(40, 10, 0)`) lies in `nonAnticipativeBRS scenario1Params 30 0`. -/
theorem stateTable3A_mem_nonAnticipativeBRS_scenario1 :
    stateTable3A ∈ nonAnticipativeBRS scenario1Params 30 0 :=
  openLoopBRS_subset_nonAnticipativeBRS scenario1Params 30 0
    stateTable3A_mem_openLoopBRS_scenario1

/-- `stateTable3B` (`(5, 12, 0)`) lies in `openLoopBRS scenario1Params 30 0`. -/
theorem stateTable3B_mem_openLoopBRS_scenario1 :
    stateTable3B ∈ openLoopBRS scenario1Params 30 0 := by
  refine mem_openLoopBRS_scenario1_of_bounds ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stateTable3B_def, mkState3_zero, mkState3_one, mkState3_two, mem_Icc] <;> norm_num

/-- `stateTable3B` (`(5, 12, 0)`) lies in `nonAnticipativeBRS scenario1Params 30 0`. -/
theorem stateTable3B_mem_nonAnticipativeBRS_scenario1 :
    stateTable3B ∈ nonAnticipativeBRS scenario1Params 30 0 :=
  openLoopBRS_subset_nonAnticipativeBRS scenario1Params 30 0
    stateTable3B_mem_openLoopBRS_scenario1

/-- `stateTable3C` (`(35, 20, 0)`) lies in `openLoopBRS scenario1Params 30 0`. -/
theorem stateTable3C_mem_openLoopBRS_scenario1 :
    stateTable3C ∈ openLoopBRS scenario1Params 30 0 := by
  refine mem_openLoopBRS_scenario1_of_bounds ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stateTable3C_def, mkState3_zero, mkState3_one, mkState3_two, mem_Icc] <;> norm_num

/-- `stateTable3C` (`(35, 20, 0)`) lies in `nonAnticipativeBRS scenario1Params 30 0`. -/
theorem stateTable3C_mem_nonAnticipativeBRS_scenario1 :
    stateTable3C ∈ nonAnticipativeBRS scenario1Params 30 0 :=
  openLoopBRS_subset_nonAnticipativeBRS scenario1Params 30 0
    stateTable3C_mem_openLoopBRS_scenario1

/-- `stateSec46Init` (`(10, 5, 50)`) lies in `openLoopBRS scenario1Params 30 0`. -/
theorem stateSec46Init_mem_openLoopBRS_scenario1 :
    stateSec46Init ∈ openLoopBRS scenario1Params 30 0 := by
  refine mem_openLoopBRS_scenario1_of_bounds ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stateSec46Init_def, mkState3_zero, mkState3_one, mkState3_two, mem_Icc] <;> norm_num

/-- `stateSec46Init` (`(10, 5, 50)`) lies in `nonAnticipativeBRS scenario1Params 30 0`. -/
theorem stateSec46Init_mem_nonAnticipativeBRS_scenario1 :
    stateSec46Init ∈ nonAnticipativeBRS scenario1Params 30 0 :=
  openLoopBRS_subset_nonAnticipativeBRS scenario1Params 30 0
    stateSec46Init_mem_openLoopBRS_scenario1

/-- `stateSec46Scen2` (`(40, 12, 0)`) lies in `openLoopBRS scenario1Params 30 0`. -/
theorem stateSec46Scen2_mem_openLoopBRS_scenario1 :
    stateSec46Scen2 ∈ openLoopBRS scenario1Params 30 0 := by
  refine mem_openLoopBRS_scenario1_of_bounds ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stateSec46Scen2_def, mkState3_zero, mkState3_one, mkState3_two, mem_Icc] <;> norm_num

/-- `stateSec46Scen2` (`(40, 12, 0)`) lies in `nonAnticipativeBRS scenario1Params 30 0`. -/
theorem stateSec46Scen2_mem_nonAnticipativeBRS_scenario1 :
    stateSec46Scen2 ∈ nonAnticipativeBRS scenario1Params 30 0 :=
  openLoopBRS_subset_nonAnticipativeBRS scenario1Params 30 0
    stateSec46Scen2_mem_openLoopBRS_scenario1

/-! #### 4.2 Strict Contraction Under Inflow Uncertainty (`Q = 5`) -/

/-- Under `scenario2Params` (`η ∈ [22.5, 27.5]`, `Q = 5`), `stateSec46Init` (`(10, 5, 50)`) does
not belong to `nonAnticipativeBRS scenario2Params 30 0`. -/
theorem stateSec46Init_not_mem_nonAnticipativeBRS_scenario2 :
    stateSec46Init ∉ nonAnticipativeBRS scenario2Params 30 0 :=
  not_mem_nonAnticipativeBRS_thirty_of_etaMax_ge_275 rfl rfl rfl rfl rfl
    (by change (27.5 : ℝ) ≤ 27.5; norm_num)
    (by simp only [stateSec46Init_def, mkState3_zero]; norm_num)
    (by simp only [stateSec46Init_def, mkState3_one]; norm_num)

/-- Under `scenario2Params` (`η ∈ [22.5, 27.5]`, `Q = 5`), `stateSec46Init` (`(10, 5, 50)`) does
not belong to `openLoopBRS scenario2Params 30 0`. -/
theorem stateSec46Init_not_mem_openLoopBRS_scenario2 :
    stateSec46Init ∉ openLoopBRS scenario2Params 30 0 := fun h ↦
  stateSec46Init_not_mem_nonAnticipativeBRS_scenario2
    (openLoopBRS_subset_nonAnticipativeBRS scenario2Params 30 0 h)

/-- Under `scenario2Params` (`η ∈ [22.5, 27.5]`, `Q = 5`), `stateSec46Scen2` (`(40, 12, 0)`) does
not belong to `nonAnticipativeBRS scenario2Params 30 0`. -/
theorem stateSec46Scen2_not_mem_nonAnticipativeBRS_scenario2 :
    stateSec46Scen2 ∉ nonAnticipativeBRS scenario2Params 30 0 :=
  not_mem_nonAnticipativeBRS_thirty_of_etaMax_ge_275 rfl rfl rfl rfl rfl
    (by change (27.5 : ℝ) ≤ 27.5; norm_num)
    (by simp only [stateSec46Scen2_def, mkState3_zero]; norm_num)
    (by simp only [stateSec46Scen2_def, mkState3_one]; norm_num)

/-- Under `scenario2Params` (`η ∈ [22.5, 27.5]`, `Q = 5`), `stateSec46Scen2` (`(40, 12, 0)`) does
not belong to `openLoopBRS scenario2Params 30 0`. -/
theorem stateSec46Scen2_not_mem_openLoopBRS_scenario2 :
    stateSec46Scen2 ∉ openLoopBRS scenario2Params 30 0 := fun h ↦
  stateSec46Scen2_not_mem_nonAnticipativeBRS_scenario2
    (openLoopBRS_subset_nonAnticipativeBRS scenario2Params 30 0 h)

/-- Under `scenario3Params` (`η ∈ [12, 40]`, `Q = 5`), `stateTable3B` (`(5, 12, 0)`) does not
belong to `nonAnticipativeBRS scenario3Params 30 0`. -/
theorem stateTable3B_not_mem_nonAnticipativeBRS_scenario3 :
    stateTable3B ∉ nonAnticipativeBRS scenario3Params 30 0 :=
  not_mem_nonAnticipativeBRS_thirty_of_etaMax_ge_275 rfl rfl rfl rfl rfl
    (by change (27.5 : ℝ) ≤ 40; norm_num)
    (by simp only [stateTable3B_def, mkState3_zero]; norm_num)
    (by simp only [stateTable3B_def, mkState3_one]; norm_num)

/-- Under `scenario3Params` (`η ∈ [12, 40]`, `Q = 5`), `stateTable3B` (`(5, 12, 0)`) does not
belong to `openLoopBRS scenario3Params 30 0`. -/
theorem stateTable3B_not_mem_openLoopBRS_scenario3 :
    stateTable3B ∉ openLoopBRS scenario3Params 30 0 := fun h ↦
  stateTable3B_not_mem_nonAnticipativeBRS_scenario3
    (openLoopBRS_subset_nonAnticipativeBRS scenario3Params 30 0 h)

/-- Strict contraction `openLoopBRS scenario2Params 30 0 ⊂ openLoopBRS scenario1Params 30 0` under
widening of inflow uncertainty from `{25}` to `[22.5, 27.5]`. -/
theorem openLoopBRS_scenario2_ssubset_scenario1 :
    openLoopBRS scenario2Params 30 0 ⊂ openLoopBRS scenario1Params 30 0 :=
  ssubset_of_subset_not_subset (openLoopBRS_scenario2_subset_scenario1 30 0) fun hsub ↦
    stateSec46Init_not_mem_openLoopBRS_scenario2 (hsub stateSec46Init_mem_openLoopBRS_scenario1)

/-- Strict contraction `nonAnticipativeBRS scenario2Params 30 0 ⊂
nonAnticipativeBRS scenario1Params 30 0` under widening of inflow uncertainty from `{25}` to
`[22.5, 27.5]`. -/
theorem nonAnticipativeBRS_scenario2_ssubset_scenario1 :
    nonAnticipativeBRS scenario2Params 30 0 ⊂ nonAnticipativeBRS scenario1Params 30 0 :=
  ssubset_of_subset_not_subset (nonAnticipativeBRS_scenario2_subset_scenario1 30 0) fun hsub ↦
    stateSec46Init_not_mem_nonAnticipativeBRS_scenario2
      (hsub stateSec46Init_mem_nonAnticipativeBRS_scenario1)

/-! #### 4.3 Robust Reachability Across All Scenarios Under `Q = 15` (`table2WideParams`) -/

private lemma mem_openLoopBRS_table2WideScenario3_of_bounds {y : State3}
    (hy0 : y 0 ∈ Icc 0.5 40) (hy1 : y 1 ∈ Icc 5 20)
    (hy2_lo : 0 ≤ y 2) (hy2_hi : y 2 ≤ 160) (hL0 : y 2 + 0.8 * y 0 ≤ 160) :
    y ∈ openLoopBRS table2WideScenario3Params 30 0 :=
  mem_openLoopBRS_thirty_of_full_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by change (12 : ℝ) ≤ 12; norm_num) (by change (40 : ℝ) ≤ 40; norm_num)
    (by change (40 : ℝ) / 6241 + 40 / 5.2 ≤ 15; norm_num)
    hy0 hy1 hy2_lo hy2_hi hL0

/-- Open-loop BRS contraction from `table2WideParams` (`[22.5, 27.5]`) to
`table2WideScenario3Params` (`[12, 40]`). -/
theorem openLoopBRS_table2WideScenario3_subset_table2Wide (T t : ℝ) :
    openLoopBRS table2WideScenario3Params T t ⊆ openLoopBRS table2WideParams T t := by
  rw [table2WideScenario3Params_def]
  exact openLoopBRS_withEta_subset table2WideParams (by norm_num) (by norm_num)
    (by change (12 : ℝ) ≤ 22.5; norm_num) (by change (27.5 : ℝ) ≤ 40; norm_num) T t

/-- Open-loop BRS contraction from `table2WideScenario1Params` (`[25, 25]`) to
`table2WideParams` (`[22.5, 27.5]`). -/
theorem openLoopBRS_table2Wide_subset_table2WideScenario1 (T t : ℝ) :
    openLoopBRS table2WideParams T t ⊆ openLoopBRS table2WideScenario1Params T t :=
  openLoopBRS_subset_of_disturbBox_subset T t
    (by
      rw [table2WideScenario1Params_def, disturbBox_withEta, disturbBox_def]
      exact Icc_subset_Icc (by change (22.5 : ℝ) ≤ 25; norm_num)
        (by change (25 : ℝ) ≤ 27.5; norm_num))
    rfl rfl rfl rfl

/-- `stateTable3A` (`(40, 10, 0)`) lies in `openLoopBRS table2WideScenario3Params 30 0`. -/
theorem stateTable3A_mem_openLoopBRS_table2WideScenario3 :
    stateTable3A ∈ openLoopBRS table2WideScenario3Params 30 0 := by
  refine mem_openLoopBRS_table2WideScenario3_of_bounds ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stateTable3A_def, mkState3_zero, mkState3_one, mkState3_two, mem_Icc] <;> norm_num

/-- `stateTable3B` (`(5, 12, 0)`) lies in `openLoopBRS table2WideScenario3Params 30 0`. -/
theorem stateTable3B_mem_openLoopBRS_table2WideScenario3 :
    stateTable3B ∈ openLoopBRS table2WideScenario3Params 30 0 := by
  refine mem_openLoopBRS_table2WideScenario3_of_bounds ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stateTable3B_def, mkState3_zero, mkState3_one, mkState3_two, mem_Icc] <;> norm_num

/-- `stateTable3C` (`(35, 20, 0)`) lies in `openLoopBRS table2WideScenario3Params 30 0`. -/
theorem stateTable3C_mem_openLoopBRS_table2WideScenario3 :
    stateTable3C ∈ openLoopBRS table2WideScenario3Params 30 0 := by
  refine mem_openLoopBRS_table2WideScenario3_of_bounds ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stateTable3C_def, mkState3_zero, mkState3_one, mkState3_two, mem_Icc] <;> norm_num

/-- `stateSec46Init` (`(10, 5, 50)`) lies in `openLoopBRS table2WideScenario3Params 30 0`. -/
theorem stateSec46Init_mem_openLoopBRS_table2WideScenario3 :
    stateSec46Init ∈ openLoopBRS table2WideScenario3Params 30 0 := by
  refine mem_openLoopBRS_table2WideScenario3_of_bounds ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stateSec46Init_def, mkState3_zero, mkState3_one, mkState3_two, mem_Icc] <;> norm_num

/-- `stateSec46Scen2` (`(40, 12, 0)`) lies in `openLoopBRS table2WideScenario3Params 30 0`. -/
theorem stateSec46Scen2_mem_openLoopBRS_table2WideScenario3 :
    stateSec46Scen2 ∈ openLoopBRS table2WideScenario3Params 30 0 := by
  refine mem_openLoopBRS_table2WideScenario3_of_bounds ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stateSec46Scen2_def, mkState3_zero, mkState3_one, mkState3_two, mem_Icc] <;> norm_num

/-- `stateSec46Scen2` (`(40, 12, 0)`) lies in `openLoopBRS table2WideParams 30 0` and
`openLoopBRS table2WideScenario1Params 30 0`. -/
theorem stateSec46Scen2_mem_openLoopBRS_table2Wide :
    stateSec46Scen2 ∈ openLoopBRS table2WideParams 30 0 ∧
      stateSec46Scen2 ∈ openLoopBRS table2WideScenario1Params 30 0 := by
  have h2 := openLoopBRS_table2WideScenario3_subset_table2Wide 30 0
    stateSec46Scen2_mem_openLoopBRS_table2WideScenario3
  exact ⟨h2, openLoopBRS_table2Wide_subset_table2WideScenario1 30 0 h2⟩

/-- `stateTable3B` (`(5, 12, 0)`) lies in `openLoopBRS table2WideParams 30 0` and
`openLoopBRS table2WideScenario1Params 30 0`. -/
theorem stateTable3B_mem_openLoopBRS_table2Wide :
    stateTable3B ∈ openLoopBRS table2WideParams 30 0 ∧
      stateTable3B ∈ openLoopBRS table2WideScenario1Params 30 0 := by
  have h2 := openLoopBRS_table2WideScenario3_subset_table2Wide 30 0
    stateTable3B_mem_openLoopBRS_table2WideScenario3
  exact ⟨h2, openLoopBRS_table2Wide_subset_table2WideScenario1 30 0 h2⟩

/-! #### 4.4 Energy-Ceiling Obstruction on `table2Params` (`EMax = 50`, `T = 30`) -/

/-- On `table2Params` (`EMax = 50`, `Q = 15`, `η ∈ [22.5, 27.5]`), `stateTable3A` (`(40, 10, 0)`)
does not belong to `nonAnticipativeBRS table2Params 30 0`: under constant inflow `η ≡ 27.5`, the
linear conservation law `(E + 0.8 x)' = 0.8 η - 0.2 (E + 0.8 x) - 0.2 K` forces `E(30) > 50`
whenever `x(30) ≤ 15`. -/
theorem table2Params_T30_stateTable3A_not_mem_nonAnticipativeBRS :
    stateTable3A ∉ nonAnticipativeBRS table2Params 30 0 := by
  rintro ⟨_, α, hreach⟩
  have hT : (0 : ℝ) ≤ 30 := by norm_num
  have hEM : table2Params.EMax = 50 := rfl; have hQ : table2Params.Q = 15 := rfl
  have hβ : table2Params.beta = 0.2 := rfl; have hγ : table2Params.gamma = 0.2 := rfl
  have hμ : table2Params.mu = 0.8 := rfl; have hα : table2Params.alpha = 0.2 := rfl
  have hαK : table2Params.alphaK = 0.2 := rfl; have hIM : table2Params.IMax = 1 := rfl
  have hηmax : table2Params.etaMax = 27.5 := rfl
  let ηw : ℝ → ℝ := fun _ ↦ table2Params.etaMax
  have hηw : IsAdmissibleDisturb table2Params ηw :=
    isAdmissibleDisturb_const table2Params (etaMax_mem_disturbBox table2Params)
  let u := α ηw
  have hu : IsAdmissibleControl table2Params u := α.admissible ηw hηw
  let z := wteTraj table2Params 0 30 stateTable3A u ηw
  have h30 : (30 : ℝ) ∈ Icc (0 : ℝ) 30 := right_mem_Icc.mpr hT
  have hE30_le : z 30 2 ≤ 50 := by
    have h := ((mem_feasibleDomain_iff table2Params (z 30)).mp ((hreach ηw hηw).1 30 h30)).2.2.2
    rwa [hEM] at h
  have hx30_le : z 30 0 ≤ 15 := by
    have h := ((mem_targetRegion_iff table2Params (z 30)).mp (hreach ηw hηw).2).2.1
    rwa [hQ] at h
  have hK_mem : ∀ s ∈ Icc 0 30, z s 1 ∈ Icc 0 10 :=
    wteTraj_one_mem_Icc_of_bounds table2Params le_rfl hT
      ⟨by simp only [stateTable3A_def, mkState3_one]; norm_num,
        by simp only [stateTable3A_def, mkState3_one]; norm_num⟩ hu hηw fun τ hτ ↦ by
        have hu2 := ((mem_controlBox_iff table2Params (u τ)).mp
          (((isAdmissibleControl_iff table2Params u).mp hu).2 τ hτ.1)).2
        rw [hIM] at hu2; rw [hγ]; exact ⟨by linarith [hu2.1], by linarith [hu2.2]⟩
  have hz_cont := continuousOn_wteTraj table2Params le_rfl hT stateTable3A hu hηw
  have hcoord_cont : ∀ i : Fin 3, ContinuousOn (fun τ ↦ z τ i) (Icc 0 30) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp_continuousOn hz_cont
  have hf_int : ∀ i : Fin 3,
      IntegrableOn (fun τ ↦ wteField table2Params (z τ) (ηw τ) (u τ) i) (Icc 0 30) := fun i ↦
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i : State3 →L[ℝ] ℝ).integrable_comp
      (integrableOn_wteField_on_Icc table2Params hT stateTable3A hu hηw)
  let L : ℝ → ℝ := fun τ ↦ z τ 2 + 0.8 * z τ 0
  let fL : ℝ → ℝ := fun τ ↦
    wteField table2Params (z τ) (ηw τ) (u τ) 2 +
      0.8 * wteField table2Params (z τ) (ηw τ) (u τ) 0
  have hL_lo : Real.exp (-0.2 * (30 - 0)) * L 0 +
      20 / 0.2 * (1 - Real.exp (-0.2 * (30 - 0))) ≤ L 30 := by
    refine le_picard_of_le_add_mul (f := fL) (w := L) hT (by norm_num)
      ((hf_int 2).add ((hf_int 0).const_mul 0.8))
      ((hcoord_cont 2).add ((hcoord_cont 0).const_mul 0.8))
      (fun r hr ↦ ?_) (fun τ hτ ↦ ?_)
    · have h2 := wteTraj_coord_sub_picard table2Params le_rfl hT stateTable3A hu hηw 2 hr
      have h0 := wteTraj_coord_sub_picard table2Params le_rfl hT stateTable3A hu hηw 0 hr
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hf_int 2).mono_set (Icc_subset_Icc_right hr.2))
      have hi0 := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hf_int 0).mono_set (Icc_subset_Icc_right hr.2))
      dsimp only [L, fL]
      rw [intervalIntegral.integral_add hi2 (hi0.const_mul 0.8),
        intervalIntegral.integral_const_mul]
      linarith
    · have hKτ := (hK_mem τ hτ).2
      have hid_τ : fL τ + 0.2 * L τ = 0.8 * table2Params.etaMax - 0.2 * z τ 1 := by
        dsimp only [L, fL, z, ηw]; rw [wteField_two, wteField_zero, hμ, hα, hαK, hβ]; ring
      rw [hid_τ, hηmax]; linarith
  have hL0 : L 0 = 32 := by
    dsimp only [L, z]; rw [wteTraj_self, stateTable3A_def, mkState3_zero, mkState3_two]; norm_num
  have hexp6 : Real.exp (-0.2 * (30 - 0)) ≤ 1 / 27 := by
    have h := exp_neg_le_inv_add_one_pow (x := 2) (y := 6) 3 (by norm_num) (by norm_num)
    simpa only [show -0.2 * ((30 : ℝ) - 0) = -6 by norm_num] using h.trans_eq (by norm_num)
  have hL30_gt : 97 ≤ L 30 := by
    rw [hL0] at hL_lo; nlinarith [hL_lo, hexp6, Real.exp_nonneg (-0.2 * ((30 : ℝ) - 0))]
  dsimp only [L] at hL30_gt; linarith

/-- On `table2Params` (`EMax = 50`), `stateTable3A` (`(40, 10, 0)`) does not belong to
`openLoopBRS table2Params 30 0`. -/
theorem table2Params_T30_stateTable3A_not_mem_openLoopBRS :
    stateTable3A ∉ openLoopBRS table2Params 30 0 := fun h ↦
  table2Params_T30_stateTable3A_not_mem_nonAnticipativeBRS
    (openLoopBRS_subset_nonAnticipativeBRS table2Params 30 0 h)

/-- Robust minimum-time bounds (`robustMinTime ≤ 30`) for the three Table 3 initial states
under `scenario1Params` (`η ≡ 25`, `Q = 5`). -/
theorem table3_robustMinTime_le_thirty :
    robustMinTime scenario1Params stateTable3A ≤ ENNReal.ofReal 30 ∧
      robustMinTime scenario1Params stateTable3B ≤ ENNReal.ofReal 30 ∧
      robustMinTime scenario1Params stateTable3C ≤ ENNReal.ofReal 30 :=
  ⟨robustMinTime_le_of_mem_openLoopBRS scenario1Params (by norm_num)
      stateTable3A_mem_openLoopBRS_scenario1,
   robustMinTime_le_of_mem_openLoopBRS scenario1Params (by norm_num)
      stateTable3B_mem_openLoopBRS_scenario1,
   robustMinTime_le_of_mem_openLoopBRS scenario1Params (by norm_num)
      stateTable3C_mem_openLoopBRS_scenario1⟩

end Papers.arxiv_2510_11396
