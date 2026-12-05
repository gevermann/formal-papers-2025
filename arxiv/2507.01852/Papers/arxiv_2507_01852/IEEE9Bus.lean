/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, Koto Omiloli, Ayobami
   Olajube, Olugbenga Anubi, "Predictive Energy Management for Mitigating Load Altering Attacks
   for Islanded Microgrids Using Battery Energy Storage Systems", arXiv:2507.01852,
   https://arxiv.org/abs/2507.01852. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_01852.BatteryMicrogrid
public import Papers.arxiv_2507_01852.GeneratorControl
public import Papers.arxiv_2507_01852.GeneratorPrimeMover
public import Papers.arxiv_2507_01852.LoadSlidingMode
public import Papers.arxiv_2507_01852.PredictiveMPC
public import Papers.arxiv_2507_01852.Preliminaries

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# Modified IEEE 9-Bus Benchmark and LAA Mitigation Analysis

Formalization of Section 5 of Vedula–Omiloli–Olajube–Anubi (`arXiv:2507.01852`): the modified
IEEE 9-bus islanded microgrid benchmark parameters, synchronous mechanical-speed comparison,
active-power vs MPC capacity analysis, 3-source 5-step economic-dispatch MPC instantiation,
closed-form two-generator economic dispatch, tracking-RMSE growth without battery storage,
exact LAA spike mitigation with identical generator sharing, and unified benchmark witnesses.

## Main declarations

- `Papers.arxiv_2507_01852.ieee9LoadParams`,
  `Papers.arxiv_2507_01852.isPosLoadParams_ieee9`: IEEE 9-bus load parameters.
- `Papers.arxiv_2507_01852.ieee9SyncMechSpeed`,
  `Papers.arxiv_2507_01852.ieee9SyncMechSpeed_ne_reported`,
  `Papers.arxiv_2507_01852.ieee9SyncMechSpeed_mem_Ioo`,
  `Papers.arxiv_2507_01852.ieee9SyncMechSpeed_sub_reported_gt`,
  `Papers.arxiv_2507_01852.ieee9_reported_elecSpeed_sub_gt`: synchronous speed analysis.
- `Papers.arxiv_2507_01852.ieee9GridVoltage`, `Papers.arxiv_2507_01852.ieee9LoadRef1`,
  `Papers.arxiv_2507_01852.ieee9LoadRef2`,
  `Papers.arxiv_2507_01852.ieee9_loadActivePower_sum`: nominal bus voltage and load powers.
- `Papers.arxiv_2507_01852.ieee9MPCParams`,
  `Papers.arxiv_2507_01852.isPosMPCParams_ieee9`,
  `Papers.arxiv_2507_01852.ieee9MPC_cost_eq`,
  `Papers.arxiv_2507_01852.ieee9MPC_pLoadTotal_mem_Icc_of_feasible`,
  `Papers.arxiv_2507_01852.ieee9MPC_feasibleSet_eq_empty_at_96`,
  `Papers.arxiv_2507_01852.ieee9MPC_nonempty_of_const_dispatch`,
  `Papers.arxiv_2507_01852.ieee9MPC_isPolytope_and_existsUnique_opt`: IEEE 9-bus 3-source
  5-step MPC polytope feasibility, capacity bounds, and unique global optimality.
- `Papers.arxiv_2507_01852.ieee9GenPairCost`,
  `Papers.arxiv_2507_01852.ieee9GenPairCost_eq_sq_add`,
  `Papers.arxiv_2507_01852.powerTrackingResidual`,
  `Papers.arxiv_2507_01852.powerTrackingRMSE`,
  `Papers.arxiv_2507_01852.laa_without_battery_rmse_strictMonoOn`,
  `Papers.arxiv_2507_01852.laa_with_battery_zero_tracking_error`: two-generator economic
  dispatch and LAA RMSE mitigation analysis.
- `Papers.arxiv_2507_01852.ieee9_laa_50_percent_mpc_witness`,
  `Papers.arxiv_2507_01852.ieee9_unified_benchmark_witness`,
  `Papers.arxiv_2507_01852.ieee9_full_system_witness`: 50% LAA spike mitigation and unified
  multi-module IEEE 9-bus non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2507.01852`, Section 5
  `\label{sec:realtime_sim_laa}`, lines 347–417):
  - Line 364: benchmark load parameters (`ieee9LoadParams`), battery parameters
    (`benchmarkBatteryParams`), microgrid parameters (`benchmarkMicrogridParams`), synchronous
    mechanical speed (`ieee9SyncMechSpeed`), regulated 12 kV bus voltage (`ieee9GridVoltage`),
    and load current references `[6, 0]` and `[10, 0]` (`ieee9LoadRef1`, `ieee9LoadRef2`).
  - Line 389: 3-source 5-step MPC ratings, box limits, battery ramping limit, and stage costs
    (`ieee9MPCParams`, `ieee9MPC_cost_eq`, `ieee9GenPairCost`). Note that Section 5 specifies
    `T_s = 1` s, `Q_b = 25` AHr, and `v_c = 12` kV in pure numeric form; generator ramping limits
    and initial/bounded SoC values (`sInit`, `sMin`, `sMax`, `rGen1`, `rGen2`) are left as
    explicit parameters in `ieee9MPCParams`.
  - Lines 398–417: RMSE growth under 10%–50% LAA without battery storage, 50% LAA spike
    mitigation with identical generator power sharing (`laa_without_battery_rmse_strictMonoOn`,
    `laa_with_battery_zero_tracking_error`, `ieee9_laa_50_percent_mpc_witness`).

## Formalization Notes

- **Section 5 synchronous mechanical speed at 60 Hz (line 364 vs Section 3.1 line 119)**:
  Section 3.1 gives `ω_{m_r} = 4π · 60 / z`, while Section 5 specifies `f = 60` Hz "equivalent
  to `94.4` rad/s" without listing `z`. No integer pole count `z` satisfies `4π · 60 / z = 94.4`
  (`ieee9SyncMechSpeed_ne_reported`), and solving `4π · 60 / z ≈ 94.4` yields `z ≈ 7.987`, so
  the nearest even pole count is `z = 8` giving `30π ∈ (94.24, 94.25)` rad/s
  (`ieee9SyncMechSpeed_mem_Ioo`), differing by `> 0.15` rad/s mechanically and `> 0.6` rad/s
  electrically (`ieee9SyncMechSpeed_sub_reported_gt`, `ieee9_reported_elecSpeed_sub_gt`).
- **Section 5 load power vs MPC generation-battery capacity (lines 364 and 389)**:
  Evaluating `loadActivePower` at the stated `12` kV grid voltage and `[6, 0]` / `[10, 0]` kA
  references gives `36 + 60 = 96` MW (`ieee9_loadActivePower_sum`), whereas the stated MPC
  ratings `(24, 22, 10)` MW with 95% upper bounds give maximum total dispatch `22.8 + 20.9 + 9.5`
  `= 53.2` MW, rendering `mpcFeasibleSet` empty for `pLoadTotal = 96`
  (`ieee9MPC_feasibleSet_eq_empty_at_96`).
- **Section 3.4 vs Section 4–5 power balance sign convention (line 327 vs line 337 & line 389)**:
  Section 3.4 writes `p_g + p_L + p_b = 0` (`IsPowerBalanced`), whereas Section 4–5 writes
  `∑ p_i = ∑ p̂_L` with battery discharging positive and charging negative; the two conventions
  match under `pLoad ↔ -p_L` (`ieee9_powerBalance_sign_bridge`).
-/

@[expose] public section

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_01852

/-! ### 1. Modified IEEE 9-Bus Physical Parameters and Synchronous Speed -/

section BenchmarkPhysicalParams

/-- AC power load electrical parameters (`rL = 0.3`, `lL = 0.03`) for the modified IEEE 9-bus
benchmark. -/
def ieee9LoadParams : LoadParams where
  rL := 0.3
  lL := 0.03

/-- Definitional unfolding of `ieee9LoadParams`. -/
theorem ieee9LoadParams_def : ieee9LoadParams = { rL := 0.3, lL := 0.03 } := rfl

/-- Evaluation of `ieee9LoadParams.rL`. -/
@[simp, grind =]
theorem ieee9LoadParams_rL : ieee9LoadParams.rL = 0.3 := rfl

/-- Evaluation of `ieee9LoadParams.lL`. -/
@[simp, grind =]
theorem ieee9LoadParams_lL : ieee9LoadParams.lL = 0.03 := rfl

/-- Positivity of `ieee9LoadParams`. -/
theorem isPosLoadParams_ieee9 : IsPosLoadParams ieee9LoadParams := by
  rw [isPosLoadParams_iff, ieee9LoadParams_rL, ieee9LoadParams_lL]
  norm_num

/-- Consistency of `ieee9LoadParams` with the load branch of `benchmarkMicrogridParams`. -/
theorem ieee9LoadParams_eq_microgrid :
    ieee9LoadParams.rL = benchmarkMicrogridParams.rL ∧
      ieee9LoadParams.lL = benchmarkMicrogridParams.lL := by
  have hr : benchmarkMicrogridParams.rL = 0.3 := rfl
  have hl : benchmarkMicrogridParams.lL = 0.03 := rfl
  exact ⟨by rw [ieee9LoadParams_rL, hr], by rw [ieee9LoadParams_lL, hl]⟩

/-- Synchronous mechanical speed `ω_mr = 4π · 60 / z` for a `z`-pole generator at `60` Hz. -/
noncomputable def ieee9SyncMechSpeed (z : ℕ) : ℝ :=
  4 * Real.pi * 60 / (z : ℝ)

/-- Definitional unfolding of `ieee9SyncMechSpeed`. -/
theorem ieee9SyncMechSpeed_def (z : ℕ) :
    ieee9SyncMechSpeed z = 4 * Real.pi * 60 / (z : ℝ) := rfl

/-- Evaluation of `ieee9SyncMechSpeed`. -/
@[simp, grind =]
theorem ieee9SyncMechSpeed_apply (z : ℕ) :
    ieee9SyncMechSpeed z = 4 * Real.pi * 60 / (z : ℝ) := rfl

/-- For `z = 8` poles (`benchmarkMicrogridParams.z`), the synchronous mechanical speed equals
`30 * π`. -/
theorem ieee9SyncMechSpeed_eight :
    ieee9SyncMechSpeed benchmarkMicrogridParams.z = 30 * Real.pi := by
  have hz : benchmarkMicrogridParams.z = 8 := rfl
  rw [ieee9SyncMechSpeed_apply, hz]
  norm_num
  ring

/-- Exact interval containment `30 * π ∈ (94.24, 94.25)` rad/s for the synchronous mechanical
speed at `z = 8`. -/
theorem ieee9SyncMechSpeed_mem_Ioo :
    ieee9SyncMechSpeed benchmarkMicrogridParams.z ∈ Set.Ioo (94.24 : ℝ) 94.25 := by
  rw [ieee9SyncMechSpeed_eight]
  exact ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4]⟩

/-- Discrepancy exceeding `0.15` rad/s between `30 * π` and the reported `94.4` rad/s speed. -/
theorem ieee9SyncMechSpeed_sub_reported_gt :
    0.15 < |ieee9SyncMechSpeed benchmarkMicrogridParams.z - 94.4| := by
  rw [ieee9SyncMechSpeed_eight]
  have hlt : 30 * Real.pi - 94.4 < -0.15 := by linarith [Real.pi_lt_d4]
  rw [abs_of_neg (by linarith)]
  linarith

/-- Corresponding electrical angular speed discrepancy exceeding `0.6` rad/s at `94.4` rad/s vs
`2 * π * 60` rad/s for `z = 8`. -/
theorem ieee9_reported_elecSpeed_sub_gt :
    0.6 < |elecSpeed benchmarkMicrogridParams 94.4 - 2 * Real.pi * 60| := by
  have hz : benchmarkMicrogridParams.z = 8 := rfl
  rw [elecSpeed_apply, hz]
  have hgt : 0.6 < (8 : ℝ) * 94.4 / 2 - 2 * Real.pi * 60 := by
    linarith [Real.pi_lt_d4]
  rw [abs_of_pos (by linarith)]
  exact hgt

/-- No natural pole count `z` satisfies `4π · 60 / z = 94.4` exactly. -/
theorem ieee9SyncMechSpeed_ne_reported (z : ℕ) : ieee9SyncMechSpeed z ≠ 94.4 := by
  rw [ieee9SyncMechSpeed_apply]
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · norm_num
  · have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
    intro heq
    have hmul : 240 * Real.pi = 94.4 * (z : ℝ) := by
      rw [div_eq_iff hz_pos.ne'] at heq
      linarith
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hz_lo : (7 : ℝ) < (z : ℝ) := by nlinarith
    have hz_hi : (z : ℝ) < (9 : ℝ) := by nlinarith
    have hz_int : z = 8 := by
      have h1 : 7 < z := by exact_mod_cast hz_lo
      have h2 : z < 9 := by exact_mod_cast hz_hi
      omega
    subst hz_int
    norm_num at hmul
    linarith [Real.pi_lt_d4]

/-- Regulated dq-frame AC bus grid voltage `[12, 0]` (`12` kV). -/
noncomputable def ieee9GridVoltage : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![12, 0]

/-- Definitional unfolding of `ieee9GridVoltage`. -/
theorem ieee9GridVoltage_def : ieee9GridVoltage = WithLp.toLp 2 ![12, 0] := rfl

/-- Coordinate evaluation of `ieee9GridVoltage`. -/
@[simp, grind =]
theorem ieee9GridVoltage_apply (i : Fin 2) :
    ieee9GridVoltage.ofLp i = if i = 0 then 12 else 0 := by
  fin_cases i <;> rfl

/-- Euclidean norm `‖ieee9GridVoltage‖ = 12`. -/
theorem norm_ieee9GridVoltage : ‖ieee9GridVoltage‖ = 12 := by
  refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (by norm_num)
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num

/-- Reference current `[6, 0]` kA for the first benchmark AC power load. -/
noncomputable def ieee9LoadRef1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![6, 0]

/-- Definitional unfolding of `ieee9LoadRef1`. -/
theorem ieee9LoadRef1_def : ieee9LoadRef1 = WithLp.toLp 2 ![6, 0] := rfl

/-- Coordinate evaluation of `ieee9LoadRef1`. -/
@[simp, grind =]
theorem ieee9LoadRef1_apply (i : Fin 2) :
    ieee9LoadRef1.ofLp i = if i = 0 then 6 else 0 := by
  fin_cases i <;> rfl

/-- Reference current `[10, 0]` kA for the second benchmark AC power load. -/
noncomputable def ieee9LoadRef2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![10, 0]

/-- Definitional unfolding of `ieee9LoadRef2`. -/
theorem ieee9LoadRef2_def : ieee9LoadRef2 = WithLp.toLp 2 ![10, 0] := rfl

/-- Coordinate evaluation of `ieee9LoadRef2`. -/
@[simp, grind =]
theorem ieee9LoadRef2_apply (i : Fin 2) :
    ieee9LoadRef2.ofLp i = if i = 0 then 10 else 0 := by
  fin_cases i <;> rfl

/-- Active power `36` MW for the first reference load under `loadActivePower`. -/
theorem ieee9_loadActivePower_1 : loadActivePower ieee9GridVoltage ieee9LoadRef1 = 36 := by
  rw [loadActivePower_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  change (1 / 2 : ℝ) * (ieee9LoadRef1.ofLp 0 * ieee9GridVoltage.ofLp 0 +
    ieee9LoadRef1.ofLp 1 * ieee9GridVoltage.ofLp 1) = 36
  simp
  norm_num

/-- Active power `60` MW for the second reference load under `loadActivePower`. -/
theorem ieee9_loadActivePower_2 : loadActivePower ieee9GridVoltage ieee9LoadRef2 = 60 := by
  rw [loadActivePower_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  change (1 / 2 : ℝ) * (ieee9LoadRef2.ofLp 0 * ieee9GridVoltage.ofLp 0 +
    ieee9LoadRef2.ofLp 1 * ieee9GridVoltage.ofLp 1) = 60
  simp
  norm_num

/-- Combined active power `96` MW of the two reference loads under `loadActivePower`. -/
theorem ieee9_loadActivePower_sum :
    loadActivePower ieee9GridVoltage ieee9LoadRef1 +
      loadActivePower ieee9GridVoltage ieee9LoadRef2 = 96 := by
  rw [ieee9_loadActivePower_1, ieee9_loadActivePower_2]
  norm_num

end BenchmarkPhysicalParams

/-! ### 2. IEEE 9-Bus 3-Source, 5-Step MPC Instantiation -/

section IEEE9MPCSetup

/-- Lower power limits `[0.05 * 24, 0.05 * 22, -(0.95 * 10)] = [1.2, 1.1, -9.5]` MW. -/
def ieee9PMin : Fin 3 → ℝ :=
  ![0.05 * 24, 0.05 * 22, -(0.95 * 10)]

/-- Definitional unfolding of `ieee9PMin`. -/
theorem ieee9PMin_def : ieee9PMin = ![0.05 * 24, 0.05 * 22, -(0.95 * 10)] := rfl

/-- Coordinate evaluations of `ieee9PMin`. -/
@[simp, grind =]
theorem ieee9PMin_zero : ieee9PMin 0 = 1.2 := by
  rw [ieee9PMin_def]; norm_num

@[simp, grind =]
theorem ieee9PMin_one : ieee9PMin 1 = 1.1 := by
  rw [ieee9PMin_def]; norm_num

@[simp, grind =]
theorem ieee9PMin_two : ieee9PMin 2 = -9.5 := by
  rw [ieee9PMin_def]; norm_num

/-- Upper power limits `[0.95 * 24, 0.95 * 22, 0.95 * 10] = [22.8, 20.9, 9.5]` MW. -/
def ieee9PMax : Fin 3 → ℝ :=
  ![0.95 * 24, 0.95 * 22, 0.95 * 10]

/-- Definitional unfolding of `ieee9PMax`. -/
theorem ieee9PMax_def : ieee9PMax = ![0.95 * 24, 0.95 * 22, 0.95 * 10] := rfl

/-- Coordinate evaluations of `ieee9PMax`. -/
@[simp, grind =]
theorem ieee9PMax_zero : ieee9PMax 0 = 22.8 := by
  rw [ieee9PMax_def]; norm_num

@[simp, grind =]
theorem ieee9PMax_one : ieee9PMax 1 = 20.9 := by
  rw [ieee9PMax_def]; norm_num

@[simp, grind =]
theorem ieee9PMax_two : ieee9PMax 2 = 9.5 := by
  rw [ieee9PMax_def]; norm_num

/-- Symmetric ramp limits `[rGen1, rGen2, 0.95 * 10]` MW/step. -/
def ieee9Ramp (rGen1 rGen2 : ℝ) : Fin 3 → ℝ :=
  ![rGen1, rGen2, 0.95 * 10]

/-- Definitional unfolding of `ieee9Ramp`. -/
theorem ieee9Ramp_def (rGen1 rGen2 : ℝ) :
    ieee9Ramp rGen1 rGen2 = ![rGen1, rGen2, 0.95 * 10] := rfl

/-- Coordinate evaluations of `ieee9Ramp`. -/
@[simp, grind =]
theorem ieee9Ramp_zero (rGen1 rGen2 : ℝ) : ieee9Ramp rGen1 rGen2 0 = rGen1 := rfl

@[simp, grind =]
theorem ieee9Ramp_one (rGen1 rGen2 : ℝ) : ieee9Ramp rGen1 rGen2 1 = rGen2 := rfl

@[simp, grind =]
theorem ieee9Ramp_two (rGen1 rGen2 : ℝ) : ieee9Ramp rGen1 rGen2 2 = 9.5 := by
  rw [ieee9Ramp_def]; norm_num

/-- Quadratic stage cost coefficients `[0.4, 0.6, 1]` for the two generators and battery. -/
def ieee9CostQuad : Fin 3 → ℝ :=
  ![0.4, 0.6, 1]

/-- Definitional unfolding of `ieee9CostQuad`. -/
theorem ieee9CostQuad_def : ieee9CostQuad = ![0.4, 0.6, 1] := rfl

/-- Coordinate evaluations of `ieee9CostQuad`. -/
@[simp, grind =]
theorem ieee9CostQuad_zero : ieee9CostQuad 0 = 0.4 := rfl

@[simp, grind =]
theorem ieee9CostQuad_one : ieee9CostQuad 1 = 0.6 := rfl

@[simp, grind =]
theorem ieee9CostQuad_two : ieee9CostQuad 2 = 1 := rfl

/-- Linear stage cost coefficients `[5.5, 5.3, 0]`. -/
def ieee9CostLin : Fin 3 → ℝ :=
  ![5.5, 5.3, 0]

/-- Definitional unfolding of `ieee9CostLin`. -/
theorem ieee9CostLin_def : ieee9CostLin = ![5.5, 5.3, 0] := rfl

/-- Coordinate evaluations of `ieee9CostLin`. -/
@[simp, grind =]
theorem ieee9CostLin_zero : ieee9CostLin 0 = 5.5 := rfl

@[simp, grind =]
theorem ieee9CostLin_one : ieee9CostLin 1 = 5.3 := rfl

@[simp, grind =]
theorem ieee9CostLin_two : ieee9CostLin 2 = 0 := rfl

/-- Constant stage cost offsets `[500, 400, 0]`. -/
def ieee9CostConst : Fin 3 → ℝ :=
  ![500, 400, 0]

/-- Definitional unfolding of `ieee9CostConst`. -/
theorem ieee9CostConst_def : ieee9CostConst = ![500, 400, 0] := rfl

/-- Coordinate evaluations of `ieee9CostConst`. -/
@[simp, grind =]
theorem ieee9CostConst_zero : ieee9CostConst 0 = 500 := rfl

@[simp, grind =]
theorem ieee9CostConst_one : ieee9CostConst 1 = 400 := rfl

@[simp, grind =]
theorem ieee9CostConst_two : ieee9CostConst 2 = 0 := rfl

/-- 3-source, 5-step MPC parameter instance for the modified IEEE 9-bus benchmark (`Q_b = 25`,
`v_c = 12`, `T_s = 1`, battery at index `2`), parameterized over total load demand `pLoadTotal`,
measured initial powers `pHat`, initial/bounded SoC `(sInit, sMin, sMax)`, and generator ramp
bounds `(rGen1, rGen2)`. -/
def ieee9MPCParams (pLoadTotal : ℝ) (pHat : Fin 3 → ℝ)
    (sInit sMin sMax rGen1 rGen2 : ℝ) : MPCParams 3 5 where
  batIdx := 2
  qb := benchmarkBatteryParams.qb
  vc := 12
  ts := 1
  pLoadTotal := pLoadTotal
  pHat := pHat
  sInit := sInit
  pMin := ieee9PMin
  pMax := ieee9PMax
  ramp := ieee9Ramp rGen1 rGen2
  sMin := sMin
  sMax := sMax
  costQuad := ieee9CostQuad
  costLin := ieee9CostLin
  costConst := ieee9CostConst

/-- Definitional unfolding of `ieee9MPCParams`. -/
theorem ieee9MPCParams_def (pLoadTotal : ℝ) (pHat : Fin 3 → ℝ)
    (sInit sMin sMax rGen1 rGen2 : ℝ) :
    ieee9MPCParams pLoadTotal pHat sInit sMin sMax rGen1 rGen2 =
      { batIdx := 2
        qb := benchmarkBatteryParams.qb
        vc := 12
        ts := 1
        pLoadTotal := pLoadTotal
        pHat := pHat
        sInit := sInit
        pMin := ieee9PMin
        pMax := ieee9PMax
        ramp := ieee9Ramp rGen1 rGen2
        sMin := sMin
        sMax := sMax
        costQuad := ieee9CostQuad
        costLin := ieee9CostLin
        costConst := ieee9CostConst } := rfl

/-- Positivity and regularity of `ieee9MPCParams` whenever `sMin ≤ sMax` and `0 ≤ rGen1`,
`0 ≤ rGen2`. -/
theorem isPosMPCParams_ieee9 {pLoadTotal : ℝ} {pHat : Fin 3 → ℝ}
    {sInit sMin sMax rGen1 rGen2 : ℝ} (hs : sMin ≤ sMax) (hr1 : 0 ≤ rGen1) (hr2 : 0 ≤ rGen2) :
    IsPosMPCParams (ieee9MPCParams pLoadTotal pHat sInit sMin sMax rGen1 rGen2) := by
  rw [isPosMPCParams_iff, ieee9MPCParams_def]
  refine ⟨isPosBatteryParams_benchmark.qb_pos, by norm_num, by norm_num, ?_, ?_, hs, ?_⟩
  · intro i
    fin_cases i
    · change ieee9PMin 0 ≤ ieee9PMax 0; rw [ieee9PMin_zero, ieee9PMax_zero]; norm_num
    · change ieee9PMin 1 ≤ ieee9PMax 1; rw [ieee9PMin_one, ieee9PMax_one]; norm_num
    · change ieee9PMin 2 ≤ ieee9PMax 2; rw [ieee9PMin_two, ieee9PMax_two]; norm_num
  · intro i
    fin_cases i
    · change 0 ≤ ieee9Ramp rGen1 rGen2 0; rw [ieee9Ramp_zero]; exact hr1
    · change 0 ≤ ieee9Ramp rGen1 rGen2 1; rw [ieee9Ramp_one]; exact hr2
    · change 0 ≤ ieee9Ramp rGen1 rGen2 2; rw [ieee9Ramp_two]; norm_num
  · intro i
    fin_cases i
    · change 0 < ieee9CostQuad 0; rw [ieee9CostQuad_zero]; norm_num
    · change 0 < ieee9CostQuad 1; rw [ieee9CostQuad_one]; norm_num
    · change 0 < ieee9CostQuad 2; rw [ieee9CostQuad_two]; norm_num

/-- Exact evaluation of `mpcCost` on `ieee9MPCParams`: sums the two generator quadratic costs and
the battery quadratic cost over all 5 horizon steps. -/
theorem ieee9MPC_cost_eq (pLoadTotal : ℝ) (pHat : Fin 3 → ℝ)
    (sInit sMin sMax rGen1 rGen2 : ℝ) (p : Fin 3 × Fin 5 → ℝ) :
    mpcCost (ieee9MPCParams pLoadTotal pHat sInit sMin sMax rGen1 rGen2) p =
      ∑ k : Fin 5,
        ((0.4 * (p (0, k)) ^ 2 + 5.5 * p (0, k) + 500) +
          (0.6 * (p (1, k)) ^ 2 + 5.3 * p (1, k) + 400) +
          (p (2, k)) ^ 2) := by
  rw [mpcCost_def, ieee9MPCParams_def, Fin.sum_univ_three]
  simp only [ieee9CostQuad_zero, ieee9CostQuad_one, ieee9CostQuad_two,
    ieee9CostLin_zero, ieee9CostLin_one, ieee9CostLin_two,
    ieee9CostConst_zero, ieee9CostConst_one, ieee9CostConst_two]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end IEEE9MPCSetup

/-! ### 3. Capacity Bounds, Polytopality, Feasibility, and Unique Optimal Dispatch -/

section CapacityAndFeasibility

/-- Necessary capacity interval `[-7.2, 53.2]` MW for feasibility of `ieee9MPCParams`. -/
theorem ieee9MPC_pLoadTotal_mem_Icc_of_feasible {pLoadTotal : ℝ} {pHat : Fin 3 → ℝ}
    {sInit sMin sMax rGen1 rGen2 : ℝ} {p : Fin 3 × Fin 5 → ℝ} {s : Fin 6 → ℝ}
    (hfeas : (p, s) ∈
      mpcFeasibleSet (ieee9MPCParams pLoadTotal pHat sInit sMin sMax rGen1 rGen2)) :
    pLoadTotal ∈ Set.Icc (-7.2 : ℝ) 53.2 := by
  rw [mem_mpcFeasibleSet_iff, isMPCFeasible_iff] at hfeas
  rcases hfeas with ⟨hbal, _, hbox, _, _⟩
  rw [mpcPowerBalance_iff] at hbal
  rw [mpcBoxConstraint_iff] at hbox
  have hbal0 := hbal 0
  rw [Fin.sum_univ_three] at hbal0
  have h0 := hbox 0 0
  have h1 := hbox 1 0
  have h2 := hbox 2 0
  simp only [ieee9MPCParams_def, ieee9PMin_zero, ieee9PMin_one, ieee9PMin_two,
    ieee9PMax_zero, ieee9PMax_one, ieee9PMax_two] at hbal0 h0 h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Emptiness of the IEEE 9-bus MPC feasible set whenever `pLoadTotal < -7.2` or
`53.2 < pLoadTotal`. -/
theorem ieee9MPC_feasibleSet_eq_empty_of_out_of_range {pLoadTotal : ℝ} (pHat : Fin 3 → ℝ)
    (sInit sMin sMax rGen1 rGen2 : ℝ) (hout : pLoadTotal < -7.2 ∨ 53.2 < pLoadTotal) :
    mpcFeasibleSet (ieee9MPCParams pLoadTotal pHat sInit sMin sMax rGen1 rGen2) = ∅ := by
  ext ps
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  have hmemIcc := ieee9MPC_pLoadTotal_mem_Icc_of_feasible hmem
  rcases hout with hlt | hgt
  · linarith [hmemIcc.1]
  · linarith [hmemIcc.2]

/-- Specifically, at `pLoadTotal = 96` (the raw `loadActivePower` sum of the two stated `[6, 0]`
and `[10, 0]` kA references at `12` kV), the rated IEEE 9-bus MPC feasible set is empty. -/
theorem ieee9MPC_feasibleSet_eq_empty_at_96 (pHat : Fin 3 → ℝ)
    (sInit sMin sMax rGen1 rGen2 : ℝ) :
    mpcFeasibleSet
      (ieee9MPCParams
        (loadActivePower ieee9GridVoltage ieee9LoadRef1 +
          loadActivePower ieee9GridVoltage ieee9LoadRef2)
        pHat sInit sMin sMax rGen1 rGen2) = ∅ := by
  rw [ieee9_loadActivePower_sum]
  exact ieee9MPC_feasibleSet_eq_empty_of_out_of_range pHat sInit sMin sMax rGen1 rGen2
    (Or.inr (by norm_num))

/-- Explicit constant-dispatch feasibility construction for `ieee9MPCParams`. -/
theorem ieee9MPC_const_feasible {pLoadTotal : ℝ} {pHat : Fin 3 → ℝ}
    {sInit sMin sMax rGen1 rGen2 pG1 pG2 pB : ℝ}
    (hbal : pG1 + pG2 + pB = pLoadTotal)
    (hp1 : pG1 ∈ Set.Icc (1.2 : ℝ) 22.8) (hp2 : pG2 ∈ Set.Icc (1.1 : ℝ) 20.9)
    (hpB : pB ∈ Set.Icc (-9.5 : ℝ) 9.5)
    (hr1 : |pG1 - pHat 0| ≤ rGen1) (hr2 : |pG2 - pHat 1| ≤ rGen2)
    (hrB : |pB - pHat 2| ≤ 9.5)
    (hs0 : sInit ∈ Set.Icc sMin sMax)
    (hs5 : sInit - (1 / 60 : ℝ) * pB ∈ Set.Icc sMin sMax) :
    let m := ieee9MPCParams pLoadTotal pHat sInit sMin sMax rGen1 rGen2
    let p : Fin 3 × Fin 5 → ℝ := fun (i, _) ↦ ![pG1, pG2, pB] i
    (p, mpcSoCFromPower m p) ∈ mpcFeasibleSet m := by
  intro m p
  rw [mem_mpcFeasibleSet_iff, isMPCFeasible_iff_isMPCPowerFeasible]
  refine ⟨?_, rfl⟩
  rw [isMPCPowerFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mpcPowerBalance_iff]
    intro k
    rw [Fin.sum_univ_three]
    simpa [p, m, ieee9MPCParams_def] using hbal
  · rw [mpcBoxConstraint_iff]
    intro i k
    fin_cases i
    · simpa [p, m, ieee9MPCParams_def] using hp1
    · simpa [p, m, ieee9MPCParams_def] using hp2
    · simpa [p, m, ieee9MPCParams_def] using hpB
  · rw [mpcRampConstraint_iff]
    refine ⟨fun i _ ↦ ?_, fun i k hk ↦ ?_⟩
    · fin_cases i
      · simpa [p, m, ieee9MPCParams_def] using hr1
      · simpa [p, m, ieee9MPCParams_def] using hr2
      · simpa [p, m, ieee9MPCParams_def] using hrB
    · have hzero : p (i, ⟨k + 1, hk⟩) - p (i, ⟨k, Nat.lt_of_succ_lt hk⟩) = 0 := by
        simp [p]
      rw [hzero, abs_zero]
      fin_cases i
      · exact (abs_nonneg _).trans hr1
      · exact (abs_nonneg _).trans hr2
      · change 0 ≤ m.ramp 2
        have hr2_eq : m.ramp 2 = 9.5 := ieee9Ramp_two rGen1 rGen2
        rw [hr2_eq]
        norm_num
  · rw [mpcSoCBoxConstraint_iff]
    intro k
    rw [mpcSoCFromPower_def]
    have hqb : m.qb = 25 := rfl
    have hvc : m.vc = 12 := rfl
    have hts : m.ts = 1 := rfl
    have hbat : m.batIdx = 2 := rfl
    have hsInit : m.sInit = sInit := rfl
    have hsMin : m.sMin = sMin := rfl
    have hsMax : m.sMax = sMax := rfl
    have hcoeff : m.ts / (m.qb * m.vc) = 1 / 300 := by
      rw [hts, hqb, hvc]; norm_num
    have hsum : (∑ j : Fin 5, if j.1 < k.1 then p (m.batIdx, j) else 0) = (k.1 : ℝ) * pB := by
      have hterm : ∀ j : Fin 5, (if j.1 < k.1 then p (m.batIdx, j) else 0) =
          if j.1 < k.1 then pB else 0 := fun j ↦ by
        split_ifs
        · dsimp only [p]
          rw [hbat]
          rfl
        · rfl
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ : Finset (Fin 5)).filter fun j : Fin 5 ↦ j.1 < k.1).card =
          k.1 := by
        fin_cases k <;> decide
      rw [hcard]
    rw [hcoeff, hsum, hsInit, hsMin, hsMax]
    have hk_le : (k.1 : ℝ) ≤ 5 := by
      exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
    have hconv : sInit - (1 / 300 : ℝ) * ((k.1 : ℝ) * pB) =
        (1 - (k.1 : ℝ) / 5) * sInit + ((k.1 : ℝ) / 5) * (sInit - (1 / 60 : ℝ) * pB) := by
      ring
    have ha : 0 ≤ 1 - (k.1 : ℝ) / 5 := by linarith
    have hb : 0 ≤ (k.1 : ℝ) / 5 := by linarith
    rw [hconv]
    exact ⟨by nlinarith [hs0.1, hs5.1], by nlinarith [hs0.2, hs5.2]⟩

/-- Nonemptiness of `mpcFeasibleSet` under `ieee9MPC_const_feasible` hypotheses. -/
theorem ieee9MPC_nonempty_of_const_dispatch {pLoadTotal : ℝ} {pHat : Fin 3 → ℝ}
    {sInit sMin sMax rGen1 rGen2 pG1 pG2 pB : ℝ}
    (hbal : pG1 + pG2 + pB = pLoadTotal)
    (hp1 : pG1 ∈ Set.Icc (1.2 : ℝ) 22.8) (hp2 : pG2 ∈ Set.Icc (1.1 : ℝ) 20.9)
    (hpB : pB ∈ Set.Icc (-9.5 : ℝ) 9.5)
    (hr1 : |pG1 - pHat 0| ≤ rGen1) (hr2 : |pG2 - pHat 1| ≤ rGen2)
    (hrB : |pB - pHat 2| ≤ 9.5)
    (hs0 : sInit ∈ Set.Icc sMin sMax)
    (hs5 : sInit - (1 / 60 : ℝ) * pB ∈ Set.Icc sMin sMax) :
    (mpcFeasibleSet (ieee9MPCParams pLoadTotal pHat sInit sMin sMax rGen1 rGen2)).Nonempty :=
  ⟨_, ieee9MPC_const_feasible hbal hp1 hp2 hpB hr1 hr2 hrB hs0 hs5⟩

/-- Polytope structure and unique global optimality for any feasible IEEE 9-bus MPC instance. -/
theorem ieee9MPC_isPolytope_and_existsUnique_opt {pLoadTotal : ℝ} {pHat : Fin 3 → ℝ}
    {sInit sMin sMax rGen1 rGen2 : ℝ}
    (hne :
      (mpcFeasibleSet (ieee9MPCParams pLoadTotal pHat sInit sMin sMax rGen1 rGen2)).Nonempty) :
    let m := ieee9MPCParams pLoadTotal pHat sInit sMin sMax rGen1 rGen2
    Convex.IsPolytope (mpcFeasibleSet m) ∧
      ∃! ps : (Fin 3 × Fin 5 → ℝ) × (Fin 6 → ℝ), IsMPCPrimalOpt m ps.1 ps.2 := by
  intro m
  have hq : ∀ i : Fin 3, 0 < m.costQuad i := fun i ↦ by
    fin_cases i <;> simp [m, ieee9MPCParams_def] <;> norm_num
  exact ⟨isPolytope_mpcFeasibleSet m hne, existsUnique_isMPCPrimalOpt m hq hne⟩

end CapacityAndFeasibility

/-! ### 4. Economic Dispatch and LAA Power-Tracking / RMSE Analysis -/

section EconomicDispatchAndLAA

/-- Total instantaneous operating cost of the two benchmark AC generators:
`(0.4 p1^2 + 5.5 p1 + 500) + (0.6 p2^2 + 5.3 p2 + 400)`. -/
def ieee9GenPairCost (p1 p2 : ℝ) : ℝ :=
  (0.4 * p1 ^ 2 + 5.5 * p1 + 500) + (0.6 * p2 ^ 2 + 5.3 * p2 + 400)

/-- Definitional unfolding of `ieee9GenPairCost`. -/
theorem ieee9GenPairCost_def (p1 p2 : ℝ) :
    ieee9GenPairCost p1 p2 =
      (0.4 * p1 ^ 2 + 5.5 * p1 + 500) + (0.6 * p2 ^ 2 + 5.3 * p2 + 400) := rfl

/-- Evaluation of `ieee9GenPairCost`. -/
@[simp, grind =]
theorem ieee9GenPairCost_apply (p1 p2 : ℝ) :
    ieee9GenPairCost p1 p2 =
      (0.4 * p1 ^ 2 + 5.5 * p1 + 500) + (0.6 * p2 ^ 2 + 5.3 * p2 + 400) := rfl

/-- Exact completion-of-the-square identity for two-generator economic dispatch when
`p1 + p2 = pL`. -/
theorem ieee9GenPairCost_eq_sq_add {p1 p2 pL : ℝ} (hsum : p1 + p2 = pL) :
    ieee9GenPairCost p1 p2 =
      (p1 - (0.6 * pL - 0.1)) ^ 2 + (0.24 * pL ^ 2 + 5.42 * pL + 899.99) := by
  have hp2 : p2 = pL - p1 := by linarith
  rw [ieee9GenPairCost_apply, hp2]
  ring

/-- Global optimality of `(0.6 * pL - 0.1, 0.4 * pL + 0.1)` for two-generator economic dispatch at
demand `pL`. -/
theorem ieee9GenPairCost_min {p1 p2 pL : ℝ} (hsum : p1 + p2 = pL) :
    ieee9GenPairCost (0.6 * pL - 0.1) (0.4 * pL + 0.1) ≤ ieee9GenPairCost p1 p2 := by
  rw [ieee9GenPairCost_eq_sq_add hsum,
    ieee9GenPairCost_eq_sq_add (show (0.6 * pL - 0.1) + (0.4 * pL + 0.1) = pL by ring)]
  linarith [sq_nonneg (p1 - (0.6 * pL - 0.1))]

/-- Strict uniqueness of the two-generator economic dispatch optimum
`(0.6 * pL - 0.1, 0.4 * pL + 0.1)`. -/
theorem ieee9GenPairCost_strict_min {p1 p2 pL : ℝ} (hsum : p1 + p2 = pL)
    (hne : p1 ≠ 0.6 * pL - 0.1) :
    ieee9GenPairCost (0.6 * pL - 0.1) (0.4 * pL + 0.1) < ieee9GenPairCost p1 p2 := by
  rw [ieee9GenPairCost_eq_sq_add hsum,
    ieee9GenPairCost_eq_sq_add (show (0.6 * pL - 0.1) + (0.4 * pL + 0.1) = pL by ring)]
  have hpos : 0 < (p1 - (0.6 * pL - 0.1)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith

/-- Sign-convention bridge between bus power balance `IsPowerBalanced (pG1 + pG2) (-pLoad) pB`
and MPC dispatch balance `pG1 + pG2 + pB = pLoad`. -/
theorem ieee9_powerBalance_sign_bridge (pG1 pG2 pB pLoad : ℝ) :
    pG1 + pG2 + pB = pLoad ↔ IsPowerBalanced (pG1 + pG2) (-pLoad) pB := by
  rw [isPowerBalanced_iff]
  constructor <;> intro h <;> linarith

/-- Instantaneous active-power tracking residual `pGen1 + pGen2 + pBat - pLoad`. -/
def powerTrackingResidual (pGen1 pGen2 pBat pLoad : ℝ) : ℝ :=
  pGen1 + pGen2 + pBat - pLoad

/-- Definitional unfolding of `powerTrackingResidual`. -/
theorem powerTrackingResidual_def (pGen1 pGen2 pBat pLoad : ℝ) :
    powerTrackingResidual pGen1 pGen2 pBat pLoad = pGen1 + pGen2 + pBat - pLoad := rfl

/-- Evaluation of `powerTrackingResidual`. -/
@[simp, grind =]
theorem powerTrackingResidual_apply (pGen1 pGen2 pBat pLoad : ℝ) :
    powerTrackingResidual pGen1 pGen2 pBat pLoad = pGen1 + pGen2 + pBat - pLoad := rfl

/-- Root-mean-square error `√((∑ k, (err k)^2) / m)` over a finite sample horizon `Fin m`. -/
noncomputable def powerTrackingRMSE {m : ℕ} (err : Fin m → ℝ) : ℝ :=
  Real.sqrt ((∑ k : Fin m, (err k) ^ 2) / (m : ℝ))

/-- Definitional unfolding of `powerTrackingRMSE`. -/
theorem powerTrackingRMSE_def {m : ℕ} (err : Fin m → ℝ) :
    powerTrackingRMSE err = Real.sqrt ((∑ k : Fin m, (err k) ^ 2) / (m : ℝ)) := rfl

/-- Evaluation of `powerTrackingRMSE`. -/
@[simp, grind =]
theorem powerTrackingRMSE_apply {m : ℕ} (err : Fin m → ℝ) :
    powerTrackingRMSE err = Real.sqrt ((∑ k : Fin m, (err k) ^ 2) / (m : ℝ)) := rfl

/-- Nonnegativity of `powerTrackingRMSE`. -/
theorem powerTrackingRMSE_nonneg {m : ℕ} (err : Fin m → ℝ) : 0 ≤ powerTrackingRMSE err :=
  Real.sqrt_nonneg _

/-- For any positive horizon `m + 1`, a constant residual `c` has `powerTrackingRMSE = |c|`. -/
theorem powerTrackingRMSE_const (m : ℕ) (c : ℝ) :
    powerTrackingRMSE (fun _ : Fin (m + 1) ↦ c) = |c| := by
  rw [powerTrackingRMSE_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_succ]
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hm, Real.sqrt_sq_eq_abs]

/-- Vanishing of `powerTrackingRMSE` on a zero error trajectory. -/
theorem powerTrackingRMSE_zero {m : ℕ} : powerTrackingRMSE (fun _ : Fin m ↦ (0 : ℝ)) = 0 := by
  simp [powerTrackingRMSE_apply]

/-- Without battery support (`pBat = 0`) and with generator outputs fixed at `pG1 + pG2 = pL`,
an LAA injection `α * pL` produces tracking residual magnitude `|α * pL|` and constant-horizon
RMSE `|α * pL|`. -/
theorem laa_without_battery_tracking_error {pG1 pG2 pL α : ℝ} (hnom : pG1 + pG2 = pL) (m : ℕ) :
    |powerTrackingResidual pG1 pG2 0 (pL + α * pL)| = |α * pL| ∧
      powerTrackingRMSE (fun _ : Fin (m + 1) ↦
        powerTrackingResidual pG1 pG2 0 (pL + α * pL)) = |α * pL| := by
  have hres : powerTrackingResidual pG1 pG2 0 (pL + α * pL) = -(α * pL) := by
    rw [powerTrackingResidual_apply]
    linarith
  rw [hres, powerTrackingRMSE_const, abs_neg]
  exact ⟨rfl, rfl⟩

/-- For positive baseline load `0 < pL`, the without-battery tracking RMSE under proportional LAA
`α ∈ [0.1, 0.5]` is strictly increasing in `α`. -/
theorem laa_without_battery_rmse_strictMonoOn {pG1 pG2 pL : ℝ} (hnom : pG1 + pG2 = pL)
    (hpL : 0 < pL) (m : ℕ) :
    StrictMonoOn
      (fun α ↦ powerTrackingRMSE (fun _ : Fin (m + 1) ↦
        powerTrackingResidual pG1 pG2 0 (pL + α * pL)))
      (Set.Icc (0.1 : ℝ) 0.5) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  rw [(laa_without_battery_tracking_error hnom m).2,
    (laa_without_battery_tracking_error hnom m).2]
  have ha1 : 0 ≤ α₁ * pL := mul_nonneg (by linarith [hα₁.1]) hpL.le
  have ha2 : 0 ≤ α₂ * pL := mul_nonneg (by linarith [hα₂.1]) hpL.le
  rw [abs_of_nonneg ha1, abs_of_nonneg ha2]
  exact mul_lt_mul_of_pos_right hlt hpL

/-- With battery compensation `pBat = wL` and identical generator outputs (`pG1 + pG2 = pL`),
the LAA-altered power tracking residual and RMSE vanish identically. -/
theorem laa_with_battery_zero_tracking_error {pG1 pG2 pL wL : ℝ} (hnom : pG1 + pG2 = pL)
    (m : ℕ) :
    powerTrackingResidual pG1 pG2 wL (pL + wL) = 0 ∧
      powerTrackingRMSE (fun _ : Fin m ↦ powerTrackingResidual pG1 pG2 wL (pL + wL)) = 0 := by
  have hres : powerTrackingResidual pG1 pG2 wL (pL + wL) = 0 := by
    rw [powerTrackingResidual_apply]
    linarith
  rw [hres]
  exact ⟨rfl, powerTrackingRMSE_zero⟩

end EconomicDispatchAndLAA

/-! ### 5. Concrete 50% LAA Spike and Unified IEEE 9-Bus Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Concrete 50% LAA spike mitigation witness on `ieee9MPCParams`: starting from the optimal
economic dispatch `(9.5, 6.5, 0)` at `pL = 16` MW (`sInit = 0.5 ∈ [0.1, 0.9]`), a 50% LAA spike
`wL = 8` MW (`pLoadTotal = 24` MW) with generators locked at zero ramp (`rGen1 = 0`, `rGen2 = 0`)
is infeasible without battery power (`0` battery) yet admits a nonempty feasible polytope and a
unique global optimal MPC dispatch `(p*, s*)` with battery compensation `pB = 8 ≤ 9.5`. -/
theorem ieee9_laa_50_percent_mpc_witness :
    let pHat : Fin 3 → ℝ := ![9.5, 6.5, 0]
    let m := ieee9MPCParams 24 pHat 0.5 0.1 0.9 0 0
    IsPosMPCParams m ∧
      (¬ ∃ s, (fun (i, _) ↦ ![9.5, 6.5, (0 : ℝ)] i, s) ∈ mpcFeasibleSet m) ∧
      (mpcFeasibleSet m).Nonempty ∧
      Convex.IsPolytope (mpcFeasibleSet m) ∧
      (∃! ps : (Fin 3 × Fin 5 → ℝ) × (Fin 6 → ℝ), IsMPCPrimalOpt m ps.1 ps.2) := by
  intro pHat m
  refine ⟨isPosMPCParams_ieee9 (by norm_num) le_rfl le_rfl, ?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    rw [mem_mpcFeasibleSet_iff, isMPCFeasible_iff] at hs
    have hbal := (mpcPowerBalance_iff).mp hs.1 0
    rw [Fin.sum_univ_three] at hbal
    change ![9.5, 6.5, (0 : ℝ)] 0 + ![9.5, 6.5, (0 : ℝ)] 1 + ![9.5, 6.5, (0 : ℝ)] 2 = 24 at hbal
    norm_num at hbal
  · refine ieee9MPC_nonempty_of_const_dispatch (pG1 := 9.5) (pG2 := 6.5) (pB := 8)
      (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ?_ ?_ ?_ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    · simp [pHat]
    · simp [pHat]
    · simp [pHat]; norm_num
  · have hne : (mpcFeasibleSet m).Nonempty :=
      ieee9MPC_nonempty_of_const_dispatch (pG1 := 9.5) (pG2 := 6.5) (pB := 8)
        (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by simp [pHat]) (by simp [pHat])
        (by simp [pHat]; norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    exact ieee9MPC_isPolytope_and_existsUnique_opt hne

/-- Unified modified IEEE 9-bus non-vacuity theorem linking `benchmarkBatteryParams`,
`benchmarkMicrogridParams`, `ieee9LoadParams`, finite-time sliding-mode load current convergence,
bus active-power balance sign bridge, and unique optimal 50% LAA mitigation MPC dispatch. -/
theorem ieee9_unified_benchmark_witness :
    let σ₀ : EuclideanSpace ℝ (Fin 2) := loadSlidingManifold (WithLp.toLp 2 ![7, 0]) ieee9LoadRef1
    let fL : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0.6, 0.8]
    let m := ieee9MPCParams 24 ![9.5, 6.5, 0] 0.5 0.1 0.9 5 5
    IsPosBatteryParams benchmarkBatteryParams ∧
      IsPosMicrogridParams benchmarkMicrogridParams ∧
      IsPosLoadParams ieee9LoadParams ∧
      IsPosMPCParams m ∧
      IsPowerBalanced (9.5 + 6.5) (-24) 8 ∧
      (∃ σ : ℝ → EuclideanSpace ℝ (Fin 2), σ 0 = σ₀ ∧
        ODE.IsNonautDiffInclusionSolFrom (loadSlidingField ieee9LoadParams.lL 1 2 fL) 0 σ ∧
        (∀ t ≥ loadReachingTime ieee9LoadParams.lL 1 2 1 σ₀, σ t = 0)) ∧
      (∃! ps : (Fin 3 × Fin 5 → ℝ) × (Fin 6 → ℝ), IsMPCPrimalOpt m ps.1 ps.2) := by
  intro σ₀ fL m
  have hpos_mpc : IsPosMPCParams m := isPosMPCParams_ieee9 (by norm_num) (by norm_num) (by norm_num)
  have hbal : IsPowerBalanced (9.5 + 6.5) (-24) 8 :=
    (ieee9_powerBalance_sign_bridge 9.5 6.5 8 24).mp (by norm_num)
  have hfL_meas : ∀ T > (0 : ℝ), AEStronglyMeasurable fL (volume.restrict (Set.Icc 0 T)) :=
    fun _ _ ↦ aestronglyMeasurable_const
  have hfL_bdd : ∀ t ≥ (0 : ℝ), ‖fL t‖ ≤ 1 := fun t _ ↦ by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [fL]
  obtain ⟨σ, hσ0, hσ_sol, _, _, _, hreach⟩ :=
    exists_loadSlidingSolFrom_of_bound (Lbar := 1) (ρ := 2)
      isPosLoadParams_ieee9.lL_pos zero_lt_one (by norm_num) hfL_meas hfL_bdd σ₀
  have hne : (mpcFeasibleSet m).Nonempty :=
    ieee9MPC_nonempty_of_const_dispatch (pG1 := 9.5) (pG2 := 6.5) (pB := 8)
      (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hopt := (ieee9MPC_isPolytope_and_existsUnique_opt hne).2
  exact ⟨isPosBatteryParams_benchmark, isPosMicrogridParams_benchmark, isPosLoadParams_ieee9,
    hpos_mpc, hbal, ⟨σ, hσ0, hσ_sol, hreach⟩, hopt⟩

/-- End-to-end modified IEEE 9-bus benchmark non-vacuity witness uniting generator prime-mover
PI speed stabilization, adaptive generator voltage regulation (`v_c(t) → v_{c_r}`), load sliding
mode finite-time tracking, battery/microgrid positivity, bus power balance, and unique optimal
50% LAA mitigation MPC dispatch. -/
theorem ieee9_full_system_witness :
    let ωmr := ieee9SyncMechSpeed ieee9Gen1Params.z
    let g : GenCtrlGains := ⟨1, 1, 1⟩
    let z₀ : GenClosedLoopState :=
      (WithLp.toLp 2 ![0.1, 0], WithLp.toLp 2 ![0.2, 0], WithLp.toLp 2 ![0.05, 0.01, 0])
    IsPosGenParams ieee9Gen1Params ∧
      IsPosGenCtrlGains g ∧
      (∃ ωm intErr : ℝ → ℝ, ωm 0 = 90 ∧ intErr 0 = 0 ∧
        IsCausalPIClosedLoop ieee9Gen1Params (fun _ ↦ 0) ωm intErr ωmr 1 1 ∧
        Tendsto ωm atTop (𝓝 ωmr)) ∧
      (∃ z : ℝ → GenClosedLoopState,
        ODE.IsGlobalForwardODESol (genClosedLoopVF ieee9Gen1Params ωmr g) univ z₀ z ∧
        Tendsto (fun t ↦ (z t).1) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ closedLoopVc ieee9Gen1Params (z t)) atTop (𝓝 ieee9Gen1Params.vcr)) ∧
      (∃! ps : (Fin 3 × Fin 5 → ℝ) × (Fin 6 → ℝ),
        IsMPCPrimalOpt (ieee9MPCParams 24 ![9.5, 6.5, 0] 0.5 0.1 0.9 0 0) ps.1 ps.2) := by
  intro ωmr g z₀
  have hg : IsPosGenCtrlGains g := by rw [isPosGenCtrlGains_iff]; norm_num [g]
  obtain ⟨ωm, intErr, hω0, hI0, hpi⟩ :=
    causalPI_exists_sol isPosGenParams_ieee9Gen1Params (fun _ ↦ 0) ωmr 1 1 90 0 one_ne_zero
  have htend := (causalPI_exp_decay_and_tendsto isPosGenParams_ieee9Gen1Params
    zero_le_one zero_lt_one hpi).2
  obtain ⟨z, hz, _, _, _, _, _, _, _, _, _, hη, _, hvc⟩ :=
    prop1_global_existence_boundedness_and_regulation isPosGenParams_ieee9Gen1Params ωmr hg z₀
  exact ⟨isPosGenParams_ieee9Gen1Params, hg, ⟨ωm, intErr, hω0, hI0, hpi, htend⟩,
    ⟨z, hz, hη, hvc⟩, ieee9_laa_50_percent_mpc_witness.2.2.2.2⟩

end BenchmarkWitnesses

end Papers.arxiv_2507_01852
