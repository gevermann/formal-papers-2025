module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanrui Gong, James C. Spall,
   "Simulation-Based Optimization for Policy Incentives and Planning of Hybrid Microgrids",
   arXiv:2502.11359, https://arxiv.org/abs/2502.11359. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.ContinuousOn

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hybrid Microgrid Component and Policy Incentive Models

This module formalizes the physical generation, backup dispatch, battery state-of-charge (SOC)
dynamics, and low-emissions policy incentive equations for isolated hybrid microgrids, together
with concrete parameter instantiations from the Popova Island case study.

## Main declarations

- `PvSpec`, `pvPower`, `popovaPvSpec`: Photovoltaic array electrical output as a function of solar
  irradiance and cell temperature, with nonnegativity, irradiance linearity/monotonicity, and
  temperature anti-monotonicity.
- `WindTurbineSpec`, `windPower`, `popovaWindTurbineSpec`: Piecewise linear wind turbine power
  curve across cut-in, rated, and cut-out wind speed regimes, including bounds, monotonicity,
  and continuity on `(-∞, v_co]`.
- `MicroturbineSpec`, `microturbineDispatch`, `microturbineFuel`, `microturbineEmissions`,
  `popovaMicroturbineSpec`: Backup microturbine residual load dispatch up to rated capacity,
  with linear fuel consumption and carbon emissions models.
- `BatterySpec`, `batteryNetStep`, `batterySocStep`, `batterySocSeq`, `popovaBatterySpec`:
  Discrete-time battery state-of-charge recurrence, closed-form geometric-series expansion, and
  `[0, 1]` invariant region preservation.
- `renewablePenetrationSubsidy`, `emissionsReductionRate`, `emissionsReductionSubsidy`,
  `emissionsReductionSubsidyPaper`: Renewable penetration and carbon emissions reduction policy
  subsidies, including a formal counterexample documenting the inequality-reversal discrepancy in
  the displayed carbon subsidy formula.

## Source correspondence

Formalizes Section II.A–II.E (`raymondpaper.tex`, lines 75–140) of Nanrui Gong and James C.
Spall, *Simulation-Based Optimization for Policy Incentives and Planning of Hybrid Microgrids*
(`arXiv:2502.11359`):
- Section II.A, Eq. (1): `PvSpec` and `pvPower`.
- Section II.B: `WindTurbineSpec` and `windPower`.
- Section II.C: `MicroturbineSpec`, `microturbineDispatch`, `microturbineFuel`, and
  `microturbineEmissions`.
- Section II.D, Eq. (2): `BatterySpec`, `batterySocStep`, and `batterySocSeq`.
- Section II.E: `renewablePenetrationSubsidy`, `emissionsReductionSubsidy`,
  `emissionsReductionSubsidyPaper`, `emissionsReductionSubsidyPaper_counterexample`, and
  `emissionsReductionRate` (see `README.md`, Formalization Notes).
- Sections IV–V, Table 1: `popovaPvSpec`, `popovaWindTurbineSpec`, `popovaMicroturbineSpec`, and
  `popovaBatterySpec`.
-/

namespace Papers.arxiv_2502_11359

noncomputable section

public section

/-! ### Solar PV model -/

/-- Rated parameters of a photovoltaic array under Standard Test Conditions (STC):
rated power $P_{\mathrm{STC}}$ (kW), reference irradiance $G_{\mathrm{STC}}$ (kW/m²),
power temperature coefficient $k_c$ (°C⁻¹), and reference temperature $T_{\mathrm{STC}}$ (°C). -/
@[ext]
structure PvSpec where
  /-- Rated electrical power under STC (kW). -/
  ratedPower : ℝ
  /-- Reference solar irradiance under STC (kW/m²). -/
  stcIrradiance : ℝ
  /-- Power temperature coefficient (°C⁻¹). -/
  tempCoeff : ℝ
  /-- Reference cell temperature under STC (°C). -/
  stcTemp : ℝ

/-- Electrical power output (kW) of a photovoltaic array at solar irradiance `irradiance`
(kW/m²) and cell temperature `temp` (°C). -/
def pvPower (spec : PvSpec) (irradiance temp : ℝ) : ℝ :=
  spec.ratedPower * (irradiance / spec.stcIrradiance) *
    (1 + spec.tempCoeff * (temp - spec.stcTemp))

/-- Unfolding lemma for `pvPower`. -/
theorem pvPower_def (spec : PvSpec) (irradiance temp : ℝ) :
    pvPower spec irradiance temp =
      spec.ratedPower * (irradiance / spec.stcIrradiance) *
        (1 + spec.tempCoeff * (temp - spec.stcTemp)) := by
  simp only [pvPower]

/-- At Standard Test Conditions `(stcIrradiance, stcTemp)` with nonzero reference irradiance,
photovoltaic output equals `ratedPower`. -/
@[simp]
theorem pvPower_at_stc (spec : PvSpec) (hG : spec.stcIrradiance ≠ 0) :
    pvPower spec spec.stcIrradiance spec.stcTemp = spec.ratedPower := by
  simp [pvPower, div_self hG]

/-- Photovoltaic output is nonnegative whenever rated power and irradiance are nonnegative,
reference irradiance is positive, and the thermal derating factor is nonnegative. -/
theorem pvPower_nonneg (spec : PvSpec) {irradiance temp : ℝ}
    (hP : 0 ≤ spec.ratedPower) (hG_stc : 0 < spec.stcIrradiance)
    (hG : 0 ≤ irradiance) (hT : 0 ≤ 1 + spec.tempCoeff * (temp - spec.stcTemp)) :
    0 ≤ pvPower spec irradiance temp := by
  rw [pvPower_def]
  exact mul_nonneg (mul_nonneg hP (div_nonneg hG hG_stc.le)) hT

/-- Photovoltaic output is monotone nondecreasing in solar irradiance under nonnegative rated
power, positive reference irradiance, and nonnegative thermal factor. -/
theorem pvPower_mono_irradiance (spec : PvSpec) {G₁ G₂ temp : ℝ}
    (hP : 0 ≤ spec.ratedPower) (hG_stc : 0 < spec.stcIrradiance)
    (hT : 0 ≤ 1 + spec.tempCoeff * (temp - spec.stcTemp)) (hG : G₁ ≤ G₂) :
    pvPower spec G₁ temp ≤ pvPower spec G₂ temp := by
  rw [pvPower_def, pvPower_def]
  refine mul_le_mul_of_nonneg_right ?_ hT
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hG hG_stc.le) hP

/-- Photovoltaic output is monotone nonincreasing in cell temperature when the temperature
coefficient is nonpositive (`tempCoeff ≤ 0`). -/
theorem pvPower_anti_temp (spec : PvSpec) {irradiance T₁ T₂ : ℝ}
    (hP : 0 ≤ spec.ratedPower) (hG_stc : 0 < spec.stcIrradiance)
    (hG : 0 ≤ irradiance) (hk : spec.tempCoeff ≤ 0) (hT : T₁ ≤ T₂) :
    pvPower spec irradiance T₂ ≤ pvPower spec irradiance T₁ := by
  rw [pvPower_def, pvPower_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hP (div_nonneg hG hG_stc.le))
  have hsub : T₂ - spec.stcTemp ≥ T₁ - spec.stcTemp := sub_le_sub_right hT spec.stcTemp
  have hmul : spec.tempCoeff * (T₂ - spec.stcTemp) ≤ spec.tempCoeff * (T₁ - spec.stcTemp) :=
    mul_le_mul_of_nonpos_left hsub hk
  linarith

/-- At fixed cell temperature, photovoltaic output is linear in solar irradiance. -/
theorem pvPower_linear_irradiance (spec : PvSpec) (c G₁ G₂ temp : ℝ) :
    pvPower spec (c * G₁ + G₂) temp =
      c * pvPower spec G₁ temp + pvPower spec G₂ temp := by
  simp only [pvPower_def]
  ring

/-- Concrete photovoltaic specification from the Popova Island incentivized configuration
(1686 kW rated capacity, 1 kW/m² STC irradiance, -0.4%/°C temperature coefficient, 25 °C STC). -/
def popovaPvSpec : PvSpec where
  ratedPower := 1686
  stcIrradiance := 1
  tempCoeff := -4 / 1000
  stcTemp := 25

/-- Under STC, `popovaPvSpec` produces its rated 1686 kW. -/
theorem popovaPvSpec_at_stc : pvPower popovaPvSpec 1 25 = 1686 := by
  simpa [popovaPvSpec] using pvPower_at_stc popovaPvSpec one_ne_zero

/-! ### Wind power model -/

/-- Rated power and characteristic wind speeds (m/s) of a wind turbine:
rated power $P_{\mathrm{rated},WT}$, cut-in speed $v_{ci}$, rated speed $v_r$,
and cut-out speed $v_{co}$. -/
@[ext]
structure WindTurbineSpec where
  /-- Rated electrical power output (kW or W). -/
  ratedPower : ℝ
  /-- Cut-in wind speed below which generation is zero (m/s). -/
  cutInSpeed : ℝ
  /-- Rated wind speed at which rated power is reached (m/s). -/
  ratedSpeed : ℝ
  /-- Cut-out wind speed above which the turbine shuts down (m/s). -/
  cutOutSpeed : ℝ

/-- Piecewise-linear wind turbine power curve as a function of wind speed `v` (m/s). -/
def windPower (spec : WindTurbineSpec) (v : ℝ) : ℝ :=
  if v ≤ spec.cutInSpeed ∨ spec.cutOutSpeed < v then 0
  else if v ≤ spec.ratedSpeed then
    spec.ratedPower * ((v - spec.cutInSpeed) / (spec.ratedSpeed - spec.cutInSpeed))
  else spec.ratedPower

/-- Unfolding lemma for `windPower`. -/
theorem windPower_def (spec : WindTurbineSpec) (v : ℝ) :
    windPower spec v =
      if v ≤ spec.cutInSpeed ∨ spec.cutOutSpeed < v then 0
      else if v ≤ spec.ratedSpeed then
        spec.ratedPower * ((v - spec.cutInSpeed) / (spec.ratedSpeed - spec.cutInSpeed))
      else spec.ratedPower := by
  simp only [windPower]

/-- Below or at the cut-in wind speed, wind turbine power output is zero. -/
@[simp]
theorem windPower_of_le_cutIn (spec : WindTurbineSpec) {v : ℝ}
    (hv : v ≤ spec.cutInSpeed) : windPower spec v = 0 := by
  simp [windPower, hv]

/-- Strictly above the cut-out wind speed, wind turbine power output is zero. -/
@[simp]
theorem windPower_of_gt_cutOut (spec : WindTurbineSpec) {v : ℝ}
    (hv : spec.cutOutSpeed < v) : windPower spec v = 0 := by
  simp [windPower, hv]

/-- Between cut-in and rated wind speeds (`v_ci < v ≤ v_r`, `v ≤ v_co`), wind turbine output
scales linearly from `0` to `ratedPower`. -/
@[simp]
theorem windPower_of_cutIn_lt_le_rated (spec : WindTurbineSpec) {v : ℝ}
    (hv₁ : spec.cutInSpeed < v) (hv₂ : v ≤ spec.ratedSpeed) (hv₃ : v ≤ spec.cutOutSpeed) :
    windPower spec v =
      spec.ratedPower * ((v - spec.cutInSpeed) / (spec.ratedSpeed - spec.cutInSpeed)) := by
  simp [windPower, not_le.mpr hv₁, not_lt.mpr hv₃, hv₂]

/-- Between rated and cut-out wind speeds (`v_ci < v`, `v_r < v ≤ v_co`), wind turbine output
equals `ratedPower`. -/
@[simp]
theorem windPower_of_rated_lt_le_cutOut (spec : WindTurbineSpec) {v : ℝ}
    (hv₀ : spec.cutInSpeed < v) (hv₁ : spec.ratedSpeed < v) (hv₂ : v ≤ spec.cutOutSpeed) :
    windPower spec v = spec.ratedPower := by
  simp [windPower, not_le.mpr hv₀, not_lt.mpr hv₂, not_le.mpr hv₁]

/-- Wind turbine output is everywhere nonnegative when `0 ≤ ratedPower`. -/
theorem windPower_nonneg (spec : WindTurbineSpec) (v : ℝ) (hP : 0 ≤ spec.ratedPower) :
    0 ≤ windPower spec v := by
  rw [windPower_def]
  split_ifs with h₁ h₂
  · exact le_rfl
  · push Not at h₁
    refine mul_nonneg hP (div_nonneg ?_ ?_)
    · linarith
    · linarith
  · exact hP

/-- Wind turbine output never exceeds `ratedPower` when `0 ≤ ratedPower`. -/
theorem windPower_le_ratedPower (spec : WindTurbineSpec) (v : ℝ) (hP : 0 ≤ spec.ratedPower) :
    windPower spec v ≤ spec.ratedPower := by
  rw [windPower_def]
  split_ifs with h₁ h₂
  · exact hP
  · push Not at h₁
    have hden : 0 < spec.ratedSpeed - spec.cutInSpeed := by linarith
    have hfrac : (v - spec.cutInSpeed) / (spec.ratedSpeed - spec.cutInSpeed) ≤ 1 := by
      rw [div_le_one hden]
      linarith
    calc
      spec.ratedPower * ((v - spec.cutInSpeed) / (spec.ratedSpeed - spec.cutInSpeed)) ≤
          spec.ratedPower * 1 := mul_le_mul_of_nonneg_left hfrac hP
      _ = spec.ratedPower := mul_one _
  · exact le_rfl

/-- Up to the cut-out speed (`v ≤ v_co`), wind turbine power output is monotone nondecreasing
when `0 ≤ ratedPower` and `cutInSpeed < ratedSpeed`. -/
theorem windPower_mono_on_Iic_cutOut (spec : WindTurbineSpec)
    (hP : 0 ≤ spec.ratedPower) (hci : spec.cutInSpeed < spec.ratedSpeed) :
    MonotoneOn (windPower spec) (Set.Iic spec.cutOutSpeed) := by
  intro v₁ hv₁ v₂ hv₂ hle
  change v₁ ≤ spec.cutOutSpeed at hv₁
  change v₂ ≤ spec.cutOutSpeed at hv₂
  by_cases h₁_ci : v₁ ≤ spec.cutInSpeed
  · rw [windPower_of_le_cutIn spec h₁_ci]
    exact windPower_nonneg spec v₂ hP
  · push Not at h₁_ci
    have h₂_ci : spec.cutInSpeed < v₂ := lt_of_lt_of_le h₁_ci hle
    by_cases h₂_r : v₂ ≤ spec.ratedSpeed
    · have h₁_r : v₁ ≤ spec.ratedSpeed := le_trans hle h₂_r
      rw [windPower_of_cutIn_lt_le_rated spec h₁_ci h₁_r hv₁,
        windPower_of_cutIn_lt_le_rated spec h₂_ci h₂_r hv₂]
      refine mul_le_mul_of_nonneg_left ?_ hP
      exact div_le_div_of_nonneg_right (sub_le_sub_right hle spec.cutInSpeed) (by linarith)
    · push Not at h₂_r
      rw [windPower_of_rated_lt_le_cutOut spec h₂_ci h₂_r hv₂]
      exact windPower_le_ratedPower spec v₁ hP

/-- Up to the cut-out speed (`v ≤ v_co`), the wind turbine power curve is continuous whenever
`cutInSpeed < ratedSpeed` and `ratedSpeed ≤ cutOutSpeed`. -/
theorem continuousOn_windPower_Iic_cutOut (spec : WindTurbineSpec)
    (hci : spec.cutInSpeed < spec.ratedSpeed) (hco : spec.ratedSpeed ≤ spec.cutOutSpeed) :
    ContinuousOn (windPower spec) (Set.Iic spec.cutOutSpeed) := by
  have h1 : ContinuousOn (windPower spec) (Set.Iic spec.cutInSpeed) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr ?_
    intro v hv
    exact windPower_of_le_cutIn spec hv
  have h2 : ContinuousOn (windPower spec) (Set.Icc spec.cutInSpeed spec.ratedSpeed) := by
    have hlin : Continuous (fun v : ℝ =>
        spec.ratedPower * ((v - spec.cutInSpeed) / (spec.ratedSpeed - spec.cutInSpeed))) :=
      continuous_const.mul ((continuous_id.sub continuous_const).div_const _)
    refine hlin.continuousOn.congr ?_
    intro v hv
    rcases eq_or_lt_of_le hv.1 with rfl | hgt
    · rw [windPower_of_le_cutIn spec le_rfl]
      simp
    · exact windPower_of_cutIn_lt_le_rated spec hgt hv.2 (le_trans hv.2 hco)
  have h3 : ContinuousOn (windPower spec) (Set.Icc spec.ratedSpeed spec.cutOutSpeed) := by
    refine (continuousOn_const (c := spec.ratedPower)).congr ?_
    intro v hv
    rcases eq_or_lt_of_le hv.1 with rfl | hgt
    · rw [windPower_of_cutIn_lt_le_rated spec hci le_rfl hco,
        div_self (sub_ne_zero.mpr hci.ne'), mul_one]
    · exact windPower_of_rated_lt_le_cutOut spec (lt_trans hci hgt) hgt hv.2
  have hunion :
      Set.Iic spec.cutInSpeed ∪
        (Set.Icc spec.cutInSpeed spec.ratedSpeed ∪ Set.Icc spec.ratedSpeed spec.cutOutSpeed) =
        Set.Iic spec.cutOutSpeed := by
    ext v
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
    refine ⟨?_, fun hv => ?_⟩
    · rintro (hv | (⟨_, hv⟩ | ⟨_, hv⟩)) <;> linarith
    · by_cases h₁ : v ≤ spec.cutInSpeed
      · exact Or.inl h₁
      · by_cases h₂ : v ≤ spec.ratedSpeed
        · exact Or.inr (Or.inl ⟨le_of_not_ge h₁, h₂⟩)
        · exact Or.inr (Or.inr ⟨le_of_not_ge h₂, hv⟩)
  rw [← hunion]
  exact h1.union_of_isClosed (h2.union_of_isClosed h3 isClosed_Icc isClosed_Icc)
    isClosed_Iic (isClosed_Icc.union isClosed_Icc)

/-- Concrete wind turbine specification from the Popova Island incentivized configuration
(1077 kW rated capacity, 3 m/s cut-in speed, 12 m/s rated speed, 25 m/s cut-out speed). -/
def popovaWindTurbineSpec : WindTurbineSpec where
  ratedPower := 1077
  cutInSpeed := 3
  ratedSpeed := 12
  cutOutSpeed := 25

/-! ### Microturbine backup model -/

/-- Rated electrical capacity and linear fuel and carbon-emission coefficients of a backup
microturbine generator. -/
@[ext]
structure MicroturbineSpec where
  /-- Rated maximum electrical power capacity (kW). -/
  ratedPower : ℝ
  /-- Fuel consumption per unit electrical energy generated (L/kWh or kg/kWh). -/
  fuelCoeff : ℝ
  /-- Carbon emissions per unit electrical energy generated (kg CO₂/kWh). -/
  emissionCoeff : ℝ

/-- Backup microturbine dispatch (kW) serving residual unserved load `netLoad` up to
`ratedPower`, clamped below at `0`. -/
def microturbineDispatch (spec : MicroturbineSpec) (netLoad : ℝ) : ℝ :=
  min spec.ratedPower (max 0 netLoad)

/-- Unfolding lemma for `microturbineDispatch`. -/
theorem microturbineDispatch_def (spec : MicroturbineSpec) (netLoad : ℝ) :
    microturbineDispatch spec netLoad = min spec.ratedPower (max 0 netLoad) := by
  simp only [microturbineDispatch]

/-- Fuel consumption of the microturbine proportional to generated electrical energy `energy`. -/
def microturbineFuel (spec : MicroturbineSpec) (energy : ℝ) : ℝ :=
  spec.fuelCoeff * energy

/-- Unfolding lemma for `microturbineFuel`. -/
theorem microturbineFuel_def (spec : MicroturbineSpec) (energy : ℝ) :
    microturbineFuel spec energy = spec.fuelCoeff * energy := by
  simp only [microturbineFuel]

/-- Carbon emissions of the microturbine proportional to generated electrical energy `energy`. -/
def microturbineEmissions (spec : MicroturbineSpec) (energy : ℝ) : ℝ :=
  spec.emissionCoeff * energy

/-- Unfolding lemma for `microturbineEmissions`. -/
theorem microturbineEmissions_def (spec : MicroturbineSpec) (energy : ℝ) :
    microturbineEmissions spec energy = spec.emissionCoeff * energy := by
  simp only [microturbineEmissions]

/-- Microturbine dispatch is nonnegative whenever `0 ≤ ratedPower`. -/
theorem microturbineDispatch_nonneg (spec : MicroturbineSpec) (netLoad : ℝ)
    (hP : 0 ≤ spec.ratedPower) : 0 ≤ microturbineDispatch spec netLoad := by
  rw [microturbineDispatch_def]
  exact le_min hP (le_max_left 0 netLoad)

/-- Microturbine dispatch never exceeds `ratedPower`. -/
theorem microturbineDispatch_le_ratedPower (spec : MicroturbineSpec) (netLoad : ℝ) :
    microturbineDispatch spec netLoad ≤ spec.ratedPower := by
  rw [microturbineDispatch_def]
  exact min_le_left _ _

/-- When residual load lies in `[0, ratedPower]`, the microturbine serves the entire residual
load exactly. -/
theorem microturbineDispatch_eq_of_mem_Icc (spec : MicroturbineSpec) {netLoad : ℝ}
    (h₀ : 0 ≤ netLoad) (h₁ : netLoad ≤ spec.ratedPower) :
    microturbineDispatch spec netLoad = netLoad := by
  rw [microturbineDispatch_def, max_eq_right h₀, min_eq_right h₁]

/-- When residual load exceeds `ratedPower` (with `0 ≤ ratedPower`), the microturbine operates
at full `ratedPower`. -/
theorem microturbineDispatch_eq_ratedPower_of_le (spec : MicroturbineSpec) {netLoad : ℝ}
    (hP : 0 ≤ spec.ratedPower) (h₁ : spec.ratedPower ≤ netLoad) :
    microturbineDispatch spec netLoad = spec.ratedPower := by
  rw [microturbineDispatch_def, max_eq_right (le_trans hP h₁), min_eq_left h₁]

/-- Microturbine fuel consumption is nonnegative for nonnegative fuel coefficient and energy. -/
theorem microturbineFuel_nonneg (spec : MicroturbineSpec) {energy : ℝ}
    (hc : 0 ≤ spec.fuelCoeff) (he : 0 ≤ energy) : 0 ≤ microturbineFuel spec energy := by
  rw [microturbineFuel_def]
  exact mul_nonneg hc he

/-- Microturbine fuel consumption is additive in generated energy. -/
theorem microturbineFuel_add (spec : MicroturbineSpec) (e₁ e₂ : ℝ) :
    microturbineFuel spec (e₁ + e₂) =
      microturbineFuel spec e₁ + microturbineFuel spec e₂ := by
  simp only [microturbineFuel_def]
  ring

/-- Microturbine carbon emissions are nonnegative for nonnegative emission coefficient and
energy. -/
theorem microturbineEmissions_nonneg (spec : MicroturbineSpec) {energy : ℝ}
    (hc : 0 ≤ spec.emissionCoeff) (he : 0 ≤ energy) :
    0 ≤ microturbineEmissions spec energy := by
  rw [microturbineEmissions_def]
  exact mul_nonneg hc he

/-- Microturbine carbon emissions are additive in generated energy. -/
theorem microturbineEmissions_add (spec : MicroturbineSpec) (e₁ e₂ : ℝ) :
    microturbineEmissions spec (e₁ + e₂) =
      microturbineEmissions spec e₁ + microturbineEmissions spec e₂ := by
  simp only [microturbineEmissions_def]
  ring

/-- Concrete microturbine specification from the Popova Island incentivized configuration
(1756 kW rated capacity, 0.3 L/kWh fuel coefficient, 0.7 kg CO₂/kWh emission coefficient). -/
def popovaMicroturbineSpec : MicroturbineSpec where
  ratedPower := 1756
  fuelCoeff := 3 / 10
  emissionCoeff := 7 / 10

/-! ### Battery storage SOC model -/

/-- Battery energy storage system parameters: maximum capacity $E_{\mathrm{max}}$ (kWh),
carry-over efficiency $\eta_{\mathrm{co}}$, charging efficiency $\eta_{\mathrm{ch}}$,
discharging efficiency $\eta_{\mathrm{dch}}$, and simulation step $\Delta t$ (h). -/
@[ext]
structure BatterySpec where
  /-- Maximum energy storage capacity (kWh). -/
  maxCapacity : ℝ
  /-- State-of-charge carry-over efficiency per step. -/
  carryOverEff : ℝ
  /-- Charging efficiency. -/
  chargeEff : ℝ
  /-- Discharging efficiency. -/
  dischargeEff : ℝ
  /-- Simulation time step duration (h). -/
  dt : ℝ

/-- Net state-of-charge increment over a single time step due to charging power `pCh` with
charging state `hCh` and discharging power `pDch` with discharging state `hDch`. -/
def batteryNetStep (spec : BatterySpec) (pCh pDch hCh hDch : ℝ) : ℝ :=
  (pCh * spec.dt * spec.chargeEff / spec.maxCapacity) * hCh -
    (pDch * spec.dt / (spec.maxCapacity * spec.dischargeEff)) * hDch

/-- Single-step battery state-of-charge transition $S(h)$ from previous state of charge `soc`. -/
def batterySocStep (spec : BatterySpec) (soc pCh pDch hCh hDch : ℝ) : ℝ :=
  spec.carryOverEff * soc + batteryNetStep spec pCh pDch hCh hDch

/-- Unfolding lemma for `batterySocStep`. -/
theorem batterySocStep_def (spec : BatterySpec) (soc pCh pDch hCh hDch : ℝ) :
    batterySocStep spec soc pCh pDch hCh hDch =
      spec.carryOverEff * soc +
        (pCh * spec.dt * spec.chargeEff / spec.maxCapacity) * hCh -
        (pDch * spec.dt / (spec.maxCapacity * spec.dischargeEff)) * hDch := by
  simp only [batterySocStep, batteryNetStep]
  ring

/-- Multi-step battery state-of-charge trajectory starting from `soc₀` at step `0` and
applying `batterySocStep` at each step `n` with controls `(pCh n, pDch n, hCh n, hDch n)`. -/
def batterySocSeq (spec : BatterySpec) (soc₀ : ℝ) (pCh pDch hCh hDch : ℕ → ℝ) : ℕ → ℝ
  | 0 => soc₀
  | n + 1 =>
      batterySocStep spec (batterySocSeq spec soc₀ pCh pDch hCh hDch n)
        (pCh n) (pDch n) (hCh n) (hDch n)

/-- Base step unfolding for `batterySocSeq`. -/
@[simp]
theorem batterySocSeq_zero (spec : BatterySpec) (soc₀ : ℝ) (pCh pDch hCh hDch : ℕ → ℝ) :
    batterySocSeq spec soc₀ pCh pDch hCh hDch 0 = soc₀ := by
  simp only [batterySocSeq]

/-- Inductive step unfolding for `batterySocSeq`. -/
@[simp]
theorem batterySocSeq_succ (spec : BatterySpec) (soc₀ : ℝ)
    (pCh pDch hCh hDch : ℕ → ℝ) (n : ℕ) :
    batterySocSeq spec soc₀ pCh pDch hCh hDch (n + 1) =
      batterySocStep spec (batterySocSeq spec soc₀ pCh pDch hCh hDch n)
        (pCh n) (pDch n) (hCh n) (hDch n) := by
  simp only [batterySocSeq]

/-- When neither charging nor discharging occurs (`pCh * hCh = 0` and `pDch * hDch = 0`),
the state of charge decays purely by the carry-over efficiency `carryOverEff`. -/
theorem batterySocStep_eq_carryOver_of_idle (spec : BatterySpec) (soc pCh pDch hCh hDch : ℝ)
    (h_ch : pCh * hCh = 0) (h_dch : pDch * hDch = 0) :
    batterySocStep spec soc pCh pDch hCh hDch = spec.carryOverEff * soc := by
  rw [batterySocStep_def]
  have hc : (pCh * spec.dt * spec.chargeEff / spec.maxCapacity) * hCh = 0 := by
    calc
      (pCh * spec.dt * spec.chargeEff / spec.maxCapacity) * hCh =
          (pCh * hCh) * (spec.dt * spec.chargeEff / spec.maxCapacity) := by ring
      _ = 0 := by rw [h_ch, zero_mul]
  have hd : (pDch * spec.dt / (spec.maxCapacity * spec.dischargeEff)) * hDch = 0 := by
    calc
      (pDch * spec.dt / (spec.maxCapacity * spec.dischargeEff)) * hDch =
          (pDch * hDch) * (spec.dt / (spec.maxCapacity * spec.dischargeEff)) := by ring
      _ = 0 := by rw [h_dch, zero_mul]
  rw [hc, hd, add_zero, sub_zero]

/-- Closed-form geometric-series solution of the linear state-of-charge recurrence at step `n`. -/
theorem batterySocSeq_closed_form (spec : BatterySpec) (soc₀ : ℝ)
    (pCh pDch hCh hDch : ℕ → ℝ) (n : ℕ) :
    batterySocSeq spec soc₀ pCh pDch hCh hDch n =
      spec.carryOverEff ^ n * soc₀ +
        ∑ k ∈ Finset.range n,
          spec.carryOverEff ^ (n - 1 - k) *
            batteryNetStep spec (pCh k) (pDch k) (hCh k) (hDch k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [batterySocSeq_succ, batterySocStep, ih, Finset.sum_range_succ]
      have hsub : n + 1 - 1 - n = 0 := by omega
      rw [hsub, pow_zero, one_mul, mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum]
      have hsum :
          ∑ k ∈ Finset.range n,
              spec.carryOverEff *
                (spec.carryOverEff ^ (n - 1 - k) *
                  batteryNetStep spec (pCh k) (pDch k) (hCh k) (hDch k)) =
            ∑ k ∈ Finset.range n,
              spec.carryOverEff ^ (n + 1 - 1 - k) *
                batteryNetStep spec (pCh k) (pDch k) (hCh k) (hDch k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_lt : k < n := Finset.mem_range.mp hk
        have hexp : n + 1 - 1 - k = n - 1 - k + 1 := by omega
        rw [hexp, pow_succ', mul_assoc]
      rw [hsum]
      ring

/-- A single battery step preserves membership in `[0, 1]` whenever the efficiencies, time step,
and charging/discharging powers are physically nonnegative, discharge does not exceed carried-over
SOC, and charging does not push SOC above `1`. -/
theorem batterySocStep_mem_Icc_zero_one (spec : BatterySpec) {soc pCh pDch hCh hDch : ℝ}
    (hE : 0 < spec.maxCapacity) (hch_eff : 0 ≤ spec.chargeEff)
    (hdch_eff : 0 < spec.dischargeEff) (hdt : 0 ≤ spec.dt)
    (hpCh : 0 ≤ pCh) (hhCh : 0 ≤ hCh) (hpDch : 0 ≤ pDch) (hhDch : 0 ≤ hDch)
    (h_lower :
      (pDch * spec.dt / (spec.maxCapacity * spec.dischargeEff)) * hDch ≤
        spec.carryOverEff * soc)
    (h_upper :
      spec.carryOverEff * soc +
        (pCh * spec.dt * spec.chargeEff / spec.maxCapacity) * hCh ≤ 1) :
    batterySocStep spec soc pCh pDch hCh hDch ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, batterySocStep_def]
  have hch_nonneg : 0 ≤ (pCh * spec.dt * spec.chargeEff / spec.maxCapacity) * hCh :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hpCh hdt) hch_eff) hE.le) hhCh
  have hdch_nonneg : 0 ≤ (pDch * spec.dt / (spec.maxCapacity * spec.dischargeEff)) * hDch :=
    mul_nonneg (div_nonneg (mul_nonneg hpDch hdt) (mul_pos hE hdch_eff).le) hhDch
  exact ⟨by linarith, by linarith⟩

/-- Concrete battery storage specification from the Popova Island incentivized configuration
(1783 kWh capacity, 0.999 carry-over efficiency, 0.95 charging/discharging efficiencies,
1 h simulation step). -/
def popovaBatterySpec : BatterySpec where
  maxCapacity := 1783
  carryOverEff := 999 / 1000
  chargeEff := 95 / 100
  dischargeEff := 95 / 100
  dt := 1

/-! ### Low-emissions policy incentives -/

/-- Renewable energy penetration subsidy (USD): equals `totalCapex * threshold` when actual
renewable penetration `actualPenetration` meets or exceeds `threshold`, and `0` otherwise. -/
def renewablePenetrationSubsidy (totalCapex threshold actualPenetration : ℝ) : ℝ :=
  if threshold ≤ actualPenetration then totalCapex * threshold else 0

/-- Unfolding lemma for `renewablePenetrationSubsidy`. -/
theorem renewablePenetrationSubsidy_def (totalCapex threshold actualPenetration : ℝ) :
    renewablePenetrationSubsidy totalCapex threshold actualPenetration =
      if threshold ≤ actualPenetration then totalCapex * threshold else 0 := by
  simp only [renewablePenetrationSubsidy]

/-- Carbon emissions reduction rate relative to the all-microturbine baseline emissions
`baselineEmissions`: $R_{\mathrm{er}} = 1 - E_{\mathrm{actual}} / E_{\mathrm{baseline}}$. -/
def emissionsReductionRate (baselineEmissions actualEmissions : ℝ) : ℝ :=
  1 - actualEmissions / baselineEmissions

/-- Unfolding lemma for `emissionsReductionRate`. -/
theorem emissionsReductionRate_def (baselineEmissions actualEmissions : ℝ) :
    emissionsReductionRate baselineEmissions actualEmissions =
      1 - actualEmissions / baselineEmissions := by
  simp only [emissionsReductionRate]

/-- Zero actual carbon emissions yields a `100%` (`1`) emissions reduction rate. -/
theorem emissionsReductionRate_eq_one_of_zero_emissions (baselineEmissions : ℝ) :
    emissionsReductionRate baselineEmissions 0 = 1 := by
  simp only [emissionsReductionRate, zero_div, sub_zero]

/-- Equal actual and baseline carbon emissions yields a `0%` (`0`) emissions reduction rate
whenever `baselineEmissions ≠ 0`. -/
theorem emissionsReductionRate_eq_zero_of_baseline {baselineEmissions : ℝ}
    (hB : baselineEmissions ≠ 0) :
    emissionsReductionRate baselineEmissions baselineEmissions = 0 := by
  simp only [emissionsReductionRate, div_self hB, sub_self]

/-- Concrete verification separating the remaining-emissions ratio `E_actual / E_MT` from the
emissions reduction rate `R_er = 1 - E_actual / E_MT` at `E_MT = 1000` and `E_actual = 300`. -/
theorem emissionsReductionRate_discrepancy_example :
    (300 : ℝ) / 1000 = 3 / 10 ∧ emissionsReductionRate 1000 300 = 7 / 10 := by
  simp only [emissionsReductionRate]
  norm_num

/-- Intended carbon emissions reduction subsidy (USD): equals `baselineCarbonTax * threshold`
when actual emissions reduction rate `actualReductionRate` meets or exceeds `threshold`,
and `0` otherwise. -/
def emissionsReductionSubsidy (baselineCarbonTax threshold actualReductionRate : ℝ) : ℝ :=
  if threshold ≤ actualReductionRate then baselineCarbonTax * threshold else 0

/-- Unfolding lemma for `emissionsReductionSubsidy`. -/
theorem emissionsReductionSubsidy_def
    (baselineCarbonTax threshold actualReductionRate : ℝ) :
    emissionsReductionSubsidy baselineCarbonTax threshold actualReductionRate =
      if threshold ≤ actualReductionRate then baselineCarbonTax * threshold else 0 := by
  simp only [emissionsReductionSubsidy]

/-- Literal displayed formula for the carbon emissions reduction subsidy in Section II.E,
which reverses the inequality condition to `actualReductionRate ≤ threshold`. -/
def emissionsReductionSubsidyPaper
    (baselineCarbonTax threshold actualReductionRate : ℝ) : ℝ :=
  if actualReductionRate ≤ threshold then baselineCarbonTax * threshold else 0

/-- Unfolding lemma for `emissionsReductionSubsidyPaper`. -/
theorem emissionsReductionSubsidyPaper_def
    (baselineCarbonTax threshold actualReductionRate : ℝ) :
    emissionsReductionSubsidyPaper baselineCarbonTax threshold actualReductionRate =
      if actualReductionRate ≤ threshold then baselineCarbonTax * threshold else 0 := by
  simp only [emissionsReductionSubsidyPaper]

/-- The renewable penetration subsidy is nonnegative for nonnegative total CAPEX and
nonnegative threshold. -/
theorem renewablePenetrationSubsidy_nonneg {totalCapex threshold actualPenetration : ℝ}
    (hC : 0 ≤ totalCapex) (hT : 0 ≤ threshold) :
    0 ≤ renewablePenetrationSubsidy totalCapex threshold actualPenetration := by
  rw [renewablePenetrationSubsidy_def]
  split_ifs
  · exact mul_nonneg hC hT
  · exact le_rfl

/-- The renewable penetration subsidy is monotone nondecreasing in the achieved renewable
penetration rate when `0 ≤ totalCapex` and `0 ≤ threshold`. -/
theorem renewablePenetrationSubsidy_mono_rate {totalCapex threshold R₁ R₂ : ℝ}
    (hC : 0 ≤ totalCapex) (hT : 0 ≤ threshold) (hR : R₁ ≤ R₂) :
    renewablePenetrationSubsidy totalCapex threshold R₁ ≤
      renewablePenetrationSubsidy totalCapex threshold R₂ := by
  rw [renewablePenetrationSubsidy_def, renewablePenetrationSubsidy_def]
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact absurd (le_trans h₁ hR) h₂
  · exact mul_nonneg hC hT
  · exact le_rfl

/-- The intended carbon emissions reduction subsidy is nonnegative for nonnegative baseline
carbon tax and nonnegative threshold. -/
theorem emissionsReductionSubsidy_nonneg
    {baselineCarbonTax threshold actualReductionRate : ℝ}
    (hC : 0 ≤ baselineCarbonTax) (hT : 0 ≤ threshold) :
    0 ≤ emissionsReductionSubsidy baselineCarbonTax threshold actualReductionRate := by
  rw [emissionsReductionSubsidy_def]
  split_ifs
  · exact mul_nonneg hC hT
  · exact le_rfl

/-- The intended carbon emissions reduction subsidy is monotone nondecreasing in the achieved
emissions reduction rate when `0 ≤ baselineCarbonTax` and `0 ≤ threshold`. -/
theorem emissionsReductionSubsidy_mono_rate {baselineCarbonTax threshold R₁ R₂ : ℝ}
    (hC : 0 ≤ baselineCarbonTax) (hT : 0 ≤ threshold) (hR : R₁ ≤ R₂) :
    emissionsReductionSubsidy baselineCarbonTax threshold R₁ ≤
      emissionsReductionSubsidy baselineCarbonTax threshold R₂ := by
  rw [emissionsReductionSubsidy_def, emissionsReductionSubsidy_def]
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact absurd (le_trans h₁ hR) h₂
  · exact mul_nonneg hC hT
  · exact le_rfl

/-- Concrete counterexample to the literal displayed carbon subsidy formula
`emissionsReductionSubsidyPaper`: for `C_tax = 10000` and threshold `T_er = 0.2`, a zero-reduction
configuration (`R_er = 0`) receives `2000`, whereas a compliant configuration (`R_er = 0.5 > T_er`)
receives `0`, while the repaired definition `emissionsReductionSubsidy` behaves properly. -/
theorem emissionsReductionSubsidyPaper_counterexample :
    emissionsReductionSubsidyPaper 10000 (2 / 10) 0 = 2000 ∧
      emissionsReductionSubsidyPaper 10000 (2 / 10) (5 / 10) = 0 ∧
      emissionsReductionSubsidy 10000 (2 / 10) 0 = 0 ∧
      emissionsReductionSubsidy 10000 (2 / 10) (5 / 10) = 2000 := by
  simp only [emissionsReductionSubsidyPaper, emissionsReductionSubsidy]
  norm_num

end

end

end Papers.arxiv_2502_11359
