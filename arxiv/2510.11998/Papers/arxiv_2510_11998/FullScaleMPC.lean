module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Sonja Wogrin,
   "Distributed Stochastic Model Predictive Control with Temporal Aggregation for the Joint
   Dispatch of Cascaded Hydropower and Renewables", arXiv:2510.11998,
   https://arxiv.org/abs/2510.11998. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.StochasticProgramming.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Full-Scale Centralized Stochastic MPC for Cascaded Hydropower and Renewables

Formalizes the two-stage stochastic mixed-integer quadratic programming (MIQP) dispatch model
for a cascaded run-of-the-river hydropower and variable renewable energy source (CH-vRES) hybrid
system at full temporal resolution (`arXiv:2510.11998`, Section 2.1–2.2).

## Main declarations

- **Cascade plant and dispatch parameters**: `HydroPlant`, `HydroPlant.minHead`,
  `HydroPlant.maxHead`, `CascadeDispatch`, `CascadeDispatch.hydroFactor`, `IsPhysicalDispatch`.
- **Full-scale decision variables**: `FullScaleScenarioDecision`, `FullScaleDecision`.
- **Operational constraints and McCormick relaxation**: `IsFullScaleWaterLevelDyn`,
  `IsFullScaleWaterLevelBoundary`, `IsFullScaleInflow`, `IsFullScaleOutflow`,
  `IsFullScaleRamping`, `IsFullScaleOperationalBounds`, `IsFullScaleHead`,
  `IsFullScaleMcCormick`, `IsFullScaleVRESAndBalance`, `IsFullScaleScenarioFeasible`,
  `IsFullScaleNonAnticipative`, `IsFullScaleFeasible`, `fullScaleFeasibleSet`,
  `IsExactBilinearHydroGen`, `isFullScaleMcCormick_of_exactBilinear`.
- **Objective and optimal value**: `fullScaleScenarioObj`, `fullScaleObj`, `fullScaleOptVal`,
  `fullScaleObj_nonneg`, `bddBelow_fullScaleObj_image`, `fullScaleOptVal_le_of_feasible`.

## Source correspondence

Corresponds to `cas-sc-template.tex` (`arXiv:2510.11998`),
`\label{subsec:prob_statement}` and `\label{subsec:SMPC}`:
- `\label{eq:cen_sto_water_level}`–`\label{eq:cen_sto_water_level_final}`:
  `IsFullScaleWaterLevelDyn`, `IsFullScaleWaterLevelBoundary`.
- `\label{eq:cen_sto_inflow}`–`\label{eq:cen_sto_outflow}`: `IsFullScaleInflow`,
  `IsFullScaleOutflow`.
- `\label{eq:cen_sto_ramping1}`–`\label{eq:cen_sto_ramping2}`: `IsFullScaleRamping`.
- `\label{eq:cen_sto_tr_lim}`–`\label{eq:cen_sto_br_lim}`: `IsFullScaleOperationalBounds`.
- `\label{eq:cen_sto_hydro_gen}`–`\label{eq:cen_sto_McCormick4}`: `IsExactBilinearHydroGen`,
  `IsFullScaleHead`, `IsFullScaleMcCormick`, `isFullScaleMcCormick_of_exactBilinear`.
- `\label{eq:cen_sto_wind}`–`\label{eq:cen_sto_power_balance}`: `IsFullScaleVRESAndBalance`.
- `\label{eq:cen_sto_MPC}` (`\label{eq:cen_sto_obj}`–`\label{eq:cen_sto_MPC_control_vres}`):
  `IsFullScaleNonAnticipative`, `IsFullScaleFeasible`, `fullScaleObj`, `fullScaleOptVal`.

## Formalization Notes

None in the full-scale formulation (Section 2.2); see `README.md#formalization-notes` for
the erratum in Section 2.3.
-/

public section

namespace Papers.arxiv_2510_11998

open Optimization

/-! ### 1. Cascade plant and stochastic dispatch parameters -/

section Parameters

/-- Physical and operational parameters of a single run-of-the-river hydropower plant in the
cascade (`S_n`, `L^0_n`, `L_min_n`, `L_max_n`, `L^tlr_n`, `Q^tr_min_n`, `Q^tr_max_n`,
`Δ^tr_n`, `P^h_min_n`, `P^h_max_n`, `Q^br_min_n`, `η_n`). -/
@[ext]
structure HydroPlant where
  /-- Reservoir surface area `S_n` (m²). -/
  surfaceArea : ℝ
  /-- Current measured reservoir forebay water level `L^0_n` (m). -/
  initLevel : ℝ
  /-- Minimum allowable forebay water level `\underline{L}_n` (m). -/
  minLevel : ℝ
  /-- Maximum allowable forebay water level `\overline{L}_n` (m). -/
  maxLevel : ℝ
  /-- Constant tailrace water level `L^{\mathrm{tlr}}_n` (m). -/
  tailraceLevel : ℝ
  /-- Minimum turbine discharge when active `\underline{Q}^{\mathrm{tr}}_n` (m³/s). -/
  minDischarge : ℝ
  /-- Maximum turbine discharge `\overline{Q}^{\mathrm{tr}}_n` (m³/s). -/
  maxDischarge : ℝ
  /-- Turbine discharge ramp limit `\Delta^{\mathrm{tr}}_n` (m³/s per step). -/
  rampLimit : ℝ
  /-- Minimum hydropower generation when active `\underline{P}^{\mathrm{h}}_n` (MW). -/
  minPower : ℝ
  /-- Maximum hydropower generation `\overline{P}^{\mathrm{h}}_n` (MW). -/
  maxPower : ℝ
  /-- Minimum barrage discharge `\underline{Q}^{\mathrm{br}}_n` (m³/s). -/
  minBarrage : ℝ
  /-- Turbine hydraulic efficiency `\eta_n` (dimensionless). -/
  efficiency : ℝ

/-- Minimum net hydraulic head `\underline{H}_n = \underline{L}_n - L^{\mathrm{tlr}}_n` (m). -/
def HydroPlant.minHead (p : HydroPlant) : ℝ := p.minLevel - p.tailraceLevel

lemma HydroPlant.minHead_def (p : HydroPlant) :
    p.minHead = p.minLevel - p.tailraceLevel := by rfl

@[simp, grind =] lemma HydroPlant.minHead_apply (p : HydroPlant) :
    p.minHead = p.minLevel - p.tailraceLevel := by rfl

/-- Maximum net hydraulic head `\overline{H}_n = \overline{L}_n - L^{\mathrm{tlr}}_n` (m). -/
def HydroPlant.maxHead (p : HydroPlant) : ℝ := p.maxLevel - p.tailraceLevel

lemma HydroPlant.maxHead_def (p : HydroPlant) :
    p.maxHead = p.maxLevel - p.tailraceLevel := by rfl

@[simp, grind =] lemma HydroPlant.maxHead_apply (p : HydroPlant) :
    p.maxHead = p.maxLevel - p.tailraceLevel := by rfl

/-- Parameters of a single-step CH-vRES stochastic MPC dispatch problem with `N` cascaded
hydropower plants, `Ω` scenarios, and prediction horizon `K`. -/
@[ext]
structure CascadeDispatch (N Ω K : ℕ) where
  /-- Scenario probabilities `\pi_\omega`. -/
  pi : Fin Ω → ℝ
  /-- Sampling period duration `\Delta` (s). -/
  delta : ℝ
  /-- Water density `w` (kg/m³). -/
  waterDensity : ℝ
  /-- Gravitational acceleration `g` (m/s²). -/
  gravity : ℝ
  /-- Installed wind capacity `X^{\mathrm{W}}` (MW). -/
  windCapacity : ℝ
  /-- Installed solar capacity `X^{\mathrm{S}}` (MW). -/
  solarCapacity : ℝ
  /-- Parameters for each cascaded hydropower plant `n ∈ Fin N`. -/
  plants : Fin N → HydroPlant
  /-- Forecast external water inflows `\hat{Q}^{\mathrm{ext}}_{n,\omega,t+k}` (m³/s). -/
  extInflow : Fin N → Fin Ω → Fin K → ℝ
  /-- Forecast wind capacity factors `\hat{F}^{\mathrm{W}}_{\omega,t+k}`. -/
  windFactor : Fin Ω → Fin K → ℝ
  /-- Forecast solar capacity factors `\hat{F}^{\mathrm{S}}_{\omega,t+k}`. -/
  solarFactor : Fin Ω → Fin K → ℝ
  /-- Reference power tracking signal `P^{\mathrm{ref}}_{t+k}` (MW). -/
  powerRef : Fin K → ℝ

/-- Hydropower conversion factor `10^{-6} * w * g * \eta_n` (MW / (m⁴/s)). -/
noncomputable def CascadeDispatch.hydroFactor {N Ω K : ℕ} (d : CascadeDispatch N Ω K)
    (n : Fin N) : ℝ :=
  (10 : ℝ) ^ (-6 : ℤ) * d.waterDensity * d.gravity * (d.plants n).efficiency

lemma CascadeDispatch.hydroFactor_def {N Ω K : ℕ} (d : CascadeDispatch N Ω K) (n : Fin N) :
    d.hydroFactor n =
      (10 : ℝ) ^ (-6 : ℤ) * d.waterDensity * d.gravity * (d.plants n).efficiency := by
  rfl

@[simp, grind =] lemma CascadeDispatch.hydroFactor_apply {N Ω K : ℕ} (d : CascadeDispatch N Ω K)
    (n : Fin N) :
    d.hydroFactor n =
      (10 : ℝ) ^ (-6 : ℤ) * d.waterDensity * d.gravity * (d.plants n).efficiency := by
  rfl

/-- Standing physical parameter positivity and probability-simplex assumptions for a
`CascadeDispatch` instance: nonempty cascade and horizon, probability weights `\pi`, positive
sampling time `\Delta`, positive reservoir areas `S_n`, and nonnegative density, gravity,
efficiencies, and discharge bounds. -/
def IsPhysicalDispatch {N Ω K : ℕ} (d : CascadeDispatch N Ω K) : Prop :=
  0 < N ∧ 0 < K ∧ IsProbWeights d.pi ∧ 0 < d.delta ∧
    0 ≤ d.waterDensity ∧ 0 ≤ d.gravity ∧
    (∀ n, 0 < (d.plants n).surfaceArea) ∧
    (∀ n, 0 ≤ (d.plants n).efficiency) ∧
    (∀ n, 0 ≤ (d.plants n).minDischarge) ∧
    (∀ n, 0 ≤ (d.plants n).maxDischarge)

lemma isPhysicalDispatch_def {N Ω K : ℕ} (d : CascadeDispatch N Ω K) :
    IsPhysicalDispatch d =
      (0 < N ∧ 0 < K ∧ IsProbWeights d.pi ∧ 0 < d.delta ∧
        0 ≤ d.waterDensity ∧ 0 ≤ d.gravity ∧
        (∀ n, 0 < (d.plants n).surfaceArea) ∧
        (∀ n, 0 ≤ (d.plants n).efficiency) ∧
        (∀ n, 0 ≤ (d.plants n).minDischarge) ∧
        (∀ n, 0 ≤ (d.plants n).maxDischarge)) := by
  rfl

@[simp, grind =] lemma isPhysicalDispatch_iff {N Ω K : ℕ} {d : CascadeDispatch N Ω K} :
    IsPhysicalDispatch d ↔
      0 < N ∧ 0 < K ∧ IsProbWeights d.pi ∧ 0 < d.delta ∧
        0 ≤ d.waterDensity ∧ 0 ≤ d.gravity ∧
        (∀ n, 0 < (d.plants n).surfaceArea) ∧
        (∀ n, 0 ≤ (d.plants n).efficiency) ∧
        (∀ n, 0 ≤ (d.plants n).minDischarge) ∧
        (∀ n, 0 ≤ (d.plants n).maxDischarge) := by
  exact Iff.rfl

section PhysicalProjections

variable {N Ω K : ℕ} {d : CascadeDispatch N Ω K}

lemma IsPhysicalDispatch.pos_plants (hd : IsPhysicalDispatch d) : 0 < N :=
  (isPhysicalDispatch_iff.mp hd).1
lemma IsPhysicalDispatch.pos_horizon (hd : IsPhysicalDispatch d) : 0 < K :=
  (isPhysicalDispatch_iff.mp hd).2.1
lemma IsPhysicalDispatch.isProbWeights (hd : IsPhysicalDispatch d) : IsProbWeights d.pi :=
  (isPhysicalDispatch_iff.mp hd).2.2.1
lemma IsPhysicalDispatch.pi_nonneg (hd : IsPhysicalDispatch d) (ω : Fin Ω) : 0 ≤ d.pi ω :=
  hd.isProbWeights.nonneg ω
lemma IsPhysicalDispatch.sum_pi_eq_one (hd : IsPhysicalDispatch d) : ∑ ω : Fin Ω, d.pi ω = 1 :=
  hd.isProbWeights.sum_eq_one
lemma IsPhysicalDispatch.delta_pos (hd : IsPhysicalDispatch d) : 0 < d.delta :=
  (isPhysicalDispatch_iff.mp hd).2.2.2.1
lemma IsPhysicalDispatch.waterDensity_nonneg (hd : IsPhysicalDispatch d) : 0 ≤ d.waterDensity :=
  (isPhysicalDispatch_iff.mp hd).2.2.2.2.1
lemma IsPhysicalDispatch.gravity_nonneg (hd : IsPhysicalDispatch d) : 0 ≤ d.gravity :=
  (isPhysicalDispatch_iff.mp hd).2.2.2.2.2.1
lemma IsPhysicalDispatch.surfaceArea_pos (hd : IsPhysicalDispatch d) (n : Fin N) :
    0 < (d.plants n).surfaceArea :=
  (isPhysicalDispatch_iff.mp hd).2.2.2.2.2.2.1 n
lemma IsPhysicalDispatch.surfaceArea_ne_zero (hd : IsPhysicalDispatch d) (n : Fin N) :
    (d.plants n).surfaceArea ≠ 0 := (hd.surfaceArea_pos n).ne'
lemma IsPhysicalDispatch.efficiency_nonneg (hd : IsPhysicalDispatch d) (n : Fin N) :
    0 ≤ (d.plants n).efficiency :=
  (isPhysicalDispatch_iff.mp hd).2.2.2.2.2.2.2.1 n
lemma IsPhysicalDispatch.minDischarge_nonneg (hd : IsPhysicalDispatch d) (n : Fin N) :
    0 ≤ (d.plants n).minDischarge :=
  (isPhysicalDispatch_iff.mp hd).2.2.2.2.2.2.2.2.1 n
lemma IsPhysicalDispatch.maxDischarge_nonneg (hd : IsPhysicalDispatch d) (n : Fin N) :
    0 ≤ (d.plants n).maxDischarge :=
  (isPhysicalDispatch_iff.mp hd).2.2.2.2.2.2.2.2.2 n

/-- Under physical positivity assumptions, the hydropower conversion factor is nonnegative. -/
theorem IsPhysicalDispatch.hydroFactor_nonneg (hd : IsPhysicalDispatch d) (n : Fin N) :
    0 ≤ d.hydroFactor n := by
  rw [CascadeDispatch.hydroFactor_apply]
  have hw := hd.waterDensity_nonneg
  have hg := hd.gravity_nonneg
  have he := hd.efficiency_nonneg n
  positivity

end PhysicalProjections

end Parameters

/-! ### 2. Full-scale decision variables, constraints, and McCormick envelope -/

section FullScaleFormulation

/-- Scenario-local full-scale decision variables for scenario `\omega` over `N` plants and
horizon `K`. -/
@[ext]
structure FullScaleScenarioDecision (N K : ℕ) where
  /-- Total hybrid system power output `p_{\omega,t+k|t}` (MW). -/
  p : Fin K → ℝ
  /-- Hydropower output `p^{\mathrm{h}}_{n,\omega,t+k|t}` (MW). -/
  pH : Fin N → Fin K → ℝ
  /-- Wind power output `p^{\mathrm{w}}_{\omega,t+k|t}` (MW). -/
  pW : Fin K → ℝ
  /-- Solar PV power output `p^{\mathrm{s}}_{\omega,t+k|t}` (MW). -/
  pS : Fin K → ℝ
  /-- Reservoir forebay water level `l_{n,\omega,t+k|t}` (m). -/
  l : Fin N → Fin K → ℝ
  /-- Total reservoir water inflow `q^{\mathrm{in}}_{n,\omega,t+k|t}` (m³/s). -/
  qIn : Fin N → Fin K → ℝ
  /-- Total reservoir water outflow `q^{\mathrm{out}}_{n,\omega,t+k|t}` (m³/s). -/
  qOut : Fin N → Fin K → ℝ
  /-- Turbine discharge `q^{\mathrm{tr}}_{n,\omega,t+k|t}` (m³/s). -/
  qTr : Fin N → Fin K → ℝ
  /-- Barrage discharge `q^{\mathrm{br}}_{n,\omega,t+k|t}` (m³/s). -/
  qBr : Fin N → Fin K → ℝ
  /-- Net hydraulic head `h_{n,\omega,t+k|t}` (m). -/
  h : Fin N → Fin K → ℝ
  /-- Binary turbine on/off status `b_{n,\omega,t+k|t} ∈ \{0, 1\}`. -/
  b : Fin N → Fin K → ℝ

/-- Complete decision vector `\boldsymbol{z}` of the full-scale centralized stochastic MPC
scheme, bundling first-stage decisions `uH`, `uVRES` with scenario trajectories `scen`. -/
@[ext]
structure FullScaleDecision (N Ω K : ℕ) where
  /-- First-stage hydropower control action `\boldsymbol{u}^{\mathrm{h}}_{n,t|t}` at `k = 0`. -/
  uH : Fin N → ℝ × ℝ
  /-- First-stage vRES control action `\boldsymbol{u}^{\mathrm{vRES}}_{t|t}` at `k = 0`. -/
  uVRES : ℝ × ℝ
  /-- Second-stage scenario trajectories indexed by `\omega ∈ Fin Ω`. -/
  scen : Fin Ω → FullScaleScenarioDecision N K

variable {N Ω K : ℕ}

/-- Full-scale reservoir water-level evolution constraint for `k ∈ K \ \{0\}`. -/
def IsFullScaleWaterLevelDyn (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) : Prop :=
  ∀ (n : Fin N) (k : Fin K), 0 < k.1 →
    s.l n k = s.l n ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ +
      (s.qIn n k - s.qOut n k) * d.delta / (d.plants n).surfaceArea

lemma isFullScaleWaterLevelDyn_def (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) :
    IsFullScaleWaterLevelDyn d s =
      (∀ (n : Fin N) (k : Fin K), 0 < k.1 →
        s.l n k = s.l n ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ +
          (s.qIn n k - s.qOut n k) * d.delta / (d.plants n).surfaceArea) := by
  rfl

/-- Full-scale initial and terminal forebay water-level boundary conditions. -/
def IsFullScaleWaterLevelBoundary (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) : Prop :=
  ∀ (hk : 0 < K) (n : Fin N),
    s.l n ⟨0, hk⟩ = (d.plants n).initLevel ∧
      s.l n ⟨K - 1, Nat.sub_lt hk Nat.one_pos⟩ = (d.plants n).initLevel

lemma isFullScaleWaterLevelBoundary_def (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) :
    IsFullScaleWaterLevelBoundary d s =
      (∀ (hk : 0 < K) (n : Fin N),
        s.l n ⟨0, hk⟩ = (d.plants n).initLevel ∧
          s.l n ⟨K - 1, Nat.sub_lt hk Nat.one_pos⟩ = (d.plants n).initLevel) := by
  rfl

/-- Full-scale cascaded inflow balance across plants `n = 0` and `n > 0`. -/
def IsFullScaleInflow (d : CascadeDispatch N Ω K) (ω : Fin Ω)
    (s : FullScaleScenarioDecision N K) : Prop :=
  ∀ (n : Fin N) (k : Fin K),
    (0 < n.1 → s.qIn n k =
      s.qBr ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.1 1) n.2⟩ k +
      s.qTr ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.1 1) n.2⟩ k +
      d.extInflow n ω k) ∧
    (n.1 = 0 → s.qIn n k = d.extInflow n ω k)

lemma isFullScaleInflow_def (d : CascadeDispatch N Ω K) (ω : Fin Ω)
    (s : FullScaleScenarioDecision N K) :
    IsFullScaleInflow d ω s =
      (∀ (n : Fin N) (k : Fin K),
        (0 < n.1 → s.qIn n k =
          s.qBr ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.1 1) n.2⟩ k +
          s.qTr ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le n.1 1) n.2⟩ k +
          d.extInflow n ω k) ∧
        (n.1 = 0 → s.qIn n k = d.extInflow n ω k)) := by
  rfl

/-- Full-scale total reservoir outflow balance
`q^{\mathrm{out}} = q^{\mathrm{br}} + q^{\mathrm{tr}}`. -/
def IsFullScaleOutflow (s : FullScaleScenarioDecision N K) : Prop :=
  ∀ (n : Fin N) (k : Fin K), s.qOut n k = s.qBr n k + s.qTr n k

lemma isFullScaleOutflow_def (s : FullScaleScenarioDecision N K) :
    IsFullScaleOutflow s =
      (∀ (n : Fin N) (k : Fin K), s.qOut n k = s.qBr n k + s.qTr n k) := by
  rfl

/-- Full-scale bidirectional turbine discharge ramping limits for `k ∈ K \ \{0\}`. -/
def IsFullScaleRamping (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) : Prop :=
  ∀ (n : Fin N) (k : Fin K), 0 < k.1 →
    s.qTr n k - s.qTr n ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ ≤
      (d.plants n).rampLimit ∧
    s.qTr n ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ - s.qTr n k ≤
      (d.plants n).rampLimit

lemma isFullScaleRamping_def (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) :
    IsFullScaleRamping d s =
      (∀ (n : Fin N) (k : Fin K), 0 < k.1 →
        s.qTr n k - s.qTr n ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ ≤
          (d.plants n).rampLimit ∧
        s.qTr n ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ - s.qTr n k ≤
          (d.plants n).rampLimit) := by
  rfl

/-- Full-scale discharge, hydropower, binary commitment, forebay water level, and barrage limits. -/
def IsFullScaleOperationalBounds (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) : Prop :=
  ∀ (n : Fin N) (k : Fin K),
    (s.b n k * (d.plants n).minDischarge ≤ s.qTr n k ∧
      s.qTr n k ≤ (d.plants n).maxDischarge * s.b n k) ∧
    (s.b n k * (d.plants n).minPower ≤ s.pH n k ∧
      s.pH n k ≤ (d.plants n).maxPower * s.b n k) ∧
    (s.b n k = 0 ∨ s.b n k = 1) ∧
    ((d.plants n).minLevel ≤ s.l n k ∧ s.l n k ≤ (d.plants n).maxLevel) ∧
    (d.plants n).minBarrage ≤ s.qBr n k

lemma isFullScaleOperationalBounds_def (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) :
    IsFullScaleOperationalBounds d s =
      (∀ (n : Fin N) (k : Fin K),
        (s.b n k * (d.plants n).minDischarge ≤ s.qTr n k ∧
          s.qTr n k ≤ (d.plants n).maxDischarge * s.b n k) ∧
        (s.b n k * (d.plants n).minPower ≤ s.pH n k ∧
          s.pH n k ≤ (d.plants n).maxPower * s.b n k) ∧
        (s.b n k = 0 ∨ s.b n k = 1) ∧
        ((d.plants n).minLevel ≤ s.l n k ∧ s.l n k ≤ (d.plants n).maxLevel) ∧
        (d.plants n).minBarrage ≤ s.qBr n k) := by
  rfl

/-- Full-scale net hydraulic head definition `h = l - L^{\mathrm{tlr}}`. -/
def IsFullScaleHead (d : CascadeDispatch N Ω K) (s : FullScaleScenarioDecision N K) : Prop :=
  ∀ (n : Fin N) (k : Fin K), s.h n k = s.l n k - (d.plants n).tailraceLevel

lemma isFullScaleHead_def (d : CascadeDispatch N Ω K) (s : FullScaleScenarioDecision N K) :
    IsFullScaleHead d s =
      (∀ (n : Fin N) (k : Fin K), s.h n k = s.l n k - (d.plants n).tailraceLevel) := by
  rfl

/-- Original bilinear hydropower generation equation `p^h = 10^{-6} w g \eta_n q^{tr} h`. -/
def IsExactBilinearHydroGen (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) : Prop :=
  ∀ (n : Fin N) (k : Fin K), s.pH n k = d.hydroFactor n * s.qTr n k * s.h n k

lemma isExactBilinearHydroGen_def (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) :
    IsExactBilinearHydroGen d s =
      (∀ (n : Fin N) (k : Fin K), s.pH n k = d.hydroFactor n * s.qTr n k * s.h n k) := by
  rfl

/-- Full-scale McCormick convex envelope constraints on hydropower generation. -/
def IsFullScaleMcCormick (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) : Prop :=
  ∀ (n : Fin N) (k : Fin K),
    d.hydroFactor n * (d.plants n).minHead * s.qTr n k ≤ s.pH n k ∧
    d.hydroFactor n * ((d.plants n).maxDischarge * s.h n k +
      (d.plants n).maxHead * s.qTr n k -
      (d.plants n).maxDischarge * (d.plants n).maxHead) ≤ s.pH n k ∧
    s.pH n k ≤ d.hydroFactor n * (d.plants n).maxHead * s.qTr n k ∧
    s.pH n k ≤ d.hydroFactor n * ((d.plants n).maxDischarge * s.h n k +
      (d.plants n).minHead * s.qTr n k -
      (d.plants n).maxDischarge * (d.plants n).minHead)

lemma isFullScaleMcCormick_def (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) :
    IsFullScaleMcCormick d s =
      (∀ (n : Fin N) (k : Fin K),
        d.hydroFactor n * (d.plants n).minHead * s.qTr n k ≤ s.pH n k ∧
        d.hydroFactor n * ((d.plants n).maxDischarge * s.h n k +
          (d.plants n).maxHead * s.qTr n k -
          (d.plants n).maxDischarge * (d.plants n).maxHead) ≤ s.pH n k ∧
        s.pH n k ≤ d.hydroFactor n * (d.plants n).maxHead * s.qTr n k ∧
        s.pH n k ≤ d.hydroFactor n * ((d.plants n).maxDischarge * s.h n k +
          (d.plants n).minHead * s.qTr n k -
          (d.plants n).maxDischarge * (d.plants n).minHead)) := by
  rfl

/-- Any exact bilinear hydropower output over `[0, \overline{Q}^{tr}_n] × [\underline{H}_n,
\overline{H}_n]` satisfies the four McCormick envelope inequalities when `hydroFactor n ≥ 0`. -/
theorem isFullScaleMcCormick_of_exactBilinear {d : CascadeDispatch N Ω K}
    {s : FullScaleScenarioDecision N K} (hc : ∀ n, 0 ≤ d.hydroFactor n)
    (hBil : IsExactBilinearHydroGen d s)
    (hq : ∀ n k, 0 ≤ s.qTr n k ∧ s.qTr n k ≤ (d.plants n).maxDischarge)
    (hh : ∀ n k, (d.plants n).minHead ≤ s.h n k ∧ s.h n k ≤ (d.plants n).maxHead) :
    IsFullScaleMcCormick d s := by
  rw [isFullScaleMcCormick_def]
  rw [isExactBilinearHydroGen_def] at hBil
  intro n k
  have hcn := hc n
  have hpeq := hBil n k
  obtain ⟨hq0, hqmax⟩ := hq n k
  obtain ⟨hhmin, hhmax⟩ := hh n k
  have h1 : 0 ≤ (s.qTr n k) * (s.h n k - (d.plants n).minHead) :=
    mul_nonneg hq0 (sub_nonneg.mpr hhmin)
  have h2 : 0 ≤ ((d.plants n).maxDischarge - s.qTr n k) * ((d.plants n).maxHead - s.h n k) :=
    mul_nonneg (sub_nonneg.mpr hqmax) (sub_nonneg.mpr hhmax)
  have h3 : 0 ≤ (s.qTr n k) * ((d.plants n).maxHead - s.h n k) :=
    mul_nonneg hq0 (sub_nonneg.mpr hhmax)
  have h4 : 0 ≤ ((d.plants n).maxDischarge - s.qTr n k) * (s.h n k - (d.plants n).minHead) :=
    mul_nonneg (sub_nonneg.mpr hqmax) (sub_nonneg.mpr hhmin)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hpeq]
  · have := mul_nonneg hcn h1; linarith
  · have := mul_nonneg hcn h2; linarith
  · have := mul_nonneg hcn h3; linarith
  · have := mul_nonneg hcn h4; linarith

/-- Full-scale wind, solar, and total hybrid power balance constraints. -/
def IsFullScaleVRESAndBalance (d : CascadeDispatch N Ω K) (ω : Fin Ω)
    (s : FullScaleScenarioDecision N K) : Prop :=
  (∀ k : Fin K, 0 ≤ s.pW k ∧ s.pW k ≤ d.windFactor ω k * d.windCapacity) ∧
  (∀ k : Fin K, 0 ≤ s.pS k ∧ s.pS k ≤ d.solarFactor ω k * d.solarCapacity) ∧
  (∀ k : Fin K, s.p k = (∑ n : Fin N, s.pH n k) + s.pW k + s.pS k)

lemma isFullScaleVRESAndBalance_def (d : CascadeDispatch N Ω K) (ω : Fin Ω)
    (s : FullScaleScenarioDecision N K) :
    IsFullScaleVRESAndBalance d ω s =
      ((∀ k : Fin K, 0 ≤ s.pW k ∧ s.pW k ≤ d.windFactor ω k * d.windCapacity) ∧
      (∀ k : Fin K, 0 ≤ s.pS k ∧ s.pS k ≤ d.solarFactor ω k * d.solarCapacity) ∧
      (∀ k : Fin K, s.p k = (∑ n : Fin N, s.pH n k) + s.pW k + s.pS k)) := by
  rfl

/-- Complete scenario-wise feasibility predicate for a full-scale trajectory `s` under scenario
`\omega`. -/
def IsFullScaleScenarioFeasible (d : CascadeDispatch N Ω K) (ω : Fin Ω)
    (s : FullScaleScenarioDecision N K) : Prop :=
  IsFullScaleWaterLevelDyn d s ∧
  IsFullScaleWaterLevelBoundary d s ∧
  IsFullScaleInflow d ω s ∧
  IsFullScaleOutflow s ∧
  IsFullScaleRamping d s ∧
  IsFullScaleOperationalBounds d s ∧
  IsFullScaleHead d s ∧
  IsFullScaleMcCormick d s ∧
  IsFullScaleVRESAndBalance d ω s

lemma isFullScaleScenarioFeasible_def (d : CascadeDispatch N Ω K) (ω : Fin Ω)
    (s : FullScaleScenarioDecision N K) :
    IsFullScaleScenarioFeasible d ω s =
      (IsFullScaleWaterLevelDyn d s ∧
        IsFullScaleWaterLevelBoundary d s ∧
        IsFullScaleInflow d ω s ∧
        IsFullScaleOutflow s ∧
        IsFullScaleRamping d s ∧
        IsFullScaleOperationalBounds d s ∧
        IsFullScaleHead d s ∧
        IsFullScaleMcCormick d s ∧
        IsFullScaleVRESAndBalance d ω s) := by
  rfl

@[simp, grind =] lemma isFullScaleScenarioFeasible_iff {d : CascadeDispatch N Ω K} {ω : Fin Ω}
    {s : FullScaleScenarioDecision N K} :
    IsFullScaleScenarioFeasible d ω s ↔
      IsFullScaleWaterLevelDyn d s ∧
        IsFullScaleWaterLevelBoundary d s ∧
        IsFullScaleInflow d ω s ∧
        IsFullScaleOutflow s ∧
        IsFullScaleRamping d s ∧
        IsFullScaleOperationalBounds d s ∧
        IsFullScaleHead d s ∧
        IsFullScaleMcCormick d s ∧
        IsFullScaleVRESAndBalance d ω s := by
  exact Iff.rfl

section ScenarioProjections

variable {d : CascadeDispatch N Ω K} {ω : Fin Ω} {s : FullScaleScenarioDecision N K}

lemma IsFullScaleScenarioFeasible.waterLevelDyn (h : IsFullScaleScenarioFeasible d ω s) :
    IsFullScaleWaterLevelDyn d s := (isFullScaleScenarioFeasible_iff.mp h).1
lemma IsFullScaleScenarioFeasible.waterLevelBoundary (h : IsFullScaleScenarioFeasible d ω s) :
    IsFullScaleWaterLevelBoundary d s := (isFullScaleScenarioFeasible_iff.mp h).2.1
lemma IsFullScaleScenarioFeasible.inflow (h : IsFullScaleScenarioFeasible d ω s) :
    IsFullScaleInflow d ω s := (isFullScaleScenarioFeasible_iff.mp h).2.2.1
lemma IsFullScaleScenarioFeasible.outflow (h : IsFullScaleScenarioFeasible d ω s) :
    IsFullScaleOutflow s := (isFullScaleScenarioFeasible_iff.mp h).2.2.2.1
lemma IsFullScaleScenarioFeasible.ramping (h : IsFullScaleScenarioFeasible d ω s) :
    IsFullScaleRamping d s := (isFullScaleScenarioFeasible_iff.mp h).2.2.2.2.1
lemma IsFullScaleScenarioFeasible.operationalBounds (h : IsFullScaleScenarioFeasible d ω s) :
    IsFullScaleOperationalBounds d s := (isFullScaleScenarioFeasible_iff.mp h).2.2.2.2.2.1
lemma IsFullScaleScenarioFeasible.head (h : IsFullScaleScenarioFeasible d ω s) :
    IsFullScaleHead d s := (isFullScaleScenarioFeasible_iff.mp h).2.2.2.2.2.2.1
lemma IsFullScaleScenarioFeasible.mcCormick (h : IsFullScaleScenarioFeasible d ω s) :
    IsFullScaleMcCormick d s := (isFullScaleScenarioFeasible_iff.mp h).2.2.2.2.2.2.2.1
lemma IsFullScaleScenarioFeasible.vresAndBalance (h : IsFullScaleScenarioFeasible d ω s) :
    IsFullScaleVRESAndBalance d ω s := (isFullScaleScenarioFeasible_iff.mp h).2.2.2.2.2.2.2.2

/-- Nonnegativity of full-scale turbine discharge under `minDischarge ≥ 0` and binary bounds. -/
theorem IsFullScaleScenarioFeasible.qTr_nonneg (h : IsFullScaleScenarioFeasible d ω s)
    (hqmin : ∀ n, 0 ≤ (d.plants n).minDischarge) (n : Fin N) (k : Fin K) :
    0 ≤ s.qTr n k := by
  have hop := h.operationalBounds
  rw [isFullScaleOperationalBounds_def] at hop
  have hb := hop n k
  rcases hb.2.2.1 with h0 | h1
  · have hle := hb.1.1; rw [h0, zero_mul] at hle; exact hle
  · have hle := hb.1.1; rw [h1, one_mul] at hle; exact le_trans (hqmin n) hle

/-- Full-scale hydraulic head lies in `[\underline{H}_n, \overline{H}_n]`. -/
theorem IsFullScaleScenarioFeasible.head_bounds (h : IsFullScaleScenarioFeasible d ω s)
    (n : Fin N) (k : Fin K) :
    (d.plants n).minHead ≤ s.h n k ∧ s.h n k ≤ (d.plants n).maxHead := by
  have hop := h.operationalBounds
  rw [isFullScaleOperationalBounds_def] at hop
  have hl := (hop n k).2.2.2.1
  have hhd := h.head
  rw [isFullScaleHead_def] at hhd
  have hh := hhd n k
  rw [HydroPlant.minHead_apply, HydroPlant.maxHead_apply, hh]
  constructor <;> linarith

end ScenarioProjections

/-- Non-anticipativity constraints linking first-stage decisions `\boldsymbol{u}^{\mathrm{h}}`,
`\boldsymbol{u}^{\mathrm{vRES}}` to scenario decisions at `k = 0`. -/
def IsFullScaleNonAnticipative (z : FullScaleDecision N Ω K) : Prop :=
  ∀ hk : 0 < K,
    (∀ (n : Fin N) (ω : Fin Ω),
      ((z.scen ω).qBr n ⟨0, hk⟩, (z.scen ω).qTr n ⟨0, hk⟩) = z.uH n) ∧
    (∀ ω : Fin Ω, ((z.scen ω).pW ⟨0, hk⟩, (z.scen ω).pS ⟨0, hk⟩) = z.uVRES)

lemma isFullScaleNonAnticipative_def (z : FullScaleDecision N Ω K) :
    IsFullScaleNonAnticipative z =
      (∀ hk : 0 < K,
        (∀ (n : Fin N) (ω : Fin Ω),
          ((z.scen ω).qBr n ⟨0, hk⟩, (z.scen ω).qTr n ⟨0, hk⟩) = z.uH n) ∧
        (∀ ω : Fin Ω, ((z.scen ω).pW ⟨0, hk⟩, (z.scen ω).pS ⟨0, hk⟩) = z.uVRES)) := by
  rfl

/-- Full-scale centralized stochastic MPC feasibility predicate. -/
def IsFullScaleFeasible (d : CascadeDispatch N Ω K) (z : FullScaleDecision N Ω K) : Prop :=
  (∀ ω : Fin Ω, IsFullScaleScenarioFeasible d ω (z.scen ω)) ∧ IsFullScaleNonAnticipative z

lemma isFullScaleFeasible_def (d : CascadeDispatch N Ω K) (z : FullScaleDecision N Ω K) :
    IsFullScaleFeasible d z =
      ((∀ ω : Fin Ω, IsFullScaleScenarioFeasible d ω (z.scen ω)) ∧
        IsFullScaleNonAnticipative z) := by
  rfl

@[simp, grind =] lemma isFullScaleFeasible_iff {d : CascadeDispatch N Ω K}
    {z : FullScaleDecision N Ω K} :
    IsFullScaleFeasible d z ↔
      (∀ ω : Fin Ω, IsFullScaleScenarioFeasible d ω (z.scen ω)) ∧
        IsFullScaleNonAnticipative z := by
  exact Iff.rfl

/-- Feasible set of the full-scale centralized stochastic MPC problem. -/
def fullScaleFeasibleSet (d : CascadeDispatch N Ω K) : Set (FullScaleDecision N Ω K) :=
  {z | IsFullScaleFeasible d z}

lemma fullScaleFeasibleSet_def (d : CascadeDispatch N Ω K) :
    fullScaleFeasibleSet d = {z | IsFullScaleFeasible d z} := by
  rfl

@[simp, grind =] lemma mem_fullScaleFeasibleSet_iff {d : CascadeDispatch N Ω K}
    {z : FullScaleDecision N Ω K} :
    z ∈ fullScaleFeasibleSet d ↔ IsFullScaleFeasible d z := by
  exact Iff.rfl

/-! ### 3. Full-scale objective and optimal value -/

/-- Scenario-level squared tracking objective
`\sum_{k \in K} (p_{\omega,t+k|t} - P^{ref}_{t+k})^2`. -/
def fullScaleScenarioObj (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) : ℝ :=
  ∑ k : Fin K, (s.p k - d.powerRef k) ^ 2

lemma fullScaleScenarioObj_def (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) :
    fullScaleScenarioObj d s = ∑ k : Fin K, (s.p k - d.powerRef k) ^ 2 := by
  rfl

@[simp, grind =] lemma fullScaleScenarioObj_apply (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) :
    fullScaleScenarioObj d s = ∑ k : Fin K, (s.p k - d.powerRef k) ^ 2 := by
  rfl

/-- Expected full-scale objective
`F(\boldsymbol{z}) = \sum_{\omega} \pi_\omega F_\omega(\boldsymbol{z}_\omega)`. -/
def fullScaleObj (d : CascadeDispatch N Ω K) (z : FullScaleDecision N Ω K) : ℝ :=
  ∑ ω : Fin Ω, d.pi ω * fullScaleScenarioObj d (z.scen ω)

lemma fullScaleObj_def (d : CascadeDispatch N Ω K) (z : FullScaleDecision N Ω K) :
    fullScaleObj d z = ∑ ω : Fin Ω, d.pi ω * fullScaleScenarioObj d (z.scen ω) := by
  rfl

@[simp, grind =] lemma fullScaleObj_apply (d : CascadeDispatch N Ω K)
    (z : FullScaleDecision N Ω K) :
    fullScaleObj d z = ∑ ω : Fin Ω, d.pi ω * fullScaleScenarioObj d (z.scen ω) := by
  rfl

/-- Optimal objective value `F^{\star}` of the full-scale centralized stochastic MPC problem. -/
noncomputable def fullScaleOptVal (d : CascadeDispatch N Ω K) : ℝ :=
  sInf (fullScaleObj d '' fullScaleFeasibleSet d)

lemma fullScaleOptVal_def (d : CascadeDispatch N Ω K) :
    fullScaleOptVal d = sInf (fullScaleObj d '' fullScaleFeasibleSet d) := by
  rfl

/-- Nonnegativity of `fullScaleScenarioObj`. -/
theorem fullScaleScenarioObj_nonneg (d : CascadeDispatch N Ω K)
    (s : FullScaleScenarioDecision N K) :
    0 ≤ fullScaleScenarioObj d s := by
  rw [fullScaleScenarioObj_apply]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `fullScaleObj` when scenario probabilities are nonnegative. -/
theorem fullScaleObj_nonneg {d : CascadeDispatch N Ω K} (hpi : ∀ ω, 0 ≤ d.pi ω)
    (z : FullScaleDecision N Ω K) :
    0 ≤ fullScaleObj d z := by
  rw [fullScaleObj_apply]
  exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hpi ω) (fullScaleScenarioObj_nonneg d (z.scen ω))

/-- Lower-boundedness of any image of `fullScaleObj` when scenario probabilities are nonnegative. -/
theorem bddBelow_fullScaleObj_image {d : CascadeDispatch N Ω K} (hpi : ∀ ω, 0 ≤ d.pi ω)
    (S : Set (FullScaleDecision N Ω K)) :
    BddBelow (fullScaleObj d '' S) :=
  ⟨0, by rintro _ ⟨z, _, rfl⟩; exact fullScaleObj_nonneg hpi z⟩

/-- Every feasible full-scale solution bounds `fullScaleOptVal d` from above when probabilities are
nonnegative. -/
theorem fullScaleOptVal_le_of_feasible {d : CascadeDispatch N Ω K} (hpi : ∀ ω, 0 ≤ d.pi ω)
    {z : FullScaleDecision N Ω K} (hz : IsFullScaleFeasible d z) :
    fullScaleOptVal d ≤ fullScaleObj d z := by
  rw [fullScaleOptVal_def]
  exact csInf_le (bddBelow_fullScaleObj_image hpi _) ⟨z, hz, rfl⟩

end FullScaleFormulation

end Papers.arxiv_2510_11998
