module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Cheng, Liangqi Cheng, Xiwen Bai,
   "Dynamic Carbon Intensity Indicator (CII) Management in Stochastic Tramp Shipping Market",
   arXiv:2511.14471, https://arxiv.org/abs/2511.14471v1, DOI:
   https://doi.org/10.1016/j.tra.2026.105059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14471.MarketScenarios
public import Papers.arxiv_2511_14471.RouteSearch
public import Papers.arxiv_2511_14471.RouteTransition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Stage Stochastic Fleet Deployment Parameters, Decisions, and Objectives

Formalization in Lean with standard axioms of the index sets, network topology, deterministic and
stochastic parameters, two-stage decision variables, objective functionals (Section 4.2, Equation
(5)), scenario-parameter scaling (Section 6.1, and
Appendix A.1), fleet normalized deviation (Section 6.2), and
probability-weighted mean scenario parameters for the Expected-Value (`EV`) problem (Section
6.4) of Hanyu Cheng, Liangqi Cheng, and Xiwen Bai, *Dynamic Carbon Intensity
Indicator (CII) Management in Stochastic Tramp Shipping Market* (`arXiv:2511.14471v1`).

## Main declarations

- **Topology, deterministic parameters, and scenario parameters**: `FleetTopology`,
  `FleetDetParams`, `ScenarioParams`, `scaleScenarioParams`, `scaleScenarioParams_def`,
  `meanScenarioParams`, `meanScenarioParams_def` (with `@[simp]` coordinate lemmas),
  `TwoStageFleetInstance`.
- **Two-stage decision variables and objective functionals**: `StageOneDecision`,
  `StageTwoDecision`, `FleetDeploymentPlan`, `stageOneCost`, `stageOneCost_def`,
  `stageOneRevenue`, `stageOneRevenue_def`, `stageOneNetCost`, `stageOneNetCost_def`,
  `stageTwoCost`, `stageTwoCost_def`, `stageTwoRevenue`, `stageTwoRevenue_def`, `stageTwoNetCost`,
  `stageTwoNetCost_def`, `fleetExpectedCost`, `fleetExpectedCost_def`, `fleetExpectedRevenue`,
  `fleetExpectedRevenue_def`, `expectedNetCost`, `expectedNetCost_def`, `expectedProfit`,
  `expectedProfit_def`, `expectedNetCost_eq_cost_sub_revenue`, `fleetNormalizedDeviation`,
  `fleetNormalizedDeviation_def`.

## Source correspondence

- `\label{tab:notations}`, `\label{table:parameters_2}`:
  `FleetTopology`, `FleetDetParams`, `ScenarioParams`, `StageOneDecision`, `StageTwoDecision`.
- `\label{eq:obj}` (Section 4.2, Equation (5)): `stageOneCost`, `stageOneRevenue`,
  `stageOneNetCost`, `stageTwoCost`, `stageTwoRevenue`, `stageTwoNetCost`, `fleetExpectedCost`,
  `fleetExpectedRevenue`, `expectedNetCost`, `expectedProfit`.
- `\label{sec:instance}`,
  `\label{appendix:scenarios}`: `scaleScenarioParams`, `fleetNormalizedDeviation`,
  `meanScenarioParams`.

## Formalization notes

- In `\label{eq:obj}` (Equation (5), `arXiv:2511.14471v1`, line 426), the stage-two ballast and
  port slack variables inside the scenario expectation are printed with superscript `1`
  (`T_{vs}^{1,ballast}`, `T_{vs}^{1,port}`) rather than `2` (`T_{vs}^{2,ballast}`,
  `T_{vs}^{2,port}` as defined in `\label{tab:notations}` lines 415–416 and used in
  `\label{eq:service-days_2}` line 478 and `\label{eq:supply_cii}` line 508). `stageTwoCost` uses
  the consistent stage-two scenario variables `portDays2` and `ballastDays2`.
- `FleetTopology.cap_contract_compat` explicitly records `c ∈ capContracts k ↔ k ∈ contractCaps c`
  so that `C_k^{CP}` and `K_c` in Table 4 (`\label{tab:notations}`, lines 352–353) are dual slices
  of contract-capacity compatibility.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2511_14471

/-! ### 1. Topology, Deterministic Parameters, and Stochastic Scenario Parameters -/

/-- Network and compatibility incidence sets for the tramp fleet deployment problem:
available routes `shipRoutes v` (`R_v`), trade-lane-compatible routes `laneShipRoutes i v`
(`R_{iv} ⊆ R_v`), lane contracts `laneContracts i` (`C_i^{TR}`), eligible ships `laneShips i`
(`V_i`), capacity-compatible contracts `capContracts k` (`C_k^{CP}`), and contract-compatible
capacity types `contractCaps c` (`K_c`). -/
structure FleetTopology (V N R K C : Type*) where
  /-- Admissible routes `R_v` for vessel `v`. -/
  shipRoutes : V → Finset R
  /-- Routes `R_{iv} ⊆ R_v` compatible with trade lane `i` and vessel `v`. -/
  laneShipRoutes : N → V → Finset R
  /-- Contract cargoes `C_i^{TR}` associated with trade lane `i`. -/
  laneContracts : N → Finset C
  /-- Vessels `V_i` eligible to serve trade lane `i`. -/
  laneShips : N → Finset V
  /-- Contracts `C_k^{CP}` compatible with cargo capacity type `k`. -/
  capContracts : K → Finset C
  /-- Cargo capacity types `K_c` compatible with contract `c`. -/
  contractCaps : C → Finset K
  /-- Compatibility containment `R_{iv} ⊆ R_v`. -/
  laneShipRoutes_subset : ∀ i v, laneShipRoutes i v ⊆ shipRoutes v
  /-- Duality between capacity-compatible contracts `C_k^{CP}` and contract-compatible capacity
  types `K_c`. -/
  cap_contract_compat : ∀ c k, c ∈ capContracts k ↔ k ∈ contractCaps c

/-- Deterministic operational, cost, emission, distance, and regulatory parameters for stage **P-1**
and ship-level CII compliance. -/
structure FleetDetParams (V N R K C : Type*) (E : V → Type*) where
  /-- Available operating days `T_v^1` of vessel `v` in stage **P-1**. -/
  availDays1 : V → ℝ
  /-- Available operating days `T_v^2` of vessel `v` in stage **P-2**. -/
  availDays2 : V → ℝ
  /-- Vessel `v` cargo capacity `Q_{vk}` for capacity type `k`. -/
  capacity : V → K → ℝ
  /-- Round-trip sailing duration (days) of vessel `v` on route `r` using edge/mode `e`. -/
  roundTripDays : (v : V) → R → E v → ℝ
  /-- Route-transfer sailing duration (days) of vessel `v` from route `r` to `r'`. -/
  transferDays : (v : V) → R → R → E v → ℝ
  /-- Required minimum trip frequency `F_c^1` for contract `c` in stage **P-1**. -/
  freqReq1 : C → ℝ
  /-- Required minimum trip frequency `F_c^2` for contract `c` in stage **P-2**. -/
  freqReq2 : C → ℝ
  /-- Deterministic contract cargo demand `D_c^1` in stage **P-1**. -/
  contractDemand1 : C → ℝ
  /-- Available spot cargo volume `W_{ik}^1` on lane `i` and capacity type `k` in stage **P-1**. -/
  spotAvail1 : N → K → ℝ
  /-- Round-trip operating and fuel cost `c_{vre}^1` in stage **P-1**. -/
  roundTripCost1 : (v : V) → R → E v → ℝ
  /-- Route-transfer cost `c_{vrr'e}^1` in stage **P-1**. -/
  transferCost1 : (v : V) → R → R → E v → ℝ
  /-- Daily ballast sailing cost `c_v^{1,ballast}` of vessel `v` in stage **P-1**. -/
  ballastCostPerDay1 : V → ℝ
  /-- Daily idle port stay cost `c_v^{1,port}` of vessel `v` in stage **P-1**. -/
  portCostPerDay1 : V → ℝ
  /-- Unit spot freight revenue `p_{ik}^1` on lane `i` and capacity type `k` in stage **P-1**. -/
  spotUnitRev1 : N → K → ℝ
  /-- Daily port CO₂ emission rate `E_v^{port}` of vessel `v`. -/
  portEmissionPerDay : V → ℝ
  /-- Round-trip CO₂ emissions `E_{vre}` of vessel `v` on route `r`. -/
  roundTripEmission : (v : V) → R → E v → ℝ
  /-- Route-transfer CO₂ emissions `E_{vrr'e}` of vessel `v` from route `r` to `r'`. -/
  transferEmission : (v : V) → R → R → E v → ℝ
  /-- Daily ballast sailing CO₂ emission rate `E_v^{ballast}` of vessel `v`. -/
  ballastEmissionPerDay : V → ℝ
  /-- Initial cumulative CO₂ emissions `E_v^0` of vessel `v` at start of year. -/
  initEmission : V → ℝ
  /-- Initial cumulative transport work `W_v^0` of vessel `v` at start of year. -/
  initWorkIntensity : V → ℝ
  /-- Laden distance `L_i` (nautical miles) of trade lane `i`. -/
  laneDist : N → ℝ
  /-- Daily ballast sailing distance `L_v^{ballast}` (nautical miles/day) of vessel `v`. -/
  ballastDistPerDay : V → ℝ
  /-- Round-trip distance `L_r^{route}` (nautical miles) of route `r`. -/
  routeDist : R → ℝ
  /-- Route-transfer distance `L_{rr'}^{trans}` (nautical miles) between routes `r` and `r'`. -/
  transferDist : R → R → ℝ
  /-- Initial route indicator `y_{vr}^0 ∈ {0, 1}` of vessel `v` entering stage **P-1**. -/
  initRoute : V → R → ℝ
  /-- Regulatory required CII threshold `CII_v^{req}` for vessel `v`. -/
  ciiThreshold : V → ℝ
  /-- Big-M upper bound `M` linking route selection to round-trip counts. -/
  bigM : ℝ

/-- Second-stage (**P-2**) market and operating parameters in a single scenario realization. -/
structure ScenarioParams (V N R K C : Type*) (E : V → Type*) where
  /-- Scenario contract cargo demand `D_{cs}^2` in stage **P-2**. -/
  contractDemand2 : C → ℝ
  /-- Scenario available spot cargo `W_{iks}^2` on lane `i` and capacity type `k` in **P-2**. -/
  spotAvail2 : N → K → ℝ
  /-- Scenario round-trip operating and fuel cost `c_{vres}^2` in stage **P-2**. -/
  roundTripCost2 : (v : V) → R → E v → ℝ
  /-- Scenario route-transfer cost `c_{vrr'es}^2` in stage **P-2**. -/
  transferCost2 : (v : V) → R → R → E v → ℝ
  /-- Scenario daily ballast sailing cost `c_{vs}^{2,ballast}` of vessel `v` in stage **P-2**. -/
  ballastCostPerDay2 : V → ℝ
  /-- Scenario daily idle port stay cost `c_{vs}^{2,port}` of vessel `v` in stage **P-2**. -/
  portCostPerDay2 : V → ℝ
  /-- Scenario unit spot freight revenue `p_{iks}^2` on lane `i` and type `k` in stage **P-2**. -/
  spotUnitRev2 : N → K → ℝ

/-- Scenario parameter scaling from Section 6.1 and Appendix A.1:
given baseline **P-2** parameters `base` and scenario `s : Fin 13`, fuel/operating costs are scaled
by `fuelFactor s`, contract and spot demands by `demandFactor s`, and spot freight revenues by
`freightFactor s`. -/
noncomputable def scaleScenarioParams {V N R K C : Type*} {E : V → Type*}
    (base : ScenarioParams V N R K C E) (s : Fin 13) : ScenarioParams V N R K C E where
  contractDemand2 c := demandFactor s * base.contractDemand2 c
  spotAvail2 i k := demandFactor s * base.spotAvail2 i k
  roundTripCost2 v r e := fuelFactor s * base.roundTripCost2 v r e
  transferCost2 v r r' e := fuelFactor s * base.transferCost2 v r r' e
  ballastCostPerDay2 v := fuelFactor s * base.ballastCostPerDay2 v
  portCostPerDay2 v := fuelFactor s * base.portCostPerDay2 v
  spotUnitRev2 i k := freightFactor s * base.spotUnitRev2 i k

lemma scaleScenarioParams_def {V N R K C : Type*} {E : V → Type*}
    (base : ScenarioParams V N R K C E) (s : Fin 13) :
    scaleScenarioParams base s =
      { contractDemand2 := fun c ↦ demandFactor s * base.contractDemand2 c
        spotAvail2 := fun i k ↦ demandFactor s * base.spotAvail2 i k
        roundTripCost2 := fun v r e ↦ fuelFactor s * base.roundTripCost2 v r e
        transferCost2 := fun v r r' e ↦ fuelFactor s * base.transferCost2 v r r' e
        ballastCostPerDay2 := fun v ↦ fuelFactor s * base.ballastCostPerDay2 v
        portCostPerDay2 := fun v ↦ fuelFactor s * base.portCostPerDay2 v
        spotUnitRev2 := fun i k ↦ freightFactor s * base.spotUnitRev2 i k } := by
  rfl

/-- Probability-weighted mean second-stage scenario parameters `\bar{\xi}_p = ∑ s, p s * \xi_s`
used to define the deterministic Expected-Value (**EV**) problem in Section 6.4. -/
def meanScenarioParams {V N R K C S : Type*} {E : V → Type*} [Fintype S]
    (p : S → ℝ) (scen : S → ScenarioParams V N R K C E) : ScenarioParams V N R K C E where
  contractDemand2 c := ∑ s : S, p s * (scen s).contractDemand2 c
  spotAvail2 i k := ∑ s : S, p s * (scen s).spotAvail2 i k
  roundTripCost2 v r e := ∑ s : S, p s * (scen s).roundTripCost2 v r e
  transferCost2 v r r' e := ∑ s : S, p s * (scen s).transferCost2 v r r' e
  ballastCostPerDay2 v := ∑ s : S, p s * (scen s).ballastCostPerDay2 v
  portCostPerDay2 v := ∑ s : S, p s * (scen s).portCostPerDay2 v
  spotUnitRev2 i k := ∑ s : S, p s * (scen s).spotUnitRev2 i k

lemma meanScenarioParams_def {V N R K C S : Type*} {E : V → Type*} [Fintype S]
    (p : S → ℝ) (scen : S → ScenarioParams V N R K C E) :
    meanScenarioParams p scen =
      { contractDemand2 := fun c ↦ ∑ s : S, p s * (scen s).contractDemand2 c
        spotAvail2 := fun i k ↦ ∑ s : S, p s * (scen s).spotAvail2 i k
        roundTripCost2 := fun v r e ↦ ∑ s : S, p s * (scen s).roundTripCost2 v r e
        transferCost2 := fun v r r' e ↦ ∑ s : S, p s * (scen s).transferCost2 v r r' e
        ballastCostPerDay2 := fun v ↦ ∑ s : S, p s * (scen s).ballastCostPerDay2 v
        portCostPerDay2 := fun v ↦ ∑ s : S, p s * (scen s).portCostPerDay2 v
        spotUnitRev2 := fun i k ↦ ∑ s : S, p s * (scen s).spotUnitRev2 i k } := by
  rfl

@[simp]
lemma meanScenarioParams_contractDemand2 {V N R K C S : Type*} {E : V → Type*} [Fintype S]
    (p : S → ℝ) (scen : S → ScenarioParams V N R K C E) (c : C) :
    (meanScenarioParams p scen).contractDemand2 c = ∑ s : S, p s * (scen s).contractDemand2 c := by
  rfl

@[simp]
lemma meanScenarioParams_spotAvail2 {V N R K C S : Type*} {E : V → Type*} [Fintype S]
    (p : S → ℝ) (scen : S → ScenarioParams V N R K C E) (i : N) (k : K) :
    (meanScenarioParams p scen).spotAvail2 i k = ∑ s : S, p s * (scen s).spotAvail2 i k := by
  rfl

@[simp]
lemma meanScenarioParams_roundTripCost2 {V N R K C S : Type*} {E : V → Type*} [Fintype S]
    (p : S → ℝ) (scen : S → ScenarioParams V N R K C E) (v : V) (r : R) (e : E v) :
    (meanScenarioParams p scen).roundTripCost2 v r e =
      ∑ s : S, p s * (scen s).roundTripCost2 v r e := by
  rfl

@[simp]
lemma meanScenarioParams_transferCost2 {V N R K C S : Type*} {E : V → Type*} [Fintype S]
    (p : S → ℝ) (scen : S → ScenarioParams V N R K C E) (v : V) (r r' : R) (e : E v) :
    (meanScenarioParams p scen).transferCost2 v r r' e =
      ∑ s : S, p s * (scen s).transferCost2 v r r' e := by
  rfl

@[simp]
lemma meanScenarioParams_ballastCostPerDay2 {V N R K C S : Type*} {E : V → Type*} [Fintype S]
    (p : S → ℝ) (scen : S → ScenarioParams V N R K C E) (v : V) :
    (meanScenarioParams p scen).ballastCostPerDay2 v =
      ∑ s : S, p s * (scen s).ballastCostPerDay2 v := by
  rfl

@[simp]
lemma meanScenarioParams_portCostPerDay2 {V N R K C S : Type*} {E : V → Type*} [Fintype S]
    (p : S → ℝ) (scen : S → ScenarioParams V N R K C E) (v : V) :
    (meanScenarioParams p scen).portCostPerDay2 v =
      ∑ s : S, p s * (scen s).portCostPerDay2 v := by
  rfl

@[simp]
lemma meanScenarioParams_spotUnitRev2 {V N R K C S : Type*} {E : V → Type*} [Fintype S]
    (p : S → ℝ) (scen : S → ScenarioParams V N R K C E) (i : N) (k : K) :
    (meanScenarioParams p scen).spotUnitRev2 i k = ∑ s : S, p s * (scen s).spotUnitRev2 i k := by
  rfl

/-- Complete two-stage stochastic tramp fleet deployment problem instance. -/
structure TwoStageFleetInstance (V N R K C S : Type*) (E : V → Type*) where
  /-- Network topology and compatibility sets. -/
  topo : FleetTopology V N R K C
  /-- Deterministic operational, cost, emission, and regulatory parameters. -/
  det : FleetDetParams V N R K C E
  /-- Scenario probability weights `p_s`. -/
  prob : S → ℝ
  /-- Scenario-indexed second-stage market and operating parameters `\xi_s`. -/
  scen : S → ScenarioParams V N R K C E

/-! ### 2. Decision Variables, Objectives, and Normalized Deviation -/

/-- First-stage (**P-1**) operational and routing decisions across the fleet. -/
structure StageOneDecision (V N R K C : Type*) (E : V → Type*) where
  /-- Integer number of round trips `x_{vre}^1` performed by vessel `v` on route `r` in **P-1**. -/
  trips1 : (v : V) → R → E v → ℕ
  /-- First-stage route selection, initial transition, internal transfer, and terminal variables. -/
  routePlan1 : (v : V) → StageRoutePlan R (E v)
  /-- Contract cargo volume `w_{ivkc}^1` carried by vessel `v` on lane `i` in stage **P-1**. -/
  contractCargo1 : N → V → K → C → ℝ
  /-- Spot market cargo volume `w_{ivk}^{1,spot}` carried by vessel `v` on lane `i` in **P-1**. -/
  spotCargo1 : N → V → K → ℝ
  /-- Idle port stay days `T_v^{1,port}` of vessel `v` in stage **P-1**. -/
  portDays1 : V → ℝ
  /-- Idle ballast sailing days `T_v^{1,ballast}` of vessel `v` in stage **P-1**. -/
  ballastDays1 : V → ℝ

/-- Second-stage (**P-2**) recourse operational and routing decisions in a single scenario. -/
structure StageTwoDecision (V N R K C : Type*) (E : V → Type*) where
  /-- Integer number of round trips `x_{vres}^2` performed by vessel `v` on route `r` in **P-2**. -/
  trips2 : (v : V) → R → E v → ℕ
  /-- Handover initial route indicator `y_{vrs}^{2,0}` entering stage **P-2**. -/
  initRoute2 : V → R → ℝ
  /-- Second-stage route selection, initial transition, and internal transfer variables. -/
  routePlan2 : (v : V) → StageRoutePlan R (E v)
  /-- Scenario contract cargo volume `w_{ivkcs}^2` carried by vessel `v` in stage **P-2**. -/
  contractCargo2 : N → V → K → C → ℝ
  /-- Scenario spot cargo volume `w_{ivks}^{2,spot}` carried by vessel `v` in stage **P-2**. -/
  spotCargo2 : N → V → K → ℝ
  /-- Scenario idle port stay days `T_{vs}^{2,port}` of vessel `v` in stage **P-2**. -/
  portDays2 : V → ℝ
  /-- Scenario idle ballast sailing days `T_{vs}^{2,ballast}` of vessel `v` in stage **P-2**. -/
  ballastDays2 : V → ℝ

/-- Full two-stage fleet deployment solution pairing a first-stage decision with scenario-indexed
second-stage recourse decisions. -/
structure FleetDeploymentPlan (V N R K C S : Type*) (E : V → Type*) where
  /-- First-stage (**P-1**) fleet deployment decision. -/
  stage1 : StageOneDecision V N R K C E
  /-- Scenario-indexed second-stage (**P-2**) recourse deployment decisions. -/
  stage2 : S → StageTwoDecision V N R K C E

section Evaluation

variable {V N R K C S : Type*} {E : V → Type*}
  [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq R] [∀ v, Fintype (E v)]

/-- Total stage-one operating and fuel cost in Equation (5). -/
noncomputable def stageOneCost (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E) : ℝ :=
  (∑ v : V, ∑ r ∈ topo.shipRoutes v, ∑ e : E v,
      det.roundTripCost1 v r e * (x₁.trips1 v r e : ℝ)) +
    (∑ v : V, ∑ r ∈ topo.shipRoutes v, ∑ r' ∈ topo.shipRoutes v, ∑ e : E v,
      det.transferCost1 v r r' e * (x₁.routePlan1 v).yInit r r' e) +
    (∑ v : V, ∑ r ∈ topo.shipRoutes v, ∑ r' ∈ (topo.shipRoutes v).erase r, ∑ e : E v,
      (1 / 2 : ℝ) * det.transferCost1 v r r' e * (x₁.routePlan1 v).yTrans r r' e) +
    ∑ v : V, (det.ballastCostPerDay1 v * x₁.ballastDays1 v +
      det.portCostPerDay1 v * x₁.portDays1 v)

omit [Fintype N] [Fintype K] [Fintype S] in
lemma stageOneCost_def (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E) :
    stageOneCost topo det x₁ =
      (∑ v : V, ∑ r ∈ topo.shipRoutes v, ∑ e : E v,
          det.roundTripCost1 v r e * (x₁.trips1 v r e : ℝ)) +
        (∑ v : V, ∑ r ∈ topo.shipRoutes v, ∑ r' ∈ topo.shipRoutes v, ∑ e : E v,
          det.transferCost1 v r r' e * (x₁.routePlan1 v).yInit r r' e) +
        (∑ v : V, ∑ r ∈ topo.shipRoutes v, ∑ r' ∈ (topo.shipRoutes v).erase r, ∑ e : E v,
          (1 / 2 : ℝ) * det.transferCost1 v r r' e * (x₁.routePlan1 v).yTrans r r' e) +
        ∑ v : V, (det.ballastCostPerDay1 v * x₁.ballastDays1 v +
          det.portCostPerDay1 v * x₁.portDays1 v) := by
  rfl

/-- Total stage-one spot market cargo revenue in Equation (5). -/
def stageOneRevenue (topo : FleetTopology V N R K C) (det : FleetDetParams V N R K C E)
    (x₁ : StageOneDecision V N R K C E) : ℝ :=
  ∑ i : N, ∑ v ∈ topo.laneShips i, ∑ k : K, det.spotUnitRev1 i k * x₁.spotCargo1 i v k

omit [Fintype V] [Fintype S] [DecidableEq R] [∀ v, Fintype (E v)] in
lemma stageOneRevenue_def (topo : FleetTopology V N R K C) (det : FleetDetParams V N R K C E)
    (x₁ : StageOneDecision V N R K C E) :
    stageOneRevenue topo det x₁ =
      ∑ i : N, ∑ v ∈ topo.laneShips i, ∑ k : K, det.spotUnitRev1 i k * x₁.spotCargo1 i v k := by
  rfl

/-- Stage-one net cost (`stageOneCost - stageOneRevenue`) in Equation (5). -/
noncomputable def stageOneNetCost (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E) : ℝ :=
  stageOneCost topo det x₁ - stageOneRevenue topo det x₁

omit [Fintype S] in
lemma stageOneNetCost_def (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E) :
    stageOneNetCost topo det x₁ =
      stageOneCost topo det x₁ - stageOneRevenue topo det x₁ := by
  rfl

/-- Second-stage operating and fuel cost in scenario `sp` (Equation (5)). -/
noncomputable def stageTwoCost (topo : FleetTopology V N R K C)
    (sp : ScenarioParams V N R K C E) (x₂ : StageTwoDecision V N R K C E) : ℝ :=
  (∑ v : V, ∑ r ∈ topo.shipRoutes v, ∑ e : E v,
      sp.roundTripCost2 v r e * (x₂.trips2 v r e : ℝ)) +
    (∑ v : V, ∑ r ∈ topo.shipRoutes v, ∑ r' ∈ topo.shipRoutes v, ∑ e : E v,
      sp.transferCost2 v r r' e * (x₂.routePlan2 v).yInit r r' e) +
    (∑ v : V, ∑ r ∈ topo.shipRoutes v, ∑ r' ∈ (topo.shipRoutes v).erase r, ∑ e : E v,
      (1 / 2 : ℝ) * sp.transferCost2 v r r' e * (x₂.routePlan2 v).yTrans r r' e) +
    ∑ v : V, (sp.ballastCostPerDay2 v * x₂.ballastDays2 v +
      sp.portCostPerDay2 v * x₂.portDays2 v)

omit [Fintype N] [Fintype K] [Fintype S] in
lemma stageTwoCost_def (topo : FleetTopology V N R K C)
    (sp : ScenarioParams V N R K C E) (x₂ : StageTwoDecision V N R K C E) :
    stageTwoCost topo sp x₂ =
      (∑ v : V, ∑ r ∈ topo.shipRoutes v, ∑ e : E v,
          sp.roundTripCost2 v r e * (x₂.trips2 v r e : ℝ)) +
        (∑ v : V, ∑ r ∈ topo.shipRoutes v, ∑ r' ∈ topo.shipRoutes v, ∑ e : E v,
          sp.transferCost2 v r r' e * (x₂.routePlan2 v).yInit r r' e) +
        (∑ v : V, ∑ r ∈ topo.shipRoutes v, ∑ r' ∈ (topo.shipRoutes v).erase r, ∑ e : E v,
          (1 / 2 : ℝ) * sp.transferCost2 v r r' e * (x₂.routePlan2 v).yTrans r r' e) +
        ∑ v : V, (sp.ballastCostPerDay2 v * x₂.ballastDays2 v +
          sp.portCostPerDay2 v * x₂.portDays2 v) := by
  rfl

/-- Second-stage spot market cargo revenue in scenario `sp` (Equation (5)). -/
def stageTwoRevenue (topo : FleetTopology V N R K C) (sp : ScenarioParams V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) : ℝ :=
  ∑ i : N, ∑ v ∈ topo.laneShips i, ∑ k : K, sp.spotUnitRev2 i k * x₂.spotCargo2 i v k

omit [Fintype V] [Fintype S] [DecidableEq R] [∀ v, Fintype (E v)] in
lemma stageTwoRevenue_def (topo : FleetTopology V N R K C) (sp : ScenarioParams V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) :
    stageTwoRevenue topo sp x₂ =
      ∑ i : N, ∑ v ∈ topo.laneShips i, ∑ k : K, sp.spotUnitRev2 i k * x₂.spotCargo2 i v k := by
  rfl

/-- Second-stage net cost (`stageTwoCost - stageTwoRevenue`) in scenario `sp` (Equation (5)). -/
noncomputable def stageTwoNetCost (topo : FleetTopology V N R K C)
    (sp : ScenarioParams V N R K C E) (x₂ : StageTwoDecision V N R K C E) : ℝ :=
  stageTwoCost topo sp x₂ - stageTwoRevenue topo sp x₂

omit [Fintype S] in
lemma stageTwoNetCost_def (topo : FleetTopology V N R K C)
    (sp : ScenarioParams V N R K C E) (x₂ : StageTwoDecision V N R K C E) :
    stageTwoNetCost topo sp x₂ =
      stageTwoCost topo sp x₂ - stageTwoRevenue topo sp x₂ := by
  rfl

/-- Total expected operating cost across both stages of a `FleetDeploymentPlan` (Equation (5)). -/
noncomputable def fleetExpectedCost (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) : ℝ :=
  stageOneCost inst.topo inst.det plan.stage1 +
    ∑ s : S, inst.prob s * stageTwoCost inst.topo (inst.scen s) (plan.stage2 s)

omit [Fintype N] [Fintype K] in
lemma fleetExpectedCost_def (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) :
    fleetExpectedCost inst plan =
      stageOneCost inst.topo inst.det plan.stage1 +
        ∑ s : S, inst.prob s * stageTwoCost inst.topo (inst.scen s) (plan.stage2 s) := by
  rfl

/-- Total expected spot revenue across both stages of a `FleetDeploymentPlan` (Equation (5)). -/
def fleetExpectedRevenue (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) : ℝ :=
  stageOneRevenue inst.topo inst.det plan.stage1 +
    ∑ s : S, inst.prob s * stageTwoRevenue inst.topo (inst.scen s) (plan.stage2 s)

omit [Fintype V] [DecidableEq R] [∀ v, Fintype (E v)] in
lemma fleetExpectedRevenue_def (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) :
    fleetExpectedRevenue inst plan =
      stageOneRevenue inst.topo inst.det plan.stage1 +
        ∑ s : S, inst.prob s * stageTwoRevenue inst.topo (inst.scen s) (plan.stage2 s) := by
  rfl

/-- Expected net cost objective (Equation (5)) minimized by the two-stage MILP.
-/
noncomputable def expectedNetCost (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) : ℝ :=
  stageOneNetCost inst.topo inst.det plan.stage1 +
    ∑ s : S, inst.prob s * stageTwoNetCost inst.topo (inst.scen s) (plan.stage2 s)

lemma expectedNetCost_def (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) :
    expectedNetCost inst plan =
      stageOneNetCost inst.topo inst.det plan.stage1 +
        ∑ s : S, inst.prob s * stageTwoNetCost inst.topo (inst.scen s) (plan.stage2 s) := by
  rfl

/-- Expected profit (`-expectedNetCost`) maximized in Section 6.4 and Appendix C.1. -/
noncomputable def expectedProfit (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) : ℝ :=
  -expectedNetCost inst plan

lemma expectedProfit_def (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) :
    expectedProfit inst plan = -expectedNetCost inst plan := by
  rfl

lemma expectedNetCost_eq_cost_sub_revenue (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) :
    expectedNetCost inst plan =
      fleetExpectedCost inst plan - fleetExpectedRevenue inst plan := by
  simp only [expectedNetCost_def, fleetExpectedCost_def, fleetExpectedRevenue_def,
    stageOneNetCost_def, stageTwoNetCost_def, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Scale-invariant normalized deviation (Section 6.2) between a heuristic deployment plan and an
exact optimal deployment plan. -/
noncomputable def fleetNormalizedDeviation (inst : TwoStageFleetInstance V N R K C S E)
    (planHeur planExact : FleetDeploymentPlan V N R K C S E) : ℝ :=
  normalizedDeviation (fleetExpectedCost inst planHeur) (fleetExpectedRevenue inst planHeur)
    (fleetExpectedCost inst planExact) (fleetExpectedRevenue inst planExact)

lemma fleetNormalizedDeviation_def (inst : TwoStageFleetInstance V N R K C S E)
    (planHeur planExact : FleetDeploymentPlan V N R K C S E) :
    fleetNormalizedDeviation inst planHeur planExact =
      normalizedDeviation (fleetExpectedCost inst planHeur) (fleetExpectedRevenue inst planHeur)
        (fleetExpectedCost inst planExact) (fleetExpectedRevenue inst planExact) := by
  rfl

end Evaluation

end Papers.arxiv_2511_14471

end
