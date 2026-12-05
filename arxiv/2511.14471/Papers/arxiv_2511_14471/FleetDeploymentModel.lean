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

public import Papers.arxiv_2511_14471.FleetDeploymentDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Stage Stochastic Tramp Fleet Deployment Constraints and Fleet-Level CII

Formalization in Lean with standard axioms of the stage-one and stage-two route-flow and
operational constraints (Section 4.2, `\label{eq:route_select_1}` through `\label{eq:variable_5}`),
ship-level Demand-based and Supply-based CII compliance constraints (Equations (31) and (32),
`\label{eq:demand_cii}` and `\label{eq:supply_cii}`), fleet-level CII dominance, and the
fleet-level Supply-based CII port-to-ballast substitution paradox (Section 6.3) of Hanyu Cheng,
Liangqi Cheng, and Xiwen Bai, *Dynamic Carbon Intensity
Indicator (CII) Management in Stochastic Tramp Shipping Market* (`arXiv:2511.14471v1`).

Topology, deterministic and scenario parameters, decision structures, objective functionals,
scenario scaling, and normalized deviation live in `Papers.arxiv_2511_14471.FleetDeploymentDefs`.
Concrete two-ship, two-scenario fleet witnesses and the pulled-sum emission counterexample live in
`Papers.arxiv_2511_14471.FleetDeploymentWitnesses`.

## Main declarations

- **Route flow and operational constraints**: `routeDegreeOn`, `IsStageTwoRouteFlowOn`,
  `IsStageRouteFlowOn`, `shipServiceDays1`, `shipServiceDays2`, `IsStageOneFeasible`,
  `IsStageTwoScenarioFeasible` (with `_def` and `_iff` API lemmas).
- **Ship-level CII compliance and deployment feasibility**: `shipTotalEmission`,
  `shipDemandWorkIntensity`, `shipSupplyAnnualDist`, `IsDemandCiiCompliant`,
  `IsSupplyCiiCompliant`, `IsDemandCiiDeploymentFeasible`, `IsSupplyCiiDeploymentFeasible` (with
  `_def` and `_iff` API lemmas).
- **Fleet-level CII dominance and Supply-based CII paradox**:
  `fleet_demandCii_implies_supplyCii`, `StageOneDecision.substBallastForPort`,
  `StageOneDecision.substBallastForPort_def`, `fleet_ballast_substitution_paradox_step`.

## Source correspondence

- `\label{eq:route_select_1}`–`\label{eq:variable_5}` (Section 4.2): `routeDegreeOn`,
  `IsStageTwoRouteFlowOn`, `IsStageRouteFlowOn`, `shipServiceDays1`, `shipServiceDays2`,
  `IsStageOneFeasible`, `IsStageTwoScenarioFeasible`.
- Equation (31) and Equation (32):
  `shipTotalEmission`, `shipDemandWorkIntensity`, `shipSupplyAnnualDist`,
  `IsDemandCiiCompliant`, `IsSupplyCiiCompliant`, `IsDemandCiiDeploymentFeasible`,
  `IsSupplyCiiDeploymentFeasible`.
- `\label{sec:compare_cii}` (Section 6.3): `fleet_demandCii_implies_supplyCii`,
  `StageOneDecision.substBallastForPort`, `fleet_ballast_substitution_paradox_step`.
- Companion modules: `Papers.arxiv_2511_14471.FleetDeploymentDefs` (parameters, decisions,
  objectives, scenario scaling, and normalized deviation) and
  `Papers.arxiv_2511_14471.FleetDeploymentWitnesses` (concrete fleet witnesses and the pulled-sum
  emission counterexample).

## Formalization notes

- In Equation (31) (`\label{eq:demand_cii}`, `arXiv:2511.14471v1`), the scenario subscript `s` is
  omitted on `T_v^{2,ballast}`, whereas Equation (32) includes the
  scenario-indexed `T_{vs}^{2,ballast}` (matching `T_{vs}^{2,ballast}` and `T_{vs}^{2,port}` in
  `\label{tab:notations}` and `\label{eq:service-days_2}`, while Equation (5) `\label{eq:obj}`
  prints superscript `1` in the scenario expectation). `shipTotalEmission` uses the consistent
  stage-two scenario variables `portDays2` and `ballastDays2` from `StageTwoDecision` in
  `FleetDeploymentDefs`.
- Concrete two-ship, two-scenario feasibility and paradox witnesses and the pulled-sum emission
  counterexample are separated into `Papers.arxiv_2511_14471.FleetDeploymentWitnesses`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2511_14471

/-! ### 3. Route Flow Restrictions, Operational Constraints, and CII Constraints -/

section Constraints

variable {V N R K C S : Type*} {E : V → Type*}
  [Fintype V] [Fintype N] [Fintype K] [Fintype S]
  [DecidableEq V] [DecidableEq R] [DecidableEq C] [∀ v, Fintype (E v)]

/-- Incident route flow degree restricted to a ship's admissible route subset `Rv : Finset R`. -/
def routeDegreeOn {E₀ : Type*} [Fintype E₀] (Rv : Finset R) (plan : StageRoutePlan R E₀)
    (r' : R) : ℝ :=
  (∑ r ∈ Rv, initMatrix plan r r') + ∑ r'' ∈ Rv.erase r', transMatrix plan r' r''

/-- Second-stage route flow constraints (`\label{eq:route_select_11}`–`\label{eq:route_select_15}`
and `\label{eq:variable_2}`) restricted to a ship's admissible route subset `Rv`. -/
def IsStageTwoRouteFlowOn {E₀ : Type*} [Fintype E₀] (Rv : Finset R) (y20 : R → ℝ)
    (plan : StageRoutePlan R E₀) : Prop :=
  (∀ r ∈ Rv, Optimization.IsBinary (plan.ySel r)) ∧
  (∀ r ∈ Rv, ∀ r' ∈ Rv, ∀ e : E₀, Optimization.IsBinary (plan.yInit r r' e)) ∧
  (∀ r ∈ Rv, ∀ r' ∈ Rv, ∀ e : E₀, Optimization.IsBinary (plan.yTrans r r' e)) ∧
  (∀ r ∈ Rv, ∀ e : E₀, plan.yTrans r r e = 0) ∧
  (∀ r ∈ Rv, ∑ r' ∈ Rv, ∑ e : E₀, plan.yInit r r' e = y20 r) ∧
  (∀ r' ∈ Rv, ∑ r ∈ Rv, ∑ e : E₀, plan.yInit r r' e ≤ plan.ySel r') ∧
  (∀ r ∈ Rv, ∀ r' ∈ Rv.erase r, transMatrix plan r r' ≤ 1 - (plan.ySel r - plan.ySel r')) ∧
  (∀ r ∈ Rv, ∀ r' ∈ Rv.erase r, ∀ e : E₀, plan.yTrans r r' e = plan.yTrans r' r e) ∧
  (∑ r ∈ Rv, ∑ r' ∈ Rv, initMatrix plan r r') +
      (1 / 2 : ℝ) * (∑ r' ∈ Rv, ∑ r'' ∈ Rv.erase r', transMatrix plan r' r'') =
    ∑ r ∈ Rv, plan.ySel r

/-- First-stage route flow constraints (`\label{eq:route_select_3}`–`\label{eq:route_select_9}`
and `\label{eq:variable_2}`) restricted to `Rv`. -/
def IsStageRouteFlowOn {E₀ : Type*} [Fintype E₀] (Rv : Finset R) (y0 : R → ℝ)
    (plan : StageRoutePlan R E₀) : Prop :=
  IsStageTwoRouteFlowOn Rv y0 plan ∧
  (∀ r ∈ Rv, Optimization.IsBinary (plan.yTerm r)) ∧
  (∀ r' ∈ Rv, plan.yTerm r' ≤ 2 - routeDegreeOn Rv plan r') ∧
  (∀ r' ∈ Rv, plan.yTerm r' ≤ routeDegreeOn Rv plan r') ∧
  ∑ r ∈ Rv, plan.yTerm r = 1

/-- Total service days consumed by ship `v` during stage **P-1**. -/
noncomputable def shipServiceDays1 (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E) (v : V) : ℝ :=
  (∑ r ∈ topo.shipRoutes v, ∑ e : E v, det.roundTripDays v r e * (x₁.trips1 v r e : ℝ)) +
    (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ topo.shipRoutes v, ∑ e : E v,
      det.transferDays v r r' e * (x₁.routePlan1 v).yInit r r' e) +
    (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ (topo.shipRoutes v).erase r, ∑ e : E v,
      (1 / 2 : ℝ) * det.transferDays v r r' e * (x₁.routePlan1 v).yTrans r r' e) +
    x₁.ballastDays1 v + x₁.portDays1 v

/-- Total service days consumed by ship `v` during stage **P-2**. -/
noncomputable def shipServiceDays2 (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₂ : StageTwoDecision V N R K C E) (v : V) : ℝ :=
  (∑ r ∈ topo.shipRoutes v, ∑ e : E v, det.roundTripDays v r e * (x₂.trips2 v r e : ℝ)) +
    (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ topo.shipRoutes v, ∑ e : E v,
      det.transferDays v r r' e * (x₂.routePlan2 v).yInit r r' e) +
    (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ (topo.shipRoutes v).erase r, ∑ e : E v,
      (1 / 2 : ℝ) * det.transferDays v r r' e * (x₂.routePlan2 v).yTrans r r' e) +
    x₂.ballastDays2 v + x₂.portDays2 v

/-- First-stage (**P-1**) operational, routing, frequency, demand, capacity, spot-market, and
variable-domain feasibility (`\label{eq:route_select_1}`, `\label{eq:route_select_3}`–
`\label{eq:route_select_9}`, and
`\label{eq:variable_1}`–`\label{eq:variable_5}`). -/
def IsStageOneFeasible (topo : FleetTopology V N R K C) (det : FleetDetParams V N R K C E)
    (x₁ : StageOneDecision V N R K C E) : Prop :=
  (∀ v : V, ∀ r ∈ topo.shipRoutes v,
    ∑ e : E v, (x₁.trips1 v r e : ℝ) ≤ det.bigM * (x₁.routePlan1 v).ySel r) ∧
  (∀ v : V, IsStageRouteFlowOn (topo.shipRoutes v) (det.initRoute v) (x₁.routePlan1 v)) ∧
  (∀ v : V, shipServiceDays1 topo det x₁ v = det.availDays1 v) ∧
  (∀ i : N, ∀ c ∈ topo.laneContracts i,
    det.freqReq1 c ≤
      ∑ v ∈ topo.laneShips i, ∑ r ∈ topo.laneShipRoutes i v, ∑ e : E v, (x₁.trips1 v r e : ℝ)) ∧
  (∀ i : N, ∀ c ∈ topo.laneContracts i,
    ∑ v ∈ topo.laneShips i, ∑ k ∈ topo.contractCaps c, x₁.contractCargo1 i v k c =
      det.contractDemand1 c) ∧
  (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K,
    (∑ c ∈ topo.laneContracts i ∩ topo.capContracts k, x₁.contractCargo1 i v k c) +
        x₁.spotCargo1 i v k ≤
      ∑ r ∈ topo.laneShipRoutes i v, ∑ e : E v, det.capacity v k * (x₁.trips1 v r e : ℝ)) ∧
  (∀ i : N, ∀ k : K, ∑ v ∈ topo.laneShips i, x₁.spotCargo1 i v k ≤ det.spotAvail1 i k) ∧
  (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K, ∀ c ∈ topo.laneContracts i ∩ topo.capContracts k,
    0 ≤ x₁.contractCargo1 i v k c) ∧
  (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K, 0 ≤ x₁.spotCargo1 i v k) ∧
  (∀ v : V, 0 ≤ x₁.portDays1 v ∧ 0 ≤ x₁.ballastDays1 v)

/-- Second-stage (**P-2**) operational, handover, routing, frequency, demand, capacity, spot, and
domain feasibility in scenario `sp` given first-stage decision `x₁` (`\label{eq:route_select_2}`,
`\label{eq:route_select_8}`–`\label{eq:route_select_15}`, and
`\label{eq:variable_1}`–`\label{eq:variable_5}`). -/
def IsStageTwoScenarioFeasible (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (sp : ScenarioParams V N R K C E)
    (x₁ : StageOneDecision V N R K C E) (x₂ : StageTwoDecision V N R K C E) : Prop :=
  (∀ v : V, ∀ r ∈ topo.shipRoutes v,
    ∑ e : E v, (x₂.trips2 v r e : ℝ) ≤ det.bigM * (x₂.routePlan2 v).ySel r) ∧
  (∀ v : V, ∀ r ∈ topo.shipRoutes v, Optimization.IsBinary (x₂.initRoute2 v r)) ∧
  (∀ v : V, ∀ r' ∈ topo.shipRoutes v,
    x₂.initRoute2 v r' ≤ 2 - routeDegreeOn (topo.shipRoutes v) (x₁.routePlan1 v) r') ∧
  (∀ v : V, ∀ r' ∈ topo.shipRoutes v,
    x₂.initRoute2 v r' ≤ routeDegreeOn (topo.shipRoutes v) (x₁.routePlan1 v) r') ∧
  (∀ v : V, ∑ r ∈ topo.shipRoutes v, x₂.initRoute2 v r = 1) ∧
  (∀ v : V, IsStageTwoRouteFlowOn (topo.shipRoutes v) (x₂.initRoute2 v) (x₂.routePlan2 v)) ∧
  (∀ v : V, shipServiceDays2 topo det x₂ v = det.availDays2 v) ∧
  (∀ i : N, ∀ c ∈ topo.laneContracts i,
    det.freqReq2 c ≤
      ∑ v ∈ topo.laneShips i, ∑ r ∈ topo.laneShipRoutes i v, ∑ e : E v, (x₂.trips2 v r e : ℝ)) ∧
  (∀ i : N, ∀ c ∈ topo.laneContracts i,
    ∑ v ∈ topo.laneShips i, ∑ k ∈ topo.contractCaps c, x₂.contractCargo2 i v k c =
      sp.contractDemand2 c) ∧
  (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K,
    (∑ c ∈ topo.laneContracts i ∩ topo.capContracts k, x₂.contractCargo2 i v k c) +
        x₂.spotCargo2 i v k ≤
      ∑ r ∈ topo.laneShipRoutes i v, ∑ e : E v, det.capacity v k * (x₂.trips2 v r e : ℝ)) ∧
  (∀ i : N, ∀ k : K, ∑ v ∈ topo.laneShips i, x₂.spotCargo2 i v k ≤ sp.spotAvail2 i k) ∧
  (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K, ∀ c ∈ topo.laneContracts i ∩ topo.capContracts k,
    0 ≤ x₂.contractCargo2 i v k c) ∧
  (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K, 0 ≤ x₂.spotCargo2 i v k) ∧
  (∀ v : V, 0 ≤ x₂.portDays2 v ∧ 0 ≤ x₂.ballastDays2 v)

/-- Total annual carbon emissions (g) of ship `v` under first-stage `x₁` and second-stage `x₂`
(`\label{eq:demand_cii}` and `\label{eq:supply_cii}` left-hand side). -/
noncomputable def shipTotalEmission (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) (v : V) : ℝ :=
  det.initEmission v +
    (∑ r ∈ topo.shipRoutes v, ∑ e : E v,
      det.roundTripEmission v r e * ((x₁.trips1 v r e : ℝ) + (x₂.trips2 v r e : ℝ))) +
    (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ topo.shipRoutes v, ∑ e : E v,
      det.transferEmission v r r' e *
        ((x₁.routePlan1 v).yInit r r' e + (x₂.routePlan2 v).yInit r r' e)) +
    (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ (topo.shipRoutes v).erase r, ∑ e : E v,
      (1 / 2 : ℝ) * det.transferEmission v r r' e *
        ((x₁.routePlan1 v).yTrans r r' e + (x₂.routePlan2 v).yTrans r r' e)) +
    det.ballastEmissionPerDay v * (x₁.ballastDays1 v + x₂.ballastDays2 v) +
    det.portEmissionPerDay v * (x₁.portDays1 v + x₂.portDays2 v)

/-- Annual laden transport work (tonne-nautical miles) performed by ship `v` across both stages
(`\label{eq:demand_cii}` bracketed workload sum). -/
def shipDemandWorkIntensity (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) (v : V) : ℝ :=
  ∑ i : N, if v ∈ topo.laneShips i then
    ∑ k : K, det.laneDist i *
      ((∑ c ∈ topo.laneContracts i ∩ topo.capContracts k, x₁.contractCargo1 i v k c) +
        x₁.spotCargo1 i v k +
        (∑ c ∈ topo.laneContracts i ∩ topo.capContracts k, x₂.contractCargo2 i v k c) +
        x₂.spotCargo2 i v k)
  else 0

/-- Total annual sailing distance (nautical miles) traveled by ship `v` across round trips,
route transfers, and idle ballast sailing (`\label{eq:supply_cii}` bracketed distance sum). -/
noncomputable def shipSupplyAnnualDist (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) (v : V) : ℝ :=
  (∑ r ∈ topo.shipRoutes v, det.routeDist r *
      ((∑ e : E v, (x₁.trips1 v r e : ℝ)) + ∑ e : E v, (x₂.trips2 v r e : ℝ))) +
    (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ (topo.shipRoutes v).erase r, ∑ e : E v,
      det.transferDist r r' *
        ((1 / 2 : ℝ) * (x₁.routePlan1 v).yTrans r r' e +
          (1 / 2 : ℝ) * (x₂.routePlan2 v).yTrans r r' e +
          (x₁.routePlan1 v).yInit r r' e + (x₂.routePlan2 v).yInit r r' e)) +
    det.ballastDistPerDay v * (x₁.ballastDays1 v + x₂.ballastDays2 v)

/-- Demand-based annual CII compliance constraint (`\label{eq:demand_cii}`, Equation (31)) for
ship `v` under `(x₁, x₂)`. -/
def IsDemandCiiCompliant (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) (v : V) : Prop :=
  shipTotalEmission topo det x₁ x₂ v ≤
    det.ciiThreshold v * (det.initWorkIntensity v + shipDemandWorkIntensity topo det x₁ x₂ v)

/-- Supply-based annual CII compliance constraint (`\label{eq:supply_cii}`, Equation (32)) for
ship `v` under `(x₁, x₂)`. -/
def IsSupplyCiiCompliant (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) (v : V) : Prop :=
  shipTotalEmission topo det x₁ x₂ v ≤
    det.ciiThreshold v *
      (det.initWorkIntensity v +
        shipSupplyAnnualDist topo det x₁ x₂ v * ∑ k : K, det.capacity v k)

/-- Full feasibility of a two-stage fleet deployment plan under the Demand-based CII policy. -/
def IsDemandCiiDeploymentFeasible (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) : Prop :=
  IsStageOneFeasible inst.topo inst.det plan.stage1 ∧
  (∀ s : S, IsStageTwoScenarioFeasible inst.topo inst.det (inst.scen s) plan.stage1
    (plan.stage2 s)) ∧
  (∀ v : V, ∀ s : S, IsDemandCiiCompliant inst.topo inst.det plan.stage1 (plan.stage2 s) v)

/-- Full feasibility of a two-stage fleet deployment plan under the Supply-based CII policy. -/
def IsSupplyCiiDeploymentFeasible (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) : Prop :=
  IsStageOneFeasible inst.topo inst.det plan.stage1 ∧
  (∀ s : S, IsStageTwoScenarioFeasible inst.topo inst.det (inst.scen s) plan.stage1
    (plan.stage2 s)) ∧
  (∀ v : V, ∀ s : S, IsSupplyCiiCompliant inst.topo inst.det plan.stage1 (plan.stage2 s) v)

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] [DecidableEq C] in
lemma routeDegreeOn_def {E₀ : Type*} [Fintype E₀] (Rv : Finset R)
    (plan : StageRoutePlan R E₀) (r' : R) :
    routeDegreeOn Rv plan r' =
      (∑ r ∈ Rv, initMatrix plan r r') + ∑ r'' ∈ Rv.erase r', transMatrix plan r' r'' := by
  rfl

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] [DecidableEq C] in
lemma isStageTwoRouteFlowOn_def {E₀ : Type*} [Fintype E₀] (Rv : Finset R) (y20 : R → ℝ)
    (plan : StageRoutePlan R E₀) :
    IsStageTwoRouteFlowOn Rv y20 plan =
      ((∀ r ∈ Rv, Optimization.IsBinary (plan.ySel r)) ∧
      (∀ r ∈ Rv, ∀ r' ∈ Rv, ∀ e : E₀, Optimization.IsBinary (plan.yInit r r' e)) ∧
      (∀ r ∈ Rv, ∀ r' ∈ Rv, ∀ e : E₀, Optimization.IsBinary (plan.yTrans r r' e)) ∧
      (∀ r ∈ Rv, ∀ e : E₀, plan.yTrans r r e = 0) ∧
      (∀ r ∈ Rv, ∑ r' ∈ Rv, ∑ e : E₀, plan.yInit r r' e = y20 r) ∧
      (∀ r' ∈ Rv, ∑ r ∈ Rv, ∑ e : E₀, plan.yInit r r' e ≤ plan.ySel r') ∧
      (∀ r ∈ Rv, ∀ r' ∈ Rv.erase r, transMatrix plan r r' ≤ 1 - (plan.ySel r - plan.ySel r')) ∧
      (∀ r ∈ Rv, ∀ r' ∈ Rv.erase r, ∀ e : E₀, plan.yTrans r r' e = plan.yTrans r' r e) ∧
      (∑ r ∈ Rv, ∑ r' ∈ Rv, initMatrix plan r r') +
          (1 / 2 : ℝ) * (∑ r' ∈ Rv, ∑ r'' ∈ Rv.erase r', transMatrix plan r' r'') =
        ∑ r ∈ Rv, plan.ySel r) := by
  rfl

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] [DecidableEq C] in
lemma isStageTwoRouteFlowOn_iff {E₀ : Type*} [Fintype E₀] (Rv : Finset R) (y20 : R → ℝ)
    (plan : StageRoutePlan R E₀) :
    IsStageTwoRouteFlowOn Rv y20 plan ↔
      (∀ r ∈ Rv, Optimization.IsBinary (plan.ySel r)) ∧
      (∀ r ∈ Rv, ∀ r' ∈ Rv, ∀ e : E₀, Optimization.IsBinary (plan.yInit r r' e)) ∧
      (∀ r ∈ Rv, ∀ r' ∈ Rv, ∀ e : E₀, Optimization.IsBinary (plan.yTrans r r' e)) ∧
      (∀ r ∈ Rv, ∀ e : E₀, plan.yTrans r r e = 0) ∧
      (∀ r ∈ Rv, ∑ r' ∈ Rv, ∑ e : E₀, plan.yInit r r' e = y20 r) ∧
      (∀ r' ∈ Rv, ∑ r ∈ Rv, ∑ e : E₀, plan.yInit r r' e ≤ plan.ySel r') ∧
      (∀ r ∈ Rv, ∀ r' ∈ Rv.erase r, transMatrix plan r r' ≤ 1 - (plan.ySel r - plan.ySel r')) ∧
      (∀ r ∈ Rv, ∀ r' ∈ Rv.erase r, ∀ e : E₀, plan.yTrans r r' e = plan.yTrans r' r e) ∧
      (∑ r ∈ Rv, ∑ r' ∈ Rv, initMatrix plan r r') +
          (1 / 2 : ℝ) * (∑ r' ∈ Rv, ∑ r'' ∈ Rv.erase r', transMatrix plan r' r'') =
        ∑ r ∈ Rv, plan.ySel r := by
  exact Iff.rfl

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] [DecidableEq C] in
lemma isStageRouteFlowOn_def {E₀ : Type*} [Fintype E₀] (Rv : Finset R) (y0 : R → ℝ)
    (plan : StageRoutePlan R E₀) :
    IsStageRouteFlowOn Rv y0 plan =
      (IsStageTwoRouteFlowOn Rv y0 plan ∧
      (∀ r ∈ Rv, Optimization.IsBinary (plan.yTerm r)) ∧
      (∀ r' ∈ Rv, plan.yTerm r' ≤ 2 - routeDegreeOn Rv plan r') ∧
      (∀ r' ∈ Rv, plan.yTerm r' ≤ routeDegreeOn Rv plan r') ∧
      ∑ r ∈ Rv, plan.yTerm r = 1) := by
  rfl

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] [DecidableEq C] in
lemma isStageRouteFlowOn_iff {E₀ : Type*} [Fintype E₀] (Rv : Finset R) (y0 : R → ℝ)
    (plan : StageRoutePlan R E₀) :
    IsStageRouteFlowOn Rv y0 plan ↔
      IsStageTwoRouteFlowOn Rv y0 plan ∧
      (∀ r ∈ Rv, Optimization.IsBinary (plan.yTerm r)) ∧
      (∀ r' ∈ Rv, plan.yTerm r' ≤ 2 - routeDegreeOn Rv plan r') ∧
      (∀ r' ∈ Rv, plan.yTerm r' ≤ routeDegreeOn Rv plan r') ∧
      ∑ r ∈ Rv, plan.yTerm r = 1 := by
  exact Iff.rfl

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] [DecidableEq C] in
lemma shipServiceDays1_def (topo : FleetTopology V N R K C) (det : FleetDetParams V N R K C E)
    (x₁ : StageOneDecision V N R K C E) (v : V) :
    shipServiceDays1 topo det x₁ v =
      (∑ r ∈ topo.shipRoutes v, ∑ e : E v, det.roundTripDays v r e * (x₁.trips1 v r e : ℝ)) +
        (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ topo.shipRoutes v, ∑ e : E v,
          det.transferDays v r r' e * (x₁.routePlan1 v).yInit r r' e) +
        (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ (topo.shipRoutes v).erase r, ∑ e : E v,
          (1 / 2 : ℝ) * det.transferDays v r r' e * (x₁.routePlan1 v).yTrans r r' e) +
        x₁.ballastDays1 v + x₁.portDays1 v := by
  rfl

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] [DecidableEq C] in
lemma shipServiceDays2_def (topo : FleetTopology V N R K C) (det : FleetDetParams V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) (v : V) :
    shipServiceDays2 topo det x₂ v =
      (∑ r ∈ topo.shipRoutes v, ∑ e : E v, det.roundTripDays v r e * (x₂.trips2 v r e : ℝ)) +
        (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ topo.shipRoutes v, ∑ e : E v,
          det.transferDays v r r' e * (x₂.routePlan2 v).yInit r r' e) +
        (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ (topo.shipRoutes v).erase r, ∑ e : E v,
          (1 / 2 : ℝ) * det.transferDays v r r' e * (x₂.routePlan2 v).yTrans r r' e) +
        x₂.ballastDays2 v + x₂.portDays2 v := by
  rfl

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] in
lemma isStageOneFeasible_def (topo : FleetTopology V N R K C) (det : FleetDetParams V N R K C E)
    (x₁ : StageOneDecision V N R K C E) :
    IsStageOneFeasible topo det x₁ =
      ((∀ v : V, ∀ r ∈ topo.shipRoutes v,
        ∑ e : E v, (x₁.trips1 v r e : ℝ) ≤ det.bigM * (x₁.routePlan1 v).ySel r) ∧
      (∀ v : V, IsStageRouteFlowOn (topo.shipRoutes v) (det.initRoute v) (x₁.routePlan1 v)) ∧
      (∀ v : V, shipServiceDays1 topo det x₁ v = det.availDays1 v) ∧
      (∀ i : N, ∀ c ∈ topo.laneContracts i,
        det.freqReq1 c ≤
          ∑ v ∈ topo.laneShips i, ∑ r ∈ topo.laneShipRoutes i v, ∑ e : E v,
            (x₁.trips1 v r e : ℝ)) ∧
      (∀ i : N, ∀ c ∈ topo.laneContracts i,
        ∑ v ∈ topo.laneShips i, ∑ k ∈ topo.contractCaps c, x₁.contractCargo1 i v k c =
          det.contractDemand1 c) ∧
      (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K,
        (∑ c ∈ topo.laneContracts i ∩ topo.capContracts k, x₁.contractCargo1 i v k c) +
            x₁.spotCargo1 i v k ≤
          ∑ r ∈ topo.laneShipRoutes i v, ∑ e : E v, det.capacity v k * (x₁.trips1 v r e : ℝ)) ∧
      (∀ i : N, ∀ k : K, ∑ v ∈ topo.laneShips i, x₁.spotCargo1 i v k ≤ det.spotAvail1 i k) ∧
      (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K,
        ∀ c ∈ topo.laneContracts i ∩ topo.capContracts k, 0 ≤ x₁.contractCargo1 i v k c) ∧
      (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K, 0 ≤ x₁.spotCargo1 i v k) ∧
      (∀ v : V, 0 ≤ x₁.portDays1 v ∧ 0 ≤ x₁.ballastDays1 v)) := by
  rfl

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] in
lemma isStageOneFeasible_iff (topo : FleetTopology V N R K C) (det : FleetDetParams V N R K C E)
    (x₁ : StageOneDecision V N R K C E) :
    IsStageOneFeasible topo det x₁ ↔
      (∀ v : V, ∀ r ∈ topo.shipRoutes v,
        ∑ e : E v, (x₁.trips1 v r e : ℝ) ≤ det.bigM * (x₁.routePlan1 v).ySel r) ∧
      (∀ v : V, IsStageRouteFlowOn (topo.shipRoutes v) (det.initRoute v) (x₁.routePlan1 v)) ∧
      (∀ v : V, shipServiceDays1 topo det x₁ v = det.availDays1 v) ∧
      (∀ i : N, ∀ c ∈ topo.laneContracts i,
        det.freqReq1 c ≤
          ∑ v ∈ topo.laneShips i, ∑ r ∈ topo.laneShipRoutes i v, ∑ e : E v,
            (x₁.trips1 v r e : ℝ)) ∧
      (∀ i : N, ∀ c ∈ topo.laneContracts i,
        ∑ v ∈ topo.laneShips i, ∑ k ∈ topo.contractCaps c, x₁.contractCargo1 i v k c =
          det.contractDemand1 c) ∧
      (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K,
        (∑ c ∈ topo.laneContracts i ∩ topo.capContracts k, x₁.contractCargo1 i v k c) +
            x₁.spotCargo1 i v k ≤
          ∑ r ∈ topo.laneShipRoutes i v, ∑ e : E v, det.capacity v k * (x₁.trips1 v r e : ℝ)) ∧
      (∀ i : N, ∀ k : K, ∑ v ∈ topo.laneShips i, x₁.spotCargo1 i v k ≤ det.spotAvail1 i k) ∧
      (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K,
        ∀ c ∈ topo.laneContracts i ∩ topo.capContracts k, 0 ≤ x₁.contractCargo1 i v k c) ∧
      (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K, 0 ≤ x₁.spotCargo1 i v k) ∧
      (∀ v : V, 0 ≤ x₁.portDays1 v ∧ 0 ≤ x₁.ballastDays1 v) := by
  exact Iff.rfl

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] in
lemma isStageTwoScenarioFeasible_def (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (sp : ScenarioParams V N R K C E)
    (x₁ : StageOneDecision V N R K C E) (x₂ : StageTwoDecision V N R K C E) :
    IsStageTwoScenarioFeasible topo det sp x₁ x₂ =
      ((∀ v : V, ∀ r ∈ topo.shipRoutes v,
        ∑ e : E v, (x₂.trips2 v r e : ℝ) ≤ det.bigM * (x₂.routePlan2 v).ySel r) ∧
      (∀ v : V, ∀ r ∈ topo.shipRoutes v, Optimization.IsBinary (x₂.initRoute2 v r)) ∧
      (∀ v : V, ∀ r' ∈ topo.shipRoutes v,
        x₂.initRoute2 v r' ≤ 2 - routeDegreeOn (topo.shipRoutes v) (x₁.routePlan1 v) r') ∧
      (∀ v : V, ∀ r' ∈ topo.shipRoutes v,
        x₂.initRoute2 v r' ≤ routeDegreeOn (topo.shipRoutes v) (x₁.routePlan1 v) r') ∧
      (∀ v : V, ∑ r ∈ topo.shipRoutes v, x₂.initRoute2 v r = 1) ∧
      (∀ v : V, IsStageTwoRouteFlowOn (topo.shipRoutes v) (x₂.initRoute2 v) (x₂.routePlan2 v)) ∧
      (∀ v : V, shipServiceDays2 topo det x₂ v = det.availDays2 v) ∧
      (∀ i : N, ∀ c ∈ topo.laneContracts i,
        det.freqReq2 c ≤
          ∑ v ∈ topo.laneShips i, ∑ r ∈ topo.laneShipRoutes i v, ∑ e : E v,
            (x₂.trips2 v r e : ℝ)) ∧
      (∀ i : N, ∀ c ∈ topo.laneContracts i,
        ∑ v ∈ topo.laneShips i, ∑ k ∈ topo.contractCaps c, x₂.contractCargo2 i v k c =
          sp.contractDemand2 c) ∧
      (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K,
        (∑ c ∈ topo.laneContracts i ∩ topo.capContracts k, x₂.contractCargo2 i v k c) +
            x₂.spotCargo2 i v k ≤
          ∑ r ∈ topo.laneShipRoutes i v, ∑ e : E v, det.capacity v k * (x₂.trips2 v r e : ℝ)) ∧
      (∀ i : N, ∀ k : K, ∑ v ∈ topo.laneShips i, x₂.spotCargo2 i v k ≤ sp.spotAvail2 i k) ∧
      (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K,
        ∀ c ∈ topo.laneContracts i ∩ topo.capContracts k, 0 ≤ x₂.contractCargo2 i v k c) ∧
      (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K, 0 ≤ x₂.spotCargo2 i v k) ∧
      (∀ v : V, 0 ≤ x₂.portDays2 v ∧ 0 ≤ x₂.ballastDays2 v)) := by
  rfl

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] in
lemma isStageTwoScenarioFeasible_iff (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (sp : ScenarioParams V N R K C E)
    (x₁ : StageOneDecision V N R K C E) (x₂ : StageTwoDecision V N R K C E) :
    IsStageTwoScenarioFeasible topo det sp x₁ x₂ ↔
      (∀ v : V, ∀ r ∈ topo.shipRoutes v,
        ∑ e : E v, (x₂.trips2 v r e : ℝ) ≤ det.bigM * (x₂.routePlan2 v).ySel r) ∧
      (∀ v : V, ∀ r ∈ topo.shipRoutes v, Optimization.IsBinary (x₂.initRoute2 v r)) ∧
      (∀ v : V, ∀ r' ∈ topo.shipRoutes v,
        x₂.initRoute2 v r' ≤ 2 - routeDegreeOn (topo.shipRoutes v) (x₁.routePlan1 v) r') ∧
      (∀ v : V, ∀ r' ∈ topo.shipRoutes v,
        x₂.initRoute2 v r' ≤ routeDegreeOn (topo.shipRoutes v) (x₁.routePlan1 v) r') ∧
      (∀ v : V, ∑ r ∈ topo.shipRoutes v, x₂.initRoute2 v r = 1) ∧
      (∀ v : V, IsStageTwoRouteFlowOn (topo.shipRoutes v) (x₂.initRoute2 v) (x₂.routePlan2 v)) ∧
      (∀ v : V, shipServiceDays2 topo det x₂ v = det.availDays2 v) ∧
      (∀ i : N, ∀ c ∈ topo.laneContracts i,
        det.freqReq2 c ≤
          ∑ v ∈ topo.laneShips i, ∑ r ∈ topo.laneShipRoutes i v, ∑ e : E v,
            (x₂.trips2 v r e : ℝ)) ∧
      (∀ i : N, ∀ c ∈ topo.laneContracts i,
        ∑ v ∈ topo.laneShips i, ∑ k ∈ topo.contractCaps c, x₂.contractCargo2 i v k c =
          sp.contractDemand2 c) ∧
      (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K,
        (∑ c ∈ topo.laneContracts i ∩ topo.capContracts k, x₂.contractCargo2 i v k c) +
            x₂.spotCargo2 i v k ≤
          ∑ r ∈ topo.laneShipRoutes i v, ∑ e : E v, det.capacity v k * (x₂.trips2 v r e : ℝ)) ∧
      (∀ i : N, ∀ k : K, ∑ v ∈ topo.laneShips i, x₂.spotCargo2 i v k ≤ sp.spotAvail2 i k) ∧
      (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K,
        ∀ c ∈ topo.laneContracts i ∩ topo.capContracts k, 0 ≤ x₂.contractCargo2 i v k c) ∧
      (∀ i : N, ∀ v ∈ topo.laneShips i, ∀ k : K, 0 ≤ x₂.spotCargo2 i v k) ∧
      (∀ v : V, 0 ≤ x₂.portDays2 v ∧ 0 ≤ x₂.ballastDays2 v) := by
  exact Iff.rfl

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] [DecidableEq C] in
lemma shipTotalEmission_def (topo : FleetTopology V N R K C) (det : FleetDetParams V N R K C E)
    (x₁ : StageOneDecision V N R K C E) (x₂ : StageTwoDecision V N R K C E) (v : V) :
    shipTotalEmission topo det x₁ x₂ v =
      det.initEmission v +
        (∑ r ∈ topo.shipRoutes v, ∑ e : E v,
          det.roundTripEmission v r e * ((x₁.trips1 v r e : ℝ) + (x₂.trips2 v r e : ℝ))) +
        (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ topo.shipRoutes v, ∑ e : E v,
          det.transferEmission v r r' e *
            ((x₁.routePlan1 v).yInit r r' e + (x₂.routePlan2 v).yInit r r' e)) +
        (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ (topo.shipRoutes v).erase r, ∑ e : E v,
          (1 / 2 : ℝ) * det.transferEmission v r r' e *
            ((x₁.routePlan1 v).yTrans r r' e + (x₂.routePlan2 v).yTrans r r' e)) +
        det.ballastEmissionPerDay v * (x₁.ballastDays1 v + x₂.ballastDays2 v) +
        det.portEmissionPerDay v * (x₁.portDays1 v + x₂.portDays2 v) := by
  rfl

omit [Fintype V] [Fintype S] [DecidableEq R] [∀ v, Fintype (E v)] in
lemma shipDemandWorkIntensity_def (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) (v : V) :
    shipDemandWorkIntensity topo det x₁ x₂ v =
      ∑ i : N, if v ∈ topo.laneShips i then
        ∑ k : K, det.laneDist i *
          ((∑ c ∈ topo.laneContracts i ∩ topo.capContracts k, x₁.contractCargo1 i v k c) +
            x₁.spotCargo1 i v k +
            (∑ c ∈ topo.laneContracts i ∩ topo.capContracts k, x₂.contractCargo2 i v k c) +
            x₂.spotCargo2 i v k)
      else 0 := by
  rfl

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] [DecidableEq C] in
lemma shipSupplyAnnualDist_def (topo : FleetTopology V N R K C) (det : FleetDetParams V N R K C E)
    (x₁ : StageOneDecision V N R K C E) (x₂ : StageTwoDecision V N R K C E) (v : V) :
    shipSupplyAnnualDist topo det x₁ x₂ v =
      (∑ r ∈ topo.shipRoutes v, det.routeDist r *
          ((∑ e : E v, (x₁.trips1 v r e : ℝ)) + ∑ e : E v, (x₂.trips2 v r e : ℝ))) +
        (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ (topo.shipRoutes v).erase r, ∑ e : E v,
          det.transferDist r r' *
            ((1 / 2 : ℝ) * (x₁.routePlan1 v).yTrans r r' e +
              (1 / 2 : ℝ) * (x₂.routePlan2 v).yTrans r r' e +
              (x₁.routePlan1 v).yInit r r' e + (x₂.routePlan2 v).yInit r r' e)) +
        det.ballastDistPerDay v * (x₁.ballastDays1 v + x₂.ballastDays2 v) := by
  rfl

omit [Fintype V] [Fintype S] in
lemma isDemandCiiCompliant_def (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) (v : V) :
    IsDemandCiiCompliant topo det x₁ x₂ v =
      (shipTotalEmission topo det x₁ x₂ v ≤
        det.ciiThreshold v *
          (det.initWorkIntensity v + shipDemandWorkIntensity topo det x₁ x₂ v)) := by
  rfl

omit [Fintype V] [Fintype S] in
lemma isDemandCiiCompliant_iff (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) (v : V) :
    IsDemandCiiCompliant topo det x₁ x₂ v ↔
      shipTotalEmission topo det x₁ x₂ v ≤
        det.ciiThreshold v *
          (det.initWorkIntensity v + shipDemandWorkIntensity topo det x₁ x₂ v) := by
  exact Iff.rfl

omit [Fintype V] [Fintype N] [Fintype S] [DecidableEq V] [DecidableEq C] in
lemma isSupplyCiiCompliant_def (topo : FleetTopology V N R K C) (det : FleetDetParams V N R K C E)
    (x₁ : StageOneDecision V N R K C E) (x₂ : StageTwoDecision V N R K C E) (v : V) :
    IsSupplyCiiCompliant topo det x₁ x₂ v =
      (shipTotalEmission topo det x₁ x₂ v ≤
        det.ciiThreshold v *
          (det.initWorkIntensity v +
            shipSupplyAnnualDist topo det x₁ x₂ v * ∑ k : K, det.capacity v k)) := by
  rfl

omit [Fintype V] [Fintype N] [Fintype S] [DecidableEq V] [DecidableEq C] in
lemma isSupplyCiiCompliant_iff (topo : FleetTopology V N R K C) (det : FleetDetParams V N R K C E)
    (x₁ : StageOneDecision V N R K C E) (x₂ : StageTwoDecision V N R K C E) (v : V) :
    IsSupplyCiiCompliant topo det x₁ x₂ v ↔
      shipTotalEmission topo det x₁ x₂ v ≤
        det.ciiThreshold v *
          (det.initWorkIntensity v +
            shipSupplyAnnualDist topo det x₁ x₂ v * ∑ k : K, det.capacity v k) := by
  exact Iff.rfl

omit [Fintype V] [Fintype S] in
lemma isDemandCiiDeploymentFeasible_def (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) :
    IsDemandCiiDeploymentFeasible inst plan =
      (IsStageOneFeasible inst.topo inst.det plan.stage1 ∧
      (∀ s : S, IsStageTwoScenarioFeasible inst.topo inst.det (inst.scen s) plan.stage1
        (plan.stage2 s)) ∧
      (∀ v : V, ∀ s : S,
        IsDemandCiiCompliant inst.topo inst.det plan.stage1 (plan.stage2 s) v)) := by
  rfl

omit [Fintype V] [Fintype S] in
lemma isDemandCiiDeploymentFeasible_iff (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) :
    IsDemandCiiDeploymentFeasible inst plan ↔
      IsStageOneFeasible inst.topo inst.det plan.stage1 ∧
      (∀ s : S, IsStageTwoScenarioFeasible inst.topo inst.det (inst.scen s) plan.stage1
        (plan.stage2 s)) ∧
      (∀ v : V, ∀ s : S,
        IsDemandCiiCompliant inst.topo inst.det plan.stage1 (plan.stage2 s) v) := by
  exact Iff.rfl

omit [Fintype V] [Fintype N] [Fintype S] [DecidableEq V] in
lemma isSupplyCiiDeploymentFeasible_def (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) :
    IsSupplyCiiDeploymentFeasible inst plan =
      (IsStageOneFeasible inst.topo inst.det plan.stage1 ∧
      (∀ s : S, IsStageTwoScenarioFeasible inst.topo inst.det (inst.scen s) plan.stage1
        (plan.stage2 s)) ∧
      (∀ v : V, ∀ s : S,
        IsSupplyCiiCompliant inst.topo inst.det plan.stage1 (plan.stage2 s) v)) := by
  rfl

omit [Fintype V] [Fintype N] [Fintype S] [DecidableEq V] in
lemma isSupplyCiiDeploymentFeasible_iff (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E) :
    IsSupplyCiiDeploymentFeasible inst plan ↔
      IsStageOneFeasible inst.topo inst.det plan.stage1 ∧
      (∀ s : S, IsStageTwoScenarioFeasible inst.topo inst.det (inst.scen s) plan.stage1
        (plan.stage2 s)) ∧
      (∀ v : V, ∀ s : S,
        IsSupplyCiiCompliant inst.topo inst.det plan.stage1 (plan.stage2 s) v) := by
  exact Iff.rfl

/-! ### 4. Fleet-Level CII Dominance and Supply-Based CII Paradox -/

omit [Fintype V] [Fintype S] in
/-- Fleet-level CII dominance (extending `\label{neq:cii_denominator}` and
`\label{sec:compare_cii}` to the full two-stage MILP): when route lengths cover the laden
distances of the trade lanes served by each route (`∑ i with r ∈ R_{iv}, L_i ≤ L_r^{route}`) and
transfer/ballast distances, capacities, and CII thresholds are nonnegative, every Demand-based CII
feasible fleet deployment plan is automatically Supply-based CII feasible under the same threshold.
-/
theorem fleet_demandCii_implies_supplyCii (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E)
    (hFeas : IsDemandCiiDeploymentFeasible inst plan)
    (hCiiNonneg : ∀ v : V, 0 ≤ inst.det.ciiThreshold v)
    (hCapNonneg : ∀ v : V, ∀ k : K, 0 ≤ inst.det.capacity v k)
    (hLaneDistNonneg : ∀ i : N, 0 ≤ inst.det.laneDist i)
    (hRouteCover : ∀ v : V, ∀ r ∈ inst.topo.shipRoutes v,
      (∑ i : N, if v ∈ inst.topo.laneShips i ∧ r ∈ inst.topo.laneShipRoutes i v
        then inst.det.laneDist i else 0) ≤ inst.det.routeDist r)
    (hTransDistNonneg : ∀ r r' : R, 0 ≤ inst.det.transferDist r r')
    (hBallastDistNonneg : ∀ v : V, 0 ≤ inst.det.ballastDistPerDay v) :
    IsSupplyCiiDeploymentFeasible inst plan := by
  refine ⟨hFeas.1, hFeas.2.1, fun v s ↦ ?_⟩
  have hDem := hFeas.2.2 v s
  rw [isDemandCiiCompliant_iff] at hDem
  rw [isSupplyCiiCompliant_iff]
  have hCap1 := hFeas.1.2.2.2.2.2.1
  have hCap2 := (hFeas.2.1 s).2.2.2.2.2.2.2.2.2.1
  have hFlow1 := hFeas.1.2.1 v
  have hFlow2 := (hFeas.2.1 s).2.2.2.2.2.1 v
  have hBal1 := (hFeas.1.2.2.2.2.2.2.2.2.2 v).2
  have hBal2 := ((hFeas.2.1 s).2.2.2.2.2.2.2.2.2.2.2.2.2 v).2
  have hWorkLe :
      shipDemandWorkIntensity inst.topo inst.det plan.stage1 (plan.stage2 s) v ≤
        shipSupplyAnnualDist inst.topo inst.det plan.stage1 (plan.stage2 s) v *
          ∑ k : K, inst.det.capacity v k := by
    have hLaneBound :
        shipDemandWorkIntensity inst.topo inst.det plan.stage1 (plan.stage2 s) v ≤
          ∑ i : N, if v ∈ inst.topo.laneShips i then
            inst.det.laneDist i *
              (∑ r ∈ inst.topo.laneShipRoutes i v,
                ((∑ e : E v, (plan.stage1.trips1 v r e : ℝ)) +
                  ∑ e : E v, ((plan.stage2 s).trips2 v r e : ℝ))) *
              ∑ k : K, inst.det.capacity v k
          else 0 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hv
      · have hInner :
            (∑ k : K, inst.det.laneDist i *
              ((∑ c ∈ inst.topo.laneContracts i ∩ inst.topo.capContracts k,
                  plan.stage1.contractCargo1 i v k c) +
                plan.stage1.spotCargo1 i v k +
                (∑ c ∈ inst.topo.laneContracts i ∩ inst.topo.capContracts k,
                  (plan.stage2 s).contractCargo2 i v k c) +
                (plan.stage2 s).spotCargo2 i v k)) ≤
              ∑ k : K, inst.det.laneDist i *
                ((∑ r ∈ inst.topo.laneShipRoutes i v, ∑ e : E v,
                    inst.det.capacity v k * (plan.stage1.trips1 v r e : ℝ)) +
                  ∑ r ∈ inst.topo.laneShipRoutes i v, ∑ e : E v,
                    inst.det.capacity v k * ((plan.stage2 s).trips2 v r e : ℝ)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hc1 := hCap1 i v hv k
          have hc2 := hCap2 i v hv k
          exact mul_le_mul_of_nonneg_left (by linarith) (hLaneDistNonneg i)
        have hFactor :
            (∑ k : K, inst.det.laneDist i *
              ((∑ r ∈ inst.topo.laneShipRoutes i v, ∑ e : E v,
                  inst.det.capacity v k * (plan.stage1.trips1 v r e : ℝ)) +
                ∑ r ∈ inst.topo.laneShipRoutes i v, ∑ e : E v,
                  inst.det.capacity v k * ((plan.stage2 s).trips2 v r e : ℝ))) =
              inst.det.laneDist i *
                (∑ r ∈ inst.topo.laneShipRoutes i v,
                  ((∑ e : E v, (plan.stage1.trips1 v r e : ℝ)) +
                    ∑ e : E v, ((plan.stage2 s).trips2 v r e : ℝ))) *
                ∑ k : K, inst.det.capacity v k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
          ring
        linarith
      · exact le_rfl
    have hSwap :
        (∑ i : N, if v ∈ inst.topo.laneShips i then
          inst.det.laneDist i *
            (∑ r ∈ inst.topo.laneShipRoutes i v,
              ((∑ e : E v, (plan.stage1.trips1 v r e : ℝ)) +
                ∑ e : E v, ((plan.stage2 s).trips2 v r e : ℝ))) *
            ∑ k : K, inst.det.capacity v k
        else 0) =
        (∑ r ∈ inst.topo.shipRoutes v,
          (∑ i : N, if v ∈ inst.topo.laneShips i ∧ r ∈ inst.topo.laneShipRoutes i v
            then inst.det.laneDist i else 0) *
          ((∑ e : E v, (plan.stage1.trips1 v r e : ℝ)) +
            ∑ e : E v, ((plan.stage2 s).trips2 v r e : ℝ))) *
        ∑ k : K, inst.det.capacity v k := by
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hv : v ∈ inst.topo.laneShips i
      · simp only [hv, ↓reduceIte, true_and]
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul, ← Finset.sum_subset (inst.topo.laneShipRoutes_subset i v)]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          simp only [hr, ↓reduceIte]
        · intro r _ hr
          simp only [hr, ↓reduceIte, zero_mul]
      · simp only [hv, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]
    have hRouteLe :
        (∑ r ∈ inst.topo.shipRoutes v,
          (∑ i : N, if v ∈ inst.topo.laneShips i ∧ r ∈ inst.topo.laneShipRoutes i v
            then inst.det.laneDist i else 0) *
          ((∑ e : E v, (plan.stage1.trips1 v r e : ℝ)) +
            ∑ e : E v, ((plan.stage2 s).trips2 v r e : ℝ))) ≤
          ∑ r ∈ inst.topo.shipRoutes v, inst.det.routeDist r *
            ((∑ e : E v, (plan.stage1.trips1 v r e : ℝ)) +
              ∑ e : E v, ((plan.stage2 s).trips2 v r e : ℝ)) := by
      refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right (hRouteCover v r hr) ?_
      exact add_nonneg (Finset.sum_nonneg fun e _ ↦ Nat.cast_nonneg _)
        (Finset.sum_nonneg fun e _ ↦ Nat.cast_nonneg _)
    have hExtraNonneg :
        0 ≤ (∑ r ∈ inst.topo.shipRoutes v, ∑ r' ∈ (inst.topo.shipRoutes v).erase r, ∑ e : E v,
              inst.det.transferDist r r' *
                ((1 / 2 : ℝ) * (plan.stage1.routePlan1 v).yTrans r r' e +
                  (1 / 2 : ℝ) * ((plan.stage2 s).routePlan2 v).yTrans r r' e +
                  (plan.stage1.routePlan1 v).yInit r r' e +
                  ((plan.stage2 s).routePlan2 v).yInit r r' e)) +
            inst.det.ballastDistPerDay v *
              (plan.stage1.ballastDays1 v + (plan.stage2 s).ballastDays2 v) := by
      refine add_nonneg (Finset.sum_nonneg fun r hr ↦ Finset.sum_nonneg fun r' hr' ↦
        Finset.sum_nonneg fun e _ ↦ mul_nonneg (hTransDistNonneg r r') ?_) ?_
      · have hr'_mem : r' ∈ inst.topo.shipRoutes v := Finset.mem_of_mem_erase hr'
        have hy1 := (hFlow1.1.2.2.1 r hr r' hr'_mem e).nonneg
        have hy2 := (hFlow2.2.2.1 r hr r' hr'_mem e).nonneg
        have hi1 := (hFlow1.1.2.1 r hr r' hr'_mem e).nonneg
        have hi2 := (hFlow2.2.1 r hr r' hr'_mem e).nonneg
        linarith
      · exact mul_nonneg (hBallastDistNonneg v) (add_nonneg hBal1 hBal2)
    have hTotalCap : 0 ≤ ∑ k : K, inst.det.capacity v k :=
      Finset.sum_nonneg fun k _ ↦ hCapNonneg v k
    have hDistLe :
        (∑ r ∈ inst.topo.shipRoutes v, inst.det.routeDist r *
          ((∑ e : E v, (plan.stage1.trips1 v r e : ℝ)) +
            ∑ e : E v, ((plan.stage2 s).trips2 v r e : ℝ))) ≤
          shipSupplyAnnualDist inst.topo inst.det plan.stage1 (plan.stage2 s) v := by
      rw [shipSupplyAnnualDist_def]
      linarith
    have hChain := hLaneBound.trans_eq hSwap
    exact hChain.trans (mul_le_mul_of_nonneg_right (hRouteLe.trans hDistLe) hTotalCap)
  exact hDem.trans (mul_le_mul_of_nonneg_left (add_le_add_right hWorkLe _) (hCiiNonneg v))

/-- Operational port-to-ballast substitution on ship `v₀` in stage **P-1**: shifting `δ` idle days
from port stay (`portDays1 v₀ - δ`) to idle ballast sailing (`ballastDays1 v₀ + δ`) while keeping
all routes, trips, and cargo decisions fixed. -/
def StageOneDecision.substBallastForPort
    (x₁ : StageOneDecision V N R K C E) (v₀ : V) (δ : ℝ) : StageOneDecision V N R K C E where
  trips1 := x₁.trips1
  routePlan1 := x₁.routePlan1
  contractCargo1 := x₁.contractCargo1
  spotCargo1 := x₁.spotCargo1
  portDays1 v := if v = v₀ then x₁.portDays1 v - δ else x₁.portDays1 v
  ballastDays1 v := if v = v₀ then x₁.ballastDays1 v + δ else x₁.ballastDays1 v

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq R] [DecidableEq C]
  [∀ v, Fintype (E v)] in
lemma StageOneDecision.substBallastForPort_def
    (x₁ : StageOneDecision V N R K C E) (v₀ : V) (δ : ℝ) :
    x₁.substBallastForPort v₀ δ =
      { trips1 := x₁.trips1
        routePlan1 := x₁.routePlan1
        contractCargo1 := x₁.contractCargo1
        spotCargo1 := x₁.spotCargo1
        portDays1 := fun v ↦ if v = v₀ then x₁.portDays1 v - δ else x₁.portDays1 v
        ballastDays1 := fun v ↦ if v = v₀ then x₁.ballastDays1 v + δ else x₁.ballastDays1 v } := by
  rfl

/-- Fleet-level Supply-based CII paradox (Section 6.3): if a Supply-based
CII feasible fleet deployment plan leaves ship `v₀` with `δ > 0` days of idle port stay (`δ ≤
portDays1 v₀`), and ballast sailing has higher daily emissions (`portEmissionPerDay v₀ <
ballastEmissionPerDay v₀`), higher daily cost (`portCostPerDay1 v₀ < ballastCostPerDay1 v₀`),
and ballast carbon intensity within the CII standard (`ballastEmissionPerDay v₀ ≤
ciiThreshold v₀ * ballastDistPerDay v₀ * ∑ k, capacity v₀ k`), then substituting `δ` days of port
stay into ballast sailing preserves full two-stage Supply-based CII feasibility while strictly
increasing total annual CO₂ emissions and strictly decreasing expected profit. -/
theorem fleet_ballast_substitution_paradox_step
    (inst : TwoStageFleetInstance V N R K C S E)
    (plan : FleetDeploymentPlan V N R K C S E)
    (hFeas : IsSupplyCiiDeploymentFeasible inst plan)
    (v₀ : V) (δ : ℝ) (hδPos : 0 < δ) (hPortAvail : δ ≤ plan.stage1.portDays1 v₀)
    (hPortEmitNonneg : 0 ≤ inst.det.portEmissionPerDay v₀)
    (hEmitRate : inst.det.portEmissionPerDay v₀ < inst.det.ballastEmissionPerDay v₀)
    (hCostRate : inst.det.portCostPerDay1 v₀ < inst.det.ballastCostPerDay1 v₀)
    (hCiiBal :
      inst.det.ballastEmissionPerDay v₀ ≤
        inst.det.ciiThreshold v₀ * inst.det.ballastDistPerDay v₀ *
          ∑ k : K, inst.det.capacity v₀ k) :
    let plan' : FleetDeploymentPlan V N R K C S E :=
      ⟨plan.stage1.substBallastForPort v₀ δ, plan.stage2⟩
    IsSupplyCiiDeploymentFeasible inst plan' ∧
      (∀ s : S, shipTotalEmission inst.topo inst.det plan.stage1 (plan.stage2 s) v₀ <
        shipTotalEmission inst.topo inst.det plan'.stage1 (plan'.stage2 s) v₀) ∧
      expectedProfit inst plan' < expectedProfit inst plan := by
  intro plan'
  have hDays1' : ∀ v : V,
      shipServiceDays1 inst.topo inst.det plan'.stage1 v =
        shipServiceDays1 inst.topo inst.det plan.stage1 v := by
    intro v
    simp only [shipServiceDays1_def, plan', StageOneDecision.substBallastForPort_def]
    by_cases hv : v = v₀ <;> simp [hv]
    ring
  have hFeas1' : IsStageOneFeasible inst.topo inst.det plan'.stage1 := by
    rcases hFeas.1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨h1, h2, fun v ↦ (hDays1' v).trans (h3 v), h4, h5, h6, h7, h8, h9, fun v ↦ ?_⟩
    simp only [plan', StageOneDecision.substBallastForPort_def]
    by_cases hv : v = v₀
    · subst hv; simp only [↓reduceIte]; exact ⟨by linarith, by linarith [(h10 v).2]⟩
    · simp only [hv, ↓reduceIte]; exact h10 v
  have hEmitEq : ∀ v s,
      shipTotalEmission inst.topo inst.det plan'.stage1 (plan'.stage2 s) v =
        shipTotalEmission inst.topo inst.det plan.stage1 (plan.stage2 s) v +
          if v = v₀ then δ * (inst.det.ballastEmissionPerDay v₀ - inst.det.portEmissionPerDay v₀)
          else 0 := by
    intro v s
    simp only [shipTotalEmission_def, plan', StageOneDecision.substBallastForPort_def]
    by_cases hv : v = v₀
    · subst hv; simp only [↓reduceIte]; ring
    · simp only [hv, ↓reduceIte]; ring
  have hDistEq : ∀ v s,
      shipSupplyAnnualDist inst.topo inst.det plan'.stage1 (plan'.stage2 s) v =
        shipSupplyAnnualDist inst.topo inst.det plan.stage1 (plan.stage2 s) v +
          if v = v₀ then δ * inst.det.ballastDistPerDay v₀ else 0 := by
    intro v s
    simp only [shipSupplyAnnualDist_def, plan', StageOneDecision.substBallastForPort_def]
    by_cases hv : v = v₀
    · subst hv; simp only [↓reduceIte]; ring
    · simp only [hv, ↓reduceIte]; ring
  have hCii' : ∀ v s, IsSupplyCiiCompliant inst.topo inst.det plan'.stage1 (plan'.stage2 s) v := by
    intro v s
    have hOrig := hFeas.2.2 v s
    rw [isSupplyCiiCompliant_iff, hEmitEq v s, hDistEq v s]
    by_cases hv : v = v₀
    · subst hv
      simp only [↓reduceIte]
      have hStep :
          δ * (inst.det.ballastEmissionPerDay v - inst.det.portEmissionPerDay v) ≤
            inst.det.ciiThreshold v * (δ * inst.det.ballastDistPerDay v) *
              ∑ k : K, inst.det.capacity v k := by
        have h1 :
            δ * (inst.det.ballastEmissionPerDay v - inst.det.portEmissionPerDay v) ≤
              δ * inst.det.ballastEmissionPerDay v :=
          mul_le_mul_of_nonneg_left (by linarith [hPortEmitNonneg]) hδPos.le
        have h2 :
            δ * inst.det.ballastEmissionPerDay v ≤
              δ * (inst.det.ciiThreshold v * inst.det.ballastDistPerDay v *
                ∑ k : K, inst.det.capacity v k) :=
          mul_le_mul_of_nonneg_left hCiiBal hδPos.le
        linarith
      rw [isSupplyCiiCompliant_iff] at hOrig
      linarith
    · simp only [hv, ↓reduceIte, add_zero]
      exact hOrig
  have hCost1' :
      stageOneCost inst.topo inst.det plan'.stage1 =
        stageOneCost inst.topo inst.det plan.stage1 +
          δ * (inst.det.ballastCostPerDay1 v₀ - inst.det.portCostPerDay1 v₀) := by
    simp only [stageOneCost_def, plan', StageOneDecision.substBallastForPort_def]
    have hDiff :
        (∑ v : V,
          (inst.det.ballastCostPerDay1 v * (if v = v₀ then plan.stage1.ballastDays1 v + δ
              else plan.stage1.ballastDays1 v) +
            inst.det.portCostPerDay1 v * (if v = v₀ then plan.stage1.portDays1 v - δ
              else plan.stage1.portDays1 v))) -
        (∑ v : V,
          (inst.det.ballastCostPerDay1 v * plan.stage1.ballastDays1 v +
            inst.det.portCostPerDay1 v * plan.stage1.portDays1 v)) =
        δ * (inst.det.ballastCostPerDay1 v₀ - inst.det.portCostPerDay1 v₀) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v₀]
      · simp only [↓reduceIte]; ring
      · intro v _ hv; simp [hv]
      · intro hmem; exact absurd (Finset.mem_univ v₀) hmem
    linarith
  refine ⟨⟨hFeas1', hFeas.2.1, hCii'⟩, fun s ↦ ?_, ?_⟩
  · rw [hEmitEq v₀ s]
    simp only [↓reduceIte]
    nlinarith
  · simp only [expectedProfit_def, expectedNetCost_def, stageOneNetCost_def]
    rw [hCost1']
    simp only [plan', StageOneDecision.substBallastForPort_def, stageOneRevenue_def]
    nlinarith

end Constraints

end Papers.arxiv_2511_14471

end
