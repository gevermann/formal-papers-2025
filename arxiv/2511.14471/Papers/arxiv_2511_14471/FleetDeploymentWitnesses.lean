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

public import Papers.arxiv_2511_14471.FleetDeploymentModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pulled-Prefix Emission Discrepancy and Concrete Two-Ship Fleet Witnesses

Formalization in Lean with standard axioms of the literal pulled-prefix ship emission expression
from Equations (31)–(32) (`\label{eq:demand_cii}`,
`Arxiv_Draft.tex:505, 508`), its exact algebraic multiplicity formula, its two-route counterexample
against `shipTotalEmission`, and the concrete two-ship, two-scenario fleet witnesses for joint
CII feasibility, tight Demand-based CII infeasibility, and the Supply-based CII port-to-ballast
paradox (Section 6.3) of Hanyu Cheng, Liangqi Cheng, and Xiwen Bai,
*Dynamic Carbon Intensity Indicator (CII) Management in Stochastic Tramp Shipping Market*
(`arXiv:2511.14471v1`).

## Main declarations

- **Pulled-prefix emission discrepancy (Equations (31)–(32))**: `literalPulledEmission31`,
  `literalPulledEmission31_def`, `literalPulledEmission31_eq`,
  `not_literalPulledEmission31_eq_shipTotalEmission_twoRoute`.
- **Concrete two-ship, two-scenario fleet witnesses (Section 6.3)**: `concreteFleetTopology`,
  `concreteFleetTopology_def`, `concreteFleetDetParams`, `concreteFleetDetParams_def`,
  `concreteFleetScenParams`, `concreteFleetScenParams_def`, `concreteFleetInstance`,
  `concreteFleetInstance_def`, `concreteStageOnePlan`, `concreteStageOnePlan_def`,
  `concreteStageTwoPlan`, `concreteStageTwoPlan_def`, `concreteFleet_joint_feasible`,
  `concreteFleet_tight_demandCii_infeasible`, `concreteFleet_tight_supply_cii_paradox`.

## Source correspondence

- Equations (31)–(32) (`\label{eq:demand_cii}`,
  `Arxiv_Draft.tex:505, 508`): `literalPulledEmission31`, `literalPulledEmission31_eq`,
  `not_literalPulledEmission31_eq_shipTotalEmission_twoRoute`.
- Section 6.3: `concreteFleetTopology`, `concreteFleetDetParams`,
  `concreteFleetScenParams`, `concreteFleetInstance`, `concreteStageOnePlan`,
  `concreteStageTwoPlan`, `concreteFleet_joint_feasible`,
  `concreteFleet_tight_demandCii_infeasible`, `concreteFleet_tight_supply_cii_paradox`.

## Formalization notes

- In Equations (31) and (32) (`\label{eq:demand_cii}` and `\label{eq:supply_cii}`,
  `Arxiv_Draft.tex:505, 508`), pulling the triple sum
  `∑ r ∈ R_v, ∑ r' ∈ R_v, ∑ r'' ∈ R_v \ {r'}` outside the round-trip, initial-transfer, and
  intra-stage-transfer emission terms multiplies those sums by `|R_v| * (|R_v| - 1)`, `|R_v| - 1`,
  and `|R_v|` respectively (`literalPulledEmission31_eq`), differing from `shipTotalEmission` on
  feasible multi-route schedules (`not_literalPulledEmission31_eq_shipTotalEmission_twoRoute`).
- On `concreteFleetInstance (49 / 10)`, `concreteFleet_tight_demandCii_infeasible` establishes
  that no two-stage deployment plan satisfies Demand-based CII compliance, whereas
  `concreteFleet_tight_supply_cii_paradox` shows that substituting `30` days of idle port stay into
  ballast sailing restores full Supply-based CII feasibility while strictly increasing emissions
  and strictly decreasing expected profit.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2511_14471

/-! ### 1. Pulled-Prefix Emission Sum Discrepancy (Equations (31)–(32)) -/

section PulledEmissionDiscrepancy

/-- Literal pulled-prefix ship emission expression from Equations (31)–(32)
(`\label{eq:demand_cii}` and `\label{eq:supply_cii}`, `Arxiv_Draft.tex:505, 508`), where the triple
sum `∑ r ∈ R_v, ∑ r' ∈ R_v, ∑ r'' ∈ R_v \ {r'}` scopes over all three emission summands. -/
noncomputable def literalPulledEmission31 {V N R K C : Type*} {E : V → Type*}
    [DecidableEq R] [∀ v, Fintype (E v)] (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) (v : V) : ℝ :=
  det.initEmission v +
    (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ topo.shipRoutes v,
        ∑ r'' ∈ (topo.shipRoutes v).erase r', ∑ e : E v,
      (det.roundTripEmission v r' e * ((x₁.trips1 v r' e : ℝ) + (x₂.trips2 v r' e : ℝ)) +
       det.transferEmission v r r' e *
         ((x₁.routePlan1 v).yInit r r' e + (x₂.routePlan2 v).yInit r r' e) +
       (1 / 2 : ℝ) * det.transferEmission v r' r'' e *
         ((x₁.routePlan1 v).yTrans r' r'' e + (x₂.routePlan2 v).yTrans r' r'' e))) +
    det.ballastEmissionPerDay v * (x₁.ballastDays1 v + x₂.ballastDays2 v) +
    det.portEmissionPerDay v * (x₁.portDays1 v + x₂.portDays2 v)

/-- Definitional unfolding lemma for `literalPulledEmission31`. -/
lemma literalPulledEmission31_def {V N R K C : Type*} {E : V → Type*}
    [DecidableEq R] [∀ v, Fintype (E v)] (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) (v : V) :
    literalPulledEmission31 topo det x₁ x₂ v =
      det.initEmission v +
        (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ topo.shipRoutes v,
            ∑ r'' ∈ (topo.shipRoutes v).erase r', ∑ e : E v,
          (det.roundTripEmission v r' e * ((x₁.trips1 v r' e : ℝ) + (x₂.trips2 v r' e : ℝ)) +
           det.transferEmission v r r' e *
             ((x₁.routePlan1 v).yInit r r' e + (x₂.routePlan2 v).yInit r r' e) +
           (1 / 2 : ℝ) * det.transferEmission v r' r'' e *
             ((x₁.routePlan1 v).yTrans r' r'' e + (x₂.routePlan2 v).yTrans r' r'' e))) +
        det.ballastEmissionPerDay v * (x₁.ballastDays1 v + x₂.ballastDays2 v) +
        det.portEmissionPerDay v * (x₁.portDays1 v + x₂.portDays2 v) := by
  rfl

/-- Exact algebraic expansion of `literalPulledEmission31`: pulling the triple sum
`∑ r ∈ R_v, ∑ r' ∈ R_v, ∑ r'' ∈ R_v \ {r'}` across all three emission terms multiplies the
round-trip emission sum by `|R_v| * (|R_v| - 1)`, the initial-transfer emission sum by
`|R_v| - 1`, and the intra-stage-transfer emission sum by `|R_v|`. -/
theorem literalPulledEmission31_eq {V N R K C : Type*} {E : V → Type*}
    [DecidableEq R] [∀ v, Fintype (E v)] (topo : FleetTopology V N R K C)
    (det : FleetDetParams V N R K C E) (x₁ : StageOneDecision V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) (v : V) :
    literalPulledEmission31 topo det x₁ x₂ v =
      det.initEmission v +
        ((topo.shipRoutes v).card : ℝ) * (((topo.shipRoutes v).card - 1 : ℕ) : ℝ) *
          (∑ r ∈ topo.shipRoutes v, ∑ e : E v,
            det.roundTripEmission v r e * ((x₁.trips1 v r e : ℝ) + (x₂.trips2 v r e : ℝ))) +
        (((topo.shipRoutes v).card - 1 : ℕ) : ℝ) *
          (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ topo.shipRoutes v, ∑ e : E v,
            det.transferEmission v r r' e *
              ((x₁.routePlan1 v).yInit r r' e + (x₂.routePlan2 v).yInit r r' e)) +
        ((topo.shipRoutes v).card : ℝ) *
          (∑ r ∈ topo.shipRoutes v, ∑ r' ∈ (topo.shipRoutes v).erase r, ∑ e : E v,
            (1 / 2 : ℝ) * det.transferEmission v r r' e *
              ((x₁.routePlan1 v).yTrans r r' e + (x₂.routePlan2 v).yTrans r r' e)) +
        det.ballastEmissionPerDay v * (x₁.ballastDays1 v + x₂.ballastDays2 v) +
        det.portEmissionPerDay v * (x₁.portDays1 v + x₂.portDays2 v) := by
  rw [literalPulledEmission31_def]
  set Rv := topo.shipRoutes v
  let rtTerm : R → E v → ℝ := fun r' e ↦
    det.roundTripEmission v r' e * ((x₁.trips1 v r' e : ℝ) + (x₂.trips2 v r' e : ℝ))
  let initTerm : R → R → E v → ℝ := fun r r' e ↦
    det.transferEmission v r r' e *
      ((x₁.routePlan1 v).yInit r r' e + (x₂.routePlan2 v).yInit r r' e)
  let transTerm : R → R → E v → ℝ := fun r' r'' e ↦
    (1 / 2 : ℝ) * det.transferEmission v r' r'' e *
      ((x₁.routePlan1 v).yTrans r' r'' e + (x₂.routePlan2 v).yTrans r' r'' e)
  have hInner : ∀ r : R, ∀ r' ∈ Rv,
      (∑ r'' ∈ Rv.erase r', ∑ e : E v, (rtTerm r' e + initTerm r r' e + transTerm r' r'' e)) =
        (((Rv.card - 1 : ℕ) : ℝ) * (∑ e : E v, rtTerm r' e) +
          ((Rv.card - 1 : ℕ) : ℝ) * (∑ e : E v, initTerm r r' e)) +
          (∑ r'' ∈ Rv.erase r', ∑ e : E v, transTerm r' r'' e) := by
    intro r r' hr'
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hr', nsmul_eq_mul]
  have hMid : ∀ r : R,
      (∑ r' ∈ Rv, ∑ r'' ∈ Rv.erase r', ∑ e : E v,
          (rtTerm r' e + initTerm r r' e + transTerm r' r'' e)) =
        ((Rv.card - 1 : ℕ) : ℝ) * (∑ r' ∈ Rv, ∑ e : E v, rtTerm r' e) +
          ((Rv.card - 1 : ℕ) : ℝ) * (∑ r' ∈ Rv, ∑ e : E v, initTerm r r' e) +
          (∑ r' ∈ Rv, ∑ r'' ∈ Rv.erase r', ∑ e : E v, transTerm r' r'' e) := by
    intro r
    rw [Finset.sum_congr rfl (hInner r)]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hOuter :
      (∑ r ∈ Rv, ∑ r' ∈ Rv, ∑ r'' ∈ Rv.erase r', ∑ e : E v,
          (rtTerm r' e + initTerm r r' e + transTerm r' r'' e)) =
        (Rv.card : ℝ) * (((Rv.card - 1 : ℕ) : ℝ) * (∑ r ∈ Rv, ∑ e : E v, rtTerm r e)) +
          ((Rv.card - 1 : ℕ) : ℝ) * (∑ r ∈ Rv, ∑ r' ∈ Rv, ∑ e : E v, initTerm r r' e) +
          (Rv.card : ℝ) * (∑ r ∈ Rv, ∑ r' ∈ Rv.erase r, ∑ e : E v, transTerm r r' e) := by
    simp_rw [hMid, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  change det.initEmission v +
      (∑ r ∈ Rv, ∑ r' ∈ Rv, ∑ r'' ∈ Rv.erase r', ∑ e : E v,
        (rtTerm r' e + initTerm r r' e + transTerm r' r'' e)) +
      det.ballastEmissionPerDay v * (x₁.ballastDays1 v + x₂.ballastDays2 v) +
      det.portEmissionPerDay v * (x₁.portDays1 v + x₂.portDays2 v) =
    det.initEmission v +
      (Rv.card : ℝ) * ((Rv.card - 1 : ℕ) : ℝ) * (∑ r ∈ Rv, ∑ e : E v, rtTerm r e) +
      ((Rv.card - 1 : ℕ) : ℝ) * (∑ r ∈ Rv, ∑ r' ∈ Rv, ∑ e : E v, initTerm r r' e) +
      (Rv.card : ℝ) * (∑ r ∈ Rv, ∑ r' ∈ Rv.erase r, ∑ e : E v, transTerm r r' e) +
      det.ballastEmissionPerDay v * (x₁.ballastDays1 v + x₂.ballastDays2 v) +
      det.portEmissionPerDay v * (x₁.portDays1 v + x₂.portDays2 v)
  rw [hOuter]
  ring

/-- Concrete feasible two-route witness (`Fin 2`, `shipRoutes () = Finset.univ`) showing that
`literalPulledEmission31 topo det x₁ x₂ () ≠ shipTotalEmission topo det x₁ x₂ ()` (`640 ≠ 330`). -/
theorem not_literalPulledEmission31_eq_shipTotalEmission_twoRoute :
    let topo : FleetTopology Unit Unit (Fin 2) Unit Unit :=
      { shipRoutes := fun _ ↦ Finset.univ
        laneShipRoutes := fun _ _ ↦ Finset.univ
        laneContracts := fun _ ↦ {()}
        laneShips := fun _ ↦ {()}
        capContracts := fun _ ↦ {()}
        contractCaps := fun _ ↦ {()}
        laneShipRoutes_subset := fun _ _ ↦ Finset.Subset.refl _
        cap_contract_compat := fun _ _ ↦ Iff.rfl }
    let det : FleetDetParams Unit Unit (Fin 2) Unit Unit (fun _ ↦ Unit) :=
      { availDays1 := fun _ ↦ 40
        availDays2 := fun _ ↦ 40
        capacity := fun _ _ ↦ 100
        roundTripDays := fun _ _ _ ↦ 20
        transferDays := fun _ _ _ _ ↦ 0
        freqReq1 := fun _ ↦ 1
        freqReq2 := fun _ ↦ 1
        contractDemand1 := fun _ ↦ 50
        spotAvail1 := fun _ _ ↦ 0
        roundTripCost1 := fun _ _ _ ↦ 1000
        transferCost1 := fun _ _ _ _ ↦ 0
        ballastCostPerDay1 := fun _ ↦ 100
        portCostPerDay1 := fun _ ↦ 10
        spotUnitRev1 := fun _ _ ↦ 5
        portEmissionPerDay := fun _ ↦ 0
        roundTripEmission := fun _ _ _ ↦ 100
        transferEmission := fun _ _ _ _ ↦ 10
        ballastEmissionPerDay := fun _ ↦ 0
        initEmission := fun _ ↦ 0
        initWorkIntensity := fun _ ↦ 0
        laneDist := fun _ ↦ 10
        ballastDistPerDay := fun _ ↦ 10
        routeDist := fun _ ↦ 10
        transferDist := fun _ _ ↦ 0
        initRoute := fun _ r ↦ if r = 0 then 1 else 0
        ciiThreshold := fun _ ↦ 1
        bigM := 10 }
    let sp : ScenarioParams Unit Unit (Fin 2) Unit Unit (fun _ ↦ Unit) :=
      { contractDemand2 := fun _ ↦ 50
        spotAvail2 := fun _ _ ↦ 0
        roundTripCost2 := fun _ _ _ ↦ 1000
        transferCost2 := fun _ _ _ _ ↦ 0
        ballastCostPerDay2 := fun _ ↦ 100
        portCostPerDay2 := fun _ ↦ 10
        spotUnitRev2 := fun _ _ ↦ 5 }
    let x₁ : StageOneDecision Unit Unit (Fin 2) Unit Unit (fun _ ↦ Unit) :=
      { trips1 := fun _ _ _ ↦ 1
        routePlan1 := fun _ ↦
          { ySel := fun _ ↦ 1
            yInit := fun r r' _ ↦ if r = 0 ∧ r' = 0 then 1 else 0
            yTrans := fun r r' _ ↦ if r ≠ r' then 1 else 0
            yTerm := fun r ↦ if r = 1 then 1 else 0 }
        contractCargo1 := fun _ _ _ _ ↦ 50
        spotCargo1 := fun _ _ _ ↦ 0
        portDays1 := fun _ ↦ 0
        ballastDays1 := fun _ ↦ 0 }
    let x₂ : StageTwoDecision Unit Unit (Fin 2) Unit Unit (fun _ ↦ Unit) :=
      { trips2 := fun _ r _ ↦ if r = 1 then 1 else 0
        initRoute2 := fun _ r ↦ if r = 1 then 1 else 0
        routePlan2 := fun _ ↦
          { ySel := fun r ↦ if r = 1 then 1 else 0
            yInit := fun r r' _ ↦ if r = 1 ∧ r' = 1 then 1 else 0
            yTrans := fun _ _ _ ↦ 0
            yTerm := fun r ↦ if r = 1 then 1 else 0 }
        contractCargo2 := fun _ _ _ _ ↦ 50
        spotCargo2 := fun _ _ _ ↦ 0
        portDays2 := fun _ ↦ 20
        ballastDays2 := fun _ ↦ 0 }
    topo.shipRoutes () = Finset.univ ∧
      IsStageOneFeasible topo det x₁ ∧
      IsStageTwoScenarioFeasible topo det sp x₁ x₂ ∧
      literalPulledEmission31 topo det x₁ x₂ () ≠ shipTotalEmission topo det x₁ x₂ () := by
  intro topo det sp x₁ x₂
  have hStage1 : IsStageOneFeasible topo det x₁ := by
    rw [isStageOneFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ r _; simp [det, x₁]
    · intro _
      rw [isStageRouteFlowOn_iff, isStageTwoRouteFlowOn_iff]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro r _; simp [x₁]
      · intro r _ r' _ _; exact Optimization.isBinary_ite _
      · intro r _ r' _ _; exact Optimization.isBinary_ite _
      · intro r _ _; simp [x₁]
      · intro r _; fin_cases r <;> simp [topo, det, x₁]
      · intro r' _; fin_cases r' <;> simp [topo, x₁]
      · intro r _ r' hr'; fin_cases r <;> fin_cases r' <;>
          simp_all [topo, transMatrix_def, x₁]
      · intro r _ r' hr' _; fin_cases r <;> fin_cases r' <;> simp_all [x₁]
      · simp only [topo, initMatrix_def, transMatrix_def, x₁,
          Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two]
        simp; norm_num
      · intro r _; exact Optimization.isBinary_ite _
      · intro r' _
        rw [routeDegreeOn_def, Finset.sum_erase_eq_sub (Finset.mem_univ r')]
        fin_cases r' <;> simp [topo, initMatrix_def, transMatrix_def, x₁, Fin.sum_univ_two] <;>
          norm_num
      · intro r' _
        rw [routeDegreeOn_def, Finset.sum_erase_eq_sub (Finset.mem_univ r')]
        fin_cases r' <;> simp [topo, initMatrix_def, transMatrix_def, x₁, Fin.sum_univ_two]
      · simp [topo, x₁]
    · intro _
      simp [shipServiceDays1_def, topo, det, x₁, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      norm_num
    · intro _ _ _; simp [topo, det, x₁]
    · intro _ _ _; simp [topo, det, x₁]
    · intro _ _ _ _; simp [topo, det, x₁]; norm_num
    · intro _ _; simp [topo, det, x₁]
    · intro _ _ _ _ _; simp [x₁]
    · intro _ _ _ _; simp [x₁]
    · intro _; simp [x₁]
  have hStage2 : IsStageTwoScenarioFeasible topo det sp x₁ x₂ := by
    rw [isStageTwoScenarioFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ r _; fin_cases r <;> simp [det, x₂]
    · intro _ r _; exact Optimization.isBinary_ite _
    · intro _ r' _
      rw [routeDegreeOn_def, Finset.sum_erase_eq_sub (Finset.mem_univ r')]
      fin_cases r' <;> simp [topo, initMatrix_def, transMatrix_def, x₁, x₂, Fin.sum_univ_two] <;>
        norm_num
    · intro _ r' _
      rw [routeDegreeOn_def, Finset.sum_erase_eq_sub (Finset.mem_univ r')]
      fin_cases r' <;> simp [topo, initMatrix_def, transMatrix_def, x₁, x₂, Fin.sum_univ_two]
    · intro _; simp [topo, x₂]
    · intro _
      rw [isStageTwoRouteFlowOn_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r _; exact Optimization.isBinary_ite _
      · intro r _ r' _ _; exact Optimization.isBinary_ite _
      · intro r _ r' _ _; simp [x₂]
      · intro r _ _; simp [x₂]
      · intro r _; fin_cases r <;> simp [topo, x₂]
      · intro r' _; fin_cases r' <;> simp [topo, x₂]
      · intro r _ r' hr'; fin_cases r <;> fin_cases r' <;>
          simp_all [topo, transMatrix_def, x₂]
      · intro r _ r' hr' _; simp [x₂]
      · simp only [topo, initMatrix_def, transMatrix_def, x₂,
          Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two]
        simp
    · intro _
      simp [shipServiceDays2_def, topo, det, x₂, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      norm_num
    · intro _ _ _; simp [topo, det, x₂]
    · intro _ _ _; simp [topo, sp, x₂]
    · intro _ _ _ _; simp [topo, det, x₂]; norm_num
    · intro _ _; simp [topo, sp, x₂]
    · intro _ _ _ _ _; simp [x₂]
    · intro _ _ _ _; simp [x₂]
    · intro _; simp [x₂]
  refine ⟨rfl, hStage1, hStage2, ?_⟩
  rw [literalPulledEmission31_eq, shipTotalEmission_def]
  simp only [topo, det, x₁, x₂, Finset.card_univ, Fintype.card_fin,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two]
  simp
  norm_num

end PulledEmissionDiscrepancy

/-! ### 2. Concrete Non-Degenerate Two-Ship, Two-Scenario Fleet Witnesses -/

section ConcreteFleetWitnesses

/-- Two-ship (`Fin 2`), two-lane (`Fin 2`), two-route (`Fin 2`), single-capacity (`Unit`),
single-contract (`Unit`) topology where ship `0` serves route `0` (lane `0`) and ship `1` serves
route `1` (lane `1`). -/
def concreteFleetTopology : FleetTopology (Fin 2) (Fin 2) (Fin 2) Unit Unit where
  shipRoutes v := {v}
  laneShipRoutes i v := if i = v then {v} else ∅
  laneContracts _ := {()}
  laneShips i := {i}
  capContracts _ := {()}
  contractCaps _ := {()}
  laneShipRoutes_subset i v := by
    by_cases h : i = v <;> simp [h]
  cap_contract_compat _ _ := Iff.rfl

/-- Definitional unfolding lemma for `concreteFleetTopology`. -/
lemma concreteFleetTopology_def :
    concreteFleetTopology =
      { shipRoutes := fun v ↦ {v}
        laneShipRoutes := fun i v ↦ if i = v then {v} else ∅
        laneContracts := fun _ ↦ {()}
        laneShips := fun i ↦ {i}
        capContracts := fun _ ↦ {()}
        contractCaps := fun _ ↦ {()}
        laneShipRoutes_subset := fun i v ↦ by by_cases h : i = v <;> simp [h]
        cap_contract_compat := fun _ _ ↦ Iff.rfl } := by
  rfl

/-- Deterministic parameters for the concrete two-ship instance with CII threshold `cii`. -/
def concreteFleetDetParams (cii : ℝ) :
    FleetDetParams (Fin 2) (Fin 2) (Fin 2) Unit Unit (fun _ ↦ Unit) where
  availDays1 _ := 120
  availDays2 _ := 120
  capacity _ _ := 20000
  roundTripDays _ _ _ := 40
  transferDays _ _ _ _ := 0
  freqReq1 _ := 2
  freqReq2 _ := 2
  contractDemand1 _ := 30000
  spotAvail1 _ _ := 10000
  roundTripCost1 _ _ _ := 500000
  transferCost1 _ _ _ _ := 0
  ballastCostPerDay1 _ := 15000
  portCostPerDay1 _ := 2000
  spotUnitRev1 _ _ := 80
  portEmissionPerDay _ := 5000000
  roundTripEmission _ _ _ := 1500000000
  transferEmission _ _ _ _ := 0
  ballastEmissionPerDay _ := 25000000
  initEmission _ := 0
  initWorkIntensity _ := 0
  laneDist _ := 8000
  ballastDistPerDay _ := 288
  routeDist _ := 16000
  transferDist _ _ := 0
  initRoute v r := if r = v then 1 else 0
  ciiThreshold _ := cii
  bigM := 10

/-- Definitional unfolding lemma for `concreteFleetDetParams`. -/
lemma concreteFleetDetParams_def (cii : ℝ) :
    concreteFleetDetParams cii =
      { availDays1 := fun _ ↦ 120
        availDays2 := fun _ ↦ 120
        capacity := fun _ _ ↦ 20000
        roundTripDays := fun _ _ _ ↦ 40
        transferDays := fun _ _ _ _ ↦ 0
        freqReq1 := fun _ ↦ 2
        freqReq2 := fun _ ↦ 2
        contractDemand1 := fun _ ↦ 30000
        spotAvail1 := fun _ _ ↦ 10000
        roundTripCost1 := fun _ _ _ ↦ 500000
        transferCost1 := fun _ _ _ _ ↦ 0
        ballastCostPerDay1 := fun _ ↦ 15000
        portCostPerDay1 := fun _ ↦ 2000
        spotUnitRev1 := fun _ _ ↦ 80
        portEmissionPerDay := fun _ ↦ 5000000
        roundTripEmission := fun _ _ _ ↦ 1500000000
        transferEmission := fun _ _ _ _ ↦ 0
        ballastEmissionPerDay := fun _ ↦ 25000000
        initEmission := fun _ ↦ 0
        initWorkIntensity := fun _ ↦ 0
        laneDist := fun _ ↦ 8000
        ballastDistPerDay := fun _ ↦ 288
        routeDist := fun _ ↦ 16000
        transferDist := fun _ _ ↦ 0
        initRoute := fun v r ↦ if r = v then 1 else 0
        ciiThreshold := fun _ ↦ cii
        bigM := 10 } := by
  rfl

/-- Two equally weighted scenarios (`Fin 2`) for the concrete fleet witness. -/
def concreteFleetScenParams (s : Fin 2) :
    ScenarioParams (Fin 2) (Fin 2) (Fin 2) Unit Unit (fun _ ↦ Unit) where
  contractDemand2 _ := if s = 0 then 30000 else 36000
  spotAvail2 _ _ := 10000
  roundTripCost2 _ _ _ := if s = 0 then 500000 else 600000
  transferCost2 _ _ _ _ := 0
  ballastCostPerDay2 _ := 15000
  portCostPerDay2 _ := 2000
  spotUnitRev2 _ _ := 80

/-- Definitional unfolding lemma for `concreteFleetScenParams`. -/
lemma concreteFleetScenParams_def (s : Fin 2) :
    concreteFleetScenParams s =
      { contractDemand2 := fun _ ↦ if s = 0 then 30000 else 36000
        spotAvail2 := fun _ _ ↦ 10000
        roundTripCost2 := fun _ _ _ ↦ if s = 0 then 500000 else 600000
        transferCost2 := fun _ _ _ _ ↦ 0
        ballastCostPerDay2 := fun _ ↦ 15000
        portCostPerDay2 := fun _ ↦ 2000
        spotUnitRev2 := fun _ _ ↦ 80 } := by
  rfl

/-- Concrete two-stage fleet instance parameterized by annual CII threshold `cii`. -/
noncomputable def concreteFleetInstance (cii : ℝ) :
    TwoStageFleetInstance (Fin 2) (Fin 2) (Fin 2) Unit Unit (Fin 2) (fun _ ↦ Unit) where
  topo := concreteFleetTopology
  det := concreteFleetDetParams cii
  prob _ := 1 / 2
  scen := concreteFleetScenParams

/-- Definitional unfolding lemma for `concreteFleetInstance`. -/
lemma concreteFleetInstance_def (cii : ℝ) :
    concreteFleetInstance cii =
      { topo := concreteFleetTopology
        det := concreteFleetDetParams cii
        prob := fun _ ↦ 1 / 2
        scen := concreteFleetScenParams } := by
  rfl

/-- Baseline first-stage deployment plan (`2` round trips and `40 - ballastDays` idle port days). -/
def concreteStageOnePlan (ballastDays : ℝ) :
    StageOneDecision (Fin 2) (Fin 2) (Fin 2) Unit Unit (fun _ ↦ Unit) where
  trips1 v r _ := if r = v then 2 else 0
  routePlan1 v :=
    { ySel := fun r ↦ if r = v then 1 else 0
      yInit := fun r r' _ ↦ if r = v ∧ r' = v then 1 else 0
      yTrans := fun _ _ _ ↦ 0
      yTerm := fun r ↦ if r = v then 1 else 0 }
  contractCargo1 i v _ _ := if i = v then 30000 else 0
  spotCargo1 i v _ := if i = v then 10000 else 0
  portDays1 _ := 40 - ballastDays
  ballastDays1 _ := ballastDays

/-- Definitional unfolding lemma for `concreteStageOnePlan`. -/
lemma concreteStageOnePlan_def (ballastDays : ℝ) :
    concreteStageOnePlan ballastDays =
      { trips1 := fun v r _ ↦ if r = v then 2 else 0
        routePlan1 := fun v ↦
          { ySel := fun r ↦ if r = v then 1 else 0
            yInit := fun r r' _ ↦ if r = v ∧ r' = v then 1 else 0
            yTrans := fun _ _ _ ↦ 0
            yTerm := fun r ↦ if r = v then 1 else 0 }
        contractCargo1 := fun i v _ _ ↦ if i = v then 30000 else 0
        spotCargo1 := fun i v _ ↦ if i = v then 10000 else 0
        portDays1 := fun _ ↦ 40 - ballastDays
        ballastDays1 := fun _ ↦ ballastDays } := by
  rfl

/-- Baseline second-stage recourse plan (`2` round trips and `40` idle port days per ship). -/
def concreteStageTwoPlan (s : Fin 2) :
    StageTwoDecision (Fin 2) (Fin 2) (Fin 2) Unit Unit (fun _ ↦ Unit) where
  trips2 v r _ := if r = v then 2 else 0
  initRoute2 v r := if r = v then 1 else 0
  routePlan2 v :=
    { ySel := fun r ↦ if r = v then 1 else 0
      yInit := fun r r' _ ↦ if r = v ∧ r' = v then 1 else 0
      yTrans := fun _ _ _ ↦ 0
      yTerm := fun r ↦ if r = v then 1 else 0 }
  contractCargo2 i v _ _ := if i = v then (if s = 0 then 30000 else 36000) else 0
  spotCargo2 i v _ := if i = v then 4000 else 0
  portDays2 _ := 40
  ballastDays2 _ := 0

/-- Definitional unfolding lemma for `concreteStageTwoPlan`. -/
lemma concreteStageTwoPlan_def (s : Fin 2) :
    concreteStageTwoPlan s =
      { trips2 := fun v r _ ↦ if r = v then 2 else 0
        initRoute2 := fun v r ↦ if r = v then 1 else 0
        routePlan2 := fun v ↦
          { ySel := fun r ↦ if r = v then 1 else 0
            yInit := fun r r' _ ↦ if r = v ∧ r' = v then 1 else 0
            yTrans := fun _ _ _ ↦ 0
            yTerm := fun r ↦ if r = v then 1 else 0 }
        contractCargo2 := fun i v _ _ ↦ if i = v then (if s = 0 then 30000 else 36000) else 0
        spotCargo2 := fun i v _ ↦ if i = v then 4000 else 0
        portDays2 := fun _ ↦ 40
        ballastDays2 := fun _ ↦ 0 } := by
  rfl

private lemma concreteStageOne_feasible (cii ballastDays : ℝ) (h0 : 0 ≤ ballastDays)
    (h40 : ballastDays ≤ 40) :
    IsStageOneFeasible (concreteFleetInstance cii).topo (concreteFleetInstance cii).det
      (concreteStageOnePlan ballastDays) := by
  rw [isStageOneFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v r hr
    fin_cases v <;>
      simp_all [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageOnePlan] <;>
      norm_num
  · intro v
    rw [isStageRouteFlowOn_iff, isStageTwoRouteFlowOn_iff]
    fin_cases v <;>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageOnePlan, Optimization.isBinary_iff, initMatrix_def, transMatrix_def,
        routeDegreeOn_def, Finset.filter_eq', Finset.card_singleton] <;>
      norm_num
  · intro v
    fin_cases v <;>
      simp [shipServiceDays1_def, concreteFleetInstance, concreteFleetTopology,
        concreteFleetDetParams, concreteStageOnePlan] <;>
      ring
  · intro i _ _
    fin_cases i <;>
      simp [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageOnePlan]
  · intro i _ _
    fin_cases i <;>
      simp [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageOnePlan]
  · intro i v hv _
    fin_cases i <;> fin_cases v <;>
      simp [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageOnePlan] <;>
      norm_num
  · intro i _
    fin_cases i <;>
      simp [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageOnePlan]
  · intro i v hv _ _
    fin_cases i <;> fin_cases v <;>
      simp_all [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageOnePlan]
  · intro i v hv _
    fin_cases i <;> fin_cases v <;>
      simp_all [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageOnePlan]
  · intro v
    fin_cases v <;> simp only [concreteStageOnePlan] <;> exact ⟨by linarith, h0⟩

private lemma concreteStageTwo_feasible (cii ballastDays : ℝ) (s : Fin 2) :
    IsStageTwoScenarioFeasible (concreteFleetInstance cii).topo (concreteFleetInstance cii).det
      ((concreteFleetInstance cii).scen s) (concreteStageOnePlan ballastDays)
      (concreteStageTwoPlan s) := by
  rw [isStageTwoScenarioFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v r hr
    fin_cases v <;>
      simp_all [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageTwoPlan] <;>
      norm_num
  · intro v r hr
    fin_cases v <;>
      simp_all [concreteFleetInstance, concreteFleetTopology, concreteStageTwoPlan,
        Optimization.isBinary_iff]
  · intro v r' hr'
    fin_cases v <;> fin_cases s <;>
      simp_all [routeDegreeOn_def, concreteFleetInstance, concreteFleetTopology,
        concreteStageOnePlan, concreteStageTwoPlan, initMatrix_def, transMatrix_def] <;>
      norm_num
  · intro v r' hr'
    fin_cases v <;> fin_cases s <;>
      simp_all [routeDegreeOn_def, concreteFleetInstance, concreteFleetTopology,
        concreteStageOnePlan, concreteStageTwoPlan, initMatrix_def, transMatrix_def]
  · intro v
    fin_cases v <;>
      simp [concreteFleetInstance, concreteFleetTopology, concreteStageTwoPlan]
  · intro v
    rw [isStageTwoRouteFlowOn_iff]
    fin_cases v <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [concreteFleetInstance, concreteFleetTopology, concreteStageTwoPlan,
        Optimization.isBinary_iff, initMatrix_def, transMatrix_def, Finset.filter_eq',
        Finset.card_singleton]
  · intro v
    fin_cases v <;>
      simp [shipServiceDays2_def, concreteFleetInstance, concreteFleetTopology,
        concreteFleetDetParams, concreteStageTwoPlan] <;>
      norm_num
  · intro i _ _
    fin_cases i <;>
      simp [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageTwoPlan]
  · intro i _ _
    fin_cases i <;> fin_cases s <;>
      simp [concreteFleetInstance, concreteFleetTopology, concreteFleetScenParams,
        concreteStageTwoPlan]
  · intro i v hv _
    fin_cases i <;> fin_cases v <;> fin_cases s <;>
      simp [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageTwoPlan] <;>
      norm_num
  · intro i _
    fin_cases i <;>
      simp [concreteFleetInstance, concreteFleetTopology, concreteFleetScenParams,
        concreteStageTwoPlan] <;>
      norm_num
  · intro i v hv _ _
    fin_cases i <;> fin_cases v <;> fin_cases s <;> simp [concreteStageTwoPlan]
  · intro i v hv _
    fin_cases i <;> fin_cases v <;> simp [concreteStageTwoPlan]
  · intro v
    fin_cases v <;> simp [concreteStageTwoPlan]

/-- Joint non-vacuity witness: under the lenient CII threshold `11.8` (Section 6.1), the concrete
two-ship, two-scenario deployment plan satisfies every constraint under both Demand-based and
Supply-based CII simultaneously. -/
theorem concreteFleet_joint_feasible :
    let inst := concreteFleetInstance (118 / 10)
    let plan : FleetDeploymentPlan (Fin 2) (Fin 2) (Fin 2) Unit Unit (Fin 2) (fun _ ↦ Unit) :=
      ⟨concreteStageOnePlan 0, concreteStageTwoPlan⟩
    IsDemandCiiDeploymentFeasible inst plan ∧ IsSupplyCiiDeploymentFeasible inst plan := by
  intro inst plan
  have hStage1 : IsStageOneFeasible inst.topo inst.det plan.stage1 :=
    concreteStageOne_feasible (118 / 10) 0 le_rfl (by norm_num)
  have hStage2 : ∀ s : Fin 2, IsStageTwoScenarioFeasible inst.topo inst.det (inst.scen s)
      plan.stage1 (plan.stage2 s) :=
    concreteStageTwo_feasible (118 / 10) 0
  have hDem : ∀ v s, IsDemandCiiCompliant inst.topo inst.det plan.stage1 (plan.stage2 s) v := by
    intro v s
    rw [isDemandCiiCompliant_iff, shipTotalEmission_def, shipDemandWorkIntensity_def,
      Fin.sum_univ_two]
    fin_cases v <;> fin_cases s <;>
      simp [inst, plan, concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageOnePlan, concreteStageTwoPlan] <;>
      norm_num
  have hSup : ∀ v s, IsSupplyCiiCompliant inst.topo inst.det plan.stage1 (plan.stage2 s) v := by
    intro v s
    fin_cases v <;> fin_cases s <;>
      simp [isSupplyCiiCompliant_iff, shipTotalEmission_def, shipSupplyAnnualDist_def, inst, plan,
        concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageOnePlan, concreteStageTwoPlan] <;>
      norm_num
  rw [isDemandCiiDeploymentFeasible_iff, isSupplyCiiDeploymentFeasible_iff]
  exact ⟨⟨hStage1, hStage2, hDem⟩, ⟨hStage1, hStage2, hSup⟩⟩

/-- Universal infeasibility of Demand-based CII under the tightened threshold `4.9`: no two-stage
fleet deployment plan satisfies Demand-based CII compliance on `concreteFleetInstance (49 / 10)`.
-/
theorem concreteFleet_tight_demandCii_infeasible
    (plan : FleetDeploymentPlan (Fin 2) (Fin 2) (Fin 2) Unit Unit (Fin 2) (fun _ ↦ Unit)) :
    ¬ IsDemandCiiDeploymentFeasible (concreteFleetInstance (49 / 10)) plan := by
  intro hFeas
  rw [isDemandCiiDeploymentFeasible_iff] at hFeas
  rcases hFeas with ⟨hStage1, hStage2, hDem⟩
  rw [isStageOneFeasible_iff] at hStage1
  rcases hStage1 with ⟨_, _, _, hFreq1, hDem1, _, hSpot1, _, _, hSlack1⟩
  have hStage2_0 := hStage2 0
  rw [isStageTwoScenarioFeasible_iff] at hStage2_0
  rcases hStage2_0 with ⟨_, _, _, _, _, _, _, hFreq2, hDem2, _, hSpot2, _, _, hSlack2⟩
  have hf1 := hFreq1 0 () (by simp [concreteFleetInstance, concreteFleetTopology])
  simp only [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
    ↓reduceIte, Finset.sum_singleton, Finset.univ_unique, PUnit.default_eq_unit] at hf1
  have hf2 := hFreq2 0 () (by simp [concreteFleetInstance, concreteFleetTopology])
  simp only [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
    ↓reduceIte, Finset.sum_singleton, Finset.univ_unique, PUnit.default_eq_unit] at hf2
  have hd1 := hDem1 0 () (by simp [concreteFleetInstance, concreteFleetTopology])
  simp only [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
    Finset.sum_singleton] at hd1
  have hs1 := hSpot1 0 ()
  simp only [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
    Finset.sum_singleton] at hs1
  have hd2 := hDem2 0 () (by simp [concreteFleetInstance, concreteFleetTopology])
  simp only [concreteFleetInstance, concreteFleetTopology, concreteFleetScenParams,
    Finset.sum_singleton, ↓reduceIte] at hd2
  have hs2 := hSpot2 0 ()
  simp only [concreteFleetInstance, concreteFleetTopology, concreteFleetScenParams,
    Finset.sum_singleton] at hs2
  obtain ⟨hp1, hb1⟩ := hSlack1 0
  obtain ⟨hp2, hb2⟩ := hSlack2 0
  have hEmit :
      6000000000 ≤
        shipTotalEmission (concreteFleetInstance (49 / 10)).topo
          (concreteFleetInstance (49 / 10)).det plan.stage1 (plan.stage2 0) 0 := by
    rw [shipTotalEmission_def]
    simp only [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
      Finset.sum_singleton, Finset.erase_singleton, Finset.sum_empty, Finset.univ_unique,
      PUnit.default_eq_unit, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    linarith
  have hWork :
      shipDemandWorkIntensity (concreteFleetInstance (49 / 10)).topo
          (concreteFleetInstance (49 / 10)).det plan.stage1 (plan.stage2 0) 0 ≤
        640000000 := by
    rw [shipDemandWorkIntensity_def, Fin.sum_univ_two]
    simp only [concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
      Finset.mem_singleton, ↓reduceIte, Fin.isValue, zero_ne_one, add_zero,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Finset.inter_self]
    linarith
  have hCii :
      shipTotalEmission (concreteFleetInstance (49 / 10)).topo
          (concreteFleetInstance (49 / 10)).det plan.stage1 (plan.stage2 0) 0 ≤
        (49 / 10 : ℝ) * (0 + shipDemandWorkIntensity (concreteFleetInstance (49 / 10)).topo
          (concreteFleetInstance (49 / 10)).det plan.stage1 (plan.stage2 0) 0) :=
    (isDemandCiiCompliant_iff _ _ _ _ _).mp (hDem 0 0)
  linarith

/-- Fleet-level paradox witness: under the tightened CII threshold `4.9`, the zero-ballast plan is
infeasible under both Demand-based and Supply-based CII, whereas substituting `30` days of idle
port stay into ballast sailing restores full Supply-based CII feasibility while strictly
increasing annual CO₂ emissions and strictly reducing expected profit. -/
theorem concreteFleet_tight_supply_cii_paradox :
    let inst := concreteFleetInstance (49 / 10)
    let plan0 : FleetDeploymentPlan (Fin 2) (Fin 2) (Fin 2) Unit Unit (Fin 2) (fun _ ↦ Unit) :=
      ⟨concreteStageOnePlan 0, concreteStageTwoPlan⟩
    let planBal : FleetDeploymentPlan (Fin 2) (Fin 2) (Fin 2) Unit Unit (Fin 2) (fun _ ↦ Unit) :=
      ⟨concreteStageOnePlan 30, concreteStageTwoPlan⟩
    ¬ IsDemandCiiDeploymentFeasible inst plan0 ∧
      ¬ IsSupplyCiiDeploymentFeasible inst plan0 ∧
      IsSupplyCiiDeploymentFeasible inst planBal ∧
      (∀ v s, shipTotalEmission inst.topo inst.det plan0.stage1 (plan0.stage2 s) v <
        shipTotalEmission inst.topo inst.det planBal.stage1 (planBal.stage2 s) v) ∧
      expectedProfit inst planBal < expectedProfit inst plan0 := by
  intro inst plan0 planBal
  have hNotDem : ¬ IsDemandCiiDeploymentFeasible inst plan0 :=
    concreteFleet_tight_demandCii_infeasible plan0
  have hNotSup : ¬ IsSupplyCiiDeploymentFeasible inst plan0 := by
    intro h
    rw [isSupplyCiiDeploymentFeasible_iff] at h
    have hc := h.2.2 0 0
    simp [isSupplyCiiCompliant_iff, shipTotalEmission_def, shipSupplyAnnualDist_def, inst, plan0,
      concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
      concreteStageOnePlan, concreteStageTwoPlan] at hc
    norm_num at hc
  have hBalStage1 : IsStageOneFeasible inst.topo inst.det planBal.stage1 :=
    concreteStageOne_feasible (49 / 10) 30 (by norm_num) (by norm_num)
  have hBalStage2 : ∀ s : Fin 2, IsStageTwoScenarioFeasible inst.topo inst.det (inst.scen s)
      planBal.stage1 (planBal.stage2 s) :=
    concreteStageTwo_feasible (49 / 10) 30
  have hBalSup : IsSupplyCiiDeploymentFeasible inst planBal := by
    rw [isSupplyCiiDeploymentFeasible_iff]
    refine ⟨hBalStage1, hBalStage2, fun v s ↦ ?_⟩
    fin_cases v <;> fin_cases s <;>
      simp [isSupplyCiiCompliant_iff, shipTotalEmission_def, shipSupplyAnnualDist_def, inst,
        planBal, concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
        concreteStageOnePlan, concreteStageTwoPlan] <;>
      norm_num
  refine ⟨hNotDem, hNotSup, hBalSup, fun v s ↦ ?_, ?_⟩
  · fin_cases v <;> fin_cases s <;>
      simp [shipTotalEmission_def, inst, plan0, planBal, concreteFleetInstance,
        concreteFleetTopology, concreteFleetDetParams, concreteStageOnePlan,
        concreteStageTwoPlan] <;>
      norm_num
  · simp [expectedProfit_def, expectedNetCost_def, stageOneNetCost_def, stageOneCost_def,
      stageOneRevenue_def, stageTwoNetCost_def, stageTwoCost_def, stageTwoRevenue_def, inst,
      plan0, planBal, concreteFleetInstance, concreteFleetTopology, concreteFleetDetParams,
      concreteStageOnePlan, concreteStageTwoPlan, Fin.sum_univ_two]
    norm_num

end ConcreteFleetWitnesses

end Papers.arxiv_2511_14471

end
