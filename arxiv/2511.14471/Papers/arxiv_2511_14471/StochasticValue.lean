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
public import PaperLib.Optimization.StochasticProgramming.Basic

import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Value of Information (EVPI and VSS) for Two-Stage Stochastic Fleet Deployment

Formalization in Lean with standard axioms of the Recourse Problem (`RP`), Wait-and-See (`WS`),
Expected-Value (`EV`), Expectation of the Expected-Value Solution (`EMS`), Expected Value of
Perfect Information (`EVPI`), and Value of the Stochastic Solution (`VSS`) for the two-stage
stochastic tramp fleet deployment model (Section 6.4, and Appendix C.1) of Hanyu Cheng, Liangqi
Cheng, and Xiwen Bai, *Dynamic Carbon
Intensity Indicator (CII) Management in Stochastic Tramp Shipping Market* (`arXiv:2511.14471`).

## Main declarations

- **Two-stage fleet recourse value functionals**: `fleetFirstStageSet`, `IsRecourseCompatible`,
  `fleetRecourseProfit`, `fleetRecourseCost`, `fleetRecourseCost_eq_neg_fleetRecourseProfit`,
  `fleetRecourseProfit_eq_of_isMaxOn`, `fleetExpectedProfit`,
  `fleetExpectedProfit_eq_neg_recourseObjective`, `fleetRPProfit`, `fleetWSProfit`,
  `fleetEVProfit`, `fleetEMSProfit`, `fleetEVPI`, `fleetVSS`.
- **Non-negativity, duality, and equality characterizations (Proposition 2, Appendix C.1)**:
  `fleetRPProfit_eq_neg_recourseOptVal`, `fleetWSProfit_eq_neg_waitAndSeeVal`,
  `fleetEMSProfit_eq_neg_eevVal`, `evpi_fleetRecourseCost_eq`, `vss_fleetRecourseCost_eq`,
  `fleetEVPI_nonneg`, `fleetVSS_nonneg`, `fleetEVPI_nonneg_of_isMaxOn`,
  `fleetVSS_nonneg_of_isMaxOn`, `fleetEVPI_eq_zero_iff`, `fleetVSS_eq_zero_iff`.
- **Concrete fleet value-of-information witnesses**: `voiFleetInstance`,
  `concreteFleet_evpi_and_vss_witness`, `strictVoiFleetInstance`,
  `concreteFleet_strict_evpi_and_vss_witness`.

## Source correspondence

- `\label{sec:ana_scenario}` (Section 6.4, Equations (39)–(40)): `fleetExpectedProfit`,
  `fleetRPProfit`, `fleetWSProfit`, `fleetEVProfit`, `fleetEMSProfit`, `fleetEVPI`, `fleetVSS`.
- `\label{appendix:stochastic}` (Appendix C.1, Proposition 2 and equality conditions):
  `fleetEVPI_nonneg`, `fleetVSS_nonneg`, `fleetEVPI_eq_zero_iff`, `fleetVSS_eq_zero_iff`,
  `fleetRecourseCost_eq_neg_fleetRecourseProfit`, `fleetExpectedProfit_eq_neg_recourseObjective`,
  `fleetRPProfit_eq_neg_recourseOptVal`, `fleetWSProfit_eq_neg_waitAndSeeVal`,
  `fleetEMSProfit_eq_neg_eevVal`, `evpi_fleetRecourseCost_eq`, `vss_fleetRecourseCost_eq`,
  `concreteFleet_evpi_and_vss_witness`, `concreteFleet_strict_evpi_and_vss_witness`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2511_14471

private lemma sSup_image_eq_of_isMaxOn {α : Type*} {A : Set α} {f : α → ℝ} {u : α}
    (hu : u ∈ A) (hmax : IsMaxOn f A u) : sSup (f '' A) = f u :=
  le_antisymm
    (csSup_le ⟨f u, u, hu, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))
    (le_csSup ⟨f u, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩ ⟨u, hu, rfl⟩)

private lemma image_neg_eq {α : Type*} {A : Set α} {f g : α → ℝ} (h : ∀ x, f x = -g x) :
    f '' A = -(g '' A) := by
  ext y
  simp only [Set.mem_image, Set.mem_neg]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [h x, neg_neg]⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, by rw [h x, hy, neg_neg]⟩

section FleetValueOfInformation

variable {V N R K C S : Type*} {E : V → Type*}
  [Fintype V] [Fintype N] [Fintype K] [Fintype S]
  [DecidableEq V] [DecidableEq R] [DecidableEq C] [∀ v, Fintype (E v)]

/-- First-stage feasible set `X` of `StageOneDecision`s satisfying all stage **P-1** operational,
routing, contract, capacity, and spot-market constraints. -/
def fleetFirstStageSet (inst : TwoStageFleetInstance V N R K C S E) :
    Set (StageOneDecision V N R K C E) :=
  { x₁ | IsStageOneFeasible inst.topo inst.det x₁ }

omit [Fintype V] [Fintype N] [Fintype K] [Fintype S] [DecidableEq V] in
theorem fleetFirstStageSet_def (inst : TwoStageFleetInstance V N R K C S E) :
    fleetFirstStageSet inst = { x₁ | IsStageOneFeasible inst.topo inst.det x₁ } := by
  rfl

/-- Compatibility of a second-stage recourse decision `x₂` with first-stage `x₁` under scenario
parameters `sp` and either Supply-based (`useSupplyCii = true`) or Demand-based
(`useSupplyCii = false`) annual CII constraints. -/
def IsRecourseCompatible (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool)
    (x₁ : StageOneDecision V N R K C E) (sp : ScenarioParams V N R K C E)
    (x₂ : StageTwoDecision V N R K C E) : Prop :=
  IsStageTwoScenarioFeasible inst.topo inst.det sp x₁ x₂ ∧
    ∀ v : V, if useSupplyCii then IsSupplyCiiCompliant inst.topo inst.det x₁ x₂ v
      else IsDemandCiiCompliant inst.topo inst.det x₁ x₂ v

omit [Fintype V] [Fintype S] in
theorem isRecourseCompatible_def (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) (x₁ : StageOneDecision V N R K C E)
    (sp : ScenarioParams V N R K C E) (x₂ : StageTwoDecision V N R K C E) :
    IsRecourseCompatible inst useSupplyCii x₁ sp x₂ =
      (IsStageTwoScenarioFeasible inst.topo inst.det sp x₁ x₂ ∧
        ∀ v : V, if useSupplyCii then IsSupplyCiiCompliant inst.topo inst.det x₁ x₂ v
          else IsDemandCiiCompliant inst.topo inst.det x₁ x₂ v) := by
  rfl

omit [Fintype V] [Fintype S] in
theorem isRecourseCompatible_iff (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) (x₁ : StageOneDecision V N R K C E)
    (sp : ScenarioParams V N R K C E) (x₂ : StageTwoDecision V N R K C E) :
    IsRecourseCompatible inst useSupplyCii x₁ sp x₂ ↔
      IsStageTwoScenarioFeasible inst.topo inst.det sp x₁ x₂ ∧
        ∀ v : V, if useSupplyCii then IsSupplyCiiCompliant inst.topo inst.det x₁ x₂ v
          else IsDemandCiiCompliant inst.topo inst.det x₁ x₂ v := by
  exact Iff.rfl

/-- Optimal two-stage total profit `v(x₁, sp)` given first-stage decision `x₁` and scenario
parameters `sp`. -/
noncomputable def fleetRecourseProfit (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) (x₁ : StageOneDecision V N R K C E)
    (sp : ScenarioParams V N R K C E) : ℝ :=
  sSup { p : ℝ | ∃ x₂, IsRecourseCompatible inst useSupplyCii x₁ sp x₂ ∧
    p = -(stageOneNetCost inst.topo inst.det x₁ + stageTwoNetCost inst.topo sp x₂) }

omit [Fintype S] in
theorem fleetRecourseProfit_def (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) (x₁ : StageOneDecision V N R K C E)
    (sp : ScenarioParams V N R K C E) :
    fleetRecourseProfit inst useSupplyCii x₁ sp =
      sSup { p : ℝ | ∃ x₂, IsRecourseCompatible inst useSupplyCii x₁ sp x₂ ∧
        p = -(stageOneNetCost inst.topo inst.det x₁ + stageTwoNetCost inst.topo sp x₂) } := by
  rfl

/-- Optimal two-stage total net cost `f(x₁, sp)` (minimization convention of Birge and Louveaux,
Ch. 4, Proposition 5.a) given first-stage decision `x₁` and scenario parameters `sp`. -/
noncomputable def fleetRecourseCost (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) (x₁ : StageOneDecision V N R K C E)
    (sp : ScenarioParams V N R K C E) : ℝ :=
  sInf { c : ℝ | ∃ x₂, IsRecourseCompatible inst useSupplyCii x₁ sp x₂ ∧
    c = stageOneNetCost inst.topo inst.det x₁ + stageTwoNetCost inst.topo sp x₂ }

omit [Fintype S] in
theorem fleetRecourseCost_def (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) (x₁ : StageOneDecision V N R K C E)
    (sp : ScenarioParams V N R K C E) :
    fleetRecourseCost inst useSupplyCii x₁ sp =
      sInf { c : ℝ | ∃ x₂, IsRecourseCompatible inst useSupplyCii x₁ sp x₂ ∧
        c = stageOneNetCost inst.topo inst.det x₁ + stageTwoNetCost inst.topo sp x₂ } := by
  rfl

omit [Fintype S] in
/-- Exact cost-payoff negation duality `fleetRecourseCost = -fleetRecourseProfit` linking the
profit-maximization statement of Proposition 2 to the
cost-minimization convention of Birge and Louveaux, Ch. 4, Proposition 5.a. -/
theorem fleetRecourseCost_eq_neg_fleetRecourseProfit
    (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool)
    (x₁ : StageOneDecision V N R K C E) (sp : ScenarioParams V N R K C E) :
    fleetRecourseCost inst useSupplyCii x₁ sp = -fleetRecourseProfit inst useSupplyCii x₁ sp := by
  rw [fleetRecourseCost, fleetRecourseProfit]
  have hSet :
      { c : ℝ | ∃ x₂, IsRecourseCompatible inst useSupplyCii x₁ sp x₂ ∧
        c = stageOneNetCost inst.topo inst.det x₁ + stageTwoNetCost inst.topo sp x₂ } =
      -((fun x₂ ↦ -(stageOneNetCost inst.topo inst.det x₁ + stageTwoNetCost inst.topo sp x₂)) ''
        { x₂ | IsRecourseCompatible inst useSupplyCii x₁ sp x₂ }) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_neg, Set.mem_image]
    constructor
    · rintro ⟨x₂, hx₂, rfl⟩
      exact ⟨x₂, hx₂, by ring⟩
    · rintro ⟨x₂, hx₂, hc⟩
      exact ⟨x₂, hx₂, by linarith⟩
  have hSet2 :
      { p : ℝ | ∃ x₂, IsRecourseCompatible inst useSupplyCii x₁ sp x₂ ∧
        p = -(stageOneNetCost inst.topo inst.det x₁ + stageTwoNetCost inst.topo sp x₂) } =
      (fun x₂ ↦ -(stageOneNetCost inst.topo inst.det x₁ + stageTwoNetCost inst.topo sp x₂)) ''
        { x₂ | IsRecourseCompatible inst useSupplyCii x₁ sp x₂ } := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, eq_comm]
  rw [hSet, hSet2, Real.sInf_neg]

omit [Fintype S] in
/-- Evaluation of `fleetRecourseProfit` at an attained second-stage recourse maximizer `x₂`. -/
theorem fleetRecourseProfit_eq_of_isMaxOn (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) (x₁ : StageOneDecision V N R K C E) (sp : ScenarioParams V N R K C E)
    {x₂ : StageTwoDecision V N R K C E}
    (hx₂ : IsRecourseCompatible inst useSupplyCii x₁ sp x₂)
    (hMax : ∀ y₂, IsRecourseCompatible inst useSupplyCii x₁ sp y₂ →
      -(stageOneNetCost inst.topo inst.det x₁ + stageTwoNetCost inst.topo sp y₂) ≤
        -(stageOneNetCost inst.topo inst.det x₁ + stageTwoNetCost inst.topo sp x₂)) :
    fleetRecourseProfit inst useSupplyCii x₁ sp =
      -(stageOneNetCost inst.topo inst.det x₁ + stageTwoNetCost inst.topo sp x₂) := by
  rw [fleetRecourseProfit]
  have hImg :
      { p : ℝ | ∃ y₂, IsRecourseCompatible inst useSupplyCii x₁ sp y₂ ∧
        p = -(stageOneNetCost inst.topo inst.det x₁ + stageTwoNetCost inst.topo sp y₂) } =
      (fun y₂ ↦ -(stageOneNetCost inst.topo inst.det x₁ + stageTwoNetCost inst.topo sp y₂)) ''
        { y₂ | IsRecourseCompatible inst useSupplyCii x₁ sp y₂ } := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, eq_comm]
  rw [hImg]
  exact sSup_image_eq_of_isMaxOn hx₂ (fun y₂ hy₂ ↦ hMax y₂ hy₂)

/-- Expected two-stage recourse profit `∑ s, p_s * v(x₁, ξ_s)` for a first-stage decision `x₁`. -/
noncomputable def fleetExpectedProfit (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) (x₁ : StageOneDecision V N R K C E) : ℝ :=
  ∑ s : S, inst.prob s * fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s)

theorem fleetExpectedProfit_def (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) :
    fleetExpectedProfit inst useSupplyCii =
      fun x₁ ↦ ∑ s : S, inst.prob s * fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s) := by
  rfl

@[simp, grind =]
theorem fleetExpectedProfit_apply (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) (x₁ : StageOneDecision V N R K C E) :
    fleetExpectedProfit inst useSupplyCii x₁ =
      ∑ s : S, inst.prob s * fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s) := by
  rfl

/-- Exact negation duality between `fleetExpectedProfit` and the cost-minimization recourse
objective `Optimization.recourseObjective` on `fleetRecourseCost`. -/
theorem fleetExpectedProfit_eq_neg_recourseObjective
    (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool)
    (x₁ : StageOneDecision V N R K C E) :
    fleetExpectedProfit inst useSupplyCii x₁ =
      -Optimization.recourseObjective inst.prob
        (fun s x₁ ↦ fleetRecourseCost inst useSupplyCii x₁ (inst.scen s)) x₁ := by
  simp only [fleetExpectedProfit_apply, Optimization.recourseObjective_apply,
    fleetRecourseCost_eq_neg_fleetRecourseProfit, mul_neg, Finset.sum_neg_distrib, neg_neg]

/-- Recourse Problem (`RP`, "Considering Uncertainty") optimal expected profit `z^{RP}`
(Section 6.4). -/
noncomputable def fleetRPProfit (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) : ℝ :=
  sSup (fleetExpectedProfit inst useSupplyCii '' fleetFirstStageSet inst)

theorem fleetRPProfit_def (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool) :
    fleetRPProfit inst useSupplyCii =
      sSup (fleetExpectedProfit inst useSupplyCii '' fleetFirstStageSet inst) := by
  rfl

/-- Wait-and-See (`WS`, "Knowing Uncertainty") expected profit `z^{WS}` under perfect foresight
(Section 6.4). -/
noncomputable def fleetWSProfit (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) : ℝ :=
  ∑ s : S, inst.prob s *
    sSup ((fun x₁ ↦ fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s)) ''
      fleetFirstStageSet inst)

theorem fleetWSProfit_def (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool) :
    fleetWSProfit inst useSupplyCii =
      ∑ s : S, inst.prob s *
        sSup ((fun x₁ ↦ fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s)) ''
          fleetFirstStageSet inst) := by
  rfl

/-- Deterministic Expected-Value (`EV`) optimal profit at the mean scenario `meanScenarioParams`
(Appendix C.1). -/
noncomputable def fleetEVProfit (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) : ℝ :=
  sSup ((fun x₁ ↦ fleetRecourseProfit inst useSupplyCii x₁
    (meanScenarioParams inst.prob inst.scen)) '' fleetFirstStageSet inst)

theorem fleetEVProfit_def (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool) :
    fleetEVProfit inst useSupplyCii =
      sSup ((fun x₁ ↦ fleetRecourseProfit inst useSupplyCii x₁
        (meanScenarioParams inst.prob inst.scen)) '' fleetFirstStageSet inst) := by
  rfl

/-- Expectation of the Expected-Value Solution (`EMS`, "Ignoring Uncertainty") `z^{EMS}`
evaluated at a mean-scenario decision `xEV` (Section 6.4). -/
noncomputable def fleetEMSProfit (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) (xEV : StageOneDecision V N R K C E) : ℝ :=
  fleetExpectedProfit inst useSupplyCii xEV

theorem fleetEMSProfit_def (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool)
    (xEV : StageOneDecision V N R K C E) :
    fleetEMSProfit inst useSupplyCii xEV = fleetExpectedProfit inst useSupplyCii xEV := by
  rfl

/-- Expected Value of Perfect Information `EVPI = z^{WS} - z^{RP}` (Equation (39)). -/
noncomputable def fleetEVPI (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) : ℝ :=
  fleetWSProfit inst useSupplyCii - fleetRPProfit inst useSupplyCii

theorem fleetEVPI_def (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool) :
    fleetEVPI inst useSupplyCii =
      fleetWSProfit inst useSupplyCii - fleetRPProfit inst useSupplyCii := by
  rfl

/-- Value of the Stochastic Solution `VSS = z^{RP} - z^{EMS}` relative to `xEV` (Equation (40)). -/
noncomputable def fleetVSS (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) (xEV : StageOneDecision V N R K C E) : ℝ :=
  fleetRPProfit inst useSupplyCii - fleetEMSProfit inst useSupplyCii xEV

theorem fleetVSS_def (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool)
    (xEV : StageOneDecision V N R K C E) :
    fleetVSS inst useSupplyCii xEV =
      fleetRPProfit inst useSupplyCii - fleetEMSProfit inst useSupplyCii xEV := by
  rfl

/-- Birge–Louveaux cost-minimization duality for the Recourse Problem (`RP`): maximizing expected
profit equals the negation of minimizing expected cost `Optimization.recourseOptVal`. -/
theorem fleetRPProfit_eq_neg_recourseOptVal
    (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool) :
    fleetRPProfit inst useSupplyCii =
      -Optimization.recourseOptVal (fleetFirstStageSet inst) inst.prob
        (fun s x₁ ↦ fleetRecourseCost inst useSupplyCii x₁ (inst.scen s)) := by
  rw [fleetRPProfit_def, Optimization.recourseOptVal_def,
    image_neg_eq (fleetExpectedProfit_eq_neg_recourseObjective inst useSupplyCii), Real.sSup_neg]

/-- Birge–Louveaux cost-minimization duality for the Wait-and-See problem (`WS`): maximizing
scenario-wise profit equals the negation of `Optimization.waitAndSeeVal`. -/
theorem fleetWSProfit_eq_neg_waitAndSeeVal
    (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool) :
    fleetWSProfit inst useSupplyCii =
      -Optimization.waitAndSeeVal (fleetFirstStageSet inst) inst.prob
        (fun s x₁ ↦ fleetRecourseCost inst useSupplyCii x₁ (inst.scen s)) := by
  rw [fleetWSProfit_def, Optimization.waitAndSeeVal_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hImg :
      (fun x₁ ↦ fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s)) ''
          fleetFirstStageSet inst =
        -((fun x₁ ↦ fleetRecourseCost inst useSupplyCii x₁ (inst.scen s)) ''
          fleetFirstStageSet inst) :=
    image_neg_eq fun x₁ ↦ by
      rw [fleetRecourseCost_eq_neg_fleetRecourseProfit, neg_neg]
  rw [hImg, Real.sSup_neg]
  ring

/-- Birge–Louveaux cost-minimization duality for `EMS` (`EEV`): expected recourse profit at `xEV`
equals the negation of `Optimization.eevVal` on `fleetRecourseCost`. -/
theorem fleetEMSProfit_eq_neg_eevVal
    (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool)
    (xEV : StageOneDecision V N R K C E) :
    fleetEMSProfit inst useSupplyCii xEV =
      -Optimization.eevVal inst.prob inst.scen
        (fun sp x₁ ↦ fleetRecourseCost inst useSupplyCii x₁ sp) xEV := by
  rw [fleetEMSProfit_def, Optimization.eevVal_def]
  exact fleetExpectedProfit_eq_neg_recourseObjective inst useSupplyCii xEV

/-- Birge–Louveaux cost-minimization duality for `EVPI`: finite-scenario minimization `EVPI`
under `fleetRecourseCost` equals maximization `fleetEVPI` under `fleetRecourseProfit`. -/
theorem evpi_fleetRecourseCost_eq
    (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool) :
    Optimization.evpi (fleetFirstStageSet inst) inst.prob
        (fun s x₁ ↦ fleetRecourseCost inst useSupplyCii x₁ (inst.scen s)) =
      fleetEVPI inst useSupplyCii := by
  rw [Optimization.evpi_def, fleetEVPI_def, fleetRPProfit_eq_neg_recourseOptVal,
    fleetWSProfit_eq_neg_waitAndSeeVal]
  ring

/-- Birge–Louveaux cost-minimization duality for `VSS`: finite-scenario minimization `VSS`
under `fleetRecourseCost` relative to `xEV` equals maximization `fleetVSS`. -/
theorem vss_fleetRecourseCost_eq
    (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool)
    (xEV : StageOneDecision V N R K C E) :
    Optimization.vss (fleetFirstStageSet inst) inst.prob inst.scen
        (fun sp x₁ ↦ fleetRecourseCost inst useSupplyCii x₁ sp) xEV =
      fleetVSS inst useSupplyCii xEV := by
  rw [Optimization.vss_def, fleetVSS_def, fleetRPProfit_eq_neg_recourseOptVal,
    fleetEMSProfit_eq_neg_eevVal]
  ring

/-- Proposition 2(1): under nonnegative scenario probabilities
(`0 ≤ inst.prob s`), a nonempty first-stage feasible set, and scenario-wise upper bounded recourse
profits on positive-probability scenarios, `0 ≤ fleetEVPI inst useSupplyCii`. -/
theorem fleetEVPI_nonneg (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool)
    (hProb : ∀ s : S, 0 ≤ inst.prob s)
    (hNonempty : (fleetFirstStageSet inst).Nonempty)
    (hBdd : ∀ s : S, 0 < inst.prob s →
      BddAbove ((fun x₁ ↦ fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s)) ''
        fleetFirstStageSet inst)) :
    0 ≤ fleetEVPI inst useSupplyCii := by
  classical
  rw [← evpi_fleetRecourseCost_eq]
  let q : S → StageOneDecision V N R K C E → ℝ :=
    fun s x₁ ↦ fleetRecourseCost inst useSupplyCii x₁ (inst.scen s)
  let q' : S → StageOneDecision V N R K C E → ℝ :=
    fun s x₁ ↦ if inst.prob s = 0 then 0 else q s x₁
  have hObj : Optimization.recourseObjective inst.prob q =
      Optimization.recourseObjective inst.prob q' := by
    ext x₁
    simp only [Optimization.recourseObjective_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : inst.prob s = 0
    · simp [hs]
    · simp [q', hs]
  have hWS : Optimization.waitAndSeeVal (fleetFirstStageSet inst) inst.prob q =
      Optimization.waitAndSeeVal (fleetFirstStageSet inst) inst.prob q' := by
    simp only [Optimization.waitAndSeeVal_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : inst.prob s = 0
    · simp [hs]
    · have hEq : q' s = q s := by
        ext x₁
        simp [q', hs]
      rw [hEq]
  have hEvpi : Optimization.evpi (fleetFirstStageSet inst) inst.prob q =
      Optimization.evpi (fleetFirstStageSet inst) inst.prob q' := by
    simp only [Optimization.evpi_apply, Optimization.recourseOptVal_apply, hObj, hWS]
  rw [hEvpi]
  refine Optimization.evpi_nonneg hNonempty hProb fun s ↦ ?_
  by_cases hs : inst.prob s = 0
  · refine ⟨0, ?_⟩
    rintro _ ⟨x₁, _, rfl⟩
    simp [q', hs]
  · have hPos : 0 < inst.prob s := lt_of_le_of_ne (hProb s) (Ne.symm hs)
    have hEq : q' s '' fleetFirstStageSet inst =
        -((fun x₁ ↦ fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s)) ''
          fleetFirstStageSet inst) :=
      image_neg_eq fun x₁ ↦ by
        simp only [q', q, hs, ↓reduceIte, fleetRecourseCost_eq_neg_fleetRecourseProfit]
    rw [hEq]
    exact (hBdd s hPos).neg

/-- Attained-optimizer form of Proposition 2(1): if `xRP` is feasible in stage **P-1** and
maximizes expected recourse profit, then `0 ≤ fleetEVPI inst useSupplyCii`. -/
theorem fleetEVPI_nonneg_of_isMaxOn (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) {xRP : StageOneDecision V N R K C E}
    (hProb : ∀ s : S, 0 ≤ inst.prob s)
    (hxRP : xRP ∈ fleetFirstStageSet inst)
    (hRP : IsMaxOn (fleetExpectedProfit inst useSupplyCii) (fleetFirstStageSet inst) xRP)
    (hBdd : ∀ s : S, 0 < inst.prob s →
      BddAbove ((fun x₁ ↦ fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s)) ''
        fleetFirstStageSet inst)) :
    0 ≤ fleetEVPI inst useSupplyCii := by
  rw [fleetEVPI_def, fleetRPProfit_def, sSup_image_eq_of_isMaxOn hxRP hRP,
    fleetWSProfit_def, fleetExpectedProfit_apply, sub_nonneg]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hs : inst.prob s = 0
  · simp [hs]
  · have hPos : 0 < inst.prob s := lt_of_le_of_ne (hProb s) (Ne.symm hs)
    exact mul_le_mul_of_nonneg_left (le_csSup (hBdd s hPos) ⟨xRP, hxRP, rfl⟩) (hProb s)

/-- Proposition 2(2): for any first-stage feasible expected-value
decision `xEV ∈ fleetFirstStageSet inst` when the expected-profit image is bounded above,
`0 ≤ fleetVSS inst useSupplyCii xEV`. -/
theorem fleetVSS_nonneg (inst : TwoStageFleetInstance V N R K C S E) (useSupplyCii : Bool)
    {xEV : StageOneDecision V N R K C E}
    (hxEV : xEV ∈ fleetFirstStageSet inst)
    (hBdd : BddAbove (fleetExpectedProfit inst useSupplyCii '' fleetFirstStageSet inst)) :
    0 ≤ fleetVSS inst useSupplyCii xEV := by
  rw [← vss_fleetRecourseCost_eq]
  refine Optimization.vss_nonneg hxEV ?_
  have hImg :
      Optimization.recourseObjective inst.prob
          (fun s x₁ ↦ fleetRecourseCost inst useSupplyCii x₁ (inst.scen s)) ''
          fleetFirstStageSet inst =
        -(fleetExpectedProfit inst useSupplyCii '' fleetFirstStageSet inst) :=
    image_neg_eq fun x₁ ↦ by
      rw [fleetExpectedProfit_eq_neg_recourseObjective, neg_neg]
  rw [hImg]
  exact hBdd.neg

/-- Attained-optimizer form of Proposition 2(2): if `xRP` maximizes expected recourse profit over
`fleetFirstStageSet inst`, then `0 ≤ fleetVSS inst useSupplyCii xEV` for every feasible `xEV`. -/
theorem fleetVSS_nonneg_of_isMaxOn (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) {xRP xEV : StageOneDecision V N R K C E}
    (hxEV : xEV ∈ fleetFirstStageSet inst)
    (hRP : IsMaxOn (fleetExpectedProfit inst useSupplyCii) (fleetFirstStageSet inst) xRP) :
    0 ≤ fleetVSS inst useSupplyCii xEV := by
  refine fleetVSS_nonneg inst useSupplyCii hxEV ⟨fleetExpectedProfit inst useSupplyCii xRP, ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩
  exact hRP hx₁

/-- Zero-EVPI characterization (`\label{appendix:stochastic}`, lines 1152–1154): at an attained
`RP` maximizer `xRP`, `fleetEVPI = 0` if and only if `xRP` maximizes two-stage recourse profit in
every scenario `s` with positive probability `0 < inst.prob s`. -/
theorem fleetEVPI_eq_zero_iff (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) {xRP : StageOneDecision V N R K C E}
    (hProb : ∀ s : S, 0 ≤ inst.prob s)
    (hxRP : xRP ∈ fleetFirstStageSet inst)
    (hRP : IsMaxOn (fleetExpectedProfit inst useSupplyCii) (fleetFirstStageSet inst) xRP)
    (hBdd : ∀ s : S, 0 < inst.prob s →
      BddAbove ((fun x₁ ↦ fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s)) ''
        fleetFirstStageSet inst)) :
    fleetEVPI inst useSupplyCii = 0 ↔
      ∀ s : S, 0 < inst.prob s →
        IsMaxOn (fun x₁ ↦ fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s))
          (fleetFirstStageSet inst) xRP := by
  have hRewrite :
      fleetEVPI inst useSupplyCii =
        ∑ s : S, inst.prob s *
          (sSup ((fun x₁ ↦ fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s)) ''
              fleetFirstStageSet inst) -
            fleetRecourseProfit inst useSupplyCii xRP (inst.scen s)) := by
    rw [fleetEVPI_def, fleetRPProfit_def, sSup_image_eq_of_isMaxOn hxRP hRP,
      fleetWSProfit_def, fleetExpectedProfit_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  have hNonneg : ∀ s ∈ (Finset.univ : Finset S),
      0 ≤ inst.prob s *
        (sSup ((fun x₁ ↦ fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s)) ''
            fleetFirstStageSet inst) -
          fleetRecourseProfit inst useSupplyCii xRP (inst.scen s)) := by
    intro s _
    by_cases hs : inst.prob s = 0
    · simp [hs]
    · have hPos : 0 < inst.prob s := lt_of_le_of_ne (hProb s) (Ne.symm hs)
      exact mul_nonneg (hProb s) (sub_nonneg.mpr (le_csSup (hBdd s hPos) ⟨xRP, hxRP, rfl⟩))
  rw [hRewrite, Finset.sum_eq_zero_iff_of_nonneg hNonneg]
  constructor
  · intro hZero s hPos
    have hs0 := hZero s (Finset.mem_univ s)
    rcases mul_eq_zero.mp hs0 with hp0 | hDiff
    · exact absurd hp0 (ne_of_gt hPos)
    · have hEq :
          sSup ((fun x₁ ↦ fleetRecourseProfit inst useSupplyCii x₁ (inst.scen s)) ''
              fleetFirstStageSet inst) =
            fleetRecourseProfit inst useSupplyCii xRP (inst.scen s) :=
        sub_eq_zero.mp hDiff
      intro x₁ hx₁
      exact (le_csSup (hBdd s hPos) ⟨x₁, hx₁, rfl⟩).trans_eq hEq
  · intro hMax s _
    by_cases hs : inst.prob s = 0
    · simp [hs]
    · have hPos : 0 < inst.prob s := lt_of_le_of_ne (hProb s) (Ne.symm hs)
      rw [sSup_image_eq_of_isMaxOn hxRP (hMax s hPos), sub_self, mul_zero]

/-- Zero-VSS characterization (`\label{appendix:stochastic}`, lines 1155–1157): at an attained
`RP` maximizer `xRP`, `fleetVSS inst useSupplyCii xEV = 0` for `xEV ∈ fleetFirstStageSet inst`
if and only if `xEV` already maximizes expected recourse profit over `fleetFirstStageSet inst`. -/
theorem fleetVSS_eq_zero_iff (inst : TwoStageFleetInstance V N R K C S E)
    (useSupplyCii : Bool) {xRP xEV : StageOneDecision V N R K C E}
    (hxEV : xEV ∈ fleetFirstStageSet inst)
    (hRP : IsMaxOn (fleetExpectedProfit inst useSupplyCii) (fleetFirstStageSet inst) xRP) :
    fleetVSS inst useSupplyCii xEV = 0 ↔
      IsMaxOn (fleetExpectedProfit inst useSupplyCii) (fleetFirstStageSet inst) xEV := by
  have hBdd : BddAbove (fleetExpectedProfit inst useSupplyCii '' fleetFirstStageSet inst) := by
    refine ⟨fleetExpectedProfit inst useSupplyCii xRP, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩
    exact hRP hx₁
  rw [fleetVSS_def, fleetRPProfit_def, fleetEMSProfit_def, sub_eq_zero]
  constructor
  · intro hEq x₁ hx₁
    exact (le_csSup hBdd ⟨x₁, hx₁, rfl⟩).trans_eq hEq
  · intro hMax
    exact sSup_image_eq_of_isMaxOn hxEV hMax

end FleetValueOfInformation

/-! ### Concrete Two-Stage Fleet Witness for Value of Information -/

section ConcreteVoiWitness

/-- Single-vessel, single-lane, single-route, two-scenario fleet instance illustrating
recourse feasibility and value-of-information bounds across scenarios. -/
def voiTopology : FleetTopology Unit Unit Unit Unit Unit where
  shipRoutes _ := {()}
  laneShipRoutes _ _ := {()}
  laneContracts _ := {()}
  laneShips _ := {()}
  capContracts _ := {()}
  contractCaps _ := {()}
  laneShipRoutes_subset _ _ := Finset.Subset.refl _
  cap_contract_compat _ _ := Iff.rfl

/-- Deterministic parameters for the value-of-information fleet witness. -/
def voiDetParams : FleetDetParams Unit Unit Unit Unit Unit (fun _ ↦ Unit) where
  availDays1 _ := 120
  availDays2 _ := 120
  capacity _ _ := 20000
  roundTripDays _ _ _ := 40
  transferDays _ _ _ _ := 0
  freqReq1 _ := 1
  freqReq2 _ := 1
  contractDemand1 _ := 10000
  spotAvail1 _ _ := 10000
  roundTripCost1 _ _ _ := 100000
  transferCost1 _ _ _ _ := 0
  ballastCostPerDay1 _ := 1000
  portCostPerDay1 _ := 1000
  spotUnitRev1 _ _ := 60
  portEmissionPerDay _ := 0
  roundTripEmission _ _ _ := 1000000
  transferEmission _ _ _ _ := 0
  ballastEmissionPerDay _ := 10000
  initEmission _ := 0
  initWorkIntensity _ := 100000
  laneDist _ := 1
  ballastDistPerDay _ := 100
  routeDist _ := 1000
  transferDist _ _ := 0
  initRoute _ _ := 1
  ciiThreshold _ := 1
  bigM := 10

/-- Two equally weighted scenarios (`Fin 2`) with distinct spot revenues (`100` vs `20`) and
stage-two fuel costs (`400,000` vs `100,000`). -/
def voiScenParams (s : Fin 2) : ScenarioParams Unit Unit Unit Unit Unit (fun _ ↦ Unit) where
  contractDemand2 _ := 10000
  spotAvail2 _ _ := 5000
  roundTripCost2 _ _ _ := if s = 0 then 400000 else 100000
  transferCost2 _ _ _ _ := 0
  ballastCostPerDay2 _ := 1000
  portCostPerDay2 _ := 1000
  spotUnitRev2 _ _ := if s = 0 then 100 else 20

/-- Concrete two-stage fleet instance for value-of-information verification. -/
noncomputable def voiFleetInstance :
    TwoStageFleetInstance Unit Unit Unit Unit Unit (Fin 2) (fun _ ↦ Unit) where
  topo := voiTopology
  det := voiDetParams
  prob _ := 1 / 2
  scen := voiScenParams

/-- Parameterized stage-one decision choosing spot cargo `q ∈ [0, 10000]` in **P-1**. -/
def voiStageOne (q : ℝ) : StageOneDecision Unit Unit Unit Unit Unit (fun _ ↦ Unit) where
  trips1 _ _ _ := 1
  routePlan1 _ :=
    { ySel := fun _ ↦ 1
      yInit := fun _ _ _ ↦ 1
      yTrans := fun _ _ _ ↦ 0
      yTerm := fun _ ↦ 1 }
  contractCargo1 _ _ _ _ := 10000
  spotCargo1 _ _ _ := q
  portDays1 _ := 80
  ballastDays1 _ := 0

/-- Parameterized stage-two recourse decision choosing spot cargo `q₂ ∈ [0, 5000]` in **P-2**. -/
def voiStageTwo (q₂ : ℝ) : StageTwoDecision Unit Unit Unit Unit Unit (fun _ ↦ Unit) where
  trips2 _ _ _ := 1
  initRoute2 _ _ := 1
  routePlan2 _ :=
    { ySel := fun _ ↦ 1
      yInit := fun _ _ _ ↦ 1
      yTrans := fun _ _ _ ↦ 0
      yTerm := fun _ ↦ 1 }
  contractCargo2 _ _ _ _ := 10000
  spotCargo2 _ _ _ := q₂
  portDays2 _ := 80
  ballastDays2 _ := 0

/-- Joint feasibility and recourse compatibility witness on `voiFleetInstance` certifying that
both conservative (`q = 0`) and aggressive (`q = 10000`) stage-one spot allocations admit
scenario-wise Supply-based CII compliant recourse policies. -/
theorem concreteFleet_evpi_and_vss_witness :
    let inst := voiFleetInstance
    let xLow := voiStageOne 0
    let xHigh := voiStageOne 10000
    xLow ∈ fleetFirstStageSet inst ∧
      xHigh ∈ fleetFirstStageSet inst ∧
      (∀ s : Fin 2, IsRecourseCompatible inst true xLow (inst.scen s) (voiStageTwo 5000)) ∧
      (∀ s : Fin 2, IsRecourseCompatible inst true xHigh (inst.scen s) (voiStageTwo 5000)) := by
  intro inst xLow xHigh
  have hStage1 : ∀ q : ℝ, 0 ≤ q → q ≤ 10000 →
      voiStageOne q ∈ fleetFirstStageSet inst := by
    intro q hq0 hq1
    rw [fleetFirstStageSet_def, Set.mem_ofPred_eq, isStageOneFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _; simp [inst, voiFleetInstance, voiDetParams, voiStageOne]
    · intro _
      rw [isStageRouteFlowOn_iff, isStageTwoRouteFlowOn_iff]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp [inst, voiFleetInstance, voiTopology, voiDetParams, voiStageOne,
          Optimization.isBinary_iff, initMatrix_def, transMatrix_def, routeDegreeOn_def]
      norm_num
    · intro _; simp [shipServiceDays1_def, inst, voiFleetInstance, voiTopology, voiDetParams,
        voiStageOne]; norm_num
    · intro _ _ _; simp [inst, voiFleetInstance, voiTopology, voiDetParams, voiStageOne]
    · intro _ _ _; simp [inst, voiFleetInstance, voiTopology, voiDetParams, voiStageOne]
    · intro _ _ _ _; simp [inst, voiFleetInstance, voiTopology, voiDetParams, voiStageOne]
      linarith
    · intro _ _; simp only [inst, voiFleetInstance, voiTopology, voiDetParams, voiStageOne,
        Finset.sum_singleton]; exact hq1
    · intro _ _ _ _ _; simp [inst, voiFleetInstance, voiStageOne]
    · intro _ _ _ _; simp only [voiStageOne]; exact hq0
    · intro _; simp [voiStageOne]
  have hRec : ∀ (q : ℝ) (s : Fin 2),
      IsRecourseCompatible inst true (voiStageOne q) (inst.scen s) (voiStageTwo 5000) := by
    intro q s
    rw [isRecourseCompatible_iff, isStageTwoScenarioFeasible_iff]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro _ _ _; simp [inst, voiFleetInstance, voiDetParams, voiStageTwo]
    · intro _ _ _; simp [Optimization.isBinary_iff, voiStageTwo]
    · intro _ _ _; simp [routeDegreeOn_def, inst, voiFleetInstance, voiTopology, voiStageOne,
        voiStageTwo, initMatrix_def, transMatrix_def]; norm_num
    · intro _ _ _; simp [routeDegreeOn_def, inst, voiFleetInstance, voiTopology, voiStageOne,
        voiStageTwo, initMatrix_def, transMatrix_def]
    · intro _; simp [inst, voiFleetInstance, voiTopology, voiStageTwo]
    · intro _
      rw [isStageTwoRouteFlowOn_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [inst, voiFleetInstance, voiTopology, voiStageTwo, Optimization.isBinary_iff,
          initMatrix_def, transMatrix_def]
    · intro _; simp [shipServiceDays2_def, inst, voiFleetInstance, voiTopology, voiDetParams,
        voiStageTwo]; norm_num
    · intro _ _ _; simp [inst, voiFleetInstance, voiTopology, voiDetParams, voiStageTwo]
    · intro _ _ _; simp [inst, voiFleetInstance, voiTopology, voiScenParams, voiStageTwo]
    · intro _ _ _ _; simp [inst, voiFleetInstance, voiTopology, voiDetParams, voiStageTwo]
      norm_num
    · intro _ _; simp [inst, voiFleetInstance, voiTopology, voiScenParams, voiStageTwo]
    · intro _ _ _ _ _; simp [inst, voiFleetInstance, voiStageTwo]
    · intro _ _ _ _; simp [voiStageTwo]
    · intro _; simp [voiStageTwo]
    · intro _; fin_cases s <;>
        simp [isSupplyCiiCompliant_iff, shipTotalEmission_def, shipSupplyAnnualDist_def, inst,
          voiFleetInstance, voiTopology, voiDetParams, voiStageOne, voiStageTwo] <;> norm_num
  exact ⟨hStage1 0 (by norm_num) (by norm_num), hStage1 10000 (by norm_num) (by norm_num),
    hRec 0, hRec 10000⟩

end ConcreteVoiWitness

/-! ### Concrete Complete-Recourse Fleet Witness with Strictly Positive EVPI and VSS -/

section StrictVoiWitness

/-- Deterministic parameters for the strict value-of-information witness: stage **P-1** allows
`1` round trip (`60` available days, `40` days/trip, minimum frequency `1`), while stage
**P-2** allows `1` or `2` round trips (`100` available days, `40` days/trip, minimum
frequency `1`) under Supply-based CII (`ciiThreshold = 15`). -/
def strictVoiDetParams : FleetDetParams Unit Unit Unit Unit Unit (fun _ ↦ Unit) where
  availDays1 _ := 60
  availDays2 _ := 100
  capacity _ _ := 100
  roundTripDays _ _ _ := 40
  transferDays _ _ _ _ := 0
  freqReq1 _ := 1
  freqReq2 _ := 1
  contractDemand1 _ := 100
  spotAvail1 _ _ := 0
  roundTripCost1 _ _ _ := 0
  transferCost1 _ _ _ _ := 0
  ballastCostPerDay1 _ := 100000
  portCostPerDay1 _ := 0
  spotUnitRev1 _ _ := 0
  portEmissionPerDay _ := 0
  roundTripEmission _ _ _ := 20000
  transferEmission _ _ _ _ := 0
  ballastEmissionPerDay _ := 5000
  initEmission _ := 0
  initWorkIntensity _ := 0
  laneDist _ := 1
  ballastDistPerDay _ := 10
  routeDist _ := 10
  transferDist _ _ := 0
  initRoute _ := 1
  ciiThreshold _ := 15
  bigM := 10

/-- Two equally weighted scenarios (`Fin 2`) with complete recourse: low stage-two spot
market (`spotAvail2 = 0`, `spotUnitRev2 = 0` in `s = 0`) vs. high stage-two spot market
(`spotAvail2 = 100`, `spotUnitRev2 = 1,800` in `s = 1`, where a second trip requires extra
ballast sailing unless `b₁ ≥ 3 / 2` in **P-1**). -/
def strictVoiScenParams (s : Fin 2) : ScenarioParams Unit Unit Unit Unit Unit (fun _ ↦ Unit) where
  contractDemand2 _ := 100
  spotAvail2 _ _ := if s = 0 then 0 else 100
  roundTripCost2 _ _ _ := 0
  transferCost2 _ _ _ _ := 0
  ballastCostPerDay2 _ := 220000
  portCostPerDay2 _ := 0
  spotUnitRev2 _ _ := if s = 0 then 0 else 1800

/-- Complete-recourse two-stage stochastic fleet instance exhibiting strictly positive `EVPI`
(`25,000`) and strictly positive `VSS` (`5,000`) under Supply-based CII
(`useSupplyCii = true`). -/
noncomputable def strictVoiFleetInstance :
    TwoStageFleetInstance Unit Unit Unit Unit Unit (Fin 2) (fun _ ↦ Unit) where
  topo := voiTopology
  det := strictVoiDetParams
  prob _ := 1 / 2
  scen := strictVoiScenParams

/-- Stage-one decision performing `1` round trip with `b₁` idle ballast days and `20 - b₁`
idle port days (`b₁ = 3 / 2` for the `RP` solution; `b₁ = 1` for the `EV` solution). -/
def strictVoiStageOne (b₁ : ℝ) : StageOneDecision Unit Unit Unit Unit Unit (fun _ ↦ Unit) where
  trips1 _ _ _ := 1
  routePlan1 _ :=
    { ySel := fun _ ↦ 1
      yInit := fun _ _ _ ↦ 1
      yTrans := fun _ _ _ ↦ 0
      yTerm := fun _ ↦ 1 }
  contractCargo1 _ _ _ _ := 100
  spotCargo1 _ _ _ := 0
  portDays1 _ := 20 - b₁
  ballastDays1 _ := b₁

/-- Stage-two recourse decision performing `k₂` round trips with spot cargo `q₂`, `b₂` idle
ballast days, and `100 - 40 * k₂ - b₂` idle port days. -/
def strictVoiStageTwo (k₂ : ℕ) (q₂ b₂ : ℝ) :
    StageTwoDecision Unit Unit Unit Unit Unit (fun _ ↦ Unit) where
  trips2 _ _ _ := k₂
  initRoute2 _ _ := 1
  routePlan2 _ :=
    { ySel := fun _ ↦ 1
      yInit := fun _ _ _ ↦ 1
      yTrans := fun _ _ _ ↦ 0
      yTerm := fun _ ↦ 1 }
  contractCargo2 _ _ _ _ := 100
  spotCargo2 _ _ _ := q₂
  portDays2 _ := 100 - 40 * (k₂ : ℝ) - b₂
  ballastDays2 _ := b₂

private lemma strictVoi_stageOne_props
    {x₁ : StageOneDecision Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hx₁ : x₁ ∈ fleetFirstStageSet strictVoiFleetInstance) :
    x₁.trips1 () () () = 1 ∧
      routeDegreeOn (strictVoiFleetInstance.topo.shipRoutes ()) (x₁.routePlan1 ()) () = 1 ∧
      x₁.contractCargo1 () () () () = 100 ∧
      x₁.spotCargo1 () () () = 0 ∧
      0 ≤ x₁.portDays1 () ∧
      0 ≤ x₁.ballastDays1 () ∧
      x₁.ballastDays1 () + x₁.portDays1 () = 20 := by
  rw [fleetFirstStageSet_def, Set.mem_ofPred_eq, isStageOneFeasible_iff] at hx₁
  rcases hx₁ with ⟨_, hFlow, hDays, hFreq, hDem, _, hSpot, _, hSpotNonneg, hSlack⟩
  have hFlow' := hFlow ()
  rw [isStageRouteFlowOn_iff, isStageTwoRouteFlowOn_iff] at hFlow'
  have hyInit := hFlow'.1.2.2.2.2.1 () (Finset.mem_singleton_self _)
  simp only [strictVoiFleetInstance, voiTopology, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton] at hyInit
  change (x₁.routePlan1 ()).yInit () () PUnit.unit = 1 at hyInit
  have hdeg :
      routeDegreeOn (strictVoiFleetInstance.topo.shipRoutes ()) (x₁.routePlan1 ()) () = 1 := by
    simp only [routeDegreeOn_def, initMatrix_def, strictVoiFleetInstance, voiTopology,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Finset.erase_singleton,
      Finset.sum_empty, add_zero, hyInit]
  have hd := hDays ()
  simp only [shipServiceDays1_def, strictVoiFleetInstance, voiTopology, strictVoiDetParams,
    Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Finset.erase_singleton,
    Finset.sum_empty] at hd
  have hf := hFreq () () (Finset.mem_singleton_self _)
  simp only [strictVoiFleetInstance, voiTopology, strictVoiDetParams, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton] at hf
  have hdem := hDem () () (Finset.mem_singleton_self _)
  simp only [strictVoiFleetInstance, voiTopology, strictVoiDetParams,
    Finset.sum_singleton] at hdem
  have hsp := hSpot () ()
  simp only [strictVoiFleetInstance, voiTopology, strictVoiDetParams,
    Finset.sum_singleton] at hsp
  have hsp0 := hSpotNonneg () () (Finset.mem_singleton_self _) ()
  obtain ⟨hp0, hb0⟩ := hSlack ()
  have hk_ge : 1 ≤ x₁.trips1 () () () := by exact_mod_cast hf
  have hk_lt : (x₁.trips1 () () () : ℝ) < 2 := by linarith
  have hk_lt_nat : x₁.trips1 () () () < 2 := by exact_mod_cast hk_lt
  have hk_eq : x₁.trips1 () () () = 1 := by omega
  have hbal : x₁.ballastDays1 () + x₁.portDays1 () = 20 := by
    rw [hk_eq] at hd
    push_cast at hd
    linarith
  exact ⟨hk_eq, hdeg, hdem, le_antisymm hsp hsp0, hp0, hb0, hbal⟩

private lemma strictVoi_stageOne_mem {b₁ : ℝ} (hb0 : 0 ≤ b₁) (hb20 : b₁ ≤ 20) :
    strictVoiStageOne b₁ ∈ fleetFirstStageSet strictVoiFleetInstance := by
  rw [fleetFirstStageSet_def, Set.mem_ofPred_eq, isStageOneFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _; simp [strictVoiFleetInstance, strictVoiDetParams, strictVoiStageOne]
  · intro _
    rw [isStageRouteFlowOn_iff, isStageTwoRouteFlowOn_iff]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [strictVoiFleetInstance, voiTopology, strictVoiDetParams, strictVoiStageOne,
        Optimization.isBinary_iff, initMatrix_def, transMatrix_def, routeDegreeOn_def]
    norm_num
  · intro _; simp [shipServiceDays1_def, strictVoiFleetInstance, voiTopology, strictVoiDetParams,
      strictVoiStageOne]; norm_num
  · intro _ _ _; simp [strictVoiFleetInstance, voiTopology, strictVoiDetParams, strictVoiStageOne]
  · intro _ _ _; simp [strictVoiFleetInstance, voiTopology, strictVoiDetParams, strictVoiStageOne]
  · intro _ _ _ _; simp [strictVoiFleetInstance, voiTopology, strictVoiDetParams, strictVoiStageOne]
  · intro _ _; simp [strictVoiFleetInstance, voiTopology, strictVoiDetParams, strictVoiStageOne]
  · intro _ _ _ _ _; simp [strictVoiStageOne]
  · intro _ _ _ _; simp [strictVoiStageOne]
  · intro _; simp only [strictVoiStageOne]; exact ⟨by linarith, hb0⟩

private lemma strictVoi_recourse_compat
    {x₁ : StageOneDecision Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hx₁ : x₁ ∈ fleetFirstStageSet strictVoiFleetInstance)
    {k₂ : ℕ} {q₂ b₂ : ℝ} (hk2_ge : 1 ≤ k₂)
    {sp : ScenarioParams Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hdem : sp.contractDemand2 () = 100)
    (hq0 : 0 ≤ q₂) (hq_cap : 100 + q₂ ≤ 100 * (k₂ : ℝ)) (hq_spot : q₂ ≤ sp.spotAvail2 () ())
    (hb0 : 0 ≤ b₂) (hp0 : 40 * (k₂ : ℝ) + b₂ ≤ 100)
    (hcii : 1 + (k₂ : ℝ) ≤ 2 * (x₁.ballastDays1 () + b₂)) :
    IsRecourseCompatible strictVoiFleetInstance true x₁ sp (strictVoiStageTwo k₂ q₂ b₂) := by
  obtain ⟨hk1, hdeg1, _, _, _, _, _⟩ := strictVoi_stageOne_props hx₁
  rw [isRecourseCompatible_iff, isStageTwoScenarioFeasible_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro _ _ _
    simp only [strictVoiFleetInstance, voiTopology, strictVoiDetParams, strictVoiStageTwo,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, mul_one]
    linarith
  · intro _ _ _; simp [Optimization.isBinary_iff, strictVoiStageTwo]
  · intro _ _ _
    simp only [strictVoiFleetInstance, strictVoiStageTwo] at hdeg1 ⊢
    rw [hdeg1]
    norm_num
  · intro _ _ _
    simp only [strictVoiFleetInstance, strictVoiStageTwo] at hdeg1 ⊢
    rw [hdeg1]
  · intro _; simp [strictVoiFleetInstance, voiTopology, strictVoiStageTwo]
  · intro _
    rw [isStageTwoRouteFlowOn_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [strictVoiFleetInstance, voiTopology, strictVoiStageTwo, Optimization.isBinary_iff,
        initMatrix_def, transMatrix_def]
  · intro _
    simp only [shipServiceDays2_def, strictVoiFleetInstance, voiTopology, strictVoiDetParams,
      strictVoiStageTwo, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Finset.erase_singleton, Finset.sum_empty, zero_mul, add_zero]
    ring
  · intro _ _ _
    simp only [strictVoiFleetInstance, voiTopology, strictVoiDetParams, strictVoiStageTwo,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    exact_mod_cast hk2_ge
  · intro _ _ _
    simp only [strictVoiFleetInstance, voiTopology, strictVoiStageTwo, Finset.sum_singleton]
    exact hdem.symm
  · intro _ _ _ _
    simp only [strictVoiFleetInstance, voiTopology, strictVoiDetParams, strictVoiStageTwo,
      Finset.inter_self, Finset.sum_singleton, Finset.univ_unique, PUnit.default_eq_unit]
    exact hq_cap
  · intro _ _
    simp only [strictVoiFleetInstance, voiTopology, strictVoiStageTwo, Finset.sum_singleton]
    exact hq_spot
  · intro _ _ _ _ _ _; simp [strictVoiStageTwo]
  · intro _ _ _ _; simp only [strictVoiStageTwo]; exact hq0
  · intro _; simp only [strictVoiStageTwo]; exact ⟨by linarith, hb0⟩
  · intro _
    simp only [↓reduceIte, isSupplyCiiCompliant_iff, shipTotalEmission_def,
      shipSupplyAnnualDist_def, strictVoiFleetInstance, voiTopology, strictVoiDetParams,
      strictVoiStageTwo, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Finset.erase_singleton, Finset.sum_empty, hk1]
    push_cast
    linarith

private lemma strictVoi_complete_recourse
    {x₁ : StageOneDecision Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hx₁ : x₁ ∈ fleetFirstStageSet strictVoiFleetInstance)
    {sp : ScenarioParams Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hdem : sp.contractDemand2 () = 100)
    (hspot : 0 ≤ sp.spotAvail2 () ()) :
    IsRecourseCompatible strictVoiFleetInstance true x₁ sp (strictVoiStageTwo 1 0 1) := by
  have hb0 := (strictVoi_stageOne_props hx₁).2.2.2.2.2.1
  exact strictVoi_recourse_compat hx₁ le_rfl hdem le_rfl (by norm_num) hspot zero_le_one
    (by norm_num) (by push_cast; linarith)

private lemma strictVoi_recourse_props
    {x₁ : StageOneDecision Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hx₁ : x₁ ∈ fleetFirstStageSet strictVoiFleetInstance)
    {sp : ScenarioParams Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hdem : sp.contractDemand2 () = 100)
    (hcost : sp.roundTripCost2 () () () = 0)
    (htrans : sp.transferCost2 () () () () = 0)
    (hbal2 : sp.ballastCostPerDay2 () = 220000)
    (hport2 : sp.portCostPerDay2 () = 0)
    {y₂ : StageTwoDecision Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hrec : IsRecourseCompatible strictVoiFleetInstance true x₁ sp y₂) :
    (y₂.trips2 () () () = 1 ∨ y₂.trips2 () () () = 2) ∧
      0 ≤ y₂.spotCargo2 () () () ∧
      y₂.spotCargo2 () () () ≤ sp.spotAvail2 () () ∧
      (y₂.trips2 () () () = 1 → y₂.spotCargo2 () () () = 0) ∧
      0 ≤ y₂.ballastDays2 () ∧
      1 + (y₂.trips2 () () () : ℝ) ≤ 2 * (x₁.ballastDays1 () + y₂.ballastDays2 ()) ∧
      -(stageOneNetCost strictVoiFleetInstance.topo strictVoiFleetInstance.det x₁ +
          stageTwoNetCost strictVoiFleetInstance.topo sp y₂) =
        sp.spotUnitRev2 () () * y₂.spotCargo2 () () () -
          100000 * x₁.ballastDays1 () - 220000 * y₂.ballastDays2 () := by
  obtain ⟨hk1, _, _, hq1, _, _, _⟩ := strictVoi_stageOne_props hx₁
  rw [isRecourseCompatible_iff, isStageTwoScenarioFeasible_iff] at hrec
  rcases hrec with ⟨⟨_, _, _, _, _, _, hDays2, hFreq2, hDem2, hCap2, hSpot2, _, hSpot2Nonneg,
    hSlack2⟩, hCii⟩
  have hd2 := hDays2 ()
  simp only [shipServiceDays2_def, strictVoiFleetInstance, voiTopology, strictVoiDetParams,
    Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Finset.erase_singleton,
    Finset.sum_empty] at hd2
  have hf2 := hFreq2 () () (Finset.mem_singleton_self _)
  simp only [strictVoiFleetInstance, voiTopology, strictVoiDetParams, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton] at hf2
  have hdem2 := hDem2 () () (Finset.mem_singleton_self _)
  simp only [strictVoiFleetInstance, voiTopology, Finset.sum_singleton, hdem] at hdem2
  have hcap2 := hCap2 () () (Finset.mem_singleton_self _) ()
  simp only [strictVoiFleetInstance, voiTopology, strictVoiDetParams, Finset.inter_self,
    Finset.sum_singleton, Finset.univ_unique, PUnit.default_eq_unit, hdem2] at hcap2
  have hsp2 := hSpot2 () ()
  simp only [strictVoiFleetInstance, voiTopology, Finset.sum_singleton] at hsp2
  have hsp2_0 := hSpot2Nonneg () () (Finset.mem_singleton_self _) ()
  obtain ⟨hp2, hb2⟩ := hSlack2 ()
  have hk2_ge : 1 ≤ y₂.trips2 () () () := by exact_mod_cast hf2
  have hk2_lt : (y₂.trips2 () () () : ℝ) < 3 := by linarith
  have hk2_lt_nat : y₂.trips2 () () () < 3 := by exact_mod_cast hk2_lt
  have hk2_eq : y₂.trips2 () () () = 1 ∨ y₂.trips2 () () () = 2 := by omega
  have hq2_of_one : y₂.trips2 () () () = 1 → y₂.spotCargo2 () () () = 0 := by
    intro h1
    rw [h1] at hcap2
    push_cast at hcap2
    exact le_antisymm (by linarith) hsp2_0
  have hc := hCii ()
  simp only [↓reduceIte, isSupplyCiiCompliant_iff, shipTotalEmission_def,
    shipSupplyAnnualDist_def, strictVoiFleetInstance, voiTopology, strictVoiDetParams,
    Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Finset.erase_singleton,
    Finset.sum_empty, hk1] at hc
  push_cast at hc
  have hcii_ineq :
      1 + (y₂.trips2 () () () : ℝ) ≤ 2 * (x₁.ballastDays1 () + y₂.ballastDays2 ()) := by
    linarith
  have hprof :
      -(stageOneNetCost strictVoiFleetInstance.topo strictVoiFleetInstance.det x₁ +
          stageTwoNetCost strictVoiFleetInstance.topo sp y₂) =
        sp.spotUnitRev2 () () * y₂.spotCargo2 () () () -
          100000 * x₁.ballastDays1 () - 220000 * y₂.ballastDays2 () := by
    simp only [stageOneNetCost_def, stageOneCost_def, stageOneRevenue_def, stageTwoNetCost_def,
      stageTwoCost_def, stageTwoRevenue_def, strictVoiFleetInstance, voiTopology,
      strictVoiDetParams, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Finset.erase_singleton, Finset.sum_empty, hq1, hcost, htrans, hbal2, hport2]
    ring
  exact ⟨hk2_eq, hsp2_0, hsp2, hq2_of_one, hb2, hcii_ineq, hprof⟩

private lemma strictVoi_eval_eq
    {x₁ : StageOneDecision Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hx₁ : x₁ ∈ fleetFirstStageSet strictVoiFleetInstance)
    {sp : ScenarioParams Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hcost : sp.roundTripCost2 () () () = 0)
    (htrans : sp.transferCost2 () () () () = 0)
    (hbal2 : sp.ballastCostPerDay2 () = 220000)
    (hport2 : sp.portCostPerDay2 () = 0)
    (k₂ : ℕ) (q₂ b₂ : ℝ) :
    -(stageOneNetCost strictVoiFleetInstance.topo strictVoiFleetInstance.det x₁ +
        stageTwoNetCost strictVoiFleetInstance.topo sp (strictVoiStageTwo k₂ q₂ b₂)) =
      sp.spotUnitRev2 () () * q₂ - 100000 * x₁.ballastDays1 () - 220000 * b₂ := by
  obtain ⟨_, _, _, hq1, _, _, _⟩ := strictVoi_stageOne_props hx₁
  simp only [stageOneNetCost_def, stageOneCost_def, stageOneRevenue_def, stageTwoNetCost_def,
    stageTwoCost_def, stageTwoRevenue_def, strictVoiFleetInstance, voiTopology,
    strictVoiDetParams, strictVoiStageTwo, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, Finset.erase_singleton, Finset.sum_empty, hq1, hcost, htrans, hbal2,
    hport2]
  ring

private lemma strictVoi_profit_le_of_bound
    {x₁ : StageOneDecision Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hx₁ : x₁ ∈ fleetFirstStageSet strictVoiFleetInstance)
    {sp : ScenarioParams Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hdem : sp.contractDemand2 () = 100)
    (hspot : 0 ≤ sp.spotAvail2 () ())
    {M : ℝ}
    (hBound : ∀ y₂, IsRecourseCompatible strictVoiFleetInstance true x₁ sp y₂ →
      -(stageOneNetCost strictVoiFleetInstance.topo strictVoiFleetInstance.det x₁ +
          stageTwoNetCost strictVoiFleetInstance.topo sp y₂) ≤ M) :
    fleetRecourseProfit strictVoiFleetInstance true x₁ sp ≤ M := by
  rw [fleetRecourseProfit]
  have hcomp := strictVoi_complete_recourse hx₁ hdem hspot
  refine csSup_le ⟨_, ⟨strictVoiStageTwo 1 0 1, hcomp, rfl⟩⟩ ?_
  rintro p ⟨y₂, hy₂, rfl⟩
  exact hBound y₂ hy₂

private lemma strictVoi_profit_0_bounds
    {x₁ : StageOneDecision Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hx₁ : x₁ ∈ fleetFirstStageSet strictVoiFleetInstance) :
    fleetRecourseProfit strictVoiFleetInstance true x₁ (strictVoiFleetInstance.scen 0) ≤
        -100000 ∧
      fleetRecourseProfit strictVoiFleetInstance true x₁ (strictVoiFleetInstance.scen 0) ≤
        -100000 * x₁.ballastDays1 () ∧
      fleetRecourseProfit strictVoiFleetInstance true x₁ (strictVoiFleetInstance.scen 0) ≤
        120000 * x₁.ballastDays1 () - 220000 := by
  have h0 :
      (strictVoiFleetInstance.scen 0).contractDemand2 () = 100 ∧
        (strictVoiFleetInstance.scen 0).spotAvail2 () () = 0 ∧
        (strictVoiFleetInstance.scen 0).roundTripCost2 () () () = 0 ∧
        (strictVoiFleetInstance.scen 0).transferCost2 () () () () = 0 ∧
        (strictVoiFleetInstance.scen 0).ballastCostPerDay2 () = 220000 ∧
        (strictVoiFleetInstance.scen 0).portCostPerDay2 () = 0 ∧
        (strictVoiFleetInstance.scen 0).spotUnitRev2 () () = 0 := by
    simp [strictVoiFleetInstance, strictVoiScenParams]
  refine ⟨?_, ?_, ?_⟩
  · refine strictVoi_profit_le_of_bound hx₁ h0.1 (by linarith [h0.2.1]) fun y₂ hy₂ ↦ ?_
    obtain ⟨hk2, _, _, _, hb2, hcii, hprof⟩ :=
      strictVoi_recourse_props hx₁ h0.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2.1 hy₂
    have hk2_ge : (1 : ℝ) ≤ y₂.trips2 () () () := by
      rcases hk2 with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [hprof, h0.2.2.2.2.2.2]
    linarith
  · refine strictVoi_profit_le_of_bound hx₁ h0.1 (by linarith [h0.2.1]) fun y₂ hy₂ ↦ ?_
    obtain ⟨_, _, _, _, hb2, _, hprof⟩ :=
      strictVoi_recourse_props hx₁ h0.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2.1 hy₂
    rw [hprof, h0.2.2.2.2.2.2]
    linarith
  · refine strictVoi_profit_le_of_bound hx₁ h0.1 (by linarith [h0.2.1]) fun y₂ hy₂ ↦ ?_
    obtain ⟨hk2, _, _, _, _, hcii, hprof⟩ :=
      strictVoi_recourse_props hx₁ h0.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2.1 hy₂
    have hk2_ge : (1 : ℝ) ≤ y₂.trips2 () () () := by
      rcases hk2 with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [hprof, h0.2.2.2.2.2.2]
    linarith

private lemma strictVoi_profit_1_bounds
    {x₁ : StageOneDecision Unit Unit Unit Unit Unit (fun _ ↦ Unit)}
    (hx₁ : x₁ ∈ fleetFirstStageSet strictVoiFleetInstance) :
    fleetRecourseProfit strictVoiFleetInstance true x₁ (strictVoiFleetInstance.scen 1) ≤
        30000 ∧
      fleetRecourseProfit strictVoiFleetInstance true x₁ (strictVoiFleetInstance.scen 1) ≤
        180000 - 100000 * x₁.ballastDays1 () ∧
      fleetRecourseProfit strictVoiFleetInstance true x₁ (strictVoiFleetInstance.scen 1) ≤
        max (-100000 * x₁.ballastDays1 ()) (120000 * x₁.ballastDays1 () - 150000) := by
  have hb1_nonneg := (strictVoi_stageOne_props hx₁).2.2.2.2.2.1
  have h1 :
      (strictVoiFleetInstance.scen 1).contractDemand2 () = 100 ∧
        (strictVoiFleetInstance.scen 1).spotAvail2 () () = 100 ∧
        (strictVoiFleetInstance.scen 1).roundTripCost2 () () () = 0 ∧
        (strictVoiFleetInstance.scen 1).transferCost2 () () () () = 0 ∧
        (strictVoiFleetInstance.scen 1).ballastCostPerDay2 () = 220000 ∧
        (strictVoiFleetInstance.scen 1).portCostPerDay2 () = 0 ∧
        (strictVoiFleetInstance.scen 1).spotUnitRev2 () () = 1800 := by
    simp [strictVoiFleetInstance, strictVoiScenParams]
  refine ⟨?_, ?_, ?_⟩
  · refine strictVoi_profit_le_of_bound hx₁ h1.1 (by linarith [h1.2.1]) fun y₂ hy₂ ↦ ?_
    obtain ⟨hk2, _, hq2_le, hq2_one, hb2, hcii, hprof⟩ :=
      strictVoi_recourse_props hx₁ h1.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 hy₂
    rw [hprof, h1.2.2.2.2.2.2]
    rcases hk2 with hk_one | hk_two
    · rw [hq2_one hk_one]
      linarith
    · rw [hk_two] at hcii
      push_cast at hcii
      linarith [h1.2.1]
  · refine strictVoi_profit_le_of_bound hx₁ h1.1 (by linarith [h1.2.1]) fun y₂ hy₂ ↦ ?_
    obtain ⟨_, _, hq2_le, _, hb2, _, hprof⟩ :=
      strictVoi_recourse_props hx₁ h1.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 hy₂
    rw [hprof, h1.2.2.2.2.2.2]
    linarith [h1.2.1]
  · refine strictVoi_profit_le_of_bound hx₁ h1.1 (by linarith [h1.2.1]) fun y₂ hy₂ ↦ ?_
    obtain ⟨hk2, _, hq2_le, hq2_one, _, hcii, hprof⟩ :=
      strictVoi_recourse_props hx₁ h1.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 hy₂
    rw [hprof, h1.2.2.2.2.2.2, le_max_iff]
    rcases hk2 with hk_one | hk_two
    · left
      rw [hq2_one hk_one]
      linarith
    · right
      rw [hk_two] at hcii
      push_cast at hcii
      linarith [h1.2.1]

/-- Complete-recourse strict value-of-information witness on `strictVoiFleetInstance`
under Supply-based CII (`useSupplyCii = true`): every stage-one feasible decision admits
compliant recourse in both scenarios, `xRP = strictVoiStageOne (3 / 2)` maximizes expected
recourse profit (`z^RP = -60,000`), `xEV = strictVoiStageOne 1` maximizes mean-scenario
profit (`z^EV = -100,000`, yielding `z^EMS = -65,000`), perfect foresight achieves
`z^WS = -35,000`, and both `fleetEVPI = 25,000 > 0` and `fleetVSS = 5,000 > 0` hold
strictly. -/
theorem concreteFleet_strict_evpi_and_vss_witness :
    let inst := strictVoiFleetInstance
    let xRP := strictVoiStageOne (3 / 2)
    let xEV := strictVoiStageOne 1
    xRP ∈ fleetFirstStageSet inst ∧
      xEV ∈ fleetFirstStageSet inst ∧
      (∀ x₁ ∈ fleetFirstStageSet inst, ∀ s : Fin 2,
        ∃ x₂, IsRecourseCompatible inst true x₁ (inst.scen s) x₂) ∧
      IsMaxOn (fleetExpectedProfit inst true) (fleetFirstStageSet inst) xRP ∧
      IsMaxOn (fun x₁ ↦ fleetRecourseProfit inst true x₁ (meanScenarioParams inst.prob inst.scen))
        (fleetFirstStageSet inst) xEV ∧
      fleetWSProfit inst true = -35000 ∧
      fleetRPProfit inst true = -60000 ∧
      fleetEMSProfit inst true xEV = -65000 ∧
      fleetEVProfit inst true = -100000 ∧
      fleetEVPI inst true = 25000 ∧
      fleetVSS inst true xEV = 5000 ∧
      0 < fleetEVPI inst true ∧
      0 < fleetVSS inst true xEV := by
  intro inst xRP xEV
  have hxRP_mem : xRP ∈ fleetFirstStageSet inst :=
    strictVoi_stageOne_mem (by norm_num) (by norm_num)
  have hxEV_mem : xEV ∈ fleetFirstStageSet inst :=
    strictVoi_stageOne_mem (by norm_num) (by norm_num)
  have hScen0 :
      (inst.scen 0).contractDemand2 () = 100 ∧
        (inst.scen 0).spotAvail2 () () = 0 ∧
        (inst.scen 0).roundTripCost2 () () () = 0 ∧
        (inst.scen 0).transferCost2 () () () () = 0 ∧
        (inst.scen 0).ballastCostPerDay2 () = 220000 ∧
        (inst.scen 0).portCostPerDay2 () = 0 ∧
        (inst.scen 0).spotUnitRev2 () () = 0 := by
    simp [inst, strictVoiFleetInstance, strictVoiScenParams]
  have hScen1 :
      (inst.scen 1).contractDemand2 () = 100 ∧
        (inst.scen 1).spotAvail2 () () = 100 ∧
        (inst.scen 1).roundTripCost2 () () () = 0 ∧
        (inst.scen 1).transferCost2 () () () () = 0 ∧
        (inst.scen 1).ballastCostPerDay2 () = 220000 ∧
        (inst.scen 1).portCostPerDay2 () = 0 ∧
        (inst.scen 1).spotUnitRev2 () () = 1800 := by
    simp [inst, strictVoiFleetInstance, strictVoiScenParams]
  have hMean :
      (meanScenarioParams inst.prob inst.scen).contractDemand2 () = 100 ∧
        (meanScenarioParams inst.prob inst.scen).spotAvail2 () () = 50 ∧
        (meanScenarioParams inst.prob inst.scen).roundTripCost2 () () () = 0 ∧
        (meanScenarioParams inst.prob inst.scen).transferCost2 () () () () = 0 ∧
        (meanScenarioParams inst.prob inst.scen).ballastCostPerDay2 () = 220000 ∧
        (meanScenarioParams inst.prob inst.scen).portCostPerDay2 () = 0 ∧
        (meanScenarioParams inst.prob inst.scen).spotUnitRev2 () () = 900 := by
    simp [inst, strictVoiFleetInstance, strictVoiScenParams, Fin.sum_univ_two]
    norm_num
  have hProb_eq : ∀ s : Fin 2, inst.prob s = 1 / 2 := fun _ ↦ rfl
  have hComplete : ∀ x₁ ∈ fleetFirstStageSet inst, ∀ s : Fin 2,
      ∃ x₂, IsRecourseCompatible inst true x₁ (inst.scen s) x₂ := by
    intro x₁ hx₁ s
    fin_cases s
    · have hsp0 : 0 ≤ (inst.scen 0).spotAvail2 () () := by linarith [hScen0.2.1]
      exact ⟨strictVoiStageTwo 1 0 1, strictVoi_complete_recourse hx₁ hScen0.1 hsp0⟩
    · have hsp1 : 0 ≤ (inst.scen 1).spotAvail2 () () := by linarith [hScen1.2.1]
      exact ⟨strictVoiStageTwo 1 0 1, strictVoi_complete_recourse hx₁ hScen1.1 hsp1⟩
  have hProf_xRP_0 : fleetRecourseProfit inst true xRP (inst.scen 0) = -150000 := by
    have hcomp := strictVoi_recourse_compat hxRP_mem le_rfl hScen0.1 le_rfl (by norm_num)
      (by linarith [hScen0.2.1]) le_rfl (by norm_num) (by simp [xRP, strictVoiStageOne]; norm_num)
    rw [fleetRecourseProfit_eq_of_isMaxOn inst true xRP (inst.scen 0) hcomp]
    · rw [strictVoi_eval_eq hxRP_mem hScen0.2.2.1 hScen0.2.2.2.1 hScen0.2.2.2.2.1
        hScen0.2.2.2.2.2.1]
      simp [xRP, strictVoiStageOne, hScen0.2.2.2.2.2.2]
      norm_num
    · intro y₂ hy₂
      obtain ⟨_, _, _, _, hb2, _, hprof⟩ :=
        strictVoi_recourse_props hxRP_mem hScen0.1 hScen0.2.2.1 hScen0.2.2.2.1
          hScen0.2.2.2.2.1 hScen0.2.2.2.2.2.1 hy₂
      rw [strictVoi_eval_eq hxRP_mem hScen0.2.2.1 hScen0.2.2.2.1 hScen0.2.2.2.2.1
        hScen0.2.2.2.2.2.1, hprof, hScen0.2.2.2.2.2.2]
      linarith
  have hProf_xRP_1 : fleetRecourseProfit inst true xRP (inst.scen 1) = 30000 := by
    have hcomp := strictVoi_recourse_compat hxRP_mem (k₂ := 2) (q₂ := 100) (b₂ := 0)
      (by norm_num) hScen1.1 (by norm_num) (by norm_num) (by linarith [hScen1.2.1]) le_rfl
      (by norm_num) (by simp [xRP, strictVoiStageOne]; norm_num)
    rw [fleetRecourseProfit_eq_of_isMaxOn inst true xRP (inst.scen 1) hcomp]
    · rw [strictVoi_eval_eq hxRP_mem hScen1.2.2.1 hScen1.2.2.2.1 hScen1.2.2.2.2.1
        hScen1.2.2.2.2.2.1]
      simp [xRP, strictVoiStageOne, hScen1.2.2.2.2.2.2]
      norm_num
    · intro y₂ hy₂
      obtain ⟨hk2, _, hq2_le, hq2_one, hb2, _, hprof⟩ :=
        strictVoi_recourse_props hxRP_mem hScen1.1 hScen1.2.2.1 hScen1.2.2.2.1
          hScen1.2.2.2.2.1 hScen1.2.2.2.2.2.1 hy₂
      rw [strictVoi_eval_eq hxRP_mem hScen1.2.2.1 hScen1.2.2.2.1 hScen1.2.2.2.2.1
        hScen1.2.2.2.2.2.1, hprof, hScen1.2.2.2.2.2.2]
      rcases hk2 with hk_one | _
      · rw [hq2_one hk_one]
        simp only [xRP, strictVoiStageOne]
        linarith
      · simp only [xRP, strictVoiStageOne]
        linarith [hScen1.2.1]
  have hProf_xEV_0 : fleetRecourseProfit inst true xEV (inst.scen 0) = -100000 := by
    have hcomp := strictVoi_recourse_compat hxEV_mem le_rfl hScen0.1 le_rfl (by norm_num)
      (by linarith [hScen0.2.1]) le_rfl (by norm_num) (by simp [xEV, strictVoiStageOne]; norm_num)
    rw [fleetRecourseProfit_eq_of_isMaxOn inst true xEV (inst.scen 0) hcomp]
    · rw [strictVoi_eval_eq hxEV_mem hScen0.2.2.1 hScen0.2.2.2.1 hScen0.2.2.2.2.1
        hScen0.2.2.2.2.2.1]
      simp [xEV, strictVoiStageOne, hScen0.2.2.2.2.2.2]
    · intro y₂ hy₂
      obtain ⟨hk2, _, _, _, hb2, hcii, hprof⟩ :=
        strictVoi_recourse_props hxEV_mem hScen0.1 hScen0.2.2.1 hScen0.2.2.2.1
          hScen0.2.2.2.2.1 hScen0.2.2.2.2.2.1 hy₂
      have hk2_ge : (1 : ℝ) ≤ y₂.trips2 () () () := by
        rcases hk2 with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [strictVoi_eval_eq hxEV_mem hScen0.2.2.1 hScen0.2.2.2.1 hScen0.2.2.2.2.1
        hScen0.2.2.2.2.2.1, hprof, hScen0.2.2.2.2.2.2]
      simp only [xEV, strictVoiStageOne] at hcii ⊢
      linarith
  have hProf_xEV_1 : fleetRecourseProfit inst true xEV (inst.scen 1) = -30000 := by
    have hcomp := strictVoi_recourse_compat hxEV_mem (k₂ := 2) (q₂ := 100) (b₂ := 1 / 2)
      (by norm_num) hScen1.1 (by norm_num) (by norm_num) (by linarith [hScen1.2.1]) (by norm_num)
      (by norm_num) (by simp [xEV, strictVoiStageOne]; norm_num)
    rw [fleetRecourseProfit_eq_of_isMaxOn inst true xEV (inst.scen 1) hcomp]
    · rw [strictVoi_eval_eq hxEV_mem hScen1.2.2.1 hScen1.2.2.2.1 hScen1.2.2.2.2.1
        hScen1.2.2.2.2.2.1]
      simp [xEV, strictVoiStageOne, hScen1.2.2.2.2.2.2]
      norm_num
    · intro y₂ hy₂
      obtain ⟨hk2, _, hq2_le, hq2_one, hb2, hcii, hprof⟩ :=
        strictVoi_recourse_props hxEV_mem hScen1.1 hScen1.2.2.1 hScen1.2.2.2.1
          hScen1.2.2.2.2.1 hScen1.2.2.2.2.2.1 hy₂
      rw [strictVoi_eval_eq hxEV_mem hScen1.2.2.1 hScen1.2.2.2.1 hScen1.2.2.2.2.1
        hScen1.2.2.2.2.2.1, hprof, hScen1.2.2.2.2.2.2]
      rcases hk2 with hk_one | hk_two
      · rw [hq2_one hk_one]
        simp only [xEV, strictVoiStageOne]
        linarith
      · rw [hk_two] at hcii
        push_cast at hcii
        simp only [xEV, strictVoiStageOne] at hcii ⊢
        linarith [hScen1.2.1]
  have hProf_xEV_mean :
      fleetRecourseProfit inst true xEV (meanScenarioParams inst.prob inst.scen) = -100000 := by
    have hcomp := strictVoi_recourse_compat hxEV_mem le_rfl hMean.1 le_rfl (by norm_num)
      (by linarith [hMean.2.1]) le_rfl (by norm_num) (by simp [xEV, strictVoiStageOne]; norm_num)
    rw [fleetRecourseProfit_eq_of_isMaxOn inst true xEV
      (meanScenarioParams inst.prob inst.scen) hcomp]
    · rw [strictVoi_eval_eq hxEV_mem hMean.2.2.1 hMean.2.2.2.1 hMean.2.2.2.2.1
        hMean.2.2.2.2.2.1]
      simp [xEV, strictVoiStageOne]
    · intro y₂ hy₂
      obtain ⟨hk2, _, hq2_le, hq2_one, hb2, hcii, hprof⟩ :=
        strictVoi_recourse_props hxEV_mem hMean.1 hMean.2.2.1 hMean.2.2.2.1
          hMean.2.2.2.2.1 hMean.2.2.2.2.2.1 hy₂
      rw [strictVoi_eval_eq hxEV_mem hMean.2.2.1 hMean.2.2.2.1 hMean.2.2.2.2.1
        hMean.2.2.2.2.2.1, hprof, hMean.2.2.2.2.2.2]
      rcases hk2 with hk_one | hk_two
      · rw [hq2_one hk_one]
        simp only [xEV, strictVoiStageOne]
        linarith
      · rw [hk_two] at hcii
        push_cast at hcii
        simp only [xEV, strictVoiStageOne] at hcii ⊢
        linarith [hMean.2.1]
  have hBound_mean : ∀ x₁ ∈ fleetFirstStageSet inst,
      fleetRecourseProfit inst true x₁ (meanScenarioParams inst.prob inst.scen) ≤ -100000 := by
    intro x₁ hx₁
    refine strictVoi_profit_le_of_bound hx₁ hMean.1 (by linarith [hMean.2.1]) fun y₂ hy₂ ↦ ?_
    obtain ⟨hk2, _, hq2_le, hq2_one, hb2, hcii, hprof⟩ :=
      strictVoi_recourse_props hx₁ hMean.1 hMean.2.2.1 hMean.2.2.2.1
        hMean.2.2.2.2.1 hMean.2.2.2.2.2.1 hy₂
    rw [hprof, hMean.2.2.2.2.2.2]
    rcases hk2 with hk_one | hk_two
    · rw [hk_one] at hcii
      push_cast at hcii
      rw [hq2_one hk_one]
      linarith
    · rw [hk_two] at hcii
      push_cast at hcii
      linarith [hMean.2.1]
  have hRP_max :
      IsMaxOn (fleetExpectedProfit inst true) (fleetFirstStageSet inst) xRP := by
    intro x₁ hx₁
    change fleetExpectedProfit inst true x₁ ≤ fleetExpectedProfit inst true xRP
    simp only [fleetExpectedProfit_apply, Fin.sum_univ_two, hProb_eq, hProf_xRP_0, hProf_xRP_1]
    obtain ⟨_, hp0_le, hp0_lin⟩ := strictVoi_profit_0_bounds hx₁
    obtain ⟨_, hp1_high, hp1_max⟩ := strictVoi_profit_1_bounds hx₁
    by_cases hb : x₁.ballastDays1 () ≤ 3 / 2
    · rcases le_max_iff.mp hp1_max with hp1_low | hp1_mid
      · linarith
      · by_cases hb1 : x₁.ballastDays1 () ≤ 1
        · linarith
        · have hb1' : 1 ≤ x₁.ballastDays1 () := le_of_not_ge hb1
          linarith
    · have hb' : 3 / 2 ≤ x₁.ballastDays1 () := le_of_not_ge hb
      linarith
  have hEV_max :
      IsMaxOn (fun x₁ ↦ fleetRecourseProfit inst true x₁ (meanScenarioParams inst.prob inst.scen))
        (fleetFirstStageSet inst) xEV := by
    intro x₁ hx₁
    change fleetRecourseProfit inst true x₁ (meanScenarioParams inst.prob inst.scen) ≤
      fleetRecourseProfit inst true xEV (meanScenarioParams inst.prob inst.scen)
    rw [hProf_xEV_mean]
    exact hBound_mean x₁ hx₁
  have hWS : fleetWSProfit inst true = -35000 := by
    have hMax0 :
        IsMaxOn (fun x₁ ↦ fleetRecourseProfit inst true x₁ (inst.scen 0))
          (fleetFirstStageSet inst) xEV := by
      intro x₁ hx₁
      change fleetRecourseProfit inst true x₁ (inst.scen 0) ≤
        fleetRecourseProfit inst true xEV (inst.scen 0)
      rw [hProf_xEV_0]
      exact (strictVoi_profit_0_bounds hx₁).1
    have hMax1 :
        IsMaxOn (fun x₁ ↦ fleetRecourseProfit inst true x₁ (inst.scen 1))
          (fleetFirstStageSet inst) xRP := by
      intro x₁ hx₁
      change fleetRecourseProfit inst true x₁ (inst.scen 1) ≤
        fleetRecourseProfit inst true xRP (inst.scen 1)
      rw [hProf_xRP_1]
      exact (strictVoi_profit_1_bounds hx₁).1
    simp only [fleetWSProfit_def, Fin.sum_univ_two, hProb_eq]
    rw [sSup_image_eq_of_isMaxOn hxEV_mem hMax0,
      sSup_image_eq_of_isMaxOn hxRP_mem hMax1, hProf_xEV_0, hProf_xRP_1]
    norm_num
  have hRP : fleetRPProfit inst true = -60000 := by
    rw [fleetRPProfit_def, sSup_image_eq_of_isMaxOn hxRP_mem hRP_max]
    simp only [fleetExpectedProfit_apply, Fin.sum_univ_two, hProb_eq, hProf_xRP_0, hProf_xRP_1]
    norm_num
  have hEMS : fleetEMSProfit inst true xEV = -65000 := by
    simp only [fleetEMSProfit_def, fleetExpectedProfit_apply, Fin.sum_univ_two, hProb_eq,
      hProf_xEV_0, hProf_xEV_1]
    norm_num
  have hEV : fleetEVProfit inst true = -100000 := by
    rw [fleetEVProfit_def, sSup_image_eq_of_isMaxOn hxEV_mem hEV_max, hProf_xEV_mean]
  have hEVPI : fleetEVPI inst true = 25000 := by
    rw [fleetEVPI_def, hWS, hRP]
    norm_num
  have hVSS : fleetVSS inst true xEV = 5000 := by
    rw [fleetVSS_def, hRP, hEMS]
    norm_num
  exact ⟨hxRP_mem, hxEV_mem, hComplete, hRP_max, hEV_max, hWS, hRP, hEMS, hEV, hEVPI, hVSS,
    by linarith, by linarith⟩

end StrictVoiWitness

end Papers.arxiv_2511_14471

end
