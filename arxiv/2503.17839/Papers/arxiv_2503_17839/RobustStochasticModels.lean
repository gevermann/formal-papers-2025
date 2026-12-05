module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando García-Muñoz, Cristian
   Duran-Mateluna, "Adaptive Robust Optimization Models for DER Planning in Distribution
   Networks under Long- and Short-Term Uncertainties", arXiv:2503.17839 (v1),
   https://arxiv.org/abs/2503.17839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17839.DeterministicModel
public import Papers.arxiv_2503_17839.UncertaintyAndBigM
public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.StochasticProgramming.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive Robust and Stochastic OSP-DER Formulations and Recourse Models

Formalization of the scenario ensemble carrier, second-stage MILP and fixed-`w` LP recourse value
functions, and the five optimization formulations compared in García-Muñoz and Duran-Mateluna
(arXiv:2503.17839v1) for Optimal Sizing and Placement of Distributed Energy Resources (OSP-DER):
TSSO, PI, SRO, ARO, and ARSO.

## Main declarations

- **Scenario ensemble carrier**: `ScenarioEnsemble`, `DistributionGrid.withScenario`,
  `DistributionGrid.withLoadAndScenarioPv`,
  `DistributionGrid.withLoadAndScenarioPv_eq_withLoadsAndPv`,
  `DistributionGrid.withScenario_eq_withLoadsAndPv`,
  `DistributionGrid.withLoadAndScenarioPv_loadP_eq_withScenario`.
- **Recourse and optimization formulations**: `milpRecourse`, `lpRecourse`, `detLpOptimalValue`,
  `detLpOptimalValue_eq_detOptimalValue`, `detOptimalValue_eq_sInf_milpRecourse`,
  `IsTssoFeasible`, `tssoObj`, `tssoVal`, `tssoObj_eq_twoStageObjective`,
  `tssoVal_eq_recourseOptVal`, `piVal`, `piVal_eq_waitAndSeeWithCostVal`, `piVal_le_tssoVal`,
  `IsSroFeasible`, `sroObj`, `sroVal`, `IsSroLpFeasible`, `sroLpObj`, `sroLpVal`,
  `IsAroFeasible`, `aroRecourse`, `aroObj`, `aroVal`, `AroMasterDomain`, `aroLpRecourse`,
  `aroLpObj`, `aroLpVal`, `IsArsoFeasible`, `arsoRecourse`, `arsoObj`, `arsoVal`,
  `ArsoMasterDomain`, `arsoLpRecourse`, `arsoLpObj`, `arsoLpVal`.

## Source correspondence

Corresponds to Section 3.2 (`\label{2S_Compact}`, Eq. `(6)`) and Sections 4.1--4.4
(`\label{SRO}`, Eqs. `(7)`--`(9)`) of
`Article.tex` (`arXiv:2503.17839v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17839
/-! ### 1. Scenario Ensemble Carrier and Grid Update Helpers -/

section ScenarioCarrier
variable {B L : Type*} {T : ℕ} {R S : Type*}

/-- Finite-scenario ensemble of uncertain demand, PV availability, and grid tariff realizations. -/
@[ext] structure ScenarioEnsemble (B S : Type*) (T : ℕ) where
  /-- Probability weight of each scenario `s : S`. -/
  prob : S → ℝ
  /-- Active power demand at each scenario, bus, and time slot. -/
  loadP : S → B → Fin T → ℝ
  /-- Reactive power demand at each scenario, bus, and time slot. -/
  loadQ : S → B → Fin T → ℝ
  /-- Normalized available PV generation profile at each scenario and time slot. -/
  pvAvail : S → Fin T → ℝ
  /-- Unit price of active power supplied by the main grid per scenario, bus, and slot. -/
  gridPrice : S → B → Fin T → ℝ

/-- Update `loadP`, `loadQ`, `pvAvail`, and `gridPrice` of `G` to scenario `s` of `sc`. -/
def DistributionGrid.withScenario (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (s : S) : DistributionGrid B L T R :=
  { G with loadP := sc.loadP s, loadQ := sc.loadQ s, pvAvail := sc.pvAvail s,
           gridPrice := sc.gridPrice s }
theorem DistributionGrid.withScenario_def (G : DistributionGrid B L T R)
    (sc : ScenarioEnsemble B S T) (s : S) : G.withScenario sc s = { G with
      loadP := sc.loadP s, loadQ := sc.loadQ s, pvAvail := sc.pvAvail s,
      gridPrice := sc.gridPrice s } := rfl

namespace DistributionGrid
section ScenarioGridSimp
variable (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (s : S)
@[simp] theorem withScenario_fromBus : (G.withScenario sc s).fromBus = G.fromBus := rfl
@[simp] theorem withScenario_toBus : (G.withScenario sc s).toBus = G.toBus := rfl
@[simp] theorem withScenario_lineRes : (G.withScenario sc s).lineRes = G.lineRes := rfl
@[simp] theorem withScenario_lineReact : (G.withScenario sc s).lineReact = G.lineReact := rfl
@[simp] theorem withScenario_thermA : (G.withScenario sc s).thermA = G.thermA := rfl
@[simp] theorem withScenario_thermB : (G.withScenario sc s).thermB = G.thermB := rfl
@[simp] theorem withScenario_thermC : (G.withScenario sc s).thermC = G.thermC := rfl
@[simp] theorem withScenario_lineSmax : (G.withScenario sc s).lineSmax = G.lineSmax := rfl
@[simp] theorem withScenario_loadP : (G.withScenario sc s).loadP = sc.loadP s := rfl
@[simp] theorem withScenario_loadQ : (G.withScenario sc s).loadQ = sc.loadQ s := rfl
@[simp] theorem withScenario_genPmax : (G.withScenario sc s).genPmax = G.genPmax := rfl
@[simp] theorem withScenario_genQmin : (G.withScenario sc s).genQmin = G.genQmin := rfl
@[simp] theorem withScenario_genQmax : (G.withScenario sc s).genQmax = G.genQmax := rfl
@[simp] theorem withScenario_voltMin : (G.withScenario sc s).voltMin = G.voltMin := rfl
@[simp] theorem withScenario_voltMax : (G.withScenario sc s).voltMax = G.voltMax := rfl
@[simp] theorem withScenario_angleMin : (G.withScenario sc s).angleMin = G.angleMin := rfl
@[simp] theorem withScenario_angleMax : (G.withScenario sc s).angleMax = G.angleMax := rfl
@[simp] theorem withScenario_pvAvail : (G.withScenario sc s).pvAvail = sc.pvAvail s := rfl
@[simp] theorem withScenario_socMin : (G.withScenario sc s).socMin = G.socMin := rfl
@[simp] theorem withScenario_socMax : (G.withScenario sc s).socMax = G.socMax := rfl
@[simp] theorem withScenario_socInit : (G.withScenario sc s).socInit = G.socInit := rfl
@[simp] theorem withScenario_effCh : (G.withScenario sc s).effCh = G.effCh := rfl
@[simp] theorem withScenario_effDs : (G.withScenario sc s).effDs = G.effDs := rfl
@[simp] theorem withScenario_maxBatPower : (G.withScenario sc s).maxBatPower = G.maxBatPower := rfl
@[simp] theorem withScenario_deltaT : (G.withScenario sc s).deltaT = G.deltaT := rfl
@[simp] theorem withScenario_capMin : (G.withScenario sc s).capMin = G.capMin := rfl
@[simp] theorem withScenario_capMax : (G.withScenario sc s).capMax = G.capMax := rfl
@[simp] theorem withScenario_maxPvCount : (G.withScenario sc s).maxPvCount = G.maxPvCount := rfl
@[simp] theorem withScenario_maxBatCount : (G.withScenario sc s).maxBatCount = G.maxBatCount := rfl
@[simp] theorem withScenario_pvMargCost : (G.withScenario sc s).pvMargCost = G.pvMargCost := rfl
@[simp] theorem withScenario_pvInstCost : (G.withScenario sc s).pvInstCost = G.pvInstCost := rfl
@[simp] theorem withScenario_batMargCost : (G.withScenario sc s).batMargCost = G.batMargCost := rfl
@[simp] theorem withScenario_batInstCost : (G.withScenario sc s).batInstCost = G.batInstCost := rfl
@[simp] theorem withScenario_gridPrice : (G.withScenario sc s).gridPrice = sc.gridPrice s := rfl
@[simp] theorem withScenario_pvOpCost : (G.withScenario sc s).pvOpCost = G.pvOpCost := rfl
@[simp] theorem withScenario_batOpCost : (G.withScenario sc s).batOpCost = G.batOpCost := rfl
end ScenarioGridSimp
end DistributionGrid

/-- Update `loadP := pl` while taking `loadQ`, `pvAvail`, and `gridPrice` from scenario `s`. -/
def DistributionGrid.withLoadAndScenarioPv (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (sc : ScenarioEnsemble B S T) (s : S) : DistributionGrid B L T R :=
  { G with loadP := pl, loadQ := sc.loadQ s, pvAvail := sc.pvAvail s,
           gridPrice := sc.gridPrice s }
theorem DistributionGrid.withLoadAndScenarioPv_def (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (sc : ScenarioEnsemble B S T) (s : S) :
    G.withLoadAndScenarioPv pl sc s = { G with
      loadP := pl, loadQ := sc.loadQ s, pvAvail := sc.pvAvail s,
      gridPrice := sc.gridPrice s } := rfl

namespace DistributionGrid
section LoadScenarioGridSimp
variable (G : DistributionGrid B L T R) (f : B → Fin T → ℝ) (sc : ScenarioEnsemble B S T) (s : S)
@[simp] theorem withLoadAndScenarioPv_fromBus :
    (G.withLoadAndScenarioPv f sc s).fromBus = G.fromBus := rfl
@[simp] theorem withLoadAndScenarioPv_toBus :
    (G.withLoadAndScenarioPv f sc s).toBus = G.toBus := rfl
@[simp] theorem withLoadAndScenarioPv_lineRes :
    (G.withLoadAndScenarioPv f sc s).lineRes = G.lineRes := rfl
@[simp] theorem withLoadAndScenarioPv_lineReact :
    (G.withLoadAndScenarioPv f sc s).lineReact = G.lineReact := rfl
@[simp] theorem withLoadAndScenarioPv_thermA :
    (G.withLoadAndScenarioPv f sc s).thermA = G.thermA := rfl
@[simp] theorem withLoadAndScenarioPv_thermB :
    (G.withLoadAndScenarioPv f sc s).thermB = G.thermB := rfl
@[simp] theorem withLoadAndScenarioPv_thermC :
    (G.withLoadAndScenarioPv f sc s).thermC = G.thermC := rfl
@[simp] theorem withLoadAndScenarioPv_lineSmax :
    (G.withLoadAndScenarioPv f sc s).lineSmax = G.lineSmax := rfl
@[simp] theorem withLoadAndScenarioPv_loadP : (G.withLoadAndScenarioPv f sc s).loadP = f := rfl
@[simp] theorem withLoadAndScenarioPv_loadQ :
    (G.withLoadAndScenarioPv f sc s).loadQ = sc.loadQ s := rfl
@[simp] theorem withLoadAndScenarioPv_genPmax :
    (G.withLoadAndScenarioPv f sc s).genPmax = G.genPmax := rfl
@[simp] theorem withLoadAndScenarioPv_genQmin :
    (G.withLoadAndScenarioPv f sc s).genQmin = G.genQmin := rfl
@[simp] theorem withLoadAndScenarioPv_genQmax :
    (G.withLoadAndScenarioPv f sc s).genQmax = G.genQmax := rfl
@[simp] theorem withLoadAndScenarioPv_voltMin :
    (G.withLoadAndScenarioPv f sc s).voltMin = G.voltMin := rfl
@[simp] theorem withLoadAndScenarioPv_voltMax :
    (G.withLoadAndScenarioPv f sc s).voltMax = G.voltMax := rfl
@[simp] theorem withLoadAndScenarioPv_angleMin :
    (G.withLoadAndScenarioPv f sc s).angleMin = G.angleMin := rfl
@[simp] theorem withLoadAndScenarioPv_angleMax :
    (G.withLoadAndScenarioPv f sc s).angleMax = G.angleMax := rfl
@[simp] theorem withLoadAndScenarioPv_pvAvail :
    (G.withLoadAndScenarioPv f sc s).pvAvail = sc.pvAvail s := rfl
@[simp] theorem withLoadAndScenarioPv_socMin :
    (G.withLoadAndScenarioPv f sc s).socMin = G.socMin := rfl
@[simp] theorem withLoadAndScenarioPv_socMax :
    (G.withLoadAndScenarioPv f sc s).socMax = G.socMax := rfl
@[simp] theorem withLoadAndScenarioPv_socInit :
    (G.withLoadAndScenarioPv f sc s).socInit = G.socInit := rfl
@[simp] theorem withLoadAndScenarioPv_effCh :
    (G.withLoadAndScenarioPv f sc s).effCh = G.effCh := rfl
@[simp] theorem withLoadAndScenarioPv_effDs :
    (G.withLoadAndScenarioPv f sc s).effDs = G.effDs := rfl
@[simp] theorem withLoadAndScenarioPv_maxBatPower :
    (G.withLoadAndScenarioPv f sc s).maxBatPower = G.maxBatPower := rfl
@[simp] theorem withLoadAndScenarioPv_deltaT :
    (G.withLoadAndScenarioPv f sc s).deltaT = G.deltaT := rfl
@[simp] theorem withLoadAndScenarioPv_capMin :
    (G.withLoadAndScenarioPv f sc s).capMin = G.capMin := rfl
@[simp] theorem withLoadAndScenarioPv_capMax :
    (G.withLoadAndScenarioPv f sc s).capMax = G.capMax := rfl
@[simp] theorem withLoadAndScenarioPv_maxPvCount :
    (G.withLoadAndScenarioPv f sc s).maxPvCount = G.maxPvCount := rfl
@[simp] theorem withLoadAndScenarioPv_maxBatCount :
    (G.withLoadAndScenarioPv f sc s).maxBatCount = G.maxBatCount := rfl
@[simp] theorem withLoadAndScenarioPv_pvMargCost :
    (G.withLoadAndScenarioPv f sc s).pvMargCost = G.pvMargCost := rfl
@[simp] theorem withLoadAndScenarioPv_pvInstCost :
    (G.withLoadAndScenarioPv f sc s).pvInstCost = G.pvInstCost := rfl
@[simp] theorem withLoadAndScenarioPv_batMargCost :
    (G.withLoadAndScenarioPv f sc s).batMargCost = G.batMargCost := rfl
@[simp] theorem withLoadAndScenarioPv_batInstCost :
    (G.withLoadAndScenarioPv f sc s).batInstCost = G.batInstCost := rfl
@[simp] theorem withLoadAndScenarioPv_gridPrice :
    (G.withLoadAndScenarioPv f sc s).gridPrice = sc.gridPrice s := rfl
@[simp] theorem withLoadAndScenarioPv_pvOpCost :
    (G.withLoadAndScenarioPv f sc s).pvOpCost = G.pvOpCost := rfl
@[simp] theorem withLoadAndScenarioPv_batOpCost :
    (G.withLoadAndScenarioPv f sc s).batOpCost = G.batOpCost := rfl
end LoadScenarioGridSimp
end DistributionGrid

/-- When `sc.loadQ s = G.loadQ` and `sc.gridPrice s = G.gridPrice`, `withLoadAndScenarioPv`
equals `withLoadsAndPv pl (sc.pvAvail s)`. -/
theorem DistributionGrid.withLoadAndScenarioPv_eq_withLoadsAndPv
    (G : DistributionGrid B L T R) (pl : B → Fin T → ℝ) (sc : ScenarioEnsemble B S T) (s : S)
    (hq : sc.loadQ s = G.loadQ) (hp : sc.gridPrice s = G.gridPrice) :
    G.withLoadAndScenarioPv pl sc s = G.withLoadsAndPv pl (sc.pvAvail s) := by
  rw [DistributionGrid.withLoadAndScenarioPv_def, DistributionGrid.withLoadsAndPv_def, hq, hp]

/-- When `sc.loadQ s = G.loadQ` and `sc.gridPrice s = G.gridPrice`, `withScenario` equals
`withLoadsAndPv (sc.loadP s) (sc.pvAvail s)`. -/
theorem DistributionGrid.withScenario_eq_withLoadsAndPv (G : DistributionGrid B L T R)
    (sc : ScenarioEnsemble B S T) (s : S) (hq : sc.loadQ s = G.loadQ)
    (hp : sc.gridPrice s = G.gridPrice) :
    G.withScenario sc s = G.withLoadsAndPv (sc.loadP s) (sc.pvAvail s) := by
  rw [DistributionGrid.withScenario_def, DistributionGrid.withLoadsAndPv_def, hq, hp]

/-- Evaluating `withLoadAndScenarioPv` at `pl := sc.loadP s` recovers `G.withScenario sc s`. -/
theorem DistributionGrid.withLoadAndScenarioPv_loadP_eq_withScenario
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (s : S) :
    G.withLoadAndScenarioPv (sc.loadP s) sc s = G.withScenario sc s := rfl

open DistributionGrid in
lemma isInvestmentFeasible_withScenario_iff [Fintype B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (s : S) (x : InvestmentPlan B) :
    IsInvestmentFeasible (G.withScenario sc s) x ↔ IsInvestmentFeasible G x := by
  simp only [isInvestmentFeasible_iff, withScenario_capMin, withScenario_capMax,
    withScenario_maxPvCount, withScenario_maxBatCount]

open DistributionGrid in
@[simp] lemma totalInvCost_withScenario_eq [Fintype B] (G : DistributionGrid B L T R)
    (sc : ScenarioEnsemble B S T) (s : S) (x : InvestmentPlan B) :
    totalInvCost (G.withScenario sc s) x = totalInvCost G x := by
  simp only [totalInvCost_eq, busInvCost_apply, withScenario_pvMargCost, withScenario_pvInstCost,
    withScenario_batMargCost, withScenario_batInstCost]

open DistributionGrid in
lemma isInvestmentFeasible_withLoadsAndPv_iff [Fintype B]
    (G : DistributionGrid B L T R) (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) (x : InvestmentPlan B) :
    IsInvestmentFeasible (G.withLoadsAndPv pl pv) x ↔ IsInvestmentFeasible G x := by
  simp only [isInvestmentFeasible_iff, withLoadsAndPv_capMin, withLoadsAndPv_capMax,
    withLoadsAndPv_maxPvCount, withLoadsAndPv_maxBatCount]

open DistributionGrid in
@[simp] lemma totalInvCost_withLoadsAndPv_eq [Fintype B] (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) (x : InvestmentPlan B) :
    totalInvCost (G.withLoadsAndPv pl pv) x = totalInvCost G x := by
  simp only [totalInvCost_eq, busInvCost_apply, withLoadsAndPv_pvMargCost,
    withLoadsAndPv_pvInstCost, withLoadsAndPv_batMargCost, withLoadsAndPv_batInstCost]

open DistributionGrid in
@[simp] lemma totalOpCost_withLoadsAndPv_eq [Fintype B] (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) (y : DispatchSchedule B L T) :
    totalOpCost (G.withLoadsAndPv pl pv) y = totalOpCost G y := by
  simp only [totalOpCost_eq, slotOpCost_apply, withLoadsAndPv_gridPrice, withLoadsAndPv_pvOpCost,
    withLoadsAndPv_batOpCost]

@[simp] lemma detObj_withLoadsAndPv_eq [Fintype B] (G : DistributionGrid B L T R)
    (pl : B → Fin T → ℝ) (pv : Fin T → ℝ) (x : InvestmentPlan B) (y : DispatchSchedule B L T) :
    detObj (G.withLoadsAndPv pl pv) x y = detObj G x y := by
  simp only [detObj_eq, totalInvCost_withLoadsAndPv_eq, totalOpCost_withLoadsAndPv_eq]

end ScenarioCarrier

/-! ### 2. Recourse Value Functions and Five Optimization Formulations -/

section ModelsAndRecourse
variable {B L : Type*} {T : ℕ} {R S : Type*}

private lemma mul_mem_Icc_of_nonneg_le {c u B : ℝ} (hu : 0 ≤ u) (hB : u ≤ B) :
    min 0 c * B ≤ c * u ∧ c * u ≤ max 0 c * B := by
  rcases le_total 0 c with hc | hc
  · rw [min_eq_left hc, max_eq_right hc, zero_mul]
    exact ⟨mul_nonneg hc hu, mul_le_mul_of_nonneg_left hB hc⟩
  · rw [min_eq_right hc, max_eq_left hc, zero_mul]
    exact ⟨mul_le_mul_of_nonpos_left hB hc, mul_nonpos_of_nonpos_of_nonneg hc hu⟩

private lemma neg_abs_mul_le_of_abs_le {c γ M : ℝ} (hg : |γ| ≤ M) : -(|c| * M) ≤ c * γ :=
  (neg_le_neg (mul_le_mul_of_nonneg_left hg (abs_nonneg c))).trans
    ((abs_mul c γ).symm ▸ neg_abs_le (c * γ))

private lemma sInf_mem_Icc_of_forall_mem_Icc {S : Set ℝ} {lo hi : ℝ}
    (h : ∀ z ∈ S, lo ≤ z ∧ z ≤ hi) : min 0 lo ≤ sInf S ∧ sInf S ≤ max 0 hi := by
  by_cases hNe : S.Nonempty
  · obtain ⟨z, hz⟩ := hNe
    exact ⟨(min_le_right 0 lo).trans (le_csInf ⟨z, hz⟩ fun w hw ↦ (h w hw).1),
      (csInf_le ⟨lo, fun w hw ↦ (h w hw).1⟩ hz).trans ((h z hz).2.trans (le_max_right 0 hi))⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hNe, Real.sInf_empty]
    exact ⟨min_le_left 0 lo, le_max_left 0 hi⟩

/-- Uniform slot operational cost lower bound parameterized by absolute PV profile and capacity
envelope `gamMax`. -/
noncomputable def pvCapBound (G : DistributionGrid B L T R) (pvAbs : Fin T → ℝ)
    (gamMax : ℝ) (i : B) (t : Fin T) : ℝ :=
  min 0 (G.gridPrice i t) * G.genPmax i + min 0 G.pvOpCost * (pvAbs t * gamMax) +
    min 0 G.batOpCost * (max 0 G.maxBatPower - min 0 G.maxBatPower)

/-- Uniform slot operational cost upper bound parameterized by absolute PV profile and capacity
envelope `gamMax`. -/
noncomputable def pvCapUpper (G : DistributionGrid B L T R) (pvAbs : Fin T → ℝ)
    (gamMax : ℝ) (i : B) (t : Fin T) : ℝ :=
  max 0 (G.gridPrice i t) * G.genPmax i + max 0 G.pvOpCost * (pvAbs t * gamMax) +
    max 0 G.batOpCost * (max 0 G.maxBatPower - min 0 G.maxBatPower)

/-- Uniform per-bus investment cost lower bound over `[capMin, capMax]` and binary placement. -/
noncomputable def busInvLower (G : DistributionGrid B L T R) (i : B) : ℝ :=
  -(|G.pvMargCost i| * max |G.capMin| |G.capMax|) + min 0 (G.pvInstCost i) * 1 +
    -(|G.batMargCost i| * max |G.capMin| |G.capMax|) + min 0 (G.batInstCost i) * 1

lemma abs_gamma_le_of_binary {cMin cMax ν γ : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1)
    (hlo : cMin * ν ≤ γ) (hhi : γ ≤ cMax * ν) : |γ| ≤ max |cMin| |cMax| := by
  rw [abs_le]; refine ⟨le_trans ?_ hlo, hhi.trans ?_⟩
  · have : -(max |cMin| |cMax|) ≤ cMin := (neg_le_neg (le_max_left _ _)).trans (neg_abs_le cMin)
    nlinarith [abs_nonneg cMin, le_max_left |cMin| |cMax|]
  · have : cMax ≤ max |cMin| |cMax| := (le_abs_self cMax).trans (le_max_right _ _)
    nlinarith [abs_nonneg cMax, le_max_right |cMin| |cMax|]

lemma sum_busInvLower_le [Fintype B] {G : DistributionGrid B L T R} {x : InvestmentPlan B}
    (hx : IsInvestmentFeasible G x) : (∑ i : B, busInvLower G i) ≤ totalInvCost G x := by
  rw [isInvestmentFeasible_iff] at hx; rcases hx with ⟨hnuPv, hnuBat, hgamPv, -, hgamBat, -⟩
  rw [totalInvCost_eq]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have b1 := neg_abs_mul_le_of_abs_le (c := G.pvMargCost i)
    (abs_gamma_le_of_binary (hnuPv i).nonneg (hnuPv i).le_one (hgamPv i).1 (hgamPv i).2)
  have b2 := (mul_mem_Icc_of_nonneg_le (c := G.pvInstCost i) (hnuPv i).nonneg (hnuPv i).le_one).1
  have b3 := neg_abs_mul_le_of_abs_le (c := G.batMargCost i)
    (abs_gamma_le_of_binary (hnuBat i).nonneg (hnuBat i).le_one (hgamBat i).1 (hgamBat i).2)
  have b4 := (mul_mem_Icc_of_nonneg_le (c := G.batInstCost i) (hnuBat i).nonneg (hnuBat i).le_one).1
  rw [busInvCost_apply, mul_comm (x.gammaPv i), mul_comm (x.nuPv i),
    mul_comm (x.gammaBat i), mul_comm (x.nuBat i)]; dsimp only [busInvLower]; linarith

section RecourseDefs
variable [Fintype B] [Fintype L] [DecidableEq B]

/-- Second-stage MILP recourse value function `Q(x)`. -/
noncomputable def milpRecourse (G : DistributionGrid B L T R) (x : InvestmentPlan B) : ℝ :=
  sInf { z : ℝ | ∃ y, IsDispatchFeasible G x y ∧ totalOpCost G y = z }
theorem milpRecourse_def (G : DistributionGrid B L T R) (x : InvestmentPlan B) :
    milpRecourse G x = sInf { z : ℝ | ∃ y, IsDispatchFeasible G x y ∧ totalOpCost G y = z } := rfl
@[simp, grind =] theorem milpRecourse_eq (G : DistributionGrid B L T R) (x : InvestmentPlan B) :
    milpRecourse G x = sInf { z : ℝ | ∃ y, IsDispatchFeasible G x y ∧ totalOpCost G y = z } := rfl

/-- Any MILP-feasible dispatch schedule upper-bounds `milpRecourse G x`. -/
theorem milpRecourse_le {G : DistributionGrid B L T R} {x : InvestmentPlan B}
    {y : DispatchSchedule B L T}
    (hBdd : BddBelow { z : ℝ | ∃ y', IsDispatchFeasible G x y' ∧ totalOpCost G y' = z })
    (hy : IsDispatchFeasible G x y) : milpRecourse G x ≤ totalOpCost G y :=
  csInf_le hBdd ⟨y, hy, rfl⟩

/-- Any uniform lower bound on `totalOpCost G y` over nonempty MILP schedules bounds `milpRecourse`.
-/
theorem le_milpRecourse {G : DistributionGrid B L T R} {x : InvestmentPlan B} {m : ℝ}
    (hNe : { y | IsDispatchFeasible G x y }.Nonempty)
    (hLe : ∀ y, IsDispatchFeasible G x y → m ≤ totalOpCost G y) : m ≤ milpRecourse G x :=
  le_csInf (let ⟨y, hy⟩ := hNe; ⟨totalOpCost G y, y, hy, rfl⟩) (fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ hLe y hy)

/-- Second-stage fixed-`w` LP recourse value function. -/
noncomputable def lpRecourse (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) : ℝ :=
  sInf { z : ℝ | ∃ y, IsContinuousDispatchFeasible G x y ∧ y.w = w ∧ totalOpCost G y = z }
theorem lpRecourse_def (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    lpRecourse G x w = sInf { z : ℝ |
      ∃ y, IsContinuousDispatchFeasible G x y ∧ y.w = w ∧ totalOpCost G y = z } := rfl
@[simp, grind =] theorem lpRecourse_eq (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) : lpRecourse G x w = sInf { z : ℝ |
      ∃ y, IsContinuousDispatchFeasible G x y ∧ y.w = w ∧ totalOpCost G y = z } := rfl

/-- Any continuous-feasible dispatch schedule with `y.w = w` upper-bounds `lpRecourse G x w`. -/
theorem lpRecourse_le {G : DistributionGrid B L T R} {x : InvestmentPlan B} {w : B → Fin T → ℝ}
    {y : DispatchSchedule B L T} (hBdd : BddBelow { z : ℝ | ∃ y',
      IsContinuousDispatchFeasible G x y' ∧ y'.w = w ∧ totalOpCost G y' = z })
    (hy : IsContinuousDispatchFeasible G x y) (hw : y.w = w) : lpRecourse G x w ≤ totalOpCost G y :=
  csInf_le hBdd ⟨y, hy, hw, rfl⟩

/-- Any uniform lower bound on `totalOpCost G y` over nonempty LP schedules bounds `lpRecourse`. -/
theorem le_lpRecourse {G : DistributionGrid B L T R} {x : InvestmentPlan B} {w : B → Fin T → ℝ}
    {m : ℝ} (hNe : { y | IsContinuousDispatchFeasible G x y ∧ y.w = w }.Nonempty)
    (hLe : ∀ y, IsContinuousDispatchFeasible G x y → y.w = w → m ≤ totalOpCost G y) :
    m ≤ lpRecourse G x w :=
  le_csInf (let ⟨y, hy, hw⟩ := hNe; ⟨totalOpCost G y, y, hy, hw, rfl⟩)
    (fun _ ⟨y, hy, hw, hEq⟩ ↦ hEq ▸ hLe y hy hw)

/-- Deterministic optimal value under fixed-`w` LP second-stage recourse with binary `w`, guarded
by operational recourse feasibility (`∃ y, IsContinuousDispatchFeasible G x y ∧ y.w = w`). -/
noncomputable def detLpOptimalValue (G : DistributionGrid B L T R) : ℝ :=
  sInf { z : ℝ | ∃ x w, IsInvestmentFeasible G x ∧ (∀ i t, Optimization.IsBinary (w i t)) ∧
    (∃ y, IsContinuousDispatchFeasible G x y ∧ y.w = w) ∧ totalInvCost G x + lpRecourse G x w = z }
theorem detLpOptimalValue_def (G : DistributionGrid B L T R) : detLpOptimalValue G =
    sInf { z : ℝ | ∃ x w, IsInvestmentFeasible G x ∧ (∀ i t, Optimization.IsBinary (w i t)) ∧
      (∃ y, IsContinuousDispatchFeasible G x y ∧ y.w = w) ∧
      totalInvCost G x + lpRecourse G x w = z } := rfl
@[simp, grind =] theorem detLpOptimalValue_eq (G : DistributionGrid B L T R) :
    detLpOptimalValue G = sInf { z : ℝ | ∃ x w, IsInvestmentFeasible G x ∧
      (∀ i t, Optimization.IsBinary (w i t)) ∧
      (∃ y, IsContinuousDispatchFeasible G x y ∧ y.w = w) ∧
      totalInvCost G x + lpRecourse G x w = z } := rfl

lemma totalOpCost_mem_Icc_of_abs_le {G G' : DistributionGrid B L T R}
    {x : InvestmentPlan B} {y : DispatchSchedule B L T} (hy : IsContinuousDispatchFeasible G' x y)
    (hPrice : G'.gridPrice = G.gridPrice) (hPvOp : G'.pvOpCost = G.pvOpCost)
    (hBatOp : G'.batOpCost = G.batOpCost) (hPgMax : G'.genPmax = G.genPmax)
    (hBatMax : G'.maxBatPower = G.maxBatPower) {pvAbs : Fin T → ℝ}
    (hpv : ∀ t, |G'.pvAvail t| ≤ pvAbs t) {gamMax : ℝ} (hgam : ∀ i, |x.gammaPv i| ≤ gamMax)
    (hnu : ∀ i, 0 ≤ x.nuBat i ∧ x.nuBat i ≤ 1) :
    (∑ i : B, ∑ t : Fin T, pvCapBound G pvAbs gamMax i t) ≤ totalOpCost G' y ∧
      totalOpCost G' y ≤ ∑ i : B, ∑ t : Fin T, pvCapUpper G pvAbs gamMax i t := by
  rw [isContinuousDispatchFeasible_iff] at hy; rcases hy with
    ⟨_, _, hpg, _, _, _, _, _, _, hpvLim, _, _, _, _, hds, _, hpg0, hpv0, _, hds0, _, hw01⟩
  rw [totalOpCost_eq]; have hterm : ∀ i t, pvCapBound G pvAbs gamMax i t ≤ slotOpCost G' y i t ∧
      slotOpCost G' y i t ≤ pvCapUpper G pvAbs gamMax i t := fun i t ↦ by
    rw [slotOpCost_apply, hPrice, hPvOp, hBatOp]
    have h1 := mul_mem_Icc_of_nonneg_le (c := G.gridPrice i t) (hpg0 i t) (hPgMax ▸ hpg i t)
    have hpvLe : y.pv i t ≤ pvAbs t * gamMax :=
      (hpvLim i t).trans ((le_abs_self (G'.pvAvail t * x.gammaPv i)).trans
        ((abs_mul (G'.pvAvail t) (x.gammaPv i)).symm ▸ mul_le_mul (hpv t) (hgam i)
          (abs_nonneg (x.gammaPv i)) ((abs_nonneg (G'.pvAvail t)).trans (hpv t))))
    have h2 := mul_mem_Icc_of_nonneg_le (c := G.pvOpCost) (hpv0 i t) hpvLe
    have hdsLe : y.ds i t ≤ max 0 G.maxBatPower - min 0 G.maxBatPower := by
      have hds' := hBatMax ▸ hds i t; have hwB := (mul_mem_Icc_of_nonneg_le (c := G.maxBatPower)
        (sub_nonneg.mpr (hw01 i t).2) (sub_le_self 1 (hw01 i t).1)).2
      have hnuB := (mul_mem_Icc_of_nonneg_le (c := G.maxBatPower)
        (sub_nonneg.mpr (hnu i).2) (sub_le_self 1 (hnu i).1)).1
      rw [mul_one] at hwB hnuB; linarith
    have h3 := mul_mem_Icc_of_nonneg_le (c := G.batOpCost) (hds0 i t) hdsLe
    exact ⟨add_le_add (add_le_add h1.1 h2.1) h3.1, add_le_add (add_le_add h1.2 h2.2) h3.2⟩
  exact ⟨Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ (hterm i t).1,
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ (hterm i t).2⟩

lemma recourse_mem_Icc_of_inv {G G' : DistributionGrid B L T R}
    {x : InvestmentPlan B} (hx : IsInvestmentFeasible G x) (w : B → Fin T → ℝ)
    (hPrice : G'.gridPrice = G.gridPrice) (hPvOp : G'.pvOpCost = G.pvOpCost)
    (hBatOp : G'.batOpCost = G.batOpCost) (hPgMax : G'.genPmax = G.genPmax)
    (hBatMax : G'.maxBatPower = G.maxBatPower) {pvAbs : Fin T → ℝ}
    (hpv : ∀ t, |G'.pvAvail t| ≤ pvAbs t) :
    let gamMax := max |G.capMin| |G.capMax|
    (min 0 (∑ i : B, ∑ t : Fin T, pvCapBound G pvAbs gamMax i t) ≤ milpRecourse G' x ∧
      milpRecourse G' x ≤ max 0 (∑ i : B, ∑ t : Fin T, pvCapUpper G pvAbs gamMax i t)) ∧
    (min 0 (∑ i : B, ∑ t : Fin T, pvCapBound G pvAbs gamMax i t) ≤ lpRecourse G' x w ∧
      lpRecourse G' x w ≤ max 0 (∑ i : B, ∑ t : Fin T, pvCapUpper G pvAbs gamMax i t)) := by
  intro gamMax; rw [isInvestmentFeasible_iff] at hx; rcases hx with ⟨hnuPv, hnuBat, hgamPv, _⟩
  have hgam : ∀ i, |x.gammaPv i| ≤ gamMax := fun i ↦
    abs_gamma_le_of_binary (hnuPv i).nonneg (hnuPv i).le_one (hgamPv i).1 (hgamPv i).2
  have hnu : ∀ i, 0 ≤ x.nuBat i ∧ x.nuBat i ≤ 1 := fun i ↦ ⟨(hnuBat i).nonneg, (hnuBat i).le_one⟩
  refine ⟨milpRecourse_eq G' x ▸ sInf_mem_Icc_of_forall_mem_Icc fun _ ⟨y, hy, hEq⟩ ↦
      hEq ▸ totalOpCost_mem_Icc_of_abs_le ((isDispatchFeasible_iff G' x y).mp hy).1
        hPrice hPvOp hBatOp hPgMax hBatMax hpv hgam hnu,
    lpRecourse_eq G' x w ▸ sInf_mem_Icc_of_forall_mem_Icc fun _ ⟨_, hy, _, hEq⟩ ↦
      hEq ▸ totalOpCost_mem_Icc_of_abs_le hy hPrice hPvOp hBatOp hPgMax hBatMax hpv hgam hnu⟩

private lemma totalOpCost_bddBelow (G : DistributionGrid B L T R) (x : InvestmentPlan B) :
    ∃ m : ℝ, ∀ y, IsContinuousDispatchFeasible G x y → m ≤ totalOpCost G y := by
  refine ⟨∑ i : B, ∑ t : Fin T, (min 0 (G.gridPrice i t) * G.genPmax i +
    min 0 G.pvOpCost * (G.pvAvail t * x.gammaPv i) +
    min 0 G.batOpCost * (max 0 G.maxBatPower - G.maxBatPower * (1 - x.nuBat i))), fun y hy ↦ ?_⟩
  rw [isContinuousDispatchFeasible_iff] at hy; rcases hy with
    ⟨_, _, hpg, _, _, _, _, _, _, hpvLim, _, _, _, _, hds, _, hpg0, hpv0, _, hds0, _, hw01⟩
  rw [totalOpCost_eq]; refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
  rw [slotOpCost_apply]
  have hdsLe : y.ds i t ≤ max 0 G.maxBatPower - G.maxBatPower * (1 - x.nuBat i) :=
    (hds i t).trans (sub_le_sub_right ((mul_mem_Icc_of_nonneg_le (c := G.maxBatPower)
      (sub_nonneg.mpr (hw01 i t).2) (sub_le_self 1 (hw01 i t).1)).2.trans_eq (mul_one _))
      (G.maxBatPower * (1 - x.nuBat i)))
  exact add_le_add (add_le_add (mul_mem_Icc_of_nonneg_le (c := G.gridPrice i t) (hpg0 i t)
    (hpg i t)).1 (mul_mem_Icc_of_nonneg_le (c := G.pvOpCost) (hpv0 i t) (hpvLim i t)).1)
    (mul_mem_Icc_of_nonneg_le (c := G.batOpCost) (hds0 i t) hdsLe).1

lemma bddBelow_lpRecourse_set (G : DistributionGrid B L T R) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) : BddBelow { z : ℝ |
      ∃ y, IsContinuousDispatchFeasible G x y ∧ y.w = w ∧ totalOpCost G y = z } :=
  let ⟨m, hm⟩ := totalOpCost_bddBelow G x; ⟨m, fun _ ⟨y, hy, _, hEq⟩ ↦ hEq ▸ hm y hy⟩

lemma bddBelow_milpRecourse_set (G : DistributionGrid B L T R) (x : InvestmentPlan B) :
    BddBelow { z : ℝ | ∃ y, IsDispatchFeasible G x y ∧ totalOpCost G y = z } :=
  let ⟨m, hm⟩ := totalOpCost_bddBelow G x
  ⟨m, fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ hm y ((isDispatchFeasible_iff G x y).mp hy).1⟩

private lemma bddBelow_detFeasible_set (G : DistributionGrid B L T R) :
    BddBelow { z : ℝ | ∃ x y, IsDetFeasible G x y ∧ detObj G x y = z } := by
  refine ⟨(∑ i : B, busInvLower G i) + ∑ i : B, ∑ t : Fin T,
    pvCapBound G (fun t ↦ |G.pvAvail t|) (max |G.capMin| |G.capMax|) i t, ?_⟩
  rintro z ⟨x, y, hxy, rfl⟩; rw [isDetFeasible_iff, isDispatchFeasible_iff] at hxy; rw [detObj_eq]
  have hop := (totalOpCost_mem_Icc_of_abs_le hxy.2.1 rfl rfl rfl rfl rfl (fun _ ↦ le_refl _)
    (fun i ↦ abs_gamma_le_of_binary (hxy.1.1 i).nonneg (hxy.1.1 i).le_one
      (hxy.1.2.2.1 i).1 (hxy.1.2.2.1 i).2)
    (fun i ↦ ⟨(hxy.1.2.1 i).nonneg, (hxy.1.2.1 i).le_one⟩)).1
  linarith [sum_busInvLower_le hxy.1]

/-- Exact equality of `detLpOptimalValue G` and `detOptimalValue G`. -/
theorem detLpOptimalValue_eq_detOptimalValue (G : DistributionGrid B L T R) :
    detLpOptimalValue G = detOptimalValue G := by
  let Sdet : Set ℝ := { z : ℝ | ∃ x y, IsDetFeasible G x y ∧ detObj G x y = z }
  let Slp : Set ℝ := { z : ℝ | ∃ x w, IsInvestmentFeasible G x ∧
    (∀ i t, Optimization.IsBinary (w i t)) ∧
    (∃ y, IsContinuousDispatchFeasible G x y ∧ y.w = w) ∧
    totalInvCost G x + lpRecourse G x w = z }
  change sInf Slp = sInf Sdet
  by_cases hNe : Sdet.Nonempty
  · obtain ⟨_, x₀, y₀, ⟨hx₀, hy₀, hbin₀⟩, rfl⟩ := hNe
    have hBddDet : BddBelow Sdet := bddBelow_detFeasible_set G
    have hBddLp : BddBelow Slp := by
      obtain ⟨m, hm⟩ := hBddDet; refine ⟨m, fun z ⟨x, w, hx, hbin, hRec, hEq⟩ ↦ hEq ▸ ?_⟩
      have hLe : m - totalInvCost G x ≤ lpRecourse G x w :=
        le_lpRecourse hRec fun y hy hyw ↦ by
          have hm' := hm ⟨x, y, ⟨hx, hy, fun i t ↦ hyw ▸ hbin i t⟩, rfl⟩
          rw [detObj_eq] at hm'; linarith
      linarith
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨detObj G x₀ y₀, x₀, y₀, ⟨hx₀, hy₀, hbin₀⟩, rfl⟩
        fun z ⟨x, y, ⟨hx, hy, hbin⟩, hEq⟩ ↦ hEq ▸ ?_
      rw [detObj_eq]
      linarith [csInf_le hBddLp ⟨x, y.w, hx, hbin, ⟨y, hy, rfl⟩, rfl⟩,
        lpRecourse_le (bddBelow_lpRecourse_set G x y.w) hy rfl]
    · refine le_csInf ⟨_, x₀, y₀.w, hx₀, hbin₀, ⟨y₀, hy₀, rfl⟩, rfl⟩
        fun z ⟨x, w, hx, hbin, hRec, hEq⟩ ↦ hEq ▸ ?_
      have hLe : sInf Sdet - totalInvCost G x ≤ lpRecourse G x w :=
        le_lpRecourse hRec fun y hy hyw ↦ by
          have hcs := csInf_le hBddDet ⟨x, y, ⟨hx, hy, fun i t ↦ hyw ▸ hbin i t⟩, rfl⟩
          rw [detObj_eq] at hcs; linarith
      linarith
  · have hEmptyDet : Sdet = ∅ := Set.not_nonempty_iff_eq_empty.mp hNe
    have hEmptyLp : Slp = ∅ := by
      ext z; simp only [Slp, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      rintro x w hx hbin ⟨y, hy, rfl⟩ _
      exact hNe ⟨detObj G x y, x, y, ⟨hx, hy, hbin⟩, rfl⟩
    rw [hEmptyLp, hEmptyDet]

/-- Equivalence of `detOptimalValue G` with minimizing `totalInvCost G x + milpRecourse G x`
over investment-feasible plans `x` admitting a feasible operational dispatch. -/
theorem detOptimalValue_eq_sInf_milpRecourse (G : DistributionGrid B L T R) :
    detOptimalValue G = sInf { z : ℝ | ∃ x : InvestmentPlan B,
      IsInvestmentFeasible G x ∧ (∃ y, IsDispatchFeasible G x y) ∧
      totalInvCost G x + milpRecourse G x = z } := by
  let Sdet : Set ℝ := { z : ℝ | ∃ x y, IsDetFeasible G x y ∧ detObj G x y = z }
  let Srec : Set ℝ := { z : ℝ | ∃ x : InvestmentPlan B,
    IsInvestmentFeasible G x ∧ (∃ y, IsDispatchFeasible G x y) ∧
    totalInvCost G x + milpRecourse G x = z }
  change sInf Sdet = sInf Srec
  by_cases hNe : Sdet.Nonempty
  · obtain ⟨_, x₀, y₀, ⟨hx₀, hy₀⟩, rfl⟩ := hNe
    have hBddDet : BddBelow Sdet := bddBelow_detFeasible_set G
    have hBddRec : BddBelow Srec := by
      obtain ⟨m, hm⟩ := hBddDet; refine ⟨m, fun z ⟨x, hx, hRec, hEq⟩ ↦ hEq ▸ ?_⟩
      have hLeY : m - totalInvCost G x ≤ milpRecourse G x := le_milpRecourse hRec fun y hy ↦ by
        have hm' := hm ⟨x, y, ⟨hx, hy⟩, rfl⟩; rw [detObj_eq] at hm'; linarith
      linarith
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨totalInvCost G x₀ + milpRecourse G x₀, x₀, hx₀, ⟨y₀, hy₀⟩, rfl⟩
        fun z ⟨x, hx, hRec, hEq⟩ ↦ hEq ▸ ?_
      have hLe : sInf Sdet - totalInvCost G x ≤ milpRecourse G x :=
        le_milpRecourse hRec fun y hy ↦ by
          have hcs := csInf_le hBddDet ⟨x, y, ⟨hx, hy⟩, rfl⟩; rw [detObj_eq] at hcs; linarith
      linarith
    · refine le_csInf ⟨detObj G x₀ y₀, x₀, y₀, ⟨hx₀, hy₀⟩, rfl⟩ fun z ⟨x, y, hxy, hEq⟩ ↦ hEq ▸ ?_
      rw [isDetFeasible_iff] at hxy; rw [detObj_eq]
      linarith [csInf_le hBddRec ⟨x, hxy.1, ⟨y, hxy.2⟩, rfl⟩,
        milpRecourse_le (bddBelow_milpRecourse_set G x) hxy.2]
  · have hEmptyDet : Sdet = ∅ := Set.not_nonempty_iff_eq_empty.mp hNe
    have hEmptyRec : Srec = ∅ := by
      ext z; simp only [Srec, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      rintro x hx ⟨y, hy⟩ _
      exact hNe ⟨detObj G x y, x, y, ⟨hx, hy⟩, rfl⟩
    rw [hEmptyDet, hEmptyRec]

end RecourseDefs

section TssoFeasibleDef
variable [Fintype B] [Fintype L] [DecidableEq B]
  (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)

/-- First-stage investment feasibility with relatively complete scenario MILP recourse for TSSO. -/
def IsTssoFeasible (x : InvestmentPlan B) : Prop :=
  IsInvestmentFeasible G x ∧ ∀ s : S, ∃ y, IsDispatchFeasible (G.withScenario sc s) x y
theorem isTssoFeasible_def (x : InvestmentPlan B) : IsTssoFeasible G sc x =
    (IsInvestmentFeasible G x ∧ ∀ s : S, ∃ y, IsDispatchFeasible (G.withScenario sc s) x y) := rfl
@[simp, grind =] theorem isTssoFeasible_iff (x : InvestmentPlan B) : IsTssoFeasible G sc x ↔
    IsInvestmentFeasible G x ∧ ∀ s : S, ∃ y, IsDispatchFeasible (G.withScenario sc s) x y :=
  Iff.rfl

end TssoFeasibleDef

section TssoDefs
variable [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
  (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)

/-- Two-Stage Stochastic Optimization (TSSO) total objective. -/
noncomputable def tssoObj (x : InvestmentPlan B) : ℝ :=
  totalInvCost G x + ∑ s : S, sc.prob s * milpRecourse (G.withScenario sc s) x
theorem tssoObj_def (x : InvestmentPlan B) : tssoObj G sc x =
    totalInvCost G x + ∑ s : S, sc.prob s * milpRecourse (G.withScenario sc s) x := rfl
@[simp, grind =] theorem tssoObj_apply (x : InvestmentPlan B) : tssoObj G sc x =
    totalInvCost G x + ∑ s : S, sc.prob s * milpRecourse (G.withScenario sc s) x := rfl

/-- Optimal objective value of the Two-Stage Stochastic Optimization (TSSO) problem, guarded by
scenario recourse feasibility `IsTssoFeasible G sc x`. -/
noncomputable def tssoVal : ℝ := sInf { z : ℝ | ∃ x, IsTssoFeasible G sc x ∧ tssoObj G sc x = z }
theorem tssoVal_def :
    tssoVal G sc = sInf { z : ℝ | ∃ x, IsTssoFeasible G sc x ∧ tssoObj G sc x = z } := rfl
@[simp, grind =] theorem tssoVal_eq :
    tssoVal G sc = sInf { z : ℝ | ∃ x, IsTssoFeasible G sc x ∧ tssoObj G sc x = z } := rfl

/-- Bridge expressing `tssoObj G sc x` via `Optimization.twoStageObjective`. -/
theorem tssoObj_eq_twoStageObjective (x : InvestmentPlan B) :
    tssoObj G sc x = Optimization.twoStageObjective (totalInvCost G) sc.prob
      (fun s x' ↦ milpRecourse (G.withScenario sc s) x') x := by
  rw [tssoObj_apply, Optimization.twoStageObjective_apply]

/-- Bridge expressing `tssoVal G sc` via `Optimization.recourseOptVal` over `{x | IsTssoFeasible}`.
-/
theorem tssoVal_eq_recourseOptVal (hw : Optimization.IsProbWeights sc.prob) :
    tssoVal G sc = Optimization.recourseOptVal { x | IsTssoFeasible G sc x } sc.prob
      (fun s x ↦ totalInvCost G x + milpRecourse (G.withScenario sc s) x) := by
  rw [tssoVal_eq, Optimization.recourseOptVal_apply]; congr 1; ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image, tssoObj_eq_twoStageObjective,
    Optimization.twoStageObjective_eq_recourseObjective (totalInvCost G) hw]

/-- Perfect Information (PI) expected deterministic optimal value across scenarios `sc`. -/
noncomputable def piVal : ℝ := ∑ s : S, sc.prob s * detOptimalValue (G.withScenario sc s)
theorem piVal_def : piVal G sc = ∑ s : S, sc.prob s * detOptimalValue (G.withScenario sc s) := rfl
@[simp, grind =] theorem piVal_apply :
    piVal G sc = ∑ s : S, sc.prob s * detOptimalValue (G.withScenario sc s) := rfl

/-- Unconditional scenario-sum representation of `piVal G sc` via `milpRecourse`. -/
theorem piVal_eq_sum_sInf_milpRecourse :
    piVal G sc = ∑ s : S, sc.prob s * sInf { z : ℝ | ∃ x : InvestmentPlan B,
      IsInvestmentFeasible G x ∧ (∃ y, IsDispatchFeasible (G.withScenario sc s) x y) ∧
      totalInvCost G x + milpRecourse (G.withScenario sc s) x = z } := by
  rw [piVal_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; congr 1
  rw [detOptimalValue_eq_sInf_milpRecourse (G.withScenario sc s)]
  simp only [isInvestmentFeasible_withScenario_iff, totalInvCost_withScenario_eq]

/-- Bridge expressing `piVal G sc` via `Optimization.waitAndSeeWithCostVal` when every
investment-feasible plan admits scenario operational recourse. -/
theorem piVal_eq_waitAndSeeWithCostVal
    (hRec : ∀ (s : S) (x : InvestmentPlan B), IsInvestmentFeasible G x →
      ∃ y, IsDispatchFeasible (G.withScenario sc s) x y) :
    piVal G sc = Optimization.waitAndSeeWithCostVal
      { x | IsInvestmentFeasible G x } (totalInvCost G) sc.prob
      (fun s x ↦ milpRecourse (G.withScenario sc s) x) := by
  rw [piVal_eq_sum_sInf_milpRecourse G sc, Optimization.waitAndSeeWithCostVal_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; congr 1; congr 1; ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, _, hEq⟩ ↦ ⟨x, hx, hEq⟩, fun ⟨x, hx, hEq⟩ ↦ ⟨x, hx, hRec s x hx, hEq⟩⟩

/-- Perfect Information lower bound (`PI ≤ TSSO`): `piVal G sc ≤ tssoVal G sc` whenever at least
one TSSO-feasible investment plan exists. -/
theorem piVal_le_tssoVal (hw : Optimization.IsProbWeights sc.prob)
    (hNe : ∃ x : InvestmentPlan B, IsTssoFeasible G sc x) : piVal G sc ≤ tssoVal G sc := by
  obtain ⟨x₀, hx₀⟩ := hNe
  rw [tssoVal_eq]
  refine le_csInf ⟨tssoObj G sc x₀, x₀, hx₀, rfl⟩ fun z ⟨x, hx, hEq⟩ ↦ hEq ▸ ?_
  rw [piVal_apply, tssoObj_apply]
  have hInvEq : totalInvCost G x = ∑ s : S, sc.prob s * totalInvCost G x := by
    rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]
  rw [hInvEq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg s)
  rw [detOptimalValue_eq_sInf_milpRecourse (G.withScenario sc s)]
  have hBddS : BddBelow { z : ℝ | ∃ x' : InvestmentPlan B,
      IsInvestmentFeasible (G.withScenario sc s) x' ∧
      (∃ y, IsDispatchFeasible (G.withScenario sc s) x' y) ∧
      totalInvCost (G.withScenario sc s) x' + milpRecourse (G.withScenario sc s) x' = z } := by
    obtain ⟨m, hm⟩ := bddBelow_detFeasible_set (G.withScenario sc s)
    refine ⟨m, fun z' ⟨x', hx', hRec', hEq'⟩ ↦ hEq' ▸ ?_⟩
    have hLe : m - totalInvCost (G.withScenario sc s) x' ≤
        milpRecourse (G.withScenario sc s) x' :=
      le_milpRecourse hRec' fun y hy ↦ by
        have hm' := hm ⟨x', y, ⟨hx', hy⟩, rfl⟩; rw [detObj_eq] at hm'; linarith
    linarith
  exact csInf_le hBddS ⟨x, (isInvestmentFeasible_withScenario_iff G sc s x).mpr hx.1, hx.2 s,
    by rw [totalInvCost_withScenario_eq]⟩

end TssoDefs

section SroObjDefs
variable [Fintype B] (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (βpl βpv : ℝ)

/-- Single-Stage Robust Optimization (SRO) worst-case MILP objective. -/
noncomputable def sroObj (x : InvestmentPlan B) (y : DispatchSchedule B L T) : ℝ :=
  sSup ((fun u ↦ detObj (G.withLoadsAndPv u.pl u.pv) x y) '' decomposedBudgetedSet U βpl βpv)
theorem sroObj_def (x : InvestmentPlan B) (y : DispatchSchedule B L T) : sroObj G U βpl βpv x y =
    sSup ((fun u ↦ detObj (G.withLoadsAndPv u.pl u.pv) x y) '' decomposedBudgetedSet U βpl βpv) :=
  rfl
@[simp, grind =] theorem sroObj_apply (x : InvestmentPlan B) (y : DispatchSchedule B L T) :
    sroObj G U βpl βpv x y =
      sSup ((fun u ↦ detObj (G.withLoadsAndPv u.pl u.pv) x y) '' decomposedBudgetedSet U βpl βpv) :=
  rfl

/-- Single-Stage Robust Optimization (SRO) LP-recourse worst-case objective over `(x, w, z)`. -/
noncomputable def sroLpObj (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (z : ContinuousDispatch B L T) : ℝ :=
  sSup ((fun u ↦ detObj (G.withLoadsAndPv u.pl u.pv) x (DispatchSchedule.ofContinuous w z)) ''
    decomposedBudgetedSet U βpl βpv)
theorem sroLpObj_def (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (z : ContinuousDispatch B L T) : sroLpObj G U βpl βpv x w z =
    sSup ((fun u ↦ detObj (G.withLoadsAndPv u.pl u.pv) x (DispatchSchedule.ofContinuous w z)) ''
      decomposedBudgetedSet U βpl βpv) := rfl
@[simp, grind =] theorem sroLpObj_apply (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (z : ContinuousDispatch B L T) : sroLpObj G U βpl βpv x w z =
    sSup ((fun u ↦ detObj (G.withLoadsAndPv u.pl u.pv) x (DispatchSchedule.ofContinuous w z)) ''
      decomposedBudgetedSet U βpl βpv) := rfl

end SroObjDefs

section AroDefs
variable [Fintype B] [Fintype L] [DecidableEq B]
  (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (βpl βpv : ℝ)

/-- Single-Stage Robust Optimization (SRO) MILP feasibility. -/
def IsSroFeasible (x : InvestmentPlan B) (y : DispatchSchedule B L T) : Prop :=
  IsInvestmentFeasible G x ∧ ∀ u ∈ decomposedBudgetedSet U βpl βpv,
    IsDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y
theorem isSroFeasible_def (x : InvestmentPlan B) (y : DispatchSchedule B L T) :
    IsSroFeasible G U βpl βpv x y = (IsInvestmentFeasible G x ∧ ∀ u ∈
      decomposedBudgetedSet U βpl βpv, IsDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y) := rfl
@[simp, grind =] theorem isSroFeasible_iff (x : InvestmentPlan B) (y : DispatchSchedule B L T) :
    IsSroFeasible G U βpl βpv x y ↔ IsInvestmentFeasible G x ∧ ∀ u ∈
      decomposedBudgetedSet U βpl βpv, IsDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y :=
  Iff.rfl

/-- Optimal objective value of the Single-Stage Robust Optimization (SRO) MILP model. -/
noncomputable def sroVal : ℝ :=
  sInf { z : ℝ | ∃ x y, IsSroFeasible G U βpl βpv x y ∧ sroObj G U βpl βpv x y = z }
theorem sroVal_def : sroVal G U βpl βpv =
    sInf { z : ℝ | ∃ x y, IsSroFeasible G U βpl βpv x y ∧ sroObj G U βpl βpv x y = z } := rfl
@[simp, grind =] theorem sroVal_eq : sroVal G U βpl βpv =
    sInf { z : ℝ | ∃ x y, IsSroFeasible G U βpl βpv x y ∧ sroObj G U βpl βpv x y = z } := rfl

/-- Single-Stage Robust Optimization (SRO) LP-recourse feasibility over `(x, w, z)`. -/
def IsSroLpFeasible (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (z : ContinuousDispatch B L T) : Prop :=
  IsInvestmentFeasible G x ∧ (∀ i t, Optimization.IsBinary (w i t)) ∧
    ∀ u ∈ decomposedBudgetedSet U βpl βpv, IsContinuousDispatchFeasible
      (G.withLoadsAndPv u.pl u.pv) x (DispatchSchedule.ofContinuous w z)
theorem isSroLpFeasible_def (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (z : ContinuousDispatch B L T) : IsSroLpFeasible G U βpl βpv x w z =
    (IsInvestmentFeasible G x ∧ (∀ i t, Optimization.IsBinary (w i t)) ∧ ∀ u ∈
      decomposedBudgetedSet U βpl βpv, IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv)
        x (DispatchSchedule.ofContinuous w z)) := rfl
@[simp, grind =] theorem isSroLpFeasible_iff (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (z : ContinuousDispatch B L T) : IsSroLpFeasible G U βpl βpv x w z ↔
    IsInvestmentFeasible G x ∧ (∀ i t, Optimization.IsBinary (w i t)) ∧ ∀ u ∈
      decomposedBudgetedSet U βpl βpv, IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv)
        x (DispatchSchedule.ofContinuous w z) := Iff.rfl

/-- Optimal objective value of the Single-Stage Robust Optimization (SRO) LP-recourse model. -/
noncomputable def sroLpVal : ℝ :=
  sInf { r : ℝ | ∃ x w z, IsSroLpFeasible G U βpl βpv x w z ∧ sroLpObj G U βpl βpv x w z = r }
theorem sroLpVal_def : sroLpVal G U βpl βpv = sInf { r : ℝ | ∃ x w z,
    IsSroLpFeasible G U βpl βpv x w z ∧ sroLpObj G U βpl βpv x w z = r } := rfl
@[simp, grind =] theorem sroLpVal_eq : sroLpVal G U βpl βpv = sInf { r : ℝ | ∃ x w z,
    IsSroLpFeasible G U βpl βpv x w z ∧ sroLpObj G U βpl βpv x w z = r } := rfl

/-- First-stage investment feasibility with relatively complete MILP recourse across
`decomposedBudgetedSet U βpl βpv` for ARO. -/
def IsAroFeasible (x : InvestmentPlan B) : Prop :=
  IsInvestmentFeasible G x ∧ ∀ u ∈ decomposedBudgetedSet U βpl βpv,
    ∃ y, IsDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y
theorem isAroFeasible_def (x : InvestmentPlan B) : IsAroFeasible G U βpl βpv x =
    (IsInvestmentFeasible G x ∧ ∀ u ∈ decomposedBudgetedSet U βpl βpv,
      ∃ y, IsDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y) := rfl
@[simp, grind =] theorem isAroFeasible_iff (x : InvestmentPlan B) : IsAroFeasible G U βpl βpv x ↔
    IsInvestmentFeasible G x ∧ ∀ u ∈ decomposedBudgetedSet U βpl βpv,
      ∃ y, IsDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y := Iff.rfl

/-- Adaptive Robust Optimization (ARO) worst-case MILP recourse. -/
noncomputable def aroRecourse (x : InvestmentPlan B) : ℝ :=
  sSup ((fun u ↦ milpRecourse (G.withLoadsAndPv u.pl u.pv) x) '' decomposedBudgetedSet U βpl βpv)
theorem aroRecourse_def (x : InvestmentPlan B) : aroRecourse G U βpl βpv x =
    sSup ((fun u ↦ milpRecourse (G.withLoadsAndPv u.pl u.pv) x) ''
      decomposedBudgetedSet U βpl βpv) := rfl
@[simp, grind =] theorem aroRecourse_apply (x : InvestmentPlan B) : aroRecourse G U βpl βpv x =
    sSup ((fun u ↦ milpRecourse (G.withLoadsAndPv u.pl u.pv) x) ''
      decomposedBudgetedSet U βpl βpv) := rfl

/-- Adaptive Robust Optimization (ARO) total MILP objective. -/
noncomputable def aroObj (x : InvestmentPlan B) : ℝ := totalInvCost G x + aroRecourse G U βpl βpv x
theorem aroObj_def (x : InvestmentPlan B) :
    aroObj G U βpl βpv x = totalInvCost G x + aroRecourse G U βpl βpv x := rfl
@[simp, grind =] theorem aroObj_apply (x : InvestmentPlan B) :
    aroObj G U βpl βpv x = totalInvCost G x + aroRecourse G U βpl βpv x := rfl

/-- Optimal objective value of the Adaptive Robust Optimization (ARO) MILP model, guarded by
robust second-stage recourse feasibility `IsAroFeasible G U βpl βpv x`. -/
noncomputable def aroVal : ℝ :=
  sInf { z : ℝ | ∃ x, IsAroFeasible G U βpl βpv x ∧ aroObj G U βpl βpv x = z }
theorem aroVal_def : aroVal G U βpl βpv =
    sInf { z : ℝ | ∃ x, IsAroFeasible G U βpl βpv x ∧ aroObj G U βpl βpv x = z } := rfl
@[simp, grind =] theorem aroVal_eq : aroVal G U βpl βpv =
    sInf { z : ℝ | ∃ x, IsAroFeasible G U βpl βpv x ∧ aroObj G U βpl βpv x = z } := rfl

/-- Master-problem domain of first-stage pairs `(x, w)` for ARO fixed-`w` LP recourse and Benders
decomposition with relatively complete LP recourse across `decomposedBudgetedSet U βpl βpv`. -/
def AroMasterDomain : Set (InvestmentPlan B × (B → Fin T → ℝ)) :=
  {p | IsInvestmentFeasible G p.1 ∧ (∀ i t, Optimization.IsBinary (p.2 i t)) ∧
    ∀ u ∈ decomposedBudgetedSet U βpl βpv,
      ∃ y : DispatchSchedule B L T,
        IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) p.1 y ∧ y.w = p.2}

@[simp, grind =] theorem mem_aroMasterDomain_iff {p : InvestmentPlan B × (B → Fin T → ℝ)} :
    p ∈ AroMasterDomain G U βpl βpv ↔
      IsInvestmentFeasible G p.1 ∧ (∀ i t, Optimization.IsBinary (p.2 i t)) ∧
      ∀ u ∈ decomposedBudgetedSet U βpl βpv,
        ∃ y : DispatchSchedule B L T,
          IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) p.1 y ∧ y.w = p.2 := Iff.rfl

/-- Adaptive Robust Optimization (ARO) worst-case fixed-`w` LP recourse. -/
noncomputable def aroLpRecourse (x : InvestmentPlan B) (w : B → Fin T → ℝ) : ℝ :=
  sSup ((fun u ↦ lpRecourse (G.withLoadsAndPv u.pl u.pv) x w) '' decomposedBudgetedSet U βpl βpv)
theorem aroLpRecourse_def (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    aroLpRecourse G U βpl βpv x w = sSup ((fun u ↦ lpRecourse (G.withLoadsAndPv u.pl u.pv) x w) ''
      decomposedBudgetedSet U βpl βpv) := rfl
@[simp, grind =] theorem aroLpRecourse_apply (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    aroLpRecourse G U βpl βpv x w = sSup ((fun u ↦ lpRecourse (G.withLoadsAndPv u.pl u.pv) x w) ''
      decomposedBudgetedSet U βpl βpv) := rfl

/-- Adaptive Robust Optimization (ARO) total fixed-`w` LP-recourse objective. -/
noncomputable def aroLpObj (x : InvestmentPlan B) (w : B → Fin T → ℝ) : ℝ :=
  totalInvCost G x + aroLpRecourse G U βpl βpv x w
theorem aroLpObj_def (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    aroLpObj G U βpl βpv x w = totalInvCost G x + aroLpRecourse G U βpl βpv x w := rfl
@[simp, grind =] theorem aroLpObj_apply (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    aroLpObj G U βpl βpv x w = totalInvCost G x + aroLpRecourse G U βpl βpv x w := rfl

/-- Optimal objective value of the Adaptive Robust Optimization (ARO) fixed-`w` LP model over
`AroMasterDomain G U βpl βpv`. -/
noncomputable def aroLpVal : ℝ :=
  sInf { z : ℝ | ∃ p ∈ AroMasterDomain G U βpl βpv, aroLpObj G U βpl βpv p.1 p.2 = z }
theorem aroLpVal_def : aroLpVal G U βpl βpv =
    sInf { z : ℝ | ∃ p ∈ AroMasterDomain G U βpl βpv, aroLpObj G U βpl βpv p.1 p.2 = z } := rfl
@[simp, grind =] theorem aroLpVal_eq : aroLpVal G U βpl βpv =
    sInf { z : ℝ | ∃ p ∈ AroMasterDomain G U βpl βpv, aroLpObj G U βpl βpv p.1 p.2 = z } := rfl

end AroDefs

section ArsoFeasibleDefs
variable [Fintype B] [Fintype L] [DecidableEq B]
  (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
  (U : ForecastDeviation B T) (βpl : ℝ)

/-- First-stage investment feasibility with relatively complete MILP recourse across
`decomposedLoadSet U βpl` and all scenarios `s : S` for ARSO. -/
def IsArsoFeasible (x : InvestmentPlan B) : Prop :=
  IsInvestmentFeasible G x ∧ ∀ pl ∈ decomposedLoadSet U βpl, ∀ s : S,
    ∃ y, IsDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y
theorem isArsoFeasible_def (x : InvestmentPlan B) : IsArsoFeasible G sc U βpl x =
    (IsInvestmentFeasible G x ∧ ∀ pl ∈ decomposedLoadSet U βpl, ∀ s : S,
      ∃ y, IsDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y) := rfl
@[simp, grind =] theorem isArsoFeasible_iff (x : InvestmentPlan B) : IsArsoFeasible G sc U βpl x ↔
    IsInvestmentFeasible G x ∧ ∀ pl ∈ decomposedLoadSet U βpl, ∀ s : S,
      ∃ y, IsDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y := Iff.rfl

/-- Master-problem domain of first-stage pairs `(x, w)` with scenario-indexed battery charging-mode
indicators `w : S → B → Fin T → ℝ` (`\widehat{w}_{i,t,s}`, Nomenclature line 221, Eq. `(18)`, and
Appendix C) for ARSO fixed-`w` LP recourse and Benders decomposition. -/
def ArsoMasterDomain : Set (InvestmentPlan B × (S → B → Fin T → ℝ)) :=
  {p | IsInvestmentFeasible G p.1 ∧ (∀ s i t, Optimization.IsBinary (p.2 s i t)) ∧
    ∀ pl ∈ decomposedLoadSet U βpl, ∀ s : S,
      ∃ y : DispatchSchedule B L T,
        IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) p.1 y ∧ y.w = p.2 s}

@[simp, grind =] theorem mem_arsoMasterDomain_iff {p : InvestmentPlan B × (S → B → Fin T → ℝ)} :
    p ∈ ArsoMasterDomain G sc U βpl ↔
      IsInvestmentFeasible G p.1 ∧ (∀ s i t, Optimization.IsBinary (p.2 s i t)) ∧
      ∀ pl ∈ decomposedLoadSet U βpl, ∀ s : S,
        ∃ y : DispatchSchedule B L T,
          IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) p.1 y ∧ y.w = p.2 s :=
  Iff.rfl

end ArsoFeasibleDefs

section ArsoDefs
variable [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
  (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
  (U : ForecastDeviation B T) (βpl : ℝ)

/-- Adaptive Robust Stochastic Optimization (ARSO) worst-case expected MILP recourse. -/
noncomputable def arsoRecourse (x : InvestmentPlan B) : ℝ :=
  sSup ((fun pl ↦ ∑ s : S, sc.prob s * milpRecourse (G.withLoadAndScenarioPv pl sc s) x) ''
    decomposedLoadSet U βpl)
theorem arsoRecourse_def (x : InvestmentPlan B) : arsoRecourse G sc U βpl x = sSup ((fun pl ↦
    ∑ s : S, sc.prob s * milpRecourse (G.withLoadAndScenarioPv pl sc s) x) ''
    decomposedLoadSet U βpl) := rfl
@[simp, grind =] theorem arsoRecourse_apply (x : InvestmentPlan B) : arsoRecourse G sc U βpl x =
    sSup ((fun pl ↦ ∑ s : S, sc.prob s * milpRecourse (G.withLoadAndScenarioPv pl sc s) x) ''
      decomposedLoadSet U βpl) := rfl

/-- Adaptive Robust Stochastic Optimization (ARSO) total MILP objective. -/
noncomputable def arsoObj (x : InvestmentPlan B) : ℝ := totalInvCost G x + arsoRecourse G sc U βpl x
theorem arsoObj_def (x : InvestmentPlan B) :
    arsoObj G sc U βpl x = totalInvCost G x + arsoRecourse G sc U βpl x := rfl
@[simp, grind =] theorem arsoObj_apply (x : InvestmentPlan B) :
    arsoObj G sc U βpl x = totalInvCost G x + arsoRecourse G sc U βpl x := rfl

/-- Optimal objective value of the Adaptive Robust Stochastic Optimization (ARSO) MILP model,
guarded by second-stage recourse feasibility `IsArsoFeasible G sc U βpl x`. -/
noncomputable def arsoVal : ℝ :=
  sInf { z : ℝ | ∃ x, IsArsoFeasible G sc U βpl x ∧ arsoObj G sc U βpl x = z }
theorem arsoVal_def : arsoVal G sc U βpl =
    sInf { z : ℝ | ∃ x, IsArsoFeasible G sc U βpl x ∧ arsoObj G sc U βpl x = z } := rfl
@[simp, grind =] theorem arsoVal_eq : arsoVal G sc U βpl =
    sInf { z : ℝ | ∃ x, IsArsoFeasible G sc U βpl x ∧ arsoObj G sc U βpl x = z } := rfl

/-- Adaptive Robust Stochastic Optimization (ARSO) worst-case expected fixed-`w` LP recourse with
scenario-indexed charging-mode indicators `w : S → B → Fin T → ℝ`. -/
noncomputable def arsoLpRecourse (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) : ℝ :=
  sSup ((fun pl ↦ ∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s)) ''
    decomposedLoadSet U βpl)
theorem arsoLpRecourse_def (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) :
    arsoLpRecourse G sc U βpl x w = sSup ((fun pl ↦ ∑ s : S, sc.prob s *
      lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s)) '' decomposedLoadSet U βpl) := rfl
@[simp, grind =] theorem arsoLpRecourse_apply (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) :
    arsoLpRecourse G sc U βpl x w = sSup ((fun pl ↦ ∑ s : S, sc.prob s *
      lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s)) '' decomposedLoadSet U βpl) := rfl

/-- Adaptive Robust Stochastic Optimization (ARSO) total fixed-`w` LP-recourse objective. -/
noncomputable def arsoLpObj (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) : ℝ :=
  totalInvCost G x + arsoLpRecourse G sc U βpl x w
theorem arsoLpObj_def (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) :
    arsoLpObj G sc U βpl x w = totalInvCost G x + arsoLpRecourse G sc U βpl x w := rfl
@[simp, grind =] theorem arsoLpObj_apply (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) :
    arsoLpObj G sc U βpl x w = totalInvCost G x + arsoLpRecourse G sc U βpl x w := rfl

/-- Optimal objective value of the Adaptive Robust Stochastic Optimization (ARSO) fixed-`w`
LP-recourse model over `ArsoMasterDomain G sc U βpl`. -/
noncomputable def arsoLpVal : ℝ :=
  sInf { z : ℝ | ∃ p ∈ ArsoMasterDomain G sc U βpl, arsoLpObj G sc U βpl p.1 p.2 = z }
theorem arsoLpVal_def : arsoLpVal G sc U βpl =
    sInf { z : ℝ | ∃ p ∈ ArsoMasterDomain G sc U βpl, arsoLpObj G sc U βpl p.1 p.2 = z } := rfl
@[simp, grind =] theorem arsoLpVal_eq : arsoLpVal G sc U βpl =
    sInf { z : ℝ | ∃ p ∈ ArsoMasterDomain G sc U βpl, arsoLpObj G sc U βpl p.1 p.2 = z } := rfl

end ArsoDefs

end ModelsAndRecourse

end Papers.arxiv_2503_17839
