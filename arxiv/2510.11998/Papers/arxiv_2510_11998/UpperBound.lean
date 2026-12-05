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

public import Papers.arxiv_2510_11998.FullScaleMPC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fixed-First-Stage Full-Scale Upper Bound and Scenario Decomposition

Formalizes the fixed-first-stage full-scale centralized stochastic MPC upper-bound subproblem
and its scenario-wise decomposition (`arXiv:2510.11998`, `\label{subsec:obj_fun_bounds}` and
Algorithm 1).

## Main declarations

- **Fixed-first-stage feasibility and scenario slice**: `IsFixedFirstStageFeasible`,
  `fixedFirstStageFeasibleSet`, `IsScenarioFixedFirstStage`, `fixedScenarioFeasibleSet`.
- **Scenario assembly and decomposition**: `assembleFixedDecision`,
  `isFixedFirstStageFeasible_iff_forall_scenario`,
  `isFixedFirstStageFeasible_assembleFixedDecision`, `fixedScenarioOptVal`,
  `fixedFirstStageOptVal`, `bddBelow_fullScaleScenarioObj_image`,
  `fixedScenarioOptVal_nonneg`, `fixedFirstStageOptVal_eq_sum_scenario`.
- **Upper-bound validity**: `isFullScaleFeasible_of_fixedFirstStage`,
  `fullScaleOptVal_le_of_fixedFirstStage`, `fullScaleOptVal_le_fixedFirstStageOptVal`,
  `fullScaleOptVal_le_sum_scenario`.

## Source correspondence

Corresponds to `cas-sc-template.tex` (`arXiv:2510.11998`),
`\label{subsec:obj_fun_bounds}` and `\label{alg:control_algorithm}`:
- Fixed-first-stage feasibility in `\eqref{eq:cen_sto_MPC}`: `IsFixedFirstStageFeasible`,
  `IsScenarioFixedFirstStage`, `isFixedFirstStageFeasible_iff_forall_scenario`.
- Scenario-parallel upper-bound computation: `fixedScenarioOptVal`, `fixedFirstStageOptVal`,
  `fixedFirstStageOptVal_eq_sum_scenario`.
- Upper-bound validity `F^\star \le F^{\mathrm{UB}}`: `fullScaleOptVal_le_of_fixedFirstStage`,
  `fullScaleOptVal_le_fixedFirstStageOptVal`, `fullScaleOptVal_le_sum_scenario`.

## Formalization Notes

None in the fixed-first-stage upper-bound computation.
-/

public section

namespace Papers.arxiv_2510_11998

open Optimization

variable {N Ω K : ℕ}

/-! ### 1. Fixed-first-stage full-scale feasibility and scenario slice -/

section FixedFirstStageFeasibility

/-- Feasibility predicate for the full-scale centralized stochastic MPC problem with first-stage
hydropower and vRES control actions fixed to `uH` and `uVRES`. -/
def IsFixedFirstStageFeasible (d : CascadeDispatch N Ω K) (uH : Fin N → ℝ × ℝ)
    (uVRES : ℝ × ℝ) (z : FullScaleDecision N Ω K) : Prop :=
  IsFullScaleFeasible d z ∧ z.uH = uH ∧ z.uVRES = uVRES

lemma isFixedFirstStageFeasible_def (d : CascadeDispatch N Ω K) (uH : Fin N → ℝ × ℝ)
    (uVRES : ℝ × ℝ) (z : FullScaleDecision N Ω K) :
    IsFixedFirstStageFeasible d uH uVRES z =
      (IsFullScaleFeasible d z ∧ z.uH = uH ∧ z.uVRES = uVRES) := by
  rfl

@[simp, grind =] lemma isFixedFirstStageFeasible_iff {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} {z : FullScaleDecision N Ω K} :
    IsFixedFirstStageFeasible d uH uVRES z ↔
      IsFullScaleFeasible d z ∧ z.uH = uH ∧ z.uVRES = uVRES := by
  exact Iff.rfl

lemma IsFixedFirstStageFeasible.feasible {d : CascadeDispatch N Ω K} {uH : Fin N → ℝ × ℝ}
    {uVRES : ℝ × ℝ} {z : FullScaleDecision N Ω K}
    (h : IsFixedFirstStageFeasible d uH uVRES z) :
    IsFullScaleFeasible d z :=
  (isFixedFirstStageFeasible_iff.mp h).1

lemma IsFixedFirstStageFeasible.uH_eq {d : CascadeDispatch N Ω K} {uH : Fin N → ℝ × ℝ}
    {uVRES : ℝ × ℝ} {z : FullScaleDecision N Ω K}
    (h : IsFixedFirstStageFeasible d uH uVRES z) :
    z.uH = uH :=
  (isFixedFirstStageFeasible_iff.mp h).2.1

lemma IsFixedFirstStageFeasible.uVRES_eq {d : CascadeDispatch N Ω K} {uH : Fin N → ℝ × ℝ}
    {uVRES : ℝ × ℝ} {z : FullScaleDecision N Ω K}
    (h : IsFixedFirstStageFeasible d uH uVRES z) :
    z.uVRES = uVRES :=
  (isFixedFirstStageFeasible_iff.mp h).2.2

/-- Feasible set of the full-scale centralized stochastic MPC problem with first-stage
decisions fixed to `uH` and `uVRES`. -/
def fixedFirstStageFeasibleSet (d : CascadeDispatch N Ω K) (uH : Fin N → ℝ × ℝ)
    (uVRES : ℝ × ℝ) : Set (FullScaleDecision N Ω K) :=
  {z | IsFixedFirstStageFeasible d uH uVRES z}

lemma fixedFirstStageFeasibleSet_def (d : CascadeDispatch N Ω K) (uH : Fin N → ℝ × ℝ)
    (uVRES : ℝ × ℝ) :
    fixedFirstStageFeasibleSet d uH uVRES = {z | IsFixedFirstStageFeasible d uH uVRES z} := by
  rfl

@[simp, grind =] lemma mem_fixedFirstStageFeasibleSet_iff {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} {z : FullScaleDecision N Ω K} :
    z ∈ fixedFirstStageFeasibleSet d uH uVRES ↔ IsFixedFirstStageFeasible d uH uVRES z := by
  exact Iff.rfl

lemma fixedFirstStageFeasibleSet_subset_fullScaleFeasibleSet (d : CascadeDispatch N Ω K)
    (uH : Fin N → ℝ × ℝ) (uVRES : ℝ × ℝ) :
    fixedFirstStageFeasibleSet d uH uVRES ⊆ fullScaleFeasibleSet d := by
  intro z hz
  exact mem_fullScaleFeasibleSet_iff.mpr (mem_fixedFirstStageFeasibleSet_iff.mp hz).feasible

/-- Scenario-level feasibility predicate in scenario `ω` with initial control actions fixed to
`uH` and `uVRES`. -/
def IsScenarioFixedFirstStage (d : CascadeDispatch N Ω K) (uH : Fin N → ℝ × ℝ)
    (uVRES : ℝ × ℝ) (ω : Fin Ω) (s : FullScaleScenarioDecision N K) : Prop :=
  IsFullScaleScenarioFeasible d ω s ∧
    ∀ hk : 0 < K,
      (∀ n, (s.qBr n ⟨0, hk⟩, s.qTr n ⟨0, hk⟩) = uH n) ∧
      (s.pW ⟨0, hk⟩, s.pS ⟨0, hk⟩) = uVRES

lemma isScenarioFixedFirstStage_def (d : CascadeDispatch N Ω K) (uH : Fin N → ℝ × ℝ)
    (uVRES : ℝ × ℝ) (ω : Fin Ω) (s : FullScaleScenarioDecision N K) :
    IsScenarioFixedFirstStage d uH uVRES ω s =
      (IsFullScaleScenarioFeasible d ω s ∧
        ∀ hk : 0 < K,
          (∀ n, (s.qBr n ⟨0, hk⟩, s.qTr n ⟨0, hk⟩) = uH n) ∧
          (s.pW ⟨0, hk⟩, s.pS ⟨0, hk⟩) = uVRES) := by
  rfl

@[simp, grind =] lemma isScenarioFixedFirstStage_iff {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} {ω : Fin Ω}
    {s : FullScaleScenarioDecision N K} :
    IsScenarioFixedFirstStage d uH uVRES ω s ↔
      IsFullScaleScenarioFeasible d ω s ∧
        ∀ hk : 0 < K,
          (∀ n, (s.qBr n ⟨0, hk⟩, s.qTr n ⟨0, hk⟩) = uH n) ∧
          (s.pW ⟨0, hk⟩, s.pS ⟨0, hk⟩) = uVRES := by
  exact Iff.rfl

lemma IsScenarioFixedFirstStage.scenarioFeasible {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} {ω : Fin Ω}
    {s : FullScaleScenarioDecision N K} (h : IsScenarioFixedFirstStage d uH uVRES ω s) :
    IsFullScaleScenarioFeasible d ω s :=
  (isScenarioFixedFirstStage_iff.mp h).1

lemma IsScenarioFixedFirstStage.firstStage {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} {ω : Fin Ω}
    {s : FullScaleScenarioDecision N K} (h : IsScenarioFixedFirstStage d uH uVRES ω s)
    (hk : 0 < K) :
    (∀ n, (s.qBr n ⟨0, hk⟩, s.qTr n ⟨0, hk⟩) = uH n) ∧
      (s.pW ⟨0, hk⟩, s.pS ⟨0, hk⟩) = uVRES :=
  (isScenarioFixedFirstStage_iff.mp h).2 hk

lemma IsScenarioFixedFirstStage.firstStage_hydro {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} {ω : Fin Ω}
    {s : FullScaleScenarioDecision N K} (h : IsScenarioFixedFirstStage d uH uVRES ω s)
    (hk : 0 < K) (n : Fin N) :
    (s.qBr n ⟨0, hk⟩, s.qTr n ⟨0, hk⟩) = uH n :=
  (h.firstStage hk).1 n

lemma IsScenarioFixedFirstStage.firstStage_vres {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} {ω : Fin Ω}
    {s : FullScaleScenarioDecision N K} (h : IsScenarioFixedFirstStage d uH uVRES ω s)
    (hk : 0 < K) :
    (s.pW ⟨0, hk⟩, s.pS ⟨0, hk⟩) = uVRES :=
  (h.firstStage hk).2

/-- Scenario-level feasible set in scenario `ω` with first-stage decisions fixed to `uH` and
`uVRES`. -/
def fixedScenarioFeasibleSet (d : CascadeDispatch N Ω K) (uH : Fin N → ℝ × ℝ)
    (uVRES : ℝ × ℝ) (ω : Fin Ω) : Set (FullScaleScenarioDecision N K) :=
  {s | IsScenarioFixedFirstStage d uH uVRES ω s}

lemma fixedScenarioFeasibleSet_def (d : CascadeDispatch N Ω K) (uH : Fin N → ℝ × ℝ)
    (uVRES : ℝ × ℝ) (ω : Fin Ω) :
    fixedScenarioFeasibleSet d uH uVRES ω = {s | IsScenarioFixedFirstStage d uH uVRES ω s} := by
  rfl

@[simp, grind =] lemma mem_fixedScenarioFeasibleSet_iff {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} {ω : Fin Ω}
    {s : FullScaleScenarioDecision N K} :
    s ∈ fixedScenarioFeasibleSet d uH uVRES ω ↔ IsScenarioFixedFirstStage d uH uVRES ω s := by
  exact Iff.rfl

end FixedFirstStageFeasibility

/-! ### 2. Scenario decomposition of the upper-bound problem -/

section ScenarioDecomposition

/-- Assemble a full-scale decision from fixed first-stage controls `uH`, `uVRES` and a family
of scenario trajectories `scen`. -/
def assembleFixedDecision (uH : Fin N → ℝ × ℝ) (uVRES : ℝ × ℝ)
    (scen : Fin Ω → FullScaleScenarioDecision N K) : FullScaleDecision N Ω K :=
  ⟨uH, uVRES, scen⟩

lemma assembleFixedDecision_def (uH : Fin N → ℝ × ℝ) (uVRES : ℝ × ℝ)
    (scen : Fin Ω → FullScaleScenarioDecision N K) :
    assembleFixedDecision uH uVRES scen = ⟨uH, uVRES, scen⟩ := by
  rfl

@[simp, grind =] lemma assembleFixedDecision_uH (uH : Fin N → ℝ × ℝ) (uVRES : ℝ × ℝ)
    (scen : Fin Ω → FullScaleScenarioDecision N K) :
    (assembleFixedDecision uH uVRES scen).uH = uH := by
  rfl

@[simp, grind =] lemma assembleFixedDecision_uVRES (uH : Fin N → ℝ × ℝ) (uVRES : ℝ × ℝ)
    (scen : Fin Ω → FullScaleScenarioDecision N K) :
    (assembleFixedDecision uH uVRES scen).uVRES = uVRES := by
  rfl

@[simp, grind =] lemma assembleFixedDecision_scen (uH : Fin N → ℝ × ℝ) (uVRES : ℝ × ℝ)
    (scen : Fin Ω → FullScaleScenarioDecision N K) :
    (assembleFixedDecision uH uVRES scen).scen = scen := by
  rfl

lemma assembleFixedDecision_eta (z : FullScaleDecision N Ω K) :
    assembleFixedDecision z.uH z.uVRES z.scen = z := by
  rfl

/-- Fixing first-stage controls decouples full-scale feasibility completely across scenarios
`ω ∈ Fin Ω`. -/
theorem isFixedFirstStageFeasible_iff_forall_scenario {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} {z : FullScaleDecision N Ω K} :
    IsFixedFirstStageFeasible d uH uVRES z ↔
      z.uH = uH ∧ z.uVRES = uVRES ∧
        ∀ ω, IsScenarioFixedFirstStage d uH uVRES ω (z.scen ω) := by
  constructor
  · intro hz
    have hFeas := isFullScaleFeasible_iff.mp hz.feasible
    have hNA := hFeas.2
    rw [isFullScaleNonAnticipative_def] at hNA
    refine ⟨hz.uH_eq, hz.uVRES_eq, fun ω ↦ isScenarioFixedFirstStage_iff.mpr ⟨hFeas.1 ω, ?_⟩⟩
    intro hk
    refine ⟨fun n ↦ ?_, ?_⟩
    · rw [← hz.uH_eq]
      exact (hNA hk).1 n ω
    · rw [← hz.uVRES_eq]
      exact (hNA hk).2 ω
  · rintro ⟨huH, huVRES, hScen⟩
    refine isFixedFirstStageFeasible_iff.mpr ⟨isFullScaleFeasible_iff.mpr ⟨?_, ?_⟩, huH, huVRES⟩
    · exact fun ω ↦ (hScen ω).scenarioFeasible
    · rw [isFullScaleNonAnticipative_def]
      intro hk
      refine ⟨fun n ω ↦ ?_, fun ω ↦ ?_⟩
      · rw [huH]
        exact (hScen ω).firstStage_hydro hk n
      · rw [huVRES]
        exact (hScen ω).firstStage_vres hk

/-- Assembling scenario-wise feasible trajectories with fixed first-stage controls `uH` and
`uVRES` yields a fixed-first-stage feasible full-scale decision. -/
theorem isFixedFirstStageFeasible_assembleFixedDecision {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ}
    {scen : Fin Ω → FullScaleScenarioDecision N K}
    (h : ∀ ω, IsScenarioFixedFirstStage d uH uVRES ω (scen ω)) :
    IsFixedFirstStageFeasible d uH uVRES (assembleFixedDecision uH uVRES scen) := by
  refine isFixedFirstStageFeasible_iff_forall_scenario.mpr ⟨rfl, rfl, fun ω ↦ ?_⟩
  rw [assembleFixedDecision_scen]
  exact h ω

/-- Nonemptiness of every fixed-first-stage scenario slice implies nonemptiness of the
fixed-first-stage full-scale feasible set. -/
theorem fixedFirstStageFeasibleSet_nonempty_of_scenarios {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ}
    (hNe : ∀ ω, (fixedScenarioFeasibleSet d uH uVRES ω).Nonempty) :
    (fixedFirstStageFeasibleSet d uH uVRES).Nonempty := by
  choose scen hScen using hNe
  exact ⟨assembleFixedDecision uH uVRES scen, mem_fixedFirstStageFeasibleSet_iff.mpr
    (isFixedFirstStageFeasible_assembleFixedDecision fun ω ↦
      mem_fixedScenarioFeasibleSet_iff.mp (hScen ω))⟩

lemma fullScaleObj_assembleFixedDecision (d : CascadeDispatch N Ω K) (uH : Fin N → ℝ × ℝ)
    (uVRES : ℝ × ℝ) (scen : Fin Ω → FullScaleScenarioDecision N K) :
    fullScaleObj d (assembleFixedDecision uH uVRES scen) =
      ∑ ω : Fin Ω, d.pi ω * fullScaleScenarioObj d (scen ω) := by
  rw [fullScaleObj_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [assembleFixedDecision_scen]

/-- Optimal objective value of the fixed-first-stage scenario subproblem in scenario `ω`. -/
noncomputable def fixedScenarioOptVal (d : CascadeDispatch N Ω K) (uH : Fin N → ℝ × ℝ)
    (uVRES : ℝ × ℝ) (ω : Fin Ω) : ℝ :=
  sInf (fullScaleScenarioObj d '' fixedScenarioFeasibleSet d uH uVRES ω)

lemma fixedScenarioOptVal_def (d : CascadeDispatch N Ω K) (uH : Fin N → ℝ × ℝ)
    (uVRES : ℝ × ℝ) (ω : Fin Ω) :
    fixedScenarioOptVal d uH uVRES ω =
      sInf (fullScaleScenarioObj d '' fixedScenarioFeasibleSet d uH uVRES ω) := by
  rfl

@[simp, grind =] lemma fixedScenarioOptVal_apply (d : CascadeDispatch N Ω K)
    (uH : Fin N → ℝ × ℝ) (uVRES : ℝ × ℝ) (ω : Fin Ω) :
    fixedScenarioOptVal d uH uVRES ω =
      sInf (fullScaleScenarioObj d '' fixedScenarioFeasibleSet d uH uVRES ω) := by
  rfl

/-- Optimal objective value `F^{\mathrm{UB}}` of the full-scale centralized stochastic MPC
problem with first-stage decisions fixed to `uH` and `uVRES`. -/
noncomputable def fixedFirstStageOptVal (d : CascadeDispatch N Ω K) (uH : Fin N → ℝ × ℝ)
    (uVRES : ℝ × ℝ) : ℝ :=
  sInf (fullScaleObj d '' fixedFirstStageFeasibleSet d uH uVRES)

lemma fixedFirstStageOptVal_def (d : CascadeDispatch N Ω K) (uH : Fin N → ℝ × ℝ)
    (uVRES : ℝ × ℝ) :
    fixedFirstStageOptVal d uH uVRES =
      sInf (fullScaleObj d '' fixedFirstStageFeasibleSet d uH uVRES) := by
  rfl

@[simp, grind =] lemma fixedFirstStageOptVal_apply (d : CascadeDispatch N Ω K)
    (uH : Fin N → ℝ × ℝ) (uVRES : ℝ × ℝ) :
    fixedFirstStageOptVal d uH uVRES =
      sInf (fullScaleObj d '' fixedFirstStageFeasibleSet d uH uVRES) := by
  rfl

/-- Lower-boundedness of any image of `fullScaleScenarioObj`. -/
theorem bddBelow_fullScaleScenarioObj_image (d : CascadeDispatch N Ω K)
    (S : Set (FullScaleScenarioDecision N K)) :
    BddBelow (fullScaleScenarioObj d '' S) :=
  ⟨0, by rintro _ ⟨s, _, rfl⟩; exact fullScaleScenarioObj_nonneg d s⟩

/-- Any feasible fixed-first-stage scenario trajectory bounds `fixedScenarioOptVal` from
above. -/
theorem fixedScenarioOptVal_le {d : CascadeDispatch N Ω K} {uH : Fin N → ℝ × ℝ}
    {uVRES : ℝ × ℝ} {ω : Fin Ω} {s : FullScaleScenarioDecision N K}
    (hs : s ∈ fixedScenarioFeasibleSet d uH uVRES ω) :
    fixedScenarioOptVal d uH uVRES ω ≤ fullScaleScenarioObj d s := by
  rw [fixedScenarioOptVal_apply]
  exact csInf_le (bddBelow_fullScaleScenarioObj_image d _) ⟨s, hs, rfl⟩

/-- Nonnegativity of `fixedScenarioOptVal` whenever the fixed scenario feasible set is
nonempty. -/
theorem fixedScenarioOptVal_nonneg {d : CascadeDispatch N Ω K} {uH : Fin N → ℝ × ℝ}
    {uVRES : ℝ × ℝ} {ω : Fin Ω}
    (hNe : (fixedScenarioFeasibleSet d uH uVRES ω).Nonempty) :
    0 ≤ fixedScenarioOptVal d uH uVRES ω := by
  rw [fixedScenarioOptVal_apply]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨s, _, rfl⟩
  exact fullScaleScenarioObj_nonneg d s

/-- Any feasible fixed-first-stage full-scale decision bounds `fixedFirstStageOptVal` from
above when scenario probabilities are nonnegative. -/
theorem fixedFirstStageOptVal_le {d : CascadeDispatch N Ω K} {uH : Fin N → ℝ × ℝ}
    {uVRES : ℝ × ℝ} {z : FullScaleDecision N Ω K} (hpi : ∀ ω, 0 ≤ d.pi ω)
    (hz : z ∈ fixedFirstStageFeasibleSet d uH uVRES) :
    fixedFirstStageOptVal d uH uVRES ≤ fullScaleObj d z := by
  rw [fixedFirstStageOptVal_apply]
  exact csInf_le (bddBelow_fullScaleObj_image hpi _) ⟨z, hz, rfl⟩

/-- Nonnegativity of `fixedFirstStageOptVal` when scenario probabilities are nonnegative and
the fixed-first-stage feasible set is nonempty. -/
theorem fixedFirstStageOptVal_nonneg {d : CascadeDispatch N Ω K} {uH : Fin N → ℝ × ℝ}
    {uVRES : ℝ × ℝ} (hpi : ∀ ω, 0 ≤ d.pi ω)
    (hNe : (fixedFirstStageFeasibleSet d uH uVRES).Nonempty) :
    0 ≤ fixedFirstStageOptVal d uH uVRES := by
  rw [fixedFirstStageOptVal_apply]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨z, _, rfl⟩
  exact fullScaleObj_nonneg hpi z

/-- Scenario-wise decomposition of the fixed-first-stage upper-bound problem: the optimal
fixed-first-stage full-scale objective equals the probability-weighted sum of the scenario
optimal values. -/
theorem fixedFirstStageOptVal_eq_sum_scenario {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} (hpi : ∀ ω, 0 ≤ d.pi ω)
    (hNe : ∀ ω, (fixedScenarioFeasibleSet d uH uVRES ω).Nonempty) :
    fixedFirstStageOptVal d uH uVRES =
      ∑ ω : Fin Ω, d.pi ω * fixedScenarioOptVal d uH uVRES ω := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : Fin Ω → ℝ := fun ω ↦ ε / (((Ω : ℝ) + 1) * (d.pi ω + 1))
    have hδ_pos : ∀ ω : Fin Ω, 0 < δ ω := by
      intro ω
      have hΩ : (0 : ℝ) < (Ω : ℝ) + 1 := by positivity
      have h1 : 0 < d.pi ω + 1 := by linarith [hpi ω]
      exact div_pos hε (mul_pos hΩ h1)
    have hEx : ∀ ω : Fin Ω, ∃ s ∈ fixedScenarioFeasibleSet d uH uVRES ω,
        fullScaleScenarioObj d s < fixedScenarioOptVal d uH uVRES ω + δ ω := by
      intro ω
      have hlt : ∃ y ∈ fullScaleScenarioObj d '' fixedScenarioFeasibleSet d uH uVRES ω,
          y < fixedScenarioOptVal d uH uVRES ω + δ ω := by
        rw [fixedScenarioOptVal_apply]
        exact exists_lt_of_csInf_lt ((hNe ω).image _) (lt_add_of_pos_right _ (hδ_pos ω))
      rcases hlt with ⟨_, ⟨s, hs, rfl⟩, hylt⟩
      exact ⟨s, hs, hylt⟩
    choose s hsMem hsLt using hEx
    let z := assembleFixedDecision uH uVRES s
    have hz : z ∈ fixedFirstStageFeasibleSet d uH uVRES :=
      mem_fixedFirstStageFeasibleSet_iff.mpr (isFixedFirstStageFeasible_assembleFixedDecision
        fun ω ↦ mem_fixedScenarioFeasibleSet_iff.mp (hsMem ω))
    have hle_z : fixedFirstStageOptVal d uH uVRES ≤ fullScaleObj d z :=
      fixedFirstStageOptVal_le hpi hz
    have hSum1 : fullScaleObj d z ≤
        ∑ ω : Fin Ω, d.pi ω * (fixedScenarioOptVal d uH uVRES ω + δ ω) := by
      rw [fullScaleObj_assembleFixedDecision]
      exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hsLt ω).le (hpi ω)
    have hTerm : ∀ ω : Fin Ω, d.pi ω * δ ω ≤ ε / ((Ω : ℝ) + 1) := by
      intro ω
      have h1 : 0 < d.pi ω + 1 := by linarith [hpi ω]
      have hΩ : (0 : ℝ) < (Ω : ℝ) + 1 := by positivity
      calc d.pi ω * δ ω
          ≤ (d.pi ω + 1) * δ ω :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hδ_pos ω).le
        _ = ε / ((Ω : ℝ) + 1) := by
            dsimp [δ]
            field_simp
    have hSum2 : ∑ ω : Fin Ω, d.pi ω * δ ω ≤ ε := by
      have hΩpos : (0 : ℝ) < (Ω : ℝ) + 1 := by positivity
      have hΩne : (Ω : ℝ) + 1 ≠ 0 := hΩpos.ne'
      calc ∑ ω : Fin Ω, d.pi ω * δ ω
          ≤ ∑ _ω : Fin Ω, ε / ((Ω : ℝ) + 1) := Finset.sum_le_sum fun ω _ ↦ hTerm ω
        _ = (Ω : ℝ) * (ε / ((Ω : ℝ) + 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Ω : ℝ) + 1) * (ε / ((Ω : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
              (div_nonneg hε.le hΩpos.le)
        _ = ε := by field_simp
    have hExpand :
        ∑ ω : Fin Ω, d.pi ω * (fixedScenarioOptVal d uH uVRES ω + δ ω) =
          (∑ ω : Fin Ω, d.pi ω * fixedScenarioOptVal d uH uVRES ω) +
            ∑ ω : Fin Ω, d.pi ω * δ ω := by
      simp only [mul_add, Finset.sum_add_distrib]
    linarith
  · have hFeasNe : (fixedFirstStageFeasibleSet d uH uVRES).Nonempty :=
      fixedFirstStageFeasibleSet_nonempty_of_scenarios hNe
    rw [fixedFirstStageOptVal_apply]
    refine le_csInf (hFeasNe.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' := (isFixedFirstStageFeasible_iff_forall_scenario.mp
      (mem_fixedFirstStageFeasibleSet_iff.mp hz)).2.2
    rw [fullScaleObj_apply]
    exact Finset.sum_le_sum fun ω _ ↦
      mul_le_mul_of_nonneg_left
        (fixedScenarioOptVal_le (mem_fixedScenarioFeasibleSet_iff.mpr (hz' ω))) (hpi ω)

end ScenarioDecomposition

/-! ### 3. Upper-bound validity -/

section UpperBoundValidity

/-- Every fixed-first-stage feasible decision is feasible for the full-scale centralized
stochastic MPC problem. -/
theorem isFullScaleFeasible_of_fixedFirstStage {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} {z : FullScaleDecision N Ω K}
    (hz : IsFixedFirstStageFeasible d uH uVRES z) :
    IsFullScaleFeasible d z :=
  hz.feasible

/-- Any fixed-first-stage feasible decision gives an upper bound on `fullScaleOptVal d` when
scenario probabilities are nonnegative. -/
theorem fullScaleOptVal_le_of_fixedFirstStage {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} {z : FullScaleDecision N Ω K}
    (hpi : ∀ ω, 0 ≤ d.pi ω) (hz : IsFixedFirstStageFeasible d uH uVRES z) :
    fullScaleOptVal d ≤ fullScaleObj d z :=
  fullScaleOptVal_le_of_feasible hpi (isFullScaleFeasible_of_fixedFirstStage hz)

/-- The fixed-first-stage optimal value `F^{\mathrm{UB}}` bounds `fullScaleOptVal d` from
above whenever the fixed-first-stage feasible set is nonempty and scenario probabilities are
nonnegative. -/
theorem fullScaleOptVal_le_fixedFirstStageOptVal {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} (hpi : ∀ ω, 0 ≤ d.pi ω)
    (hNe : (fixedFirstStageFeasibleSet d uH uVRES).Nonempty) :
    fullScaleOptVal d ≤ fixedFirstStageOptVal d uH uVRES := by
  rw [fixedFirstStageOptVal_apply]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact fullScaleOptVal_le_of_fixedFirstStage hpi (mem_fixedFirstStageFeasibleSet_iff.mp hz)

/-- The probability-weighted sum of scenario-wise fixed-first-stage optimal values bounds
`fullScaleOptVal d` from above whenever every scenario slice is nonempty and scenario
probabilities are nonnegative. -/
theorem fullScaleOptVal_le_sum_scenario {d : CascadeDispatch N Ω K}
    {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} (hpi : ∀ ω, 0 ≤ d.pi ω)
    (hNe : ∀ ω, (fixedScenarioFeasibleSet d uH uVRES ω).Nonempty) :
    fullScaleOptVal d ≤ ∑ ω : Fin Ω, d.pi ω * fixedScenarioOptVal d uH uVRES ω :=
  (fullScaleOptVal_le_fixedFirstStageOptVal hpi
    (fixedFirstStageFeasibleSet_nonempty_of_scenarios hNe)).trans_eq
    (fixedFirstStageOptVal_eq_sum_scenario hpi hNe)

end UpperBoundValidity

end Papers.arxiv_2510_11998
