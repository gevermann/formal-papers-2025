module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita L. Ziegler, Marc-Daniel Stumm, Tim
   Prömper, Thomas Steimann, Jørgen Magnus, Alexander Mitsos, "Simultaneous Design of Microbe
   and Bioreactor", arXiv:2507.10128, https://arxiv.org/abs/2507.10128. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10128.SequentialOptimality
public import Papers.arxiv_2507_10128.SimulKnockReactor

import Mathlib.Tactic.Linarith

/-!
# Simultaneous `SimulKnockReactor` vs. Two-Stage Sequential Design (`OptKnock` + Reactor)

Formalization of Section 3.3 (`\label{tab:Cases_seq}`, ll. 923–999) of
`main.tex`, comparing simultaneous `SimulKnockReactor` against the
two-stage sequential procedure (`OptKnock` followed by `SimulKnockReactor` with fixed knockouts).
Constructive non-vacuity and Table 2 outcome witnesses live in
`Papers.arxiv_2507_10128.SequentialWitnesses`.

## Main declarations

- **Sequential formulation**: `Papers.arxiv_2507_10128.IsSequentialStage2Feasible`,
  `Papers.arxiv_2507_10128.IsSequentialStage2Optimal`,
  `Papers.arxiv_2507_10128.IsSequentialFeasibleFor`,
  `Papers.arxiv_2507_10128.IsSequentialFeasible`,
  `Papers.arxiv_2507_10128.IsSequentialOptimalFor`,
  `Papers.arxiv_2507_10128.IsSequentialGlobalOptimal`,
  `Papers.arxiv_2507_10128.IsSequentialSingleLevelFeasible`.
- **Table 2 classification**: `Papers.arxiv_2507_10128.SequentialComparisonOutcome` (`outcomeA`
  to `outcomeE`) and `Papers.arxiv_2507_10128.HasSequentialComparisonOutcome`.
- **Core theorems**:
  `Papers.arxiv_2507_10128.sequentialFeasible_implies_simultaneousFeasible`,
  `Papers.arxiv_2507_10128.not_sequentialFeasible_and_simultaneousInfeasible`,
  `Papers.arxiv_2507_10128.simultaneousOpt_le_sequentialFeasible`,
  `Papers.arxiv_2507_10128.simultaneousOpt_le_sequentialOptimalFor`,
  `Papers.arxiv_2507_10128.eq_optCost_of_same_knockouts`,
  `Papers.arxiv_2507_10128.not_same_knockouts_of_strict_cost_improvement`,
  `Papers.arxiv_2507_10128.sequentialComparisonOutcome_pairwise_disjoint`,
  `Papers.arxiv_2507_10128.sequentialComparisonOutcome_of_optKnock`,
  `Papers.arxiv_2507_10128.table2_outcomes_exhaustive`,
  `Papers.arxiv_2507_10128.exists_isSequentialStage2Optimal_of_feasible`,
  `Papers.arxiv_2507_10128.sequentialComparisonOutcome_of_optKnock_compact`,
  `Papers.arxiv_2507_10128.table2_outcomes_exhaustive_compact`,
  `Papers.arxiv_2507_10128.isSequentialFeasible_iff_exists_singleLevel`,
  `Papers.arxiv_2507_10128.not_simultaneousFeasible_of_optKnockInfeasible`,
  `Papers.arxiv_2507_10128.exists_optKnockInfeasible_and_simultaneousInfeasible`.

## Source correspondence

`main.tex`: Section 3.3 (ll. 923–999), Table 2
(`\label{tab:Cases_seq}`, ll. 960–975).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2507_10128

/-! ### Sequential two-stage formulation (`OptKnock` followed by `SimulKnockReactor`) -/

section SequentialFormulation
section Bilevel
variable {M R KO : Type*} [Fintype R] [Fintype KO]

/-- Stage-2 sequential feasibility of `vars` for fixed knockouts `y`. -/
def IsSequentialStage2Feasible (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (y : KO → ℝ) (vars : BioreactorVars R KO) : Prop :=
  vars.knockouts = y ∧ IsSimulKnockReactorFeasible net sp bp vars
lemma isSequentialStage2Feasible_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (y : KO → ℝ) (vars : BioreactorVars R KO) :
    IsSequentialStage2Feasible net sp bp y vars =
      (vars.knockouts = y ∧ IsSimulKnockReactorFeasible net sp bp vars) := rfl
variable {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
  {y : KO → ℝ} {vars vars' : BioreactorVars R KO}
@[simp, grind =] lemma isSequentialStage2Feasible_iff :
    IsSequentialStage2Feasible net sp bp y vars ↔
      vars.knockouts = y ∧ IsSimulKnockReactorFeasible net sp bp vars := .rfl
lemma IsSequentialStage2Feasible.knockouts_eq (h : IsSequentialStage2Feasible net sp bp y vars) :
    vars.knockouts = y := h.1
lemma IsSequentialStage2Feasible.isSimulKnockReactorFeasible
    (h : IsSequentialStage2Feasible net sp bp y vars) :
    IsSimulKnockReactorFeasible net sp bp vars := h.2

/-- Stage-2 sequential optimality of `vars` minimizing `hourlyCost bp` for fixed knockouts `y`. -/
def IsSequentialStage2Optimal (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (y : KO → ℝ) (vars : BioreactorVars R KO) : Prop :=
  IsSequentialStage2Feasible net sp bp y vars ∧
    ∀ vars', IsSequentialStage2Feasible net sp bp y vars' → hourlyCost bp vars ≤ hourlyCost bp vars'
lemma isSequentialStage2Optimal_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (y : KO → ℝ) (vars : BioreactorVars R KO) :
    IsSequentialStage2Optimal net sp bp y vars = (IsSequentialStage2Feasible net sp bp y vars ∧
      ∀ vars', IsSequentialStage2Feasible net sp bp y vars' →
        hourlyCost bp vars ≤ hourlyCost bp vars') := rfl
@[simp, grind =] lemma isSequentialStage2Optimal_iff : IsSequentialStage2Optimal net sp bp y vars ↔
    IsSequentialStage2Feasible net sp bp y vars ∧ ∀ vars',
      IsSequentialStage2Feasible net sp bp y vars' →
        hourlyCost bp vars ≤ hourlyCost bp vars' := .rfl
lemma IsSequentialStage2Optimal.isSequentialStage2Feasible
    (h : IsSequentialStage2Optimal net sp bp y vars) :
    IsSequentialStage2Feasible net sp bp y vars := h.1
lemma IsSequentialStage2Optimal.knockouts_eq (h : IsSequentialStage2Optimal net sp bp y vars) :
    vars.knockouts = y := h.1.knockouts_eq
lemma IsSequentialStage2Optimal.isSimulKnockReactorFeasible
    (h : IsSequentialStage2Optimal net sp bp y vars) :
    IsSimulKnockReactorFeasible net sp bp vars := h.1.isSimulKnockReactorFeasible
lemma IsSequentialStage2Optimal.le_hourlyCost (h : IsSequentialStage2Optimal net sp bp y vars)
    (h' : IsSequentialStage2Feasible net sp bp y vars') :
    hourlyCost bp vars ≤ hourlyCost bp vars' := h.2 vars' h'
lemma IsSequentialStage2Optimal.le_specificCost (h : IsSequentialStage2Optimal net sp bp y vars)
    (h' : IsSequentialStage2Feasible net sp bp y vars') (htA : 0 < bp.tAnnual)
    (hCap : 0 < bp.annualProdCapacity) : specificCost bp vars ≤ specificCost bp vars' :=
  (isMin_hourlyCost_iff_isMin_specificCost htA hCap).mp (h.le_hourlyCost h')

/-- Full two-stage sequential feasibility of `vars` relative to an `OptKnock`-optimal `y`. -/
def IsSequentialFeasibleFor (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (y : KO → ℝ) (vars : BioreactorVars R KO) : Prop :=
  (∃ v₁ : R → ℝ, IsOptKnockOptimal net sp y v₁) ∧ IsSequentialStage2Feasible net sp bp y vars
lemma isSequentialFeasibleFor_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (y : KO → ℝ) (vars : BioreactorVars R KO) :
    IsSequentialFeasibleFor net sp bp y vars = ((∃ v₁, IsOptKnockOptimal net sp y v₁) ∧
      IsSequentialStage2Feasible net sp bp y vars) := rfl
@[simp, grind =] lemma isSequentialFeasibleFor_iff : IsSequentialFeasibleFor net sp bp y vars ↔
    (∃ v₁, IsOptKnockOptimal net sp y v₁) ∧ IsSequentialStage2Feasible net sp bp y vars := .rfl

/-- Full two-stage sequential feasibility of `vars` (`vars.knockouts` is `OptKnock`-optimal and
`vars` satisfies `SimulKnockReactor`). -/
def IsSequentialFeasible (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) : Prop :=
  (∃ v₁ : R → ℝ, IsOptKnockOptimal net sp vars.knockouts v₁) ∧
    IsSimulKnockReactorFeasible net sp bp vars
lemma isSequentialFeasible_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    IsSequentialFeasible net sp bp vars = ((∃ v₁, IsOptKnockOptimal net sp vars.knockouts v₁) ∧
      IsSimulKnockReactorFeasible net sp bp vars) := rfl
@[simp, grind =] lemma isSequentialFeasible_iff : IsSequentialFeasible net sp bp vars ↔
    (∃ v₁, IsOptKnockOptimal net sp vars.knockouts v₁) ∧
      IsSimulKnockReactorFeasible net sp bp vars := .rfl
lemma IsSequentialFeasibleFor.isOptKnockOptimal (h : IsSequentialFeasibleFor net sp bp y vars) :
    ∃ v₁ : R → ℝ, IsOptKnockOptimal net sp y v₁ := h.1
lemma IsSequentialFeasibleFor.isSequentialStage2Feasible
    (h : IsSequentialFeasibleFor net sp bp y vars) :
    IsSequentialStage2Feasible net sp bp y vars := h.2
lemma IsSequentialFeasibleFor.knockouts_eq (h : IsSequentialFeasibleFor net sp bp y vars) :
    vars.knockouts = y := h.2.knockouts_eq
lemma IsSequentialFeasibleFor.isSimulKnockReactorFeasible
    (h : IsSequentialFeasibleFor net sp bp y vars) :
    IsSimulKnockReactorFeasible net sp bp vars := h.2.isSimulKnockReactorFeasible
lemma IsSequentialFeasibleFor.isSequentialFeasible (h : IsSequentialFeasibleFor net sp bp y vars) :
    IsSequentialFeasible net sp bp vars :=
  ⟨h.knockouts_eq ▸ h.isOptKnockOptimal, h.isSimulKnockReactorFeasible⟩
lemma IsSequentialFeasible.isOptKnockOptimal (h : IsSequentialFeasible net sp bp vars) :
    ∃ v₁ : R → ℝ, IsOptKnockOptimal net sp vars.knockouts v₁ := h.1
/-- Underlying `SimulKnockReactor` feasibility of any sequentially feasible design. -/
theorem IsSequentialFeasible.isSimulKnockReactorFeasible (h : IsSequentialFeasible net sp bp vars) :
    IsSimulKnockReactorFeasible net sp bp vars := h.2
lemma IsSequentialFeasible.isSequentialStage2Feasible (h : IsSequentialFeasible net sp bp vars) :
    IsSequentialStage2Feasible net sp bp vars.knockouts vars := ⟨rfl, h.2⟩
lemma IsSequentialFeasible.isSequentialFeasibleFor (h : IsSequentialFeasible net sp bp vars) :
    IsSequentialFeasibleFor net sp bp vars.knockouts vars :=
  ⟨h.isOptKnockOptimal, h.isSequentialStage2Feasible⟩

/-- `vars` is sequentially feasible iff sequentially feasible for some `OptKnock`-optimal `y`. -/
theorem isSequentialFeasible_iff_exists_for :
    IsSequentialFeasible net sp bp vars ↔ ∃ y, IsSequentialFeasibleFor net sp bp y vars :=
  ⟨fun h ↦ ⟨vars.knockouts, h.isSequentialFeasibleFor⟩, fun ⟨_, h⟩ ↦ h.isSequentialFeasible⟩

/-- Full two-stage sequential optimality of `vars` relative to an `OptKnock`-optimal `y`. -/
def IsSequentialOptimalFor (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (y : KO → ℝ) (vars : BioreactorVars R KO) : Prop :=
  (∃ v₁ : R → ℝ, IsOptKnockOptimal net sp y v₁) ∧ IsSequentialStage2Optimal net sp bp y vars
lemma isSequentialOptimalFor_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (y : KO → ℝ) (vars : BioreactorVars R KO) :
    IsSequentialOptimalFor net sp bp y vars = ((∃ v₁, IsOptKnockOptimal net sp y v₁) ∧
      IsSequentialStage2Optimal net sp bp y vars) := rfl
@[grind =] lemma isSequentialOptimalFor_iff : IsSequentialOptimalFor net sp bp y vars ↔
    (∃ v₁, IsOptKnockOptimal net sp y v₁) ∧ IsSequentialStage2Optimal net sp bp y vars := .rfl
lemma IsSequentialOptimalFor.isOptKnockOptimal (h : IsSequentialOptimalFor net sp bp y vars) :
    ∃ v₁ : R → ℝ, IsOptKnockOptimal net sp y v₁ := h.1
lemma IsSequentialOptimalFor.isSequentialStage2Optimal
    (h : IsSequentialOptimalFor net sp bp y vars) :
    IsSequentialStage2Optimal net sp bp y vars := h.2
lemma IsSequentialOptimalFor.isSequentialStage2Feasible
    (h : IsSequentialOptimalFor net sp bp y vars) :
    IsSequentialStage2Feasible net sp bp y vars := h.2.isSequentialStage2Feasible
lemma IsSequentialOptimalFor.isSequentialFeasibleFor (h : IsSequentialOptimalFor net sp bp y vars) :
    IsSequentialFeasibleFor net sp bp y vars := ⟨h.1, h.2.isSequentialStage2Feasible⟩
lemma IsSequentialOptimalFor.isSequentialFeasible (h : IsSequentialOptimalFor net sp bp y vars) :
    IsSequentialFeasible net sp bp vars := h.isSequentialFeasibleFor.isSequentialFeasible
lemma IsSequentialOptimalFor.knockouts_eq (h : IsSequentialOptimalFor net sp bp y vars) :
    vars.knockouts = y := h.2.knockouts_eq
lemma IsSequentialOptimalFor.isSimulKnockReactorFeasible
    (h : IsSequentialOptimalFor net sp bp y vars) :
    IsSimulKnockReactorFeasible net sp bp vars := h.2.isSimulKnockReactorFeasible
lemma IsSequentialOptimalFor.le_hourlyCost (h : IsSequentialOptimalFor net sp bp y vars)
    (h' : IsSequentialStage2Feasible net sp bp y vars') :
    hourlyCost bp vars ≤ hourlyCost bp vars' := h.2.le_hourlyCost h'
lemma IsSequentialOptimalFor.le_specificCost (h : IsSequentialOptimalFor net sp bp y vars)
    (h' : IsSequentialStage2Feasible net sp bp y vars') (htA : 0 < bp.tAnnual)
    (hCap : 0 < bp.annualProdCapacity) : specificCost bp vars ≤ specificCost bp vars' :=
  h.2.le_specificCost h' htA hCap

/-- Global two-stage sequential optimality across all `OptKnock`-optimal knockout vectors. -/
def IsSequentialGlobalOptimal (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) : Prop :=
  IsSequentialFeasible net sp bp vars ∧
    ∀ vars', IsSequentialFeasible net sp bp vars' → hourlyCost bp vars ≤ hourlyCost bp vars'
lemma isSequentialGlobalOptimal_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    IsSequentialGlobalOptimal net sp bp vars = (IsSequentialFeasible net sp bp vars ∧
      ∀ vars', IsSequentialFeasible net sp bp vars' → hourlyCost bp vars ≤ hourlyCost bp vars') :=
  rfl
@[grind =] lemma isSequentialGlobalOptimal_iff : IsSequentialGlobalOptimal net sp bp vars ↔
    IsSequentialFeasible net sp bp vars ∧ ∀ vars',
      IsSequentialFeasible net sp bp vars' → hourlyCost bp vars ≤ hourlyCost bp vars' := .rfl
lemma IsSequentialGlobalOptimal.isSequentialFeasible
    (h : IsSequentialGlobalOptimal net sp bp vars) : IsSequentialFeasible net sp bp vars := h.1
lemma IsSequentialGlobalOptimal.isOptKnockOptimal (h : IsSequentialGlobalOptimal net sp bp vars) :
    ∃ v₁ : R → ℝ, IsOptKnockOptimal net sp vars.knockouts v₁ := h.1.isOptKnockOptimal
lemma IsSequentialGlobalOptimal.isSimulKnockReactorFeasible
    (h : IsSequentialGlobalOptimal net sp bp vars) :
    IsSimulKnockReactorFeasible net sp bp vars := h.1.isSimulKnockReactorFeasible
lemma IsSequentialGlobalOptimal.le_hourlyCost (h : IsSequentialGlobalOptimal net sp bp vars)
    (h' : IsSequentialFeasible net sp bp vars') :
    hourlyCost bp vars ≤ hourlyCost bp vars' := h.2 vars' h'
lemma IsSequentialGlobalOptimal.le_specificCost (h : IsSequentialGlobalOptimal net sp bp vars)
    (h' : IsSequentialFeasible net sp bp vars') (htA : 0 < bp.tAnnual)
    (hCap : 0 < bp.annualProdCapacity) : specificCost bp vars ≤ specificCost bp vars' :=
  (isMin_hourlyCost_iff_isMin_specificCost htA hCap).mp (h.le_hourlyCost h')
end Bilevel

section SingleLevel
variable {M R KO : Type*} [Fintype M] [Fintype R] [Fintype KO] [DecidableEq R]

/-- Single-level strong-duality feasibility for sequential design using Stage-1 `OptKnock` duals
`d₁` and Stage-2 `SimulKnockReactor` duals `d₂`. -/
def IsSequentialSingleLevelFeasible (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) (v₁ : R → ℝ)
    (d₁ d₂ : FBADuals M R) : Prop :=
  IsOptKnockSingleLevelFeasible net sp vars.knockouts v₁ d₁ ∧
    (∀ y' v' d', IsOptKnockSingleLevelFeasible net sp y' v' d' →
      optKnockObj net v' ≤ optKnockObj net v₁) ∧
    IsSimulKnockReactorSingleLevelFeasible net sp bp vars d₂
lemma isSequentialSingleLevelFeasible_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) (v₁ : R → ℝ)
    (d₁ d₂ : FBADuals M R) : IsSequentialSingleLevelFeasible net sp bp vars v₁ d₁ d₂ =
      (IsOptKnockSingleLevelFeasible net sp vars.knockouts v₁ d₁ ∧
        (∀ y' v' d', IsOptKnockSingleLevelFeasible net sp y' v' d' →
          optKnockObj net v' ≤ optKnockObj net v₁) ∧
        IsSimulKnockReactorSingleLevelFeasible net sp bp vars d₂) := rfl
variable {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
  {vars : BioreactorVars R KO} {v₁ : R → ℝ} {d₁ d₂ : FBADuals M R}
@[simp, grind =] lemma isSequentialSingleLevelFeasible_iff :
    IsSequentialSingleLevelFeasible net sp bp vars v₁ d₁ d₂ ↔
      IsOptKnockSingleLevelFeasible net sp vars.knockouts v₁ d₁ ∧
        (∀ y' v' d', IsOptKnockSingleLevelFeasible net sp y' v' d' →
          optKnockObj net v' ≤ optKnockObj net v₁) ∧
        IsSimulKnockReactorSingleLevelFeasible net sp bp vars d₂ := .rfl
lemma IsSequentialSingleLevelFeasible.isOptKnockSingleLevelFeasible
    (h : IsSequentialSingleLevelFeasible net sp bp vars v₁ d₁ d₂) :
    IsOptKnockSingleLevelFeasible net sp vars.knockouts v₁ d₁ := h.1
lemma IsSequentialSingleLevelFeasible.le_optKnockObj
    (h : IsSequentialSingleLevelFeasible net sp bp vars v₁ d₁ d₂)
    {y' : KO → ℝ} {v' : R → ℝ} {d' : FBADuals M R}
    (h' : IsOptKnockSingleLevelFeasible net sp y' v' d') :
    optKnockObj net v' ≤ optKnockObj net v₁ := h.2.1 y' v' d' h'
lemma IsSequentialSingleLevelFeasible.isSimulKnockReactorSingleLevelFeasible
    (h : IsSequentialSingleLevelFeasible net sp bp vars v₁ d₁ d₂) :
    IsSimulKnockReactorSingleLevelFeasible net sp bp vars d₂ := h.2.2
lemma IsSequentialSingleLevelFeasible.isSequentialFeasible
    (h : IsSequentialSingleLevelFeasible net sp bp vars v₁ d₁ d₂) :
    IsSequentialFeasible net sp bp vars := by
  refine ⟨⟨v₁, h.isOptKnockSingleLevelFeasible.isOptKnockFeasible, fun y' v' hv' ↦ ?_⟩,
    h.isSimulKnockReactorSingleLevelFeasible.isSimulKnockReactorFeasible⟩
  obtain ⟨d', hd'⟩ := isOptKnockFeasible_iff_exists_singleLevel.mp hv'; exact h.le_optKnockObj hd'

/-- **Bilevel-to-single-level strong-duality equivalence for sequential design**: `vars` is
sequentially feasible iff there exist `(v₁, d₁, d₂)` satisfying Stage-1 and Stage-2 single-level
conditions. -/
theorem isSequentialFeasible_iff_exists_singleLevel :
    IsSequentialFeasible net sp bp vars ↔
      ∃ v₁ d₁ d₂, IsSequentialSingleLevelFeasible net sp bp vars v₁ d₁ d₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, _, h⟩ ↦ h.isSequentialFeasible⟩
  obtain ⟨v₁, hv₁⟩ := h.isOptKnockOptimal
  obtain ⟨d₁, hd₁⟩ := isOptKnockFeasible_iff_exists_singleLevel.mp hv₁.isOptKnockFeasible
  obtain ⟨d₂, hd₂⟩ :=
    isSimulKnockReactorFeasible_iff_exists_singleLevel.mp h.isSimulKnockReactorFeasible
  exact ⟨v₁, d₁, d₂, hd₁, fun _ _ _ h' ↦ hv₁.le_optKnockObj h'.isOptKnockFeasible, hd₂⟩
end SingleLevel
end SequentialFormulation

/-! ### Table 2 outcome classification -/

section Table2Classification

/-- The five Table 2 comparison outcomes between sequential `OptKnock` + `SimulKnockReactor`
and simultaneous `SimulKnockReactor`. -/
inductive SequentialComparisonOutcome : Type
  /-- Outcome (A): both feasible, every optimal `SimulKnockReactor` design uses knockouts `y`. -/
  | outcomeA
  /-- Outcome (B): both feasible, different optimal knockouts achieve equal optimal hourly cost. -/
  | outcomeB
  /-- Outcome (C): both feasible, `SimulKnockReactor` uses different knockouts and lower cost. -/
  | outcomeC
  /-- Outcome (D): sequential Stage 2 infeasible at `y`, `SimulKnockReactor` feasible. -/
  | outcomeD
  /-- Outcome (E): both sequential Stage 2 (at `y`) and `SimulKnockReactor` infeasible. -/
  | outcomeE
  deriving DecidableEq, Repr

variable {M R KO : Type*} [Fintype R] [Fintype KO]

/-- Classification predicate stating when an `OptKnock`-optimal knockout vector `y` exhibits
Table 2 outcome `out`. -/
def HasSequentialComparisonOutcome (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (y : KO → ℝ) (out : SequentialComparisonOutcome) : Prop :=
  (∃ v₁, IsOptKnockOptimal net sp y v₁) ∧ match out with
    | .outcomeA => (∃ vS, IsSequentialStage2Optimal net sp bp y vS) ∧
        (∃ vM, IsSimulKnockReactorOptimal net sp bp vM) ∧
        ∀ vM, IsSimulKnockReactorOptimal net sp bp vM → vM.knockouts = y
    | .outcomeB => ∃ vS vM, IsSequentialStage2Optimal net sp bp y vS ∧
        IsSimulKnockReactorOptimal net sp bp vM ∧ vM.knockouts ≠ y ∧
        hourlyCost bp vM = hourlyCost bp vS
    | .outcomeC => ∃ vS vM, IsSequentialStage2Optimal net sp bp y vS ∧
        IsSimulKnockReactorOptimal net sp bp vM ∧ vM.knockouts ≠ y ∧
        hourlyCost bp vM < hourlyCost bp vS
    | .outcomeD => (¬ ∃ vS, IsSequentialStage2Feasible net sp bp y vS) ∧
        (∃ vM, IsSimulKnockReactorFeasible net sp bp vM)
    | .outcomeE => (¬ ∃ vS, IsSequentialStage2Feasible net sp bp y vS) ∧
        (¬ ∃ vM, IsSimulKnockReactorFeasible net sp bp vM)
lemma hasSequentialComparisonOutcome_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (y : KO → ℝ) (out : SequentialComparisonOutcome) :
    HasSequentialComparisonOutcome net sp bp y out =
      ((∃ v₁, IsOptKnockOptimal net sp y v₁) ∧ match out with
        | .outcomeA => (∃ vS, IsSequentialStage2Optimal net sp bp y vS) ∧
            (∃ vM, IsSimulKnockReactorOptimal net sp bp vM) ∧
            ∀ vM, IsSimulKnockReactorOptimal net sp bp vM → vM.knockouts = y
        | .outcomeB => ∃ vS vM, IsSequentialStage2Optimal net sp bp y vS ∧
            IsSimulKnockReactorOptimal net sp bp vM ∧ vM.knockouts ≠ y ∧
            hourlyCost bp vM = hourlyCost bp vS
        | .outcomeC => ∃ vS vM, IsSequentialStage2Optimal net sp bp y vS ∧
            IsSimulKnockReactorOptimal net sp bp vM ∧ vM.knockouts ≠ y ∧
            hourlyCost bp vM < hourlyCost bp vS
        | .outcomeD => (¬ ∃ vS, IsSequentialStage2Feasible net sp bp y vS) ∧
            (∃ vM, IsSimulKnockReactorFeasible net sp bp vM)
        | .outcomeE => (¬ ∃ vS, IsSequentialStage2Feasible net sp bp y vS) ∧
            (¬ ∃ vM, IsSimulKnockReactorFeasible net sp bp vM)) := rfl
variable {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
  {y : KO → ℝ} {out : SequentialComparisonOutcome}
@[grind =] lemma hasSequentialComparisonOutcome_iff :
    HasSequentialComparisonOutcome net sp bp y out ↔
      (∃ v₁, IsOptKnockOptimal net sp y v₁) ∧ match out with
        | .outcomeA => (∃ vS, IsSequentialStage2Optimal net sp bp y vS) ∧
            (∃ vM, IsSimulKnockReactorOptimal net sp bp vM) ∧
            ∀ vM, IsSimulKnockReactorOptimal net sp bp vM → vM.knockouts = y
        | .outcomeB => ∃ vS vM, IsSequentialStage2Optimal net sp bp y vS ∧
            IsSimulKnockReactorOptimal net sp bp vM ∧ vM.knockouts ≠ y ∧
            hourlyCost bp vM = hourlyCost bp vS
        | .outcomeC => ∃ vS vM, IsSequentialStage2Optimal net sp bp y vS ∧
            IsSimulKnockReactorOptimal net sp bp vM ∧ vM.knockouts ≠ y ∧
            hourlyCost bp vM < hourlyCost bp vS
        | .outcomeD => (¬ ∃ vS, IsSequentialStage2Feasible net sp bp y vS) ∧
            (∃ vM, IsSimulKnockReactorFeasible net sp bp vM)
        | .outcomeE => (¬ ∃ vS, IsSequentialStage2Feasible net sp bp y vS) ∧
            (¬ ∃ vM, IsSimulKnockReactorFeasible net sp bp vM) := .rfl
lemma HasSequentialComparisonOutcome.isOptKnockOptimal
    (h : HasSequentialComparisonOutcome net sp bp y out) :
    ∃ v₁ : R → ℝ, IsOptKnockOptimal net sp y v₁ := h.1
end Table2Classification

/-! ### Core mathematical theorems (Section 3.3, ll. 950–956 and Table 2) -/

section CoreTheorems
variable {M R KO : Type*} [Fintype R] [Fintype KO]
  {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
  {y : KO → ℝ} {varsSeq varsSim : BioreactorVars R KO}

/-- Every sequentially feasible design yields simultaneous `SimulKnockReactor` feasibility. -/
theorem sequentialFeasible_implies_simultaneousFeasible :
    (∃ varsSeq, IsSequentialFeasible net sp bp varsSeq) →
      ∃ varsSim, IsSimulKnockReactorFeasible net sp bp varsSim :=
  fun ⟨varsSeq, h⟩ ↦ ⟨varsSeq, h.isSimulKnockReactorFeasible⟩

/-- **Empty cell of Table 2 (l. 951)**: sequential feasibility and simultaneous infeasibility
cannot coexist, either globally or for a fixed `y`. -/
theorem not_sequentialFeasible_and_simultaneousInfeasible :
    ¬ ((∃ varsSeq, IsSequentialFeasible net sp bp varsSeq) ∧
        ¬ (∃ varsSim, IsSimulKnockReactorFeasible net sp bp varsSim)) :=
  fun ⟨hSeq, hNotSim⟩ ↦ hNotSim (sequentialFeasible_implies_simultaneousFeasible hSeq)

/-- **Simultaneous cost domination (ll. 954–955)**: any optimal `SimulKnockReactor` design has
hourly cost at most any sequentially feasible design (and specific cost under positive `tAnnual`
and `annualProdCapacity`). -/
theorem simultaneousOpt_le_sequentialFeasible (hSim : IsSimulKnockReactorOptimal net sp bp varsSim)
    (hSeq : IsSequentialFeasible net sp bp varsSeq) :
    hourlyCost bp varsSim ≤ hourlyCost bp varsSeq ∧
      (0 < bp.tAnnual → 0 < bp.annualProdCapacity →
        specificCost bp varsSim ≤ specificCost bp varsSeq) :=
  ⟨hSim.le_hourlyCost hSeq.isSimulKnockReactorFeasible, fun htA hCap ↦
    (isMin_hourlyCost_iff_isMin_specificCost htA hCap).mp
      (hSim.le_hourlyCost hSeq.isSimulKnockReactorFeasible)⟩

/-- **Simultaneous cost domination over `IsSequentialOptimalFor` (ll. 954–955)**: any optimal
`SimulKnockReactor` design beats any Stage-2 optimal sequential design for `y` in hourly and
specific cost. -/
theorem simultaneousOpt_le_sequentialOptimalFor
    (hSim : IsSimulKnockReactorOptimal net sp bp varsSim)
    (hSeq : IsSequentialOptimalFor net sp bp y varsSeq) :
    hourlyCost bp varsSim ≤ hourlyCost bp varsSeq ∧
      (0 < bp.tAnnual → 0 < bp.annualProdCapacity →
        specificCost bp varsSim ≤ specificCost bp varsSeq) :=
  simultaneousOpt_le_sequentialFeasible hSim hSeq.isSequentialFeasible

/-- Simultaneous optimality beats any globally optimal sequential design in `hourlyCost`. -/
theorem simultaneousOpt_le_sequentialGlobalOptimal
    (hSim : IsSimulKnockReactorOptimal net sp bp varsSim)
    (hSeq : IsSequentialGlobalOptimal net sp bp varsSeq) :
    hourlyCost bp varsSim ≤ hourlyCost bp varsSeq :=
  (simultaneousOpt_le_sequentialFeasible hSim hSeq.isSequentialFeasible).1

/-- **Equal optimal cost under matching knockouts (l. 953, Stage-2 version)**: matching knockouts
between a `SimulKnockReactor`-optimal design and a Stage-2 optimal design force equal costs. -/
theorem eq_optCost_of_same_knockouts_stage2 (hSim : IsSimulKnockReactorOptimal net sp bp varsSim)
    (hSeq : IsSequentialStage2Optimal net sp bp y varsSeq)
    (hEq : varsSim.knockouts = varsSeq.knockouts) :
    hourlyCost bp varsSim = hourlyCost bp varsSeq ∧
      specificCost bp varsSim = specificCost bp varsSeq := by
  have hCost := le_antisymm (hSim.le_hourlyCost hSeq.isSimulKnockReactorFeasible)
    (hSeq.le_hourlyCost ⟨hEq.trans hSeq.knockouts_eq, hSim.isSimulKnockReactorFeasible⟩)
  exact ⟨hCost, by rw [specificCost_apply, specificCost_apply, hCost]⟩

/-- **Equal optimal cost under matching knockouts (l. 953)**: matching knockouts between a
`SimulKnockReactor`-optimal design and a sequentially optimal design for `y` force equal costs. -/
theorem eq_optCost_of_same_knockouts (hSim : IsSimulKnockReactorOptimal net sp bp varsSim)
    (hSeq : IsSequentialOptimalFor net sp bp y varsSeq)
    (hEq : varsSim.knockouts = varsSeq.knockouts) :
    hourlyCost bp varsSim = hourlyCost bp varsSeq ∧
      specificCost bp varsSim = specificCost bp varsSeq :=
  eq_optCost_of_same_knockouts_stage2 hSim hSeq.isSequentialStage2Optimal hEq

/-- **Strict cost improvement requires different knockouts**: any `SimulKnockReactor`-feasible
design strictly cheaper than a Stage-2 optimal design for `y` has `varsSim.knockouts ≠ y`. -/
theorem not_same_knockouts_of_strict_cost_improvement
    (hSim : IsSimulKnockReactorFeasible net sp bp varsSim)
    (hSeq : IsSequentialStage2Optimal net sp bp y varsSeq)
    (hLt : hourlyCost bp varsSim < hourlyCost bp varsSeq) : varsSim.knockouts ≠ y :=
  fun hEq ↦ not_le_of_gt hLt (hSeq.le_hourlyCost ⟨hEq, hSim⟩)

private lemma stage2Opt_eq_hourlyCost {vars₁ vars₂ : BioreactorVars R KO}
    (h₁ : IsSequentialStage2Optimal net sp bp y vars₁)
    (h₂ : IsSequentialStage2Optimal net sp bp y vars₂) :
    hourlyCost bp vars₁ = hourlyCost bp vars₂ :=
  le_antisymm (h₁.le_hourlyCost h₂.isSequentialStage2Feasible)
    (h₂.le_hourlyCost h₁.isSequentialStage2Feasible)

private lemma simOpt_eq_hourlyCost {vars₁ vars₂ : BioreactorVars R KO}
    (h₁ : IsSimulKnockReactorOptimal net sp bp vars₁)
    (h₂ : IsSimulKnockReactorOptimal net sp bp vars₂) :
    hourlyCost bp vars₁ = hourlyCost bp vars₂ :=
  le_antisymm (h₁.le_hourlyCost h₂.isSimulKnockReactorFeasible)
    (h₂.le_hourlyCost h₁.isSimulKnockReactorFeasible)

/-- In Table 2 outcome (A), any Stage-2 and `SimulKnockReactor` optima share knockouts `y` and
attain equal hourly and specific costs. -/
theorem HasSequentialComparisonOutcome.eq_optCost_of_outcomeA
    (hA : HasSequentialComparisonOutcome net sp bp y .outcomeA)
    (hSeq : IsSequentialStage2Optimal net sp bp y varsSeq)
    (hSim : IsSimulKnockReactorOptimal net sp bp varsSim) :
    varsSim.knockouts = y ∧ hourlyCost bp varsSim = hourlyCost bp varsSeq ∧
      specificCost bp varsSim = specificCost bp varsSeq :=
  ⟨hA.2.2.2 varsSim hSim, eq_optCost_of_same_knockouts_stage2 hSim hSeq
    ((hA.2.2.2 varsSim hSim).trans hSeq.knockouts_eq.symm)⟩

/-- In Table 2 outcome (B), any Stage-2 and `SimulKnockReactor` optima attain equal hourly and
specific costs. -/
theorem HasSequentialComparisonOutcome.eq_optCost_of_outcomeB
    (hB : HasSequentialComparisonOutcome net sp bp y .outcomeB)
    (hSeq : IsSequentialStage2Optimal net sp bp y varsSeq)
    (hSim : IsSimulKnockReactorOptimal net sp bp varsSim) :
    hourlyCost bp varsSim = hourlyCost bp varsSeq ∧
      specificCost bp varsSim = specificCost bp varsSeq := by
  obtain ⟨varsSeq', varsSim', hSeq', hSim', _, hCost'⟩ := hB.2
  have hCost : hourlyCost bp varsSim = hourlyCost bp varsSeq := by
    rw [simOpt_eq_hourlyCost hSim hSim', hCost', stage2Opt_eq_hourlyCost hSeq' hSeq]
  exact ⟨hCost, by rw [specificCost_apply, specificCost_apply, hCost]⟩

/-- In Table 2 outcome (C), any Stage-2 and `SimulKnockReactor` optima have different knockouts and
strictly lower simultaneous hourly cost. -/
theorem HasSequentialComparisonOutcome.lt_hourlyCost_of_outcomeC
    (hC : HasSequentialComparisonOutcome net sp bp y .outcomeC)
    (hSeq : IsSequentialStage2Optimal net sp bp y varsSeq)
    (hSim : IsSimulKnockReactorOptimal net sp bp varsSim) :
    varsSim.knockouts ≠ y ∧ hourlyCost bp varsSim < hourlyCost bp varsSeq := by
  obtain ⟨varsSeq', varsSim', hSeq', hSim', _, hLt'⟩ := hC.2
  have hLt : hourlyCost bp varsSim < hourlyCost bp varsSeq := by
    rwa [simOpt_eq_hourlyCost hSim hSim', ← stage2Opt_eq_hourlyCost hSeq' hSeq]
  exact ⟨not_same_knockouts_of_strict_cost_improvement hSim.isSimulKnockReactorFeasible hSeq hLt,
    hLt⟩

private lemma outcome_stage2Feas {out : SequentialComparisonOutcome}
    (h : HasSequentialComparisonOutcome net sp bp y out)
    (hout : out = .outcomeA ∨ out = .outcomeB ∨ out = .outcomeC) :
    ∃ vS, IsSequentialStage2Feasible net sp bp y vS := by
  rcases hout with rfl | rfl | rfl
  · exact ⟨_, h.2.1.choose_spec.isSequentialStage2Feasible⟩
  · obtain ⟨vS, _, hS, _⟩ := h.2; exact ⟨vS, hS.isSequentialStage2Feasible⟩
  · obtain ⟨vS, _, hS, _⟩ := h.2; exact ⟨vS, hS.isSequentialStage2Feasible⟩

private lemma outcome_simFeas {out : SequentialComparisonOutcome}
    (h : HasSequentialComparisonOutcome net sp bp y out) (hout : out ≠ .outcomeE) :
    ∃ vM, IsSimulKnockReactorFeasible net sp bp vM := by
  cases out with
  | outcomeA => exact ⟨_, h.2.2.1.choose_spec.isSimulKnockReactorFeasible⟩
  | outcomeB => obtain ⟨_, vM, _, hM, _⟩ := h.2; exact ⟨vM, hM.isSimulKnockReactorFeasible⟩
  | outcomeC => obtain ⟨_, vM, _, hM, _⟩ := h.2; exact ⟨vM, hM.isSimulKnockReactorFeasible⟩
  | outcomeD => exact h.2.2
  | outcomeE => exact False.elim (hout rfl)

/-- **Pairwise mutual exclusivity of Table 2 outcomes**: at most one outcome in
`(outcomeA .. outcomeE)` holds for a given `(net, sp, bp, y)`. -/
theorem sequentialComparisonOutcome_pairwise_disjoint {out₁ out₂ : SequentialComparisonOutcome}
    (h₁ : HasSequentialComparisonOutcome net sp bp y out₁)
    (h₂ : HasSequentialComparisonOutcome net sp bp y out₂) : out₁ = out₂ := by
  cases out₁ <;> cases out₂
  any_goals rfl
  any_goals try exact False.elim (h₁.2.2 (outcome_simFeas h₂ (by decide)))
  any_goals try exact False.elim (h₂.2.2 (outcome_simFeas h₁ (by decide)))
  any_goals try exact False.elim (h₁.2.1 (outcome_stage2Feas h₂ (by simp)))
  any_goals try exact False.elim (h₂.2.1 (outcome_stage2Feas h₁ (by simp)))
  · obtain ⟨_, vM, _, hM, hNe, _⟩ := h₂.2; exact False.elim (hNe (h₁.2.2.2 vM hM))
  · obtain ⟨_, _, hS, hM, _⟩ := h₂.2
    linarith [(h₁.eq_optCost_of_outcomeA hS hM).2.1, (h₂.lt_hourlyCost_of_outcomeC hS hM).2]
  · obtain ⟨_, vM, _, hM, hNe, _⟩ := h₁.2; exact False.elim (hNe (h₂.2.2.2 vM hM))
  · obtain ⟨_, _, hS, hM, _⟩ := h₂.2
    linarith [(h₁.eq_optCost_of_outcomeB hS hM).1, (h₂.lt_hourlyCost_of_outcomeC hS hM).2]
  · obtain ⟨_, _, hS, hM, _⟩ := h₁.2
    linarith [(h₂.eq_optCost_of_outcomeA hS hM).2.1, (h₁.lt_hourlyCost_of_outcomeC hS hM).2]
  · obtain ⟨_, _, hS, hM, _⟩ := h₁.2
    linarith [(h₂.eq_optCost_of_outcomeB hS hM).1, (h₁.lt_hourlyCost_of_outcomeC hS hM).2]

/-- **Table 2 classification theorem**: given any `OptKnock`-optimal
knockout vector `y` (assuming attained optima when feasible), a unique Table 2 outcome holds. -/
theorem sequentialComparisonOutcome_of_optKnock
    (hy : ∃ v₁ : R → ℝ, IsOptKnockOptimal net sp y v₁)
    (hAttSeq : (∃ vS, IsSequentialStage2Feasible net sp bp y vS) →
      ∃ vS, IsSequentialStage2Optimal net sp bp y vS)
    (hAttSim : (∃ vM, IsSimulKnockReactorFeasible net sp bp vM) →
      ∃ vM, IsSimulKnockReactorOptimal net sp bp vM) :
    ∃! out : SequentialComparisonOutcome, HasSequentialComparisonOutcome net sp bp y out := by
  classical
  have hEx : ∃ out, HasSequentialComparisonOutcome net sp bp y out := by
    by_cases hSeqFeas : ∃ vS, IsSequentialStage2Feasible net sp bp y vS
    · obtain ⟨varsSeq, hSeq⟩ := hAttSeq hSeqFeas
      obtain ⟨varsSim, hSim⟩ := hAttSim ⟨varsSeq, hSeq.isSimulKnockReactorFeasible⟩
      rcases lt_or_eq_of_le (hSim.le_hourlyCost hSeq.isSimulKnockReactorFeasible) with hLt | hEq
      · exact ⟨.outcomeC, hy, varsSeq, varsSim, hSeq, hSim,
          not_same_knockouts_of_strict_cost_improvement hSim.isSimulKnockReactorFeasible hSeq hLt,
          hLt⟩
      · by_cases hAll : ∀ vM, IsSimulKnockReactorOptimal net sp bp vM → vM.knockouts = y
        · exact ⟨.outcomeA, hy, ⟨varsSeq, hSeq⟩, ⟨varsSim, hSim⟩, hAll⟩
        · push Not at hAll; obtain ⟨varsSim', hSim', hNe⟩ := hAll
          exact ⟨.outcomeB, hy, varsSeq, varsSim', hSeq, hSim', hNe,
            (simOpt_eq_hourlyCost hSim' hSim).trans hEq⟩
    · by_cases hSimFeas : ∃ vM, IsSimulKnockReactorFeasible net sp bp vM
      · exact ⟨.outcomeD, hy, hSeqFeas, hSimFeas⟩
      · exact ⟨.outcomeE, hy, hSeqFeas, hSimFeas⟩
  obtain ⟨out, hOut⟩ := hEx
  exact ⟨out, hOut, fun out' hOut' ↦ sequentialComparisonOutcome_pairwise_disjoint hOut' hOut⟩

/-- **Exhaustiveness of Table 2**: every `OptKnock`-optimal knockout vector `y` (assuming attained
optima when feasible) satisfies one of `(outcomeA .. outcomeE)`. -/
theorem table2_outcomes_exhaustive
    (hy : ∃ v₁ : R → ℝ, IsOptKnockOptimal net sp y v₁)
    (hAttSeq : (∃ vS, IsSequentialStage2Feasible net sp bp y vS) →
      ∃ vS, IsSequentialStage2Optimal net sp bp y vS)
    (hAttSim : (∃ vM, IsSimulKnockReactorFeasible net sp bp vM) →
      ∃ vM, IsSimulKnockReactorOptimal net sp bp vM) :
    HasSequentialComparisonOutcome net sp bp y .outcomeA ∨
      HasSequentialComparisonOutcome net sp bp y .outcomeB ∨
      HasSequentialComparisonOutcome net sp bp y .outcomeC ∨
      HasSequentialComparisonOutcome net sp bp y .outcomeD ∨
      HasSequentialComparisonOutcome net sp bp y .outcomeE := by
  obtain ⟨out, hOut, _⟩ := sequentialComparisonOutcome_of_optKnock hy hAttSeq hAttSim
  rcases out with _ | _ | _ | _ | _
  · exact .inl hOut
  · exact .inr (.inl hOut)
  · exact .inr (.inr (.inl hOut))
  · exact .inr (.inr (.inr (.inl hOut)))
  · exact .inr (.inr (.inr (.inr hOut)))

/-- **Stage-2 optimal existence**: under physical strain and bioreactor parameters, positive
minimum biomass growth, positive substrate/acid/base prices, and positive oxygen uptake on all
FBA-optimal fluxes for fixed knockouts `y`, any feasible Stage-2 problem admits an optimal
solution. -/
theorem exists_isSequentialStage2Optimal_of_feasible
    (hsp : IsPhysicalStrainParams sp) (hbp : IsPhysicalBioreactorParams bp)
    (hBioMin : 0 < sp.biomassFraction * net.vBioWT)
    (hCostS : 0 < bp.costS) (hCostAcid : 0 < bp.costAcid) (hCostBase : 0 < bp.costBase)
    (hO2Pos : ∀ v : R → ℝ, IsFBAPrimalOptimal net sp y v → 0 < v net.oxygenIdx)
    (hne : ∃ vars : BioreactorVars R KO, IsSequentialStage2Feasible net sp bp y vars) :
    ∃ varsOpt : BioreactorVars R KO, IsSequentialStage2Optimal net sp bp y varsOpt := by
  obtain ⟨vars₀, hvars₀⟩ := hne
  obtain ⟨varsOpt, hy, hFeas, hMin⟩ :=
    exists_isSimulKnockReactorOptimal_fixed_knockouts_of_feasible
      hsp hbp hBioMin hCostS hCostAcid hCostBase hO2Pos ⟨vars₀, hvars₀.1, hvars₀.2⟩
  exact ⟨varsOpt, ⟨hy, hFeas⟩, fun vars' h' ↦ hMin vars' h'.1 h'.2⟩

/-- **Compact Table 2 classification theorem**: under physical strain
and bioreactor parameters, positive minimum biomass growth, positive substrate/acid/base prices,
and positive oxygen uptake on all FBA-optimal fluxes, any `OptKnock`-optimal knockout vector `y`
exhibits a unique Table 2 outcome without external attainment hypotheses. -/
theorem sequentialComparisonOutcome_of_optKnock_compact
    (hy : ∃ v₁ : R → ℝ, IsOptKnockOptimal net sp y v₁)
    (hsp : IsPhysicalStrainParams sp) (hbp : IsPhysicalBioreactorParams bp)
    (hBioMin : 0 < sp.biomassFraction * net.vBioWT)
    (hCostS : 0 < bp.costS) (hCostAcid : 0 < bp.costAcid) (hCostBase : 0 < bp.costBase)
    (hO2Pos : ∀ (y' : KO → ℝ) (v : R → ℝ),
      Optimization.IsBinaryVec y' → knockoutCount y' ≤ (sp.maxKnockouts : ℝ) →
      IsFBAPrimalOptimal net sp y' v → 0 < v net.oxygenIdx) :
    ∃! out : SequentialComparisonOutcome, HasSequentialComparisonOutcome net sp bp y out := by
  obtain ⟨v₁, hv₁⟩ := hy
  exact sequentialComparisonOutcome_of_optKnock ⟨v₁, hv₁⟩
    (exists_isSequentialStage2Optimal_of_feasible hsp hbp hBioMin hCostS hCostAcid hCostBase
      (fun v hv ↦ hO2Pos y v hv₁.isOptKnockFeasible.isBinaryVec
        hv₁.isOptKnockFeasible.knockoutCount_le hv))
    (exists_isSimulKnockReactorOptimal_of_feasible
      hsp hbp hBioMin hCostS hCostAcid hCostBase hO2Pos)

/-- **Compact exhaustiveness of Table 2**: under physical strain and bioreactor parameters,
positive minimum biomass growth, positive substrate/acid/base prices, and positive oxygen uptake on
all FBA-optimal fluxes, every `OptKnock`-optimal knockout vector `y` satisfies one of
`(outcomeA .. outcomeE)`. -/
theorem table2_outcomes_exhaustive_compact
    (hy : ∃ v₁ : R → ℝ, IsOptKnockOptimal net sp y v₁)
    (hsp : IsPhysicalStrainParams sp) (hbp : IsPhysicalBioreactorParams bp)
    (hBioMin : 0 < sp.biomassFraction * net.vBioWT)
    (hCostS : 0 < bp.costS) (hCostAcid : 0 < bp.costAcid) (hCostBase : 0 < bp.costBase)
    (hO2Pos : ∀ (y' : KO → ℝ) (v : R → ℝ),
      Optimization.IsBinaryVec y' → knockoutCount y' ≤ (sp.maxKnockouts : ℝ) →
      IsFBAPrimalOptimal net sp y' v → 0 < v net.oxygenIdx) :
    HasSequentialComparisonOutcome net sp bp y .outcomeA ∨
      HasSequentialComparisonOutcome net sp bp y .outcomeB ∨
      HasSequentialComparisonOutcome net sp bp y .outcomeC ∨
      HasSequentialComparisonOutcome net sp bp y .outcomeD ∨
      HasSequentialComparisonOutcome net sp bp y .outcomeE := by
  obtain ⟨out, hOut, _⟩ :=
    sequentialComparisonOutcome_of_optKnock_compact hy hsp hbp hBioMin hCostS hCostAcid hCostBase
      hO2Pos
  rcases out with _ | _ | _ | _ | _
  · exact .inl hOut
  · exact .inr (.inl hOut)
  · exact .inr (.inr (.inl hOut))
  · exact .inr (.inr (.inr (.inl hOut)))
  · exact .inr (.inr (.inr (.inr hOut)))

/-- **Stage-1 `OptKnock` infeasibility implies simultaneous infeasibility**: if Stage 1
(`OptKnock`) admits no feasible `(y, v)`, then `SimulKnockReactor` is also infeasible. -/
theorem not_simultaneousFeasible_of_optKnockInfeasible
    (hNo : ¬ ∃ (y : KO → ℝ) (v : R → ℝ), IsOptKnockFeasible net sp y v) :
    ¬ ∃ vars : BioreactorVars R KO, IsSimulKnockReactorFeasible net sp bp vars :=
  fun ⟨vars, h⟩ ↦
    hNo ⟨vars.knockouts, vars.flux, h.isOptKnockFeasible⟩

/-- **Constructive Stage-1 (`OptKnock`) and simultaneous infeasibility witness**: on
`sampleNetwork` with biomass upper bound `vUpper 1 = 0`, the wild-type biomass threshold
`sampleStrainParams.biomassFraction * net.vBioWT` remains strictly positive while both Stage-1
`OptKnock` and simultaneous `SimulKnockReactor` are infeasible. -/
theorem exists_optKnockInfeasible_and_simultaneousInfeasible :
    let net : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) :=
      { sampleNetwork with vUpper := fun j ↦ match j with | 0 => 10 | 1 => 0 | 2 => 10 }
    0 < sampleStrainParams.biomassFraction * net.vBioWT ∧
      (¬ ∃ (y : Fin 2 → ℝ) (v : Fin 3 → ℝ), IsOptKnockFeasible net sampleStrainParams y v) ∧
      (¬ ∃ vars : BioreactorVars (Fin 3) (Fin 2),
        IsSimulKnockReactorFeasible net sampleStrainParams sampleBioreactorParams vars) := by
  intro net
  have hBioPos : 0 < sampleStrainParams.biomassFraction * net.vBioWT := by
    change (0 : ℝ) < (1 / 10) * 1
    linarith
  have hNoOK :
      ¬ ∃ (y : Fin 2 → ℝ) (v : Fin 3 → ℝ), IsOptKnockFeasible net sampleStrainParams y v := by
    rintro ⟨y, v, h⟩
    have hf := h.isFBAPrimalOptimal.isFBAPrimalFeasible
    have hGe := hf.bio_ge
    have hUp := hf.le_upper 1
    rw [upperFluxBound_apply, show net.vUpper 1 = 0 from rfl, zero_mul] at hUp
    change (1 / 10 : ℝ) * 1 ≤ v 1 at hGe
    linarith
  exact ⟨hBioPos, hNoOK, not_simultaneousFeasible_of_optKnockInfeasible hNoOK⟩

end CoreTheorems

end Papers.arxiv_2507_10128
