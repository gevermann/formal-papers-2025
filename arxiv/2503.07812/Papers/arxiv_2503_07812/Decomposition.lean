module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Lienkamp, Mike Hewitt, Axel
   Parmentier, Maximilian Schiffer, "Operational route planning under uncertainty for Demand
   Adaptive Systems", arXiv:2503.07812, https://arxiv.org/abs/2503.07812. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07812.Defs
public import PaperLib.Optimization.StochasticProgramming.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Scenario Decomposition, Consensus Heuristic, and Myopic Policy

Formalization of Section 4 (Methodology) of Lienkamp, Hewitt, Parmentier, and Schiffer,
*Operational route planning under uncertainty for Demand Adaptive Systems* (`arXiv:2503.07812`):

1. **Scenario subproblem optimal values (Problem 8)**: `subproblemOptVal` (repaired with subtour
   elimination), `subproblemOptValCompiled` (literal compiled formulation omitting subtour
   elimination), and equivalence with the full-information MILP with fixed acceptance variables
   (`subproblem_equiv_fullInfo_fixed`).
2. **Infeasible subproblem characterization (Theorem 1)**: Both the literal compiled
   (`infeasible_subproblem_iff_compiled`) and repaired (`infeasible_subproblem_iff`) versions,
   the facet correspondence on zero future requests (`subproblemFeasible_zero_future_iff`),
   the rejection counterpart (`feasible_subproblem_false_iff`), and scenario independence of
   subproblem feasibility.
3. **Sample-based approximation (Problem 6), two-stage stochastic program (Problems 4--5), and
   exact scenario decomposition (Equation 7)**: `SampleApproxFeasible`, `sampleApproxObjective`,
   `sampleApproxFixedOptVal`, `sampleApproxOptVal`, `weightedWithBotSum`, exact decomposition
   (`sampleApproxFixedOptVal_eq_decomp`, `sampleApproxOptVal_eq_decomp`), finite optimal value
   guarantee (`sampleApproxOptVal_ne_bot`), equivalence with the discrete two-stage program
   (`twoStageOptVal_eq_sampleApproxOptVal`), and the optimal acceptance rule
   (`exactDecompDecision`).
4. **Consensus-based heuristic (Section 4.1.2, Equations 9--10) and myopic policy (Section 4.2,
   Equation 11)**: `voteIndicator`, the literal weighted majority rule
   (`consensusDecisionLiteral`) together with a proof that it always rejects for `|Ω| ≥ 3`
   under probability weights (`consensusDecisionLiteral_eq_false_of_card_ge_three`), the
   normalized weighted majority rule (`consensusDecision`) matching unweighted majority under
   uniform weights (`consensusDecision_uniformWeights_iff`), unlinked scenario subproblems
   (`ConsensusSubproblemFeasible`), and the myopic decision rule (`myopicDecision`) shown to
   coincide with the Dirac-weighted exact decomposition (`exactDecompDecision_dirac_eq_myopic`).
-/

namespace Papers.arxiv_2503_07812

open scoped BigOperators

public section

/-! ### 1. Scenario Subproblem Optimal Values -/

section SubproblemOptVal

variable {V : Type*} [Fintype V] {n : ℕ} {R : Type*}

private lemma subproblemFeasible_bin {N : DASNetwork V n} {req : R → DASRequest N}
    {S : Finset R} {r₀ : R} {y₀ : Bool} {reqs : Finset R} {x y t}
    (h : SubproblemFeasible N req S r₀ y₀ reqs x y t) :
    IsBinaryArcVar N x ∧ IsBinaryReqVar reqs y := by
  rw [subproblemFeasible_iff, fullInfoFeasible_iff, routeFeasible_iff] at h
  exact ⟨h.1.1.1, h.1.2.1⟩

private lemma subproblemFeasibleCompiled_bin {N : DASNetwork V n} {req : R → DASRequest N}
    {S : Finset R} {r₀ : R} {y₀ : Bool} {reqs : Finset R} {x y t}
    (h : SubproblemFeasibleCompiled N req S r₀ y₀ reqs x y t) :
    IsBinaryArcVar N x ∧ IsBinaryReqVar reqs y := by
  rw [subproblemFeasibleCompiled_iff, routeFeasibleNoSubtour_iff] at h
  exact ⟨h.1.1, h.2.1⟩

/-- Optimal objective value in `WithBot ℝ` of the repaired scenario subproblem with subtour
elimination, returning `⊥` when infeasible. -/
noncomputable def subproblemOptVal (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (y₀ : Bool) (reqs : Finset R) : WithBot ℝ :=
  optValWithBot N req reqs (SubproblemFeasible N req S r₀ y₀ reqs)

lemma subproblemOptVal_def (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (y₀ : Bool) (reqs : Finset R) :
    subproblemOptVal N req S r₀ y₀ reqs =
      optValWithBot N req reqs (SubproblemFeasible N req S r₀ y₀ reqs) := by
  rfl

/-- Optimal objective value in `WithBot ℝ` of the literal compiled scenario subproblem omitting
subtour elimination, returning `⊥` when infeasible. -/
noncomputable def subproblemOptValCompiled (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (y₀ : Bool) (reqs : Finset R) : WithBot ℝ :=
  optValWithBot N req reqs (SubproblemFeasibleCompiled N req S r₀ y₀ reqs)

lemma subproblemOptValCompiled_def (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (y₀ : Bool) (reqs : Finset R) :
    subproblemOptValCompiled N req S r₀ y₀ reqs =
      optValWithBot N req reqs (SubproblemFeasibleCompiled N req S r₀ y₀ reqs) := by
  rfl

/-- The repaired scenario subproblem is literally the full-information MILP with previously
accepted requests fixed to `1` and the current request fixed to `y₀`. -/
theorem subproblem_equiv_fullInfo_fixed (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (y₀ : Bool) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ) :
    SubproblemFeasible N req S r₀ y₀ reqs x y t ↔
      FullInfoFeasible N req reqs x y t ∧ (∀ r ∈ S, y r = 1) ∧ y r₀ = if y₀ then 1 else 0 :=
  subproblemFeasible_iff N req S r₀ y₀ reqs x y t

/-- `subproblemOptVal` equals `⊥` if and only if the repaired subproblem is infeasible. -/
theorem subproblemOptVal_eq_bot_iff {N : DASNetwork V n} {req : R → DASRequest N}
    {S : Finset R} {r₀ : R} {y₀ : Bool} {reqs : Finset R} :
    subproblemOptVal N req S r₀ y₀ reqs = ⊥ ↔
      ¬ ∃ x y t, SubproblemFeasible N req S r₀ y₀ reqs x y t := by
  rw [subproblemOptVal_def, optValWithBot_eq_bot_iff]

/-- `subproblemOptValCompiled` equals `⊥` if and only if the compiled subproblem is infeasible. -/
theorem subproblemOptValCompiled_eq_bot_iff {N : DASNetwork V n} {req : R → DASRequest N}
    {S : Finset R} {r₀ : R} {y₀ : Bool} {reqs : Finset R} :
    subproblemOptValCompiled N req S r₀ y₀ reqs = ⊥ ↔
      ¬ ∃ x y t, SubproblemFeasibleCompiled N req S r₀ y₀ reqs x y t := by
  rw [subproblemOptValCompiled_def, optValWithBot_eq_bot_iff]

/-- Existence of an optimal solution for the repaired scenario subproblem whenever feasible. -/
theorem exists_subproblem_optimal {N : DASNetwork V n} {req : R → DASRequest N}
    {S : Finset R} {r₀ : R} {y₀ : Bool} {reqs : Finset R}
    (hfeas : ∃ x y t, SubproblemFeasible N req S r₀ y₀ reqs x y t) :
    ∃ x y t, SubproblemFeasible N req S r₀ y₀ reqs x y t ∧
      subproblemOptVal N req S r₀ y₀ reqs = (fullInfoObjective N req reqs x y : WithBot ℝ) ∧
      ∀ x' y' t', SubproblemFeasible N req S r₀ y₀ reqs x' y' t' →
        fullInfoObjective N req reqs x' y' ≤ fullInfoObjective N req reqs x y := by
  rw [subproblemOptVal_def]
  exact exists_optimal_of_feasible (fun _ _ _ h => subproblemFeasible_bin h) hfeas

/-- Existence of an optimal solution for the compiled scenario subproblem whenever feasible. -/
theorem exists_subproblemCompiled_optimal {N : DASNetwork V n} {req : R → DASRequest N}
    {S : Finset R} {r₀ : R} {y₀ : Bool} {reqs : Finset R}
    (hfeas : ∃ x y t, SubproblemFeasibleCompiled N req S r₀ y₀ reqs x y t) :
    ∃ x y t, SubproblemFeasibleCompiled N req S r₀ y₀ reqs x y t ∧
      subproblemOptValCompiled N req S r₀ y₀ reqs =
        (fullInfoObjective N req reqs x y : WithBot ℝ) ∧
      ∀ x' y' t', SubproblemFeasibleCompiled N req S r₀ y₀ reqs x' y' t' →
        fullInfoObjective N req reqs x' y' ≤ fullInfoObjective N req reqs x y := by
  rw [subproblemOptValCompiled_def]
  exact exists_optimal_of_feasible (fun _ _ _ h => subproblemFeasibleCompiled_bin h) hfeas

/-- Every feasible solution's objective is bounded above by `subproblemOptVal`. -/
theorem fullInfoObjective_le_subproblemOptVal {N : DASNetwork V n} {req : R → DASRequest N}
    {S : Finset R} {r₀ : R} {y₀ : Bool} {reqs : Finset R} {x y t}
    (hfeas : SubproblemFeasible N req S r₀ y₀ reqs x y t) :
    (fullInfoObjective N req reqs x y : WithBot ℝ) ≤ subproblemOptVal N req S r₀ y₀ reqs := by
  rw [subproblemOptVal_def]
  exact fullInfoObjective_le_optValWithBot (fun _ _ _ h => subproblemFeasible_bin h) hfeas

end SubproblemOptVal

/-! ### 2. Infeasible Subproblem Characterization and Scenario Independence -/

section InfeasibleSubproblem

variable {V : Type*} [Fintype V] {n : ℕ} {R : Type*}

private lemma isBinaryReqVar_of_zero_future [DecidableEq R] {S reqs : Finset R} {r₀ : R}
    {y : R → ℝ} (hzero : ∀ r ∈ reqs \ insert r₀ S, y r = 0)
    (hbin : IsBinaryReqVar (insert r₀ S) y) : IsBinaryReqVar reqs y := by
  rw [isBinaryReqVar_iff] at hbin ⊢
  intro r hr
  by_cases hmem : r ∈ insert r₀ S
  · exact hbin r hmem
  · exact Or.inl (hzero r (Finset.mem_sdiff.mpr ⟨hr, hmem⟩))

private lemma requestService_of_zero_future [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs : Finset R} {r₀ : R} {x : V → V → ℝ} {y : R → ℝ}
    (hx : IsBinaryArcVar N x) (hzero : ∀ r ∈ reqs \ insert r₀ S, y r = 0)
    (hserv : RequestService N req (insert r₀ S) x y) : RequestService N req reqs x y := by
  rw [requestService_iff] at hserv ⊢
  intro r hr
  by_cases hmem : r ∈ insert r₀ S
  · exact hserv r hmem
  · have hy0 : y r = 0 := hzero r (Finset.mem_sdiff.mpr ⟨hr, hmem⟩)
    rw [hy0]
    exact ⟨originFlow_nonneg hx, destFlow_nonneg hx⟩

/-- Facet correspondence for the repaired subproblem: restricting to solutions with `y_r = 0` on
all future requests `reqs \ insert r₀ S`, feasibility on `reqs` coincides with feasibility on
`insert r₀ S`. -/
theorem subproblemFeasible_zero_future_iff [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs : Finset R} {r₀ : R} {y₀ : Bool}
    (hS : S ⊆ reqs) (hr₀ : r₀ ∈ reqs) {x : V → V → ℝ} {y : R → ℝ} {t : Fin (n + 1) → ℝ}
    (hzero : ∀ r ∈ reqs \ insert r₀ S, y r = 0) :
    SubproblemFeasible N req S r₀ y₀ reqs x y t ↔
      SubproblemFeasible N req S r₀ y₀ (insert r₀ S) x y t := by
  have hsub : insert r₀ S ⊆ reqs := Finset.insert_subset hr₀ hS
  simp only [subproblemFeasible_iff, fullInfoFeasible_iff]
  constructor
  · rintro ⟨⟨hroute, hbin, hserv⟩, hacc, hy₀⟩
    rw [isBinaryReqVar_iff] at hbin
    rw [requestService_iff] at hserv
    exact ⟨⟨hroute, (isBinaryReqVar_iff _ _).mpr fun r hr => hbin r (hsub hr),
      (requestService_iff _ _ _ _ _).mpr fun r hr => hserv r (hsub hr)⟩, hacc, hy₀⟩
  · rintro ⟨⟨hroute, hbin, hserv⟩, hacc, hy₀⟩
    have hx : IsBinaryArcVar N x := (routeFeasible_iff N x t).mp hroute |>.1
    exact ⟨⟨hroute, isBinaryReqVar_of_zero_future hzero hbin,
      requestService_of_zero_future hx hzero hserv⟩, hacc, hy₀⟩

/-- Facet correspondence for the literal compiled subproblem omitting subtour elimination. -/
theorem subproblemFeasibleCompiled_zero_future_iff [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs : Finset R} {r₀ : R} {y₀ : Bool}
    (hS : S ⊆ reqs) (hr₀ : r₀ ∈ reqs) {x : V → V → ℝ} {y : R → ℝ} {t : Fin (n + 1) → ℝ}
    (hzero : ∀ r ∈ reqs \ insert r₀ S, y r = 0) :
    SubproblemFeasibleCompiled N req S r₀ y₀ reqs x y t ↔
      SubproblemFeasibleCompiled N req S r₀ y₀ (insert r₀ S) x y t := by
  have hsub : insert r₀ S ⊆ reqs := Finset.insert_subset hr₀ hS
  simp only [subproblemFeasibleCompiled_iff]
  constructor
  · rintro ⟨hroute, hbin, hserv, hacc, hy₀⟩
    rw [isBinaryReqVar_iff] at hbin
    rw [requestService_iff] at hserv
    exact ⟨hroute, (isBinaryReqVar_iff _ _).mpr fun r hr => hbin r (hsub hr),
      (requestService_iff _ _ _ _ _).mpr fun r hr => hserv r (hsub hr), hacc, hy₀⟩
  · rintro ⟨hroute, hbin, hserv, hacc, hy₀⟩
    have hx : IsBinaryArcVar N x := (routeFeasibleNoSubtour_iff N x t).mp hroute |>.1
    exact ⟨hroute, isBinaryReqVar_of_zero_future hzero hbin,
      requestService_of_zero_future hx hzero hserv, hacc, hy₀⟩

private lemma exists_subproblemFeasible_iff [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs : Finset R} {r₀ : R} {y₀ : Bool}
    (hS : S ⊆ reqs) (hr₀ : r₀ ∈ reqs) :
    (∃ x y t, SubproblemFeasible N req S r₀ y₀ reqs x y t) ↔
      (∃ x y t, SubproblemFeasible N req S r₀ y₀ (insert r₀ S) x y t) := by
  have hsub : insert r₀ S ⊆ reqs := Finset.insert_subset hr₀ hS
  constructor
  · rintro ⟨x, y, t, hfeas⟩
    rw [subproblemFeasible_iff, fullInfoFeasible_iff, isBinaryReqVar_iff,
      requestService_iff] at hfeas
    rcases hfeas with ⟨⟨hroute, hbin, hserv⟩, hacc, hy₀⟩
    refine ⟨x, y, t, ?_⟩
    rw [subproblemFeasible_iff, fullInfoFeasible_iff, isBinaryReqVar_iff, requestService_iff]
    exact ⟨⟨hroute, fun r hr => hbin r (hsub hr), fun r hr => hserv r (hsub hr)⟩, hacc, hy₀⟩
  · rintro ⟨x, y, t, hfeas⟩
    let y' : R → ℝ := fun r => if r ∈ insert r₀ S then y r else 0
    have hzero : ∀ r ∈ reqs \ insert r₀ S, y' r = 0 := by
      intro r hr
      have hnot : r ∉ insert r₀ S := (Finset.mem_sdiff.mp hr).2
      simp only [y', hnot, ↓reduceIte]
    have hfeas' : SubproblemFeasible N req S r₀ y₀ (insert r₀ S) x y' t := by
      rw [subproblemFeasible_iff, fullInfoFeasible_iff, isBinaryReqVar_iff,
        requestService_iff] at hfeas ⊢
      rcases hfeas with ⟨⟨hroute, hbin, hserv⟩, hacc, hy₀⟩
      refine ⟨⟨hroute, ?_, ?_⟩, ?_, ?_⟩
      · intro r hr
        simp only [y', hr, ↓reduceIte]
        exact hbin r hr
      · intro r hr
        simp only [y', hr, ↓reduceIte]
        exact hserv r hr
      · intro r hr
        have hmem : r ∈ insert r₀ S := Finset.mem_insert_of_mem hr
        simp only [y', hmem, ↓reduceIte]
        exact hacc r hr
      · simp only [y', Finset.mem_insert_self, ↓reduceIte]
        exact hy₀
    exact ⟨x, y', t, (subproblemFeasible_zero_future_iff hS hr₀ hzero).mpr hfeas'⟩

private lemma exists_subproblemFeasibleCompiled_iff [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs : Finset R} {r₀ : R} {y₀ : Bool}
    (hS : S ⊆ reqs) (hr₀ : r₀ ∈ reqs) :
    (∃ x y t, SubproblemFeasibleCompiled N req S r₀ y₀ reqs x y t) ↔
      (∃ x y t, SubproblemFeasibleCompiled N req S r₀ y₀ (insert r₀ S) x y t) := by
  have hsub : insert r₀ S ⊆ reqs := Finset.insert_subset hr₀ hS
  constructor
  · rintro ⟨x, y, t, hfeas⟩
    rw [subproblemFeasibleCompiled_iff, isBinaryReqVar_iff, requestService_iff] at hfeas
    rcases hfeas with ⟨hroute, hbin, hserv, hacc, hy₀⟩
    refine ⟨x, y, t, ?_⟩
    rw [subproblemFeasibleCompiled_iff, isBinaryReqVar_iff, requestService_iff]
    exact ⟨hroute, fun r hr => hbin r (hsub hr), fun r hr => hserv r (hsub hr), hacc, hy₀⟩
  · rintro ⟨x, y, t, hfeas⟩
    let y' : R → ℝ := fun r => if r ∈ insert r₀ S then y r else 0
    have hzero : ∀ r ∈ reqs \ insert r₀ S, y' r = 0 := by
      intro r hr
      have hnot : r ∉ insert r₀ S := (Finset.mem_sdiff.mp hr).2
      simp only [y', hnot, ↓reduceIte]
    have hfeas' : SubproblemFeasibleCompiled N req S r₀ y₀ (insert r₀ S) x y' t := by
      rw [subproblemFeasibleCompiled_iff, isBinaryReqVar_iff, requestService_iff] at hfeas ⊢
      rcases hfeas with ⟨hroute, hbin, hserv, hacc, hy₀⟩
      refine ⟨hroute, ?_, ?_, ?_, ?_⟩
      · intro r hr
        simp only [y', hr, ↓reduceIte]
        exact hbin r hr
      · intro r hr
        simp only [y', hr, ↓reduceIte]
        exact hserv r hr
      · intro r hr
        have hmem : r ∈ insert r₀ S := Finset.mem_insert_of_mem hr
        simp only [y', hmem, ↓reduceIte]
        exact hacc r hr
      · simp only [y', Finset.mem_insert_self, ↓reduceIte]
        exact hy₀
    exact ⟨x, y', t, (subproblemFeasibleCompiled_zero_future_iff hS hr₀ hzero).mpr hfeas'⟩

/-- Infeasibility characterization for the literal compiled scenario subproblem omitting subtour
elimination: infeasibility with acceptance on `reqs` is equivalent to infeasibility on
`insert r₀ S`. -/
theorem infeasible_subproblem_iff_compiled [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs : Finset R} {r₀ : R}
    (hS : S ⊆ reqs) (hr₀ : r₀ ∈ reqs) :
    (¬ ∃ x y t, SubproblemFeasibleCompiled N req S r₀ true reqs x y t) ↔
      (¬ ∃ x y t, SubproblemFeasibleCompiled N req S r₀ true (insert r₀ S) x y t) :=
  not_congr (exists_subproblemFeasibleCompiled_iff hS hr₀)

/-- Infeasibility characterization for the repaired scenario subproblem with subtour elimination:
infeasibility with acceptance on `reqs` is equivalent to infeasibility on `insert r₀ S`. -/
theorem infeasible_subproblem_iff [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs : Finset R} {r₀ : R}
    (hS : S ⊆ reqs) (hr₀ : r₀ ∈ reqs) :
    (¬ ∃ x y t, SubproblemFeasible N req S r₀ true reqs x y t) ↔
      (¬ ∃ x y t, SubproblemFeasible N req S r₀ true (insert r₀ S) x y t) :=
  not_congr (exists_subproblemFeasible_iff hS hr₀)

/-- Acceptance feasibility characterization: for `S ⊆ reqs` and `r₀ ∈ reqs`, the subproblem with
`y₀ = true` is feasible if and only if some route serves every request in `insert r₀ S`. -/
theorem feasible_subproblem_true_iff [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs : Finset R} {r₀ : R}
    (hS : S ⊆ reqs) (hr₀ : r₀ ∈ reqs) :
    (∃ x y t, SubproblemFeasible N req S r₀ true reqs x y t) ↔
      (∃ x t, RouteServesSet N req (insert r₀ S) x t) := by
  have hsub : insert r₀ S ⊆ reqs := Finset.insert_subset hr₀ hS
  constructor
  · rintro ⟨x, y, t, hfeas⟩
    rw [subproblemFeasible_iff, fullInfoFeasible_iff, requestService_iff] at hfeas
    rcases hfeas with ⟨⟨hroute, _, hserv⟩, hacc, hy₀⟩
    refine ⟨x, t, (routeServesSet_iff _ _ _ _ _).mpr ⟨hroute, fun r hr => ?_⟩⟩
    have hy1 : y r = 1 := by
      rcases Finset.mem_insert.mp hr with rfl | hrS
      · simpa using hy₀
      · exact hacc r hrS
    simpa [hy1] using hserv r (hsub hr)
  · rintro ⟨x, t, hserves⟩
    rw [routeServesSet_iff] at hserves
    rcases hserves with ⟨hroute, hserves⟩
    have hx : IsBinaryArcVar N x := (routeFeasible_iff N x t).mp hroute |>.1
    let y : R → ℝ := fun r => if r ∈ insert r₀ S then 1 else 0
    refine ⟨x, y, t, ?_⟩
    rw [subproblemFeasible_iff, fullInfoFeasible_iff, isBinaryReqVar_iff, requestService_iff]
    refine ⟨⟨hroute, ?_, ?_⟩, ?_, ?_⟩
    · intro r _
      by_cases hr : r ∈ insert r₀ S <;> simp only [y, hr, ↓reduceIte, or_true, true_or]
    · intro r _
      by_cases hr : r ∈ insert r₀ S
      · simp only [y, hr, ↓reduceIte]
        exact hserves r hr
      · simp only [y, hr, ↓reduceIte]
        exact ⟨originFlow_nonneg hx, destFlow_nonneg hx⟩
    · intro r hr
      have hmem : r ∈ insert r₀ S := Finset.mem_insert_of_mem hr
      simp only [y, hmem, ↓reduceIte]
    · simp only [y, Finset.mem_insert_self, ↓reduceIte]

/-- Rejection feasibility characterization: assuming `r₀ ∉ S` and `S ⊆ reqs`, the subproblem with
`y₀ = false` is feasible if and only if some route serves `S`, independently of `reqs`. -/
theorem feasible_subproblem_false_iff {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs : Finset R} {r₀ : R}
    (hr₀S : r₀ ∉ S) (hS : S ⊆ reqs) :
    (∃ x y t, SubproblemFeasible N req S r₀ false reqs x y t) ↔
      (∃ x t, RouteServesSet N req S x t) := by
  classical
  constructor
  · rintro ⟨x, y, t, hfeas⟩
    rw [subproblemFeasible_iff, fullInfoFeasible_iff, requestService_iff] at hfeas
    rcases hfeas with ⟨⟨hroute, _, hserv⟩, hacc, _⟩
    refine ⟨x, t, (routeServesSet_iff _ _ _ _ _).mpr ⟨hroute, fun r hr => ?_⟩⟩
    simpa [hacc r hr] using hserv r (hS hr)
  · rintro ⟨x, t, hserves⟩
    rw [routeServesSet_iff] at hserves
    rcases hserves with ⟨hroute, hserves⟩
    have hx : IsBinaryArcVar N x := (routeFeasible_iff N x t).mp hroute |>.1
    let y : R → ℝ := fun r => if r ∈ S then 1 else 0
    refine ⟨x, y, t, ?_⟩
    rw [subproblemFeasible_iff, fullInfoFeasible_iff, isBinaryReqVar_iff, requestService_iff]
    refine ⟨⟨hroute, ?_, ?_⟩, ?_, ?_⟩
    · intro r _
      by_cases hr : r ∈ S <;> simp only [y, hr, ↓reduceIte, or_true, true_or]
    · intro r _
      by_cases hr : r ∈ S
      · simp only [y, hr, ↓reduceIte]
        exact hserves r hr
      · simp only [y, hr, ↓reduceIte]
        exact ⟨originFlow_nonneg hx, destFlow_nonneg hx⟩
    · intro r hr
      simp only [y, hr, ↓reduceIte]
    · simp only [y, hr₀S, ↓reduceIte, Bool.false_eq_true]

/-- Scenario independence of repaired subproblem feasibility: for any two scenarios containing
`S` and `r₀` and any first-stage decision `y₀`, feasibility in one scenario is equivalent to
feasibility in the other. -/
theorem subproblem_feasible_scenario_independent {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs₁ reqs₂ : Finset R} {r₀ : R} {y₀ : Bool}
    (hS₁ : S ⊆ reqs₁) (hr₁ : r₀ ∈ reqs₁) (hS₂ : S ⊆ reqs₂) (hr₂ : r₀ ∈ reqs₂) :
    (∃ x y t, SubproblemFeasible N req S r₀ y₀ reqs₁ x y t) ↔
      (∃ x y t, SubproblemFeasible N req S r₀ y₀ reqs₂ x y t) := by
  classical
  exact (exists_subproblemFeasible_iff hS₁ hr₁).trans
    (exists_subproblemFeasible_iff hS₂ hr₂).symm

/-- Scenario independence of compiled subproblem feasibility. -/
theorem subproblemCompiled_feasible_scenario_independent {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs₁ reqs₂ : Finset R} {r₀ : R} {y₀ : Bool}
    (hS₁ : S ⊆ reqs₁) (hr₁ : r₀ ∈ reqs₁) (hS₂ : S ⊆ reqs₂) (hr₂ : r₀ ∈ reqs₂) :
    (∃ x y t, SubproblemFeasibleCompiled N req S r₀ y₀ reqs₁ x y t) ↔
      (∃ x y t, SubproblemFeasibleCompiled N req S r₀ y₀ reqs₂ x y t) := by
  classical
  exact (exists_subproblemFeasibleCompiled_iff hS₁ hr₁).trans
    (exists_subproblemFeasibleCompiled_iff hS₂ hr₂).symm

/-- Scenario independence expressed on `subproblemOptVal = ⊥`. -/
theorem subproblemOptVal_eq_bot_iff_scenario_independent {N : DASNetwork V n}
    {req : R → DASRequest N} {S reqs₁ reqs₂ : Finset R} {r₀ : R} {y₀ : Bool}
    (hS₁ : S ⊆ reqs₁) (hr₁ : r₀ ∈ reqs₁) (hS₂ : S ⊆ reqs₂) (hr₂ : r₀ ∈ reqs₂) :
    subproblemOptVal N req S r₀ y₀ reqs₁ = ⊥ ↔ subproblemOptVal N req S r₀ y₀ reqs₂ = ⊥ := by
  rw [subproblemOptVal_eq_bot_iff, subproblemOptVal_eq_bot_iff]
  exact not_congr (subproblem_feasible_scenario_independent hS₁ hr₁ hS₂ hr₂)

end InfeasibleSubproblem

/-! ### 3. Sample-Based Approximation and Exact Scenario Decomposition -/

section SampleBasedDecomposition

variable {V : Type*} [Fintype V] {n : ℕ} {R : Type*} {Ω : Type*}

/-- Weighted sum of `WithBot ℝ` values over a finite scenario set: evaluates to the weighted
real sum when every scenario is finite (`≠ ⊥`), and to `⊥` if any scenario is `⊥`. -/
noncomputable def weightedWithBotSum [Fintype Ω] (p : Ω → ℝ) (q : Ω → WithBot ℝ) : WithBot ℝ :=
  @ite (WithBot ℝ) (∀ σ : Ω, q σ ≠ ⊥) (Classical.propDecidable _)
    ((∑ σ : Ω, p σ * (q σ).unbotD 0 : ℝ) : WithBot ℝ)
    ⊥

lemma weightedWithBotSum_def [Fintype Ω] (p : Ω → ℝ) (q : Ω → WithBot ℝ) :
    weightedWithBotSum p q =
      @ite (WithBot ℝ) (∀ σ : Ω, q σ ≠ ⊥) (Classical.propDecidable _)
        ((∑ σ : Ω, p σ * (q σ).unbotD 0 : ℝ) : WithBot ℝ) ⊥ := by
  rfl

/-- `weightedWithBotSum p q` equals `⊥` if and only if some scenario has `q σ = ⊥`. -/
theorem weightedWithBotSum_eq_bot_iff [Fintype Ω] (p : Ω → ℝ) (q : Ω → WithBot ℝ) :
    weightedWithBotSum p q = ⊥ ↔ ∃ σ : Ω, q σ = ⊥ := by
  rw [weightedWithBotSum_def]
  split_ifs with h
  · constructor
    · intro hbot
      exact False.elim (WithBot.coe_ne_bot hbot)
    · rintro ⟨σ, hσ⟩
      exact False.elim (h σ hσ)
  · simp only [true_iff]
    push Not at h
    exact h

/-- When every scenario takes a finite real value `v σ`, `weightedWithBotSum` coincides with the
coerced weighted real sum. -/
theorem weightedWithBotSum_eq_sum [Fintype Ω] (p : Ω → ℝ) (q : Ω → WithBot ℝ) (v : Ω → ℝ)
    (hq : ∀ σ : Ω, q σ = (v σ : WithBot ℝ)) :
    weightedWithBotSum p q = ((∑ σ : Ω, p σ * v σ : ℝ) : WithBot ℝ) := by
  have hne : ∀ σ : Ω, q σ ≠ ⊥ := fun σ => by rw [hq σ]; exact WithBot.coe_ne_bot
  rw [weightedWithBotSum_def]
  split_ifs
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hq σ, WithBot.unbotD_coe]

/-- Bridge expressing a finite `weightedWithBotSum` via `Optimization.recourseObjective`. -/
theorem weightedWithBotSum_eq_recourseObjective [Fintype Ω] (p : Ω → ℝ) (q : Ω → WithBot ℝ)
    (v : Ω → ℝ) (hq : ∀ σ : Ω, q σ = (v σ : WithBot ℝ)) :
    weightedWithBotSum p q =
      (Optimization.recourseObjective p (fun σ (_ : Unit) => v σ) () : WithBot ℝ) := by
  rw [weightedWithBotSum_eq_sum p q v hq, Optimization.recourseObjective_apply]

/-- Feasibility of the multi-scenario sample-based approximation for a fixed first-stage
acceptance decision `y₀ : Bool`. -/
def SampleApproxFeasible (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R) (y₀ : Bool)
    (x : Ω → V → V → ℝ) (y : Ω → R → ℝ) (t : Ω → Fin (n + 1) → ℝ) : Prop :=
  ∀ σ : Ω, SubproblemFeasible N req S r₀ y₀ (reqScen σ) (x σ) (y σ) (t σ)

lemma sampleApproxFeasible_def (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R) (y₀ : Bool)
    (x : Ω → V → V → ℝ) (y : Ω → R → ℝ) (t : Ω → Fin (n + 1) → ℝ) :
    SampleApproxFeasible N req S r₀ reqScen y₀ x y t =
      ∀ σ : Ω, SubproblemFeasible N req S r₀ y₀ (reqScen σ) (x σ) (y σ) (t σ) := by
  rfl

lemma sampleApproxFeasible_iff (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R) (y₀ : Bool)
    (x : Ω → V → V → ℝ) (y : Ω → R → ℝ) (t : Ω → Fin (n + 1) → ℝ) :
    SampleApproxFeasible N req S r₀ reqScen y₀ x y t ↔
      ∀ σ : Ω, SubproblemFeasible N req S r₀ y₀ (reqScen σ) (x σ) (y σ) (t σ) :=
  Iff.rfl

/-- Expected profit objective of the multi-scenario sample-based approximation. -/
noncomputable def sampleApproxObjective [Fintype Ω] (N : DASNetwork V n)
    (req : R → DASRequest N) (reqScen : Ω → Finset R) (p : Ω → ℝ)
    (x : Ω → V → V → ℝ) (y : Ω → R → ℝ) : ℝ :=
  ∑ σ : Ω, p σ * fullInfoObjective N req (reqScen σ) (x σ) (y σ)

lemma sampleApproxObjective_def [Fintype Ω] (N : DASNetwork V n)
    (req : R → DASRequest N) (reqScen : Ω → Finset R) (p : Ω → ℝ)
    (x : Ω → V → V → ℝ) (y : Ω → R → ℝ) :
    sampleApproxObjective N req reqScen p x y =
      ∑ σ : Ω, p σ * fullInfoObjective N req (reqScen σ) (x σ) (y σ) := by
  rfl

/-- Set of real objective values achieved by feasible solutions of the sample-based approximation
with fixed first-stage decision `y₀`. -/
def sampleApproxFixedValues [Fintype Ω] (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R) (p : Ω → ℝ) (y₀ : Bool) : Set ℝ :=
  { v : ℝ | ∃ x y t, SampleApproxFeasible N req S r₀ reqScen y₀ x y t ∧
      sampleApproxObjective N req reqScen p x y = v }

lemma mem_sampleApproxFixedValues_iff [Fintype Ω] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R) (p : Ω → ℝ)
    (y₀ : Bool) (v : ℝ) :
    v ∈ sampleApproxFixedValues N req S r₀ reqScen p y₀ ↔
      ∃ x y t, SampleApproxFeasible N req S r₀ reqScen y₀ x y t ∧
        sampleApproxObjective N req reqScen p x y = v :=
  Iff.rfl

/-- Optimal value in `WithBot ℝ` of the sample-based approximation for a fixed first-stage
decision `y₀`. -/
noncomputable def sampleApproxFixedOptVal [Fintype Ω] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R)
    (p : Ω → ℝ) (y₀ : Bool) : WithBot ℝ :=
  @ite (WithBot ℝ) (∃ x y t, SampleApproxFeasible N req S r₀ reqScen y₀ x y t)
    (Classical.propDecidable _)
    ((sSup (sampleApproxFixedValues N req S r₀ reqScen p y₀) : ℝ) : WithBot ℝ)
    ⊥

lemma sampleApproxFixedOptVal_def [Fintype Ω] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R)
    (p : Ω → ℝ) (y₀ : Bool) :
    sampleApproxFixedOptVal N req S r₀ reqScen p y₀ =
      @ite (WithBot ℝ) (∃ x y t, SampleApproxFeasible N req S r₀ reqScen y₀ x y t)
        (Classical.propDecidable _)
        ((sSup (sampleApproxFixedValues N req S r₀ reqScen p y₀) : ℝ) : WithBot ℝ) ⊥ := by
  rfl

/-- Set of real objective values achieved by feasible solutions of the sample-based approximation
maximizing jointly over `y₀ ∈ {false, true}` and all second-stage variables. -/
def sampleApproxValues [Fintype Ω] (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R) (p : Ω → ℝ) : Set ℝ :=
  { v : ℝ | ∃ y₀ x y t, SampleApproxFeasible N req S r₀ reqScen y₀ x y t ∧
      sampleApproxObjective N req reqScen p x y = v }

lemma mem_sampleApproxValues_iff [Fintype Ω] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R) (p : Ω → ℝ)
    (v : ℝ) :
    v ∈ sampleApproxValues N req S r₀ reqScen p ↔
      ∃ y₀ x y t, SampleApproxFeasible N req S r₀ reqScen y₀ x y t ∧
        sampleApproxObjective N req reqScen p x y = v :=
  Iff.rfl

/-- Optimal value in `WithBot ℝ` of the sample-based approximation maximizing over `y₀` and all
second-stage scenario variables. -/
noncomputable def sampleApproxOptVal [Fintype Ω] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R)
    (p : Ω → ℝ) : WithBot ℝ :=
  @ite (WithBot ℝ) (∃ y₀ x y t, SampleApproxFeasible N req S r₀ reqScen y₀ x y t)
    (Classical.propDecidable _)
    ((sSup (sampleApproxValues N req S r₀ reqScen p) : ℝ) : WithBot ℝ)
    ⊥

lemma sampleApproxOptVal_def [Fintype Ω] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R)
    (p : Ω → ℝ) :
    sampleApproxOptVal N req S r₀ reqScen p =
      @ite (WithBot ℝ) (∃ y₀ x y t, SampleApproxFeasible N req S r₀ reqScen y₀ x y t)
        (Classical.propDecidable _)
        ((sSup (sampleApproxValues N req S r₀ reqScen p) : ℝ) : WithBot ℝ) ⊥ := by
  rfl

private lemma sSup_eq_of_isMax {S : Set ℝ} {m : ℝ} (hm : m ∈ S) (hle : ∀ v ∈ S, v ≤ m) :
    sSup S = m :=
  le_antisymm (csSup_le ⟨m, hm⟩ hle) (le_csSup ⟨m, hle⟩ hm)

private lemma exists_sampleApproxFixed_optimal_aux [Fintype Ω] {N : DASNetwork V n}
    {req : R → DASRequest N} {S : Finset R} {r₀ : R} {reqScen : Ω → Finset R}
    {p : Ω → ℝ} {y₀ : Bool} (hp : ∀ σ : Ω, 0 ≤ p σ)
    (hfeas : ∃ x y t, SampleApproxFeasible N req S r₀ reqScen y₀ x y t) :
    ∃ x y t, SampleApproxFeasible N req S r₀ reqScen y₀ x y t ∧
      (∀ σ : Ω, subproblemOptVal N req S r₀ y₀ (reqScen σ) =
        (fullInfoObjective N req (reqScen σ) (x σ) (y σ) : WithBot ℝ)) ∧
      sampleApproxFixedOptVal N req S r₀ reqScen p y₀ =
        (sampleApproxObjective N req reqScen p x y : WithBot ℝ) ∧
      ∀ x' y' t', SampleApproxFeasible N req S r₀ reqScen y₀ x' y' t' →
        sampleApproxObjective N req reqScen p x' y' ≤
          sampleApproxObjective N req reqScen p x y := by
  classical
  have hEach : ∀ σ : Ω, ∃ x y t, SubproblemFeasible N req S r₀ y₀ (reqScen σ) x y t := by
    rcases hfeas with ⟨x, y, t, hF⟩
    exact fun σ => ⟨x σ, y σ, t σ, hF σ⟩
  have hOpt : ∀ σ : Ω, ∃ x y t, SubproblemFeasible N req S r₀ y₀ (reqScen σ) x y t ∧
      subproblemOptVal N req S r₀ y₀ (reqScen σ) =
        (fullInfoObjective N req (reqScen σ) x y : WithBot ℝ) ∧
      ∀ x' y' t', SubproblemFeasible N req S r₀ y₀ (reqScen σ) x' y' t' →
        fullInfoObjective N req (reqScen σ) x' y' ≤ fullInfoObjective N req (reqScen σ) x y :=
    fun σ => exists_subproblem_optimal (hEach σ)
  let xStar : Ω → V → V → ℝ := fun σ => Classical.choose (hOpt σ)
  let yStar : Ω → R → ℝ := fun σ => Classical.choose (Classical.choose_spec (hOpt σ))
  let tStar : Ω → Fin (n + 1) → ℝ :=
    fun σ => Classical.choose (Classical.choose_spec (Classical.choose_spec (hOpt σ)))
  have hSpec : ∀ σ : Ω,
      SubproblemFeasible N req S r₀ y₀ (reqScen σ) (xStar σ) (yStar σ) (tStar σ) ∧
      subproblemOptVal N req S r₀ y₀ (reqScen σ) =
        (fullInfoObjective N req (reqScen σ) (xStar σ) (yStar σ) : WithBot ℝ) ∧
      ∀ x' y' t', SubproblemFeasible N req S r₀ y₀ (reqScen σ) x' y' t' →
        fullInfoObjective N req (reqScen σ) x' y' ≤
          fullInfoObjective N req (reqScen σ) (xStar σ) (yStar σ) :=
    fun σ => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hOpt σ)))
  have hFStar : SampleApproxFeasible N req S r₀ reqScen y₀ xStar yStar tStar :=
    fun σ => (hSpec σ).1
  have hMax : ∀ x' y' t', SampleApproxFeasible N req S r₀ reqScen y₀ x' y' t' →
      sampleApproxObjective N req reqScen p x' y' ≤
        sampleApproxObjective N req reqScen p xStar yStar := by
    intro x' y' t' hF'
    rw [sampleApproxObjective_def, sampleApproxObjective_def]
    exact Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left ((hSpec σ).2.2 (x' σ) (y' σ) (t' σ) (hF' σ)) (hp σ)
  refine ⟨xStar, yStar, tStar, hFStar, fun σ => (hSpec σ).2.1, ?_, hMax⟩
  rw [sampleApproxFixedOptVal_def]
  split_ifs
  congr 1
  refine sSup_eq_of_isMax ⟨xStar, yStar, tStar, hFStar, rfl⟩ ?_
  rintro v ⟨x', y', t', hF', rfl⟩
  exact hMax x' y' t' hF'

/-- Under nonnegative scenario weights, whenever the fixed-stage sample-based approximation is
feasible, it attains its optimal value `sampleApproxFixedOptVal` at a feasible solution. -/
theorem exists_sampleApproxFixed_optimal [Fintype Ω] {N : DASNetwork V n}
    {req : R → DASRequest N} {S : Finset R} {r₀ : R} {reqScen : Ω → Finset R}
    {p : Ω → ℝ} {y₀ : Bool} (hp : ∀ σ : Ω, 0 ≤ p σ)
    (hfeas : ∃ x y t, SampleApproxFeasible N req S r₀ reqScen y₀ x y t) :
    ∃ x y t, SampleApproxFeasible N req S r₀ reqScen y₀ x y t ∧
      sampleApproxFixedOptVal N req S r₀ reqScen p y₀ =
        (sampleApproxObjective N req reqScen p x y : WithBot ℝ) ∧
      ∀ x' y' t', SampleApproxFeasible N req S r₀ reqScen y₀ x' y' t' →
        sampleApproxObjective N req reqScen p x' y' ≤
          sampleApproxObjective N req reqScen p x y := by
  obtain ⟨x, y, t, hF, _, hOpt, hMax⟩ := exists_sampleApproxFixed_optimal_aux hp hfeas
  exact ⟨x, y, t, hF, hOpt, hMax⟩

/-- Fixed-stage exact scenario decomposition: for probability weights, the optimal value of the
sample-based approximation with fixed `y₀` equals the weighted sum of independent scenario
subproblem optimal values. -/
theorem sampleApproxFixedOptVal_eq_decomp [Fintype Ω] {N : DASNetwork V n}
    {req : R → DASRequest N} {S : Finset R} {r₀ : R} {reqScen : Ω → Finset R}
    {p : Ω → ℝ} (hp : Optimization.IsProbWeights p) (y₀ : Bool) :
    sampleApproxFixedOptVal N req S r₀ reqScen p y₀ =
      weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ y₀ (reqScen σ)) := by
  classical
  by_cases hfeas : ∃ x y t, SampleApproxFeasible N req S r₀ reqScen y₀ x y t
  · obtain ⟨xStar, yStar, tStar, _, hEachOpt, hOpt, _⟩ :=
      exists_sampleApproxFixed_optimal_aux hp.nonneg hfeas
    rw [hOpt, weightedWithBotSum_eq_sum p _
      (fun σ => fullInfoObjective N req (reqScen σ) (xStar σ) (yStar σ)) hEachOpt,
      sampleApproxObjective_def]
  · have hLHS : sampleApproxFixedOptVal N req S r₀ reqScen p y₀ = ⊥ := by
      rw [sampleApproxFixedOptVal_def]
      split_ifs
      rfl
    have hInfeas :
        ∃ σ : Ω, ¬ ∃ x y t, SubproblemFeasible N req S r₀ y₀ (reqScen σ) x y t := by
      by_contra hAll
      push Not at hAll
      let x : Ω → V → V → ℝ := fun σ => Classical.choose (hAll σ)
      let y : Ω → R → ℝ := fun σ => Classical.choose (Classical.choose_spec (hAll σ))
      let t : Ω → Fin (n + 1) → ℝ :=
        fun σ => Classical.choose (Classical.choose_spec (Classical.choose_spec (hAll σ)))
      have hF : SampleApproxFeasible N req S r₀ reqScen y₀ x y t :=
        fun σ => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hAll σ)))
      exact hfeas ⟨x, y, t, hF⟩
    rw [hLHS, (weightedWithBotSum_eq_bot_iff p _).mpr]
    rcases hInfeas with ⟨σ, hσ⟩
    exact ⟨σ, subproblemOptVal_eq_bot_iff.mpr hσ⟩

/-- Branching on the binary first-stage decision `y₀ ∈ {false, true}` reduces `sampleApproxOptVal`
to the maximum of the two fixed-stage optimal values. -/
theorem sampleApproxOptVal_eq_max [Fintype Ω] {N : DASNetwork V n}
    {req : R → DASRequest N} {S : Finset R} {r₀ : R} {reqScen : Ω → Finset R}
    {p : Ω → ℝ} (hp : Optimization.IsProbWeights p) :
    sampleApproxOptVal N req S r₀ reqScen p =
      max (sampleApproxFixedOptVal N req S r₀ reqScen p false)
        (sampleApproxFixedOptVal N req S r₀ reqScen p true) := by
  have hVals : sampleApproxValues N req S r₀ reqScen p =
      sampleApproxFixedValues N req S r₀ reqScen p false ∪
        sampleApproxFixedValues N req S r₀ reqScen p true := by
    ext v
    simp only [mem_sampleApproxValues_iff, Set.mem_union, mem_sampleApproxFixedValues_iff]
    constructor
    · rintro ⟨y₀, x, y, t, hF, rfl⟩
      cases y₀
      · exact Or.inl ⟨x, y, t, hF, rfl⟩
      · exact Or.inr ⟨x, y, t, hF, rfl⟩
    · rintro (⟨x, y, t, hF, rfl⟩ | ⟨x, y, t, hF, rfl⟩)
      · exact ⟨false, x, y, t, hF, rfl⟩
      · exact ⟨true, x, y, t, hF, rfl⟩
  by_cases h0 : ∃ x y t, SampleApproxFeasible N req S r₀ reqScen false x y t <;>
    by_cases h1 : ∃ x y t, SampleApproxFeasible N req S r₀ reqScen true x y t
  · obtain ⟨x0, y0, t0, hF0, hOpt0, hMax0⟩ := exists_sampleApproxFixed_optimal hp.nonneg h0
    obtain ⟨x1, y1, t1, hF1, hOpt1, hMax1⟩ := exists_sampleApproxFixed_optimal hp.nonneg h1
    rw [hOpt0, hOpt1, ← WithBot.coe_max, sampleApproxOptVal_def]
    split_ifs with hBoth
    · congr 1
      refine sSup_eq_of_isMax ?_ ?_
      · rw [hVals]
        rcases le_total (sampleApproxObjective N req reqScen p x0 y0)
            (sampleApproxObjective N req reqScen p x1 y1) with hle | hle
        · rw [max_eq_right hle]
          exact Or.inr ⟨x1, y1, t1, hF1, rfl⟩
        · rw [max_eq_left hle]
          exact Or.inl ⟨x0, y0, t0, hF0, rfl⟩
      · intro v hv
        rw [hVals] at hv
        rcases hv with ⟨x', y', t', hF', rfl⟩ | ⟨x', y', t', hF', rfl⟩
        · exact (hMax0 x' y' t' hF').trans (le_max_left _ _)
        · exact (hMax1 x' y' t' hF').trans (le_max_right _ _)
    · exact False.elim (hBoth ⟨false, x0, y0, t0, hF0⟩)
  · have hEmpty1 : sampleApproxFixedValues N req S r₀ reqScen p true = ∅ := by
      ext v
      simp only [mem_sampleApproxFixedValues_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, y, t, hF, _⟩
      exact h1 ⟨x, y, t, hF⟩
    rw [sampleApproxOptVal_def, sampleApproxFixedOptVal_def, sampleApproxFixedOptVal_def]
    split_ifs with hBoth
    · rw [max_bot_right, hVals, hEmpty1, Set.union_empty]
    · rcases h0 with ⟨x0, y0, t0, hF0⟩
      exact False.elim (hBoth ⟨false, x0, y0, t0, hF0⟩)
  · have hEmpty0 : sampleApproxFixedValues N req S r₀ reqScen p false = ∅ := by
      ext v
      simp only [mem_sampleApproxFixedValues_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, y, t, hF, _⟩
      exact h0 ⟨x, y, t, hF⟩
    rw [sampleApproxOptVal_def, sampleApproxFixedOptVal_def, sampleApproxFixedOptVal_def]
    split_ifs with hBoth
    · rw [max_bot_left, hVals, hEmpty0, Set.empty_union]
    · rcases h1 with ⟨x1, y1, t1, hF1⟩
      exact False.elim (hBoth ⟨true, x1, y1, t1, hF1⟩)
  · rw [sampleApproxOptVal_def, sampleApproxFixedOptVal_def, sampleApproxFixedOptVal_def]
    split_ifs with hBoth
    · rcases hBoth with ⟨y₀, x, y, t, hF⟩
      cases y₀
      · exact False.elim (h0 ⟨x, y, t, hF⟩)
      · exact False.elim (h1 ⟨x, y, t, hF⟩)
    · exact (max_self ⊥).symm

/-- Exact scenario decomposition of the multi-scenario sample-based approximation:
`Q^Ω = max (∑_σ p_σ Q^σ(0)) (∑_σ p_σ Q^σ(1))` in `WithBot ℝ`. -/
theorem sampleApproxOptVal_eq_decomp [Fintype Ω] {N : DASNetwork V n}
    {req : R → DASRequest N} {S : Finset R} {r₀ : R} {reqScen : Ω → Finset R}
    {p : Ω → ℝ} (hp : Optimization.IsProbWeights p) :
    sampleApproxOptVal N req S r₀ reqScen p =
      max (weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ false (reqScen σ)))
        (weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ true (reqScen σ))) := by
  rw [sampleApproxOptVal_eq_max hp, sampleApproxFixedOptVal_eq_decomp hp false,
    sampleApproxFixedOptVal_eq_decomp hp true]

/-- Finite optimal value guarantee (`Q^Ω > -∞`): if `r₀ ∉ S`, every scenario contains `S`, and
the currently accepted set `S` is served by some route, then the sample-based approximation is
feasible and has finite optimal value (`≠ ⊥`). -/
theorem sampleApproxOptVal_ne_bot [Fintype Ω] {N : DASNetwork V n}
    {req : R → DASRequest N} {S : Finset R} {r₀ : R} {reqScen : Ω → Finset R}
    {p : Ω → ℝ} (hp : Optimization.IsProbWeights p)
    (hr₀S : r₀ ∉ S) (hScen : ∀ σ : Ω, S ⊆ reqScen σ)
    (hS : ∃ x t, RouteServesSet N req S x t) :
    sampleApproxOptVal N req S r₀ reqScen p ≠ ⊥ := by
  rw [sampleApproxOptVal_eq_decomp hp]
  intro hbot
  have hFalseBot :
      weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ false (reqScen σ)) = ⊥ :=
    le_bot_iff.mp ((le_max_left _ _).trans_eq hbot)
  rw [weightedWithBotSum_eq_bot_iff] at hFalseBot
  rcases hFalseBot with ⟨σ, hσ⟩
  rw [subproblemOptVal_eq_bot_iff] at hσ
  exact hσ ((feasible_subproblem_false_iff hr₀S (hScen σ)).mpr hS)

/-- Optimal value of the two-stage stochastic program on a discrete scenario distribution
`(Ω, p)`: `max_{y₀ ∈ {0, 1}} E[Q(S, y₀, ξ)]`. -/
noncomputable def twoStageOptVal [Fintype Ω] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R)
    (p : Ω → ℝ) : WithBot ℝ :=
  max (weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ false (reqScen σ)))
    (weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ true (reqScen σ)))

lemma twoStageOptVal_def [Fintype Ω] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R)
    (p : Ω → ℝ) :
    twoStageOptVal N req S r₀ reqScen p =
      max (weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ false (reqScen σ)))
        (weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ true (reqScen σ))) := by
  rfl

/-- On a discrete scenario distribution `(Ω, p)`, the two-stage stochastic program has the same
optimal value as the multi-scenario sample-based approximation. -/
theorem twoStageOptVal_eq_sampleApproxOptVal [Fintype Ω] {N : DASNetwork V n}
    {req : R → DASRequest N} {S : Finset R} {r₀ : R} {reqScen : Ω → Finset R}
    {p : Ω → ℝ} (hp : Optimization.IsProbWeights p) :
    twoStageOptVal N req S r₀ reqScen p = sampleApproxOptVal N req S r₀ reqScen p := by
  rw [twoStageOptVal_def, sampleApproxOptVal_eq_decomp hp]

/-- Optimal first-stage acceptance decision rule from the exact scenario decomposition: accepts
`r₀` if and only if the expected profit under acceptance strictly exceeds that under rejection. -/
noncomputable def exactDecompDecision [Fintype Ω] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R)
    (p : Ω → ℝ) : Bool := by
  classical
  exact decide
    (weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ false (reqScen σ)) <
      weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ true (reqScen σ)))

lemma exactDecompDecision_eq_true_iff [Fintype Ω] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r₀ : R) (reqScen : Ω → Finset R)
    (p : Ω → ℝ) :
    exactDecompDecision N req S r₀ reqScen p = true ↔
      weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ false (reqScen σ)) <
        weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ true (reqScen σ)) := by
  classical
  simp [exactDecompDecision]

/-- The exact decomposition acceptance decision attains the global optimal value
`sampleApproxOptVal`. -/
theorem sampleApproxFixedOptVal_exactDecompDecision [Fintype Ω] {N : DASNetwork V n}
    {req : R → DASRequest N} {S : Finset R} {r₀ : R} {reqScen : Ω → Finset R}
    {p : Ω → ℝ} (hp : Optimization.IsProbWeights p) :
    sampleApproxFixedOptVal N req S r₀ reqScen p (exactDecompDecision N req S r₀ reqScen p) =
      sampleApproxOptVal N req S r₀ reqScen p := by
  rw [sampleApproxOptVal_eq_decomp hp]
  cases hdec : exactDecompDecision N req S r₀ reqScen p
  · rw [sampleApproxFixedOptVal_eq_decomp hp false]
    have hnot : ¬ (weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ false (reqScen σ)) <
        weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ true (reqScen σ))) := by
      intro hlt
      have htrue := (exactDecompDecision_eq_true_iff N req S r₀ reqScen p).mpr hlt
      rw [hdec] at htrue
      exact Bool.false_ne_true htrue
    exact (max_eq_left (not_lt.mp hnot)).symm
  · rw [sampleApproxFixedOptVal_eq_decomp hp true]
    have hlt := (exactDecompDecision_eq_true_iff N req S r₀ reqScen p).mp hdec
    exact (max_eq_right hlt.le).symm

/-- Whenever `exactDecompDecision` accepts `r₀` under probability weights on scenarios containing
`S` and `r₀`, the augmented request set `insert r₀ S` is served by a feasible route. -/
theorem exactDecompDecision_true_feasible [Fintype Ω] [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {S : Finset R} {r₀ : R} {reqScen : Ω → Finset R}
    {p : Ω → ℝ} (hp : Optimization.IsProbWeights p)
    (hScen : ∀ σ : Ω, S ⊆ reqScen σ ∧ r₀ ∈ reqScen σ)
    (hacc : exactDecompDecision N req S r₀ reqScen p = true) :
    ∃ x t, RouteServesSet N req (insert r₀ S) x t := by
  have hlt := (exactDecompDecision_eq_true_iff N req S r₀ reqScen p).mp hacc
  have hne :
      weightedWithBotSum p (fun σ => subproblemOptVal N req S r₀ true (reqScen σ)) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hlt
    exact not_lt_bot hlt
  have hAll : ∀ σ : Ω, subproblemOptVal N req S r₀ true (reqScen σ) ≠ ⊥ := by
    intro σ hσ
    exact hne ((weightedWithBotSum_eq_bot_iff p _).mpr ⟨σ, hσ⟩)
  obtain ⟨σ₀⟩ := hp.nonempty
  have hFeas : ∃ x y t, SubproblemFeasible N req S r₀ true (reqScen σ₀) x y t := by
    by_contra hInfeas
    exact hAll σ₀ (subproblemOptVal_eq_bot_iff.mpr hInfeas)
  exact (feasible_subproblem_true_iff (hScen σ₀).1 (hScen σ₀).2).mp hFeas

end SampleBasedDecomposition

/-! ### 4. Consensus-Based Heuristic and Myopic Approach -/

section ConsensusAndMyopic

variable {V : Type*} [Fintype V] {n : ℕ} {R : Type*} {Ω : Type*}

/-- Indicator function `1` if the scenario votes to accept (`true`) and `0` otherwise. -/
def voteIndicator (b : Bool) : ℝ :=
  if b then 1 else 0

lemma voteIndicator_def (b : Bool) : voteIndicator b = if b then 1 else 0 := by rfl

@[simp] lemma voteIndicator_true : voteIndicator true = 1 := by rfl

@[simp] lemma voteIndicator_false : voteIndicator false = 0 := by rfl

lemma voteIndicator_nonneg (b : Bool) : 0 ≤ voteIndicator b := by
  cases b <;> norm_num

lemma voteIndicator_le_one (b : Bool) : voteIndicator b ≤ 1 := by
  cases b <;> norm_num

/-- Literal consensus-based acceptance rule comparing the probability-weighted vote sum against
`|Ω| / 2`. -/
noncomputable def consensusDecisionLiteral [Fintype Ω] (p : Ω → ℝ) (votes : Ω → Bool) : Bool := by
  classical
  exact decide ((Fintype.card Ω : ℝ) / 2 ≤ ∑ σ : Ω, p σ * voteIndicator (votes σ))

lemma consensusDecisionLiteral_eq_true_iff [Fintype Ω] (p : Ω → ℝ) (votes : Ω → Bool) :
    consensusDecisionLiteral p votes = true ↔
      (Fintype.card Ω : ℝ) / 2 ≤ ∑ σ : Ω, p σ * voteIndicator (votes σ) := by
  classical
  simp [consensusDecisionLiteral]

/-- Under any probability weights on at least three scenarios, the literal consensus threshold
`|Ω| / 2` can never be reached, so `consensusDecisionLiteral` always rejects every request
(including unanimous acceptance votes). -/
theorem consensusDecisionLiteral_eq_false_of_card_ge_three [Fintype Ω] {p : Ω → ℝ}
    (hp : Optimization.IsProbWeights p) (votes : Ω → Bool) (hcard : 3 ≤ Fintype.card Ω) :
    consensusDecisionLiteral p votes = false := by
  have hsum_le : ∑ σ : Ω, p σ * voteIndicator (votes σ) ≤ 1 := by
    calc ∑ σ : Ω, p σ * voteIndicator (votes σ)
        ≤ ∑ σ : Ω, p σ * 1 :=
          Finset.sum_le_sum fun σ _ =>
            mul_le_mul_of_nonneg_left (voteIndicator_le_one (votes σ)) (hp.nonneg σ)
      _ = ∑ σ : Ω, p σ := by simp
      _ = 1 := hp.sum_eq_one
  have hcardR : (3 : ℝ) ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast hcard
  have hnot : ¬ ((Fintype.card Ω : ℝ) / 2 ≤ ∑ σ : Ω, p σ * voteIndicator (votes σ)) := by
    linarith
  cases h : consensusDecisionLiteral p votes
  · rfl
  · exact False.elim (hnot ((consensusDecisionLiteral_eq_true_iff p votes).mp h))

/-- Normalized weighted majority consensus decision rule comparing the probability-weighted vote
sum against `1 / 2`. -/
noncomputable def consensusDecision [Fintype Ω] (p : Ω → ℝ) (votes : Ω → Bool) : Bool := by
  classical
  exact decide ((1 : ℝ) / 2 ≤ ∑ σ : Ω, p σ * voteIndicator (votes σ))

lemma consensusDecision_eq_true_iff [Fintype Ω] (p : Ω → ℝ) (votes : Ω → Bool) :
    consensusDecision p votes = true ↔
      (1 : ℝ) / 2 ≤ ∑ σ : Ω, p σ * voteIndicator (votes σ) := by
  classical
  simp [consensusDecision]

/-- Unanimous acceptance votes yield acceptance under any probability weights. -/
theorem consensusDecision_of_all_true [Fintype Ω] {p : Ω → ℝ}
    (hp : Optimization.IsProbWeights p) :
    consensusDecision p (fun _ => true) = true := by
  rw [consensusDecision_eq_true_iff]
  have hsum : ∑ σ : Ω, p σ * voteIndicator true = 1 := by
    simp [hp.sum_eq_one]
  linarith

/-- Unanimous rejection votes yield rejection under any scenario weights. -/
theorem consensusDecision_of_all_false [Fintype Ω] (p : Ω → ℝ) :
    consensusDecision p (fun _ => false) = false := by
  cases h : consensusDecision p (fun _ => false)
  · rfl
  · have hge := (consensusDecision_eq_true_iff p (fun _ => false)).mp h
    simp only [voteIndicator_false, mul_zero, Finset.sum_const_zero] at hge
    linarith

/-- Under uniform weights on a nonempty finite scenario set, `consensusDecision` agrees exactly
with unweighted majority voting (`|Ω| / 2 ≤ ∑_σ 1_{votes σ}`). -/
theorem consensusDecision_uniformWeights_iff [Fintype Ω] [Nonempty Ω] (votes : Ω → Bool) :
    consensusDecision (Optimization.uniformWeights Ω) votes = true ↔
      (Fintype.card Ω : ℝ) / 2 ≤ ∑ σ : Ω, voteIndicator (votes σ) := by
  rw [consensusDecision_eq_true_iff]
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ σ : Ω, Optimization.uniformWeights Ω σ * voteIndicator (votes σ) =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ σ : Ω, voteIndicator (votes σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Optimization.uniformWeights_apply]
  rw [hsum]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    linarith
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
    have hlhs : (Fintype.card Ω : ℝ)⁻¹ * ((Fintype.card Ω : ℝ) / 2) = 1 / 2 := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, one_div]
    rwa [hlhs] at hmul

/-- Under Dirac point-mass weights at `σ₀`, `consensusDecision` returns the single vote
`votes σ₀`. -/
theorem consensusDecision_dirac_eq [Fintype Ω] (σ₀ : Ω) (votes : Ω → Bool) :
    consensusDecision (Optimization.diracWeights σ₀) votes = votes σ₀ := by
  have hsum : ∑ σ : Ω, Optimization.diracWeights σ₀ σ * voteIndicator (votes σ) =
      voteIndicator (votes σ₀) := by
    rw [Finset.sum_eq_single σ₀]
    · rw [Optimization.diracWeights_self, one_mul]
    · intro σ _ hne
      rw [Optimization.diracWeights_of_ne hne, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ σ₀) hmem
  cases hv : votes σ₀
  · cases h : consensusDecision (Optimization.diracWeights σ₀) votes
    · rfl
    · have hge := (consensusDecision_eq_true_iff _ _).mp h
      rw [hsum, hv, voteIndicator_false] at hge
      linarith
  · rw [consensusDecision_eq_true_iff, hsum, hv, voteIndicator_true]
    norm_num

/-- Unlinked single-scenario subproblem feasibility used in the consensus-based heuristic:
omits the linking constraint on `y r₀`, keeping `y r = 1` for previously accepted `r ∈ S`. -/
def ConsensusSubproblemFeasible (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ) : Prop :=
  FullInfoFeasible N req reqs x y t ∧ ∀ r ∈ S, y r = 1

lemma consensusSubproblemFeasible_def (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ) :
    ConsensusSubproblemFeasible N req S reqs x y t =
      (FullInfoFeasible N req reqs x y t ∧ ∀ r ∈ S, y r = 1) := by
  rfl

lemma consensusSubproblemFeasible_iff (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ) :
    ConsensusSubproblemFeasible N req S reqs x y t ↔
      FullInfoFeasible N req reqs x y t ∧ ∀ r ∈ S, y r = 1 :=
  Iff.rfl

/-- Optimal value in `WithBot ℝ` of the unlinked single-scenario consensus subproblem. -/
noncomputable def consensusSubproblemOptVal (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (reqs : Finset R) : WithBot ℝ :=
  optValWithBot N req reqs (ConsensusSubproblemFeasible N req S reqs)

lemma consensusSubproblemOptVal_def (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (reqs : Finset R) :
    consensusSubproblemOptVal N req S reqs =
      optValWithBot N req reqs (ConsensusSubproblemFeasible N req S reqs) := by
  rfl

/-- Whenever `r₀ ∈ reqs`, the unlinked consensus subproblem optimal value equals the maximum of
the rejection and acceptance subproblem optimal values. -/
theorem consensusSubproblemOptVal_eq_max {N : DASNetwork V n} {req : R → DASRequest N}
    {S reqs : Finset R} {r₀ : R} (hr₀ : r₀ ∈ reqs) :
    consensusSubproblemOptVal N req S reqs =
      max (subproblemOptVal N req S r₀ false reqs) (subproblemOptVal N req S r₀ true reqs) := by
  have hbin : ∀ x y t, ConsensusSubproblemFeasible N req S reqs x y t →
      IsBinaryArcVar N x ∧ IsBinaryReqVar reqs y := by
    intro x y t h
    rw [consensusSubproblemFeasible_iff, fullInfoFeasible_iff, routeFeasible_iff] at h
    exact ⟨h.1.1.1, h.1.2.1⟩
  by_cases hfeas : ∃ x y t, ConsensusSubproblemFeasible N req S reqs x y t
  · obtain ⟨xOpt, yOpt, tOpt, hC, hOpt, hMax⟩ := exists_optimal_of_feasible hbin hfeas
    rw [consensusSubproblemOptVal_def]
    refine le_antisymm ?_ ?_
    · rw [hOpt]
      have hBinY : IsBinaryReqVar reqs yOpt := (hbin xOpt yOpt tOpt hC).2
      rw [isBinaryReqVar_iff] at hBinY
      rcases hBinY r₀ hr₀ with hy0 | hy1
      · have hF0 : SubproblemFeasible N req S r₀ false reqs xOpt yOpt tOpt :=
          (subproblemFeasible_iff _ _ _ _ _ _ _ _ _).mpr ⟨hC.1, hC.2, by simpa using hy0⟩
        exact (fullInfoObjective_le_subproblemOptVal hF0).trans (le_max_left _ _)
      · have hF1 : SubproblemFeasible N req S r₀ true reqs xOpt yOpt tOpt :=
          (subproblemFeasible_iff _ _ _ _ _ _ _ _ _).mpr ⟨hC.1, hC.2, by simpa using hy1⟩
        exact (fullInfoObjective_le_subproblemOptVal hF1).trans (le_max_right _ _)
    · refine max_le ?_ ?_
      · by_cases hf0 : ∃ x y t, SubproblemFeasible N req S r₀ false reqs x y t
        · obtain ⟨x0, y0, t0, hF0, hOpt0, _⟩ := exists_subproblem_optimal hf0
          rw [subproblemFeasible_iff] at hF0
          rw [hOpt0, hOpt, WithBot.coe_le_coe]
          exact hMax x0 y0 t0
            ((consensusSubproblemFeasible_iff _ _ _ _ _ _ _).mpr ⟨hF0.1, hF0.2.1⟩)
        · rw [subproblemOptVal_eq_bot_iff.mpr hf0]
          exact bot_le
      · by_cases hf1 : ∃ x y t, SubproblemFeasible N req S r₀ true reqs x y t
        · obtain ⟨x1, y1, t1, hF1, hOpt1, _⟩ := exists_subproblem_optimal hf1
          rw [subproblemFeasible_iff] at hF1
          rw [hOpt1, hOpt, WithBot.coe_le_coe]
          exact hMax x1 y1 t1
            ((consensusSubproblemFeasible_iff _ _ _ _ _ _ _).mpr ⟨hF1.1, hF1.2.1⟩)
        · rw [subproblemOptVal_eq_bot_iff.mpr hf1]
          exact bot_le
  · have hf0 : ¬ ∃ x y t, SubproblemFeasible N req S r₀ false reqs x y t := by
      rintro ⟨x, y, t, hF⟩
      rw [subproblemFeasible_iff] at hF
      exact hfeas ⟨x, y, t, (consensusSubproblemFeasible_iff _ _ _ _ _ _ _).mpr ⟨hF.1, hF.2.1⟩⟩
    have hf1 : ¬ ∃ x y t, SubproblemFeasible N req S r₀ true reqs x y t := by
      rintro ⟨x, y, t, hF⟩
      rw [subproblemFeasible_iff] at hF
      exact hfeas ⟨x, y, t, (consensusSubproblemFeasible_iff _ _ _ _ _ _ _).mpr ⟨hF.1, hF.2.1⟩⟩
    rw [consensusSubproblemOptVal_def, optValWithBot_eq_bot_iff.mpr hfeas,
      subproblemOptVal_eq_bot_iff.mpr hf0, subproblemOptVal_eq_bot_iff.mpr hf1, max_self]

/-- Myopic acceptance decision rule: ignores future requests and accepts `r₀` if and only if
accepting strictly improves profit on the single scenario `insert r₀ S`. -/
noncomputable def myopicDecision [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r₀ : R) : Bool := by
  classical
  exact decide
    (subproblemOptVal N req S r₀ false (insert r₀ S) <
      subproblemOptVal N req S r₀ true (insert r₀ S))

lemma myopicDecision_eq_true_iff [DecidableEq R] (N : DASNetwork V n)
    (req : R → DASRequest N) (S : Finset R) (r₀ : R) :
    myopicDecision N req S r₀ = true ↔
      subproblemOptVal N req S r₀ false (insert r₀ S) <
        subproblemOptVal N req S r₀ true (insert r₀ S) := by
  classical
  simp [myopicDecision]

/-- Whenever the myopic policy accepts `r₀`, every optimal solution of the single-scenario
unlinked problem on `insert r₀ S` must set `y r₀ = 1`. -/
theorem myopicDecision_true_imp_optimal_accept [DecidableEq R] {N : DASNetwork V n}
    {req : R → DASRequest N} {S : Finset R} {r₀ : R}
    (hmyo : myopicDecision N req S r₀ = true) {x y t}
    (hC : ConsensusSubproblemFeasible N req S (insert r₀ S) x y t)
    (hOpt : consensusSubproblemOptVal N req S (insert r₀ S) =
      (fullInfoObjective N req (insert r₀ S) x y : WithBot ℝ)) :
    y r₀ = 1 := by
  have hlt := (myopicDecision_eq_true_iff N req S r₀).mp hmyo
  have hBinY : IsBinaryReqVar (insert r₀ S) y := by
    rw [consensusSubproblemFeasible_iff, fullInfoFeasible_iff] at hC
    exact hC.1.2.1
  rw [isBinaryReqVar_iff] at hBinY
  rcases hBinY r₀ (Finset.mem_insert_self r₀ S) with hy0 | hy1
  · exfalso
    have hF0 : SubproblemFeasible N req S r₀ false (insert r₀ S) x y t :=
      (subproblemFeasible_iff _ _ _ _ _ _ _ _ _).mpr ⟨hC.1, hC.2, by simpa using hy0⟩
    have hle := fullInfoObjective_le_subproblemOptVal hF0
    rw [← hOpt, consensusSubproblemOptVal_eq_max (Finset.mem_insert_self r₀ S)] at hle
    exact (not_lt_of_ge ((le_max_right _ _).trans hle)) hlt
  · exact hy1

private lemma weightedWithBotSum_dirac_subproblem [Fintype Ω]
    {N : DASNetwork V n} {req : R → DASRequest N} {S : Finset R} {r₀ : R}
    {reqScen : Ω → Finset R} (σ₀ : Ω) (y₀ : Bool)
    (hScen : ∀ σ : Ω, S ⊆ reqScen σ ∧ r₀ ∈ reqScen σ) :
    weightedWithBotSum (Optimization.diracWeights σ₀)
        (fun σ => subproblemOptVal N req S r₀ y₀ (reqScen σ)) =
      subproblemOptVal N req S r₀ y₀ (reqScen σ₀) := by
  by_cases hbot : subproblemOptVal N req S r₀ y₀ (reqScen σ₀) = ⊥
  · rw [hbot]
    exact (weightedWithBotSum_eq_bot_iff _ _).mpr ⟨σ₀, hbot⟩
  · have hAll : ∀ σ : Ω, subproblemOptVal N req S r₀ y₀ (reqScen σ) ≠ ⊥ := by
      intro σ hσ
      exact hbot ((subproblemOptVal_eq_bot_iff_scenario_independent
        (hScen σ).1 (hScen σ).2 (hScen σ₀).1 (hScen σ₀).2).mp hσ)
    rw [weightedWithBotSum_def]
    split_ifs
    have hsum :
        ∑ σ : Ω, Optimization.diracWeights σ₀ σ *
            (subproblemOptVal N req S r₀ y₀ (reqScen σ)).unbotD 0 =
          (subproblemOptVal N req S r₀ y₀ (reqScen σ₀)).unbotD 0 := by
      rw [Finset.sum_eq_single σ₀]
      · rw [Optimization.diracWeights_self, one_mul]
      · intro σ _ hne
        rw [Optimization.diracWeights_of_ne hne, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ σ₀) hmem
    rw [hsum]
    cases hval : subproblemOptVal N req S r₀ y₀ (reqScen σ₀) with
    | bot => exact False.elim (hbot hval)
    | coe r => simp

/-- Under Dirac point-mass weights concentrated on a scenario `σ₀` with `reqScen σ₀ = insert r₀ S`
(and every scenario containing `S` and `r₀`), the exact decomposition decision coincides with
the myopic decision rule. -/
theorem exactDecompDecision_dirac_eq_myopic [Fintype Ω] [DecidableEq R]
    {N : DASNetwork V n} {req : R → DASRequest N} {S : Finset R} {r₀ : R}
    {reqScen : Ω → Finset R} (σ₀ : Ω)
    (hScen : ∀ σ : Ω, S ⊆ reqScen σ ∧ r₀ ∈ reqScen σ)
    (hσ₀ : reqScen σ₀ = insert r₀ S) :
    exactDecompDecision N req S r₀ reqScen (Optimization.diracWeights σ₀) =
      myopicDecision N req S r₀ := by
  have h0 := weightedWithBotSum_dirac_subproblem (N := N) (req := req) (S := S) (r₀ := r₀)
    (reqScen := reqScen) σ₀ false hScen
  have h1 := weightedWithBotSum_dirac_subproblem (N := N) (req := req) (S := S) (r₀ := r₀)
    (reqScen := reqScen) σ₀ true hScen
  rw [hσ₀] at h0 h1
  apply Bool.eq_iff_iff.mpr
  rw [exactDecompDecision_eq_true_iff, myopicDecision_eq_true_iff, h0, h1]

end ConsensusAndMyopic

end

end Papers.arxiv_2503_07812
