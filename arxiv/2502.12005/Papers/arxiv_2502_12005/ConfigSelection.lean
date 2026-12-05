module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis Rousseas, Dimitra Panagou,
   "Feasibility Evaluation of Quadratic Programs for Constrained Control", arXiv:2502.12005v2,
   https://arxiv.org/abs/2502.12005v2. Original paper copyright (c) 2025 Panagiotis Rousseas,
   Dimitra Panagou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12005.ConfigFeasibility

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Configuration Graph Search, Maximum Feasible Subset Selection, and CBF-QP Control Synthesis

Formalization of LP-certified constraint configuration selection over the hypercube configuration
graph, global maximum feasible subset (maxFS) optimality of exhaustive greedy search, local
one-step neighbor heuristic search and its strict suboptimality, pointwise time-varying QP control
synthesis, and the two-dimensional nine-constraint CBF-QP benchmark snapshot from
`arXiv:2502.12005v2` under standard Lean axioms.

## Main declarations

- **Configuration graph edge bridge to dual LP and dropped-constraint minimizers**:
  `configLevel_eq_card_activeSetOfConfig`, `existsUnique_flipVertex_of_adj_level_step`,
  `configFeasibleSet_eq_of_adj_not_bddAbove_dualLp`, `same_minimizer_of_adj_dualLp`,
  `same_droppedMinimizer_of_adj_one_dualLp`.
- **Exhaustive greedy LP-based configuration selection and global maxFS optimality**:
  `feasibleHardConfigFinset`, `mem_feasibleHardConfigFinset_iff`,
  `mem_feasibleHardConfigFinset_iff_isConfigFeasible`, `card_feasibleHardConfigFinset_le_pow_sub`,
  `card_feasibleHardConfigFinset_le_pow`, `feasibleHardConfigFinset_nonempty_iff`,
  `IsGreedyMaxFSOptimal`, `exists_isGreedyMaxFSOptimal`,
  `hard_subset_activeSetOfConfig_of_isGreedyMaxFSOptimal`,
  `hardFeasibleSet_activeSetOfConfig_nonempty_of_isGreedyMaxFSOptimal`,
  `card_le_configLevel_of_isGreedyMaxFSOptimal`, `not_nonempty_insert_of_isGreedyMaxFSOptimal`,
  `configFeasibleSet_eq_hardFeasibleSet_of_isGreedyMaxFSOptimal`,
  `same_droppedMinimizer_of_isGreedyMaxFSOptimal`,
  `primalFeasibleSet_nonempty_iff_isGreedyMaxFSOptimal_one`,
  `isGreedyMaxFSOptimal_iff_eq_one_of_primalFeasible`.
- **Heuristic one-step neighbor search and strict local suboptimality**:
  `neighborConfigFinset`, `card_neighborConfigFinset`, `coe_mem_neighborConfigFinset_iff_adj`,
  `heuristicFeasiblePool`, `card_heuristicFeasiblePool_le`, `IsHeuristicStepOptimal`,
  `exists_isHeuristicStepOptimal`, `configLevel_le_of_isHeuristicStepOptimal`,
  `configLevel_le_add_one_of_isHeuristicStepOptimal`, `exists_heuristic_strictly_suboptimal`.
- **Pointwise time-varying control synthesis and 2D CBF-QP snapshot (`m = 2, C = 9`)**:
  `exists_timeVarying_maxFS_control`, `cbfSnapshotH`, `cbfSnapshotF`, `cbfSnapshotA`,
  `cbfSnapshotB`, `cbfSnapshotCh`, `cbfSnapshotCs`, `cbfSnapshotPStar`, `cbfSnapshotUStar`,
  `posDef_cbfSnapshotH`, `unconstrainedMin_cbfSnapshot`,
  `mem_feasibleHardConfigFinset_cbfSnapshot_iff`, `card_feasibleHardConfigFinset_cbfSnapshot`,
  `cbfQpSnapshot_fin2_fin9`.

## Source correspondence (`arXiv:2502.12005v2`)

- Section III-B (Lemma 1, Theorem 2 and Equation `(6*)`) and Section IV-B:
  `existsUnique_flipVertex_of_adj_level_step`,
  `configFeasibleSet_eq_of_adj_not_bddAbove_dualLp`, `same_minimizer_of_adj_dualLp`,
  `same_droppedMinimizer_of_adj_one_dualLp`.
- Section IV-B.1 (*Greedy Approach* and maxFS equivalence): `feasibleHardConfigFinset`,
  `card_feasibleHardConfigFinset_le_pow_sub`, `card_feasibleHardConfigFinset_le_pow`,
  `feasibleHardConfigFinset_nonempty_iff`, `IsGreedyMaxFSOptimal`, `exists_isGreedyMaxFSOptimal`,
  `card_le_configLevel_of_isGreedyMaxFSOptimal`, `not_nonempty_insert_of_isGreedyMaxFSOptimal`,
  `same_droppedMinimizer_of_isGreedyMaxFSOptimal`,
  `primalFeasibleSet_nonempty_iff_isGreedyMaxFSOptimal_one`.
- Section IV-B.2 (*Heuristic Search*):
  `neighborConfigFinset`, `card_neighborConfigFinset`, `coe_mem_neighborConfigFinset_iff_adj`,
  `heuristicFeasiblePool`, `card_heuristicFeasiblePool_le`, `IsHeuristicStepOptimal`,
  `exists_isHeuristicStepOptimal`, `configLevel_le_of_isHeuristicStepOptimal`,
  `configLevel_le_add_one_of_isHeuristicStepOptimal`, `exists_heuristic_strictly_suboptimal`.
- Section IV-B and Figure 3:
  `exists_timeVarying_maxFS_control`, `cbfSnapshotH`, `cbfSnapshotF`, `cbfSnapshotA`,
  `cbfSnapshotB`, `cbfSnapshotCh`, `cbfSnapshotCs`, `cbfSnapshotPStar`, `cbfSnapshotUStar`,
  `cbfQpSnapshot_fin2_fin9`.
-/

@[expose] public section

open Matrix Set

namespace Papers.arxiv_2502_12005

/-! ### Configuration Graph Edge Bridge to Dual LP and Dropped-Constraint Minimizers -/

section GraphEdgeBridge

/-- `configLevel P` equals the cardinality of the active index finset `activeSetOfConfig P`. -/
theorem configLevel_eq_card_activeSetOfConfig {C : ℕ} (P : Fin C → ℝ) :
    configLevel P = (activeSetOfConfig P).card := by rw [configLevel_def, ← activeSetOfConfig_def]

/-- Along an edge `(configGraph C).Adj PFeas PInf` with
`configLevel PInf.1 = configLevel PFeas.1 + 1`, a unique index `j₀` flips `PFeas` to `PInf`,
satisfying `PFeas.1 j₀ = -1` and `PInf.1 j₀ = 1`. -/
theorem existsUnique_flipVertex_of_adj_level_step {C : ℕ} {PFeas PInf : ↥(configFinset C)}
    (hAdj : (configGraph C).Adj PFeas PInf)
    (hLvl : configLevel PInf.1 = configLevel PFeas.1 + 1) :
    ∃! j₀ : Fin C, PInf = flipVertex PFeas j₀ ∧ PFeas.1 j₀ = -1 ∧ PInf.1 j₀ = 1 ∧
      ∀ j ≠ j₀, PFeas.1 j = PInf.1 j := by
  obtain ⟨j₀, hj₀, hUnique⟩ := configGraph_adj_iff_existsUnique_flipVertex.mp hAdj
  have hPFeas_j₀ : PFeas.1 j₀ = -1 := (isConfig_iff.mp (isConfig_coe PFeas) j₀).resolve_right
    fun hpos ↦ by
      have hdec := configLevel_flipConfig_of_eq_one hpos
      rw [← coe_flipVertex, ← hj₀] at hdec; omega
  have hPInf_j₀ : PInf.1 j₀ = 1 := by
    rw [hj₀, coe_flipVertex, flipConfig_apply_same, hPFeas_j₀]; norm_num
  have hEq : ∀ j ≠ j₀, PFeas.1 j = PInf.1 j := fun j hj ↦ by
    rw [hj₀, coe_flipVertex, flipConfig_apply_ne PFeas.1 hj]
  exact ⟨j₀, ⟨hj₀, hPFeas_j₀, hPInf_j₀, hEq⟩, fun j hj ↦ hUnique j hj.1⟩

/-- Polyhedron bridge along an upward level-step edge of `configGraph C` whose upper endpoint fails
the dual LP boundedness criterion. -/
theorem configFeasibleSet_eq_of_adj_not_bddAbove_dualLp {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) {PFeas PInf : ↥(configFinset C)} (hAdj : (configGraph C).Adj PFeas PInf)
    (hLvl : configLevel PInf.1 = configLevel PFeas.1 + 1)
    (hInfeasLP : ¬ BddAbove (dualLpObj B '' configNullCone A PInf.1)) :
    ∃! j₀ : Fin C, PInf = flipVertex PFeas j₀ ∧ PFeas.1 j₀ = -1 ∧ PInf.1 j₀ = 1 ∧
      configFeasibleSet A B PFeas.1 = configSubFeasibleSet A B PFeas.1 (Finset.univ \ {j₀}) := by
  obtain ⟨j₀, ⟨hj₀, hFeas_j₀, hInf_j₀, hEq⟩, hUnique⟩ :=
    existsUnique_flipVertex_of_adj_level_step hAdj hLvl
  have hInfeas := mt (isConfigFeasible_iff_bddAbove_dualLp A B (isConfig_coe PInf)).mp hInfeasLP
  refine ⟨j₀, ⟨hj₀, hFeas_j₀, hInf_j₀,
    configFeasibleSet_eq_of_card_diff_eq_one A B hInfeas hFeas_j₀ hInf_j₀ hEq⟩,
    fun j hj ↦ hUnique j ⟨hj.1, hj.2.1, hj.2.2.1, fun k hk ↦ ?_⟩⟩
  rw [hj.1, coe_flipVertex, flipConfig_apply_ne PFeas.1 hk]

/-- **Configuration graph edge bridge to dual LP and dropped-constraint minimizer**: if `PFeas` and
`PInf` are adjacent in `configGraph C` with `configLevel PInf.1 = configLevel PFeas.1 + 1`, `PFeas`
satisfies the dual LP boundedness condition, and `PInf` violates it, then there exists a unique
`j₀ : Fin C` flipping `PFeas` to `PInf` (`PFeas.1 j₀ = -1`, `PInf.1 j₀ = 1`), the feasible
polyhedron of `PFeas` equals `configSubFeasibleSet A B PFeas.1 (Finset.univ \ {j₀})`, and for
positive definite `H` the modified QP and dropped-index subproblem share a unique minimizer. -/
theorem same_minimizer_of_adj_dualLp {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    {PFeas PInf : ↥(configFinset C)} (hAdj : (configGraph C).Adj PFeas PInf)
    (hLvl : configLevel PInf.1 = configLevel PFeas.1 + 1)
    (hFeasLP : BddAbove (dualLpObj B '' configNullCone A PFeas.1))
    (hInfeasLP : ¬ BddAbove (dualLpObj B '' configNullCone A PInf.1)) :
    ∃! j₀ : Fin C, PInf = flipVertex PFeas j₀ ∧ PFeas.1 j₀ = -1 ∧ PInf.1 j₀ = 1 ∧
      configFeasibleSet A B PFeas.1 = configSubFeasibleSet A B PFeas.1 (Finset.univ \ {j₀}) ∧
      (∃! uStar, IsConfigMinimizer H F A B PFeas.1 uStar) ∧
      ∀ uStar, IsConfigMinimizer H F A B PFeas.1 uStar ↔
        IsConfigSubMinimizer H F A B PFeas.1 (Finset.univ \ {j₀}) uStar := by
  obtain ⟨j₀, ⟨hj₀, hFeas_j₀, hInf_j₀, hEq⟩, hUnique⟩ :=
    existsUnique_flipVertex_of_adj_level_step hAdj hLvl
  have hFeas := (isConfigFeasible_iff_bddAbove_dualLp A B (isConfig_coe PFeas)).mpr hFeasLP
  have hInfeas := mt (isConfigFeasible_iff_bddAbove_dualLp A B (isConfig_coe PInf)).mp hInfeasLP
  obtain ⟨hExU, hIff⟩ := same_minimizer_of_card_diff_eq_one hH F hFeas hInfeas hFeas_j₀ hInf_j₀ hEq
  refine ⟨j₀, ⟨hj₀, hFeas_j₀, hInf_j₀,
    configFeasibleSet_eq_of_card_diff_eq_one A B hInfeas hFeas_j₀ hInf_j₀ hEq, hExU, hIff⟩,
    fun j hj ↦ hUnique j ⟨hj.1, hj.2.1, hj.2.2.1, fun k hk ↦ by
      rw [hj.1, coe_flipVertex, flipConfig_apply_ne PFeas.1 hk]⟩⟩

/-- Specialization of `same_minimizer_of_adj_dualLp` to an edge incident to `PInf.1 = fun _ ↦ 1`,
equating `IsConfigMinimizer` at `PFeas` with `IsDroppedPrimalMinimizer` on `{j₀}`. -/
theorem same_droppedMinimizer_of_adj_one_dualLp {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    {PFeas PInf : ↥(configFinset C)} (hOne : PInf.1 = fun _ ↦ 1)
    (hAdj : (configGraph C).Adj PFeas PInf)
    (hFeasLP : BddAbove (dualLpObj B '' configNullCone A PFeas.1))
    (hInfeasLP : ¬ BddAbove (dualLpObj B '' nullCone A)) :
    ∃! j₀ : Fin C, PInf = flipVertex PFeas j₀ ∧ PFeas.1 j₀ = -1 ∧
      configFeasibleSet A B PFeas.1 = hardFeasibleSet A B (Finset.univ \ {j₀}) ∧
      (∃! uStar, IsConfigMinimizer H F A B PFeas.1 uStar) ∧
      ∀ uStar, IsConfigMinimizer H F A B PFeas.1 uStar ↔
        IsDroppedPrimalMinimizer H F A B {j₀} uStar := by
  obtain ⟨j₀, hj₀, hUnique⟩ := configGraph_adj_iff_existsUnique_flipVertex.mp hAdj
  have hFeas_j₀ : PFeas.1 j₀ = -1 := by
    have hflip : PInf.1 j₀ = -PFeas.1 j₀ := by rw [hj₀, coe_flipVertex, flipConfig_apply_same]
    rw [hOne] at hflip; linarith
  have hPFeas_eq : PFeas.1 = flipConfig (fun _ ↦ 1) j₀ := by
    have hinv : PFeas = flipVertex PInf j₀ := by rw [hj₀, flipVertex_flipVertex_same]
    rw [congrArg Subtype.val hinv, coe_flipVertex, hOne]
  have hFeas : IsConfigFeasible A B (flipConfig (fun _ ↦ 1) j₀) :=
    hPFeas_eq ▸ (isConfigFeasible_iff_bddAbove_dualLp A B (isConfig_coe PFeas)).mpr hFeasLP
  have hInfeas : ¬ IsConfigFeasible A B (fun _ ↦ 1) := by
    rw [isConfigFeasible_one_iff, primalFeasible_iff_bddAbove_dualLp]; exact hInfeasLP
  obtain ⟨hSetEq, hExU, hIff⟩ := same_droppedMinimizer_of_singleton hH F hFeas hInfeas
  rw [← hPFeas_eq] at hSetEq hExU hIff
  exact ⟨j₀, ⟨hj₀, hFeas_j₀, hSetEq, hExU, hIff⟩, fun j hj ↦ hUnique j hj.1⟩

end GraphEdgeBridge

/-! ### Greedy Exhaustive LP-Based Selection and Global maxFS Optimality -/

section GreedySelection

/-- Finite set of hard-admissible configurations certified feasible by boundedness above of the
sign-restricted nullspace dual linear program `dualLpObj B` on `configNullCone A P`. -/
noncomputable def feasibleHardConfigFinset {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) (Ch : Finset (Fin C)) : Finset (Fin C → ℝ) :=
  @Finset.filter _ (fun P ↦ BddAbove (dualLpObj B '' configNullCone A P))
    (Classical.decPred _) (hardAdmissibleFinset Ch)
lemma feasibleHardConfigFinset_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (Ch : Finset (Fin C)) : feasibleHardConfigFinset A B Ch =
      @Finset.filter _ (fun P ↦ BddAbove (dualLpObj B '' configNullCone A P))
        (Classical.decPred _) (hardAdmissibleFinset Ch) := rfl
@[simp, grind =] lemma mem_feasibleHardConfigFinset_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {Ch : Finset (Fin C)} {P : Fin C → ℝ} :
    P ∈ feasibleHardConfigFinset A B Ch ↔
      IsHardAdmissible Ch P ∧ BddAbove (dualLpObj B '' configNullCone A P) := by
  rw [feasibleHardConfigFinset_def, @Finset.mem_filter, mem_hardAdmissibleFinset_iff]
/-- Filter representation of `feasibleHardConfigFinset` for any decidability instance. -/
theorem feasibleHardConfigFinset_eq_filter {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) (Ch : Finset (Fin C))
    [DecidablePred fun P ↦ BddAbove (dualLpObj B '' configNullCone A P)] :
    feasibleHardConfigFinset A B Ch =
      (hardAdmissibleFinset Ch).filter fun P ↦ BddAbove (dualLpObj B '' configNullCone A P) := by
  ext P; simp

/-- Geometric characterization of `feasibleHardConfigFinset` via `IsConfigFeasible A B P`. -/
theorem mem_feasibleHardConfigFinset_iff_isConfigFeasible {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Ch : Finset (Fin C)} {P : Fin C → ℝ} :
    P ∈ feasibleHardConfigFinset A B Ch ↔ IsHardAdmissible Ch P ∧ IsConfigFeasible A B P :=
  mem_feasibleHardConfigFinset_iff.trans <| and_congr_right fun hAdm ↦
    (isConfigFeasible_iff_bddAbove_dualLp A B (isHardAdmissible_iff.mp hAdm).1).symm
/-- `feasibleHardConfigFinset A B Ch` is a subset of `hardAdmissibleFinset Ch`. -/
theorem feasibleHardConfigFinset_subset_hardAdmissibleFinset {m C : ℕ}
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (Ch : Finset (Fin C)) :
    feasibleHardConfigFinset A B Ch ⊆ hardAdmissibleFinset Ch := fun _ hP ↦
  mem_hardAdmissibleFinset_iff.mpr (mem_feasibleHardConfigFinset_iff.mp hP).1
/-- `feasibleHardConfigFinset A B Ch` is a subset of `configFinset C`. -/
theorem feasibleHardConfigFinset_subset_configFinset {m C : ℕ}
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (Ch : Finset (Fin C)) :
    feasibleHardConfigFinset A B Ch ⊆ configFinset C := fun _ hP ↦
  mem_configFinset_iff.mpr (isHardAdmissible_iff.mp (mem_feasibleHardConfigFinset_iff.mp hP).1).1

/-- Tight hard-constraint cardinality bound `(feasibleHardConfigFinset A B Ch).card ≤ 2^(C - |Ch|)`.
-/
theorem card_feasibleHardConfigFinset_le_pow_sub {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) (Ch : Finset (Fin C)) :
    (feasibleHardConfigFinset A B Ch).card ≤ 2 ^ (C - Ch.card) :=
  (Finset.card_le_card (feasibleHardConfigFinset_subset_hardAdmissibleFinset A B Ch)).trans_eq
    (card_hardAdmissibleFinset Ch)
/-- Global hypercube cardinality bound `(feasibleHardConfigFinset A B Ch).card ≤ 2 ^ C`. -/
theorem card_feasibleHardConfigFinset_le_pow {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) (Ch : Finset (Fin C)) :
    (feasibleHardConfigFinset A B Ch).card ≤ 2 ^ C :=
  (card_feasibleHardConfigFinset_le_pow_sub A B Ch).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le C Ch.card))

/-- Any `u ∈ hardFeasibleSet A B Ch` induces `pointConfig A B u ∈ feasibleHardConfigFinset A B Ch`.
-/
theorem pointConfig_mem_feasibleHardConfigFinset_of_mem_hardFeasibleSet {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Ch : Finset (Fin C)} {u : Fin m → ℝ}
    (hu : u ∈ hardFeasibleSet A B Ch) : pointConfig A B u ∈ feasibleHardConfigFinset A B Ch :=
  mem_feasibleHardConfigFinset_iff_isConfigFeasible.mpr
    ⟨isHardAdmissible_pointConfig_of_mem_hardFeasibleSet hu, isConfigFeasible_pointConfig A B u⟩
/-- If `u ∈ hardFeasibleSet A B S`, every index in `S` is active in `pointConfig A B u`. -/
theorem subset_activeSetOfConfig_pointConfig_of_mem_hardFeasibleSet {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {S : Finset (Fin C)} {u : Fin m → ℝ}
    (hu : u ∈ hardFeasibleSet A B S) : S ⊆ activeSetOfConfig (pointConfig A B u) := fun j hj ↦ by
  rw [mem_activeSetOfConfig_iff, pointConfig_apply]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (mem_hardFeasibleSet_iff.mp hu j hj))
/-- `feasibleHardConfigFinset A B Ch` is nonempty iff `hardFeasibleSet A B Ch` is nonempty. -/
theorem feasibleHardConfigFinset_nonempty_iff {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) (Ch : Finset (Fin C)) :
    (feasibleHardConfigFinset A B Ch).Nonempty ↔ (hardFeasibleSet A B Ch).Nonempty := by
  simp only [Finset.Nonempty, mem_feasibleHardConfigFinset_iff_isConfigFeasible]
  exact exists_hardAdmissible_isConfigFeasible_iff_hardFeasible A B Ch

/-- Exhaustive greedy configuration optimality: `PStar` belongs to `feasibleHardConfigFinset A B Ch`
and maximizes `configLevel` across all feasible hard-admissible configurations. -/
def IsGreedyMaxFSOptimal {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (Ch : Finset (Fin C)) (PStar : Fin C → ℝ) : Prop :=
  PStar ∈ feasibleHardConfigFinset A B Ch ∧
    ∀ P ∈ feasibleHardConfigFinset A B Ch, configLevel P ≤ configLevel PStar
lemma isGreedyMaxFSOptimal_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (Ch : Finset (Fin C)) (PStar : Fin C → ℝ) : IsGreedyMaxFSOptimal A B Ch PStar =
      (PStar ∈ feasibleHardConfigFinset A B Ch ∧
        ∀ P ∈ feasibleHardConfigFinset A B Ch, configLevel P ≤ configLevel PStar) := rfl
@[simp, grind =] lemma isGreedyMaxFSOptimal_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {Ch : Finset (Fin C)} {PStar : Fin C → ℝ} :
    IsGreedyMaxFSOptimal A B Ch PStar ↔ PStar ∈ feasibleHardConfigFinset A B Ch ∧
      ∀ P ∈ feasibleHardConfigFinset A B Ch, configLevel P ≤ configLevel PStar := Iff.rfl

/-- Existence of a greedy maxFS-optimal configuration when `(hardFeasibleSet A B Ch).Nonempty`. -/
theorem exists_isGreedyMaxFSOptimal {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ}
    {Ch : Finset (Fin C)} (hHard : (hardFeasibleSet A B Ch).Nonempty) :
    ∃ PStar, IsGreedyMaxFSOptimal A B Ch PStar :=
  Finset.exists_max_image (feasibleHardConfigFinset A B Ch) configLevel
    ((feasibleHardConfigFinset_nonempty_iff A B Ch).mpr hHard)
/-- Any two greedy maxFS-optimal configurations have the same level `configLevel`. -/
theorem configLevel_eq_of_isGreedyMaxFSOptimal {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {Ch : Finset (Fin C)} {P₁ P₂ : Fin C → ℝ}
    (h₁ : IsGreedyMaxFSOptimal A B Ch P₁) (h₂ : IsGreedyMaxFSOptimal A B Ch P₂) :
    configLevel P₁ = configLevel P₂ := le_antisymm (h₂.2 P₁ h₁.1) (h₁.2 P₂ h₂.1)
/-- Given a greedy maxFS-optimal `PStar`, any `P ∈ feasibleHardConfigFinset A B Ch` is greedy
maxFS-optimal iff `configLevel P = configLevel PStar`. -/
theorem isGreedyMaxFSOptimal_iff_configLevel_eq {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {Ch : Finset (Fin C)} {P PStar : Fin C → ℝ}
    (hOpt : IsGreedyMaxFSOptimal A B Ch PStar) (hP : P ∈ feasibleHardConfigFinset A B Ch) :
    IsGreedyMaxFSOptimal A B Ch P ↔ configLevel P = configLevel PStar :=
  ⟨fun h ↦ configLevel_eq_of_isGreedyMaxFSOptimal h hOpt,
    fun hEq ↦ ⟨hP, fun Q hQ ↦ hEq.symm ▸ hOpt.2 Q hQ⟩⟩

/-- Every greedy maxFS-optimal configuration keeps all hard constraints `Ch` active. -/
theorem hard_subset_activeSetOfConfig_of_isGreedyMaxFSOptimal {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Ch : Finset (Fin C)} {PStar : Fin C → ℝ}
    (hOpt : IsGreedyMaxFSOptimal A B Ch PStar) : Ch ⊆ activeSetOfConfig PStar := fun j hj ↦
  mem_activeSetOfConfig_iff.mpr
    ((isHardAdmissible_iff.mp (mem_feasibleHardConfigFinset_iff.mp hOpt.1).1).2 j hj)
/-- The active set `activeSetOfConfig PStar` of any greedy maxFS-optimal `PStar` is feasible. -/
theorem hardFeasibleSet_activeSetOfConfig_nonempty_of_isGreedyMaxFSOptimal {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Ch : Finset (Fin C)} {PStar : Fin C → ℝ}
    (hOpt : IsGreedyMaxFSOptimal A B Ch PStar) :
    (hardFeasibleSet A B (activeSetOfConfig PStar)).Nonempty := by
  obtain ⟨hAdm, hFeas⟩ := mem_feasibleHardConfigFinset_iff_isConfigFeasible.mp hOpt.1
  refine (isConfigFeasible_iff.mp hFeas).mono (configFeasibleSet_subset_hardFeasibleSet A B ?_)
  exact isHardAdmissible_iff.mpr ⟨(isHardAdmissible_iff.mp hAdm).1,
    fun _ hj ↦ mem_activeSetOfConfig_iff.mp hj⟩

/-- **Maximum Feasible Subset (maxFS) optimality**: every jointly feasible constraint subset `S`
containing `Ch` satisfies `S.card ≤ configLevel PStar`. -/
theorem card_le_configLevel_of_isGreedyMaxFSOptimal {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {Ch S : Finset (Fin C)} {PStar : Fin C → ℝ}
    (hOpt : IsGreedyMaxFSOptimal A B Ch PStar) (hCh : Ch ⊆ S)
    (hS : (hardFeasibleSet A B S).Nonempty) : S.card ≤ configLevel PStar := by
  obtain ⟨u, hu⟩ := hS
  have huCh : u ∈ hardFeasibleSet A B Ch :=
    mem_hardFeasibleSet_iff.mpr fun j hj ↦ mem_hardFeasibleSet_iff.mp hu j (hCh hj)
  calc S.card ≤ (activeSetOfConfig (pointConfig A B u)).card :=
      Finset.card_le_card (subset_activeSetOfConfig_pointConfig_of_mem_hardFeasibleSet hu)
    _ = configLevel (pointConfig A B u) := (configLevel_eq_card_activeSetOfConfig _).symm
    _ ≤ configLevel PStar :=
      hOpt.2 _ (pointConfig_mem_feasibleHardConfigFinset_of_mem_hardFeasibleSet huCh)
/-- Active-set cardinality form of maxFS optimality: `S.card ≤ (activeSetOfConfig PStar).card`. -/
theorem card_le_card_activeSetOfConfig_of_isGreedyMaxFSOptimal {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Ch S : Finset (Fin C)} {PStar : Fin C → ℝ}
    (hOpt : IsGreedyMaxFSOptimal A B Ch PStar) (hCh : Ch ⊆ S)
    (hS : (hardFeasibleSet A B S).Nonempty) : S.card ≤ (activeSetOfConfig PStar).card :=
  configLevel_eq_card_activeSetOfConfig PStar ▸
    card_le_configLevel_of_isGreedyMaxFSOptimal hOpt hCh hS

/-- **Inclusion maximality**: adjoining any disregarded index `j ∉ activeSetOfConfig PStar` to
`activeSetOfConfig PStar` yields an infeasible constraint subset. -/
theorem not_nonempty_insert_of_isGreedyMaxFSOptimal {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {Ch : Finset (Fin C)} {PStar : Fin C → ℝ}
    (hOpt : IsGreedyMaxFSOptimal A B Ch PStar) {j : Fin C} (hj : j ∉ activeSetOfConfig PStar) :
    ¬ (hardFeasibleSet A B (insert j (activeSetOfConfig PStar))).Nonempty := fun hIns ↦ by
  have hChIns := (hard_subset_activeSetOfConfig_of_isGreedyMaxFSOptimal hOpt).trans
    (Finset.subset_insert j (activeSetOfConfig PStar))
  have hCardLe := card_le_card_activeSetOfConfig_of_isGreedyMaxFSOptimal hOpt hChIns hIns
  rw [Finset.card_insert_of_notMem hj] at hCardLe; omega

/-- For any greedy maxFS-optimal `PStar`, `configFeasibleSet A B PStar` equals
`hardFeasibleSet A B (activeSetOfConfig PStar)`. -/
theorem configFeasibleSet_eq_hardFeasibleSet_of_isGreedyMaxFSOptimal {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Ch : Finset (Fin C)} {PStar : Fin C → ℝ}
    (hOpt : IsGreedyMaxFSOptimal A B Ch PStar) :
    configFeasibleSet A B PStar = hardFeasibleSet A B (activeSetOfConfig PStar) := by
  have hCfg := (isHardAdmissible_iff.mp (mem_feasibleHardConfigFinset_iff.mp hOpt.1).1).1
  obtain ⟨hSetEq, _, _, _⟩ := same_droppedMinimizer_of_maximal_activeSet
    (Matrix.PosDef.one : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef) 0
    (hardFeasibleSet_activeSetOfConfig_nonempty_of_isGreedyMaxFSOptimal hOpt)
    (fun _ hj ↦ not_nonempty_insert_of_isGreedyMaxFSOptimal hOpt hj)
  rwa [configOfActiveSet_activeSetOfConfig hCfg] at hSetEq

/-- **Exact primal minimizer equivalence for greedy maxFS selection**: for positive definite `H` and
greedy maxFS-optimal `PStar`, `configFeasibleSet A B PStar` equals
`hardFeasibleSet A B (activeSetOfConfig PStar)`, and `IsConfigMinimizer` shares a unique minimizer
with `IsDroppedPrimalMinimizer` on `Finset.univ \ activeSetOfConfig PStar`. -/
theorem same_droppedMinimizer_of_isGreedyMaxFSOptimal {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ}
    {Ch : Finset (Fin C)} {PStar : Fin C → ℝ} (hOpt : IsGreedyMaxFSOptimal A B Ch PStar) :
    configFeasibleSet A B PStar = hardFeasibleSet A B (activeSetOfConfig PStar) ∧
    (∃! uStar, IsConfigMinimizer H F A B PStar uStar) ∧
    ∀ uStar, IsConfigMinimizer H F A B PStar uStar ↔
      IsDroppedPrimalMinimizer H F A B (Finset.univ \ activeSetOfConfig PStar) uStar := by
  have hCfg := (isHardAdmissible_iff.mp (mem_feasibleHardConfigFinset_iff.mp hOpt.1).1).1
  obtain ⟨hSetEq, _, hExU, hIff⟩ := same_droppedMinimizer_of_maximal_activeSet hH F
    (hardFeasibleSet_activeSetOfConfig_nonempty_of_isGreedyMaxFSOptimal hOpt)
    (fun _ hj ↦ not_nonempty_insert_of_isGreedyMaxFSOptimal hOpt hj)
  rw [configOfActiveSet_activeSetOfConfig hCfg] at hSetEq hExU hIff
  exact ⟨hSetEq, hExU, hIff⟩

/-- Full-feasibility consistency: `(primalFeasibleSet A B).Nonempty` holds iff `fun _ ↦ 1` is greedy
maxFS-optimal. -/
theorem primalFeasibleSet_nonempty_iff_isGreedyMaxFSOptimal_one {m C : ℕ}
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (Ch : Finset (Fin C)) :
    (primalFeasibleSet A B).Nonempty ↔ IsGreedyMaxFSOptimal A B Ch (fun _ ↦ 1) := by
  refine ⟨fun hFeas ↦ ⟨mem_feasibleHardConfigFinset_iff_isConfigFeasible.mpr
      ⟨isHardAdmissible_one Ch, isConfigFeasible_one_iff.mpr hFeas⟩, fun P _ ↦ ?_⟩,
    fun hOpt ↦ isConfigFeasible_one_iff.mp
      (mem_feasibleHardConfigFinset_iff_isConfigFeasible.mp hOpt.1).2⟩
  rw [configLevel_one]; exact configLevel_le P
/-- When `primalFeasibleSet A B` is nonempty, `fun _ ↦ 1` is the unique greedy maxFS optimum. -/
theorem isGreedyMaxFSOptimal_iff_eq_one_of_primalFeasible {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} (Ch : Finset (Fin C))
    (hFeas : (primalFeasibleSet A B).Nonempty) {P : Fin C → ℝ} :
    IsGreedyMaxFSOptimal A B Ch P ↔ P = fun _ ↦ 1 := by
  have hOne := (primalFeasibleSet_nonempty_iff_isGreedyMaxFSOptimal_one A B Ch).mp hFeas
  refine ⟨fun hP ↦ ?_, fun hEq ↦ hEq ▸ hOne⟩
  have hCfg := (isHardAdmissible_iff.mp (mem_feasibleHardConfigFinset_iff.mp hP.1).1).1
  have hEqLvl := configLevel_eq_of_isGreedyMaxFSOptimal hP hOne
  rw [configLevel_one] at hEqLvl; exact (configLevel_eq_card_iff_eq_one hCfg).mp hEqLvl

end GreedySelection

/-! ### Heuristic One-Step Neighbor Search and Strict Local Suboptimality -/

section HeuristicSearch

/-- Finite set of the `C` single-flip neighbor configurations of `P : ↥(configFinset C)`. -/
noncomputable def neighborConfigFinset {C : ℕ} (P : ↥(configFinset C)) : Finset (Fin C → ℝ) :=
  Finset.univ.image fun j : Fin C ↦ (flipVertex P j).1
lemma neighborConfigFinset_def {C : ℕ} (P : ↥(configFinset C)) :
    neighborConfigFinset P = Finset.univ.image fun j : Fin C ↦ (flipVertex P j).1 := rfl
@[simp, grind =] lemma mem_neighborConfigFinset_iff {C : ℕ} {P : ↥(configFinset C)}
    {Q : Fin C → ℝ} : Q ∈ neighborConfigFinset P ↔ ∃ j : Fin C, flipConfig P.1 j = Q := by
  simp [neighborConfigFinset_def]
/-- Every vertex `P : ↥(configFinset C)` has exactly `C` single-flip neighbor configurations. -/
@[simp] theorem card_neighborConfigFinset {C : ℕ} (P : ↥(configFinset C)) :
    (neighborConfigFinset P).card = C := by
  rw [neighborConfigFinset_def, Finset.card_image_of_injective]
  · simp
  · intro i j hij; exact flipConfig_injective (isConfig_coe P) (by simpa using hij)
/-- No vertex configuration belongs to its own single-flip neighbor finset. -/
theorem notMem_neighborConfigFinset_self {C : ℕ} (P : ↥(configFinset C)) :
    P.1 ∉ neighborConfigFinset P := by
  rw [mem_neighborConfigFinset_iff]; rintro ⟨j, hj⟩; exact flipConfig_ne_self (isConfig_coe P) j hj
/-- `Q.1 ∈ neighborConfigFinset P` holds iff `P` and `Q` are adjacent in `configGraph C`. -/
theorem coe_mem_neighborConfigFinset_iff_adj {C : ℕ} {P Q : ↥(configFinset C)} :
    Q.1 ∈ neighborConfigFinset P ↔ (configGraph C).Adj P Q := by
  rw [mem_neighborConfigFinset_iff, configGraph_adj_iff_exists_flipVertex]
  exact exists_congr fun j ↦ ⟨fun h ↦ Subtype.ext (by simpa using h.symm),
    fun h ↦ by simpa using (congrArg Subtype.val h).symm⟩
/-- Every element of `neighborConfigFinset P` belongs to `configFinset C`. -/
theorem neighborConfigFinset_subset_configFinset {C : ℕ} (P : ↥(configFinset C)) :
    neighborConfigFinset P ⊆ configFinset C := fun _ hQ ↦
  let ⟨j, hj⟩ := mem_neighborConfigFinset_iff.mp hQ
  hj ▸ mem_configFinset_iff.mpr (isConfig_flipConfig (isConfig_coe P) j)

/-- Local feasible candidate pool `(insert P.1 (neighborConfigFinset P)) ∩ feasibleHardConfigFinset`
evaluated by one step of the neighbor heuristic search from vertex `P`. -/
noncomputable def heuristicFeasiblePool {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (Ch : Finset (Fin C)) (P : ↥(configFinset C)) : Finset (Fin C → ℝ) :=
  insert P.1 (neighborConfigFinset P) ∩ feasibleHardConfigFinset A B Ch
lemma heuristicFeasiblePool_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (Ch : Finset (Fin C)) (P : ↥(configFinset C)) : heuristicFeasiblePool A B Ch P =
      insert P.1 (neighborConfigFinset P) ∩ feasibleHardConfigFinset A B Ch := rfl
@[simp, grind =] lemma mem_heuristicFeasiblePool_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {Ch : Finset (Fin C)} {P : ↥(configFinset C)} {Q : Fin C → ℝ} :
    Q ∈ heuristicFeasiblePool A B Ch P ↔
      (Q = P.1 ∨ Q ∈ neighborConfigFinset P) ∧ Q ∈ feasibleHardConfigFinset A B Ch := by
  rw [heuristicFeasiblePool_def, Finset.mem_inter, Finset.mem_insert]
/-- The unpruned local ball `insert P.1 (neighborConfigFinset P)` has exact cardinality `C + 1`. -/
@[simp] theorem card_insert_neighborConfigFinset {C : ℕ} (P : ↥(configFinset C)) :
    (insert P.1 (neighborConfigFinset P)).card = C + 1 := by
  rw [Finset.card_insert_of_notMem (notMem_neighborConfigFinset_self P), card_neighborConfigFinset]
/-- The local feasible pool `heuristicFeasiblePool A B Ch P` has cardinality at most `C + 1`. -/
theorem card_heuristicFeasiblePool_le {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (Ch : Finset (Fin C)) (P : ↥(configFinset C)) :
    (heuristicFeasiblePool A B Ch P).card ≤ C + 1 :=
  (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_insert_neighborConfigFinset P)
/-- Whenever `P.1 ∈ feasibleHardConfigFinset A B Ch`, `P.1` belongs to `heuristicFeasiblePool`. -/
theorem self_mem_heuristicFeasiblePool {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ}
    {Ch : Finset (Fin C)} {P : ↥(configFinset C)} (hP : P.1 ∈ feasibleHardConfigFinset A B Ch) :
    P.1 ∈ heuristicFeasiblePool A B Ch P := mem_heuristicFeasiblePool_iff.mpr ⟨Or.inl rfl, hP⟩

/-- Optimality predicate for one step of the local neighbor heuristic search from `P`. -/
def IsHeuristicStepOptimal {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (Ch : Finset (Fin C)) (P : ↥(configFinset C)) (PNext : Fin C → ℝ) : Prop :=
  PNext ∈ heuristicFeasiblePool A B Ch P ∧
    ∀ Q ∈ heuristicFeasiblePool A B Ch P, configLevel Q ≤ configLevel PNext
lemma isHeuristicStepOptimal_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (Ch : Finset (Fin C)) (P : ↥(configFinset C)) (PNext : Fin C → ℝ) :
    IsHeuristicStepOptimal A B Ch P PNext = (PNext ∈ heuristicFeasiblePool A B Ch P ∧
      ∀ Q ∈ heuristicFeasiblePool A B Ch P, configLevel Q ≤ configLevel PNext) := rfl
@[simp, grind =] lemma isHeuristicStepOptimal_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {Ch : Finset (Fin C)} {P : ↥(configFinset C)} {PNext : Fin C → ℝ} :
    IsHeuristicStepOptimal A B Ch P PNext ↔ PNext ∈ heuristicFeasiblePool A B Ch P ∧
      ∀ Q ∈ heuristicFeasiblePool A B Ch P, configLevel Q ≤ configLevel PNext := Iff.rfl
/-- Every heuristic step selection `PNext` belongs to `feasibleHardConfigFinset A B Ch`. -/
theorem mem_feasibleHardConfigFinset_of_isHeuristicStepOptimal {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Ch : Finset (Fin C)} {P : ↥(configFinset C)}
    {PNext : Fin C → ℝ} (hStep : IsHeuristicStepOptimal A B Ch P PNext) :
    PNext ∈ feasibleHardConfigFinset A B Ch := (mem_heuristicFeasiblePool_iff.mp hStep.1).2
/-- Existence of a one-step heuristic-optimal configuration when `P.1 ∈ feasibleHardConfigFinset`.
-/
theorem exists_isHeuristicStepOptimal {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ}
    {Ch : Finset (Fin C)} {P : ↥(configFinset C)} (hP : P.1 ∈ feasibleHardConfigFinset A B Ch) :
    ∃ PNext, IsHeuristicStepOptimal A B Ch P PNext :=
  Finset.exists_max_image (heuristicFeasiblePool A B Ch P) configLevel
    ⟨P.1, self_mem_heuristicFeasiblePool hP⟩
/-- Monotonicity `configLevel P.1 ≤ configLevel PNext` under one heuristic search step. -/
theorem configLevel_le_of_isHeuristicStepOptimal {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {Ch : Finset (Fin C)} {P : ↥(configFinset C)} {PNext : Fin C → ℝ}
    (hP : P.1 ∈ feasibleHardConfigFinset A B Ch)
    (hStep : IsHeuristicStepOptimal A B Ch P PNext) : configLevel P.1 ≤ configLevel PNext :=
  hStep.2 P.1 (self_mem_heuristicFeasiblePool hP)
/-- Every `Q ∈ heuristicFeasiblePool A B Ch P` satisfies `configLevel Q ≤ configLevel P.1 + 1`. -/
theorem configLevel_le_add_one_of_mem_heuristicFeasiblePool {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Ch : Finset (Fin C)} {P : ↥(configFinset C)}
    {Q : Fin C → ℝ} (hQ : Q ∈ heuristicFeasiblePool A B Ch P) :
    configLevel Q ≤ configLevel P.1 + 1 := by
  rcases (mem_heuristicFeasiblePool_iff.mp hQ).1 with rfl | hNbr
  · omega
  · obtain ⟨j, rfl⟩ := mem_neighborConfigFinset_iff.mp hNbr
    rcases isConfig_iff.mp (isConfig_coe P) j with hneg | hpos
    · rw [configLevel_flipConfig_of_eq_neg_one hneg]
    · have hdec := configLevel_flipConfig_of_eq_one hpos; omega
/-- One-step level increment bound `configLevel PNext ≤ configLevel P.1 + 1`. -/
theorem configLevel_le_add_one_of_isHeuristicStepOptimal {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Ch : Finset (Fin C)} {P : ↥(configFinset C)}
    {PNext : Fin C → ℝ} (hStep : IsHeuristicStepOptimal A B Ch P PNext) :
    configLevel PNext ≤ configLevel P.1 + 1 :=
  configLevel_le_add_one_of_mem_heuristicFeasiblePool hStep.1
/-- Any global greedy maxFS-optimal vertex `P` is a fixed-point optimum of `IsHeuristicStepOptimal`.
-/
theorem isHeuristicStepOptimal_self_of_isGreedyMaxFSOptimal {m C : ℕ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {Ch : Finset (Fin C)} {P : ↥(configFinset C)}
    (hOpt : IsGreedyMaxFSOptimal A B Ch P.1) : IsHeuristicStepOptimal A B Ch P P.1 :=
  ⟨self_mem_heuristicFeasiblePool hOpt.1,
    fun Q hQ ↦ hOpt.2 Q (mem_heuristicFeasiblePool_iff.mp hQ).2⟩

private def suboptMatA : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ j ↦ match j with | 0 => -1 | 1 => 1 | 2 => -1 | 3 => 1
private def suboptRhsB : Fin 4 → ℝ | 0 => 10 | 1 => 0 | 2 => -2 | 3 => 1

/-- **Strict suboptimality of one-step neighbor heuristic search**: there exist a concrete positive
definite QP (`m = 1, C = 4`, `H = 1`, `F = 0`, `Ch = {0}`, `Cs = {1, 2, 3}`) with nonempty
`hardFeasibleSet A B Ch`, a feasible hard-admissible starting vertex `P₀ : ↥(configFinset 4)` of
level `2` (unique QP minimizer `fun _ ↦ 2`), and a global optimum `PStar` (`IsGreedyMaxFSOptimal`,
level `3`, unique QP minimizer `0`) such that every `PNext` satisfying `IsHeuristicStepOptimal`
from `P₀` satisfies `PNext = P₀.1` and `configLevel PNext < configLevel PStar`. -/
theorem exists_heuristic_strictly_suboptimal :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : Fin 1 → ℝ := 0
    H.PosDef ∧ ∃ (A : Matrix (Fin 1) (Fin 4) ℝ) (B : Fin 4 → ℝ) (Ch Cs : Finset (Fin 4))
      (P₀ : ↥(configFinset 4)) (PStar : Fin 4 → ℝ),
      Disjoint Ch Cs ∧ Ch ∪ Cs = Finset.univ ∧ (hardFeasibleSet A B Ch).Nonempty ∧
      P₀.1 ∈ feasibleHardConfigFinset A B Ch ∧ configLevel P₀.1 = 2 ∧
      IsConfigMinimizer H F A B P₀.1 (fun _ ↦ 2) ∧
      IsGreedyMaxFSOptimal A B Ch PStar ∧ configLevel PStar = 3 ∧
      IsConfigMinimizer H F A B PStar 0 ∧ (∃ PNext, IsHeuristicStepOptimal A B Ch P₀ PNext) ∧
      ∀ PNext, IsHeuristicStepOptimal A B Ch P₀ PNext →
        PNext = P₀.1 ∧ configLevel PNext < configLevel PStar := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1; let F : Fin 1 → ℝ := 0
  let Ch : Finset (Fin 4) := {0}; let Cs : Finset (Fin 4) := {1, 2, 3}
  let P₀ : ↥(configFinset 4) := ⟨configOfActiveSet {0, 2}, configOfActiveSet_mem_configFinset _⟩
  let PStar : Fin 4 → ℝ := configOfActiveSet {0, 1, 3}
  have hCost (u : Fin 1 → ℝ) : primalCost H F u = u 0 * u 0 := by
    rw [primalCost_def]; simp [H, F, mulVec, dotProduct]
  have hP₀_feas : IsConfigPointFeasible suboptMatA suboptRhsB P₀.1 (fun _ ↦ 2) :=
    isConfigPointFeasible_iff_mul_le.mpr fun j ↦ by
      fin_cases j <;> simp [P₀, suboptMatA, suboptRhsB, mulVec, dotProduct]; norm_num
  have hP₀_min : IsConfigMinimizer H F suboptMatA suboptRhsB P₀.1 (fun _ ↦ 2) :=
    isConfigMinimizer_iff.mpr ⟨hP₀_feas, fun u hu ↦ by
      have h2 := (isConfigPointFeasible_iff_mul_le.mp hu) 2
      simp only [P₀, configOfActiveSet_apply, suboptMatA, suboptRhsB, mulVec, dotProduct,
        Fintype.sum_unique, transpose_apply, Matrix.of_apply] at h2
      rw [hCost, hCost]; norm_num at h2 ⊢; nlinarith⟩
  have hP₀_mem : P₀.1 ∈ feasibleHardConfigFinset suboptMatA suboptRhsB Ch :=
    mem_feasibleHardConfigFinset_iff_isConfigFeasible.mpr
      ⟨isHardAdmissible_configOfActiveSet_iff.mpr (by decide), ⟨fun _ ↦ 2, hP₀_feas⟩⟩
  have hPStar_feas : IsConfigPointFeasible suboptMatA suboptRhsB PStar 0 :=
    isConfigPointFeasible_iff_mul_le.mpr fun j ↦ by
      fin_cases j <;> simp [PStar, suboptMatA, suboptRhsB, mulVec, dotProduct]
  have hPStar_min : IsConfigMinimizer H F suboptMatA suboptRhsB PStar 0 :=
    isConfigMinimizer_iff.mpr ⟨hPStar_feas, fun u _ ↦ by
      rw [primalCost_zero, hCost]; exact mul_self_nonneg (u 0)⟩
  have hPStar_mem : PStar ∈ feasibleHardConfigFinset suboptMatA suboptRhsB Ch :=
    mem_feasibleHardConfigFinset_iff_isConfigFeasible.mpr
      ⟨isHardAdmissible_configOfActiveSet_iff.mpr (by decide), ⟨0, hPStar_feas⟩⟩
  have hNoFull : ¬ (primalFeasibleSet suboptMatA suboptRhsB).Nonempty := by
    rintro ⟨u, hu⟩
    have h1 := isPrimalFeasible_iff.mp (mem_primalFeasibleSet_iff.mp hu) 1
    have h2 := isPrimalFeasible_iff.mp (mem_primalFeasibleSet_iff.mp hu) 2
    simp only [suboptMatA, suboptRhsB, mulVec, dotProduct, Fintype.sum_unique, transpose_apply,
      Matrix.of_apply] at h1 h2; linarith
  have hPStar_lvl : configLevel PStar = 3 := by
    dsimp only [PStar]; rw [configLevel_configOfActiveSet]; decide
  have hPStar_opt : IsGreedyMaxFSOptimal suboptMatA suboptRhsB Ch PStar :=
    ⟨hPStar_mem, fun P hP ↦ by
      have hCfg := (isHardAdmissible_iff.mp (mem_feasibleHardConfigFinset_iff.mp hP).1).1
      have hle4 := configLevel_le P
      have hne4 : configLevel P ≠ 4 := fun h4 ↦ hNoFull <| isConfigFeasible_one_iff.mp <| by
        have hFeas := (mem_feasibleHardConfigFinset_iff_isConfigFeasible.mp hP).2
        rwa [← (configLevel_eq_card_iff_eq_one hCfg).mp h4]
      omega⟩
  have hP₀_lvl : configLevel P₀.1 = 2 := by
    change configLevel (configOfActiveSet ({0, 2} : Finset (Fin 4))) = 2
    rw [configLevel_configOfActiveSet]; decide
  have hNbr_lt : ∀ j : Fin 4,
      flipConfig P₀.1 j ∈ feasibleHardConfigFinset suboptMatA suboptRhsB Ch →
        configLevel (flipConfig P₀.1 j) < 2 := by
    intro j hjMem
    obtain ⟨hAdm, u, hu⟩ := mem_feasibleHardConfigFinset_iff_isConfigFeasible.mp hjMem
    fin_cases j
    · have h0 := (isHardAdmissible_iff.mp hAdm).2 0 (by decide)
      change flipConfig (configOfActiveSet {0, 2}) 0 0 = 1 at h0; simp at h0; norm_num at h0
    · exfalso; have h1 := (isConfigPointFeasible_iff_mul_le.mp hu) 1
      have h2 := (isConfigPointFeasible_iff_mul_le.mp hu) 2
      change flipConfig (configOfActiveSet {0, 2}) 1 1 * (suboptMatAᵀ *ᵥ u) 1 ≤
        flipConfig (configOfActiveSet {0, 2}) 1 1 * suboptRhsB 1 at h1
      change flipConfig (configOfActiveSet {0, 2}) 1 2 * (suboptMatAᵀ *ᵥ u) 2 ≤
        flipConfig (configOfActiveSet {0, 2}) 1 2 * suboptRhsB 2 at h2
      simp [suboptMatA, suboptRhsB, mulVec, dotProduct] at h1 h2; linarith
    · change configLevel (flipConfig P₀.1 2) < 2
      have hdec := configLevel_flipConfig_of_eq_one (P := P₀.1) (j := 2) (by simp [P₀]); omega
    · exfalso; have h2 := (isConfigPointFeasible_iff_mul_le.mp hu) 2
      have h3 := (isConfigPointFeasible_iff_mul_le.mp hu) 3
      change flipConfig (configOfActiveSet {0, 2}) 3 2 * (suboptMatAᵀ *ᵥ u) 2 ≤
        flipConfig (configOfActiveSet {0, 2}) 3 2 * suboptRhsB 2 at h2
      change flipConfig (configOfActiveSet {0, 2}) 3 3 * (suboptMatAᵀ *ᵥ u) 3 ≤
        flipConfig (configOfActiveSet {0, 2}) 3 3 * suboptRhsB 3 at h3
      simp [suboptMatA, suboptRhsB, mulVec, dotProduct] at h2 h3; linarith
  refine ⟨Matrix.PosDef.one, suboptMatA, suboptRhsB, Ch, Cs, P₀, PStar, by decide, by decide,
    (feasibleHardConfigFinset_nonempty_iff suboptMatA suboptRhsB Ch).mp ⟨P₀.1, hP₀_mem⟩,
    hP₀_mem, hP₀_lvl, hP₀_min, hPStar_opt, hPStar_lvl, hPStar_min,
    exists_isHeuristicStepOptimal hP₀_mem, fun PNext hStep ↦ ?_⟩
  have hGe := hP₀_lvl ▸ configLevel_le_of_isHeuristicStepOptimal hP₀_mem hStep
  rcases mem_heuristicFeasiblePool_iff.mp hStep.1 with ⟨rfl | hNbr, hMem⟩
  · exact ⟨rfl, by omega⟩
  · obtain ⟨j, rfl⟩ := mem_neighborConfigFinset_iff.mp hNbr
    exact False.elim ((not_lt_of_ge hGe) (hNbr_lt j hMem))

end HeuristicSearch

/-! ### Pointwise Time-Varying Control Synthesis and 2D CBF-QP Benchmark Snapshot -/

section TimeVaryingAndCBFSnapshot

/-- **Pointwise-in-time maxFS configuration and control synthesis**: given time-varying QP data
`H : ℝ → Matrix (Fin m) (Fin m) ℝ`, `F : ℝ → Fin m → ℝ`, `A : ℝ → Matrix (Fin m) (Fin C) ℝ`, and
`B : ℝ → Fin C → ℝ` with `(H t).PosDef` and `(hardFeasibleSet (A t) (B t) Ch).Nonempty` for all
`t ≥ 0`, there exist at each `t ≥ 0` a maxFS-optimal configuration `PStar` certified by dual LP
boundedness and a unique control input `uStar` solving both `IsConfigMinimizer` and
`IsDroppedPrimalMinimizer`. -/
theorem exists_timeVarying_maxFS_control {m C : ℕ} (H : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (F : ℝ → Fin m → ℝ) (A : ℝ → Matrix (Fin m) (Fin C) ℝ) (B : ℝ → Fin C → ℝ)
    (Ch : Finset (Fin C)) (hH : ∀ t, 0 ≤ t → (H t).PosDef)
    (hHard : ∀ t, 0 ≤ t → (hardFeasibleSet (A t) (B t) Ch).Nonempty) :
    ∀ t, 0 ≤ t → ∃ PStar : Fin C → ℝ,
      IsGreedyMaxFSOptimal (A t) (B t) Ch PStar ∧
      BddAbove (dualLpObj (B t) '' configNullCone (A t) PStar) ∧
      (∀ S : Finset (Fin C), Ch ⊆ S → (hardFeasibleSet (A t) (B t) S).Nonempty →
        S.card ≤ configLevel PStar) ∧
      (∃! uStar : Fin m → ℝ, IsConfigMinimizer (H t) (F t) (A t) (B t) PStar uStar) ∧
      ∀ uStar : Fin m → ℝ, IsConfigMinimizer (H t) (F t) (A t) (B t) PStar uStar ↔
        IsDroppedPrimalMinimizer (H t) (F t) (A t) (B t)
          (Finset.univ \ activeSetOfConfig PStar) uStar := by
  intro t ht
  obtain ⟨PStar, hOpt⟩ := exists_isGreedyMaxFSOptimal (hHard t ht)
  obtain ⟨_, hExU, hIff⟩ := same_droppedMinimizer_of_isGreedyMaxFSOptimal (hH t ht) (F t) hOpt
  exact ⟨PStar, hOpt, (mem_feasibleHardConfigFinset_iff.mp hOpt.1).2,
    fun _ hChS hS ↦ card_le_configLevel_of_isGreedyMaxFSOptimal hOpt hChS hS, hExU, hIff⟩

/-- Coupled positive-definite cost matrix `[[2, 1], [1, 2]]` for the 2D (`m = 2, C = 9`) CBF-QP
snapshot. -/
def cbfSnapshotH : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
lemma cbfSnapshotH_def : cbfSnapshotH = Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1 := rfl
@[simp, grind =] lemma cbfSnapshotH_apply (i j : Fin 2) :
    cbfSnapshotH i j = if i = j then 2 else 1 := rfl
/-- Linear cost vector `![-12, -12]` for the 2D (`m = 2, C = 9`) CBF-QP snapshot. -/
def cbfSnapshotF : Fin 2 → ℝ := ![-12, -12]
lemma cbfSnapshotF_def : cbfSnapshotF = ![-12, -12] := rfl

/-- Constraint normal matrix `A : Matrix (Fin 2) (Fin 9) ℝ` for the 2D (`m = 2, C = 9`) CBF-QP
snapshot: columns `0..3` encode `-1 ≤ u₀ ≤ 1, -1 ≤ u₁ ≤ 1`, columns `4, 5, 8` encode the three
compatible soft CBF/CLF half-spaces `u₀ + u₁ ≤ 1`, `u₀ ≤ 1/2`, `u₁ ≤ 1/2`, and columns `6, 7`
encode the two incompatible soft half-spaces `u₀ ≤ -2`, `u₁ ≤ -2`. -/
def cbfSnapshotA : Matrix (Fin 2) (Fin 9) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 0 => 0 | 0, 1 => -1 | 1, 1 => 0 | 0, 2 => 0 | 1, 2 => 1
    | 0, 3 => 0 | 1, 3 => -1 | 0, 4 => 1 | 1, 4 => 1 | 0, 5 => 1 | 1, 5 => 0
    | 0, 6 => 1 | 1, 6 => 0 | 0, 7 => 0 | 1, 7 => 1 | 0, 8 => 0 | 1, 8 => 1
lemma cbfSnapshotA_def : cbfSnapshotA = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 0 => 0 | 0, 1 => -1 | 1, 1 => 0 | 0, 2 => 0 | 1, 2 => 1
    | 0, 3 => 0 | 1, 3 => -1 | 0, 4 => 1 | 1, 4 => 1 | 0, 5 => 1 | 1, 5 => 0
    | 0, 6 => 1 | 1, 6 => 0 | 0, 7 => 0 | 1, 7 => 1 | 0, 8 => 0 | 1, 8 => 1 := rfl
/-- Constraint right-hand side vector `B : Fin 9 → ℝ` for the 2D (`m = 2, C = 9`) CBF-QP snapshot.
-/
noncomputable def cbfSnapshotB : Fin 9 → ℝ
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 / 2 | 6 => -2 | 7 => -2 | 8 => 1 / 2
/-- Hard-constraint index finset `{0, 1, 2, 3}` (2D input bounds) of the CBF-QP snapshot. -/
def cbfSnapshotCh : Finset (Fin 9) := {0, 1, 2, 3}
lemma cbfSnapshotCh_def : cbfSnapshotCh = {0, 1, 2, 3} := rfl
/-- Soft-constraint index finset `{4, 5, 6, 7, 8}` (5 CBF/CLF constraints) of the CBF-QP snapshot.
-/
def cbfSnapshotCs : Finset (Fin 9) := {4, 5, 6, 7, 8}
lemma cbfSnapshotCs_def : cbfSnapshotCs = {4, 5, 6, 7, 8} := rfl
/-- Selected maximal-level configuration `configOfActiveSet {0, 1, 2, 3, 4, 5, 8}` (level `7`,
disregarding the incompatible soft constraints `6` and `7`, binary `11001` on `cbfSnapshotCs`). -/
noncomputable def cbfSnapshotPStar : Fin 9 → ℝ := configOfActiveSet {0, 1, 2, 3, 4, 5, 8}
lemma cbfSnapshotPStar_def : cbfSnapshotPStar = configOfActiveSet {0, 1, 2, 3, 4, 5, 8} := rfl
/-- Constrained optimal control input `![1 / 2, 1 / 2]` of the 2D CBF-QP snapshot. -/
noncomputable def cbfSnapshotUStar : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
lemma cbfSnapshotUStar_def : cbfSnapshotUStar = ![(1 / 2 : ℝ), 1 / 2] := rfl

/-- The coupled Hessian `cbfSnapshotH = [[2, 1], [1, 2]]` is symmetric positive definite. -/
theorem posDef_cbfSnapshotH : cbfSnapshotH.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h0.1; exact h0.2])
  have hquad : x ⬝ᵥ (cbfSnapshotH *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp only [mulVec, dotProduct, Fin.sum_univ_two, cbfSnapshotH_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, ↓reduceIte]; ring
  rw [star_trivial, hquad]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- `unconstrainedMin cbfSnapshotH cbfSnapshotF = ![2, 2]`, lying strictly outside `cbfSnapshotCh`.
-/
theorem unconstrainedMin_cbfSnapshot :
    unconstrainedMin cbfSnapshotH cbfSnapshotF = ![2, 2] ∧
      ![2, 2] ∉ hardFeasibleSet cbfSnapshotA cbfSnapshotB cbfSnapshotCh := by
  let uUnc : Fin 2 → ℝ := fun _ ↦ 2
  have huEq : uUnc = ![(2 : ℝ), 2] := by ext i; fin_cases i <;> rfl
  have hstat : (2 : ℝ) • (cbfSnapshotH *ᵥ uUnc) + cbfSnapshotF +
      (0 : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ 0 = 0 := by
    ext i
    simp only [mulVec_zero, add_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      mulVec, dotProduct, Fin.sum_univ_two, cbfSnapshotH_apply, cbfSnapshotF_def, uUnc]
    fin_cases i <;> norm_num
  have hu := (stationary_kkt_iff posDef_cbfSnapshotH cbfSnapshotF
    (0 : Matrix (Fin 2) (Fin 1) ℝ) uUnc 0).mp hstat
  rw [stationaryPrimal_zero_right, huEq] at hu; refine ⟨hu.symm, fun hmem ↦ ?_⟩
  have h0 := mem_hardFeasibleSet_iff.mp hmem 0 (by decide)
  simp only [cbfSnapshotA_def, cbfSnapshotB, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0; linarith

/-- Across `hardAdmissibleFinset cbfSnapshotCh`, `P` is feasible (equivalently, its dual LP is
bounded above) iff both soft constraints `6` and `7` are disregarded (`P 6 = -1 ∧ P 7 = -1`). -/
theorem mem_feasibleHardConfigFinset_cbfSnapshot_iff {P : Fin 9 → ℝ}
    (hAdm : P ∈ hardAdmissibleFinset cbfSnapshotCh) :
    P ∈ feasibleHardConfigFinset cbfSnapshotA cbfSnapshotB cbfSnapshotCh ↔
      P 6 = -1 ∧ P 7 = -1 := by
  have hAdm' := mem_hardAdmissibleFinset_iff.mp hAdm
  obtain ⟨hCfg, hCh⟩ := isHardAdmissible_iff.mp hAdm'
  rw [mem_feasibleHardConfigFinset_iff_isConfigFeasible]
  refine ⟨fun ⟨_, u, hu⟩ ↦ ?_, fun ⟨h6, h7⟩ ↦ ⟨hAdm', cbfSnapshotUStar, ?_⟩⟩
  · have hle := isConfigPointFeasible_iff_mul_le.mp hu
    refine ⟨(hCfg.eq_neg_one_iff_ne_one 6).mpr fun h6 ↦ ?_,
      (hCfg.eq_neg_one_iff_ne_one 7).mpr fun h7 ↦ ?_⟩
    · have hu1 := hle 1; have hu6 := hle 6; rw [hCh 1 (by decide)] at hu1; rw [h6] at hu6
      simp only [cbfSnapshotA_def, cbfSnapshotB, mulVec, dotProduct, Fin.sum_univ_two,
        transpose_apply, Matrix.of_apply] at hu1 hu6; linarith
    · have hu3 := hle 3; have hu7 := hle 7; rw [hCh 3 (by decide)] at hu3; rw [h7] at hu7
      simp only [cbfSnapshotA_def, cbfSnapshotB, mulVec, dotProduct, Fin.sum_univ_two,
        transpose_apply, Matrix.of_apply] at hu3 hu7; linarith
  · refine isConfigPointFeasible_iff_mul_le.mpr fun j ↦ ?_
    have hEval (k : Fin 9) : (cbfSnapshotAᵀ *ᵥ cbfSnapshotUStar) k =
        match k with
        | 0 => 1 / 2 | 1 => -(1 / 2) | 2 => 1 / 2 | 3 => -(1 / 2)
        | 4 => 1 | 5 => 1 / 2 | 6 => 1 / 2 | 7 => 1 / 2 | 8 => 1 / 2 := by
      fin_cases k <;>
        norm_num [cbfSnapshotA_def, cbfSnapshotUStar_def, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hEval j]; fin_cases j
    · change P 0 * (1 / 2) ≤ P 0 * 1; rw [hCh 0 (by decide)]; norm_num
    · change P 1 * -(1 / 2) ≤ P 1 * 1; rw [hCh 1 (by decide)]; norm_num
    · change P 2 * (1 / 2) ≤ P 2 * 1; rw [hCh 2 (by decide)]; norm_num
    · change P 3 * -(1 / 2) ≤ P 3 * 1; rw [hCh 3 (by decide)]; norm_num
    · exact le_rfl
    · exact le_rfl
    · change P 6 * (1 / 2) ≤ P 6 * (-2); rw [h6]; norm_num
    · change P 7 * (1 / 2) ≤ P 7 * (-2); rw [h7]; norm_num
    · exact le_rfl

/-- Out of the `32` hard-admissible configurations of the 2D CBF-QP snapshot, `8` are feasible. -/
theorem card_feasibleHardConfigFinset_cbfSnapshot :
    (feasibleHardConfigFinset cbfSnapshotA cbfSnapshotB cbfSnapshotCh).card = 8 := by
  have hSub : (feasibleHardConfigFinset cbfSnapshotA cbfSnapshotB cbfSnapshotCh).card =
      (({4, 5, 8} : Finset (Fin 9)).powerset).card := by
    refine Finset.card_bij (fun P _ ↦ activeSetOfConfig P \ cbfSnapshotCh) ?_ ?_ ?_
    · intro P hP
      have hAdm := feasibleHardConfigFinset_subset_hardAdmissibleFinset _ _ _ hP
      obtain ⟨h6, h7⟩ := (mem_feasibleHardConfigFinset_cbfSnapshot_iff hAdm).mp hP
      refine Finset.mem_powerset.mpr fun j hj ↦ ?_
      obtain ⟨hjAct, hjNotCh⟩ := Finset.mem_sdiff.mp hj
      have hj1 : P j = 1 := mem_activeSetOfConfig_iff.mp hjAct
      fin_cases j <;> first | exact False.elim (hjNotCh (by decide)) | decide |
        (change P 6 = 1 at hj1; linarith) | (change P 7 = 1 at hj1; linarith)
    · intro P₁ hP₁ P₂ hP₂ hEq
      obtain ⟨hAdm₁, _⟩ := mem_feasibleHardConfigFinset_iff.mp hP₁
      obtain ⟨hAdm₂, _⟩ := mem_feasibleHardConfigFinset_iff.mp hP₂
      have hSub₁ : cbfSnapshotCh ⊆ activeSetOfConfig P₁ :=
        fun j hj ↦ mem_activeSetOfConfig_iff.mpr ((isHardAdmissible_iff.mp hAdm₁).2 j hj)
      have hSub₂ : cbfSnapshotCh ⊆ activeSetOfConfig P₂ :=
        fun j hj ↦ mem_activeSetOfConfig_iff.mpr ((isHardAdmissible_iff.mp hAdm₂).2 j hj)
      have hAct : activeSetOfConfig P₁ = activeSetOfConfig P₂ := by
        rw [← Finset.union_sdiff_of_subset hSub₁, hEq, Finset.union_sdiff_of_subset hSub₂]
      rw [← configOfActiveSet_activeSetOfConfig (isHardAdmissible_iff.mp hAdm₁).1, hAct,
        configOfActiveSet_activeSetOfConfig (isHardAdmissible_iff.mp hAdm₂).1]
    · intro T hT
      have hTsub : T ⊆ {4, 5, 8} := Finset.mem_powerset.mp hT
      have hDisj : Disjoint T cbfSnapshotCh := Finset.disjoint_left.mpr fun j hjT hjCh ↦ by
        have hj458 := hTsub hjT; fin_cases j <;> simp [cbfSnapshotCh_def] at hj458 hjCh
      let P := configOfActiveSet (cbfSnapshotCh ∪ T)
      have hAdmP : P ∈ hardAdmissibleFinset cbfSnapshotCh := mem_hardAdmissibleFinset_iff.mpr
        (isHardAdmissible_configOfActiveSet_iff.mpr Finset.subset_union_left)
      have hNot67 (k : Fin 9) (hkCh : k ∉ cbfSnapshotCh) (hk458 : k ∉ ({4, 5, 8} : Finset _)) :
          k ∉ cbfSnapshotCh ∪ T := fun hk ↦
        (Finset.mem_union.mp hk).elim hkCh fun hkT ↦ hk458 (hTsub hkT)
      refine ⟨P, (mem_feasibleHardConfigFinset_cbfSnapshot_iff hAdmP).mpr
        ⟨configOfActiveSet_apply_of_notMem (hNot67 6 (by decide) (by decide)),
          configOfActiveSet_apply_of_notMem (hNot67 7 (by decide) (by decide))⟩, ?_⟩
      dsimp only [P]
      rw [activeSetOfConfig_configOfActiveSet, Finset.union_comm,
        Finset.union_sdiff_cancel_right hDisj]
  rw [hSub, Finset.card_powerset]; decide

/-- **Complete 2D (`m = 2, C = 9`) CBF-QP snapshot and joint non-vacuity benchmark**:
1. `cbfSnapshotH` is coupled and positive definite, `cbfSnapshotCh` (`card = 4`) and `cbfSnapshotCs`
   (`card = 5`) partition `Fin 9`, `hardFeasibleSet` on `cbfSnapshotCh` is nonempty, while the full
   9-constraint QP is infeasible (`¬ (primalFeasibleSet ...).Nonempty` and unbounded dual LP on
   `nullCone cbfSnapshotA`);
2. Every hard-admissible configuration `P` keeping soft constraint `6` or `7` active (`P 6 = 1 ∨
   P 7 = 1`) is infeasible (`¬ IsConfigFeasible` and `¬ BddAbove` on `configNullCone`);
3. `cbfSnapshotPStar = configOfActiveSet {0, 1, 2, 3, 4, 5, 8}` (`configLevel = 7`, binary `11001`
   on the 5 soft constraints) is the **unique** greedy maxFS-optimal configuration, satisfies
   `BddAbove` on `configNullCone`, and `cbfSnapshotUStar = ![1/2, 1/2]` (`≠ unconstrainedMin` and
   `≠ ![1, 1]`) is the **unique** solution to both `IsConfigMinimizer` at `cbfSnapshotPStar` and
   `IsDroppedPrimalMinimizer` with `{6, 7}` dropped. -/
theorem cbfQpSnapshot_fin2_fin9 :
    (cbfSnapshotH.PosDef ∧ cbfSnapshotH 0 1 ≠ 0 ∧
      Disjoint cbfSnapshotCh cbfSnapshotCs ∧ cbfSnapshotCh ∪ cbfSnapshotCs = Finset.univ ∧
      cbfSnapshotCh.card = 4 ∧ cbfSnapshotCs.card = 5 ∧
      (hardFeasibleSet cbfSnapshotA cbfSnapshotB cbfSnapshotCh).Nonempty ∧
      ¬ (primalFeasibleSet cbfSnapshotA cbfSnapshotB).Nonempty ∧
      ¬ BddAbove (dualLpObj cbfSnapshotB '' nullCone cbfSnapshotA)) ∧
    (∀ P ∈ hardAdmissibleFinset cbfSnapshotCh, (P 6 = 1 ∨ P 7 = 1) →
      ¬ IsConfigFeasible cbfSnapshotA cbfSnapshotB P ∧
        ¬ BddAbove (dualLpObj cbfSnapshotB '' configNullCone cbfSnapshotA P)) ∧
    (configLevel cbfSnapshotPStar = 7 ∧
      BddAbove (dualLpObj cbfSnapshotB '' configNullCone cbfSnapshotA cbfSnapshotPStar) ∧
      (∀ P, IsGreedyMaxFSOptimal cbfSnapshotA cbfSnapshotB cbfSnapshotCh P ↔
        P = cbfSnapshotPStar) ∧
      cbfSnapshotUStar ≠ unconstrainedMin cbfSnapshotH cbfSnapshotF ∧
      cbfSnapshotUStar ≠ ![(1 : ℝ), 1] ∧
      (∀ u, IsConfigMinimizer cbfSnapshotH cbfSnapshotF cbfSnapshotA cbfSnapshotB
        cbfSnapshotPStar u ↔ u = cbfSnapshotUStar) ∧
      (∀ u, IsDroppedPrimalMinimizer cbfSnapshotH cbfSnapshotF cbfSnapshotA cbfSnapshotB
        {6, 7} u ↔ u = cbfSnapshotUStar)) := by
  have hPStar_adm : cbfSnapshotPStar ∈ hardAdmissibleFinset cbfSnapshotCh :=
    mem_hardAdmissibleFinset_iff.mpr (isHardAdmissible_configOfActiveSet_iff.mpr (by decide))
  have hPStar_mem :
      cbfSnapshotPStar ∈ feasibleHardConfigFinset cbfSnapshotA cbfSnapshotB cbfSnapshotCh :=
    (mem_feasibleHardConfigFinset_cbfSnapshot_iff hPStar_adm).mpr
      ⟨by simp [cbfSnapshotPStar_def], by simp [cbfSnapshotPStar_def]⟩
  have hPStar_lvl : configLevel cbfSnapshotPStar = 7 := by
    rw [cbfSnapshotPStar_def, configLevel_configOfActiveSet]; decide
  have hActSub : ∀ P ∈ feasibleHardConfigFinset cbfSnapshotA cbfSnapshotB cbfSnapshotCh,
      activeSetOfConfig P ⊆ {0, 1, 2, 3, 4, 5, 8} := by
    intro P hP j hj
    have hAdm := feasibleHardConfigFinset_subset_hardAdmissibleFinset _ _ _ hP
    obtain ⟨h6, h7⟩ := (mem_feasibleHardConfigFinset_cbfSnapshot_iff hAdm).mp hP
    have hj1 : P j = 1 := mem_activeSetOfConfig_iff.mp hj
    fin_cases j <;>
      first | decide | (change P 6 = 1 at hj1; linarith) | (change P 7 = 1 at hj1; linarith)
  have hPStar_opt : IsGreedyMaxFSOptimal cbfSnapshotA cbfSnapshotB cbfSnapshotCh cbfSnapshotPStar :=
    ⟨hPStar_mem, fun P hP ↦ by
      rw [configLevel_eq_card_activeSetOfConfig, hPStar_lvl]
      exact (Finset.card_le_card (hActSub P hP)).trans_eq (by decide)⟩
  have hPStar_unique : ∀ P,
      IsGreedyMaxFSOptimal cbfSnapshotA cbfSnapshotB cbfSnapshotCh P ↔ P = cbfSnapshotPStar := by
    intro P; refine ⟨fun hOpt ↦ ?_, fun hEq ↦ hEq ▸ hPStar_opt⟩
    have hCfg := (isHardAdmissible_iff.mp (mem_feasibleHardConfigFinset_iff.mp hOpt.1).1).1
    have hCardGe : ({0, 1, 2, 3, 4, 5, 8} : Finset (Fin 9)).card ≤ (activeSetOfConfig P).card := by
      have h7 : 7 ≤ configLevel P := hPStar_lvl ▸ hOpt.2 cbfSnapshotPStar hPStar_mem
      rw [configLevel_eq_card_activeSetOfConfig] at h7
      exact (by decide : ({0, 1, 2, 3, 4, 5, 8} : Finset (Fin 9)).card = 7).trans_le h7
    rw [← configOfActiveSet_activeSetOfConfig hCfg,
      Finset.eq_of_subset_of_card_le (hActSub P hOpt.1) hCardGe, ← cbfSnapshotPStar_def]
  have hInfeas_67 : ∀ P ∈ hardAdmissibleFinset cbfSnapshotCh, (P 6 = 1 ∨ P 7 = 1) →
      ¬ IsConfigFeasible cbfSnapshotA cbfSnapshotB P ∧
        ¬ BddAbove (dualLpObj cbfSnapshotB '' configNullCone cbfSnapshotA P) := by
    intro P hAdm h67
    have hNotMem : P ∉ feasibleHardConfigFinset cbfSnapshotA cbfSnapshotB cbfSnapshotCh := by
      rw [mem_feasibleHardConfigFinset_cbfSnapshot_iff hAdm]
      rintro ⟨h6, h7⟩; rcases h67 with h6' | h7' <;> linarith
    exact ⟨fun hFeas ↦ hNotMem (mem_feasibleHardConfigFinset_iff_isConfigFeasible.mpr
        ⟨mem_hardAdmissibleFinset_iff.mp hAdm, hFeas⟩),
      fun hBdd ↦ hNotMem (mem_feasibleHardConfigFinset_iff.mpr
        ⟨mem_hardAdmissibleFinset_iff.mp hAdm, hBdd⟩)⟩
  have hNoPrimal : ¬ (primalFeasibleSet cbfSnapshotA cbfSnapshotB).Nonempty := fun hPrimal ↦ by
    have hOne := (primalFeasibleSet_nonempty_iff_isGreedyMaxFSOptimal_one
      cbfSnapshotA cbfSnapshotB cbfSnapshotCh).mp hPrimal
    have h6 := congr_fun ((hPStar_unique (fun _ ↦ 1)).mp hOne) 6
    simp [cbfSnapshotPStar_def] at h6; norm_num at h6
  have hNoDualLp : ¬ BddAbove (dualLpObj cbfSnapshotB '' nullCone cbfSnapshotA) :=
    mt (primalFeasible_iff_bddAbove_dualLp cbfSnapshotA cbfSnapshotB).mpr hNoPrimal
  have hDrop_uStar : IsDroppedPrimalMinimizer cbfSnapshotH cbfSnapshotF cbfSnapshotA
      cbfSnapshotB {6, 7} cbfSnapshotUStar := by
    rw [isDroppedPrimalMinimizer_iff]
    refine ⟨mem_hardFeasibleSet_iff.mpr fun j hj ↦ ?_, fun u hu ↦ ?_⟩
    · fin_cases j <;> first
        | exact False.elim ((Finset.mem_sdiff.mp hj).2 (by decide))
        | norm_num [cbfSnapshotA_def, cbfSnapshotB, cbfSnapshotUStar_def, mulVec, dotProduct,
            Fin.sum_univ_two]
    · have hu5 : u 0 ≤ 1 / 2 := by
        simpa [cbfSnapshotA_def, cbfSnapshotB, mulVec, dotProduct, Fin.sum_univ_two] using
          mem_hardFeasibleSet_iff.mp hu 5 (by decide)
      have hu8 : u 1 ≤ 1 / 2 := by
        simpa [cbfSnapshotA_def, cbfSnapshotB, mulVec, dotProduct, Fin.sum_univ_two] using
          mem_hardFeasibleSet_iff.mp hu 8 (by decide)
      have hCostStar : primalCost cbfSnapshotH cbfSnapshotF cbfSnapshotUStar = -(21 / 2 : ℝ) := by
        rw [primalCost_def]
        norm_num [cbfSnapshotF_def, cbfSnapshotUStar_def, mulVec, dotProduct, Fin.sum_univ_two]
      have hCostU : primalCost cbfSnapshotH cbfSnapshotF u =
          2 * u 0 ^ 2 + 2 * u 0 * u 1 + 2 * u 1 ^ 2 - 12 * u 0 - 12 * u 1 := by
        rw [primalCost_def]
        simp only [cbfSnapshotF_def, cbfSnapshotH_apply, mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring
      rw [hCostStar, hCostU]
      nlinarith [sq_nonneg (u 0 + u 1 - 1), sq_nonneg (u 0 - 1 / 2), sq_nonneg (u 1 - 1 / 2)]
  have hSdiffEq : Finset.univ \ activeSetOfConfig cbfSnapshotPStar = ({6, 7} : Finset (Fin 9)) := by
    rw [cbfSnapshotPStar_def, activeSetOfConfig_configOfActiveSet]; decide
  obtain ⟨_, _, hModIffDrop⟩ := same_droppedMinimizer_of_isGreedyMaxFSOptimal posDef_cbfSnapshotH
    cbfSnapshotF hPStar_opt
  have hMod_uStar : IsConfigMinimizer cbfSnapshotH cbfSnapshotF cbfSnapshotA cbfSnapshotB
      cbfSnapshotPStar cbfSnapshotUStar :=
    (hModIffDrop cbfSnapshotUStar).mpr (hSdiffEq.symm ▸ hDrop_uStar)
  refine ⟨⟨posDef_cbfSnapshotH, by norm_num [cbfSnapshotH_apply], by decide, by decide, by decide,
      by decide, (feasibleHardConfigFinset_nonempty_iff _ _ _).mp ⟨cbfSnapshotPStar, hPStar_mem⟩,
      hNoPrimal, hNoDualLp⟩,
    hInfeas_67,
    ⟨hPStar_lvl, (mem_feasibleHardConfigFinset_iff.mp hPStar_mem).2, hPStar_unique, ?_, ?_,
      fun u ↦ ⟨fun hu ↦ eq_of_isConfigMinimizer posDef_cbfSnapshotH hu hMod_uStar,
        fun hEq ↦ hEq ▸ hMod_uStar⟩,
      fun u ↦ ⟨fun hu ↦ eq_of_isDroppedPrimalMinimizer posDef_cbfSnapshotH hu hDrop_uStar,
        fun hEq ↦ hEq ▸ hDrop_uStar⟩⟩⟩
  · rw [unconstrainedMin_cbfSnapshot.1]; intro hEq
    have h0 := congr_fun hEq 0; norm_num [cbfSnapshotUStar_def] at h0
  · intro hEq; have h0 := congr_fun hEq 0; norm_num [cbfSnapshotUStar_def] at h0

end TimeVaryingAndCBFSnapshot

end Papers.arxiv_2502_12005
