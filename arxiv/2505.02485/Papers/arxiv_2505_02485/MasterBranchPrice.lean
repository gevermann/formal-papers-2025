module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kletzander, Tommaso Mannelli Mazzoli,
   Nysret Musliu, Pascal Van Hentenryck, "Integrating Column Generation and Large Neighborhood
   Search for Bus Driver Scheduling with Complex Break Constraints", arXiv:2505.02485v1,
   https://arxiv.org/abs/2505.02485v1, DOI: https://doi.org/10.1613/jair.1.19027. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2505_02485.Problem

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Set-Partitioning Master Problem, Branching, and Lagrangian Lower Bound

This module formalizes the Branch-and-Price master problem, primal-dual column generation optimality
conditions, consecutive-arc branching rule, and root-node Lagrangian lower bound for the Bus Driver
Scheduling Problem (BDSP) in `arXiv:2505.02485v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_02485.coverInd`, `allFeasibleShifts`, `IsFeasibleColumnPool`:
  Shift-leg coverage indicator, complete finite pool of feasible shifts, and restricted pools.
* `Papers.arxiv_2505_02485.masterObj`, `SatisfiesMasterCover`, `IsMasterIPFeasible`,
  `IsMasterLPFeasible`: Set-partitioning integer master problem and relaxed master problem (RMP),
  with automatic upper-bound redundancy (`isMasterLPFeasible_iff_nonneg_of_isFeasibleColumnPool`).
* `Papers.arxiv_2505_02485.solutionToMasterVec`, `masterVecToSolution`:
  Exact objective-preserving bijection between `Solution I` partitions supported on `cols` and
  integer-feasible master vectors, plus column-pool monotonicity and restricted IP upper bounds.
* `Papers.arxiv_2505_02485.shiftReducedCost`, `dualObj`, `IsRMPDualFeasible`,
  `masterObj_sub_dualObj_eq_sum_reducedCost`: Dual potentials, shift reduced costs, primal-dual
  decomposition identity, weak duality, complementary slackness, column generation global LP/IP
  optimality, and Branch-and-Price node pruning soundness.
* `Papers.arxiv_2505_02485.consecFlow`, `branchDistanceToHalf`, `IsLeftBranchShift`,
  `leftBranchCols`, `IsRightBranchShift`, `rightBranchCols`: Consecutive-leg fractional flow,
  closest-to-one-half branching score, exact disjoint partition of `Solution I`, fractional cut-off
  in both branches, and exact RCSPP arc-filtering characterizations.
* `Papers.arxiv_2505_02485.minShiftCost`, `lagrangianKappa`, `lagrangianKappaNat`,
  `lagrangianBound`, `lagrangianBound_le_objective_of_card_le`,
  `lagrangianBound_paper_le_objective`: Minimum shift cost, shift-count floor bound, general and
  unconditional Lagrangian lower bounds, and the 3-leg sharpness witness `lagrangianNuanceInstance`
  (`lagrangianKappa = 1 < 2 ≤ S.parts.card` while `1525 ≤ 1875 ≤ objective I S`).

## Source correspondence

* Section 4, Algorithm 1: lines 6–8 (`bp_node_pruning_sound`,
  `bp_node_pruning_dual_sound`), lines 9–16 (`cg_global_lp_optimality`, `cg_global_lower_bound`),
  lines 23–24 (`cg_integral_global_optimality`), line 26 (`restricted_ip_gives_upper_bound`).
* Section 4.1, Equations (2)–(4): `coverInd`, `allFeasibleShifts`, `masterObj`,
  `SatisfiesMasterCover`, `IsMasterIPFeasible`, `IsMasterLPFeasible`, `solutionToMasterVec`,
  `masterVecToSolution`.
* Section 4.2 (line 450): `shiftReducedCost`, `dualObj`, `IsRMPDualFeasible`,
  `masterObj_sub_dualObj_eq_sum_reducedCost`, `dualObj_le_masterObj`, `complementary_slackness_iff`.
* Section 4.3 (lines 698–701): `consecFlow`, `branchDistanceToHalf`, `IsLeftBranchShift`,
  `leftBranchCols`, `IsRightBranchShift`, `rightBranchCols`, `forall_isLeftBranchShift_iff`,
  `forall_isRightBranchShift_iff`, `solution_left_or_right_branch_exclusive`,
  `fractional_consecFlow_cutoff`, `isLeftBranchShift_iff_arc_filter`,
  `isRightBranchShift_iff_arc_filter`.
* Section 4.4 (lines 702–706): `minShiftCost`, `lagrangianKappa`, `lagrangianKappaNat`,
  `lagrangianBound`, `exists_zero_reducedCost_of_rmp_opt`,
  `lagrangianBound_le_objective_of_card_le`, `lagrangianBound_paper_le_objective`,
  `lagrangianBound_rmp_le_objective`, `lagrangianNuanceInstance`,
  `lagrangianNuance_kappa_lt_card_and_bound_valid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_02485

/-! ### 1. Set-Partitioning Master Problem and Relaxed Master Problem -/

/-- Binary coverage indicator (`1` if leg `l` belongs to shift `s`, and `0` otherwise). -/
noncomputable def coverInd {I : BDSPInstance} (s : Finset I.legs) (l : I.legs) : ℝ :=
  if l ∈ s then 1 else 0

theorem coverInd_def {I : BDSPInstance} (s : Finset I.legs) (l : I.legs) :
    coverInd s l = if l ∈ s then 1 else 0 := rfl
@[simp, grind =] theorem coverInd_of_mem {I : BDSPInstance} {s : Finset I.legs} {l : I.legs}
    (h : l ∈ s) : coverInd s l = 1 := by simp [coverInd, h]
@[simp, grind =] theorem coverInd_of_notMem {I : BDSPInstance} {s : Finset I.legs} {l : I.legs}
    (h : l ∉ s) : coverInd s l = 0 := by simp [coverInd, h]
theorem coverInd_nonneg {I : BDSPInstance} (s : Finset I.legs) (l : I.legs) :
    0 ≤ coverInd s l := by rw [coverInd_def]; split_ifs <;> norm_num
theorem coverInd_le_one {I : BDSPInstance} (s : Finset I.legs) (l : I.legs) :
    coverInd s l ≤ 1 := by rw [coverInd_def]; split_ifs <;> norm_num

theorem sum_coverInd_mul (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) (l : I.legs) :
    (∑ s ∈ cols, coverInd s l * x s) = ∑ s ∈ cols with l ∈ s, x s := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ => by rcases Classical.em (l ∈ s) with hl | hl <;> simp [hl]

/-- Finite set of all feasible driver shifts `s ⊆ I.legs` satisfying `IsFeasibleShift I s`. -/
noncomputable def allFeasibleShifts (I : BDSPInstance) : Finset (Finset I.legs) :=
  by classical exact (Finset.univ : Finset I.legs).powerset.filter (IsFeasibleShift I)

theorem allFeasibleShifts_def (I : BDSPInstance) :
    allFeasibleShifts I =
      by classical exact (Finset.univ : Finset I.legs).powerset.filter (IsFeasibleShift I) := rfl
@[simp, grind =] theorem mem_allFeasibleShifts_iff {I : BDSPInstance} {s : Finset I.legs} :
    s ∈ allFeasibleShifts I ↔ IsFeasibleShift I s := by
  classical
  simp only [allFeasibleShifts, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and]
theorem empty_notMem_allFeasibleShifts (I : BDSPInstance) : ∅ ∉ allFeasibleShifts I := by
  rw [mem_allFeasibleShifts_iff, isFeasibleShift_def]
  exact fun ⟨hne, _⟩ => Finset.not_nonempty_empty hne

/-- A restricted column pool `cols` is feasible if every shift in `cols` belongs to
`allFeasibleShifts I`. -/
def IsFeasibleColumnPool (I : BDSPInstance) (cols : Finset (Finset I.legs)) : Prop :=
  cols ⊆ allFeasibleShifts I

theorem isFeasibleColumnPool_def (I : BDSPInstance) (cols : Finset (Finset I.legs)) :
    IsFeasibleColumnPool I cols ↔ cols ⊆ allFeasibleShifts I := Iff.rfl
@[simp, grind =] theorem isFeasibleColumnPool_iff {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} :
    IsFeasibleColumnPool I cols ↔ ∀ s ∈ cols, IsFeasibleShift I s := by
  rw [isFeasibleColumnPool_def, Finset.subset_iff]
  exact forall₂_congr fun _ _ => mem_allFeasibleShifts_iff
theorem isFeasibleColumnPool_allFeasibleShifts (I : BDSPInstance) :
    IsFeasibleColumnPool I (allFeasibleShifts I) := Finset.Subset.refl _
theorem isFeasibleColumnPool_empty (I : BDSPInstance) : IsFeasibleColumnPool I ∅ :=
  Finset.empty_subset _
theorem IsFeasibleColumnPool.subset {I : BDSPInstance} {cols₁ cols₂ : Finset (Finset I.legs)}
    (hsub : cols₁ ⊆ cols₂) (hpool : IsFeasibleColumnPool I cols₂) :
    IsFeasibleColumnPool I cols₁ := hsub.trans hpool
theorem IsFeasibleColumnPool.nonempty_of_mem {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} (hpool : IsFeasibleColumnPool I cols)
    {s : Finset I.legs} (hs : s ∈ cols) : s.Nonempty :=
  ((isFeasibleShift_def I s).mp (isFeasibleColumnPool_iff.mp hpool s hs)).1
theorem IsFeasibleColumnPool.empty_notMem {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} (hpool : IsFeasibleColumnPool I cols) : ∅ ∉ cols :=
  fun h => empty_notMem_allFeasibleShifts I (hpool h)

/-- Set-partitioning master objective `∑ s ∈ cols, shiftCost I s * x s` over a column pool
`cols`. -/
noncomputable def masterObj (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) : ℝ := ∑ s ∈ cols, shiftCost I s * x s

theorem masterObj_def (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) : masterObj I cols x = ∑ s ∈ cols, shiftCost I s * x s := rfl
@[simp] theorem masterObj_empty (I : BDSPInstance) (x : Finset I.legs → ℝ) :
    masterObj I ∅ x = 0 := by simp [masterObj]
@[simp] theorem masterObj_zero (I : BDSPInstance) (cols : Finset (Finset I.legs)) :
    masterObj I cols 0 = 0 := by simp [masterObj]

/-- Set-partitioning leg coverage constraint requiring every bus leg `l : I.legs` to be covered
with total weight `1` across `cols`. -/
def SatisfiesMasterCover (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) : Prop := ∀ l : I.legs, ∑ s ∈ cols, coverInd s l * x s = 1

theorem satisfiesMasterCover_def (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) :
    SatisfiesMasterCover I cols x ↔ ∀ l : I.legs, ∑ s ∈ cols, coverInd s l * x s = 1 := Iff.rfl

/-- Integer master problem feasibility on a column pool `cols`: exact leg coverage, binary
selection `x s ∈ {0, 1}` on `cols`, and `x s = 0` outside `cols`. -/
def IsMasterIPFeasible (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) : Prop :=
  SatisfiesMasterCover I cols x ∧ (∀ s ∈ cols, x s = 0 ∨ x s = 1) ∧ (∀ s ∉ cols, x s = 0)

theorem isMasterIPFeasible_def (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) :
    IsMasterIPFeasible I cols x ↔ SatisfiesMasterCover I cols x ∧
      (∀ s ∈ cols, x s = 0 ∨ x s = 1) ∧ (∀ s ∉ cols, x s = 0) := Iff.rfl

/-- Relaxed master problem (RMP) LP feasibility on a column pool `cols`: exact leg coverage,
`0 ≤ x s ≤ 1` on `cols`, and `x s = 0` outside `cols`. -/
def IsMasterLPFeasible (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) : Prop :=
  SatisfiesMasterCover I cols x ∧ (∀ s ∈ cols, 0 ≤ x s ∧ x s ≤ 1) ∧ (∀ s ∉ cols, x s = 0)

theorem isMasterLPFeasible_def (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) :
    IsMasterLPFeasible I cols x ↔ SatisfiesMasterCover I cols x ∧
      (∀ s ∈ cols, 0 ≤ x s ∧ x s ≤ 1) ∧ (∀ s ∉ cols, x s = 0) := Iff.rfl

/-- For any nonempty shift `s ∈ cols`, nonnegativity on `cols` together with `SatisfiesMasterCover`
automatically forces `x s ≤ 1`. -/
theorem le_one_of_satisfiesMasterCover_of_nonneg {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ}
    (hcov : SatisfiesMasterCover I cols x) (hnn : ∀ t ∈ cols, 0 ≤ x t)
    {s : Finset I.legs} (hs : s ∈ cols) (hne : s.Nonempty) : x s ≤ 1 := by
  obtain ⟨l, hl⟩ := hne
  have hle := Finset.single_le_sum (fun t ht => mul_nonneg (coverInd_nonneg t l) (hnn t ht)) hs
  rwa [coverInd_of_mem hl, one_mul, hcov l] at hle

/-- On any feasible column pool `cols`, the upper bound `x s ≤ 1` in `IsMasterLPFeasible` is
redundant with `SatisfiesMasterCover` and `0 ≤ x s`. -/
theorem isMasterLPFeasible_iff_nonneg_of_isFeasibleColumnPool {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} (hpool : IsFeasibleColumnPool I cols)
    (x : Finset I.legs → ℝ) :
    IsMasterLPFeasible I cols x ↔
      SatisfiesMasterCover I cols x ∧ (∀ s ∈ cols, 0 ≤ x s) ∧ (∀ s ∉ cols, x s = 0) := by
  rw [isMasterLPFeasible_def]
  refine ⟨fun ⟨hcov, hbnd, hout⟩ => ⟨hcov, fun s hs => (hbnd s hs).1, hout⟩,
    fun ⟨hcov, hnn, hout⟩ => ⟨hcov, fun s hs => ⟨hnn s hs,
      le_one_of_satisfiesMasterCover_of_nonneg hcov hnn hs (hpool.nonempty_of_mem hs)⟩, hout⟩⟩

/-- Every integer-feasible master vector is LP-feasible for the relaxed master problem. -/
theorem IsMasterIPFeasible.isMasterLPFeasible {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ}
    (hx : IsMasterIPFeasible I cols x) : IsMasterLPFeasible I cols x := by
  refine ⟨hx.1, fun s hs => ?_, hx.2.2⟩
  rcases hx.2.1 s hs with h | h <;> simp [h]

/-- Characteristic `{0, 1}` selection vector associated with a partition solution `S : Solution I`.
-/
noncomputable def solutionToMasterVec (I : BDSPInstance) (S : Solution I)
    (s : Finset I.legs) : ℝ := if s ∈ S.parts then 1 else 0

theorem solutionToMasterVec_def (I : BDSPInstance) (S : Solution I) (s : Finset I.legs) :
    solutionToMasterVec I S s = if s ∈ S.parts then 1 else 0 := rfl
@[simp, grind =] theorem solutionToMasterVec_of_mem {I : BDSPInstance} {S : Solution I}
    {s : Finset I.legs} (h : s ∈ S.parts) : solutionToMasterVec I S s = 1 := by
  simp [solutionToMasterVec, h]
@[simp, grind =] theorem solutionToMasterVec_of_notMem {I : BDSPInstance} {S : Solution I}
    {s : Finset I.legs} (h : s ∉ S.parts) : solutionToMasterVec I S s = 0 := by
  simp [solutionToMasterVec, h]
theorem isFeasibleSolution_iff_parts_subset_allFeasibleShifts (I : BDSPInstance) (S : Solution I) :
    IsFeasibleSolution I S ↔ S.parts ⊆ allFeasibleShifts I := by
  rw [isFeasibleSolution_def, Finset.subset_iff]
  exact forall₂_congr fun _ _ => mem_allFeasibleShifts_iff.symm

/-- For any solution `S : Solution I` with `S.parts ⊆ cols`, `solutionToMasterVec I S` satisfies
exact master coverage on `cols`. -/
theorem satisfiesMasterCover_solutionToMasterVec {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} (S : Solution I) (hsub : S.parts ⊆ cols) :
    SatisfiesMasterCover I cols (solutionToMasterVec I S) := by
  intro l
  obtain ⟨p, ⟨hp_parts, hlp⟩, hp_uniq⟩ := S.existsUnique_mem (Finset.mem_univ l)
  rw [Finset.sum_eq_single p]
  · rw [coverInd_of_mem hlp, solutionToMasterVec_of_mem hp_parts, mul_one]
  · intro s _ hne
    rcases Classical.em (s ∈ S.parts) with hs | hs
    · rw [coverInd_of_notMem (fun hls => hne (hp_uniq s ⟨hs, hls⟩)), zero_mul]
    · rw [solutionToMasterVec_of_notMem hs, mul_zero]
  · exact fun hp_not => absurd (hsub hp_parts) hp_not

/-- For any solution `S : Solution I` with `S.parts ⊆ cols`, `solutionToMasterVec I S` is
integer-feasible for the master problem on `cols`. -/
theorem isMasterIPFeasible_solutionToMasterVec {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} (S : Solution I) (hsub : S.parts ⊆ cols) :
    IsMasterIPFeasible I cols (solutionToMasterVec I S) := by
  refine ⟨satisfiesMasterCover_solutionToMasterVec S hsub, fun s _ => ?_,
    fun s hs => solutionToMasterVec_of_notMem fun hm => hs (hsub hm)⟩
  rcases Classical.em (s ∈ S.parts) with hmem | hmem
  · exact Or.inr (solutionToMasterVec_of_mem hmem)
  · exact Or.inl (solutionToMasterVec_of_notMem hmem)

/-- The master objective of `solutionToMasterVec I S` on `cols ⊇ S.parts` equals `objective I S`. -/
theorem masterObj_solutionToMasterVec {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} (S : Solution I) (hsub : S.parts ⊆ cols) :
    masterObj I cols (solutionToMasterVec I S) = objective I S := by
  rw [masterObj_def, objective_def, ← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun s hs => by rw [solutionToMasterVec_of_mem hs, mul_one]
  · intro s _ hs_not; rw [solutionToMasterVec_of_notMem hs_not, mul_zero]

/-- Active column support `{s ∈ cols | x s = 1}` of a master selection vector `x`. -/
noncomputable def masterActiveCols {I : BDSPInstance} (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) : Finset (Finset I.legs) := by classical exact {s ∈ cols | x s = 1}

theorem masterActiveCols_def {I : BDSPInstance} (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) :
    masterActiveCols cols x = by classical exact {s ∈ cols | x s = 1} := rfl
@[simp, grind =] theorem mem_masterActiveCols_iff {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ} {s : Finset I.legs} :
    s ∈ masterActiveCols cols x ↔ s ∈ cols ∧ x s = 1 := by classical simp [masterActiveCols]

/-- Under `IsMasterIPFeasible I cols x`, each leg `l : I.legs` belongs to a unique active column
in `masterActiveCols cols x`. -/
theorem existsUnique_mem_masterActiveCols {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ}
    (hx : IsMasterIPFeasible I cols x) (l : I.legs) :
    ∃! s, s ∈ masterActiveCols cols x ∧ l ∈ s := by
  let active := (masterActiveCols cols x).filter (l ∈ ·)
  have hsum : (∑ s ∈ cols, coverInd s l * x s) = (active.card : ℝ) := by
    rw [Finset.card_eq_sum_ones]; push_cast; rw [Finset.sum_filter]
    classical
    rw [masterActiveCols_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    rcases hx.2.1 s hs with h | h <;> rcases Classical.em (l ∈ s) with hl | hl <;> simp [hl, h]
  have hcard_real : (active.card : ℝ) = (1 : ℕ) := by simpa [hsum] using hx.1 l
  obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp (Nat.cast_inj.mp hcard_real)
  obtain ⟨hs₀_act, hl₀⟩ := Finset.mem_filter.mp (hs₀ ▸ Finset.mem_singleton_self s₀)
  refine ⟨s₀, ⟨hs₀_act, hl₀⟩, fun t ⟨ht_act, hlt⟩ => ?_⟩
  exact Finset.mem_singleton.mp (hs₀ ▸ Finset.mem_filter.mpr ⟨ht_act, hlt⟩)

/-- Reconstructs a `Solution I` partition of `I.legs` from `masterActiveCols cols x` for any
integer-feasible master vector `x` on a feasible column pool `cols`. -/
noncomputable def masterVecToSolution (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) (hpool : IsFeasibleColumnPool I cols)
    (hx : IsMasterIPFeasible I cols x) : Solution I :=
  Finpartition.ofExistsUnique (masterActiveCols cols x) (fun _ _ => Finset.subset_univ _)
    (fun l _ => existsUnique_mem_masterActiveCols hx l)
    (fun hemp => hpool.empty_notMem (mem_masterActiveCols_iff.mp hemp).1)

theorem masterVecToSolution_parts (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) (hpool : IsFeasibleColumnPool I cols)
    (hx : IsMasterIPFeasible I cols x) :
    (masterVecToSolution I cols x hpool hx).parts = masterActiveCols cols x :=
  Finpartition.ofExistsUnique_parts _ _ _ _
@[simp, grind =] theorem mem_masterVecToSolution_parts_iff {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ}
    (hpool : IsFeasibleColumnPool I cols) (hx : IsMasterIPFeasible I cols x)
    {s : Finset I.legs} :
    s ∈ (masterVecToSolution I cols x hpool hx).parts ↔ s ∈ cols ∧ x s = 1 := by
  rw [masterVecToSolution_parts, mem_masterActiveCols_iff]
theorem masterVecToSolution_parts_subset (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) (hpool : IsFeasibleColumnPool I cols)
    (hx : IsMasterIPFeasible I cols x) :
    (masterVecToSolution I cols x hpool hx).parts ⊆ cols :=
  fun _ hs => ((mem_masterVecToSolution_parts_iff hpool hx).mp hs).1

/-- Every integer-feasible master vector on a feasible column pool induces a feasible BDSP
solution. -/
theorem isFeasibleSolution_masterVecToSolution {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ}
    (hpool : IsFeasibleColumnPool I cols) (hx : IsMasterIPFeasible I cols x) :
    IsFeasibleSolution I (masterVecToSolution I cols x hpool hx) := by
  rw [isFeasibleSolution_iff_parts_subset_allFeasibleShifts]
  exact (masterVecToSolution_parts_subset I cols x hpool hx).trans hpool

/-- The BDSP objective of `masterVecToSolution` equals `masterObj I cols x`. -/
theorem objective_masterVecToSolution {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    {x : Finset I.legs → ℝ} (hpool : IsFeasibleColumnPool I cols)
    (hx : IsMasterIPFeasible I cols x) :
    objective I (masterVecToSolution I cols x hpool hx) = masterObj I cols x := by
  rw [objective_def, masterVecToSolution_parts]
  classical
  rw [masterActiveCols_def, masterObj_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  rcases hx.2.1 s hs with h | h <;> simp [h]

/-- Round-trip identity: mapping `masterVecToSolution` back via `solutionToMasterVec` recovers `x`.
-/
@[simp] theorem solutionToMasterVec_masterVecToSolution {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ}
    (hpool : IsFeasibleColumnPool I cols) (hx : IsMasterIPFeasible I cols x) :
    solutionToMasterVec I (masterVecToSolution I cols x hpool hx) = x := by
  funext s
  by_cases hs : s ∈ cols
  · rcases hx.2.1 s hs with h0 | h1
    · have hnot : s ∉ (masterVecToSolution I cols x hpool hx).parts := by
        rw [mem_masterVecToSolution_parts_iff, h0]; rintro ⟨_, h01⟩; norm_num at h01
      rw [solutionToMasterVec_of_notMem hnot, h0]
    · rw [solutionToMasterVec_of_mem ((mem_masterVecToSolution_parts_iff hpool hx).mpr ⟨hs, h1⟩),
        h1]
  · rw [solutionToMasterVec_of_notMem (fun hm =>
      hs (masterVecToSolution_parts_subset I cols x hpool hx hm)), hx.2.2 s hs]

/-- Round-trip identity: mapping `S` to `solutionToMasterVec I S` and back via
`masterVecToSolution` recovers `S`. -/
@[simp] theorem masterVecToSolution_solutionToMasterVec {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} (hpool : IsFeasibleColumnPool I cols)
    (S : Solution I) (hsub : S.parts ⊆ cols) :
    masterVecToSolution I cols (solutionToMasterVec I S) hpool
      (isMasterIPFeasible_solutionToMasterVec S hsub) = S := by
  ext s; rw [mem_masterVecToSolution_parts_iff]
  refine ⟨fun ⟨_, hx1⟩ => ?_, fun hs => ⟨hsub hs, solutionToMasterVec_of_mem hs⟩⟩
  by_contra hnot; rw [solutionToMasterVec_of_notMem hnot] at hx1; norm_num at hx1

/-- Extending a column pool `cols₁ ⊆ cols₂` preserves `SatisfiesMasterCover` for any vector that
vanishes outside `cols₁`. -/
theorem SatisfiesMasterCover.mono_of_zero_outside {I : BDSPInstance}
    {cols₁ cols₂ : Finset (Finset I.legs)} {x : Finset I.legs → ℝ}
    (hsub : cols₁ ⊆ cols₂) (hcov : SatisfiesMasterCover I cols₁ x)
    (hout : ∀ s ∉ cols₁, x s = 0) : SatisfiesMasterCover I cols₂ x := by
  intro l; rw [← Finset.sum_subset hsub]
  · exact hcov l
  · intro s _ hs_not; rw [hout s hs_not, mul_zero]

/-- Column-pool monotonicity for LP feasibility on `cols₁ ⊆ cols₂`. -/
theorem IsMasterLPFeasible.mono {I : BDSPInstance} {cols₁ cols₂ : Finset (Finset I.legs)}
    {x : Finset I.legs → ℝ} (hsub : cols₁ ⊆ cols₂) (hx : IsMasterLPFeasible I cols₁ x) :
    IsMasterLPFeasible I cols₂ x := by
  refine ⟨hx.1.mono_of_zero_outside hsub hx.2.2, fun s _ => ?_,
    fun s hs => hx.2.2 s fun h => hs (hsub h)⟩
  by_cases hs₁ : s ∈ cols₁
  · exact hx.2.1 s hs₁
  · rw [hx.2.2 s hs₁]; exact ⟨le_rfl, zero_le_one⟩

/-- Column-pool monotonicity for IP feasibility on `cols₁ ⊆ cols₂`. -/
theorem IsMasterIPFeasible.mono {I : BDSPInstance} {cols₁ cols₂ : Finset (Finset I.legs)}
    {x : Finset I.legs → ℝ} (hsub : cols₁ ⊆ cols₂) (hx : IsMasterIPFeasible I cols₁ x) :
    IsMasterIPFeasible I cols₂ x := by
  refine ⟨hx.1.mono_of_zero_outside hsub hx.2.2, fun s _ => ?_,
    fun s hs => hx.2.2 s fun h => hs (hsub h)⟩
  by_cases hs₁ : s ∈ cols₁
  · exact hx.2.1 s hs₁
  · exact Or.inl (hx.2.2 s hs₁)

/-- Extending `cols₁ ⊆ cols₂` leaves `masterObj` unchanged for vectors vanishing outside `cols₁`. -/
theorem masterObj_eq_of_subset_of_zero_outside {I : BDSPInstance}
    {cols₁ cols₂ : Finset (Finset I.legs)} {x : Finset I.legs → ℝ}
    (hsub : cols₁ ⊆ cols₂) (hout : ∀ s ∉ cols₁, x s = 0) :
    masterObj I cols₂ x = masterObj I cols₁ x := by
  rw [masterObj_def, masterObj_def, ← Finset.sum_subset hsub]
  intro s _ hs_not; rw [hout s hs_not, mul_zero]

/-- Solving the integer master problem on a restricted feasible column pool `cols` yields a valid
feasible BDSP solution providing a global upper bound on any globally optimal solution `S_opt`. -/
theorem restricted_ip_gives_upper_bound {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ}
    (hpool : IsFeasibleColumnPool I cols) (hx : IsMasterIPFeasible I cols x) {S_opt : Solution I}
    (hopt : ∀ S : Solution I, IsFeasibleSolution I S → objective I S_opt ≤ objective I S) :
    objective I S_opt ≤ masterObj I cols x := by
  rw [← objective_masterVecToSolution hpool hx]
  exact hopt _ (isFeasibleSolution_masterVecToSolution hpool hx)

/-! ### 2. Dual Potentials, Reduced Costs, and Column Generation Optimality -/

/-- Reduced cost of a shift `s` with respect to leg dual potentials `dual : I.legs → ℝ`. -/
noncomputable def shiftReducedCost (I : BDSPInstance) (dual : I.legs → ℝ)
    (s : Finset I.legs) : ℝ := shiftCost I s - ∑ l ∈ s, dual l

theorem shiftReducedCost_def (I : BDSPInstance) (dual : I.legs → ℝ) (s : Finset I.legs) :
    shiftReducedCost I dual s = shiftCost I s - ∑ l ∈ s, dual l := rfl
@[simp] theorem shiftReducedCost_zero_dual (I : BDSPInstance) (s : Finset I.legs) :
    shiftReducedCost I 0 s = shiftCost I s := by simp [shiftReducedCost]

/-- Dual objective `∑ l : I.legs, dual l` of the relaxed master problem. -/
noncomputable def dualObj (I : BDSPInstance) (dual : I.legs → ℝ) : ℝ := ∑ l : I.legs, dual l

theorem dualObj_def (I : BDSPInstance) (dual : I.legs → ℝ) :
    dualObj I dual = ∑ l : I.legs, dual l := rfl
@[simp] theorem dualObj_zero (I : BDSPInstance) : dualObj I 0 = 0 := by simp [dualObj]

/-- Dual feasibility for the relaxed master problem on `cols`: every shift in `cols` has
non-negative reduced cost (`dual l` is unconstrained in sign). -/
def IsRMPDualFeasible (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (dual : I.legs → ℝ) : Prop := ∀ s ∈ cols, 0 ≤ shiftReducedCost I dual s

theorem isRMPDualFeasible_def (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (dual : I.legs → ℝ) :
    IsRMPDualFeasible I cols dual ↔ ∀ s ∈ cols, 0 ≤ shiftReducedCost I dual s := Iff.rfl
theorem IsRMPDualFeasible.anti {I : BDSPInstance} {cols₁ cols₂ : Finset (Finset I.legs)}
    {dual : I.legs → ℝ} (hsub : cols₁ ⊆ cols₂) (hd : IsRMPDualFeasible I cols₂ dual) :
    IsRMPDualFeasible I cols₁ dual := fun s hs => hd s (hsub hs)

/-- Fundamental primal-dual decomposition identity: for any `cols`, any `x` satisfying
`SatisfiesMasterCover I cols x`, and any `dual`, `masterObj - dualObj` equals the x-weighted sum of
shift reduced costs across `cols`. -/
theorem masterObj_sub_dualObj_eq_sum_reducedCost {I : BDSPInstance}
    (cols : Finset (Finset I.legs)) {x : Finset I.legs → ℝ}
    (hcov : SatisfiesMasterCover I cols x) (dual : I.legs → ℝ) :
    masterObj I cols x - dualObj I dual = ∑ s ∈ cols, shiftReducedCost I dual s * x s := by
  have hshift_dual (s : Finset I.legs) :
      (∑ l ∈ s, dual l) = ∑ l : I.legs, dual l * coverInd s l := by
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · exact Finset.sum_congr rfl fun l hl => by rw [coverInd_of_mem hl, mul_one]
    · intro l _ hl; rw [coverInd_of_notMem hl, mul_zero]
  have hswap : (∑ s ∈ cols, (∑ l ∈ s, dual l) * x s) = dualObj I dual := by
    calc
      (∑ s ∈ cols, (∑ l ∈ s, dual l) * x s)
          = ∑ s ∈ cols, ∑ l : I.legs, dual l * (coverInd s l * x s) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hshift_dual s, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ l : I.legs, ∑ s ∈ cols, dual l * (coverInd s l * x s) := Finset.sum_comm
      _ = ∑ l : I.legs, dual l * (∑ s ∈ cols, coverInd s l * x s) :=
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ = dualObj I dual := by
            rw [dualObj_def]; exact Finset.sum_congr rfl fun l _ => by rw [hcov l, mul_one]
  rw [masterObj_def, ← hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [shiftReducedCost_def]; ring

/-- Weak LP duality for the relaxed master problem on `cols`. -/
theorem dualObj_le_masterObj {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    {x : Finset I.legs → ℝ} {dual : I.legs → ℝ}
    (hx : IsMasterLPFeasible I cols x) (hd : IsRMPDualFeasible I cols dual) :
    dualObj I dual ≤ masterObj I cols x := by
  have hdiff := masterObj_sub_dualObj_eq_sum_reducedCost cols hx.1 dual
  have hnn : 0 ≤ ∑ s ∈ cols, shiftReducedCost I dual s * x s :=
    Finset.sum_nonneg fun s hs => mul_nonneg (hd s hs) (hx.2.1 s hs).1
  linarith

/-- Complementary slackness characterization of primal-dual RMP optimality on `cols`. -/
theorem complementary_slackness_iff {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    {x : Finset I.legs → ℝ} {dual : I.legs → ℝ}
    (hx : IsMasterLPFeasible I cols x) (hd : IsRMPDualFeasible I cols dual) :
    masterObj I cols x = dualObj I dual ↔
      ∀ s ∈ cols, 0 < x s → shiftReducedCost I dual s = 0 := by
  have hdiff := masterObj_sub_dualObj_eq_sum_reducedCost cols hx.1 dual
  have hterm_nn : ∀ s ∈ cols, 0 ≤ shiftReducedCost I dual s * x s :=
    fun s hs => mul_nonneg (hd s hs) (hx.2.1 s hs).1
  refine ⟨fun heq s hs hpos => ?_, fun hcs => ?_⟩
  · have hsum0 : (∑ t ∈ cols, shiftReducedCost I dual t * x t) = 0 := by linarith
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 s hs)).resolve_right
      (ne_of_gt hpos)
  · have hsum0 : (∑ s ∈ cols, shiftReducedCost I dual s * x s) = 0 :=
      Finset.sum_eq_zero fun s hs => (eq_or_lt_of_le (hx.2.1 s hs).1).elim
        (fun hx0 => by rw [← hx0, mul_zero]) (fun hpos => by rw [hcs s hs hpos, zero_mul])
    linarith

/-- Column generation global LP optimality: `x` extends to a globally optimal LP-feasible solution
on `allFeasibleShifts I` when no shift in `allFeasibleShifts I` has negative reduced cost. -/
theorem cg_global_lp_optimality {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    {x : Finset I.legs → ℝ} {dual : I.legs → ℝ}
    (hpool : IsFeasibleColumnPool I cols) (hx : IsMasterLPFeasible I cols x)
    (hopt : masterObj I cols x = dualObj I dual)
    (hno_neg : ∀ s ∈ allFeasibleShifts I, 0 ≤ shiftReducedCost I dual s) :
    IsMasterLPFeasible I (allFeasibleShifts I) x ∧
      masterObj I (allFeasibleShifts I) x = masterObj I cols x ∧
      ∀ y : Finset I.legs → ℝ, IsMasterLPFeasible I (allFeasibleShifts I) y →
        masterObj I cols x ≤ masterObj I (allFeasibleShifts I) y :=
  ⟨hx.mono hpool, masterObj_eq_of_subset_of_zero_outside hpool hx.2.2,
    fun _ hy => hopt ▸ dualObj_le_masterObj hy hno_neg⟩

/-- Column generation global BDSP lower bound when no shift in `allFeasibleShifts I` has negative
reduced cost. -/
theorem cg_global_lower_bound {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    {x : Finset I.legs → ℝ} {dual : I.legs → ℝ}
    (hpool : IsFeasibleColumnPool I cols) (hx : IsMasterLPFeasible I cols x)
    (hopt : masterObj I cols x = dualObj I dual)
    (hno_neg : ∀ s ∈ allFeasibleShifts I, 0 ≤ shiftReducedCost I dual s)
    {S : Solution I} (hS : IsFeasibleSolution I S) :
    masterObj I cols x ≤ objective I S := by
  have hsub := (isFeasibleSolution_iff_parts_subset_allFeasibleShifts I S).mp hS
  rw [← masterObj_solutionToMasterVec S hsub]
  exact (cg_global_lp_optimality hpool hx hopt hno_neg).2.2 _
    (isMasterIPFeasible_solutionToMasterVec S hsub).isMasterLPFeasible

/-- Column generation integral global optimality when the optimal RMP solution `x` is binary and no
shift in `allFeasibleShifts I` has negative reduced cost. -/
theorem cg_integral_global_optimality {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    {x : Finset I.legs → ℝ} {dual : I.legs → ℝ}
    (hpool : IsFeasibleColumnPool I cols) (hx : IsMasterLPFeasible I cols x)
    (hint : ∀ s ∈ cols, x s = 0 ∨ x s = 1) (hopt : masterObj I cols x = dualObj I dual)
    (hno_neg : ∀ s ∈ allFeasibleShifts I, 0 ≤ shiftReducedCost I dual s) :
    let hIP : IsMasterIPFeasible I cols x := ⟨hx.1, hint, hx.2.2⟩
    let S_star := masterVecToSolution I cols x hpool hIP
    IsFeasibleSolution I S_star ∧
      ∀ S : Solution I, IsFeasibleSolution I S → objective I S_star ≤ objective I S := by
  intro hIP S_star; refine ⟨isFeasibleSolution_masterVecToSolution hpool hIP, fun S hS => ?_⟩
  rw [objective_masterVecToSolution hpool hIP]
  exact cg_global_lower_bound hpool hx hopt hno_neg hS

/-- Soundness of Branch-and-Price node pruning by bound: if `objective I S_inc ≤ node_lb` for a
valid LP lower bound `node_lb` on `branchPool`, no solution `S` supported on `branchPool` strictly
improves `S_inc`. -/
theorem bp_node_pruning_sound {I : BDSPInstance} {branchPool : Finset (Finset I.legs)}
    {node_lb : ℝ} {S_inc : Solution I}
    (hlb : ∀ y : Finset I.legs → ℝ, IsMasterLPFeasible I branchPool y →
      node_lb ≤ masterObj I branchPool y)
    (hprune : objective I S_inc ≤ node_lb)
    {S : Solution I} (hS_branch : S.parts ⊆ branchPool) : objective I S_inc ≤ objective I S :=
  hprune.trans ((hlb _
    (isMasterIPFeasible_solutionToMasterVec S hS_branch).isMasterLPFeasible).trans_eq
    (masterObj_solutionToMasterVec S hS_branch))

/-- Dual-certificate specialization of Branch-and-Price node pruning on `branchPool`. -/
theorem bp_node_pruning_dual_sound {I : BDSPInstance} {branchPool : Finset (Finset I.legs)}
    {dual : I.legs → ℝ} {S_inc : Solution I}
    (hd : IsRMPDualFeasible I branchPool dual) (hprune : objective I S_inc ≤ dualObj I dual)
    {S : Solution I} (hS_branch : S.parts ⊆ branchPool) : objective I S_inc ≤ objective I S :=
  bp_node_pruning_sound (fun _ hy => dualObj_le_masterObj hy hd) hprune hS_branch

/-! ### 3. Consecutive-Arc Branching -/

/-- Total RMP flow assigned to shifts in `cols` in which `l₁` and `l₂` appear consecutively. -/
noncomputable def consecFlow (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) (l₁ l₂ : I.legs) : ℝ :=
  by classical exact ∑ s ∈ cols with AreConsecutiveInShift I s l₁ l₂, x s

theorem consecFlow_def (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) (l₁ l₂ : I.legs) :
    consecFlow I cols x l₁ l₂ =
      by classical exact ∑ s ∈ cols with AreConsecutiveInShift I s l₁ l₂, x s := rfl
@[simp] theorem consecFlow_self (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) (l : I.legs) : consecFlow I cols x l l = 0 := by
  classical
  rw [consecFlow_def]
  exact Finset.sum_eq_zero fun s hs =>
    absurd ((areConsecutiveInShift_iff I s l l).mp (Finset.mem_filter.mp hs).2).2.2.1 (lt_irrefl l)

/-- Distance `|f - 1 / 2|` measuring closeness of a fractional connection flow `f` to `1 / 2`. -/
noncomputable def branchDistanceToHalf (f : ℝ) : ℝ := |f - 1 / 2|

theorem branchDistanceToHalf_def (f : ℝ) : branchDistanceToHalf f = |f - 1 / 2| := rfl
theorem branchDistanceToHalf_nonneg (f : ℝ) : 0 ≤ branchDistanceToHalf f := abs_nonneg _
@[simp] theorem branchDistanceToHalf_half : branchDistanceToHalf 2⁻¹ = 0 := by
  norm_num [branchDistanceToHalf]
theorem branchDistanceToHalf_eq_zero_iff (f : ℝ) :
    branchDistanceToHalf f = 0 ↔ f = 1 / 2 := by
  rw [branchDistanceToHalf_def, abs_eq_zero, sub_eq_zero]
theorem branchDistanceToHalf_symm (f : ℝ) :
    branchDistanceToHalf (1 - f) = branchDistanceToHalf f := by
  rw [branchDistanceToHalf_def, branchDistanceToHalf_def, ← abs_neg]; ring_nf
theorem branchDistanceToHalf_lt_half_iff (f : ℝ) :
    branchDistanceToHalf f < 1 / 2 ↔ 0 < f ∧ f < 1 := by
  rw [branchDistanceToHalf_def, abs_lt]; constructor <;> intro h <;> constructor <;> linarith

/-- Nonnegativity of `consecFlow` for any LP-feasible vector `x`. -/
theorem consecFlow_nonneg {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    {x : Finset I.legs → ℝ} (hx : IsMasterLPFeasible I cols x) (l₁ l₂ : I.legs) :
    0 ≤ consecFlow I cols x l₁ l₂ := by
  classical
  rw [consecFlow_def]
  exact Finset.sum_nonneg fun s hs => (hx.2.1 s (Finset.mem_filter.mp hs).1).1

/-- Upper bound `consecFlow I cols x l₁ l₂ ≤ 1` for any LP-feasible vector `x`. -/
theorem consecFlow_le_one {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    {x : Finset I.legs → ℝ} (hx : IsMasterLPFeasible I cols x) (l₁ l₂ : I.legs) :
    consecFlow I cols x l₁ l₂ ≤ 1 := by
  classical
  rw [consecFlow_def, Finset.sum_filter, ← hx.1 l₁]
  refine Finset.sum_le_sum fun s hs => ?_
  split_ifs with hcon
  · rw [coverInd_of_mem ((areConsecutiveInShift_iff I s l₁ l₂).mp hcon).1, one_mul]
  · exact mul_nonneg (coverInd_nonneg s l₁) (hx.2.1 s hs).1

/-- For any integer-feasible master solution `x`, every `consecFlow` value is `0` or `1`. -/
theorem consecFlow_eq_zero_or_one_of_isMasterIPFeasible {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ}
    (hx : IsMasterIPFeasible I cols x) (l₁ l₂ : I.legs) :
    consecFlow I cols x l₁ l₂ = 0 ∨ consecFlow I cols x l₁ l₂ = 1 := by
  classical
  let active := {s ∈ cols | AreConsecutiveInShift I s l₁ l₂ ∧ x s = 1}
  have heq : consecFlow I cols x l₁ l₂ = (active.card : ℝ) := by
    rw [consecFlow_def, Finset.card_eq_sum_ones]; push_cast
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    rcases hx.2.1 s hs with h | h <;>
      by_cases hc : AreConsecutiveInShift I s l₁ l₂ <;> simp [hc, h]
  have hle1 : (active.card : ℝ) ≤ (1 : ℕ) := by
    simpa [heq] using consecFlow_le_one hx.isMasterLPFeasible l₁ l₂
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.cast_le.mp hle1) with h0 | h1
  · exact Or.inl (by simp [heq, h0])
  · exact Or.inr (by simp [heq, h1])

/-- Strictly fractional `consecFlow` implies `l₁ < l₂` and a strictly fractional variable in `cols`.
-/
theorem exists_fractional_var_of_fractional_consecFlow {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ}
    (hx : IsMasterLPFeasible I cols x) {l₁ l₂ : I.legs}
    (hfrac : 0 < consecFlow I cols x l₁ l₂ ∧ consecFlow I cols x l₁ l₂ < 1) :
    l₁ < l₂ ∧ ∃ s ∈ cols, 0 < x s ∧ x s < 1 := by
  classical
  have hne_zero : consecFlow I cols x l₁ l₂ ≠ 0 := ne_of_gt hfrac.1
  rw [consecFlow_def] at hne_zero
  obtain ⟨s₀, hs₀, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_zero
  refine ⟨((areConsecutiveInShift_iff I s₀ l₁ l₂).mp (Finset.mem_filter.mp hs₀).2).2.2.1, ?_⟩
  by_contra hno_frac; push Not at hno_frac
  have hIP : IsMasterIPFeasible I cols x := ⟨hx.1, fun s hs => by
    obtain ⟨hlo, hhi⟩ := hx.2.1 s hs
    exact (eq_or_lt_of_le hlo).imp Eq.symm fun hp => le_antisymm hhi (hno_frac s hs hp), hx.2.2⟩
  rcases consecFlow_eq_zero_or_one_of_isMasterIPFeasible hIP l₁ l₂ with h0 | h1 <;> linarith

/-- Left-branch shift predicate on `(l₁, l₂)`: if `s` contains `l₁` or `l₂`, it contains both
consecutively. -/
def IsLeftBranchShift (I : BDSPInstance) (l₁ l₂ : I.legs) (s : Finset I.legs) : Prop :=
  (l₁ ∈ s ∨ l₂ ∈ s) → AreConsecutiveInShift I s l₁ l₂

theorem isLeftBranchShift_def (I : BDSPInstance) (l₁ l₂ : I.legs) (s : Finset I.legs) :
    IsLeftBranchShift I l₁ l₂ s ↔
      ((l₁ ∈ s ∨ l₂ ∈ s) → AreConsecutiveInShift I s l₁ l₂) := Iff.rfl

/-- Left-branch filtered column pool retaining shifts in `cols` that satisfy `IsLeftBranchShift`. -/
noncomputable def leftBranchCols (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (l₁ l₂ : I.legs) : Finset (Finset I.legs) :=
  by classical exact {s ∈ cols | IsLeftBranchShift I l₁ l₂ s}

theorem leftBranchCols_def (I : BDSPInstance) (cols : Finset (Finset I.legs)) (l₁ l₂ : I.legs) :
    leftBranchCols I cols l₁ l₂ =
      by classical exact {s ∈ cols | IsLeftBranchShift I l₁ l₂ s} := rfl
@[simp, grind =] theorem mem_leftBranchCols_iff {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    {l₁ l₂ : I.legs} {s : Finset I.legs} :
    s ∈ leftBranchCols I cols l₁ l₂ ↔ s ∈ cols ∧ IsLeftBranchShift I l₁ l₂ s := by
  classical simp [leftBranchCols]
theorem leftBranchCols_subset (I : BDSPInstance) (cols : Finset (Finset I.legs)) (l₁ l₂ : I.legs) :
    leftBranchCols I cols l₁ l₂ ⊆ cols := fun _ hs => (mem_leftBranchCols_iff.mp hs).1
theorem IsFeasibleColumnPool.leftBranchCols {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    (hpool : IsFeasibleColumnPool I cols) (l₁ l₂ : I.legs) :
    IsFeasibleColumnPool I (leftBranchCols I cols l₁ l₂) :=
  (leftBranchCols_subset I cols l₁ l₂).trans hpool

/-- Right-branch shift predicate on `(l₁, l₂)`: `l₁` and `l₂` are not consecutive in `s`. -/
def IsRightBranchShift (I : BDSPInstance) (l₁ l₂ : I.legs) (s : Finset I.legs) : Prop :=
  ¬ AreConsecutiveInShift I s l₁ l₂

theorem isRightBranchShift_def (I : BDSPInstance) (l₁ l₂ : I.legs) (s : Finset I.legs) :
    IsRightBranchShift I l₁ l₂ s ↔ ¬ AreConsecutiveInShift I s l₁ l₂ := Iff.rfl

/-- Right-branch filtered column pool retaining shifts in `cols` satisfying `IsRightBranchShift`. -/
noncomputable def rightBranchCols (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (l₁ l₂ : I.legs) : Finset (Finset I.legs) :=
  by classical exact {s ∈ cols | IsRightBranchShift I l₁ l₂ s}

theorem rightBranchCols_def (I : BDSPInstance) (cols : Finset (Finset I.legs)) (l₁ l₂ : I.legs) :
    rightBranchCols I cols l₁ l₂ =
      by classical exact {s ∈ cols | IsRightBranchShift I l₁ l₂ s} := rfl
@[simp, grind =] theorem mem_rightBranchCols_iff {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    {l₁ l₂ : I.legs} {s : Finset I.legs} :
    s ∈ rightBranchCols I cols l₁ l₂ ↔ s ∈ cols ∧ IsRightBranchShift I l₁ l₂ s := by
  classical simp [rightBranchCols]
theorem rightBranchCols_subset (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (l₁ l₂ : I.legs) :
    rightBranchCols I cols l₁ l₂ ⊆ cols := fun _ hs => (mem_rightBranchCols_iff.mp hs).1
theorem IsFeasibleColumnPool.rightBranchCols {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    (hpool : IsFeasibleColumnPool I cols) (l₁ l₂ : I.legs) :
    IsFeasibleColumnPool I (rightBranchCols I cols l₁ l₂) :=
  (rightBranchCols_subset I cols l₁ l₂).trans hpool

/-- Every shift in `S.parts` satisfies `IsLeftBranchShift I l₁ l₂` iff some shift in `S.parts`
schedules `l₁` and `l₂` consecutively. -/
theorem forall_isLeftBranchShift_iff (I : BDSPInstance) (S : Solution I) (l₁ l₂ : I.legs) :
    (∀ s ∈ S.parts, IsLeftBranchShift I l₁ l₂ s) ↔
      ∃ s ∈ S.parts, AreConsecutiveInShift I s l₁ l₂ := by
  constructor
  · intro hL
    obtain ⟨s₀, hs₀, hl₁⟩ := S.exists_mem (Finset.mem_univ l₁)
    exact ⟨s₀, hs₀, hL s₀ hs₀ (Or.inl hl₁)⟩
  · rintro ⟨s₀, hs₀, hcon⟩ s hs hl
    obtain ⟨hl₁_s₀, hl₂_s₀, _⟩ := (areConsecutiveInShift_iff I s₀ l₁ l₂).mp hcon
    exact hl.elim (fun hl₁ => S.eq_of_mem_parts hs hs₀ hl₁ hl₁_s₀ ▸ hcon)
      (fun hl₂ => S.eq_of_mem_parts hs hs₀ hl₂ hl₂_s₀ ▸ hcon)

/-- Every shift in `S.parts` satisfies `IsRightBranchShift I l₁ l₂` iff no shift in `S.parts`
schedules `l₁` and `l₂` consecutively. -/
theorem forall_isRightBranchShift_iff (I : BDSPInstance) (S : Solution I) (l₁ l₂ : I.legs) :
    (∀ s ∈ S.parts, IsRightBranchShift I l₁ l₂ s) ↔
      ¬ ∃ s ∈ S.parts, AreConsecutiveInShift I s l₁ l₂ := by push Not; rfl

/-- Exact disjoint partition theorem: every `S : Solution I` belongs to exclusively one of the left
or right branch on `(l₁, l₂)`. -/
theorem solution_left_or_right_branch_exclusive (I : BDSPInstance) (S : Solution I)
    (l₁ l₂ : I.legs) :
    ((∀ s ∈ S.parts, IsLeftBranchShift I l₁ l₂ s) ∨
        (∀ s ∈ S.parts, IsRightBranchShift I l₁ l₂ s)) ∧
      ¬ ((∀ s ∈ S.parts, IsLeftBranchShift I l₁ l₂ s) ∧
        (∀ s ∈ S.parts, IsRightBranchShift I l₁ l₂ s)) := by
  rw [forall_isLeftBranchShift_iff, forall_isRightBranchShift_iff]
  exact ⟨Classical.em _, fun ⟨h, hn⟩ => hn h⟩

/-- Pool-level disjoint partition theorem across `leftBranchCols` and `rightBranchCols`. -/
theorem solution_parts_subset_left_xor_right {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} (S : Solution I) (hsub : S.parts ⊆ cols) (l₁ l₂ : I.legs) :
    Xor (S.parts ⊆ leftBranchCols I cols l₁ l₂) (S.parts ⊆ rightBranchCols I cols l₁ l₂) := by
  have hL_iff : S.parts ⊆ leftBranchCols I cols l₁ l₂ ↔
      ∀ s ∈ S.parts, IsLeftBranchShift I l₁ l₂ s := by
    rw [Finset.subset_iff]
    exact forall₂_congr fun s hs => by rw [mem_leftBranchCols_iff]; exact and_iff_right (hsub hs)
  have hR_iff : S.parts ⊆ rightBranchCols I cols l₁ l₂ ↔
      ∀ s ∈ S.parts, IsRightBranchShift I l₁ l₂ s := by
    rw [Finset.subset_iff]
    exact forall₂_congr fun s hs => by rw [mem_rightBranchCols_iff]; exact and_iff_right (hsub hs)
  rw [Xor, hL_iff, hR_iff]
  obtain ⟨hor, hnand⟩ := solution_left_or_right_branch_exclusive I S l₁ l₂
  exact hor.imp (fun hL => ⟨hL, fun hR => hnand ⟨hL, hR⟩⟩)
    (fun hR => ⟨hR, fun hL => hnand ⟨hL, hR⟩⟩)

/-- Coverage of `l₁` inside `leftBranchCols I cols l₁ l₂` equals `consecFlow I cols x l₁ l₂`. -/
theorem sum_leftBranchCols_coverInd_first (I : BDSPInstance) (cols : Finset (Finset I.legs))
    (x : Finset I.legs → ℝ) (l₁ l₂ : I.legs) :
    (∑ s ∈ leftBranchCols I cols l₁ l₂, coverInd s l₁ * x s) = consecFlow I cols x l₁ l₂ := by
  rw [sum_coverInd_mul, Finset.sum_filter]
  classical
  rw [consecFlow_def, Finset.sum_filter, ← Finset.sum_subset (leftBranchCols_subset I cols l₁ l₂)]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hL := (mem_leftBranchCols_iff.mp hs).2
    rcases Classical.em (l₁ ∈ s) with hl₁ | hl₁
    · simp [hl₁, hL (Or.inl hl₁)]
    · have hnc : ¬ AreConsecutiveInShift I s l₁ l₂ := fun hc =>
        hl₁ ((areConsecutiveInShift_iff I s l₁ l₂).mp hc).1
      simp [hl₁, hnc]
  · intro s hs hnot
    have hnc : ¬ AreConsecutiveInShift I s l₁ l₂ := fun hc =>
      hnot (mem_leftBranchCols_iff.mpr ⟨hs, fun _ => hc⟩)
    simp [hnc]

/-- Coverage of `l₁` across `cols` decomposes into coverage in `rightBranchCols` plus `consecFlow`.
-/
theorem sum_rightBranchCols_coverInd_first_add_consecFlow (I : BDSPInstance)
    (cols : Finset (Finset I.legs)) (x : Finset I.legs → ℝ) (l₁ l₂ : I.legs) :
    (∑ s ∈ rightBranchCols I cols l₁ l₂, coverInd s l₁ * x s) + consecFlow I cols x l₁ l₂ =
      ∑ s ∈ cols, coverInd s l₁ * x s := by
  classical
  rw [rightBranchCols_def, consecFlow_def]
  have hcon_cov : (∑ s ∈ cols with AreConsecutiveInShift I s l₁ l₂, x s) =
      ∑ s ∈ cols with AreConsecutiveInShift I s l₁ l₂, coverInd s l₁ * x s :=
    Finset.sum_congr rfl fun s hs => by
      rw [coverInd_of_mem ((areConsecutiveInShift_iff I s l₁ l₂).mp (Finset.mem_filter.mp hs).2).1,
        one_mul]
  rw [hcon_cov]; simp_rw [isRightBranchShift_def]
  simpa [add_comm] using
    Finset.sum_filter_add_sum_filter_not cols (fun s => AreConsecutiveInShift I s l₁ l₂)
      (fun s => coverInd s l₁ * x s)

/-- `consecFlow` equals `1` for every coverage-feasible vector on `leftBranchCols`, and `0` on
`rightBranchCols`. -/
theorem consecFlow_left_and_right_branch {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    {l₁ l₂ : I.legs} :
    (∀ y : Finset I.legs → ℝ, SatisfiesMasterCover I (leftBranchCols I cols l₁ l₂) y →
      consecFlow I (leftBranchCols I cols l₁ l₂) y l₁ l₂ = 1) ∧
    (∀ y : Finset I.legs → ℝ, consecFlow I (rightBranchCols I cols l₁ l₂) y l₁ l₂ = 0) := by
  classical
  refine ⟨fun y hy => ?_, fun y => ?_⟩
  · have hcov := hy l₁; rw [sum_leftBranchCols_coverInd_first] at hcov
    rw [consecFlow_def] at hcov ⊢; convert hcov using 2; ext s
    simp only [Finset.mem_filter, mem_leftBranchCols_iff, isLeftBranchShift_def]
    exact ⟨fun ⟨⟨hs, _⟩, hcon⟩ => ⟨hs, hcon⟩, fun ⟨hs, hcon⟩ => ⟨⟨hs, fun _ => hcon⟩, hcon⟩⟩
  · rw [consecFlow_def]
    exact Finset.sum_eq_zero fun s hs =>
      absurd (Finset.mem_filter.mp hs).2 (mem_rightBranchCols_iff.mp (Finset.mem_filter.mp hs).1).2

/-- Fractional cut-off theorem: strictly fractional `consecFlow I cols x l₁ l₂` cuts off `x` in
both `leftBranchCols` and `rightBranchCols`. -/
theorem fractional_consecFlow_cutoff {I : BDSPInstance} {cols : Finset (Finset I.legs)}
    {x : Finset I.legs → ℝ} (hx : IsMasterLPFeasible I cols x) {l₁ l₂ : I.legs}
    (hfrac : 0 < consecFlow I cols x l₁ l₂ ∧ consecFlow I cols x l₁ l₂ < 1) :
    ¬ SatisfiesMasterCover I (leftBranchCols I cols l₁ l₂) x ∧
      ¬ SatisfiesMasterCover I (rightBranchCols I cols l₁ l₂) x ∧
      ¬ IsMasterLPFeasible I (leftBranchCols I cols l₁ l₂) x ∧
      ¬ IsMasterLPFeasible I (rightBranchCols I cols l₁ l₂) x := by
  have hnotL : ¬ SatisfiesMasterCover I (leftBranchCols I cols l₁ l₂) x := fun hcovL => by
    have h1 := hcovL l₁; rw [sum_leftBranchCols_coverInd_first] at h1; linarith [hfrac.2]
  have hnotR : ¬ SatisfiesMasterCover I (rightBranchCols I cols l₁ l₂) x := fun hcovR => by
    have hsplit := sum_rightBranchCols_coverInd_first_add_consecFlow I cols x l₁ l₂
    rw [hx.1 l₁, hcovR l₁] at hsplit; linarith [hfrac.1]
  exact ⟨hnotL, hnotR, fun hL => hnotL hL.1, fun hR => hnotR hR.1⟩

private theorem shiftFirstLeg_val (I : BDSPInstance) (s : Finset I.legs) (hs : s.Nonempty) :
    shiftFirstLeg I s hs = s.min' hs := rfl
private theorem shiftLastLeg_val (I : BDSPInstance) (s : Finset I.legs) (hs : s.Nonempty) :
    shiftLastLeg I s hs = s.max' hs := rfl

/-- Exact RCSPP arc-filtering characterization of `IsLeftBranchShift` on any nonempty shift `s`:
forbidding `source → l₂`, `l₁ → target`, outgoing arcs from `l₁` except `(l₁, l₂)`, and incoming
arcs to `l₂` except `(l₁, l₂)`. -/
theorem isLeftBranchShift_iff_arc_filter (I : BDSPInstance) {s : Finset I.legs} (hs : s.Nonempty)
    (l₁ l₂ : I.legs) :
    IsLeftBranchShift I l₁ l₂ s ↔
      shiftFirstLeg I s hs ≠ l₂ ∧ shiftLastLeg I s hs ≠ l₁ ∧
        ∀ p ∈ shiftConsecPairs I s, (p.1 = l₁ → p.2 = l₂) ∧ (p.2 = l₂ → p.1 = l₁) := by
  rw [isLeftBranchShift_def, shiftFirstLeg_val, shiftLastLeg_val]
  refine ⟨fun hL => ⟨fun hmin => ?_, fun hmax => ?_, ?_⟩, ?_⟩
  · obtain ⟨hl₁, _, hlt, _⟩ :=
      (areConsecutiveInShift_iff I s l₁ l₂).mp (hL (Or.inr (hmin ▸ Finset.min'_mem s hs)))
    exact not_lt_of_ge (hmin ▸ Finset.min'_le s l₁ hl₁) hlt
  · obtain ⟨_, hl₂, hlt, _⟩ :=
      (areConsecutiveInShift_iff I s l₁ l₂).mp (hL (Or.inl (hmax ▸ Finset.max'_mem s hs)))
    exact not_lt_of_ge (hmax ▸ Finset.le_max' s l₂ hl₂) hlt
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb, hab_lt, hab_no⟩ :=
      (areConsecutiveInShift_iff I s a b).mp ((areConsecutiveInShift_def I s a b).mpr hp)
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · subst h1
      obtain ⟨_, hl₂, hl_lt, hl_no⟩ := (areConsecutiveInShift_iff I s a l₂).mp (hL (Or.inl ha))
      exact (lt_trichotomy b l₂).elim (fun hbl => absurd ⟨hab_lt, hbl⟩ (hl_no b hb))
        (Or.elim · id fun hlb => absurd ⟨hl_lt, hlb⟩ (hab_no l₂ hl₂))
    · subst h2
      obtain ⟨hl₁, _, hl_lt, hl_no⟩ := (areConsecutiveInShift_iff I s l₁ b).mp (hL (Or.inr hb))
      exact (lt_trichotomy a l₁).elim (fun hal => absurd ⟨hal, hl_lt⟩ (hab_no l₁ hl₁))
        (Or.elim · id fun hla => absurd ⟨hla, hab_lt⟩ (hl_no a ha))
  · rintro ⟨hmin_ne, hmax_ne, harc⟩ (hl₁ | hl₂)
    · let upper := {c ∈ s | l₁ < c}
      have hup_ne : upper.Nonempty := ⟨s.max' hs, Finset.mem_filter.mpr
        ⟨Finset.max'_mem s hs, lt_of_le_of_ne (Finset.le_max' s l₁ hl₁) hmax_ne.symm⟩⟩
      let b := upper.min' hup_ne
      obtain ⟨hb_s, hl₁_b⟩ := Finset.mem_filter.mp (Finset.min'_mem upper hup_ne)
      have hcon : AreConsecutiveInShift I s l₁ b :=
        (areConsecutiveInShift_iff I s l₁ b).mpr ⟨hl₁, hb_s, hl₁_b, fun c hc ⟨h₁, h₂⟩ =>
          not_lt_of_ge (Finset.min'_le upper c (Finset.mem_filter.mpr ⟨hc, h₁⟩)) h₂⟩
      exact ((harc (l₁, b) ((areConsecutiveInShift_def I s l₁ b).mp hcon)).1 rfl) ▸ hcon
    · let lower := {c ∈ s | c < l₂}
      have hlo_ne : lower.Nonempty := ⟨s.min' hs, Finset.mem_filter.mpr
        ⟨Finset.min'_mem s hs, lt_of_le_of_ne (Finset.min'_le s l₂ hl₂) hmin_ne⟩⟩
      let a := lower.max' hlo_ne
      obtain ⟨ha_s, ha_l₂⟩ := Finset.mem_filter.mp (Finset.max'_mem lower hlo_ne)
      have hcon : AreConsecutiveInShift I s a l₂ :=
        (areConsecutiveInShift_iff I s a l₂).mpr ⟨ha_s, hl₂, ha_l₂, fun c hc ⟨h₁, h₂⟩ =>
          not_lt_of_ge (Finset.le_max' lower c (Finset.mem_filter.mpr ⟨hc, h₂⟩)) h₁⟩
      exact ((harc (a, l₂) ((areConsecutiveInShift_def I s a l₂).mp hcon)).2 rfl) ▸ hcon

/-- Exact RCSPP arc-filtering characterization of `IsRightBranchShift`: removing arc `(l₁, l₂)`. -/
theorem isRightBranchShift_iff_arc_filter (I : BDSPInstance) (s : Finset I.legs) (l₁ l₂ : I.legs) :
    IsRightBranchShift I l₁ l₂ s ↔ ∀ p ∈ shiftConsecPairs I s, p ≠ (l₁, l₂) := by
  rw [isRightBranchShift_def, areConsecutiveInShift_def]
  exact ⟨fun h p hp heq => h (heq ▸ hp), fun h hp => h (l₁, l₂) hp rfl⟩

/-! ### 4. Lagrangian Lower Bound -/

/-- Global shift-cost lower bound `2 * minPaidWork + minLegDuration I` (`minCost`). -/
noncomputable def minShiftCost (I : BDSPInstance) : ℝ := 2 * minPaidWork + minLegDuration I

theorem minShiftCost_def (I : BDSPInstance) :
    minShiftCost I = 2 * minPaidWork + minLegDuration I := rfl
private theorem minPaidWork_val : (minPaidWork : ℝ) = 390 := rfl
private theorem minLegDuration_eq_zero_of_not_nonempty {I : BDSPInstance}
    (hne : ¬ I.legs.Nonempty) : minLegDuration I = 0 := dite_eq_right hne
theorem minLegDuration_nonneg (I : BDSPInstance) : 0 ≤ minLegDuration I :=
  if hne : I.legs.Nonempty then le_of_lt (minLegDuration_pos I hne)
  else (minLegDuration_eq_zero_of_not_nonempty hne).symm.le
theorem seven_eighty_le_minShiftCost (I : BDSPInstance) : 780 ≤ minShiftCost I := by
  rw [minShiftCost_def, minPaidWork_val]; linarith [minLegDuration_nonneg I]
theorem minShiftCost_pos (I : BDSPInstance) : 0 < minShiftCost I := by
  linarith [seven_eighty_le_minShiftCost I]
theorem minShiftCost_le_shiftCost {I : BDSPInstance} {s : Finset I.legs}
    (hs : IsFeasibleShift I s) : minShiftCost I ≤ shiftCost I s := by
  rw [minShiftCost_def]; obtain ⟨hne, hchain, _⟩ := (isFeasibleShift_def I s).mp hs
  exact shiftCost_ge_two_mul_minPaidWork_add_minLegDuration hne hchain
theorem shiftCost_pos_of_isFeasibleShift {I : BDSPInstance} {s : Finset I.legs}
    (hs : IsFeasibleShift I s) : 0 < shiftCost I s :=
  lt_of_lt_of_le (minShiftCost_pos I) (minShiftCost_le_shiftCost hs)
theorem masterObj_nonneg_of_isMasterLPFeasible {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ}
    (hpool : IsFeasibleColumnPool I cols) (hx : IsMasterLPFeasible I cols x) :
    0 ≤ masterObj I cols x := by
  rw [masterObj_def]; exact Finset.sum_nonneg fun s hs => mul_nonneg
    (le_of_lt (shiftCost_pos_of_isFeasibleShift (isFeasibleColumnPool_iff.mp hpool s hs)))
    (hx.2.1 s hs).1

/-- Total objective of any feasible solution `S` is at least `S.parts.card * minShiftCost I`. -/
theorem card_mul_minShiftCost_le_objective {I : BDSPInstance} {S : Solution I}
    (hS : IsFeasibleSolution I S) : (S.parts.card : ℝ) * minShiftCost I ≤ objective I S := by
  have hle : (∑ _s ∈ S.parts, minShiftCost I) ≤ ∑ s ∈ S.parts, shiftCost I s :=
    Finset.sum_le_sum fun s hs =>
      minShiftCost_le_shiftCost ((isFeasibleSolution_def I S).mp hS s hs)
  rw [objective_def]; simpa [Finset.sum_const, nsmul_eq_mul] using hle

/-- Integer shift-count floor bound `⌊rmpVal / minShiftCost I⌋` for the Lagrangian bound. -/
noncomputable def lagrangianKappa (I : BDSPInstance) (rmpVal : ℝ) : ℤ := ⌊rmpVal / minShiftCost I⌋
theorem lagrangianKappa_def (I : BDSPInstance) (rmpVal : ℝ) :
    lagrangianKappa I rmpVal = ⌊rmpVal / minShiftCost I⌋ := rfl
/-- Natural-number shift-count floor bound `⌊rmpVal / minShiftCost I⌋₊`. -/
noncomputable def lagrangianKappaNat (I : BDSPInstance) (rmpVal : ℝ) : ℕ :=
  ⌊rmpVal / minShiftCost I⌋₊
theorem lagrangianKappaNat_def (I : BDSPInstance) (rmpVal : ℝ) :
    lagrangianKappaNat I rmpVal = ⌊rmpVal / minShiftCost I⌋₊ := rfl
theorem lagrangianKappa_nonneg {I : BDSPInstance} {rmpVal : ℝ} (hnn : 0 ≤ rmpVal) :
    0 ≤ lagrangianKappa I rmpVal :=
  Int.floor_nonneg.mpr (div_nonneg hnn (le_of_lt (minShiftCost_pos I)))
theorem natCast_lagrangianKappaNat_eq {I : BDSPInstance} {rmpVal : ℝ} (hnn : 0 ≤ rmpVal) :
    (lagrangianKappaNat I rmpVal : ℤ) = lagrangianKappa I rmpVal :=
  Int.natCast_floor_eq_floor (div_nonneg hnn (le_of_lt (minShiftCost_pos I)))

/-- Any feasible solution `S` with `objective I S ≤ rmpVal` has at most `lagrangianKappa I rmpVal`
shifts. -/
theorem card_parts_le_lagrangianKappa_of_objective_le {I : BDSPInstance} {S : Solution I}
    (hS : IsFeasibleSolution I S) {rmpVal : ℝ} (hobj : objective I S ≤ rmpVal) :
    (S.parts.card : ℤ) ≤ lagrangianKappa I rmpVal := by
  rw [lagrangianKappa_def, Int.le_floor, Int.cast_natCast, le_div_iff₀ (minShiftCost_pos I)]
  exact (card_mul_minShiftCost_le_objective hS).trans hobj

/-- Lagrangian lower-bound expression `rmpVal + κ * ppVal`. -/
def lagrangianBound (rmpVal : ℝ) (κ : ℤ) (ppVal : ℝ) : ℝ := rmpVal + (κ : ℝ) * ppVal
theorem lagrangianBound_def (rmpVal : ℝ) (κ : ℤ) (ppVal : ℝ) :
    lagrangianBound rmpVal κ ppVal = rmpVal + (κ : ℝ) * ppVal := rfl

/-- On any nonempty instance, an optimal primal-dual RMP pair `(x, dual)` on `cols` admits at least
one active column `s ∈ cols` (`0 < x s`) with `shiftReducedCost I dual s = 0`. -/
theorem exists_zero_reducedCost_of_rmp_opt {I : BDSPInstance} (hne : I.legs.Nonempty)
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ} {dual : I.legs → ℝ}
    (hx : IsMasterLPFeasible I cols x) (hd : IsRMPDualFeasible I cols dual)
    (hopt : masterObj I cols x = dualObj I dual) :
    ∃ s ∈ cols, 0 < x s ∧ shiftReducedCost I dual s = 0 := by
  obtain ⟨l₀, hl₀⟩ := hne
  have hsum_ne : (∑ s ∈ cols, coverInd s ⟨l₀, hl₀⟩ * x s) ≠ 0 := by
    rw [hx.1 ⟨l₀, hl₀⟩]; exact one_ne_zero
  obtain ⟨s, hs, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hx_pos : 0 < x s := lt_of_le_of_ne (hx.2.1 s hs).1 (right_ne_zero_of_mul hterm_ne).symm
  exact ⟨s, hs, hx_pos, (complementary_slackness_iff hx hd).mp hopt s hs hx_pos⟩

/-- Any pricing lower bound `ppVal` across `allFeasibleShifts I` is non-positive whenever
`(x, dual)` is an optimal primal-dual RMP pair on a feasible column pool `cols` (`I.legs.Nonempty`).
-/
theorem pricing_lb_nonpos_of_rmp_opt {I : BDSPInstance} (hne : I.legs.Nonempty)
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ} {dual : I.legs → ℝ}
    (hpool : IsFeasibleColumnPool I cols)
    (hx : IsMasterLPFeasible I cols x) (hd : IsRMPDualFeasible I cols dual)
    (hopt : masterObj I cols x = dualObj I dual)
    {ppVal : ℝ} (hpp_lb : ∀ s ∈ allFeasibleShifts I, ppVal ≤ shiftReducedCost I dual s) :
    ppVal ≤ 0 := by
  obtain ⟨s, hs, _, hrc0⟩ := exists_zero_reducedCost_of_rmp_opt hne hx hd hopt
  linarith [hpp_lb s (hpool hs)]

/-- General shift-count Lagrangian lower bound for every feasible solution `S` with
`(S.parts.card : ℤ) ≤ κ`. -/
theorem lagrangianBound_le_objective_of_card_le {I : BDSPInstance}
    (dual : I.legs → ℝ) {ppVal : ℝ} (hpp_nonpos : ppVal ≤ 0)
    (hpp_lb : ∀ s ∈ allFeasibleShifts I, ppVal ≤ shiftReducedCost I dual s)
    {κ : ℤ} {S : Solution I} (hS : IsFeasibleSolution I S) (hcard : (S.parts.card : ℤ) ≤ κ) :
    lagrangianBound (dualObj I dual) κ ppVal ≤ objective I S := by
  have hdecomp := masterObj_sub_dualObj_eq_sum_reducedCost S.parts
    (satisfiesMasterCover_solutionToMasterVec S (Finset.Subset.refl _)) dual
  rw [masterObj_solutionToMasterVec S (Finset.Subset.refl _)] at hdecomp
  have hsum_rc : (∑ s ∈ S.parts, shiftReducedCost I dual s * solutionToMasterVec I S s) =
      ∑ s ∈ S.parts, shiftReducedCost I dual s :=
    Finset.sum_congr rfl fun s hs => by rw [solutionToMasterVec_of_mem hs, mul_one]
  rw [hsum_rc] at hdecomp
  have hS_sub := (isFeasibleSolution_iff_parts_subset_allFeasibleShifts I S).mp hS
  have hsum_ge : (S.parts.card : ℝ) * ppVal ≤ ∑ s ∈ S.parts, shiftReducedCost I dual s := by
    have hle : (∑ _s ∈ S.parts, ppVal) ≤ ∑ s ∈ S.parts, shiftReducedCost I dual s :=
      Finset.sum_le_sum fun s hs => hpp_lb s (hS_sub hs)
    simpa [Finset.sum_const, nsmul_eq_mul] using hle
  have hcard_real : (S.parts.card : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hcard
  have hmul_le := mul_le_mul_of_nonpos_right hcard_real hpp_nonpos
  rw [lagrangianBound_def]; linarith

/-- Unconditional Lagrangian lower bound using `lagrangianKappa I (dualObj I dual)`: valid for
every feasible solution `S` even when `S.parts.card` exceeds `lagrangianKappa`. -/
theorem lagrangianBound_paper_le_objective {I : BDSPInstance}
    (dual : I.legs → ℝ) (hdual_nonneg : 0 ≤ dualObj I dual) {ppVal : ℝ} (hpp_nonpos : ppVal ≤ 0)
    (hpp_lb : ∀ s ∈ allFeasibleShifts I, ppVal ≤ shiftReducedCost I dual s)
    {S : Solution I} (hS : IsFeasibleSolution I S) :
    lagrangianBound (dualObj I dual) (lagrangianKappa I (dualObj I dual)) ppVal ≤
      objective I S := by
  rcases le_or_gt (objective I S) (dualObj I dual) with hle | hgt
  · exact lagrangianBound_le_objective_of_card_le dual hpp_nonpos hpp_lb hS
      (card_parts_le_lagrangianKappa_of_objective_le hS hle)
  · have hκ_nn : 0 ≤ (lagrangianKappa I (dualObj I dual) : ℝ) := by
      exact_mod_cast lagrangianKappa_nonneg hdual_nonneg
    have hpen := mul_nonpos_of_nonneg_of_nonpos hκ_nn hpp_nonpos
    rw [lagrangianBound_def]; linarith

/-- Complete primal-dual RMP Lagrangian lower bound discharging `0 ≤ dualObj` and `ppVal ≤ 0`
automatically from RMP optimality on a feasible column pool `cols`. -/
theorem lagrangianBound_rmp_le_objective {I : BDSPInstance}
    {cols : Finset (Finset I.legs)} {x : Finset I.legs → ℝ} {dual : I.legs → ℝ}
    (hpool : IsFeasibleColumnPool I cols)
    (hx : IsMasterLPFeasible I cols x) (hd : IsRMPDualFeasible I cols dual)
    (hopt : masterObj I cols x = dualObj I dual)
    {ppVal : ℝ} (hpp_lb : ∀ s ∈ allFeasibleShifts I, ppVal ≤ shiftReducedCost I dual s)
    {S : Solution I} (hS : IsFeasibleSolution I S) :
    lagrangianBound (masterObj I cols x) (lagrangianKappa I (masterObj I cols x)) ppVal ≤
      objective I S := by
  by_cases hne : I.legs.Nonempty
  · rw [hopt]
    exact lagrangianBound_paper_le_objective dual
      (hopt ▸ masterObj_nonneg_of_isMasterLPFeasible hpool hx)
      (pricing_lb_nonpos_of_rmp_opt hne hpool hx hd hopt hpp_lb) hpp_lb hS
  · have hcols_emp : cols = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs =>
      let ⟨l, _⟩ := hpool.nonempty_of_mem hs; hne ⟨l.1, l.2⟩
    have hparts_emp : S.parts = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs =>
      let ⟨l, _⟩ := ((isFeasibleShift_def I s).mp ((isFeasibleSolution_def I S).mp hS s hs)).1
      hne ⟨l.1, l.2⟩
    rw [hcols_emp, masterObj_empty, lagrangianKappa_def, zero_div, Int.floor_zero,
      lagrangianBound_def, objective_def, hparts_emp, Finset.sum_empty]; norm_num

/-! ### 5. Concrete 3-Leg Sharpness and Nuance Witness for the Lagrangian Shift-Count Bound -/

/-- First 85-minute bus leg `[100, 185]` at depot `0` on tour `1`. -/
def lagLeg1 : BusLeg := ⟨1, 0, 0, 100, 185⟩
/-- Second 85-minute bus leg `[195, 280]` at depot `0` on tour `1`. -/
def lagLeg2 : BusLeg := ⟨1, 0, 0, 195, 280⟩
/-- Third 85-minute bus leg `[290, 375]` at depot `0` on tour `1`. -/
def lagLeg3 : BusLeg := ⟨1, 0, 0, 290, 375⟩

private theorem lag_disjoint_Ioo_of_le {a₁ a₂ b₁ b₂ : ℝ} (h : a₂ ≤ b₁) :
    Disjoint (Set.Ioo a₁ a₂) (Set.Ioo b₁ b₂) :=
  Set.disjoint_left.mpr fun _ hx hy => by linarith [hx.2, hy.1]

/-- Concrete 3-leg `BDSPInstance` on depot `{0}` (`startWork 0 = 15`, `endWork 0 = 10`) where all
three 2-leg shifts are feasible (`rmpVal = 1525`), the 3-leg shift is infeasible (`255 > 240`), and
`lagrangianKappa = ⌊1525 / 865⌋ = 1 < 2 ≤ S.parts.card` for every feasible integer solution `S`. -/
noncomputable def lagrangianNuanceInstance : BDSPInstance where
  positions := {0}
  dist _ _ := 0
  startWork p := if p = 0 then 15 else 0
  endWork p := if p = 0 then 10 else 0
  legs := by classical exact {lagLeg1, lagLeg2, lagLeg3}
  startPos_mem := by
    classical intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> simp [lagLeg1, lagLeg2, lagLeg3]
  endPos_mem := by
    classical intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> simp [lagLeg1, lagLeg2, lagLeg3]
  startTime_lt_endTime := by
    classical intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> norm_num [lagLeg1, lagLeg2, lagLeg3]
  same_tour_disjoint := by
    classical intro l₁ hl₁ l₂ hl₂ hne _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl₁ hl₂
    rcases hl₁ with rfl | rfl | rfl <;> rcases hl₂ with rfl | rfl | rfl
    all_goals try exact absurd rfl hne
    · exact lag_disjoint_Ioo_of_le (by norm_num [lagLeg1, lagLeg2])
    · exact lag_disjoint_Ioo_of_le (by norm_num [lagLeg1, lagLeg3])
    · exact (lag_disjoint_Ioo_of_le (by norm_num [lagLeg1, lagLeg2])).symm
    · exact lag_disjoint_Ioo_of_le (by norm_num [lagLeg2, lagLeg3])
    · exact (lag_disjoint_Ioo_of_le (by norm_num [lagLeg1, lagLeg3])).symm
    · exact (lag_disjoint_Ioo_of_le (by norm_num [lagLeg2, lagLeg3])).symm
  startWork_nonneg := by intro _ _; split_ifs <;> norm_num
  endWork_nonneg := by intro _ _; split_ifs <;> norm_num
  dist_nonneg := by intro _ _ _ _; norm_num

/-- First leg `lagLeg1` packaged in `lagrangianNuanceInstance.legs`. -/
noncomputable def lagItem1 : lagrangianNuanceInstance.legs :=
  ⟨lagLeg1, by classical simp [lagrangianNuanceInstance]⟩
/-- Second leg `lagLeg2` packaged in `lagrangianNuanceInstance.legs`. -/
noncomputable def lagItem2 : lagrangianNuanceInstance.legs :=
  ⟨lagLeg2, by classical simp [lagrangianNuanceInstance]⟩
/-- Third leg `lagLeg3` packaged in `lagrangianNuanceInstance.legs`. -/
noncomputable def lagItem3 : lagrangianNuanceInstance.legs :=
  ⟨lagLeg3, by classical simp [lagrangianNuanceInstance]⟩
@[simp] private theorem coe_lagItem1 : (lagItem1 : BusLeg) = lagLeg1 := rfl
@[simp] private theorem coe_lagItem2 : (lagItem2 : BusLeg) = lagLeg2 := rfl
@[simp] private theorem coe_lagItem3 : (lagItem3 : BusLeg) = lagLeg3 := rfl
/-- First two-leg shift `{lagItem1, lagItem2}` of `lagrangianNuanceInstance`. -/
noncomputable abbrev lagShift12 : Finset lagrangianNuanceInstance.legs := {lagItem1, lagItem2}
/-- Second two-leg shift `{lagItem2, lagItem3}` of `lagrangianNuanceInstance`. -/
noncomputable abbrev lagShift23 : Finset lagrangianNuanceInstance.legs := {lagItem2, lagItem3}
/-- Third two-leg shift `{lagItem1, lagItem3}` of `lagrangianNuanceInstance`. -/
noncomputable abbrev lagShift13 : Finset lagrangianNuanceInstance.legs := {lagItem1, lagItem3}

private theorem lagItems_lt : lagItem1 < lagItem2 ∧ lagItem2 < lagItem3 := by
  constructor <;> { rw [legs_lt_iff, BusLeg.lt_def]; left; norm_num [lagLeg1, lagLeg2, lagLeg3] }
private theorem univ_lagrangianNuanceInstance :
    (Finset.univ : Finset lagrangianNuanceInstance.legs) = {lagItem1, lagItem2, lagItem3} := by
  ext ⟨l, hl⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    Subtype.ext_iff, coe_lagItem1, coe_lagItem2, coe_lagItem3, true_iff]
  classical simpa [lagrangianNuanceInstance] using hl
private theorem shiftLegList_pair {I : BDSPInstance} {a b : I.legs} (hab : a < b) :
    shiftLegList I {a, b} = [a, b] := by
  have hnd : ([a, b] : List I.legs).Nodup := by simp [ne_of_lt hab]
  have hto : ([a, b] : List I.legs).toFinset = ({a, b} : Finset I.legs) := by ext x; simp
  rw [shiftLegList_def, ← hto]; refine (List.toFinset_sort (· ≤ ·) hnd).mpr ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
    List.Pairwise.nil, and_true]; exact ⟨le_of_lt hab, fun _ h => False.elim h⟩
private theorem shiftLegList_lagUniv :
    shiftLegList lagrangianNuanceInstance {lagItem1, lagItem2, lagItem3} =
      [lagItem1, lagItem2, lagItem3] := by
  obtain ⟨h12, h23⟩ := lagItems_lt; have h13 : lagItem1 < lagItem3 := lt_trans h12 h23
  have hnd : ([lagItem1, lagItem2, lagItem3] : List lagrangianNuanceInstance.legs).Nodup := by
    simp [ne_of_lt h12, ne_of_lt h23, ne_of_lt h13]
  have hto : ([lagItem1, lagItem2, lagItem3] : List lagrangianNuanceInstance.legs).toFinset =
      {lagItem1, lagItem2, lagItem3} := by ext x; simp
  rw [shiftLegList_def, ← hto]; refine (List.toFinset_sort (· ≤ ·) hnd).mpr ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true]
  exact ⟨⟨le_of_lt h12, le_of_lt h13⟩, le_of_lt h23, fun _ h => False.elim h⟩
private theorem first_last_of_pair {I : BDSPInstance} {a b : I.legs} (hab : a < b)
    (hs : ({a, b} : Finset I.legs).Nonempty) :
    shiftFirstLeg I {a, b} hs = a ∧ shiftLastLeg I {a, b} hs = b := by
  rw [shiftFirstLeg_val, shiftLastLeg_val]
  refine ⟨le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ fun x hx => ?_),
    le_antisymm (Finset.max'_le _ _ _ fun x hx => ?_) (Finset.le_max' _ _ (by simp))⟩
  · exact (Finset.mem_insert.mp hx).elim (fun h => le_of_eq h.symm)
      fun h => Finset.mem_singleton.mp h ▸ le_of_lt hab
  · exact (Finset.mem_insert.mp hx).elim (fun h => h ▸ le_of_lt hab)
      (fun h => le_of_eq (Finset.mem_singleton.mp h))

/-- The 3-leg shift `{lagItem1, lagItem2, lagItem3}` violates the 240-minute driving-block bound. -/
theorem not_isFeasibleShift_lagThreeLeg :
    ¬ IsFeasibleShift lagrangianNuanceInstance {lagItem1, lagItem2, lagItem3} := by
  rw [isFeasibleShift_def]; rintro ⟨_, _, _, _, _, hdrv, _⟩; rw [shiftLegList_lagUniv] at hdrv
  have hdrv' : validDriveBlocksAux lagLeg1 lagLeg1.duration 0 0 [lagLeg2, lagLeg3] := hdrv
  have hstep1 : ¬ resetsDriveBlock (legGap lagLeg1 lagLeg2) 0 0 := by
    change ¬ (30 ≤ legGap lagLeg1 lagLeg2 ∨
      (20 ≤ legGap lagLeg1 lagLeg2 ∧ 1 ≤ 0) ∨ (15 ≤ legGap lagLeg1 lagLeg2 ∧ 2 ≤ 0))
    rw [legGap_def]; norm_num [lagLeg1, lagLeg2]
  have hb15_0 : stepB15 (legGap lagLeg1 lagLeg2) 0 = 0 := by
    classical change (if 15 ≤ legGap lagLeg1 lagLeg2 then 0 + 1 else 0) = 0
    rw [legGap_def]; norm_num [lagLeg1, lagLeg2]
  have hb20_0 : stepB20 (legGap lagLeg1 lagLeg2) 0 = 0 := by
    classical change (if 20 ≤ legGap lagLeg1 lagLeg2 then 0 + 1 else 0) = 0
    rw [legGap_def]; norm_num [lagLeg1, lagLeg2]
  have hstep2 : ¬ resetsDriveBlock (legGap lagLeg2 lagLeg3) 0 0 := by
    change ¬ (30 ≤ legGap lagLeg2 lagLeg3 ∨
      (20 ≤ legGap lagLeg2 lagLeg3 ∧ 1 ≤ 0) ∨ (15 ≤ legGap lagLeg2 lagLeg3 ∧ 2 ≤ 0))
    rw [legGap_def]; norm_num [lagLeg2, lagLeg3]
  have hexpand1 : validDriveBlocksAux lagLeg2 (lagLeg1.duration + lagLeg2.duration) 0 0 [lagLeg3] :=
    hdrv'.2.elim (fun ⟨hr, _⟩ => absurd hr hstep1) (fun ⟨_, hn⟩ => by rwa [hb15_0, hb20_0] at hn)
  have hexpand2 : lagLeg1.duration + lagLeg2.duration + lagLeg3.duration ≤ 240 :=
    hexpand1.2.elim (fun ⟨hr, _⟩ => absurd hr hstep2) And.right
  rw [BusLeg.duration_def, BusLeg.duration_def, BusLeg.duration_def] at hexpand2
  norm_num [lagLeg1, lagLeg2, lagLeg3] at hexpand2

private theorem isFeasible_and_cost_lagPair {a b : lagrangianNuanceInstance.legs} (hab : a < b)
    (hg_nn : 0 ≤ b.1.startTime - a.1.endTime) (hg_ub : b.1.startTime - a.1.endTime ≤ 105)
    (hdur_a : a.1.duration = 85) (hdur_b : b.1.duration = 85)
    (hpos_a : a.1.startPos = 0 ∧ a.1.endPos = 0)
    (hpos_b : b.1.startPos = 0 ∧ b.1.endPos = 0) (htour : a.1.tour = b.1.tour) :
    IsFeasibleShift lagrangianNuanceInstance {a, b} ∧
      shiftCost lagrangianNuanceInstance {a, b} = 975 + (b.1.startTime - a.1.endTime) := by
  have hs : ({a, b} : Finset lagrangianNuanceInstance.legs).Nonempty := ⟨a, by simp⟩
  obtain ⟨hfirst, hlast⟩ := first_last_of_pair hab hs
  have hlist := shiftLegList_pair hab
  have hconsec : shiftConsecPairs lagrangianNuanceInstance {a, b} = [(a, b)] := by
    rw [shiftConsecPairs_def, hlist]; rfl
  have hride : legPassiveRide lagrangianNuanceInstance a.1 b.1 = 0 :=
    legPassiveRide_same_pos lagrangianNuanceInstance (hpos_a.2.trans hpos_b.1.symm)
  have hnsplit : ¬ IsLegSplit lagrangianNuanceInstance a.1 b.1 := by
    rw [isLegSplit_def, legGap_def, hride]; linarith
  have hrem : legRemain lagrangianNuanceInstance a.1 b.1 = b.1.startTime - a.1.endTime := by
    classical rw [legRemain_def, ite_eq_right_iff.mpr fun h => (hnsplit h).elim,
      legGap_def, hride]; ring
  have hdrive : shiftDriveTime lagrangianNuanceInstance {a, b} = 170 := by
    rw [shiftDriveTime_def, Finset.sum_pair (ne_of_lt hab), hdur_a, hdur_b]; norm_num
  have hspan : shiftSpan lagrangianNuanceInstance {a, b} = 195 + (b.1.startTime - a.1.endTime) := by
    rw [shiftSpan_eq_sum lagrangianNuanceInstance hs, hfirst, hlast, hconsec, hpos_a.1, hpos_b.2]
    change (15 : ℝ) + shiftDriveTime lagrangianNuanceInstance {a, b} +
      ([legGap a.1 b.1].sum) + 10 = _; rw [hdrive, List.sum_singleton, legGap_def]; ring
  have hspl_dur0 : legSplitDuration lagrangianNuanceInstance a.1 b.1 = 0 := by
    classical change (if IsLegSplit lagrangianNuanceInstance a.1 b.1 then _ else 0) = 0
    simp [hnsplit]
  have hgross : shiftGrossWork lagrangianNuanceInstance {a, b} =
      195 + (b.1.startTime - a.1.endTime) := by
    rw [shiftGrossWork_eq_shiftSpan_sub_splits, hspan, hconsec, List.map_singleton,
      List.sum_singleton, hspl_dur0, sub_zero]
  have hwork_le : shiftWorkTime lagrangianNuanceInstance {a, b} ≤ 300 := by
    rw [shiftWorkTime_def, hgross]
    linarith [shiftUnpaidRest_nonneg lagrangianNuanceInstance {a, b}]
  have hfeas : IsFeasibleShift lagrangianNuanceInstance {a, b} := by
    rw [isFeasibleShift_def]; refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; rw [hconsec, List.mem_singleton] at hp; subst hp; rw [canChainLegs_def]
      exact ⟨by linarith, fun h => (h.elim (fun ht => ht htour)
        (fun hp' => hp' (hpos_a.2.trans hpos_b.1.symm))).elim⟩
    · rw [hdrive]; change (170 : ℝ) ≤ 540; norm_num
    · rw [hspan]; change 195 + (b.1.startTime - a.1.endTime) ≤ 840; linarith
    · change shiftWorkTime lagrangianNuanceInstance {a, b} ≤ 600; linarith
    · rw [hlist]; change a.1.duration ≤ 240 ∧ _; refine ⟨by rw [hdur_a]; norm_num, ?_⟩
      rcases Classical.em (resetsDriveBlock (legGap a.1 b.1) 0 0) with hr | hnr
      · exact Or.inl ⟨hr, by change b.1.duration ≤ 240; rw [hdur_b]; norm_num⟩
      · refine Or.inr ⟨hnr, ?_⟩; change a.1.duration + b.1.duration ≤ 240
        rw [hdur_a, hdur_b]; norm_num
    · refine ⟨?_, ?_, ?_⟩
      · rw [hlist]; dsimp only
        have hsw : lagrangianNuanceInstance.startWork a.1.startPos = 15 := by rw [hpos_a.1]; rfl
        have hcap_nn : 0 ≤ unpaidCap lagrangianNuanceInstance {a, b} :=
          (shiftUnpaidRest_nonneg lagrangianNuanceInstance {a, b}).trans
            (by rw [shiftUnpaidRest_def]; exact min_le_right _ _)
        have hustep_nn : 0 ≤ unpaidStep
            (shiftPairTrimmedRest2h lagrangianNuanceInstance {a, b} (a, b)) := by
          classical change 0 ≤ if 15 ≤ _ then _ else 0; split_ifs <;> linarith
        have hu'_nn : 0 ≤ min ((0 : ℝ) + unpaidStep
            (shiftPairTrimmedRest2h lagrangianNuanceInstance {a, b} (a, b)))
            (unpaidCap lagrangianNuanceInstance {a, b}) := le_min (by linarith) hcap_nn
        change ((360 : ℝ) ≤ lagrangianNuanceInstance.startWork a.1.startPos + a.1.duration →
            (15 : ℝ) ≤ 0) ∧
          ((360 : ℝ) ≤ (lagrangianNuanceInstance.startWork a.1.startPos + a.1.duration) + 0 -
            min (0 + unpaidStep (shiftPairTrimmedRest2h lagrangianNuanceInstance {a, b} (a, b)))
              (unpaidCap lagrangianNuanceInstance {a, b}) +
            legRemain lagrangianNuanceInstance a.1 b.1 +
            legPassiveRide lagrangianNuanceInstance a.1 b.1 + b.1.duration → _)
        rw [hsw, hdur_a, hrem, hride, hdur_b]; exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      · change (360 : ℝ) ≤ shiftWorkTime lagrangianNuanceInstance {a, b} → _; intro; linarith
      · change (540 : ℝ) < shiftWorkTime lagrangianNuanceInstance {a, b} → _; intro; linarith
  have hpaid : shiftPaidWorkTime lagrangianNuanceInstance {a, b} = 390 := by
    rw [shiftPaidWorkTime_def, minPaidWork_val]; exact max_eq_right (by linarith)
  have hspl0 : legSplitInd lagrangianNuanceInstance a.1 b.1 = 0 := by
    classical rw [legSplitInd_def]; simp [hnsplit]
  refine ⟨hfeas, ?_⟩
  rw [shiftCost_def, hpaid, hspan, shiftPassiveRide_def, shiftTourChanges_def,
    shiftSplits_def, hconsec, List.map_singleton, List.map_singleton, List.map_singleton,
    List.sum_singleton, List.sum_singleton, List.sum_singleton, hride,
    legTourChange_same_tour htour, hspl0]; ring

private theorem minShiftCost_lagrangianNuanceInstance :
    minShiftCost lagrangianNuanceInstance = 865 := by
  rw [minShiftCost_def, minPaidWork_val]
  have hle : minLegDuration lagrangianNuanceInstance ≤ 85 := by
    have h := minLegDuration_le_duration lagrangianNuanceInstance lagItem1
    rw [coe_lagItem1, BusLeg.duration_def] at h; norm_num [lagLeg1] at h; exact h
  have hge : 85 ≤ minLegDuration lagrangianNuanceInstance := by
    have hne : lagrangianNuanceInstance.legs.Nonempty := ⟨lagItem1.1, lagItem1.2⟩
    have hmem : minLegDuration lagrangianNuanceInstance ∈
        lagrangianNuanceInstance.legs.image BusLeg.duration := by
      change (if h : lagrangianNuanceInstance.legs.Nonempty then
          (lagrangianNuanceInstance.legs.image BusLeg.duration).min' (h.image _) else 0) ∈ _
      rw [dite_eq_left hne]; exact Finset.min'_mem _ _
    obtain ⟨l, hl, hmin⟩ := Finset.mem_image.mp hmem; rw [← hmin, BusLeg.duration_def]
    have hl' : l = lagLeg1 ∨ l = lagLeg2 ∨ l = lagLeg3 := by
      classical simpa [lagrangianNuanceInstance] using hl
    rcases hl' with rfl | rfl | rfl <;> norm_num [lagLeg1, lagLeg2, lagLeg3]
  linarith

private theorem isFeasible_and_cost_lagSingleton (l : lagrangianNuanceInstance.legs) :
    IsFeasibleShift lagrangianNuanceInstance {l} ∧
      shiftCost lagrangianNuanceInstance {l} = 890 := by
  have hl' : l = lagItem1 ∨ l = lagItem2 ∨ l = lagItem3 := by
    have hm := Finset.mem_univ l; rw [univ_lagrangianNuanceInstance] at hm; simpa using hm
  have hprops : l.1.duration = 85 ∧ l.1.startPos = 0 ∧ l.1.endPos = 0 := by
    rcases hl' with rfl | rfl | rfl <;> norm_num [BusLeg.duration_def, lagLeg1, lagLeg2, lagLeg3]
  obtain ⟨hdur, hspos, hepos⟩ := hprops
  refine ⟨isFeasibleShift_singleton l (by rw [hdur]; change (85 : ℝ) ≤ 240; norm_num)
    (by rw [hdur, hspos, hepos]; change (15 : ℝ) + 85 + 10 < 360; norm_num), ?_⟩
  rw [shiftCost_def, shiftPaidWorkTime_def, shiftWorkTime_singleton, minPaidWork_val,
    shiftSpan_singleton, shiftPassiveRide_singleton, shiftTourChanges_singleton,
    shiftSplits_singleton, hdur, hspos, hepos]
  change 2 * max ((15 : ℝ) + 85 + 10) 390 + (15 + 85 + 10) + 0 + 30 * 0 + 180 * 0 = 890; norm_num

/-- Optimal RMP primal vector assigning weight `1 / 2` to each 2-leg shift on
`lagrangianNuanceInstance`. -/
noncomputable def lagrangianNuancePrimal (s : Finset lagrangianNuanceInstance.legs) : ℝ :=
  if s = lagShift12 ∨ s = lagShift23 ∨ s = lagShift13 then 1 / 2 else 0
/-- Optimal RMP dual vector `(540, 445, 540)` on `lagrangianNuanceInstance`. -/
noncomputable def lagrangianNuanceDual (l : lagrangianNuanceInstance.legs) : ℝ :=
  if l = lagItem2 then 445 else 540

/-- Optimal 2-shift integer solution `{{lagItem1, lagItem2}, {lagItem3}}` of objective `1875`. -/
noncomputable def lagrangianNuanceOptSolution : Solution lagrangianNuanceInstance :=
  Finpartition.ofExistsUnique {lagShift12, {lagItem3}} (fun _ _ => Finset.subset_univ _)
    (by
      obtain ⟨h12, h23⟩ := lagItems_lt; have h13 := lt_trans h12 h23
      intro l _; have hl : l = lagItem1 ∨ l = lagItem2 ∨ l = lagItem3 := by
        have hm := Finset.mem_univ l; rw [univ_lagrangianNuanceInstance] at hm; simpa using hm
      have hnot3 : lagItem3 ∉ lagShift12 := by simp [(ne_of_lt h13).symm, (ne_of_lt h23).symm]
      rcases hl with rfl | rfl | rfl
      · refine ⟨lagShift12, ⟨by simp, by simp⟩, fun t ⟨ht, hlt⟩ => (Finset.mem_insert.mp ht).elim
          id fun ht' => absurd (Finset.mem_singleton.mp (Finset.mem_singleton.mp ht' ▸ hlt))
            (ne_of_lt h13)⟩
      · refine ⟨lagShift12, ⟨by simp, by simp⟩, fun t ⟨ht, hlt⟩ => (Finset.mem_insert.mp ht).elim
          id fun ht' => absurd (Finset.mem_singleton.mp (Finset.mem_singleton.mp ht' ▸ hlt))
            (ne_of_lt h23)⟩
      · refine ⟨{lagItem3}, ⟨by simp, by simp⟩, fun t ⟨ht, hlt⟩ => (Finset.mem_insert.mp ht).elim
          (fun ht' => absurd (ht' ▸ hlt) hnot3) Finset.mem_singleton.mp⟩)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.Nonempty.ne_empty ⟨lagItem1, by simp⟩).symm,
          (Finset.singleton_nonempty lagItem3).ne_empty.symm⟩)

private theorem allFeasibleShifts_subset_six :
    allFeasibleShifts lagrangianNuanceInstance ⊆
      ({{lagItem1}, {lagItem2}, {lagItem3}, lagShift12, lagShift23, lagShift13} :
        Finset (Finset lagrangianNuanceInstance.legs)) := by
  obtain ⟨h12_lt, h23_lt⟩ := lagItems_lt; have h13_lt := lt_trans h12_lt h23_lt
  intro s hs; have hfeas := mem_allFeasibleShifts_iff.mp hs
  have hne : s ≠ ∅ := ((isFeasibleShift_def _ s).mp hfeas).1.ne_empty
  have hsub_eq (t : Finset lagrangianNuanceInstance.legs)
      (e1 : lagItem1 ∈ s ↔ lagItem1 ∈ t) (e2 : lagItem2 ∈ s ↔ lagItem2 ∈ t)
      (e3 : lagItem3 ∈ s ↔ lagItem3 ∈ t) : s = t := by
    ext x; have hx : x = lagItem1 ∨ x = lagItem2 ∨ x = lagItem3 := by
      have hm := Finset.mem_univ x; rw [univ_lagrangianNuanceInstance] at hm; simpa using hm
    rcases hx with rfl | rfl | rfl <;> assumption
  rcases Classical.em (lagItem1 ∈ s) with h1 | h1 <;>
    rcases Classical.em (lagItem2 ∈ s) with h2 | h2 <;>
    rcases Classical.em (lagItem3 ∈ s) with h3 | h3
  · exact absurd (hsub_eq {lagItem1, lagItem2, lagItem3}
      (by simp [h1]) (by simp [h2]) (by simp [h3]) ▸ hfeas) not_isFeasibleShift_lagThreeLeg
  · simp [hsub_eq lagShift12 (by simp [h1]) (by simp [h2])
      (by simp [h3, (ne_of_lt h13_lt).symm, (ne_of_lt h23_lt).symm])]
  · simp [hsub_eq lagShift13 (by simp [h1])
      (by simp [h2, (ne_of_lt h12_lt).symm, ne_of_lt h23_lt]) (by simp [h3])]
  · simp [hsub_eq {lagItem1} (by simp [h1]) (by simp [h2, (ne_of_lt h12_lt).symm])
      (by simp [h3, (ne_of_lt h13_lt).symm])]
  · simp [hsub_eq lagShift23 (by simp [h1, ne_of_lt h12_lt, ne_of_lt h13_lt])
      (by simp [h2]) (by simp [h3])]
  · simp [hsub_eq {lagItem2} (by simp [h1, ne_of_lt h12_lt]) (by simp [h2])
      (by simp [h3, (ne_of_lt h23_lt).symm])]
  · simp [hsub_eq {lagItem3} (by simp [h1, ne_of_lt h13_lt]) (by simp [h2, ne_of_lt h23_lt])
      (by simp [h3])]
  · exact absurd (hsub_eq ∅ (by simp [h1]) (by simp [h2]) (by simp [h3])) hne

/-- Sharpness and nuance theorem on `lagrangianNuanceInstance`: `rmpVal = 1525`, `ppVal = 0`,
`minShiftCost = 865`, `lagrangianKappa = 1 < 2 ≤ S.parts.card` for every feasible integer solution
`S`, and `lagrangianBound 1525 1 0 = 1525 ≤ 1875 ≤ objective I S` holds strictly. -/
theorem lagrangianNuance_kappa_lt_card_and_bound_valid :
    let I := lagrangianNuanceInstance
    let cols := allFeasibleShifts I
    IsMasterLPFeasible I cols lagrangianNuancePrimal ∧
      IsRMPDualFeasible I cols lagrangianNuanceDual ∧
      masterObj I cols lagrangianNuancePrimal = 1525 ∧
      dualObj I lagrangianNuanceDual = 1525 ∧
      minShiftCost I = 865 ∧ lagrangianKappa I 1525 = 1 ∧
      IsFeasibleSolution I lagrangianNuanceOptSolution ∧
      objective I lagrangianNuanceOptSolution = 1875 ∧
      ∀ S : Solution I, IsFeasibleSolution I S →
        2 ≤ S.parts.card ∧ 1875 ≤ objective I S ∧
          lagrangianBound 1525 (lagrangianKappa I 1525) 0 ≤ objective I S := by
  intro I cols; obtain ⟨h12_lt, h23_lt⟩ := lagItems_lt; have h13_lt := lt_trans h12_lt h23_lt
  obtain ⟨hf12, hc12'⟩ := isFeasible_and_cost_lagPair h12_lt (by norm_num [lagLeg1, lagLeg2])
    (by norm_num [lagLeg1, lagLeg2]) (by norm_num [BusLeg.duration_def, lagLeg1])
    (by norm_num [BusLeg.duration_def, lagLeg2]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  have hc12 : shiftCost I lagShift12 = 985 := by rw [hc12']; norm_num [lagLeg1, lagLeg2]
  obtain ⟨hf23, hc23'⟩ := isFeasible_and_cost_lagPair h23_lt (by norm_num [lagLeg2, lagLeg3])
    (by norm_num [lagLeg2, lagLeg3]) (by norm_num [BusLeg.duration_def, lagLeg2])
    (by norm_num [BusLeg.duration_def, lagLeg3]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  have hc23 : shiftCost I lagShift23 = 985 := by rw [hc23']; norm_num [lagLeg2, lagLeg3]
  obtain ⟨hf13, hc13'⟩ := isFeasible_and_cost_lagPair h13_lt (by norm_num [lagLeg1, lagLeg3])
    (by norm_num [lagLeg1, lagLeg3]) (by norm_num [BusLeg.duration_def, lagLeg1])
    (by norm_num [BusLeg.duration_def, lagLeg3]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  have hc13 : shiftCost I lagShift13 = 1080 := by rw [hc13']; norm_num [lagLeg1, lagLeg3]
  obtain ⟨_, hc1⟩ := isFeasible_and_cost_lagSingleton lagItem1
  obtain ⟨_, hc2⟩ := isFeasible_and_cost_lagSingleton lagItem2
  obtain ⟨hf3, hc3⟩ := isFeasible_and_cost_lagSingleton lagItem3
  have hs12_ne_23 : lagShift12 ≠ lagShift23 := fun h => by
    have hm : lagItem1 ∈ lagShift23 := h ▸ (by simp); simp [ne_of_lt h12_lt, ne_of_lt h13_lt] at hm
  have hs12_ne_13 : lagShift12 ≠ lagShift13 := fun h => by
    have hm : lagItem2 ∈ lagShift13 := h ▸ (by simp)
    simp [(ne_of_lt h12_lt).symm, ne_of_lt h23_lt] at hm
  have hs23_ne_13 : lagShift23 ≠ lagShift13 := fun h => by
    have hm : lagItem2 ∈ lagShift13 := h ▸ (by simp)
    simp [(ne_of_lt h12_lt).symm, ne_of_lt h23_lt] at hm
  let pairCols : Finset (Finset I.legs) := {lagShift12, lagShift23, lagShift13}
  have hpair_sub : pairCols ⊆ cols := fun s hs => by
    simp only [pairCols, Finset.mem_insert, Finset.mem_singleton] at hs
    rw [mem_allFeasibleShifts_iff]; rcases hs with rfl | rfl | rfl <;> assumption
  have hout_pair : ∀ s ∉ pairCols, lagrangianNuancePrimal s = 0 := fun s hs => by
    simp only [pairCols, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    simp [lagrangianNuancePrimal, hs.1, hs.2.1, hs.2.2]
  have hLP_pair : IsMasterLPFeasible I pairCols lagrangianNuancePrimal := by
    refine ⟨fun l => ?_, fun s _ => by simp only [lagrangianNuancePrimal]; split_ifs <;> norm_num,
      hout_pair⟩
    rw [Finset.sum_insert (by simp [hs12_ne_23, hs12_ne_13]),
      Finset.sum_insert (by simp [hs23_ne_13]), Finset.sum_singleton]
    have hl : l = lagItem1 ∨ l = lagItem2 ∨ l = lagItem3 := by
      have hm := Finset.mem_univ l; rw [univ_lagrangianNuanceInstance] at hm; simpa using hm
    rcases hl with rfl | rfl | rfl <;> {
      simp [lagrangianNuancePrimal, ne_of_lt h12_lt, (ne_of_lt h12_lt).symm,
        ne_of_lt h23_lt, (ne_of_lt h23_lt).symm, ne_of_lt h13_lt, (ne_of_lt h13_lt).symm]; norm_num
    }
  have hmObj : masterObj I cols lagrangianNuancePrimal = 1525 := by
    rw [masterObj_eq_of_subset_of_zero_outside hpair_sub hout_pair, masterObj_def,
      Finset.sum_insert (by simp [hs12_ne_23, hs12_ne_13]),
      Finset.sum_insert (by simp [hs23_ne_13]), Finset.sum_singleton, hc12, hc23, hc13]
    simp [lagrangianNuancePrimal]; norm_num
  have hdObj : dualObj I lagrangianNuanceDual = 1525 := by
    rw [dualObj_def, univ_lagrangianNuanceInstance,
      Finset.sum_insert (by simp [ne_of_lt h12_lt, ne_of_lt h13_lt]),
      Finset.sum_insert (by simp [ne_of_lt h23_lt]), Finset.sum_singleton]
    simp [lagrangianNuanceDual, ne_of_lt h12_lt, (ne_of_lt h23_lt).symm]; norm_num
  have hcol_props (s : Finset I.legs) (hs : s ∈ cols) :
      s.card ≤ 2 ∧ 890 ≤ shiftCost I s ∧ (2 ≤ s.card → 985 ≤ shiftCost I s) ∧
        0 ≤ shiftReducedCost I lagrangianNuanceDual s := by
    have h6 := allFeasibleShifts_subset_six hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at h6; rw [shiftReducedCost_def]
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hc1, Finset.sum_singleton]; simp [lagrangianNuanceDual, ne_of_lt h12_lt]; norm_num
    · rw [hc2, Finset.sum_singleton]; simp [lagrangianNuanceDual]; norm_num
    · rw [hc3, Finset.sum_singleton]; simp [lagrangianNuanceDual, (ne_of_lt h23_lt).symm]; norm_num
    · rw [hc12, Finset.card_pair (ne_of_lt h12_lt), Finset.sum_pair (ne_of_lt h12_lt)]
      simp [lagrangianNuanceDual, ne_of_lt h12_lt]; norm_num
    · rw [hc23, Finset.card_pair (ne_of_lt h23_lt), Finset.sum_pair (ne_of_lt h23_lt)]
      simp [lagrangianNuanceDual, (ne_of_lt h23_lt).symm]; norm_num
    · rw [hc13, Finset.card_pair (ne_of_lt h13_lt), Finset.sum_pair (ne_of_lt h13_lt)]
      simp [lagrangianNuanceDual, ne_of_lt h12_lt, (ne_of_lt h23_lt).symm]; norm_num
  have hdFeas : IsRMPDualFeasible I cols lagrangianNuanceDual :=
    fun s hs => (hcol_props s hs).2.2.2
  have hκ : lagrangianKappa I 1525 = 1 := by
    rw [lagrangianKappa_def, minShiftCost_lagrangianNuanceInstance, Int.floor_eq_iff]; norm_num
  have hOpt_feas : IsFeasibleSolution I lagrangianNuanceOptSolution := by
    rw [isFeasibleSolution_def]; intro s hs
    simp only [lagrangianNuanceOptSolution, Finpartition.ofExistsUnique_parts,
      Finset.mem_insert, Finset.mem_singleton] at hs
    exact hs.elim (fun h => h ▸ hf12) (fun h => h ▸ hf3)
  have hOpt_obj : objective I lagrangianNuanceOptSolution = 1875 := by
    have hne_s : lagShift12 ≠ ({lagItem3} : Finset I.legs) := fun h =>
      absurd (Finset.mem_singleton.mp (h ▸ (by simp : lagItem1 ∈ lagShift12))) (ne_of_lt h13_lt)
    rw [objective_def, lagrangianNuanceOptSolution, Finpartition.ofExistsUnique_parts,
      Finset.sum_pair hne_s, hc12, hc3]; norm_num
  have huniv_card : (Finset.univ : Finset I.legs).card = 3 := by
    rw [univ_lagrangianNuanceInstance,
      Finset.card_insert_of_notMem (by simp [ne_of_lt h12_lt, ne_of_lt h13_lt]),
      Finset.card_insert_of_notMem (by simp [ne_of_lt h23_lt]), Finset.card_singleton]
  refine ⟨hLP_pair.mono hpair_sub, hdFeas, hmObj, hdObj, minShiftCost_lagrangianNuanceInstance,
    hκ, hOpt_feas, hOpt_obj, fun S hS => ?_⟩
  have hS_cols : ∀ s ∈ S.parts, s ∈ cols :=
    fun s hs => mem_allFeasibleShifts_iff.mpr ((isFeasibleSolution_def I S).mp hS s hs)
  have hsum_cards : (∑ s ∈ S.parts, s.card) = 3 := S.sum_card_parts.trans huniv_card
  have hcard_ge_two : 2 ≤ S.parts.card := by
    have hle : (∑ s ∈ S.parts, s.card) ≤ ∑ _s ∈ S.parts, 2 :=
      Finset.sum_le_sum fun s hs => (hcol_props s (hS_cols s hs)).1
    rw [hsum_cards, Finset.sum_const, smul_eq_mul] at hle; omega
  have hobj_ge : 1875 ≤ objective I S := by
    rcases eq_or_lt_of_le hcard_ge_two with hcard2 | hcard3
    · obtain ⟨a, b, hab_ne, hparts_eq⟩ := Finset.card_eq_two.mp hcard2.symm
      rw [hparts_eq, Finset.sum_pair hab_ne] at hsum_cards
      have ha_c := hcol_props a (hS_cols a (hparts_eq ▸ Finset.mem_insert_self a {b}))
      have hb_c := hcol_props b (hS_cols b
        (hparts_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      rw [objective_def, hparts_eq, Finset.sum_pair hab_ne]
      by_cases ha2 : 2 ≤ a.card
      · linarith [ha_c.2.2.1 ha2, hb_c.2.1]
      · linarith [ha_c.2.1, hb_c.2.2.1 (by omega)]
    · have hle : (∑ _s ∈ S.parts, (890 : ℝ)) ≤ ∑ s ∈ S.parts, shiftCost I s :=
        Finset.sum_le_sum fun s hs => (hcol_props s (hS_cols s hs)).2.1
      rw [Finset.sum_const, nsmul_eq_mul, ← objective_def] at hle
      have hc3_real : (3 : ℝ) ≤ (S.parts.card : ℝ) := by exact_mod_cast hcard3
      linarith
  refine ⟨hcard_ge_two, hobj_ge, ?_⟩; rw [← hdObj]
  exact lagrangianBound_paper_le_objective lagrangianNuanceDual (by rw [hdObj]; norm_num)
    le_rfl (fun s hs => hdFeas s hs) hS

end Papers.arxiv_2505_02485
