module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S. Dey, Dahye Han, Yang Wang,
   "Extreme Strong Branching for QCQPs", arXiv:2510.20650 (v1), https://arxiv.org/abs/2510.20650v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20650.Algorithm
public import Papers.arxiv_2510_20650.QCQP

/-!
# Spatial Branch-and-Bound and Extreme Strong Branching for General QCQPs

This module formalizes under standard Lean axioms the integration of Extreme Strong Branching
with McCormick linear programming relaxations and best-bound spatial branch-and-bound for general
quadratically constrained quadratic programs (QCQPs) in Santanu S. Dey, Dahye Han, and Yang Wang,
*"Extreme Strong Branching for QCQPs"* (`arXiv:2510.20650v1`):

1. **Epigraph embedding of QCQP McCormick child relaxations**: Projected McCormick epigraph child
   families (`QCQP.mccormickLeftEpigraph`, `QCQP.mccormickRightEpigraph`, `QCQP.epigraphLeftRelax`,
   `QCQP.epigraphRightRelax`), exact agreement of child epigraph objectives with rebuilt McCormick
   LP dual bounds, and exact reduction to linear subproblems when quadratic matrices vanish.
2. **Unconditional QCQP Extreme Strong Branching (`QCQP.variableSearch`,
   `QCQP.extremeStrongBranching`)**: Binary search with bound tightening and cached product-score
   selection strictly over the `n` QCQP variables `Fin n`, proving bound-tightening soundness,
   global-minimizer preservation, and score maximality with zero callback hypotheses.
3. **Spatial branch-and-bound nodes and ESB splitting (`BnBNode`, `BnBChildPair`, `esbLeftChild`,
   `esbRightChild`)**: Subproblem box nodes, McCormick dual bounds, child partitioning on tightened
   bounds, no-loss of incumbent-competitive solutions, and child dual-bound monotonicity.
4. **Best-bound node pool and optimality-gap decrease (`poolDualBound`, `bestBoundIdx`,
   `branchPoolAt`, `esbBestBoundStep`)**: Pool lower bounds, incumbent-cover global lower bounds,
   best-bound selection, monotonic pool dual-bound improvement upon parent replacement, decrease of
   `remainingOptimalityGap`, and concrete instantiation on `bilinearExampleQCQP`.

## Main declarations

* `Papers.arxiv_2510_20650.QCQP.epigraphLeftRelax`,
  `Papers.arxiv_2510_20650.QCQP.epigraphRightRelax`,
  `Papers.arxiv_2510_20650.QCQP.variableSearch`,
  `Papers.arxiv_2510_20650.QCQP.extremeStrongBranching`: epigraph-lifted McCormick child
  relaxations and QCQP Extreme Strong Branching over `Fin n`.
* `Papers.arxiv_2510_20650.QCQP.extremeStrongBranching_bounds_sound`,
  `Papers.arxiv_2510_20650.QCQP.extremeStrongBranching_preserves_global_minimizer`,
  `Papers.arxiv_2510_20650.QCQP.extremeStrongBranching_score_maximal`,
  `Papers.arxiv_2510_20650.QCQP.extremeStrongBranching_unpruned_complete`: unconditional QCQP
  bound-tightening soundness, global-minimizer preservation, and score maximality.
* `Papers.arxiv_2510_20650.BnBNode`, `Papers.arxiv_2510_20650.BnBChildPair`,
  `Papers.arxiv_2510_20650.esbLeftChild`, `Papers.arxiv_2510_20650.esbRightChild`,
  `Papers.arxiv_2510_20650.poolDualBound`, `Papers.arxiv_2510_20650.bestBoundIdx`,
  `Papers.arxiv_2510_20650.exists_bestBoundNode`, `Papers.arxiv_2510_20650.branchPoolAt`,
  `Papers.arxiv_2510_20650.poolDualBound_le_branchPoolAt`,
  `Papers.arxiv_2510_20650.remainingOptimalityGap_branchPoolAt_le`: spatial branch-and-bound
  tree nodes, best-bound candidate pools, and optimality-gap monotonicity.

## Source correspondence

* Section 2 (`main_arxiv.tex`, lines 98–112) & Algorithm 1
  (`\label{algo:extreme_branch}`, lines 131–161): `QCQP.obj_eq_linearObj_of_Q0_eq_zero`,
  `QCQP.mccormickMinVal_eq_minObjVal_of_linear`, `QCQP.epigraphLeftRelax`,
  `QCQP.epigraphRightRelax`, `QCQP.variableSearch`, `QCQP.extremeStrongBranching`,
  `QCQP.extremeStrongBranching_eq_of_linear`, `QCQP.extremeStrongBranching_bounds_sound`,
  `QCQP.extremeStrongBranching_preserves_global_minimizer`,
  `QCQP.extremeStrongBranching_score_maximal`, `QCQP.extremeStrongBranching_unpruned_complete`.
* Section 3 (`\label{eq:general_qcqp}`, lines 318–355):
  `BnBNode`, `BnBNode.dualBound`, `BnBNode.feasibleSet`, `BnBChildPair`, `leftChildNode`,
  `rightChildNode`, `esbLeftChild`, `esbRightChild`, `feasibleSet_subset_esbChildren_union`,
  `dualBound_le_esbLeftChild`, `dualBound_le_esbRightChild`, `poolDualBound`,
  `poolDualBound_le_obj_of_cover`, `bestBoundIdx`, `exists_bestBoundNode`, `branchPoolAt`,
  `poolDualBound_le_branchPoolAt`, `branchPoolAt_preserves_cover`, `esbBestBoundStep_sound`.
* Section 4 (`\label{section:comp_results}`, line 361):
  `remainingOptimalityGap_branchPoolAt_le`, `remainingOptimalityGapPct_branchPoolAt_le`,
  `remainingOptimalityGap_toReal_branchPoolAt_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_20650

/-! ### Epigraph embedding and linear-objective compatibility for QCQPs -/

/-- When `P.Q0 = 0`, `P.obj` coincides with the Euclidean linear objective `linearObj P.p0`. -/
theorem QCQP.obj_eq_linearObj_of_Q0_eq_zero {n m : ℕ} {P : QCQP n m} (hQ0 : P.Q0 = 0)
    (x : Fin n → ℝ) : P.obj x = linearObj P.p0 x := by
  rw [QCQP.obj_def, hQ0, quadFun_zero_matrix, linearObj_def]

/-- Evaluating `linQuadFun` with the zero matrix reduces to `linearObj p x` independently of `W`. -/
@[simp, grind =]
theorem linQuadFun_zero_matrix {n : ℕ} (p x : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    linQuadFun 0 p x W = linearObj p x := by
  rw [linQuadFun_def, linearObj_def]; simp

/-- For a purely linear QCQP (`P.Q0 = 0` and `∀ k, P.Q k = 0`), the lifted McCormick LP relaxation
is exact on every box `[lb, ub]`. -/
theorem QCQP.mccormickMinVal_eq_minObjVal_of_linear {n m : ℕ} {P : QCQP n m}
    (hQ0 : P.Q0 = 0) (hQ : ∀ k, P.Q k = 0) (lb ub : Fin n → ℝ) :
    P.mccormickMinVal lb ub = P.minObjVal lb ub ∧
      P.mccormickMinVal lb ub = minVal (linearObj P.p0) (P.feasibleSet lb ub) := by
  have hEqVal : P.mccormickMinVal lb ub = P.minObjVal lb ub := by
    refine le_antisymm (mccormickMinVal_le_minObjVal P lb ub) ?_
    rw [QCQP.mccormickMinVal_def, le_minVal_iff]
    rintro ⟨x, W⟩ hxw
    obtain ⟨hxBox, _, hCon⟩ := mem_mccormickLiftedSet_iff.mp hxw
    have hFeas : x ∈ P.feasibleSet lb ub := by
      rw [mem_feasibleSet_iff]
      refine ⟨hxBox, fun k ↦ ?_⟩
      have hk := hCon k
      rw [hQ k, linQuadFun_zero_matrix, linearObj_def] at hk
      rw [QCQP.constraintVal_def, hQ k, quadFun_zero_matrix]; exact hk
    calc
      P.minObjVal lb ub ≤ (P.obj x : EReal) := by
        rw [QCQP.minObjVal_def]; exact minVal_le_of_mem hFeas
      _ = (P.mccormickObj (x, W) : EReal) := by
        rw [QCQP.mccormickObj_def, hQ0, linQuadFun_zero_matrix,
          P.obj_eq_linearObj_of_Q0_eq_zero hQ0]
  refine ⟨hEqVal, hEqVal.trans ?_⟩
  rw [QCQP.minObjVal_def]
  exact minVal_congr fun x _ ↦ P.obj_eq_linearObj_of_Q0_eq_zero hQ0 x

/-- Left-child projected McCormick epigraph relaxation for spatial variable `i : Fin n` at `α`. -/
def QCQP.mccormickLeftEpigraph {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n)
    (α : ℝ) : Set (Fin (n + 1) → ℝ) :=
  P.mccormickEpigraphSet lb (branchUpperBound ub i α)

/-- Right-child projected McCormick epigraph relaxation for spatial variable `i : Fin n` at `α`. -/
def QCQP.mccormickRightEpigraph {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n)
    (α : ℝ) : Set (Fin (n + 1) → ℝ) :=
  P.mccormickEpigraphSet (branchLowerBound lb i α) ub

/-- Unfolding equation for `QCQP.mccormickLeftEpigraph`. -/
theorem QCQP.mccormickLeftEpigraph_def {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n)
    (α : ℝ) :
    P.mccormickLeftEpigraph lb ub i α = P.mccormickEpigraphSet lb (branchUpperBound ub i α) := rfl

/-- Unfolding equation for `QCQP.mccormickRightEpigraph`. -/
theorem QCQP.mccormickRightEpigraph_def {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n)
    (α : ℝ) :
    P.mccormickRightEpigraph lb ub i α = P.mccormickEpigraphSet (branchLowerBound lb i α) ub := rfl

/-- Convexity of `P.mccormickLeftEpigraph lb ub i α`. -/
theorem convex_mccormickLeftEpigraph {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n)
    (α : ℝ) : Convex ℝ (P.mccormickLeftEpigraph lb ub i α) :=
  convex_mccormickEpigraphSet P lb (branchUpperBound ub i α)

/-- Convexity of `P.mccormickRightEpigraph lb ub i α`. -/
theorem convex_mccormickRightEpigraph {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n)
    (α : ℝ) : Convex ℝ (P.mccormickRightEpigraph lb ub i α) :=
  convex_mccormickEpigraphSet P (branchLowerBound lb i α) ub

/-- `objL` on `P.mccormickLeftEpigraph lb ub i` equals the left-child McCormick LP dual bound. -/
@[grind =]
theorem QCQP.objL_mccormickLeftEpigraph {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n)
    (α : ℝ) :
    objL (P.mccormickLeftEpigraph lb ub i) (epigraphCost n) α =
      P.mccormickMinVal lb (branchUpperBound ub i α) := by
  rw [objL_apply, QCQP.mccormickLeftEpigraph_def, minVal_mccormickEpigraphSet_eq]

/-- `objR` on `P.mccormickRightEpigraph lb ub i` equals the right-child McCormick LP dual bound. -/
@[grind =]
theorem QCQP.objR_mccormickRightEpigraph {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n)
    (α : ℝ) :
    objR (P.mccormickRightEpigraph lb ub i) (epigraphCost n) α =
      P.mccormickMinVal (branchLowerBound lb i α) ub := by
  rw [objR_apply, QCQP.mccormickRightEpigraph_def, minVal_mccormickEpigraphSet_eq]

/-- `(n + 1)`-coordinate left-child epigraph relaxation family acting via rebuilt McCormick
relaxations on original decision coordinates `i.castSucc`. -/
def QCQP.epigraphLeftRelax {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    Fin (n + 1) → ℝ → Set (Fin (n + 1) → ℝ) :=
  Fin.lastCases
    (fun α ↦ P.mccormickEpigraphSet lb ub ∩ leftHalfspace (Fin.last n) α)
    (P.mccormickLeftEpigraph lb ub)

/-- `(n + 1)`-coordinate right-child epigraph relaxation family acting via rebuilt McCormick
relaxations on original decision coordinates `i.castSucc`. -/
def QCQP.epigraphRightRelax {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    Fin (n + 1) → ℝ → Set (Fin (n + 1) → ℝ) :=
  Fin.lastCases
    (fun α ↦ P.mccormickEpigraphSet lb ub ∩ rightHalfspace (Fin.last n) α)
    (P.mccormickRightEpigraph lb ub)

/-- Unfolding equation for `QCQP.epigraphLeftRelax`. -/
theorem QCQP.epigraphLeftRelax_def {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    P.epigraphLeftRelax lb ub =
      Fin.lastCases (fun α ↦ P.mccormickEpigraphSet lb ub ∩ leftHalfspace (Fin.last n) α)
        (P.mccormickLeftEpigraph lb ub) := rfl

/-- Unfolding equation for `QCQP.epigraphRightRelax`. -/
theorem QCQP.epigraphRightRelax_def {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    P.epigraphRightRelax lb ub =
      Fin.lastCases (fun α ↦ P.mccormickEpigraphSet lb ub ∩ rightHalfspace (Fin.last n) α)
        (P.mccormickRightEpigraph lb ub) := rfl

/-- Evaluation of `P.epigraphLeftRelax lb ub` on original coordinate `i.castSucc`. -/
@[simp, grind =]
theorem QCQP.epigraphLeftRelax_castSucc {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n) :
    P.epigraphLeftRelax lb ub i.castSucc = P.mccormickLeftEpigraph lb ub i := by
  rw [QCQP.epigraphLeftRelax_def]; dsimp only; rw [Fin.lastCases_castSucc]

/-- Evaluation of `P.epigraphLeftRelax lb ub` on auxiliary coordinate `Fin.last n`. -/
@[simp, grind =]
theorem QCQP.epigraphLeftRelax_last {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    P.epigraphLeftRelax lb ub (Fin.last n) =
      fun α ↦ P.mccormickEpigraphSet lb ub ∩ leftHalfspace (Fin.last n) α := by
  rw [QCQP.epigraphLeftRelax_def]; dsimp only; rw [Fin.lastCases_last]

/-- Evaluation of `P.epigraphRightRelax lb ub` on original coordinate `i.castSucc`. -/
@[simp, grind =]
theorem QCQP.epigraphRightRelax_castSucc {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n) :
    P.epigraphRightRelax lb ub i.castSucc = P.mccormickRightEpigraph lb ub i := by
  rw [QCQP.epigraphRightRelax_def]; dsimp only; rw [Fin.lastCases_castSucc]

/-- Evaluation of `P.epigraphRightRelax lb ub` on auxiliary coordinate `Fin.last n`. -/
@[simp, grind =]
theorem QCQP.epigraphRightRelax_last {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) :
    P.epigraphRightRelax lb ub (Fin.last n) =
      fun α ↦ P.mccormickEpigraphSet lb ub ∩ rightHalfspace (Fin.last n) α := by
  rw [QCQP.epigraphRightRelax_def]; dsimp only; rw [Fin.lastCases_last]

/-- Every coordinate of `P.epigraphLeftRelax lb ub` relaxes `epigraphLift P.obj` intersected with
`leftHalfspace j α`. -/
theorem QCQP.epigraphLift_inter_leftHalfspace_subset_epigraphLeftRelax {n m : ℕ} (P : QCQP n m)
    (lb ub : Fin n → ℝ) (j : Fin (n + 1)) (α : ℝ) :
    epigraphLift P.obj (P.feasibleSet lb ub) ∩ leftHalfspace j α ⊆
      P.epigraphLeftRelax lb ub j α := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [QCQP.epigraphLeftRelax_last]
    exact Set.inter_subset_inter_left _
      (epigraphLift_feasibleSet_subset_mccormickEpigraphSet P lb ub)
  · rw [QCQP.epigraphLeftRelax_castSucc, QCQP.mccormickLeftEpigraph_def]
    exact epigraphLift_inter_leftHalfspace_subset_mccormickEpigraphSet P lb ub i α

/-- Every coordinate of `P.epigraphRightRelax lb ub` relaxes `epigraphLift P.obj` intersected with
`rightHalfspace j α`. -/
theorem QCQP.epigraphLift_inter_rightHalfspace_subset_epigraphRightRelax {n m : ℕ} (P : QCQP n m)
    (lb ub : Fin n → ℝ) (j : Fin (n + 1)) (α : ℝ) :
    epigraphLift P.obj (P.feasibleSet lb ub) ∩ rightHalfspace j α ⊆
      P.epigraphRightRelax lb ub j α := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [QCQP.epigraphRightRelax_last]
    exact Set.inter_subset_inter_left _
      (epigraphLift_feasibleSet_subset_mccormickEpigraphSet P lb ub)
  · rw [QCQP.epigraphRightRelax_castSucc, QCQP.mccormickRightEpigraph_def]
    exact epigraphLift_inter_rightHalfspace_subset_mccormickEpigraphSet P lb ub i α

/-! ### QCQP per-variable binary search and node-level Extreme Strong Branching -/

/-- Directional left and right binary search for original QCQP variable `i : Fin n` over
`[lb i, ub i]`, evaluating child McCormick LP relaxations against `objUb` for `iterMax` steps. -/
noncomputable def QCQP.variableSearch {n m : ℕ} (P : QCQP n m) (objUb : ℝ) (iterMax : ℕ)
    (lb ub : Fin n → ℝ) (i : Fin n) : VariableSearchResult :=
  runVariableSearch (P.epigraphLeftRelax lb ub) (P.epigraphRightRelax lb ub)
    (epigraphCost n) objUb iterMax (Fin.snoc lb 0) (Fin.snoc ub 0) i.castSucc

/-- Unfolding equation for `QCQP.variableSearch`. -/
theorem QCQP.variableSearch_def {n m : ℕ} (P : QCQP n m) (objUb : ℝ) (iterMax : ℕ)
    (lb ub : Fin n → ℝ) (i : Fin n) :
    P.variableSearch objUb iterMax lb ub i =
      runVariableSearch (P.epigraphLeftRelax lb ub) (P.epigraphRightRelax lb ub)
        (epigraphCost n) objUb iterMax (Fin.snoc lb 0) (Fin.snoc ub 0) i.castSucc := rfl

/-- Terminal left binary-search state of `P.variableSearch`. -/
@[simp, grind =]
theorem QCQP.variableSearch_leftState {n m : ℕ} (P : QCQP n m) (objUb : ℝ) (iterMax : ℕ)
    (lb ub : Fin n → ℝ) (i : Fin n) :
    (P.variableSearch objUb iterMax lb ub i).leftState =
      binarySearchIter (P.mccormickLeftEpigraph lb ub i) (epigraphCost n) objUb iterMax
        (initLeftState (lb i) (ub i)) := by
  rw [QCQP.variableSearch_def, runVariableSearch_leftState, Fin.snoc_castSucc, Fin.snoc_castSucc,
    QCQP.epigraphLeftRelax_castSucc]

/-- Terminal right binary-search state of `P.variableSearch`. -/
@[simp, grind =]
theorem QCQP.variableSearch_rightState {n m : ℕ} (P : QCQP n m) (objUb : ℝ) (iterMax : ℕ)
    (lb ub : Fin n → ℝ) (i : Fin n) :
    (P.variableSearch objUb iterMax lb ub i).rightState =
      binarySearchIter (P.mccormickRightEpigraph lb ub i) (epigraphCost n) objUb iterMax
        (initRightState (lb i) (ub i)) := by
  rw [QCQP.variableSearch_def, runVariableSearch_rightState, Fin.snoc_castSucc, Fin.snoc_castSucc,
    QCQP.epigraphRightRelax_castSucc]

/-- Tightened lower bound of `P.variableSearch` for variable `i`. -/
@[simp, grind =]
theorem QCQP.variableSearch_lbTight {n m : ℕ} (P : QCQP n m) (objUb : ℝ) (iterMax : ℕ)
    (lb ub : Fin n → ℝ) (i : Fin n) :
    (P.variableSearch objUb iterMax lb ub i).lbTight =
      (binarySearchIter (P.mccormickLeftEpigraph lb ub i) (epigraphCost n) objUb iterMax
        (initLeftState (lb i) (ub i))).bBar := by
  rw [QCQP.variableSearch_def, runVariableSearch_lbTight, Fin.snoc_castSucc, Fin.snoc_castSucc,
    QCQP.epigraphLeftRelax_castSucc]

/-- Tightened upper bound of `P.variableSearch` for variable `i`. -/
@[simp, grind =]
theorem QCQP.variableSearch_ubTight {n m : ℕ} (P : QCQP n m) (objUb : ℝ) (iterMax : ℕ)
    (lb ub : Fin n → ℝ) (i : Fin n) :
    (P.variableSearch objUb iterMax lb ub i).ubTight =
      (binarySearchIter (P.mccormickRightEpigraph lb ub i) (epigraphCost n) objUb iterMax
        (initRightState (lb i) (ub i))).bBar := by
  rw [QCQP.variableSearch_def, runVariableSearch_ubTight, Fin.snoc_castSucc, Fin.snoc_castSucc,
    QCQP.epigraphRightRelax_castSucc]

/-- Left-child objective values evaluated by `P.variableSearch` equal the exact left-branch
McCormick LP dual bounds `P.mccormickMinVal lb (branchUpperBound ub i α)`. -/
theorem QCQP.variableSearch_objL_eq {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n)
    (α : ℝ) :
    objL (P.epigraphLeftRelax lb ub i.castSucc) (epigraphCost n) α =
      P.mccormickMinVal lb (branchUpperBound ub i α) := by
  rw [QCQP.epigraphLeftRelax_castSucc, QCQP.objL_mccormickLeftEpigraph]

/-- Right-child objective values evaluated by `P.variableSearch` equal the exact right-branch
McCormick LP dual bounds `P.mccormickMinVal (branchLowerBound lb i α) ub`. -/
theorem QCQP.variableSearch_objR_eq {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ) (i : Fin n)
    (α : ℝ) :
    objR (P.epigraphRightRelax lb ub i.castSucc) (epigraphCost n) α =
      P.mccormickMinVal (branchLowerBound lb i α) ub := by
  rw [QCQP.epigraphRightRelax_castSucc, QCQP.objR_mccormickRightEpigraph]

/-- Candidate thresholds produced by `P.variableSearch` lie in `Set.Icc (lb i) (ub i)` when
`lb i ≤ ub i`. -/
theorem QCQP.variableSearch_candidates_mem_Icc {n m : ℕ} (P : QCQP n m) (objUb : ℝ) (iterMax : ℕ)
    {lb ub : Fin n → ℝ} {i : Fin n} (hlu : lb i ≤ ub i) :
    ∀ α ∈ (P.variableSearch objUb iterMax lb ub i).candidatePoints,
      α ∈ Set.Icc (lb i) (ub i) := by
  have hlu' : (@Fin.snoc n (fun _ ↦ ℝ) lb 0) i.castSucc ≤
      (@Fin.snoc n (fun _ ↦ ℝ) ub 0) i.castSucc := by simpa using hlu
  simpa [QCQP.variableSearch_def] using
    runVariableSearch_candidates_mem_Icc (P.epigraphLeftRelax lb ub) (P.epigraphRightRelax lb ub)
      (epigraphCost n) objUb iterMax hlu'

/-- Candidate thresholds produced by `P.variableSearch` lie in `Set.Ioo (lb i) (ub i)` when
`lb i < ub i`. -/
theorem QCQP.variableSearch_candidates_mem_Ioo {n m : ℕ} (P : QCQP n m) (objUb : ℝ) (iterMax : ℕ)
    {lb ub : Fin n → ℝ} {i : Fin n} (hlu : lb i < ub i) :
    ∀ α ∈ (P.variableSearch objUb iterMax lb ub i).candidatePoints,
      α ∈ Set.Ioo (lb i) (ub i) := by
  have hlu' : (@Fin.snoc n (fun _ ↦ ℝ) lb 0) i.castSucc <
      (@Fin.snoc n (fun _ ↦ ℝ) ub 0) i.castSucc := by simpa using hlu
  simpa [QCQP.variableSearch_def] using
    runVariableSearch_candidates_mem_Ioo (P.epigraphLeftRelax lb ub) (P.epigraphRightRelax lb ub)
      (epigraphCost n) objUb iterMax hlu'

private theorem exists_epigraphLift_of_feasible {n m : ℕ} {P : QCQP n m} {lb ub : Fin n → ℝ}
    {objUb : ℝ} (hFeas : ∃ x ∈ P.feasibleSet lb ub, P.obj x ≤ objUb) :
    ∃ xt ∈ epigraphLift P.obj (P.feasibleSet lb ub),
      linearObj (epigraphCost n) xt ≤ objUb := by
  obtain ⟨x, hx, hObj⟩ := hFeas
  refine ⟨Fin.snoc x (P.obj x), ?_, ?_⟩
  · rw [mem_epigraphLift_iff]; exact ⟨by convert hx using 1; ext j; simp, by simp⟩
  · rw [linearObj_epigraphCost]; simpa using hObj

/-- Initial-midpoint retention for QCQP binary search when `1 ≤ iterMax` and an
incumbent-competitive feasible point exists on `[lb, ub]`. -/
theorem QCQP.midpoint_mem_candidatePoints_of_feasible {n m : ℕ} (P : QCQP n m) {objUb : ℝ}
    {iterMax : ℕ} {lb ub : Fin n → ℝ} {i : Fin n} (hIter : 1 ≤ iterMax)
    (hFeas : ∃ x ∈ P.feasibleSet lb ub, P.obj x ≤ objUb) :
    (lb i + ub i) / 2 ∈ (P.variableSearch objUb iterMax lb ub i).candidatePoints := by
  have hMid := Papers.arxiv_2510_20650.midpoint_mem_candidatePoints_of_feasible
    (P_k := epigraphLift P.obj (P.feasibleSet lb ub))
    (R_L := P.epigraphLeftRelax lb ub) (R_R := P.epigraphRightRelax lb ub)
    (c := epigraphCost n) (objUb := objUb) (iterMax := iterMax)
    (lb := Fin.snoc lb 0) (ub := Fin.snoc ub 0) (i := i.castSucc) hIter
    (P.epigraphLift_inter_leftHalfspace_subset_epigraphLeftRelax lb ub i.castSucc _)
    (P.epigraphLift_inter_rightHalfspace_subset_epigraphRightRelax lb ub i.castSucc _)
    (exists_epigraphLift_of_feasible hFeas)
  simpa [QCQP.variableSearch_def] using hMid

/-- Candidate non-emptiness for QCQP binary search when `1 ≤ iterMax` and an incumbent-competitive
feasible solution exists in `P.feasibleSet lb ub`. -/
theorem QCQP.candidatePoints_nonempty_of_feasible {n m : ℕ} (P : QCQP n m) {objUb : ℝ}
    {iterMax : ℕ} {lb ub : Fin n → ℝ} {i : Fin n} (hIter : 1 ≤ iterMax)
    (hFeas : ∃ x ∈ P.feasibleSet lb ub, P.obj x ≤ objUb) :
    (P.variableSearch objUb iterMax lb ub i).candidatePoints.Nonempty :=
  ⟨(lb i + ub i) / 2, P.midpoint_mem_candidatePoints_of_feasible hIter hFeas⟩

/-- Cached product branching score at candidate threshold `α` for original QCQP variable `i`. -/
noncomputable def QCQP.evalCandidateScore {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ)
    (objp ε : ℝ) (i : Fin n) (res : VariableSearchResult) (α : ℝ) : EReal :=
  Papers.arxiv_2510_20650.evalCandidateScore res.leftState.cache res.rightState.cache
    (P.mccormickLeftEpigraph lb ub i) (P.mccormickRightEpigraph lb ub i) (epigraphCost n) objp ε α

/-- Unfolding equation for `QCQP.evalCandidateScore`. -/
theorem QCQP.evalCandidateScore_def {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ)
    (objp ε : ℝ) (i : Fin n) (res : VariableSearchResult) (α : ℝ) :
    P.evalCandidateScore lb ub objp ε i res α =
      Papers.arxiv_2510_20650.evalCandidateScore res.leftState.cache res.rightState.cache
        (P.mccormickLeftEpigraph lb ub i) (P.mccormickRightEpigraph lb ub i)
        (epigraphCost n) objp ε α := rfl

/-- On `P.variableSearch`, `P.evalCandidateScore` equals the product branching score of the exact
left and right McCormick LP child dual bounds. -/
theorem QCQP.variableSearch_evalCandidateScore_eq {n m : ℕ} (P : QCQP n m)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    P.evalCandidateScore lb ub objp ε i (P.variableSearch objUb iterMax lb ub i) α =
      branchingScore objp ε
        (P.mccormickMinVal lb (branchUpperBound ub i α))
        (P.mccormickMinVal (branchLowerBound lb i α) ub) := by
  rw [QCQP.evalCandidateScore_def, QCQP.variableSearch_leftState, QCQP.variableSearch_rightState]
  have hCacheL := (binarySearchIter_cache_sound (P.mccormickLeftEpigraph lb ub i) (epigraphCost n)
    objUb iterMax (initLeftState_candidates (lb i) (ub i)) (initLeftState_cache (lb i) (ub i))).1
  have hCacheR := (binarySearchIter_cache_sound (P.mccormickRightEpigraph lb ub i) (epigraphCost n)
    objUb iterMax (initRightState_candidates (lb i) (ub i)) (initRightState_cache (lb i) (ub i))).1
  rw [evalCandidateScore_eq_branchingScore
    (fun β v hv ↦ (hCacheL β v hv).1) (fun β v hv ↦ (hCacheR β v hv).1),
    QCQP.objL_mccormickLeftEpigraph, QCQP.objR_mccormickRightEpigraph]

/-- Evaluates all candidate branching thresholds in `res.candidatePoints` (sorted in non-decreasing
order) for QCQP variable `i : Fin n`, updating `sel : BranchSelection n`. -/
noncomputable def QCQP.selectVariableCandidates {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ)
    (objp ε : ℝ) (i : Fin n) (res : VariableSearchResult) (sel : BranchSelection n) :
    BranchSelection n :=
  (res.candidatePoints.sort (· ≤ ·)).foldl
    (fun acc α ↦ branchScoreUpdate acc i α (P.evalCandidateScore lb ub objp ε i res α)) sel

/-- Unfolding equation for `QCQP.selectVariableCandidates`. -/
theorem QCQP.selectVariableCandidates_def {n m : ℕ} (P : QCQP n m) (lb ub : Fin n → ℝ)
    (objp ε : ℝ) (i : Fin n) (res : VariableSearchResult) (sel : BranchSelection n) :
    P.selectVariableCandidates lb ub objp ε i res sel =
      (res.candidatePoints.sort (· ≤ ·)).foldl
        (fun acc α ↦ branchScoreUpdate acc i α (P.evalCandidateScore lb ub objp ε i res α)) sel :=
  rfl

/-- Node-level Extreme Strong Branching for a general `QCQP n m`: searches across all `n` decision
variables `i : Fin n`, tightens bounds, and selects the score-maximizing variable and threshold. -/
noncomputable def QCQP.extremeStrongBranching {n m : ℕ} (P : QCQP n m)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) : ExtremeStrongBranchingOutput n :=
  let varResults := fun i ↦ P.variableSearch objUb iterMax lb ub i
  { lbTight := fun i ↦ (varResults i).lbTight
    ubTight := fun i ↦ (varResults i).ubTight
    selection := (List.finRange n).foldl
      (fun acc i ↦ P.selectVariableCandidates lb ub objp ε i (varResults i) acc)
      (initBranchSelection n) }

/-- Unfolding equation for `QCQP.extremeStrongBranching`. -/
theorem QCQP.extremeStrongBranching_def {n m : ℕ} (P : QCQP n m)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) :
    P.extremeStrongBranching objUb objp ε iterMax lb ub =
      let varResults := fun i ↦ P.variableSearch objUb iterMax lb ub i
      { lbTight := fun i ↦ (varResults i).lbTight
        ubTight := fun i ↦ (varResults i).ubTight
        selection := (List.finRange n).foldl
          (fun acc i ↦ P.selectVariableCandidates lb ub objp ε i (varResults i) acc)
          (initBranchSelection n) } := rfl

/-- Coordinate evaluation of `lbTight` for `QCQP.extremeStrongBranching`. -/
@[simp, grind =]
theorem QCQP.extremeStrongBranching_lbTight {n m : ℕ} (P : QCQP n m)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) :
    (P.extremeStrongBranching objUb objp ε iterMax lb ub).lbTight i =
      (P.variableSearch objUb iterMax lb ub i).lbTight := rfl

/-- Coordinate evaluation of `ubTight` for `QCQP.extremeStrongBranching`. -/
@[simp, grind =]
theorem QCQP.extremeStrongBranching_ubTight {n m : ℕ} (P : QCQP n m)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) :
    (P.extremeStrongBranching objUb objp ε iterMax lb ub).ubTight i =
      (P.variableSearch objUb iterMax lb ub i).ubTight := rfl

/-! ### Exact compatibility on linear QCQPs and unconditional QCQP ESB theorems -/

private theorem binarySearchIter_congr_val {N₁ N₂ : ℕ}
    {R₁ : ℝ → Set (Fin N₁ → ℝ)} {c₁ : Fin N₁ → ℝ}
    {R₂ : ℝ → Set (Fin N₂ → ℝ)} {c₂ : Fin N₂ → ℝ}
    (hEq : ∀ α, minVal (linearObj c₁) (R₁ α) = minVal (linearObj c₂) (R₂ α))
    (objUb : ℝ) (k : ℕ) (s : BinarySearchState) :
    binarySearchIter R₁ c₁ objUb k s = binarySearchIter R₂ c₂ objUb k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [binarySearchIter_succ, binarySearchIter_succ, ih,
        binarySearchStep_def, binarySearchStep_def]
      dsimp only; rw [hEq (midpointVal (binarySearchIter R₂ c₂ objUb k s))]

/-- On any linear QCQP (`P.Q0 = 0` and `∀ k, P.Q k = 0`), `P.extremeStrongBranching` coincides
identically with `extremeStrongBranching` on `P.feasibleSet lb ub ∩ leftHalfspace i α` and
`P.feasibleSet lb ub ∩ rightHalfspace i α` with linear cost `P.p0`. -/
theorem QCQP.extremeStrongBranching_eq_of_linear {n m : ℕ} {P : QCQP n m}
    (hQ0 : P.Q0 = 0) (hQ : ∀ k, P.Q k = 0)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) :
    P.extremeStrongBranching objUb objp ε iterMax lb ub =
      Papers.arxiv_2510_20650.extremeStrongBranching
        (fun i α ↦ P.feasibleSet lb ub ∩ leftHalfspace i α)
        (fun i α ↦ P.feasibleSet lb ub ∩ rightHalfspace i α)
        P.p0 objUb objp ε iterMax lb ub := by
  let R_L : Fin n → ℝ → Set (Fin n → ℝ) := fun i α ↦ P.feasibleSet lb ub ∩ leftHalfspace i α
  let R_R : Fin n → ℝ → Set (Fin n → ℝ) := fun i α ↦ P.feasibleSet lb ub ∩ rightHalfspace i α
  have hValL : ∀ i α,
      minVal (linearObj (epigraphCost n)) (P.mccormickLeftEpigraph lb ub i α) =
        minVal (linearObj P.p0) (R_L i α) := fun i α ↦ by
    rw [QCQP.mccormickLeftEpigraph_def, minVal_mccormickEpigraphSet_eq,
      (P.mccormickMinVal_eq_minObjVal_of_linear hQ0 hQ lb (branchUpperBound ub i α)).2]
    dsimp only [R_L]; rw [feasibleSet_inter_leftHalfspace_eq]
  have hValR : ∀ i α,
      minVal (linearObj (epigraphCost n)) (P.mccormickRightEpigraph lb ub i α) =
        minVal (linearObj P.p0) (R_R i α) := fun i α ↦ by
    rw [QCQP.mccormickRightEpigraph_def, minVal_mccormickEpigraphSet_eq,
      (P.mccormickMinVal_eq_minObjVal_of_linear hQ0 hQ (branchLowerBound lb i α) ub).2]
    dsimp only [R_R]; rw [feasibleSet_inter_rightHalfspace_eq]
  have hRes : ∀ i, P.variableSearch objUb iterMax lb ub i =
      runVariableSearch R_L R_R P.p0 objUb iterMax lb ub i := fun i ↦ by
    refine VariableSearchResult.ext ?_ ?_ ?_ ?_
    · rw [QCQP.variableSearch_lbTight, runVariableSearch_lbTight,
        binarySearchIter_congr_val (hValL i)]
    · rw [QCQP.variableSearch_ubTight, runVariableSearch_ubTight,
        binarySearchIter_congr_val (hValR i)]
    · rw [QCQP.variableSearch_leftState, runVariableSearch_leftState,
        binarySearchIter_congr_val (hValL i)]
    · rw [QCQP.variableSearch_rightState, runVariableSearch_rightState,
        binarySearchIter_congr_val (hValR i)]
  rw [QCQP.extremeStrongBranching_def, Papers.arxiv_2510_20650.extremeStrongBranching_def]
  dsimp only; congr 1
  · funext i; exact congrArg VariableSearchResult.lbTight (hRes i)
  · funext i; exact congrArg VariableSearchResult.ubTight (hRes i)
  · congr 1; funext acc j
    have hResJ : P.variableSearch objUb iterMax lb ub j =
        runVariableSearch R_L R_R P.p0 objUb iterMax lb ub j := hRes j
    rw [hResJ, QCQP.selectVariableCandidates_def, selectFromVariableSearch_def,
      evalVariableCandidates_def]
    congr 1; funext sel α; congr 1
    rw [QCQP.evalCandidateScore_def,
      Papers.arxiv_2510_20650.evalCandidateScore_def,
      Papers.arxiv_2510_20650.evalCandidateScore_def,
      cachedOrSolve_def, cachedOrSolve_def, cachedOrSolve_def, cachedOrSolve_def,
      hValL j α, hValR j α]

/-- Box-shrinking property of `QCQP.extremeStrongBranching` whenever `∀ i, lb i ≤ ub i`. -/
theorem QCQP.extremeStrongBranching_tight_subset_box {n m : ℕ} (P : QCQP n m)
    (objUb objp ε : ℝ) (iterMax : ℕ) {lb ub : Fin n → ℝ} (hBox : ∀ i, lb i ≤ ub i) :
    let out := P.extremeStrongBranching objUb objp ε iterMax lb ub
    ∀ i, lb i ≤ out.lbTight i ∧ out.ubTight i ≤ ub i := fun i ↦ by
  rw [QCQP.extremeStrongBranching_lbTight, QCQP.extremeStrongBranching_ubTight,
    QCQP.variableSearch_lbTight, QCQP.variableSearch_ubTight]
  exact ⟨(leftBinarySearch_bounds (P.mccormickLeftEpigraph lb ub i) (epigraphCost n) objUb
      (hBox i) iterMax).2.2.2.1,
    (rightBinarySearch_bounds (P.mccormickRightEpigraph lb ub i) (epigraphCost n) objUb
      (hBox i) iterMax).2.2.2.2.1⟩

/-- Unconditional QCQP bound-tightening soundness: for every `P : QCQP n m` and every feasible
solution `x ∈ P.feasibleSet lb ub` with `P.obj x ≤ objUb`, `P.extremeStrongBranching` keeps `x`
inside `[out.lbTight, out.ubTight] ⊆ [lb, ub]`. -/
theorem QCQP.extremeStrongBranching_bounds_sound {n m : ℕ} (P : QCQP n m)
    {objUb : ℝ} (objp ε : ℝ) (iterMax : ℕ) {lb ub x : Fin n → ℝ}
    (hx : x ∈ P.feasibleSet lb ub) (hObj : P.obj x ≤ objUb) :
    let out := P.extremeStrongBranching objUb objp ε iterMax lb ub
    ∀ i, (out.lbTight i ≤ x i ∧ x i ≤ out.ubTight i) ∧
      (lb i ≤ out.lbTight i ∧ out.ubTight i ≤ ub i) := by
  intro out i
  have hxBox : lb i ≤ x i ∧ x i ≤ ub i := mem_boxSet_iff.mp (mem_feasibleSet_iff.mp hx).1 i
  have hlu : lb i ≤ ub i := hxBox.1.trans hxBox.2
  let xt : Fin (n + 1) → ℝ := Fin.snoc x (P.obj x)
  have hxtMem : xt ∈ epigraphLift P.obj (P.feasibleSet lb ub) := by
    rw [mem_epigraphLift_iff]; exact ⟨by convert hx using 1; ext j; simp [xt], by simp [xt]⟩
  have hxtCoord : xt i.castSucc = x i := by simp [xt]
  have hxtCost : linearObj (epigraphCost n) xt ≤ objUb := by
    rw [linearObj_epigraphCost]; simpa [xt] using hObj
  rw [QCQP.extremeStrongBranching_lbTight, QCQP.extremeStrongBranching_ubTight,
    QCQP.variableSearch_lbTight, QCQP.variableSearch_ubTight]
  refine ⟨⟨?_, ?_⟩,
    (leftBinarySearch_bounds (P.mccormickLeftEpigraph lb ub i) (epigraphCost n) objUb
      hlu iterMax).2.2.2.1,
    (rightBinarySearch_bounds (P.mccormickRightEpigraph lb ub i) (epigraphCost n) objUb
      hlu iterMax).2.2.2.2.1⟩
  · rw [← hxtCoord]
    exact leftBinarySearch_bBar_le (ub i)
      (fun α ↦ epigraphLift_inter_leftHalfspace_subset_mccormickEpigraphSet P lb ub i α)
      hxtMem (hxtCoord.symm ▸ hxBox.1) hxtCost iterMax
  · rw [← hxtCoord]
    exact le_rightBinarySearch_bBar (lb i)
      (fun α ↦ epigraphLift_inter_rightHalfspace_subset_mccormickEpigraphSet P lb ub i α)
      hxtMem (hxtCoord.symm ▸ hxBox.2) hxtCost iterMax

/-- Every feasible point `x ∈ P.feasibleSet lb ub` with `P.obj x ≤ objUb` remains feasible on
`[out.lbTight, out.ubTight]`. -/
theorem QCQP.mem_feasibleSet_extremeStrongBranching {n m : ℕ} (P : QCQP n m)
    {objUb : ℝ} (objp ε : ℝ) (iterMax : ℕ) {lb ub x : Fin n → ℝ}
    (hx : x ∈ P.feasibleSet lb ub) (hObj : P.obj x ≤ objUb) :
    let out := P.extremeStrongBranching objUb objp ε iterMax lb ub
    x ∈ P.feasibleSet out.lbTight out.ubTight := by
  intro out
  rw [mem_feasibleSet_iff, mem_boxSet_iff]
  exact ⟨fun i ↦ (P.extremeStrongBranching_bounds_sound objp ε iterMax hx hObj i).1,
    (mem_feasibleSet_iff.mp hx).2⟩

/-- Preservation of global QCQP minimizers under Extreme Strong Branching bound tightening: if
`objUb` upper-bounds a global feasible incumbent `xInc ∈ P.feasibleSet lbGlobal ubGlobal` and
`xStar ∈ P.feasibleSet lb ub` minimizes `P.obj` over `P.feasibleSet lbGlobal ubGlobal`, then
`xStar ∈ P.feasibleSet out.lbTight out.ubTight`. -/
theorem QCQP.extremeStrongBranching_preserves_global_minimizer {n m : ℕ} (P : QCQP n m)
    {objUb : ℝ} (objp ε : ℝ) (iterMax : ℕ) {lbGlobal ubGlobal lb ub xStar : Fin n → ℝ}
    (hInc : ∃ xInc ∈ P.feasibleSet lbGlobal ubGlobal, P.obj xInc ≤ objUb)
    (hxStar : xStar ∈ P.feasibleSet lb ub)
    (hMin : IsMinOn P.obj (P.feasibleSet lbGlobal ubGlobal) xStar) :
    let out := P.extremeStrongBranching objUb objp ε iterMax lb ub
    xStar ∈ P.feasibleSet out.lbTight out.ubTight := by
  obtain ⟨xInc, hxInc, hIncUb⟩ := hInc
  exact P.mem_feasibleSet_extremeStrongBranching objp ε iterMax hxStar ((hMin hxInc).trans hIncUb)

private theorem foldl_branchScoreUpdate_mono {n : ℕ} (scoreFn : ℝ → EReal) (i : Fin n)
    (sel : BranchSelection n) (αs : List ℝ) :
    sel.score ≤ (αs.foldl (fun acc α ↦ branchScoreUpdate acc i α (scoreFn α)) sel).score := by
  induction αs generalizing sel with
  | nil => exact le_rfl
  | cons α αs ih => exact (le_score_branchScoreUpdate_left sel i α (scoreFn α)).trans (ih _)

private theorem foldl_branchScoreUpdate_mem_le {n : ℕ} (scoreFn : ℝ → EReal) (i : Fin n)
    (sel : BranchSelection n) {αs : List ℝ} {α : ℝ} (hα : α ∈ αs) :
    scoreFn α ≤ (αs.foldl (fun acc β ↦ branchScoreUpdate acc i β (scoreFn β)) sel).score := by
  induction αs generalizing sel with
  | nil => cases hα
  | cons a αs ih =>
      rcases List.mem_cons.mp hα with rfl | hmem
      · exact (le_score_branchScoreUpdate_right sel i α (scoreFn α)).trans
          (foldl_branchScoreUpdate_mono scoreFn i _ αs)
      · exact ih _ hmem

private theorem foldl_branchScoreUpdate_provenance {n : ℕ} (scoreFn : ℝ → EReal) (i : Fin n)
    (sel : BranchSelection n) (αs : List ℝ) {Pred : BranchSelection n → Prop} (hInit : Pred sel)
    (hStep : ∀ α ∈ αs, Pred ⟨some i, α, scoreFn α⟩) :
    Pred (αs.foldl (fun acc α ↦ branchScoreUpdate acc i α (scoreFn α)) sel) := by
  induction αs generalizing sel with
  | nil => exact hInit
  | cons a αs ih =>
      dsimp only [List.foldl_cons]
      refine ih _ ?_ fun α hα ↦ hStep α (List.mem_cons_of_mem a hα)
      rw [branchScoreUpdate_def]; split_ifs
      · exact hStep a List.mem_cons_self
      · exact hInit

private theorem qcqp_foldl_selectVariableCandidates_dominates {n m : ℕ} (P : QCQP n m)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ)
    (is : List (Fin n)) (sel : BranchSelection n) :
    let varResults := fun j ↦ P.variableSearch objUb iterMax lb ub j
    let finalSel := is.foldl
      (fun acc j ↦ P.selectVariableCandidates lb ub objp ε j (varResults j) acc) sel
    sel.score ≤ finalSel.score ∧
      ∀ j ∈ is, ∀ α ∈ (varResults j).candidatePoints,
        branchingScore objp ε
          (P.mccormickMinVal lb (branchUpperBound ub j α))
          (P.mccormickMinVal (branchLowerBound lb j α) ub) ≤ finalSel.score := by
  induction is generalizing sel with
  | nil => exact ⟨le_rfl, fun _ hj ↦ absurd hj List.not_mem_nil⟩
  | cons i₀ is ih =>
      dsimp only [List.foldl_cons]
      let res₀ := P.variableSearch objUb iterMax lb ub i₀
      obtain ⟨hMono, hDom⟩ := ih (P.selectVariableCandidates lb ub objp ε i₀ res₀ sel)
      have hStepMono : sel.score ≤ (P.selectVariableCandidates lb ub objp ε i₀ res₀ sel).score := by
        rw [QCQP.selectVariableCandidates_def]; exact foldl_branchScoreUpdate_mono _ i₀ sel _
      refine ⟨hStepMono.trans hMono, fun j hj α hα ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjTl
      · rw [← P.variableSearch_evalCandidateScore_eq objUb objp ε iterMax lb ub j α]
        have hLe : P.evalCandidateScore lb ub objp ε j res₀ α ≤
            (P.selectVariableCandidates lb ub objp ε j res₀ sel).score := by
          rw [QCQP.selectVariableCandidates_def]
          exact foldl_branchScoreUpdate_mem_le _ j sel ((Finset.mem_sort (· ≤ ·)).mpr hα)
        exact hLe.trans hMono
      · exact hDom j hjTl α hα

private theorem qcqp_foldl_selectVariableCandidates_provenance {n m : ℕ} (P : QCQP n m)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ)
    (is : List (Fin n)) (sel : BranchSelection n)
    (hInit : sel = initBranchSelection n ∨
      ∃ iStar : Fin n,
        sel.varIdx = some iStar ∧
        sel.alpha ∈ (P.variableSearch objUb iterMax lb ub iStar).candidatePoints ∧
        sel.score = branchingScore objp ε
          (P.mccormickMinVal lb (branchUpperBound ub iStar sel.alpha))
          (P.mccormickMinVal (branchLowerBound lb iStar sel.alpha) ub)) :
    let varResults := fun j ↦ P.variableSearch objUb iterMax lb ub j
    let finalSel := is.foldl
      (fun acc j ↦ P.selectVariableCandidates lb ub objp ε j (varResults j) acc) sel
    finalSel = initBranchSelection n ∨
      ∃ iStar : Fin n,
        finalSel.varIdx = some iStar ∧
        finalSel.alpha ∈ (P.variableSearch objUb iterMax lb ub iStar).candidatePoints ∧
        finalSel.score = branchingScore objp ε
          (P.mccormickMinVal lb (branchUpperBound ub iStar finalSel.alpha))
          (P.mccormickMinVal (branchLowerBound lb iStar finalSel.alpha) ub) := by
  induction is generalizing sel with
  | nil => exact hInit
  | cons i₀ is ih =>
      dsimp only [List.foldl_cons]; apply ih
      rw [QCQP.selectVariableCandidates_def]
      refine foldl_branchScoreUpdate_provenance
        (Pred := fun s ↦ s = initBranchSelection n ∨
          ∃ iStar : Fin n,
            s.varIdx = some iStar ∧
            s.alpha ∈ (P.variableSearch objUb iterMax lb ub iStar).candidatePoints ∧
            s.score = branchingScore objp ε
              (P.mccormickMinVal lb (branchUpperBound ub iStar s.alpha))
              (P.mccormickMinVal (branchLowerBound lb iStar s.alpha) ub))
        _ i₀ sel _ hInit fun α hαSort ↦ ?_
      exact Or.inr ⟨i₀, rfl, (Finset.mem_sort (· ≤ ·)).mp hαSort,
        P.variableSearch_evalCandidateScore_eq objUb objp ε iterMax lb ub i₀ α⟩

/-- When no decision variable generates an unpruned candidate point, `P.extremeStrongBranching`
returns `initBranchSelection n` (`varIdx = none`, `alpha = 0`, `score = ⊥`). -/
theorem QCQP.extremeStrongBranching_selection_of_candidates_empty {n m : ℕ} (P : QCQP n m)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ)
    (hEmpty : ∀ i, (P.variableSearch objUb iterMax lb ub i).candidatePoints = ∅) :
    (P.extremeStrongBranching objUb objp ε iterMax lb ub).selection = initBranchSelection n := by
  rw [QCQP.extremeStrongBranching_def]; dsimp only
  suffices ∀ (is : List (Fin n)) (sel : BranchSelection n),
      is.foldl (fun acc i ↦ P.selectVariableCandidates lb ub objp ε i
        (P.variableSearch objUb iterMax lb ub i) acc) sel = sel from
    this (List.finRange n) (initBranchSelection n)
  intro is sel; induction is generalizing sel with
  | nil => rfl
  | cons i₀ is ih =>
      rw [List.foldl_cons, QCQP.selectVariableCandidates_def, hEmpty i₀, Finset.sort_empty,
        List.foldl_nil, ih]

/-- Score-maximality theorem for `QCQP.extremeStrongBranching`: for `0 < ε`, whenever at least one
decision variable `i : Fin n` has a non-empty candidate set, `P.extremeStrongBranching` selects a
variable `iStar : Fin n` and explored threshold maximizing the McCormick product branching score. -/
theorem QCQP.extremeStrongBranching_score_maximal {n m : ℕ} (P : QCQP n m)
    (objUb objp : ℝ) {ε : ℝ} (iterMax : ℕ) (lb ub : Fin n → ℝ) (hε : 0 < ε)
    (hCand : ∃ i, (P.variableSearch objUb iterMax lb ub i).candidatePoints.Nonempty) :
    let out := P.extremeStrongBranching objUb objp ε iterMax lb ub
    ∃ iStar : Fin n,
      out.selection.varIdx = some iStar ∧
      out.selection.alpha ∈ (P.variableSearch objUb iterMax lb ub iStar).candidatePoints ∧
      out.selection.score = branchingScore objp ε
        (P.mccormickMinVal lb (branchUpperBound ub iStar out.selection.alpha))
        (P.mccormickMinVal (branchLowerBound lb iStar out.selection.alpha) ub) ∧
      ((ε ^ 2 : ℝ) : EReal) ≤ out.selection.score ∧
      ∀ (i : Fin n),
        ∀ α ∈ (P.variableSearch objUb iterMax lb ub i).candidatePoints,
          branchingScore objp ε
            (P.mccormickMinVal lb (branchUpperBound ub i α))
            (P.mccormickMinVal (branchLowerBound lb i α) ub) ≤ out.selection.score := by
  intro out
  have hDom := (qcqp_foldl_selectVariableCandidates_dominates P objUb objp ε iterMax lb ub
    (List.finRange n) (initBranchSelection n)).2
  have hProv := qcqp_foldl_selectVariableCandidates_provenance P objUb objp ε iterMax lb ub
    (List.finRange n) (initBranchSelection n) (Or.inl rfl)
  obtain ⟨i₀, α₀, hα₀⟩ := hCand
  have hScorePos : ((ε ^ 2 : ℝ) : EReal) ≤ out.selection.score :=
    (coe_sq_le_branchingScore hε _ _).trans (hDom i₀ (List.mem_finRange i₀) α₀ hα₀)
  rcases hProv with hInit | ⟨iStar, hVar, hAlpha, hScoreEq⟩
  · exfalso
    have hBot : out.selection.score = ⊥ := by
      change ((List.finRange n).foldl _ (initBranchSelection n)).score = ⊥
      rw [hInit, initBranchSelection_score]
    rw [hBot] at hScorePos; exact (EReal.bot_lt_coe (ε ^ 2)).not_ge hScorePos
  · exact ⟨iStar, hVar, hAlpha, hScoreEq, hScorePos,
      fun i α hα ↦ hDom i (List.mem_finRange i) α hα⟩

/-- End-to-end node theorem for unpruned QCQP Extreme Strong Branching: when `0 < n`,
`1 ≤ iterMax`, `0 < ε`, and `P.feasibleSet lb ub` contains a point `x` with `P.obj x ≤ objUb`,
`out := P.extremeStrongBranching objUb objp ε iterMax lb ub` yields a non-empty tightened sub-box,
preserves all incumbent-competitive feasible solutions, tightens the McCormick dual bound validly,
and selects a score-maximizing pair `(iStar, out.selection.alpha)`. -/
theorem QCQP.extremeStrongBranching_unpruned_complete {n m : ℕ} (P : QCQP n m)
    {objUb : ℝ} (objp : ℝ) {ε : ℝ} {iterMax : ℕ} {lb ub : Fin n → ℝ}
    (hn : 0 < n) (hIter : 1 ≤ iterMax) (hε : 0 < ε)
    (hFeas : ∃ x ∈ P.feasibleSet lb ub, P.obj x ≤ objUb) :
    let out := P.extremeStrongBranching objUb objp ε iterMax lb ub
    (∀ i, lb i ≤ out.lbTight i ∧ out.lbTight i ≤ out.ubTight i ∧ out.ubTight i ≤ ub i) ∧
    ({x ∈ P.feasibleSet lb ub | P.obj x ≤ objUb} ⊆ P.feasibleSet out.lbTight out.ubTight) ∧
    (P.mccormickMinVal lb ub ≤ P.mccormickMinVal out.lbTight out.ubTight ∧
      P.mccormickMinVal out.lbTight out.ubTight ≤
        minVal P.obj {x ∈ P.feasibleSet lb ub | P.obj x ≤ objUb}) ∧
    ∃ iStar : Fin n,
      out.selection.varIdx = some iStar ∧
      out.selection.alpha ∈ (P.variableSearch objUb iterMax lb ub iStar).candidatePoints ∧
      out.selection.alpha ∈ Set.Icc (lb iStar) (ub iStar) ∧
      out.selection.score = branchingScore objp ε
        (P.mccormickMinVal lb (branchUpperBound ub iStar out.selection.alpha))
        (P.mccormickMinVal (branchLowerBound lb iStar out.selection.alpha) ub) ∧
      ((ε ^ 2 : ℝ) : EReal) ≤ out.selection.score ∧
      ∀ (i : Fin n),
        ∀ α ∈ (P.variableSearch objUb iterMax lb ub i).candidatePoints,
          branchingScore objp ε
            (P.mccormickMinVal lb (branchUpperBound ub i α))
            (P.mccormickMinVal (branchLowerBound lb i α) ub) ≤ out.selection.score := by
  intro out
  obtain ⟨x₀, hx₀, hObj₀⟩ := hFeas
  have hB₀ := P.extremeStrongBranching_bounds_sound objp ε iterMax hx₀ hObj₀
  have hSubBox : ∀ i, lb i ≤ out.lbTight i ∧ out.lbTight i ≤ out.ubTight i ∧ out.ubTight i ≤ ub i :=
    fun i ↦ ⟨(hB₀ i).2.1, (hB₀ i).1.1.trans (hB₀ i).1.2, (hB₀ i).2.2⟩
  have hPres : {x ∈ P.feasibleSet lb ub | P.obj x ≤ objUb} ⊆
      P.feasibleSet out.lbTight out.ubTight :=
    fun _ hx ↦ P.mem_feasibleSet_extremeStrongBranching objp ε iterMax hx.1 hx.2
  have hDualImp : P.mccormickMinVal lb ub ≤ P.mccormickMinVal out.lbTight out.ubTight :=
    mccormickMinVal_anti_box P (fun i ↦ (hSubBox i).1) (fun i ↦ (hSubBox i).2.2)
  have hDualValid : P.mccormickMinVal out.lbTight out.ubTight ≤
      minVal P.obj {x ∈ P.feasibleSet lb ub | P.obj x ≤ objUb} :=
    (mccormickMinVal_le_minObjVal P out.lbTight out.ubTight).trans
      ((P.minObjVal_def _ _).trans_le (minVal_anti hPres))
  have hCand : ∃ i, (P.variableSearch objUb iterMax lb ub i).candidatePoints.Nonempty :=
    ⟨⟨0, hn⟩, P.candidatePoints_nonempty_of_feasible hIter ⟨x₀, hx₀, hObj₀⟩⟩
  obtain ⟨iStar, hVar, hAlphaCand, hScoreEq, hScorePos, hMax⟩ :=
    P.extremeStrongBranching_score_maximal objUb objp iterMax lb ub hε hCand
  have hluStar : lb iStar ≤ ub iStar := (hSubBox iStar).1.trans
    ((hSubBox iStar).2.1.trans (hSubBox iStar).2.2)
  exact ⟨hSubBox, hPres, ⟨hDualImp, hDualValid⟩, iStar, hVar, hAlphaCand,
    P.variableSearch_candidates_mem_Icc objUb iterMax hluStar out.selection.alpha hAlphaCand,
    hScoreEq, hScorePos, hMax⟩

/-! ### Spatial branch-and-bound tree nodes and ESB child splitting -/

/-- Node in a spatial branch-and-bound tree for an `n`-variable QCQP. -/
@[ext]
structure BnBNode (n : ℕ) where
  /-- Local coordinate lower bounds at this branch-and-bound node. -/
  lb : Fin n → ℝ
  /-- Local coordinate upper bounds at this branch-and-bound node. -/
  ub : Fin n → ℝ

/-- Local QCQP feasible region `P.feasibleSet node.lb node.ub` at `node`. -/
def BnBNode.feasibleSet {n m : ℕ} (P : QCQP n m) (node : BnBNode n) : Set (Fin n → ℝ) :=
  P.feasibleSet node.lb node.ub

/-- Unfolding equation for `BnBNode.feasibleSet`. -/
theorem BnBNode.feasibleSet_def {n m : ℕ} (P : QCQP n m) (node : BnBNode n) :
    node.feasibleSet P = P.feasibleSet node.lb node.ub := rfl

/-- Membership characterization for `node.feasibleSet P`. -/
@[simp, grind =]
theorem BnBNode.mem_feasibleSet_iff {n m : ℕ} {P : QCQP n m} {node : BnBNode n} {x : Fin n → ℝ} :
    x ∈ node.feasibleSet P ↔
      (∀ i, node.lb i ≤ x i ∧ x i ≤ node.ub i) ∧ ∀ k, P.constraintVal k x ≤ P.r k := by
  rw [BnBNode.feasibleSet_def, Papers.arxiv_2510_20650.mem_feasibleSet_iff, mem_boxSet_iff]

/-- Exact extended-real optimal QCQP value `P.minObjVal node.lb node.ub` at `node`. -/
noncomputable def BnBNode.minObjVal {n m : ℕ} (P : QCQP n m) (node : BnBNode n) : EReal :=
  P.minObjVal node.lb node.ub

/-- Unfolding equation for `BnBNode.minObjVal`. -/
theorem BnBNode.minObjVal_def {n m : ℕ} (P : QCQP n m) (node : BnBNode n) :
    node.minObjVal P = P.minObjVal node.lb node.ub := rfl

/-- McCormick LP relaxation dual lower bound `P.mccormickMinVal node.lb node.ub` at `node`. -/
noncomputable def BnBNode.dualBound {n m : ℕ} (P : QCQP n m) (node : BnBNode n) : EReal :=
  P.mccormickMinVal node.lb node.ub

/-- Unfolding equation for `BnBNode.dualBound`. -/
theorem BnBNode.dualBound_def {n m : ℕ} (P : QCQP n m) (node : BnBNode n) :
    node.dualBound P = P.mccormickMinVal node.lb node.ub := rfl

/-- Compactness of the McCormick polyhedron guarantees `node.dualBound P ≠ ⊥`. -/
theorem BnBNode.dualBound_ne_bot {n m : ℕ} (P : QCQP n m) (node : BnBNode n) :
    node.dualBound P ≠ ⊥ := by
  rw [BnBNode.dualBound_def, QCQP.mccormickMinVal_def]
  exact minVal_ne_bot_of_isCompact (isCompact_mccormickLiftedSet P node.lb node.ub)
    (continuous_mccormickObj P).continuousOn

/-- At every branch-and-bound node, `node.dualBound P` lower-bounds `node.minObjVal P`. -/
theorem BnBNode.dualBound_le_minObjVal {n m : ℕ} (P : QCQP n m) (node : BnBNode n) :
    node.dualBound P ≤ node.minObjVal P :=
  mccormickMinVal_le_minObjVal P node.lb node.ub

/-- Every feasible point `x ∈ node.feasibleSet P` upper-bounds `node.dualBound P`. -/
theorem BnBNode.dualBound_le_obj_of_mem {n m : ℕ} {P : QCQP n m} {node : BnBNode n}
    {x : Fin n → ℝ} (hx : x ∈ node.feasibleSet P) :
    node.dualBound P ≤ (P.obj x : EReal) := by
  refine (node.dualBound_le_minObjVal P).trans ?_
  rw [BnBNode.minObjVal_def, QCQP.minObjVal_def]; exact minVal_le_of_mem hx

/-- On a singleton node (`node.lb = node.ub`), `node.dualBound P = node.minObjVal P`. -/
theorem BnBNode.dualBound_eq_minObjVal_of_eq {n m : ℕ} (P : QCQP n m) {node : BnBNode n}
    (hEq : node.lb = node.ub) : node.dualBound P = node.minObjVal P := by
  rw [BnBNode.dualBound_def, BnBNode.minObjVal_def, ← hEq]
  exact mccormickMinVal_eq_minObjVal_of_eq P node.lb

/-- Tightening a node's coordinate bounds monotonically improves `dualBound`. -/
theorem BnBNode.dualBound_anti {n m : ℕ} (P : QCQP n m) {node₁ node₂ : BnBNode n}
    (hlb : ∀ i, node₂.lb i ≤ node₁.lb i) (hub : ∀ i, node₁.ub i ≤ node₂.ub i) :
    node₂.dualBound P ≤ node₁.dualBound P :=
  mccormickMinVal_anti_box P hlb hub

/-- Pair of left and right child nodes created when branching a spatial branch-and-bound node. -/
@[ext]
structure BnBChildPair (n : ℕ) where
  /-- Left child node (`x_i ≤ α` on tightened bounds). -/
  left : BnBNode n
  /-- Right child node (`x_i ≥ α` on tightened bounds). -/
  right : BnBNode n

/-- Left child node `⟨lbT, branchUpperBound ubT i α⟩` on tightened bounds `(lbT, ubT)`. -/
def leftChildNode {n : ℕ} (lbT ubT : Fin n → ℝ) (i : Fin n) (α : ℝ) : BnBNode n :=
  { lb := lbT, ub := branchUpperBound ubT i α }

/-- Right child node `⟨branchLowerBound lbT i α, ubT⟩` on tightened bounds `(lbT, ubT)`. -/
def rightChildNode {n : ℕ} (lbT ubT : Fin n → ℝ) (i : Fin n) (α : ℝ) : BnBNode n :=
  { lb := branchLowerBound lbT i α, ub := ubT }

/-- Unfolding equation for `leftChildNode`. -/
theorem leftChildNode_def {n : ℕ} (lbT ubT : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    leftChildNode lbT ubT i α = ⟨lbT, branchUpperBound ubT i α⟩ := rfl

/-- Unfolding equation for `rightChildNode`. -/
theorem rightChildNode_def {n : ℕ} (lbT ubT : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    rightChildNode lbT ubT i α = ⟨branchLowerBound lbT i α, ubT⟩ := rfl

/-- Lower-bound projection of `leftChildNode`. -/
@[simp, grind =] theorem leftChildNode_lb {n : ℕ} (lbT ubT : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    (leftChildNode lbT ubT i α).lb = lbT := rfl
/-- Upper-bound projection of `leftChildNode`. -/
@[simp, grind =] theorem leftChildNode_ub {n : ℕ} (lbT ubT : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    (leftChildNode lbT ubT i α).ub = branchUpperBound ubT i α := rfl
/-- Lower-bound projection of `rightChildNode`. -/
@[simp, grind =] theorem rightChildNode_lb {n : ℕ} (lbT ubT : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    (rightChildNode lbT ubT i α).lb = branchLowerBound lbT i α := rfl
/-- Upper-bound projection of `rightChildNode`. -/
@[simp, grind =] theorem rightChildNode_ub {n : ℕ} (lbT ubT : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    (rightChildNode lbT ubT i α).ub = ubT := rfl

/-- Bundles `leftChildNode` and `rightChildNode` into a `BnBChildPair`. -/
def splitNode {n : ℕ} (lbT ubT : Fin n → ℝ) (i : Fin n) (α : ℝ) : BnBChildPair n :=
  { left := leftChildNode lbT ubT i α, right := rightChildNode lbT ubT i α }

/-- Unfolding equation for `splitNode`. -/
theorem splitNode_def {n : ℕ} (lbT ubT : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    splitNode lbT ubT i α = ⟨leftChildNode lbT ubT i α, rightChildNode lbT ubT i α⟩ := rfl

/-- Exact spatial feasible-set decomposition on tightened bounds `(lbT, ubT)`. -/
theorem feasibleSet_tightened_eq_children_union {n m : ℕ} (P : QCQP n m) (lbT ubT : Fin n → ℝ)
    (i : Fin n) (α : ℝ) :
    P.feasibleSet lbT ubT =
      (leftChildNode lbT ubT i α).feasibleSet P ∪ (rightChildNode lbT ubT i α).feasibleSet P := by
  rw [BnBNode.feasibleSet_def, BnBNode.feasibleSet_def, leftChildNode_lb, leftChildNode_ub,
    rightChildNode_lb, rightChildNode_ub, ← feasibleSet_inter_leftHalfspace_eq,
    ← feasibleSet_inter_rightHalfspace_eq, inter_leftHalfspace_union_inter_rightHalfspace]

/-- Left child node produced by running `P.extremeStrongBranching` at `node`. -/
noncomputable def esbLeftChild {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ) (iterMax : ℕ)
    (node : BnBNode n) : BnBNode n :=
  let out := P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub
  match out.selection.varIdx with
  | some i => leftChildNode out.lbTight out.ubTight i out.selection.alpha
  | none => ⟨out.lbTight, out.ubTight⟩

/-- Right child node produced by running `P.extremeStrongBranching` at `node`. -/
noncomputable def esbRightChild {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ) (iterMax : ℕ)
    (node : BnBNode n) : BnBNode n :=
  let out := P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub
  match out.selection.varIdx with
  | some i => rightChildNode out.lbTight out.ubTight i out.selection.alpha
  | none => ⟨out.lbTight, out.ubTight⟩

/-- Unfolding equation for `esbLeftChild`. -/
theorem esbLeftChild_def {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ) (iterMax : ℕ)
    (node : BnBNode n) :
    esbLeftChild P objUb objp ε iterMax node =
      let out := P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub
      match out.selection.varIdx with
      | some i => leftChildNode out.lbTight out.ubTight i out.selection.alpha
      | none => ⟨out.lbTight, out.ubTight⟩ := rfl

/-- Unfolding equation for `esbRightChild`. -/
theorem esbRightChild_def {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ) (iterMax : ℕ)
    (node : BnBNode n) :
    esbRightChild P objUb objp ε iterMax node =
      let out := P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub
      match out.selection.varIdx with
      | some i => rightChildNode out.lbTight out.ubTight i out.selection.alpha
      | none => ⟨out.lbTight, out.ubTight⟩ := rfl

/-- Evaluation of `esbLeftChild` when `out.selection.varIdx = some i`. -/
theorem esbLeftChild_of_varIdx_eq_some {n m : ℕ} {P : QCQP n m} {objUb objp ε : ℝ} {iterMax : ℕ}
    {node : BnBNode n} {i : Fin n}
    (hVar : (P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub).selection.varIdx =
      some i) :
    let out := P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub
    esbLeftChild P objUb objp ε iterMax node =
      leftChildNode out.lbTight out.ubTight i out.selection.alpha := by
  rw [esbLeftChild_def]; dsimp only; rw [hVar]

/-- Evaluation of `esbRightChild` when `out.selection.varIdx = some i`. -/
theorem esbRightChild_of_varIdx_eq_some {n m : ℕ} {P : QCQP n m} {objUb objp ε : ℝ} {iterMax : ℕ}
    {node : BnBNode n} {i : Fin n}
    (hVar : (P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub).selection.varIdx =
      some i) :
    let out := P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub
    esbRightChild P objUb objp ε iterMax node =
      rightChildNode out.lbTight out.ubTight i out.selection.alpha := by
  rw [esbRightChild_def]; dsimp only; rw [hVar]

/-- Pair of ESB child nodes `⟨esbLeftChild ..., esbRightChild ...⟩` produced from `node`. -/
noncomputable def esbChildPair {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ) (iterMax : ℕ)
    (node : BnBNode n) : BnBChildPair n :=
  { left := esbLeftChild P objUb objp ε iterMax node
    right := esbRightChild P objUb objp ε iterMax node }

/-- Unfolding equation for `esbChildPair`. -/
theorem esbChildPair_def {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ) (iterMax : ℕ)
    (node : BnBNode n) :
    esbChildPair P objUb objp ε iterMax node =
      ⟨esbLeftChild P objUb objp ε iterMax node, esbRightChild P objUb objp ε iterMax node⟩ := rfl

/-- Partition and no-loss of incumbent-competitive solutions under ESB node splitting. -/
theorem feasibleSet_subset_esbChildren_union {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ)
    (iterMax : ℕ) (node : BnBNode n) :
    {x ∈ node.feasibleSet P | P.obj x ≤ objUb} ⊆
      (esbLeftChild P objUb objp ε iterMax node).feasibleSet P ∪
        (esbRightChild P objUb objp ε iterMax node).feasibleSet P := by
  rintro x ⟨hx, hObj⟩
  have hxTight : x ∈ P.feasibleSet
      (P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub).lbTight
      (P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub).ubTight :=
    P.mem_feasibleSet_extremeStrongBranching objp ε iterMax hx hObj
  rw [esbLeftChild_def, esbRightChild_def]; dsimp only
  cases (P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub).selection.varIdx with
  | none => exact Or.inl hxTight
  | some i => rw [← feasibleSet_tightened_eq_children_union]; exact hxTight

/-- Global-minimizer preservation across ESB child splitting. -/
theorem esbChildren_preserve_global_minimizer {n m : ℕ} (P : QCQP n m) {objUb : ℝ}
    (objp ε : ℝ) (iterMax : ℕ) {lbGlobal ubGlobal : Fin n → ℝ} {node : BnBNode n}
    {xStar : Fin n → ℝ}
    (hInc : ∃ xInc ∈ P.feasibleSet lbGlobal ubGlobal, P.obj xInc ≤ objUb)
    (hxStar : xStar ∈ node.feasibleSet P)
    (hMin : IsMinOn P.obj (P.feasibleSet lbGlobal ubGlobal) xStar) :
    xStar ∈ (esbLeftChild P objUb objp ε iterMax node).feasibleSet P ∪
      (esbRightChild P objUb objp ε iterMax node).feasibleSet P := by
  obtain ⟨xInc, hxInc, hIncUb⟩ := hInc
  exact feasibleSet_subset_esbChildren_union P objUb objp ε iterMax node
    ⟨hxStar, (hMin hxInc).trans hIncUb⟩

private theorem dualBound_le_esbTight {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ) (iterMax : ℕ)
    {node : BnBNode n} (hBox : ∀ j, node.lb j ≤ node.ub j) :
    node.dualBound P ≤
      P.mccormickMinVal
        (P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub).lbTight
        (P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub).ubTight := by
  have hSub := P.extremeStrongBranching_tight_subset_box objUb objp ε iterMax hBox
  exact mccormickMinVal_anti_box P (fun j ↦ (hSub j).1) (fun j ↦ (hSub j).2)

/-- Dual-bound monotonicity for `esbLeftChild` when `∀ j, node.lb j ≤ node.ub j`. -/
theorem dualBound_le_esbLeftChild {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ) (iterMax : ℕ)
    {node : BnBNode n} (hBox : ∀ j, node.lb j ≤ node.ub j) :
    node.dualBound P ≤ (esbLeftChild P objUb objp ε iterMax node).dualBound P := by
  have hTight := dualBound_le_esbTight P objUb objp ε iterMax hBox
  rw [esbLeftChild_def]; dsimp only
  cases (P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub).selection.varIdx with
  | none => exact hTight
  | some i => exact hTight.trans (mccormickMinVal_le_left_branch P _ _ i _)

/-- Dual-bound monotonicity for `esbRightChild` when `∀ j, node.lb j ≤ node.ub j`. -/
theorem dualBound_le_esbRightChild {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ) (iterMax : ℕ)
    {node : BnBNode n} (hBox : ∀ j, node.lb j ≤ node.ub j) :
    node.dualBound P ≤ (esbRightChild P objUb objp ε iterMax node).dualBound P := by
  have hTight := dualBound_le_esbTight P objUb objp ε iterMax hBox
  rw [esbRightChild_def]; dsimp only
  cases (P.extremeStrongBranching objUb objp ε iterMax node.lb node.ub).selection.varIdx with
  | none => exact hTight
  | some i => exact hTight.trans (mccormickMinVal_le_right_branch P _ _ i _)

/-! ### Best-bound candidate pool, parent replacement, and optimality-gap monotonicity -/

/-- Extended-real global dual lower bound of a finite candidate node pool (`⊤` when empty). -/
noncomputable def poolDualBound {n m : ℕ} (P : QCQP n m) (pool : List (BnBNode n)) : EReal :=
  (pool.map (BnBNode.dualBound P)).foldr min ⊤

/-- Unfolding equation for `poolDualBound`. -/
theorem poolDualBound_def {n m : ℕ} (P : QCQP n m) (pool : List (BnBNode n)) :
    poolDualBound P pool = (pool.map (BnBNode.dualBound P)).foldr min ⊤ := rfl

/-- Dual bound of the empty candidate pool. -/
@[simp, grind =]
theorem poolDualBound_nil {n m : ℕ} (P : QCQP n m) : poolDualBound P [] = ⊤ := rfl

/-- Cons evaluation of `poolDualBound`. -/
@[simp, grind =]
theorem poolDualBound_cons {n m : ℕ} (P : QCQP n m) (node : BnBNode n) (tl : List (BnBNode n)) :
    poolDualBound P (node :: tl) = min (node.dualBound P) (poolDualBound P tl) := rfl

/-- Singleton evaluation of `poolDualBound`. -/
@[grind =]
theorem poolDualBound_singleton {n m : ℕ} (P : QCQP n m) (node : BnBNode n) :
    poolDualBound P [node] = node.dualBound P := min_top_right _

/-- Append law for `poolDualBound`. -/
theorem poolDualBound_append {n m : ℕ} (P : QCQP n m) (pool₁ pool₂ : List (BnBNode n)) :
    poolDualBound P (pool₁ ++ pool₂) = min (poolDualBound P pool₁) (poolDualBound P pool₂) := by
  induction pool₁ with
  | nil => simp
  | cons node tl ih => rw [List.cons_append, poolDualBound_cons, poolDualBound_cons, ih, min_assoc]

/-- Greatest-lower-bound characterization of `poolDualBound`. -/
theorem le_poolDualBound_iff {n m : ℕ} {P : QCQP n m} {pool : List (BnBNode n)} {b : EReal} :
    b ≤ poolDualBound P pool ↔ ∀ node ∈ pool, b ≤ node.dualBound P := by
  induction pool with
  | nil => simp
  | cons hd tl ih => rw [poolDualBound_cons, le_min_iff, ih]; simp

/-- `poolDualBound P pool` lower-bounds `node.dualBound P` for every `node ∈ pool`. -/
theorem poolDualBound_le_of_mem {n m : ℕ} {P : QCQP n m} {pool : List (BnBNode n)}
    {node : BnBNode n} (hmem : node ∈ pool) :
    poolDualBound P pool ≤ node.dualBound P :=
  le_poolDualBound_iff.mp le_rfl node hmem

/-- Compactness of node McCormick polyhedra ensures `poolDualBound P pool ≠ ⊥`. -/
theorem poolDualBound_ne_bot {n m : ℕ} (P : QCQP n m) (pool : List (BnBNode n)) :
    poolDualBound P pool ≠ ⊥ := by
  induction pool with
  | nil => simp
  | cons node tl ih =>
      rw [poolDualBound_cons, ne_eq, min_eq_bot]; push Not
      exact ⟨node.dualBound_ne_bot P, ih⟩

/-- Global lower-bound theorem on incumbent-competitive feasible points covered by `pool`. -/
theorem poolDualBound_le_obj_of_cover {n m : ℕ} {P : QCQP n m} {pool : List (BnBNode n)}
    {lbRoot ubRoot : Fin n → ℝ} {objUb : ℝ}
    (hCover : {x ∈ P.feasibleSet lbRoot ubRoot | P.obj x ≤ objUb} ⊆
      ⋃ node ∈ pool, node.feasibleSet P)
    {x : Fin n → ℝ} (hx : x ∈ P.feasibleSet lbRoot ubRoot) (hObj : P.obj x ≤ objUb) :
    poolDualBound P pool ≤ (P.obj x : EReal) := by
  obtain ⟨node, hMemPool, hxNode⟩ := Set.mem_iUnion₂.mp (hCover ⟨hx, hObj⟩)
  exact (poolDualBound_le_of_mem hMemPool).trans (node.dualBound_le_obj_of_mem hxNode)

/-- Unconditional global lower bound `min (poolDualBound P pool) objUb ≤ P.minObjVal lbRoot ubRoot`
under an incumbent-competitive feasible cover. -/
theorem min_poolDualBound_le_minObjVal_of_cover {n m : ℕ} {P : QCQP n m}
    {pool : List (BnBNode n)} {lbRoot ubRoot : Fin n → ℝ} {objUb : ℝ}
    (hCover : {x ∈ P.feasibleSet lbRoot ubRoot | P.obj x ≤ objUb} ⊆
      ⋃ node ∈ pool, node.feasibleSet P) :
    min (poolDualBound P pool) (objUb : EReal) ≤ P.minObjVal lbRoot ubRoot := by
  rw [QCQP.minObjVal_def, le_minVal_iff]
  intro x hx
  rcases le_or_gt (P.obj x) objUb with hle | hgt
  · exact (min_le_left _ _).trans (poolDualBound_le_obj_of_cover hCover hx hle)
  · exact (min_le_right _ _).trans (EReal.coe_le_coe_iff.mpr hgt.le)

/-- Global optimal-value lower bound `poolDualBound P pool ≤ P.minObjVal lbRoot ubRoot` whenever a
feasible incumbent `xInc` satisfies `P.obj xInc ≤ objUb`. -/
theorem poolDualBound_le_minObjVal_of_incumbent {n m : ℕ} {P : QCQP n m}
    {pool : List (BnBNode n)} {lbRoot ubRoot : Fin n → ℝ} {objUb : ℝ}
    (hCover : {x ∈ P.feasibleSet lbRoot ubRoot | P.obj x ≤ objUb} ⊆
      ⋃ node ∈ pool, node.feasibleSet P)
    (hInc : ∃ xInc ∈ P.feasibleSet lbRoot ubRoot, P.obj xInc ≤ objUb) :
    poolDualBound P pool ≤ P.minObjVal lbRoot ubRoot := by
  obtain ⟨xInc, hxInc, hIncUb⟩ := hInc
  have hPoolLeUb : poolDualBound P pool ≤ (objUb : EReal) :=
    (poolDualBound_le_obj_of_cover hCover hxInc hIncUb).trans (EReal.coe_le_coe_iff.mpr hIncUb)
  exact min_eq_left hPoolLeUb ▸ min_poolDualBound_le_minObjVal_of_cover hCover

/-- Finiteness of `poolDualBound` under an incumbent cover: `poolDualBound P pool` equals the
coercion of `(poolDualBound P pool).toReal` and is bounded above by `P.obj xInc`. -/
theorem coe_toReal_poolDualBound_of_incumbent {n m : ℕ} {P : QCQP n m}
    {pool : List (BnBNode n)} {lbRoot ubRoot : Fin n → ℝ} {objUb : ℝ} {xInc : Fin n → ℝ}
    (hCover : {x ∈ P.feasibleSet lbRoot ubRoot | P.obj x ≤ objUb} ⊆
      ⋃ node ∈ pool, node.feasibleSet P)
    (hxInc : xInc ∈ P.feasibleSet lbRoot ubRoot) (hIncUb : P.obj xInc ≤ objUb) :
    ((poolDualBound P pool).toReal : EReal) = poolDualBound P pool ∧
      (poolDualBound P pool).toReal ≤ P.obj xInc := by
  have hLe : poolDualBound P pool ≤ (P.obj xInc : EReal) :=
    poolDualBound_le_obj_of_cover hCover hxInc hIncUb
  have hNeTop : poolDualBound P pool ≠ ⊤ := (hLe.trans_lt (EReal.coe_lt_top (P.obj xInc))).ne
  have hCoe : ((poolDualBound P pool).toReal : EReal) = poolDualBound P pool :=
    EReal.coe_toReal hNeTop (poolDualBound_ne_bot P pool)
  exact ⟨hCoe, EReal.coe_le_coe_iff.mp (hCoe.symm ▸ hLe)⟩

/-- Deterministic best-bound index selector returning the first index in a non-empty pool attaining
`poolDualBound P pool`. -/
noncomputable def bestBoundIdx {n m : ℕ} (P : QCQP n m) :
    (pool : List (BnBNode n)) → pool ≠ [] → Fin pool.length
  | [], h => absurd rfl h
  | [_], _ => ⟨0, Nat.zero_lt_one⟩
  | hd :: next :: tl, _ =>
      let idxTail := bestBoundIdx P (next :: tl) (List.cons_ne_nil next tl)
      if hd.dualBound P ≤ ((next :: tl).get idxTail).dualBound P then
        ⟨0, Nat.zero_lt_succ _⟩
      else
        idxTail.succ

/-- The node selected by `bestBoundIdx` attains `poolDualBound P pool`. -/
theorem bestBoundIdx_dualBound_eq {n m : ℕ} (P : QCQP n m) :
    ∀ (pool : List (BnBNode n)) (hPool : pool ≠ []),
      (pool.get (bestBoundIdx P pool hPool)).dualBound P = poolDualBound P pool
  | [], hPool => absurd rfl hPool
  | [_], _ => by simp [bestBoundIdx]
  | hd :: next :: tl, _ => by
      have ih := bestBoundIdx_dualBound_eq P (next :: tl) (List.cons_ne_nil next tl)
      dsimp only [bestBoundIdx]
      split_ifs with hle
      · simp only [List.get_eq_getElem, List.getElem_cons_zero, poolDualBound_cons]
        rw [ih] at hle; exact (min_eq_left hle).symm
      · push Not at hle
        simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, poolDualBound_cons]
        rw [← List.get_eq_getElem, ih]; rw [ih] at hle; exact (min_eq_right hle.le).symm

/-- The node selected by `bestBoundIdx` minimizes `BnBNode.dualBound P` across `pool`. -/
theorem bestBoundIdx_le_of_mem {n m : ℕ} (P : QCQP n m) {pool : List (BnBNode n)}
    (hPool : pool ≠ []) {node : BnBNode n} (hmem : node ∈ pool) :
    (pool.get (bestBoundIdx P pool hPool)).dualBound P ≤ node.dualBound P := by
  rw [bestBoundIdx_dualBound_eq P pool hPool]; exact poolDualBound_le_of_mem hmem

/-- Best-bound node selection theorem: every non-empty candidate pool contains an index attaining
`poolDualBound P pool` and minimizing `BnBNode.dualBound P` across `pool`. -/
theorem exists_bestBoundNode {n m : ℕ} (P : QCQP n m) {pool : List (BnBNode n)}
    (hPool : pool ≠ []) :
    ∃ idx : Fin pool.length,
      (pool.get idx).dualBound P = poolDualBound P pool ∧
      ∀ node ∈ pool, (pool.get idx).dualBound P ≤ node.dualBound P :=
  ⟨bestBoundIdx P pool hPool, bestBoundIdx_dualBound_eq P pool hPool,
    fun _ hmem ↦ bestBoundIdx_le_of_mem P hPool hmem⟩

/-- Replaces parent `pool.get idx` by `leftChild` and `rightChild` in the candidate pool. -/
def branchPoolAt {n : ℕ} (pool : List (BnBNode n)) (idx : Fin pool.length)
    (leftChild rightChild : BnBNode n) : List (BnBNode n) :=
  leftChild :: rightChild :: pool.eraseIdx idx

/-- Unfolding equation for `branchPoolAt`. -/
theorem branchPoolAt_def {n : ℕ} (pool : List (BnBNode n)) (idx : Fin pool.length)
    (leftChild rightChild : BnBNode n) :
    branchPoolAt pool idx leftChild rightChild =
      leftChild :: rightChild :: pool.eraseIdx idx := rfl

private theorem mem_of_mem_eraseIdx_fin {α : Type*} :
    ∀ {l : List α} (idx : Fin l.length) {x : α}, x ∈ l.eraseIdx idx → x ∈ l
  | [], idx, _, _ => Fin.elim0 idx
  | _ :: _, ⟨0, _⟩, _, hx => List.mem_cons_of_mem _ hx
  | hd :: _, ⟨k + 1, hk⟩, _, hx => by
      rcases List.mem_cons.mp hx with rfl | hxTl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem hd
          (mem_of_mem_eraseIdx_fin ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hxTl)

private theorem eq_get_or_mem_eraseIdx_fin {α : Type*} :
    ∀ {l : List α} (idx : Fin l.length) {x : α}, x ∈ l → x = l.get idx ∨ x ∈ l.eraseIdx idx
  | [], idx, _, _ => Fin.elim0 idx
  | _ :: _, ⟨0, _⟩, _, hx => List.mem_cons.mp hx
  | hd :: _, ⟨k + 1, hk⟩, _, hx => by
      rcases List.mem_cons.mp hx with rfl | hxTl
      · exact Or.inr List.mem_cons_self
      · rcases eq_get_or_mem_eraseIdx_fin ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hxTl with hEq | hMem
        · exact Or.inl hEq
        · exact Or.inr (List.mem_cons_of_mem hd hMem)

/-- Replacing `pool.get idx` by two child nodes whose dual bounds are at least the parent's dual
bound never decreases `poolDualBound`. -/
theorem poolDualBound_le_branchPoolAt_of_children {n m : ℕ} (P : QCQP n m)
    (pool : List (BnBNode n)) (idx : Fin pool.length) (leftChild rightChild : BnBNode n)
    (hLeft : (pool.get idx).dualBound P ≤ leftChild.dualBound P)
    (hRight : (pool.get idx).dualBound P ≤ rightChild.dualBound P) :
    poolDualBound P pool ≤ poolDualBound P (branchPoolAt pool idx leftChild rightChild) := by
  have hParent : poolDualBound P pool ≤ (pool.get idx).dualBound P :=
    poolDualBound_le_of_mem (List.get_mem pool idx)
  rw [le_poolDualBound_iff]
  intro nd hnd; rw [branchPoolAt_def] at hnd
  rcases List.mem_cons.mp hnd with rfl | hnd1
  · exact hParent.trans hLeft
  · rcases List.mem_cons.mp hnd1 with rfl | hndErase
    · exact hParent.trans hRight
    · exact poolDualBound_le_of_mem (mem_of_mem_eraseIdx_fin idx hndErase)

/-- Monotonicity of `poolDualBound` when replacing `pool.get idx` by its two ESB children. -/
theorem poolDualBound_le_branchPoolAt {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ) (iterMax : ℕ)
    (pool : List (BnBNode n)) (idx : Fin pool.length)
    (hBox : ∀ j, (pool.get idx).lb j ≤ (pool.get idx).ub j) :
    let cL := esbLeftChild P objUb objp ε iterMax (pool.get idx)
    let cR := esbRightChild P objUb objp ε iterMax (pool.get idx)
    poolDualBound P pool ≤ poolDualBound P (branchPoolAt pool idx cL cR) :=
  poolDualBound_le_branchPoolAt_of_children P pool idx _ _
    (dualBound_le_esbLeftChild P objUb objp ε iterMax hBox)
    (dualBound_le_esbRightChild P objUb objp ε iterMax hBox)

/-- Preservation of the incumbent-competitive feasible cover when replacing `pool.get idx` by its
two ESB children. -/
theorem branchPoolAt_preserves_cover {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ) (iterMax : ℕ)
    {pool : List (BnBNode n)} (idx : Fin pool.length) {lbRoot ubRoot : Fin n → ℝ}
    (hCover : {x ∈ P.feasibleSet lbRoot ubRoot | P.obj x ≤ objUb} ⊆
      ⋃ node ∈ pool, node.feasibleSet P) :
    let cL := esbLeftChild P objUb objp ε iterMax (pool.get idx)
    let cR := esbRightChild P objUb objp ε iterMax (pool.get idx)
    {x ∈ P.feasibleSet lbRoot ubRoot | P.obj x ≤ objUb} ⊆
      ⋃ node ∈ branchPoolAt pool idx cL cR, node.feasibleSet P := by
  intro cL cR x hx
  obtain ⟨nd, hMemPool, hxNd⟩ := Set.mem_iUnion₂.mp (hCover hx)
  rcases eq_get_or_mem_eraseIdx_fin idx hMemPool with rfl | hErase
  · rcases feasibleSet_subset_esbChildren_union P objUb objp ε iterMax (pool.get idx)
        ⟨hxNd, hx.2⟩ with hxL | hxR
    · exact Set.mem_iUnion₂.mpr ⟨cL, List.mem_cons_self, hxL⟩
    · exact Set.mem_iUnion₂.mpr ⟨cR, List.mem_cons_of_mem cL List.mem_cons_self, hxR⟩
  · exact Set.mem_iUnion₂.mpr
      ⟨nd, List.mem_cons_of_mem cL (List.mem_cons_of_mem cR hErase), hxNd⟩

/-- Replaces `pool.get idx` in `pool` by its two ESB child nodes. -/
noncomputable def esbBranchPoolAt {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ) (iterMax : ℕ)
    (pool : List (BnBNode n)) (idx : Fin pool.length) : List (BnBNode n) :=
  branchPoolAt pool idx
    (esbLeftChild P objUb objp ε iterMax (pool.get idx))
    (esbRightChild P objUb objp ε iterMax (pool.get idx))

/-- Unfolding equation for `esbBranchPoolAt`. -/
theorem esbBranchPoolAt_def {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ) (iterMax : ℕ)
    (pool : List (BnBNode n)) (idx : Fin pool.length) :
    esbBranchPoolAt P objUb objp ε iterMax pool idx =
      branchPoolAt pool idx
        (esbLeftChild P objUb objp ε iterMax (pool.get idx))
        (esbRightChild P objUb objp ε iterMax (pool.get idx)) := rfl

/-- Single iteration of best-bound QCQP spatial branch-and-bound with Extreme Strong Branching. -/
noncomputable def esbBestBoundStep {n m : ℕ} (P : QCQP n m) (objUb ε : ℝ) (iterMax : ℕ)
    (pool : List (BnBNode n)) (hPool : pool ≠ []) : List (BnBNode n) :=
  let idx := bestBoundIdx P pool hPool
  esbBranchPoolAt P objUb ((pool.get idx).dualBound P).toReal ε iterMax pool idx

/-- Unfolding equation for `esbBestBoundStep`. -/
theorem esbBestBoundStep_def {n m : ℕ} (P : QCQP n m) (objUb ε : ℝ) (iterMax : ℕ)
    (pool : List (BnBNode n)) (hPool : pool ≠ []) :
    esbBestBoundStep P objUb ε iterMax pool hPool =
      let idx := bestBoundIdx P pool hPool
      esbBranchPoolAt P objUb ((pool.get idx).dualBound P).toReal ε iterMax pool idx := rfl

/-- Combined invariant preservation of `esbBestBoundStep`: preserves the incumbent-competitive
feasible cover, never decreases `poolDualBound`, and maintains the global lower bound. -/
theorem esbBestBoundStep_sound {n m : ℕ} (P : QCQP n m) (objUb ε : ℝ) (iterMax : ℕ)
    {pool : List (BnBNode n)} (hPool : pool ≠ []) {lbRoot ubRoot : Fin n → ℝ}
    (hBox : ∀ j, (pool.get (bestBoundIdx P pool hPool)).lb j ≤
      (pool.get (bestBoundIdx P pool hPool)).ub j)
    (hCover : {x ∈ P.feasibleSet lbRoot ubRoot | P.obj x ≤ objUb} ⊆
      ⋃ node ∈ pool, node.feasibleSet P) :
    let pool' := esbBestBoundStep P objUb ε iterMax pool hPool
    ({x ∈ P.feasibleSet lbRoot ubRoot | P.obj x ≤ objUb} ⊆
      ⋃ node ∈ pool', node.feasibleSet P) ∧
    poolDualBound P pool ≤ poolDualBound P pool' ∧
    min (poolDualBound P pool') (objUb : EReal) ≤ P.minObjVal lbRoot ubRoot := by
  intro pool'
  have hCov' : {x ∈ P.feasibleSet lbRoot ubRoot | P.obj x ≤ objUb} ⊆
      ⋃ node ∈ pool', node.feasibleSet P :=
    branchPoolAt_preserves_cover P objUb _ ε iterMax (bestBoundIdx P pool hPool) hCover
  exact ⟨hCov',
    poolDualBound_le_branchPoolAt P objUb _ ε iterMax pool (bestBoundIdx P pool hPool) hBox,
    min_poolDualBound_le_minObjVal_of_cover hCov'⟩

/-- Remaining optimality gap monotonicity across ESB node branching when finite pool dual bounds
`zLb₁` and `zLb₂` satisfy `zLb₂ ≤ zStar` for a nonzero incumbent value `zStar ≠ 0`. -/
theorem remainingOptimalityGap_branchPoolAt_le {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ)
    (iterMax : ℕ) {pool : List (BnBNode n)} (idx : Fin pool.length)
    {zStar zLb₁ zLb₂ : ℝ} (hz : zStar ≠ 0)
    (hBox : ∀ j, (pool.get idx).lb j ≤ (pool.get idx).ub j)
    (hLb₁ : poolDualBound P pool = (zLb₁ : EReal))
    (hLb₂ : poolDualBound P (esbBranchPoolAt P objUb objp ε iterMax pool idx) = (zLb₂ : EReal))
    (hValid₂ : zLb₂ ≤ zStar) :
    remainingOptimalityGap zStar zLb₂ ≤ remainingOptimalityGap zStar zLb₁ := by
  have hMono : poolDualBound P pool ≤
      poolDualBound P (esbBranchPoolAt P objUb objp ε iterMax pool idx) :=
    poolDualBound_le_branchPoolAt P objUb objp ε iterMax pool idx hBox
  rw [hLb₁, hLb₂, EReal.coe_le_coe_iff] at hMono
  exact remainingOptimalityGap_anti_lb hz hMono hValid₂

/-- Percentage remaining optimality gap monotonicity across ESB node branching. -/
theorem remainingOptimalityGapPct_branchPoolAt_le {n m : ℕ} (P : QCQP n m) (objUb objp ε : ℝ)
    (iterMax : ℕ) {pool : List (BnBNode n)} (idx : Fin pool.length)
    {zStar zLb₁ zLb₂ : ℝ} (hz : zStar ≠ 0)
    (hBox : ∀ j, (pool.get idx).lb j ≤ (pool.get idx).ub j)
    (hLb₁ : poolDualBound P pool = (zLb₁ : EReal))
    (hLb₂ : poolDualBound P (esbBranchPoolAt P objUb objp ε iterMax pool idx) = (zLb₂ : EReal))
    (hValid₂ : zLb₂ ≤ zStar) :
    remainingOptimalityGapPct zStar zLb₂ ≤ remainingOptimalityGapPct zStar zLb₁ := by
  rw [remainingOptimalityGapPct_def, remainingOptimalityGapPct_def]
  exact mul_le_mul_of_nonneg_left
    (remainingOptimalityGap_branchPoolAt_le P objUb objp ε iterMax idx hz hBox hLb₁ hLb₂ hValid₂)
    (by norm_num)

/-- End-to-end `toReal` optimality-gap decrease under an incumbent cover for `P.obj xInc ≠ 0`. -/
theorem remainingOptimalityGap_toReal_branchPoolAt_le {n m : ℕ} (P : QCQP n m)
    (objUb objp ε : ℝ) (iterMax : ℕ) {pool : List (BnBNode n)} (idx : Fin pool.length)
    {lbRoot ubRoot xInc : Fin n → ℝ}
    (hCover : {x ∈ P.feasibleSet lbRoot ubRoot | P.obj x ≤ objUb} ⊆
      ⋃ node ∈ pool, node.feasibleSet P)
    (hxInc : xInc ∈ P.feasibleSet lbRoot ubRoot) (hIncUb : P.obj xInc ≤ objUb)
    (hz : P.obj xInc ≠ 0) (hBox : ∀ j, (pool.get idx).lb j ≤ (pool.get idx).ub j) :
    let pool' := esbBranchPoolAt P objUb objp ε iterMax pool idx
    remainingOptimalityGap (P.obj xInc) (poolDualBound P pool').toReal ≤
      remainingOptimalityGap (P.obj xInc) (poolDualBound P pool).toReal := by
  intro pool'
  have hCover' := branchPoolAt_preserves_cover P objUb objp ε iterMax idx hCover
  obtain ⟨hCoe₁, _⟩ := coe_toReal_poolDualBound_of_incumbent hCover hxInc hIncUb
  obtain ⟨hCoe₂, hLe₂⟩ := coe_toReal_poolDualBound_of_incumbent hCover' hxInc hIncUb
  exact remainingOptimalityGap_branchPoolAt_le P objUb objp ε iterMax idx hz hBox
    hCoe₁.symm hCoe₂.symm hLe₂

/-! ### Non-degenerate two-variable bipartite bilinear QCQP instantiation -/

/-- Root branch-and-bound node `[0, 2] × [0, 2]` for `bilinearExampleQCQP`. -/
def bilinearRootNode : BnBNode 2 := { lb := 0, ub := fun _ ↦ 2 }

/-- Midpoint child pair obtained by splitting `bilinearRootNode` on variable `0` at `α = 1`. -/
def bilinearMidpointChildren : BnBChildPair 2 :=
  splitNode bilinearRootNode.lb bilinearRootNode.ub 0 1

/-- Concrete verification of `BnBNode`, `BnBChildPair`, `poolDualBound`, `branchPoolAt`,
`remainingOptimalityGap`, and `QCQP.extremeStrongBranching` on `bilinearExampleQCQP`. -/
theorem bilinearExampleQCQP_bnb_step_and_esb {iterMax : ℕ} (hIter : 1 ≤ iterMax) :
    let P := bilinearExampleQCQP
    let root := bilinearRootNode
    let children := bilinearMidpointChildren
    let poolMid := branchPoolAt [root] ⟨0, Nat.zero_lt_one⟩ children.left children.right
    poolDualBound P [root] = ((-2 : ℝ) : EReal) ∧
      ((-4 / 3 : ℝ) : EReal) ≤ poolDualBound P poolMid ∧
      remainingOptimalityGap (-1) (poolDualBound P poolMid).toReal <
        remainingOptimalityGap (-1) (-2) ∧
      (∃ iStar : Fin 2,
        (P.extremeStrongBranching (-1) (-2) (1 / 10) iterMax root.lb root.ub).selection.varIdx =
          some iStar) ∧
      poolDualBound P [root] ≤
        poolDualBound P (esbBestBoundStep P (-1) (1 / 10) iterMax [root]
          (List.cons_ne_nil root [])) := by
  intro P root children poolMid
  obtain ⟨hMinVal, hRootMc, hLeftMc, hRightMc⟩ := bilinearExampleQCQP_gap_and_branch_improvement
  have hPoolRoot : poolDualBound P [root] = ((-2 : ℝ) : EReal) := by
    rw [poolDualBound_singleton, BnBNode.dualBound_def]; exact hRootMc
  have hPoolMidLow : ((-4 / 3 : ℝ) : EReal) ≤ poolDualBound P poolMid := by
    rw [le_poolDualBound_iff]
    intro nd hnd
    simp only [poolMid, branchPoolAt_def, List.eraseIdx_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl
    · exact hLeftMc
    · exact hRightMc
  have hFeasNonempty : (P.feasibleSet root.lb root.ub).Nonempty := by
    rw [← minVal_lt_top_iff_nonempty (f := P.obj), ← QCQP.minObjVal_def]
    change P.minObjVal (0 : Fin 2 → ℝ) (fun _ ↦ 2) < ⊤
    rw [hMinVal]; exact EReal.coe_lt_top (-1)
  obtain ⟨xStar, hxStar, _, hxStarVal⟩ := exists_global_minimizer_of_feasible P hFeasNonempty
  have hxStarObj : P.obj xStar = -1 := EReal.coe_eq_coe_iff.mp (hxStarVal.symm.trans hMinVal)
  have hxStarChild : xStar ∈ children.left.feasibleSet P ∪ children.right.feasibleSet P := by
    change xStar ∈ (leftChildNode root.lb root.ub 0 1).feasibleSet P ∪
      (rightChildNode root.lb root.ub 0 1).feasibleSet P
    rw [← feasibleSet_tightened_eq_children_union]; exact hxStar
  have hPoolMidUp : poolDualBound P poolMid ≤ ((-1 : ℝ) : EReal) := by
    rw [← hxStarObj]
    rcases hxStarChild with hxL | hxR
    · exact (poolDualBound_le_of_mem List.mem_cons_self).trans
        (children.left.dualBound_le_obj_of_mem hxL)
    · exact (poolDualBound_le_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)).trans
        (children.right.dualBound_le_obj_of_mem hxR)
  have hNeTop : poolDualBound P poolMid ≠ ⊤ := (hPoolMidUp.trans_lt (EReal.coe_lt_top (-1))).ne
  have hCoeMid : ((poolDualBound P poolMid).toReal : EReal) = poolDualBound P poolMid :=
    EReal.coe_toReal hNeTop (poolDualBound_ne_bot P poolMid)
  have hRealLow : (-4 / 3 : ℝ) ≤ (poolDualBound P poolMid).toReal :=
    EReal.coe_le_coe_iff.mp (hCoeMid.symm ▸ hPoolMidLow)
  have hRealUp : (poolDualBound P poolMid).toReal ≤ -1 :=
    EReal.coe_le_coe_iff.mp (hCoeMid.symm ▸ hPoolMidUp)
  have hGapStrict : remainingOptimalityGap (-1) (poolDualBound P poolMid).toReal <
      remainingOptimalityGap (-1) (-2) :=
    remainingOptimalityGap_strictAnti_lb (by norm_num) (by linarith) hRealUp
  obtain ⟨_, _, _, iStar, hVarStar, _⟩ := P.extremeStrongBranching_unpruned_complete (-2)
    (by decide) hIter (by norm_num : (0 : ℝ) < 1 / 10) ⟨xStar, hxStar, hxStarObj.le⟩
  have hRootBox : ∀ j : Fin 2, ([root].get (bestBoundIdx P [root]
      (List.cons_ne_nil root []))).lb j ≤
      ([root].get (bestBoundIdx P [root] (List.cons_ne_nil root []))).ub j := fun _ ↦ by
    have hIdxZero : bestBoundIdx P [root] (List.cons_ne_nil root []) = ⟨0, Nat.zero_lt_one⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (bestBoundIdx P [root] (List.cons_ne_nil root [])).isLt)
    rw [hIdxZero]; change (0 : ℝ) ≤ 2; norm_num
  have hCoverRoot : {x ∈ P.feasibleSet root.lb root.ub | P.obj x ≤ -1} ⊆
      ⋃ node ∈ ([root] : List (BnBNode 2)), node.feasibleSet P :=
    fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨root, List.mem_cons_self, hx.1⟩
  have hEsbMono := (esbBestBoundStep_sound P (-1) (1 / 10) iterMax (List.cons_ne_nil root [])
    hRootBox hCoverRoot).2.1
  exact ⟨hPoolRoot, hPoolMidLow, hGapStrict, ⟨iStar, hVarStar⟩, hEsbMono⟩

end Papers.arxiv_2510_20650
