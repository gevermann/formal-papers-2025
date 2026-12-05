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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2510_20650.Relaxation

/-!
# Extreme Strong Branching Algorithm, Binary Search, and Score Selection

This module formalizes under standard Lean axioms the algorithmic core of Section 2 of
Santanu S. Dey, Dahye Han, and Yang Wang, *"Extreme Strong Branching for QCQPs"*
(`arXiv:2510.20650v1`), operating directly on node feasible sets `P_k ⊆ (Fin n → ℝ)` and
parameterized child convex relaxations `R_L, R_R : Fin n → ℝ → Set (Fin n → ℝ)`:

1. **Directional binary search (`binarySearchStep`, `binarySearchIter`)**: State representation
   `BinarySearchState` and midpoint bisection over coordinate bounds, testing child subproblem
   values `minVal (linearObj c) (R_side α)` against the tree upper bound `objUb`, shifting search
   intervals and tightening variable bounds upon pruning (`obj > objUb`), and recording candidate
   thresholds and cached objective values otherwise.
2. **Geometric contraction, cache faithfulness, and bound-tightening soundness**: Exact interval
   halving `(s.p2 - s.p1) / 2 ^ k`, preservation of left and right interval invariants, exact
   agreement between `cache` and `minVal (linearObj c) ∘ R_side` on `candidates`, and soundness of
   multi-step lower- and upper-bound tightening (`leftBinarySearch_bBar_le`,
   `le_rightBinarySearch_bBar`, `tightened_interval_mem_of_feasible`).
3. **Cached candidate score evaluation (`cachedOrSolve`, `evalCandidateScore`)**: Dictionary lookup
   with on-demand relaxation fallback, proving exact equivalence with the product branching score
   `branchingScore objp ε (objL R_L c α) (objR R_R c α)` under cache faithfulness.
4. **Extreme Strong Branching at node $k$ (`runVariableSearch`, `extremeStrongBranching`)**:
   Per-variable left/right binary search, guaranteed candidate non-emptiness at the initial
   midpoint when an incumbent-competitive feasible point exists
   (`midpoint_mem_candidatePoints_of_feasible`, `candidatePoints_nonempty_of_feasible`), and full
   node-level bound tightening and maximum-score variable/point selection
   (`extremeStrongBranching_bounds_sound`, `extremeStrongBranching_score_maximal`,
   `extremeStrongBranching_unpruned_complete`, `extremeStrongBranching_epigraphLift_bounds_sound`).

## Main declarations

* `Papers.arxiv_2510_20650.BinarySearchState`, `Papers.arxiv_2510_20650.binarySearchStep`,
  `Papers.arxiv_2510_20650.binarySearchIter`: state and transition operators for directional
  binary search.
* `Papers.arxiv_2510_20650.initLeftState`, `Papers.arxiv_2510_20650.initRightState`: initial
  left- and right-branch binary search states with sound bound-tightening targets.
* `Papers.arxiv_2510_20650.binarySearchIter_sub_eq`,
  `Papers.arxiv_2510_20650.leftBinarySearch_bounds`,
  `Papers.arxiv_2510_20650.rightBinarySearch_bounds`: interval contraction and geometric
  containment invariants.
* `Papers.arxiv_2510_20650.binarySearchIter_cache_sound`,
  `Papers.arxiv_2510_20650.cachedOrSolve_eq_minVal`,
  `Papers.arxiv_2510_20650.evalCandidateScore_eq_branchingScore`: dictionary faithfulness and
  exact score evaluation.
* `Papers.arxiv_2510_20650.leftBinarySearch_bBar_le`,
  `Papers.arxiv_2510_20650.le_rightBinarySearch_bBar`,
  `Papers.arxiv_2510_20650.tightened_interval_mem_of_feasible`: multi-step bound reduction
  soundness.
* `Papers.arxiv_2510_20650.VariableSearchResult`, `Papers.arxiv_2510_20650.runVariableSearch`,
  `Papers.arxiv_2510_20650.candidatePoints_nonempty_of_feasible`: per-coordinate binary search
  execution and candidate non-emptiness.
* `Papers.arxiv_2510_20650.BranchSelection`,
  `Papers.arxiv_2510_20650.ExtremeStrongBranchingOutput`,
  `Papers.arxiv_2510_20650.extremeStrongBranching`: complete Extreme Strong Branching rule.
* `Papers.arxiv_2510_20650.extremeStrongBranching_bounds_sound`,
  `Papers.arxiv_2510_20650.extremeStrongBranching_score_maximal`,
  `Papers.arxiv_2510_20650.extremeStrongBranching_unpruned_complete`: end-to-end correctness and
  score-maximality theorems.
* `Papers.arxiv_2510_20650.initLeftStateLiteral`,
  `Papers.arxiv_2510_20650.initRightStateLiteral`,
  `Papers.arxiv_2510_20650.runVariableSearchLiteral`,
  `Papers.arxiv_2510_20650.extremeStrongBranchingLiteral`: literal pseudocode bound-argument
  wiring from Algorithm 1 lines 143 and 145.

## Source correspondence

* Section 2.1 (`\label{section:binary_search}`, `main_arxiv.tex` lines 114–125) and Algorithm 2
  (`binary_search`, lines 182–197): `BinarySearchState`, `midpointVal`, `binarySearchStep`,
  `binarySearchIter`, `initLeftState`, `initRightState`, `binarySearchStep_sub_eq`,
  `binarySearchIter_sub_eq`, `leftBinarySearch_bounds`, `rightBinarySearch_bounds`,
  `binarySearchIter_cache_sound`.
* Section 2.2 (`\label{section:bound_reduction}`, lines 164–180)
  and Figure 1 (`\label{fig:branching}`, lines 239–316): `leftBinarySearch_bBar_le`,
  `le_rightBinarySearch_bBar`, `leftBinarySearch_bBar_mono`, `rightBinarySearch_bBar_anti`,
  `tightened_interval_mem_of_feasible`.
* Section 2.3 (`\label{section:branching_score}`, lines 199–206) and Algorithm 3
  (`\label{algo:branch_score}`, lines 223–234): `cachedOrSolve`, `cachedOrSolve_eq_minVal`,
  `evalCandidateScore`, `evalCandidateScore_eq_branchingScore`, `BranchSelection`,
  `initBranchSelection`, `branchScoreUpdate`.
* Algorithm 1 (`\label{algo:extreme_branch}`, lines 131–161): `VariableSearchResult`,
  `runVariableSearch`, `midpoint_mem_candidatePoints_of_feasible`,
  `candidatePoints_nonempty_of_feasible`, `evalVariableCandidates`, `selectFromVariableSearch`,
  `ExtremeStrongBranchingOutput`, `extremeStrongBranching`,
  `extremeStrongBranching_bounds_sound`, `extremeStrongBranching_score_maximal`,
  `extremeStrongBranching_unpruned_complete`, `extremeStrongBranching_epigraphLift_bounds_sound`.

## Formalization Notes

* In `arXiv:2510.20650v1`, Algorithm 1 (`\label{algo:extreme_branch}`, `main_arxiv.tex` lines 143
  and 145), the left-branch call is written
  `binary_search(i, ≤, lb_L, ub_L, \overline{ub}_i, B_L, O_L)` and the right-branch call is written
  `binary_search(i, ≥, ub_R, lb_R, \overline{lb}_i, B_R, O_R)`. Because Algorithm 2 line 190 updates
  its fifth parameter `\overline{b}_i := α` whenever `obj > obj_{ub}`, passing `\overline{ub}_i` to
  the `≤` search and `\overline{lb}_i` to the `≥` search updates the upper bound upon left-branch
  pruning and the lower bound upon right-branch pruning, opposite to Section 2.1 (line 120),
  Remark 1 (`\label{remark:bound_tighten}`, lines 168–177), and Figure 1 (line 312). Accordingly,
  `initLeftState`, `initRightState`, `runVariableSearch`, and `extremeStrongBranching` pass the
  lower bound `\overline{lb}_i` to the left search and the upper bound `\overline{ub}_i` to the
  right search, while `initLeftStateLiteral`, `initRightStateLiteral`, `runVariableSearchLiteral`,
  and `extremeStrongBranchingLiteral` record the literal argument wiring for direct comparison.
-/

@[expose] public section

namespace Papers.arxiv_2510_20650

/-! ### Directional binary search state and iteration -/

/-- State of the directional binary search subroutine over a single coordinate's branching
interval, tracking active endpoints `p1` and `p2`, current tightened bound `bBar`, finite set of
unpruned candidate thresholds `candidates`, and dictionary `cache` of child relaxation values. -/
@[ext]
structure BinarySearchState where
  /-- Endpoint moved to the midpoint when the child relaxation is pruned (`obj > objUb`). -/
  p1 : ℝ
  /-- Endpoint moved to the midpoint when the child relaxation is not pruned (`obj ≤ objUb`). -/
  p2 : ℝ
  /-- Tightened coordinate bound maintained during binary search. -/
  bBar : ℝ
  /-- Finite set of unpruned candidate branching thresholds collected so far. -/
  candidates : Finset ℝ
  /-- Dictionary mapping explored candidate thresholds to their child relaxation values. -/
  cache : ℝ → Option EReal

/-- Midpoint `(s.p1 + s.p2) / 2` of the active binary search endpoints in `s`. -/
noncomputable def midpointVal (s : BinarySearchState) : ℝ := (s.p1 + s.p2) / 2

/-- Unfolding equation for `midpointVal`. -/
theorem midpointVal_def (s : BinarySearchState) : midpointVal s = (s.p1 + s.p2) / 2 := rfl

/-- Simp evaluation of `midpointVal` on an explicit `BinarySearchState` constructor. -/
@[simp, grind =]
theorem midpointVal_mk (p1 p2 bBar : ℝ) (candidates : Finset ℝ) (cache : ℝ → Option EReal) :
    midpointVal ⟨p1, p2, bBar, candidates, cache⟩ = (p1 + p2) / 2 := rfl

/-- Single iteration of directional binary search with child relaxation family `R_side`, linear
cost vector `c`, and tree upper bound `objUb`. At `α = midpointVal s`, if the child optimal value
strictly exceeds `objUb` (including `⊤` when infeasible), `p1` and `bBar` advance to `α`;
otherwise `p2` moves to `α` and `(α, val)` is recorded in `candidates` and `cache`. -/
noncomputable def binarySearchStep {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) (s : BinarySearchState) : BinarySearchState :=
  let α := midpointVal s
  let val := minVal (linearObj c) (R_side α)
  if (objUb : EReal) < val then
    { p1 := α, p2 := s.p2, bBar := α, candidates := s.candidates, cache := s.cache }
  else
    { p1 := s.p1, p2 := α, bBar := s.bBar,
      candidates := insert α s.candidates, cache := Function.update s.cache α (some val) }

/-- Unfolding equation for `binarySearchStep`. -/
theorem binarySearchStep_def {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) (s : BinarySearchState) :
    binarySearchStep R_side c objUb s =
      let α := midpointVal s
      let val := minVal (linearObj c) (R_side α)
      if (objUb : EReal) < val then
        { p1 := α, p2 := s.p2, bBar := α, candidates := s.candidates, cache := s.cache }
      else
        { p1 := s.p1, p2 := α, bBar := s.bBar,
          candidates := insert α s.candidates,
          cache := Function.update s.cache α (some val) } := rfl

/-- Evaluation of `binarySearchStep` when the child subproblem at `midpointVal s` is pruned. -/
theorem binarySearchStep_of_pruned {n : ℕ} {R_side : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {objUb : ℝ} {s : BinarySearchState}
    (hPrune : (objUb : EReal) < minVal (linearObj c) (R_side (midpointVal s))) :
    binarySearchStep R_side c objUb s =
      { p1 := midpointVal s, p2 := s.p2, bBar := midpointVal s,
        candidates := s.candidates, cache := s.cache } := by
  rw [binarySearchStep_def]; dsimp only; split_ifs; rfl

/-- Evaluation of `binarySearchStep` when the child subproblem at `midpointVal s` is unpruned. -/
theorem binarySearchStep_of_unpruned {n : ℕ} {R_side : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {objUb : ℝ} {s : BinarySearchState}
    (hUnpruned : minVal (linearObj c) (R_side (midpointVal s)) ≤ (objUb : EReal)) :
    binarySearchStep R_side c objUb s =
      { p1 := s.p1, p2 := midpointVal s, bBar := s.bBar,
        candidates := insert (midpointVal s) s.candidates,
        cache := Function.update s.cache (midpointVal s)
          (some (minVal (linearObj c) (R_side (midpointVal s)))) } := by
  rw [binarySearchStep_def]; dsimp only
  split_ifs with hlt
  · exact absurd hlt (not_lt_of_ge hUnpruned)
  · rfl

/-- Multi-step directional binary search applying `binarySearchStep` `k` times from `s`. -/
noncomputable def binarySearchIter {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) : ℕ → BinarySearchState → BinarySearchState
  | 0, s => s
  | k + 1, s => binarySearchStep R_side c objUb (binarySearchIter R_side c objUb k s)

/-- Zero iterations of `binarySearchIter` leave the state unchanged. -/
@[simp, grind =]
theorem binarySearchIter_zero {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) (s : BinarySearchState) : binarySearchIter R_side c objUb 0 s = s := rfl

/-- `k + 1` iterations of `binarySearchIter` apply one step after `k` iterations. -/
@[simp, grind =]
theorem binarySearchIter_succ {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) (k : ℕ) (s : BinarySearchState) :
    binarySearchIter R_side c objUb (k + 1) s =
      binarySearchStep R_side c objUb (binarySearchIter R_side c objUb k s) := rfl

/-- `k + 1` iterations coincide with `k` iterations starting from `binarySearchStep ... s`. -/
theorem binarySearchIter_succ_apply {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) (k : ℕ) (s : BinarySearchState) :
    binarySearchIter R_side c objUb (k + 1) s =
      binarySearchIter R_side c objUb k (binarySearchStep R_side c objUb s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [binarySearchIter_succ, ih, ← binarySearchIter_succ]

/-- Addition law for iteration counts in `binarySearchIter`. -/
theorem binarySearchIter_add {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) (j k : ℕ) (s : BinarySearchState) :
    binarySearchIter R_side c objUb (j + k) s =
      binarySearchIter R_side c objUb j (binarySearchIter R_side c objUb k s) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_add, binarySearchIter_succ, ih, binarySearchIter_succ]

/-- Initial left-branch (`x_i ≤ α`) binary search state over `[lbi, ubi]`, orienting `p1 = lbi`,
`p2 = ubi`, and initializing the tightened lower bound `bBar = lbi`. -/
noncomputable def initLeftState (lbi ubi : ℝ) : BinarySearchState :=
  { p1 := lbi, p2 := ubi, bBar := lbi, candidates := ∅, cache := fun _ ↦ none }

/-- Unfolding equation for `initLeftState`. -/
theorem initLeftState_def (lbi ubi : ℝ) :
    initLeftState lbi ubi = ⟨lbi, ubi, lbi, ∅, fun _ ↦ none⟩ := rfl

@[simp, grind =] theorem initLeftState_p1 (lbi ubi : ℝ) : (initLeftState lbi ubi).p1 = lbi := rfl
@[simp, grind =] theorem initLeftState_p2 (lbi ubi : ℝ) : (initLeftState lbi ubi).p2 = ubi := rfl
@[simp, grind =] theorem initLeftState_bBar (lbi ubi : ℝ) :
    (initLeftState lbi ubi).bBar = lbi := rfl
@[simp, grind =] theorem initLeftState_candidates (lbi ubi : ℝ) :
    (initLeftState lbi ubi).candidates = ∅ := rfl
@[simp, grind =] theorem initLeftState_cache (lbi ubi : ℝ) (α : ℝ) :
    (initLeftState lbi ubi).cache α = none := rfl
@[simp, grind =] theorem midpointVal_initLeftState (lbi ubi : ℝ) :
    midpointVal (initLeftState lbi ubi) = (lbi + ubi) / 2 := rfl

/-- Initial right-branch (`x_i ≥ α`) binary search state over `[lbi, ubi]`, orienting `p1 = ubi`,
`p2 = lbi`, and initializing the tightened upper bound `bBar = ubi`. -/
noncomputable def initRightState (lbi ubi : ℝ) : BinarySearchState :=
  { p1 := ubi, p2 := lbi, bBar := ubi, candidates := ∅, cache := fun _ ↦ none }

/-- Unfolding equation for `initRightState`. -/
theorem initRightState_def (lbi ubi : ℝ) :
    initRightState lbi ubi = ⟨ubi, lbi, ubi, ∅, fun _ ↦ none⟩ := rfl

@[simp, grind =] theorem initRightState_p1 (lbi ubi : ℝ) : (initRightState lbi ubi).p1 = ubi := rfl
@[simp, grind =] theorem initRightState_p2 (lbi ubi : ℝ) : (initRightState lbi ubi).p2 = lbi := rfl
@[simp, grind =] theorem initRightState_bBar (lbi ubi : ℝ) :
    (initRightState lbi ubi).bBar = ubi := rfl
@[simp, grind =] theorem initRightState_candidates (lbi ubi : ℝ) :
    (initRightState lbi ubi).candidates = ∅ := rfl
@[simp, grind =] theorem initRightState_cache (lbi ubi : ℝ) (α : ℝ) :
    (initRightState lbi ubi).cache α = none := rfl

/-- Initial midpoint of `initRightState lbi ubi`, rewritten in `(lbi + ubi) / 2` order. -/
@[simp, grind =]
theorem midpointVal_initRightState (lbi ubi : ℝ) :
    midpointVal (initRightState lbi ubi) = (lbi + ubi) / 2 := by
  rw [initRightState_def, midpointVal_mk, add_comm]

/-- Literal left-branch initial state passing the upper bound `ubi` in the `bBar` slot. -/
noncomputable def initLeftStateLiteral (lbi ubi : ℝ) : BinarySearchState :=
  { p1 := lbi, p2 := ubi, bBar := ubi, candidates := ∅, cache := fun _ ↦ none }

/-- Unfolding equation for `initLeftStateLiteral`. -/
theorem initLeftStateLiteral_def (lbi ubi : ℝ) :
    initLeftStateLiteral lbi ubi = ⟨lbi, ubi, ubi, ∅, fun _ ↦ none⟩ := rfl

@[simp, grind =] theorem initLeftStateLiteral_p1 (lbi ubi : ℝ) :
    (initLeftStateLiteral lbi ubi).p1 = lbi := rfl
@[simp, grind =] theorem initLeftStateLiteral_p2 (lbi ubi : ℝ) :
    (initLeftStateLiteral lbi ubi).p2 = ubi := rfl
@[simp, grind =] theorem initLeftStateLiteral_bBar (lbi ubi : ℝ) :
    (initLeftStateLiteral lbi ubi).bBar = ubi := rfl
@[simp, grind =] theorem initLeftStateLiteral_candidates (lbi ubi : ℝ) :
    (initLeftStateLiteral lbi ubi).candidates = ∅ := rfl
@[simp, grind =] theorem initLeftStateLiteral_cache (lbi ubi : ℝ) (α : ℝ) :
    (initLeftStateLiteral lbi ubi).cache α = none := rfl
@[simp, grind =] theorem midpointVal_initLeftStateLiteral (lbi ubi : ℝ) :
    midpointVal (initLeftStateLiteral lbi ubi) = (lbi + ubi) / 2 := rfl

/-- Literal right-branch initial state passing the lower bound `lbi` in the `bBar` slot. -/
noncomputable def initRightStateLiteral (lbi ubi : ℝ) : BinarySearchState :=
  { p1 := ubi, p2 := lbi, bBar := lbi, candidates := ∅, cache := fun _ ↦ none }

/-- Unfolding equation for `initRightStateLiteral`. -/
theorem initRightStateLiteral_def (lbi ubi : ℝ) :
    initRightStateLiteral lbi ubi = ⟨ubi, lbi, lbi, ∅, fun _ ↦ none⟩ := rfl

@[simp, grind =] theorem initRightStateLiteral_p1 (lbi ubi : ℝ) :
    (initRightStateLiteral lbi ubi).p1 = ubi := rfl
@[simp, grind =] theorem initRightStateLiteral_p2 (lbi ubi : ℝ) :
    (initRightStateLiteral lbi ubi).p2 = lbi := rfl
@[simp, grind =] theorem initRightStateLiteral_bBar (lbi ubi : ℝ) :
    (initRightStateLiteral lbi ubi).bBar = lbi := rfl
@[simp, grind =] theorem initRightStateLiteral_candidates (lbi ubi : ℝ) :
    (initRightStateLiteral lbi ubi).candidates = ∅ := rfl
@[simp, grind =] theorem initRightStateLiteral_cache (lbi ubi : ℝ) (α : ℝ) :
    (initRightStateLiteral lbi ubi).cache α = none := rfl
@[simp, grind =] theorem midpointVal_initRightStateLiteral (lbi ubi : ℝ) :
    midpointVal (initRightStateLiteral lbi ubi) = (lbi + ubi) / 2 := by
  rw [initRightStateLiteral_def, midpointVal_mk, add_comm]

/-! ### Interval contraction, geometric invariants, cache faithfulness, and bound reduction -/

/-- `binarySearchStep` only adds to the finite set of candidate branching points. -/
theorem subset_candidates_binarySearchStep {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) (s : BinarySearchState) :
    s.candidates ⊆ (binarySearchStep R_side c objUb s).candidates := by
  rw [binarySearchStep_def]; dsimp only
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.subset_insert _ _

/-- `binarySearchIter` monotonically enlarges `candidates` relative to the starting state. -/
theorem subset_candidates_binarySearchIter {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) (k : ℕ) (s : BinarySearchState) :
    s.candidates ⊆ (binarySearchIter R_side c objUb k s).candidates := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact ih.trans (subset_candidates_binarySearchStep R_side c objUb _)

/-- Increasing the iteration budget preserves all previously discovered candidate points. -/
theorem candidates_binarySearchIter_mono {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (s : BinarySearchState) :
    (binarySearchIter R_side c objUb k₁ s).candidates ⊆
      (binarySearchIter R_side c objUb k₂ s).candidates := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm k₁ d, binarySearchIter_add]
  exact subset_candidates_binarySearchIter R_side c objUb d _

/-- Each `binarySearchStep` halves the signed endpoint displacement `p2 - p1`. -/
theorem binarySearchStep_sub_eq {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) (s : BinarySearchState) :
    (binarySearchStep R_side c objUb s).p2 - (binarySearchStep R_side c objUb s).p1 =
      (s.p2 - s.p1) / 2 := by
  rw [binarySearchStep_def]; dsimp only
  split_ifs <;> · rw [midpointVal_def]; ring

/-- `k` iterations of `binarySearchIter` scale `p2 - p1` by `1 / 2 ^ k`. -/
theorem binarySearchIter_sub_eq {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) (k : ℕ) (s : BinarySearchState) :
    (binarySearchIter R_side c objUb k s).p2 - (binarySearchIter R_side c objUb k s).p1 =
      (s.p2 - s.p1) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [binarySearchIter_succ, binarySearchStep_sub_eq, ih, pow_succ, div_div]

/-- `k` iterations of `binarySearchIter` contract the interval width `|p2 - p1|` by `2 ^ (-k)`. -/
theorem abs_binarySearchIter_sub_eq {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) (k : ℕ) (s : BinarySearchState) :
    |(binarySearchIter R_side c objUb k s).p2 - (binarySearchIter R_side c objUb k s).p1| =
      |s.p2 - s.p1| / (2 : ℝ) ^ k := by
  rw [binarySearchIter_sub_eq, abs_div, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k)]

/-- Step preservation of the left-search ordering and interval containment invariants. -/
theorem binarySearchStep_left_bounds {n : ℕ} (R_L : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) {lbi ubi : ℝ} {s : BinarySearchState}
    (hp12 : s.p1 ≤ s.p2) (hlp1 : lbi ≤ s.p1) (hp2u : s.p2 ≤ ubi)
    (hlb : lbi ≤ s.bBar) (hbp1 : s.bBar ≤ s.p1)
    (hCand : ∀ α ∈ s.candidates, α ∈ Set.Icc lbi ubi) :
    let s' := binarySearchStep R_L c objUb s
    s'.p1 ≤ s'.p2 ∧ lbi ≤ s'.p1 ∧ s'.p2 ≤ ubi ∧ lbi ≤ s'.bBar ∧ s'.bBar ≤ s'.p1 ∧
      (∀ α ∈ s'.candidates, α ∈ Set.Icc lbi ubi) := by
  have hmid_lo : s.p1 ≤ midpointVal s := by rw [midpointVal_def]; linarith
  have hmid_hi : midpointVal s ≤ s.p2 := by rw [midpointVal_def]; linarith
  dsimp only; rw [binarySearchStep_def]; dsimp only
  split_ifs
  · exact ⟨hmid_hi, hlp1.trans hmid_lo, hp2u, hlp1.trans hmid_lo, le_rfl, hCand⟩
  · refine ⟨hmid_lo, hlp1, hmid_hi.trans hp2u, hlb, hbp1, fun α hα ↦ ?_⟩
    rcases Finset.mem_insert.mp hα with rfl | hαs
    · exact ⟨hlp1.trans hmid_lo, hmid_hi.trans hp2u⟩
    · exact hCand α hαs

/-- Geometric invariant of multi-step left binary search from `initLeftState lbi ubi` when
`lbi ≤ ubi`: endpoints stay ordered inside `[lbi, ubi]`, `bBar ∈ [lbi, p1]`, and all collected
candidates lie in `Set.Icc lbi ubi`. -/
theorem leftBinarySearch_bounds {n : ℕ} (R_L : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) {lbi ubi : ℝ} (hlu : lbi ≤ ubi) (k : ℕ) :
    let s := binarySearchIter R_L c objUb k (initLeftState lbi ubi)
    s.p1 ≤ s.p2 ∧ lbi ≤ s.p1 ∧ s.p2 ≤ ubi ∧ lbi ≤ s.bBar ∧ s.bBar ≤ s.p1 ∧
      (∀ α ∈ s.candidates, α ∈ Set.Icc lbi ubi) := by
  induction k with
  | zero => simp [hlu]
  | succ k ih =>
      rcases ih with ⟨hp12, hlp1, hp2u, hlb, hbp1, hCand⟩
      exact binarySearchStep_left_bounds R_L c objUb hp12 hlp1 hp2u hlb hbp1 hCand

/-- When `lbi < ubi`, left binary search maintains `p1 < p2` and every candidate branching point
lies strictly inside the open interval `Set.Ioo lbi ubi`. -/
theorem leftBinarySearch_candidates_mem_Ioo {n : ℕ} (R_L : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) {lbi ubi : ℝ} (hlu : lbi < ubi) (k : ℕ) :
    let s := binarySearchIter R_L c objUb k (initLeftState lbi ubi)
    s.p1 < s.p2 ∧ lbi ≤ s.p1 ∧ s.p2 ≤ ubi ∧ (∀ α ∈ s.candidates, α ∈ Set.Ioo lbi ubi) := by
  induction k with
  | zero => simp [hlu]
  | succ k ih =>
      let sk := binarySearchIter R_L c objUb k (initLeftState lbi ubi)
      rcases ih with ⟨hp12, hlp1, hp2u, hCand⟩
      have hmid_lo : sk.p1 < midpointVal sk := by rw [midpointVal_def]; linarith
      have hmid_hi : midpointVal sk < sk.p2 := by rw [midpointVal_def]; linarith
      dsimp only; rw [binarySearchIter_succ, binarySearchStep_def]; dsimp only
      split_ifs
      · exact ⟨hmid_hi, (hlp1.trans_lt hmid_lo).le, hp2u, hCand⟩
      · refine ⟨hmid_lo, hlp1, (hmid_hi.trans_le hp2u).le, fun α hα ↦ ?_⟩
        rcases Finset.mem_insert.mp hα with rfl | hαs
        · exact ⟨hlp1.trans_lt hmid_lo, hmid_hi.trans_le hp2u⟩
        · exact hCand α hαs

/-- Step preservation of the right-search ordering (`p2 ≤ p1`) and interval containment. -/
theorem binarySearchStep_right_bounds {n : ℕ} (R_R : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) {lbi ubi : ℝ} {s : BinarySearchState}
    (hp21 : s.p2 ≤ s.p1) (hlp2 : lbi ≤ s.p2) (hp1u : s.p1 ≤ ubi)
    (hp1b : s.p1 ≤ s.bBar) (hbu : s.bBar ≤ ubi)
    (hCand : ∀ α ∈ s.candidates, α ∈ Set.Icc lbi ubi) :
    let s' := binarySearchStep R_R c objUb s
    s'.p2 ≤ s'.p1 ∧ lbi ≤ s'.p2 ∧ s'.p1 ≤ ubi ∧ s'.p1 ≤ s'.bBar ∧ s'.bBar ≤ ubi ∧
      (∀ α ∈ s'.candidates, α ∈ Set.Icc lbi ubi) := by
  have hmid_lo : s.p2 ≤ midpointVal s := by rw [midpointVal_def]; linarith
  have hmid_hi : midpointVal s ≤ s.p1 := by rw [midpointVal_def]; linarith
  dsimp only; rw [binarySearchStep_def]; dsimp only
  split_ifs
  · exact ⟨hmid_lo, hlp2, hmid_hi.trans hp1u, le_rfl, hmid_hi.trans hp1u, hCand⟩
  · refine ⟨hmid_hi, hlp2.trans hmid_lo, hp1u, hp1b, hbu, fun α hα ↦ ?_⟩
    rcases Finset.mem_insert.mp hα with rfl | hαs
    · exact ⟨hlp2.trans hmid_lo, hmid_hi.trans hp1u⟩
    · exact hCand α hαs

/-- Geometric invariant of multi-step right binary search from `initRightState lbi ubi` when
`lbi ≤ ubi`: endpoints satisfy `lbi ≤ p2 ≤ p1 ≤ ubi`, `bBar ∈ [p1, ubi]`, and all collected
candidates lie in `Set.Icc lbi ubi`. -/
theorem rightBinarySearch_bounds {n : ℕ} (R_R : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) {lbi ubi : ℝ} (hlu : lbi ≤ ubi) (k : ℕ) :
    let s := binarySearchIter R_R c objUb k (initRightState lbi ubi)
    s.p2 ≤ s.p1 ∧ lbi ≤ s.p2 ∧ s.p1 ≤ ubi ∧ s.p1 ≤ s.bBar ∧ s.bBar ≤ ubi ∧
      (∀ α ∈ s.candidates, α ∈ Set.Icc lbi ubi) := by
  induction k with
  | zero => simp [hlu]
  | succ k ih =>
      rcases ih with ⟨hp21, hlp2, hp1u, hp1b, hbu, hCand⟩
      exact binarySearchStep_right_bounds R_R c objUb hp21 hlp2 hp1u hp1b hbu hCand

/-- When `lbi < ubi`, right binary search maintains `p2 < p1` and every candidate branching point
lies strictly inside `Set.Ioo lbi ubi`. -/
theorem rightBinarySearch_candidates_mem_Ioo {n : ℕ} (R_R : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) {lbi ubi : ℝ} (hlu : lbi < ubi) (k : ℕ) :
    let s := binarySearchIter R_R c objUb k (initRightState lbi ubi)
    s.p2 < s.p1 ∧ lbi ≤ s.p2 ∧ s.p1 ≤ ubi ∧ (∀ α ∈ s.candidates, α ∈ Set.Ioo lbi ubi) := by
  induction k with
  | zero => simp [hlu]
  | succ k ih =>
      let sk := binarySearchIter R_R c objUb k (initRightState lbi ubi)
      rcases ih with ⟨hp21, hlp2, hp1u, hCand⟩
      have hmid_lo : sk.p2 < midpointVal sk := by rw [midpointVal_def]; linarith
      have hmid_hi : midpointVal sk < sk.p1 := by rw [midpointVal_def]; linarith
      dsimp only; rw [binarySearchIter_succ, binarySearchStep_def]; dsimp only
      split_ifs
      · exact ⟨hmid_lo, hlp2, (hmid_hi.trans_le hp1u).le, hCand⟩
      · refine ⟨hmid_hi, (hlp2.trans_lt hmid_lo).le, hp1u, fun α hα ↦ ?_⟩
        rcases Finset.mem_insert.mp hα with rfl | hαs
        · exact ⟨hlp2.trans_lt hmid_lo, hmid_hi.trans_le hp1u⟩
        · exact hCand α hαs

/-- `binarySearchStep` preserves cache faithfulness and exact agreement between membership in
`candidates` and defined keys in `cache`. -/
theorem binarySearchStep_cache_sound {n : ℕ} {R_side : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {objUb : ℝ} {s : BinarySearchState}
    (hVal : ∀ α v, s.cache α = some v → v = minVal (linearObj c) (R_side α) ∧ v ≤ (objUb : EReal))
    (hDom : ∀ α, α ∈ s.candidates ↔ (s.cache α).isSome = true) :
    let s' := binarySearchStep R_side c objUb s
    (∀ α v, s'.cache α = some v → v = minVal (linearObj c) (R_side α) ∧ v ≤ (objUb : EReal)) ∧
      (∀ α, α ∈ s'.candidates ↔ (s'.cache α).isSome = true) := by
  dsimp only; rw [binarySearchStep_def]; dsimp only
  split_ifs with hPrune
  · exact ⟨hVal, hDom⟩
  · have hle : minVal (linearObj c) (R_side (midpointVal s)) ≤ (objUb : EReal) :=
      le_of_not_gt hPrune
    refine ⟨fun α v hcache ↦ ?_, fun α ↦ ?_⟩
    · dsimp only at hcache
      by_cases hα : α = midpointVal s
      · subst hα
        rw [Function.update_self, Option.some.injEq] at hcache
        exact ⟨hcache.symm, hcache ▸ hle⟩
      · rw [Function.update_of_ne hα] at hcache
        exact hVal α v hcache
    · dsimp only
      by_cases hα : α = midpointVal s
      · subst hα; simp
      · simp [hα, hDom α]

/-- Starting from any state with empty `candidates` and empty `cache`, `binarySearchIter`
maintains exact cache faithfulness: every stored entry equals `minVal (linearObj c) (R_side α)`
and is bounded above by `objUb`, and `candidates` is precisely the domain of `cache`. -/
theorem binarySearchIter_cache_sound {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) (k : ℕ) {s₀ : BinarySearchState}
    (hCand₀ : s₀.candidates = ∅) (hCache₀ : ∀ α, s₀.cache α = none) :
    let s := binarySearchIter R_side c objUb k s₀
    (∀ α v, s.cache α = some v → v = minVal (linearObj c) (R_side α) ∧ v ≤ (objUb : EReal)) ∧
      (∀ α, α ∈ s.candidates ↔ (s.cache α).isSome = true) := by
  induction k with
  | zero => simp [hCand₀, hCache₀]
  | succ k ih => exact binarySearchStep_cache_sound ih.1 ih.2

/-- Every candidate threshold `α` recorded by `binarySearchIter` from an initially empty state has
its exact child relaxation optimal value cached and bounded above by `objUb`. -/
theorem binarySearchIter_mem_candidates_cache_eq {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) (k : ℕ) {s₀ : BinarySearchState}
    (hCand₀ : s₀.candidates = ∅) (hCache₀ : ∀ α, s₀.cache α = none)
    {α : ℝ} (hα : α ∈ (binarySearchIter R_side c objUb k s₀).candidates) :
    (binarySearchIter R_side c objUb k s₀).cache α =
        some (minVal (linearObj c) (R_side α)) ∧
      minVal (linearObj c) (R_side α) ≤ (objUb : EReal) := by
  obtain ⟨hVal, hDom⟩ := binarySearchIter_cache_sound R_side c objUb k hCand₀ hCache₀
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hDom α).mp hα)
  obtain ⟨rfl, hvle⟩ := hVal α v hv
  exact ⟨hv, hvle⟩

/-- Single-step lower-bound soundness for left binary search: if `R_L (midpointVal s)` relaxes
`P_k ∩ leftHalfspace i (midpointVal s)`, then any `x ∈ P_k` with `linearObj c x ≤ objUb` and
`s.bBar ≤ x i` still satisfies `(binarySearchStep R_L c objUb s).bBar ≤ x i`. -/
theorem binarySearchStep_bBar_le_of_left_relax {n : ℕ} {P_k : Set (Fin n → ℝ)}
    {R_L : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ} {i : Fin n} {objUb : ℝ}
    {s : BinarySearchState} {x : Fin n → ℝ}
    (hRelax : P_k ∩ leftHalfspace i (midpointVal s) ⊆ R_L (midpointVal s))
    (hx : x ∈ P_k) (hObj : linearObj c x ≤ objUb) (hb : s.bBar ≤ x i) :
    (binarySearchStep R_L c objUb s).bBar ≤ x i := by
  rw [binarySearchStep_def]; dsimp only
  split_ifs with hPrune
  · exact remark_bound_tighten_left hRelax (Or.inr hPrune) hx hObj
  · exact hb

/-- Multi-step left binary search bound-tightening soundness: if `R_L α` relaxes
`P_k ∩ leftHalfspace i α` for all `α`, then for every feasible `x ∈ P_k` with `lbi ≤ x i` and
`linearObj c x ≤ objUb`, the tightened lower bound after `k` iterations satisfies `bBar ≤ x i`. -/
theorem leftBinarySearch_bBar_le {n : ℕ} {P_k : Set (Fin n → ℝ)}
    {R_L : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ} {i : Fin n} {objUb lbi : ℝ} (ubi : ℝ)
    {x : Fin n → ℝ} (hRelax : ∀ α, P_k ∩ leftHalfspace i α ⊆ R_L α)
    (hx : x ∈ P_k) (hlb : lbi ≤ x i) (hObj : linearObj c x ≤ objUb) (k : ℕ) :
    (binarySearchIter R_L c objUb k (initLeftState lbi ubi)).bBar ≤ x i := by
  induction k with
  | zero => simpa using hlb
  | succ k ih => exact binarySearchStep_bBar_le_of_left_relax (hRelax _) hx hObj ih

/-- Global-minimizer lower-bound soundness of multi-step left binary search when `objUb`
upper-bounds a feasible incumbent in `P` and `xStar ∈ P_k` minimizes `linearObj c` over `P`. -/
theorem leftBinarySearch_bBar_le_of_isMinOn {n : ℕ} {P P_k : Set (Fin n → ℝ)}
    {R_L : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ} {i : Fin n} {objUb lbi : ℝ} (ubi : ℝ)
    {xStar : Fin n → ℝ} (hRelax : ∀ α, P_k ∩ leftHalfspace i α ⊆ R_L α)
    (hInc : ∃ xInc ∈ P, linearObj c xInc ≤ objUb)
    (hxStar : xStar ∈ P_k) (hlb : lbi ≤ xStar i) (hMin : IsMinOn (linearObj c) P xStar) (k : ℕ) :
    (binarySearchIter R_L c objUb k (initLeftState lbi ubi)).bBar ≤ xStar i := by
  obtain ⟨xInc, hxInc, hIncUb⟩ := hInc
  exact leftBinarySearch_bBar_le ubi hRelax hxStar hlb ((hMin hxInc).trans hIncUb) k

/-- Single-step upper-bound soundness for right binary search: if `R_R (midpointVal s)` relaxes
`P_k ∩ rightHalfspace i (midpointVal s)`, then any `x ∈ P_k` with `linearObj c x ≤ objUb` and
`x i ≤ s.bBar` still satisfies `x i ≤ (binarySearchStep R_R c objUb s).bBar`. -/
theorem le_binarySearchStep_bBar_of_right_relax {n : ℕ} {P_k : Set (Fin n → ℝ)}
    {R_R : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ} {i : Fin n} {objUb : ℝ}
    {s : BinarySearchState} {x : Fin n → ℝ}
    (hRelax : P_k ∩ rightHalfspace i (midpointVal s) ⊆ R_R (midpointVal s))
    (hx : x ∈ P_k) (hObj : linearObj c x ≤ objUb) (hb : x i ≤ s.bBar) :
    x i ≤ (binarySearchStep R_R c objUb s).bBar := by
  rw [binarySearchStep_def]; dsimp only
  split_ifs with hPrune
  · exact remark_bound_tighten_right hRelax (Or.inr hPrune) hx hObj
  · exact hb

/-- Multi-step right binary search bound-tightening soundness: if `R_R α` relaxes
`P_k ∩ rightHalfspace i α` for all `α`, then for every feasible `x ∈ P_k` with `x i ≤ ubi` and
`linearObj c x ≤ objUb`, the tightened upper bound after `k` iterations satisfies `x i ≤ bBar`. -/
theorem le_rightBinarySearch_bBar {n : ℕ} {P_k : Set (Fin n → ℝ)}
    {R_R : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ} {i : Fin n} {objUb : ℝ} (lbi : ℝ) {ubi : ℝ}
    {x : Fin n → ℝ} (hRelax : ∀ α, P_k ∩ rightHalfspace i α ⊆ R_R α)
    (hx : x ∈ P_k) (hub : x i ≤ ubi) (hObj : linearObj c x ≤ objUb) (k : ℕ) :
    x i ≤ (binarySearchIter R_R c objUb k (initRightState lbi ubi)).bBar := by
  induction k with
  | zero => simpa using hub
  | succ k ih => exact le_binarySearchStep_bBar_of_right_relax (hRelax _) hx hObj ih

/-- Global-minimizer upper-bound soundness of multi-step right binary search when `objUb`
upper-bounds a feasible incumbent in `P` and `xStar ∈ P_k` minimizes `linearObj c` over `P`. -/
theorem le_rightBinarySearch_bBar_of_isMinOn {n : ℕ} {P P_k : Set (Fin n → ℝ)}
    {R_R : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ} {i : Fin n} {objUb : ℝ} (lbi : ℝ) {ubi : ℝ}
    {xStar : Fin n → ℝ} (hRelax : ∀ α, P_k ∩ rightHalfspace i α ⊆ R_R α)
    (hInc : ∃ xInc ∈ P, linearObj c xInc ≤ objUb)
    (hxStar : xStar ∈ P_k) (hub : xStar i ≤ ubi) (hMin : IsMinOn (linearObj c) P xStar) (k : ℕ) :
    xStar i ≤ (binarySearchIter R_R c objUb k (initRightState lbi ubi)).bBar := by
  obtain ⟨xInc, hxInc, hIncUb⟩ := hInc
  exact le_rightBinarySearch_bBar lbi hRelax hxStar hub ((hMin hxInc).trans hIncUb) k

/-- When `lbi ≤ ubi`, the tightened lower bound `bBar` from left binary search is monotonically
non-decreasing in the iteration count `k`. -/
theorem leftBinarySearch_bBar_mono {n : ℕ} (R_L : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) {lbi ubi : ℝ} (hlu : lbi ≤ ubi) :
    Monotone (fun k ↦ (binarySearchIter R_L c objUb k (initLeftState lbi ubi)).bBar) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases leftBinarySearch_bounds R_L c objUb hlu k with ⟨hp12, _, _, _, hbp1, _⟩
  rw [binarySearchIter_succ, binarySearchStep_def]; dsimp only
  split_ifs
  · rw [midpointVal_def]; linarith
  · exact le_rfl

/-- When `lbi ≤ ubi`, the tightened upper bound `bBar` from right binary search is monotonically
non-increasing in the iteration count `k`. -/
theorem rightBinarySearch_bBar_anti {n : ℕ} (R_R : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) {lbi ubi : ℝ} (hlu : lbi ≤ ubi) :
    Antitone (fun k ↦ (binarySearchIter R_R c objUb k (initRightState lbi ubi)).bBar) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases rightBinarySearch_bounds R_R c objUb hlu k with ⟨hp21, _, _, hp1b, _, _⟩
  rw [binarySearchIter_succ, binarySearchStep_def]; dsimp only
  split_ifs
  · rw [midpointVal_def]; linarith
  · exact le_rfl

/-- Joint tightened-interval soundness: every incumbent-competitive feasible point `x ∈ P_k` with
`x i ∈ Set.Icc lbi ubi` and `linearObj c x ≤ objUb` remains inside `Set.Icc bBar_L bBar_R`,
guaranteeing `bBar_L ≤ bBar_R`. -/
theorem tightened_interval_mem_of_feasible {n : ℕ} {P_k : Set (Fin n → ℝ)}
    {R_L R_R : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ} {i : Fin n} {objUb lbi ubi : ℝ}
    {x : Fin n → ℝ} (hRelaxL : ∀ α, P_k ∩ leftHalfspace i α ⊆ R_L α)
    (hRelaxR : ∀ α, P_k ∩ rightHalfspace i α ⊆ R_R α)
    (hx : x ∈ P_k) (hxBox : x i ∈ Set.Icc lbi ubi) (hObj : linearObj c x ≤ objUb) (kL kR : ℕ) :
    x i ∈ Set.Icc
      (binarySearchIter R_L c objUb kL (initLeftState lbi ubi)).bBar
      (binarySearchIter R_R c objUb kR (initRightState lbi ubi)).bBar :=
  ⟨leftBinarySearch_bBar_le ubi hRelaxL hx hxBox.1 hObj kL,
    le_rightBinarySearch_bBar lbi hRelaxR hx hxBox.2 hObj kR⟩

/-! ### Cached child evaluation and candidate branching score subroutine -/

/-- Evaluates a child relaxation at threshold `α` by returning `cache α` when present and solving
`minVal (linearObj c) (R_side α)` on a cache miss. -/
noncomputable def cachedOrSolve {n : ℕ} (cache : ℝ → Option EReal)
    (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (α : ℝ) : EReal :=
  match cache α with
  | some v => v
  | none => minVal (linearObj c) (R_side α)

/-- Unfolding equation for `cachedOrSolve`. -/
theorem cachedOrSolve_def {n : ℕ} (cache : ℝ → Option EReal)
    (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (α : ℝ) :
    cachedOrSolve cache R_side c α =
      match cache α with
      | some v => v
      | none => minVal (linearObj c) (R_side α) := rfl

/-- Evaluating `cachedOrSolve` against an empty cache solves `minVal (linearObj c) (R_side α)`. -/
@[simp, grind =]
theorem cachedOrSolve_empty {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (α : ℝ) :
    cachedOrSolve (fun _ ↦ none) R_side c α = minVal (linearObj c) (R_side α) := rfl

/-- Cache-hit evaluation of `cachedOrSolve`. -/
theorem cachedOrSolve_of_eq_some {n : ℕ} {cache : ℝ → Option EReal}
    {R_side : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ} {α : ℝ} {v : EReal} (h : cache α = some v) :
    cachedOrSolve cache R_side c α = v := by simp [cachedOrSolve, h]

/-- Cache-miss evaluation of `cachedOrSolve`. -/
theorem cachedOrSolve_of_eq_none {n : ℕ} {cache : ℝ → Option EReal}
    {R_side : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ} {α : ℝ} (h : cache α = none) :
    cachedOrSolve cache R_side c α = minVal (linearObj c) (R_side α) := by simp [cachedOrSolve, h]

/-- Whenever every stored entry in `cache` agrees with `minVal (linearObj c) ∘ R_side`,
`cachedOrSolve` returns `minVal (linearObj c) (R_side α)` at every threshold `α`. -/
theorem cachedOrSolve_eq_minVal {n : ℕ} {cache : ℝ → Option EReal}
    {R_side : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ}
    (hCache : ∀ α v, cache α = some v → v = minVal (linearObj c) (R_side α)) (α : ℝ) :
    cachedOrSolve cache R_side c α = minVal (linearObj c) (R_side α) := by
  rw [cachedOrSolve_def]
  cases h : cache α with
  | none => rfl
  | some v => exact hCache α v h

/-- Product strong branching score at candidate threshold `α`, reusing cached left and right
relaxation values `cacheL` and `cacheR` and solving missing child subproblems on demand. -/
noncomputable def evalCandidateScore {n : ℕ} (cacheL cacheR : ℝ → Option EReal)
    (R_L R_R : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (objp ε α : ℝ) : EReal :=
  branchingScore objp ε (cachedOrSolve cacheL R_L c α) (cachedOrSolve cacheR R_R c α)

/-- Unfolding equation for `evalCandidateScore`. -/
theorem evalCandidateScore_def {n : ℕ} (cacheL cacheR : ℝ → Option EReal)
    (R_L R_R : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (objp ε α : ℝ) :
    evalCandidateScore cacheL cacheR R_L R_R c objp ε α =
      branchingScore objp ε (cachedOrSolve cacheL R_L c α) (cachedOrSolve cacheR R_R c α) := rfl

/-- Evaluating `evalCandidateScore` with empty caches computes the product branching score directly
from `objL` and `objR`. -/
@[simp, grind =]
theorem evalCandidateScore_empty {n : ℕ} (R_L R_R : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objp ε α : ℝ) :
    evalCandidateScore (fun _ ↦ none) (fun _ ↦ none) R_L R_R c objp ε α =
      branchingScore objp ε (objL R_L c α) (objR R_R c α) := by
  rw [evalCandidateScore_def, cachedOrSolve_empty, cachedOrSolve_empty, objL_apply, objR_apply]

/-- Under cache faithfulness of `cacheL` and `cacheR`, `evalCandidateScore` coincides identically
with `branchingScore objp ε (objL R_L c α) (objR R_R c α)`. -/
theorem evalCandidateScore_eq_branchingScore {n : ℕ} {cacheL cacheR : ℝ → Option EReal}
    {R_L R_R : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ}
    (hCacheL : ∀ α v, cacheL α = some v → v = minVal (linearObj c) (R_L α))
    (hCacheR : ∀ α v, cacheR α = some v → v = minVal (linearObj c) (R_R α))
    (objp ε α : ℝ) :
    evalCandidateScore cacheL cacheR R_L R_R c objp ε α =
      branchingScore objp ε (objL R_L c α) (objR R_R c α) := by
  rw [evalCandidateScore_def, cachedOrSolve_eq_minVal hCacheL, cachedOrSolve_eq_minVal hCacheR,
    objL_apply, objR_apply]

/-- Incumbent branching selection state tracking the chosen variable `varIdx` (`none` prior to any
candidate evaluation), chosen branching point `alpha`, and best extended-real score `score`. -/
@[ext]
structure BranchSelection (n : ℕ) where
  /-- Selected variable index (`some i`), or `none` before any candidate improves over `⊥`. -/
  varIdx : Option (Fin n)
  /-- Selected spatial branching threshold. -/
  alpha : ℝ
  /-- Highest extended-real product branching score observed so far. -/
  score : EReal

/-- Initial sentinel selection `(none, 0, ⊥)` before scanning candidate variables and thresholds. -/
noncomputable def initBranchSelection (n : ℕ) : BranchSelection n :=
  { varIdx := none, alpha := 0, score := ⊥ }

/-- Unfolding equation for `initBranchSelection`. -/
theorem initBranchSelection_def (n : ℕ) : initBranchSelection n = ⟨none, 0, ⊥⟩ := rfl

@[simp, grind =] theorem initBranchSelection_varIdx (n : ℕ) :
    (initBranchSelection n).varIdx = none := rfl
@[simp, grind =] theorem initBranchSelection_alpha (n : ℕ) :
    (initBranchSelection n).alpha = 0 := rfl
@[simp, grind =] theorem initBranchSelection_score (n : ℕ) :
    (initBranchSelection n).score = ⊥ := rfl

/-- Strictly improving incumbent update: replaces `sel` by `(some i, α, scoreNew)` when
`sel.score < scoreNew`, and retains `sel` on ties or lower scores. -/
noncomputable def branchScoreUpdate {n : ℕ} (sel : BranchSelection n) (i : Fin n) (α : ℝ)
    (scoreNew : EReal) : BranchSelection n :=
  if sel.score < scoreNew then { varIdx := some i, alpha := α, score := scoreNew } else sel

/-- Unfolding equation for `branchScoreUpdate`. -/
theorem branchScoreUpdate_def {n : ℕ} (sel : BranchSelection n) (i : Fin n) (α : ℝ)
    (scoreNew : EReal) :
    branchScoreUpdate sel i α scoreNew =
      if sel.score < scoreNew then ⟨some i, α, scoreNew⟩ else sel := rfl

/-- When `sel.score < scoreNew`, `branchScoreUpdate` selects `(some i, α, scoreNew)`. -/
theorem branchScoreUpdate_of_lt {n : ℕ} {sel : BranchSelection n} {i : Fin n} {α : ℝ}
    {scoreNew : EReal} (h : sel.score < scoreNew) :
    branchScoreUpdate sel i α scoreNew = ⟨some i, α, scoreNew⟩ := by
  rw [branchScoreUpdate_def]; split_ifs; rfl

/-- When `scoreNew ≤ sel.score`, `branchScoreUpdate` leaves `sel` unchanged. -/
theorem branchScoreUpdate_of_le {n : ℕ} {sel : BranchSelection n} {i : Fin n} {α : ℝ}
    {scoreNew : EReal} (h : scoreNew ≤ sel.score) :
    branchScoreUpdate sel i α scoreNew = sel := by
  rw [branchScoreUpdate_def]; split_ifs with hlt
  · exact absurd hlt (not_lt_of_ge h)
  · rfl

/-- `branchScoreUpdate` updates the incumbent score to `max sel.score scoreNew`. -/
@[simp, grind =]
theorem score_branchScoreUpdate {n : ℕ} (sel : BranchSelection n) (i : Fin n) (α : ℝ)
    (scoreNew : EReal) :
    (branchScoreUpdate sel i α scoreNew).score = max sel.score scoreNew := by
  rw [branchScoreUpdate_def]; split_ifs with hlt
  · exact (max_eq_right hlt.le).symm
  · exact (max_eq_left (le_of_not_gt hlt)).symm

/-- `branchScoreUpdate` never decreases the incumbent score. -/
theorem le_score_branchScoreUpdate_left {n : ℕ} (sel : BranchSelection n) (i : Fin n) (α : ℝ)
    (scoreNew : EReal) : sel.score ≤ (branchScoreUpdate sel i α scoreNew).score := by
  rw [score_branchScoreUpdate]; exact le_max_left _ _

/-- `branchScoreUpdate` upper-bounds the newly evaluated candidate score `scoreNew`. -/
theorem le_score_branchScoreUpdate_right {n : ℕ} (sel : BranchSelection n) (i : Fin n) (α : ℝ)
    (scoreNew : EReal) : scoreNew ≤ (branchScoreUpdate sel i α scoreNew).score := by
  rw [score_branchScoreUpdate]; exact le_max_right _ _

/-! ### Per-variable search and full Extreme Strong Branching procedure -/

/-- Output of running left and right directional binary searches on a single coordinate, storing
the tightened coordinate bounds together with the terminal left and right search states. -/
@[ext]
structure VariableSearchResult where
  /-- Tightened coordinate lower bound. -/
  lbTight : ℝ
  /-- Tightened coordinate upper bound. -/
  ubTight : ℝ
  /-- Terminal state of the left-branch (`x_i ≤ α`) binary search. -/
  leftState : BinarySearchState
  /-- Terminal state of the right-branch (`x_i ≥ α`) binary search. -/
  rightState : BinarySearchState

/-- Combined finite set `B_L ∪ B_R` of candidate branching thresholds generated for a variable. -/
noncomputable def VariableSearchResult.candidatePoints (res : VariableSearchResult) : Finset ℝ :=
  res.leftState.candidates ∪ res.rightState.candidates

/-- Unfolding equation for `VariableSearchResult.candidatePoints`. -/
theorem VariableSearchResult.candidatePoints_def (res : VariableSearchResult) :
    res.candidatePoints = res.leftState.candidates ∪ res.rightState.candidates := rfl

/-- Membership characterization for `VariableSearchResult.candidatePoints`. -/
@[simp, grind =]
theorem VariableSearchResult.mem_candidatePoints_iff {res : VariableSearchResult} {α : ℝ} :
    α ∈ res.candidatePoints ↔ α ∈ res.leftState.candidates ∨ α ∈ res.rightState.candidates :=
  Finset.mem_union

/-- Executes `iterMax` iterations of left and right directional binary searches for variable `i`
over `[lb i, ub i]`, tightening `lbTight` from the left search and `ubTight` from the right. -/
noncomputable def runVariableSearch {n : ℕ} (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) :
    VariableSearchResult :=
  let sL := binarySearchIter (R_L i) c objUb iterMax (initLeftState (lb i) (ub i))
  let sR := binarySearchIter (R_R i) c objUb iterMax (initRightState (lb i) (ub i))
  { lbTight := sL.bBar, ubTight := sR.bBar, leftState := sL, rightState := sR }

/-- Unfolding equation for `runVariableSearch`. -/
theorem runVariableSearch_def {n : ℕ} (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) :
    runVariableSearch R_L R_R c objUb iterMax lb ub i =
      let sL := binarySearchIter (R_L i) c objUb iterMax (initLeftState (lb i) (ub i))
      let sR := binarySearchIter (R_R i) c objUb iterMax (initRightState (lb i) (ub i))
      ⟨sL.bBar, sR.bBar, sL, sR⟩ := rfl

@[simp, grind =] theorem runVariableSearch_lbTight {n : ℕ} (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) :
    (runVariableSearch R_L R_R c objUb iterMax lb ub i).lbTight =
      (binarySearchIter (R_L i) c objUb iterMax (initLeftState (lb i) (ub i))).bBar := rfl

@[simp, grind =] theorem runVariableSearch_ubTight {n : ℕ} (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) :
    (runVariableSearch R_L R_R c objUb iterMax lb ub i).ubTight =
      (binarySearchIter (R_R i) c objUb iterMax (initRightState (lb i) (ub i))).bBar := rfl

@[simp, grind =] theorem runVariableSearch_leftState {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (objUb : ℝ) (iterMax : ℕ)
    (lb ub : Fin n → ℝ) (i : Fin n) :
    (runVariableSearch R_L R_R c objUb iterMax lb ub i).leftState =
      binarySearchIter (R_L i) c objUb iterMax (initLeftState (lb i) (ub i)) := rfl

@[simp, grind =] theorem runVariableSearch_rightState {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (objUb : ℝ) (iterMax : ℕ)
    (lb ub : Fin n → ℝ) (i : Fin n) :
    (runVariableSearch R_L R_R c objUb iterMax lb ub i).rightState =
      binarySearchIter (R_R i) c objUb iterMax (initRightState (lb i) (ub i)) := rfl

/-- Literal transposed-bound per-variable search passing `ub i` to the left search's bound slot
and `lb i` to the right search's bound slot, so `lbTight` receives `rightState.bBar` and `ubTight`
receives `leftState.bBar`. -/
noncomputable def runVariableSearchLiteral {n : ℕ} (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) :
    VariableSearchResult :=
  let sL := binarySearchIter (R_L i) c objUb iterMax (initLeftStateLiteral (lb i) (ub i))
  let sR := binarySearchIter (R_R i) c objUb iterMax (initRightStateLiteral (lb i) (ub i))
  { lbTight := sR.bBar, ubTight := sL.bBar, leftState := sL, rightState := sR }

/-- Unfolding equation for `runVariableSearchLiteral`. -/
theorem runVariableSearchLiteral_def {n : ℕ} (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) :
    runVariableSearchLiteral R_L R_R c objUb iterMax lb ub i =
      let sL := binarySearchIter (R_L i) c objUb iterMax (initLeftStateLiteral (lb i) (ub i))
      let sR := binarySearchIter (R_R i) c objUb iterMax (initRightStateLiteral (lb i) (ub i))
      ⟨sR.bBar, sL.bBar, sL, sR⟩ := rfl

@[simp, grind =] theorem runVariableSearchLiteral_lbTight {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (objUb : ℝ) (iterMax : ℕ)
    (lb ub : Fin n → ℝ) (i : Fin n) :
    (runVariableSearchLiteral R_L R_R c objUb iterMax lb ub i).lbTight =
      (binarySearchIter (R_R i) c objUb iterMax (initRightStateLiteral (lb i) (ub i))).bBar := rfl

@[simp, grind =] theorem runVariableSearchLiteral_ubTight {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (objUb : ℝ) (iterMax : ℕ)
    (lb ub : Fin n → ℝ) (i : Fin n) :
    (runVariableSearchLiteral R_L R_R c objUb iterMax lb ub i).ubTight =
      (binarySearchIter (R_L i) c objUb iterMax (initLeftStateLiteral (lb i) (ub i))).bBar := rfl

/-- Every candidate threshold produced by `runVariableSearch` lies in `[lb i, ub i]` whenever
`lb i ≤ ub i`. -/
theorem runVariableSearch_candidates_mem_Icc {n : ℕ} (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) (iterMax : ℕ) {lb ub : Fin n → ℝ} {i : Fin n} (hlu : lb i ≤ ub i) :
    ∀ α ∈ (runVariableSearch R_L R_R c objUb iterMax lb ub i).candidatePoints,
      α ∈ Set.Icc (lb i) (ub i) := by
  intro α hα
  rcases VariableSearchResult.mem_candidatePoints_iff.mp hα with hL | hR
  · exact (leftBinarySearch_bounds (R_L i) c objUb hlu iterMax).2.2.2.2.2 α hL
  · exact (rightBinarySearch_bounds (R_R i) c objUb hlu iterMax).2.2.2.2.2 α hR

/-- Every candidate threshold produced by `runVariableSearch` lies strictly inside
`Set.Ioo (lb i) (ub i)` whenever `lb i < ub i`. -/
theorem runVariableSearch_candidates_mem_Ioo {n : ℕ} (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) (iterMax : ℕ) {lb ub : Fin n → ℝ} {i : Fin n} (hlu : lb i < ub i) :
    ∀ α ∈ (runVariableSearch R_L R_R c objUb iterMax lb ub i).candidatePoints,
      α ∈ Set.Ioo (lb i) (ub i) := by
  intro α hα
  rcases VariableSearchResult.mem_candidatePoints_iff.mp hα with hL | hR
  · exact (leftBinarySearch_candidates_mem_Ioo (R_L i) c objUb hlu iterMax).2.2.2 α hL
  · exact (rightBinarySearch_candidates_mem_Ioo (R_R i) c objUb hlu iterMax).2.2.2 α hR

/-- Initial-midpoint retention: when `1 ≤ iterMax`, the left and right child relaxations at
`(lb i + ub i) / 2` contain `P_k ∩ leftHalfspace i ((lb i + ub i) / 2)` and
`P_k ∩ rightHalfspace i ((lb i + ub i) / 2)`, and `P_k` contains a point `x` with
`linearObj c x ≤ objUb`, `(lb i + ub i) / 2` lies in
`(runVariableSearch R_L R_R c objUb iterMax lb ub i).candidatePoints`. -/
theorem midpoint_mem_candidatePoints_of_feasible {n : ℕ} {P_k : Set (Fin n → ℝ)}
    {R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ} {objUb : ℝ} {iterMax : ℕ}
    {lb ub : Fin n → ℝ} {i : Fin n} (hIter : 1 ≤ iterMax)
    (hRelaxL : P_k ∩ leftHalfspace i ((lb i + ub i) / 2) ⊆ R_L i ((lb i + ub i) / 2))
    (hRelaxR : P_k ∩ rightHalfspace i ((lb i + ub i) / 2) ⊆ R_R i ((lb i + ub i) / 2))
    (hFeas : ∃ x ∈ P_k, linearObj c x ≤ objUb) :
    (lb i + ub i) / 2 ∈ (runVariableSearch R_L R_R c objUb iterMax lb ub i).candidatePoints := by
  obtain ⟨x, hxP, hxUb⟩ := hFeas
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hIter
  rw [add_comm 1 k, VariableSearchResult.mem_candidatePoints_iff]
  let α₀ : ℝ := (lb i + ub i) / 2
  rcases le_total (x i) α₀ with hxL | hxR
  · left
    have hvalL : minVal (linearObj c) (R_L i α₀) ≤ (objUb : EReal) :=
      (minVal_le_of_mem (hRelaxL ⟨hxP, mem_leftHalfspace_iff.mpr hxL⟩)).trans
        (EReal.coe_le_coe_iff.mpr hxUb)
    rw [runVariableSearch_leftState, binarySearchIter_succ_apply]
    apply subset_candidates_binarySearchIter
    rw [binarySearchStep_of_unpruned (by simpa [α₀] using hvalL)]; simp
  · right
    have hvalR : minVal (linearObj c) (R_R i α₀) ≤ (objUb : EReal) :=
      (minVal_le_of_mem (hRelaxR ⟨hxP, mem_rightHalfspace_iff.mpr hxR⟩)).trans
        (EReal.coe_le_coe_iff.mpr hxUb)
    rw [runVariableSearch_rightState, binarySearchIter_succ_apply]
    apply subset_candidates_binarySearchIter
    rw [binarySearchStep_of_unpruned (by simpa [α₀] using hvalR)]; simp

/-- Candidate non-emptiness theorem: whenever `1 ≤ iterMax`, the initial-midpoint child relaxations
are valid relaxations of `P_k`, and `P_k` contains an incumbent-competitive point,
`runVariableSearch` produces a non-empty candidate set for coordinate `i`. -/
theorem candidatePoints_nonempty_of_feasible {n : ℕ} {P_k : Set (Fin n → ℝ)}
    {R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ} {objUb : ℝ} {iterMax : ℕ}
    {lb ub : Fin n → ℝ} {i : Fin n} (hIter : 1 ≤ iterMax)
    (hRelaxL : P_k ∩ leftHalfspace i ((lb i + ub i) / 2) ⊆ R_L i ((lb i + ub i) / 2))
    (hRelaxR : P_k ∩ rightHalfspace i ((lb i + ub i) / 2) ⊆ R_R i ((lb i + ub i) / 2))
    (hFeas : ∃ x ∈ P_k, linearObj c x ≤ objUb) :
    (runVariableSearch R_L R_R c objUb iterMax lb ub i).candidatePoints.Nonempty :=
  ⟨(lb i + ub i) / 2, midpoint_mem_candidatePoints_of_feasible hIter hRelaxL hRelaxR hFeas⟩

/-- Sequentially evaluates a list of candidate branching thresholds `αs` for coordinate `i`,
updating the incumbent `BranchSelection` via `branchScoreUpdate` and `evalCandidateScore`. -/
noncomputable def evalVariableCandidates {n : ℕ}
    (cacheL cacheR : ℝ → Option EReal) (R_L R_R : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objp ε : ℝ) (i : Fin n)
    (sel : BranchSelection n) (αs : List ℝ) : BranchSelection n :=
  αs.foldl
    (fun acc α ↦ branchScoreUpdate acc i α (evalCandidateScore cacheL cacheR R_L R_R c objp ε α))
    sel

/-- Unfolding equation for `evalVariableCandidates`. -/
theorem evalVariableCandidates_def {n : ℕ}
    (cacheL cacheR : ℝ → Option EReal) (R_L R_R : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objp ε : ℝ) (i : Fin n) (sel : BranchSelection n) (αs : List ℝ) :
    evalVariableCandidates cacheL cacheR R_L R_R c objp ε i sel αs =
      αs.foldl
        (fun acc α ↦
          branchScoreUpdate acc i α (evalCandidateScore cacheL cacheR R_L R_R c objp ε α))
        sel := rfl

@[simp, grind =] theorem evalVariableCandidates_nil {n : ℕ}
    (cacheL cacheR : ℝ → Option EReal) (R_L R_R : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objp ε : ℝ) (i : Fin n) (sel : BranchSelection n) :
    evalVariableCandidates cacheL cacheR R_L R_R c objp ε i sel [] = sel := rfl

@[simp, grind =] theorem evalVariableCandidates_cons {n : ℕ}
    (cacheL cacheR : ℝ → Option EReal) (R_L R_R : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objp ε : ℝ) (i : Fin n) (sel : BranchSelection n) (α : ℝ) (αs : List ℝ) :
    evalVariableCandidates cacheL cacheR R_L R_R c objp ε i sel (α :: αs) =
      evalVariableCandidates cacheL cacheR R_L R_R c objp ε i
        (branchScoreUpdate sel i α (evalCandidateScore cacheL cacheR R_L R_R c objp ε α)) αs := rfl

/-- Evaluates all candidate branching points in `res.candidatePoints` (sorted in non-decreasing
real order) for coordinate `i`. -/
noncomputable def selectFromVariableSearch {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (objp ε : ℝ)
    (i : Fin n) (res : VariableSearchResult) (sel : BranchSelection n) : BranchSelection n :=
  evalVariableCandidates res.leftState.cache res.rightState.cache (R_L i) (R_R i) c objp ε i sel
    (res.candidatePoints.sort (· ≤ ·))

/-- Unfolding equation for `selectFromVariableSearch`. -/
theorem selectFromVariableSearch_def {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (objp ε : ℝ)
    (i : Fin n) (res : VariableSearchResult) (sel : BranchSelection n) :
    selectFromVariableSearch R_L R_R c objp ε i res sel =
      evalVariableCandidates res.leftState.cache res.rightState.cache (R_L i) (R_R i) c objp ε i sel
        (res.candidatePoints.sort (· ≤ ·)) := rfl

/-- Complete node-level output of Extreme Strong Branching, bundling the tightened coordinate
lower and upper bounds `lbTight` and `ubTight` with the winning `BranchSelection`. -/
@[ext]
structure ExtremeStrongBranchingOutput (n : ℕ) where
  /-- Tightened coordinate lower bounds across all `n` variables. -/
  lbTight : Fin n → ℝ
  /-- Tightened coordinate upper bounds across all `n` variables. -/
  ubTight : Fin n → ℝ
  /-- Selected branching variable, branching threshold, and maximum product score. -/
  selection : BranchSelection n

/-- Node-level Extreme Strong Branching procedure: runs `iterMax` iterations of left and right
binary searches with bound tightening for every coordinate `i : Fin n`, then evaluates all
collected candidate points across `List.finRange n` in deterministic sorted order to select the
variable and branching threshold maximizing the strong branching product score. -/
noncomputable def extremeStrongBranching {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) : ExtremeStrongBranchingOutput n :=
  let varResults := fun i ↦ runVariableSearch R_L R_R c objUb iterMax lb ub i
  { lbTight := fun i ↦ (varResults i).lbTight
    ubTight := fun i ↦ (varResults i).ubTight
    selection := (List.finRange n).foldl
      (fun acc i ↦ selectFromVariableSearch R_L R_R c objp ε i (varResults i) acc)
      (initBranchSelection n) }

/-- Unfolding equation for `extremeStrongBranching`. -/
theorem extremeStrongBranching_def {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) :
    extremeStrongBranching R_L R_R c objUb objp ε iterMax lb ub =
      let varResults := fun i ↦ runVariableSearch R_L R_R c objUb iterMax lb ub i
      { lbTight := fun i ↦ (varResults i).lbTight
        ubTight := fun i ↦ (varResults i).ubTight
        selection := (List.finRange n).foldl
          (fun acc i ↦ selectFromVariableSearch R_L R_R c objp ε i (varResults i) acc)
          (initBranchSelection n) } := rfl

@[simp, grind =] theorem extremeStrongBranching_lbTight {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) :
    (extremeStrongBranching R_L R_R c objUb objp ε iterMax lb ub).lbTight i =
      (runVariableSearch R_L R_R c objUb iterMax lb ub i).lbTight := rfl

@[simp, grind =] theorem extremeStrongBranching_ubTight {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) :
    (extremeStrongBranching R_L R_R c objUb objp ε iterMax lb ub).ubTight i =
      (runVariableSearch R_L R_R c objUb iterMax lb ub i).ubTight := rfl

/-- Literal transposed-bound variant of `extremeStrongBranching` using `runVariableSearchLiteral`
for each variable `i : Fin n`. -/
noncomputable def extremeStrongBranchingLiteral {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) : ExtremeStrongBranchingOutput n :=
  let varResults := fun i ↦ runVariableSearchLiteral R_L R_R c objUb iterMax lb ub i
  { lbTight := fun i ↦ (varResults i).lbTight
    ubTight := fun i ↦ (varResults i).ubTight
    selection := (List.finRange n).foldl
      (fun acc i ↦ selectFromVariableSearch R_L R_R c objp ε i (varResults i) acc)
      (initBranchSelection n) }

/-- Unfolding equation for `extremeStrongBranchingLiteral`. -/
theorem extremeStrongBranchingLiteral_def {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) :
    extremeStrongBranchingLiteral R_L R_R c objUb objp ε iterMax lb ub =
      let varResults := fun i ↦ runVariableSearchLiteral R_L R_R c objUb iterMax lb ub i
      { lbTight := fun i ↦ (varResults i).lbTight
        ubTight := fun i ↦ (varResults i).ubTight
        selection := (List.finRange n).foldl
          (fun acc i ↦ selectFromVariableSearch R_L R_R c objp ε i (varResults i) acc)
          (initBranchSelection n) } := rfl

@[simp, grind =] theorem extremeStrongBranchingLiteral_lbTight {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) :
    (extremeStrongBranchingLiteral R_L R_R c objUb objp ε iterMax lb ub).lbTight i =
      (runVariableSearchLiteral R_L R_R c objUb iterMax lb ub i).lbTight := rfl

@[simp, grind =] theorem extremeStrongBranchingLiteral_ubTight {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) :
    (extremeStrongBranchingLiteral R_L R_R c objUb objp ε iterMax lb ub).ubTight i =
      (runVariableSearchLiteral R_L R_R c objUb iterMax lb ub i).ubTight := rfl

/-! ### Comparison of literal and repaired bound trajectories -/

private theorem binarySearchIter_search_fields_eq {n : ℕ} (R_side : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objUb : ℝ) (k : ℕ) {s₁ s₂ : BinarySearchState}
    (hp1 : s₁.p1 = s₂.p1) (hp2 : s₁.p2 = s₂.p2)
    (hCand : s₁.candidates = s₂.candidates) (hCache : s₁.cache = s₂.cache) :
    let t₁ := binarySearchIter R_side c objUb k s₁
    let t₂ := binarySearchIter R_side c objUb k s₂
    t₁.p1 = t₂.p1 ∧ t₁.p2 = t₂.p2 ∧ t₁.candidates = t₂.candidates ∧ t₁.cache = t₂.cache := by
  induction k with
  | zero => exact ⟨hp1, hp2, hCand, hCache⟩
  | succ k ih =>
      rcases ih with ⟨ihp1, ihp2, ihCand, ihCache⟩
      have hmid : midpointVal (binarySearchIter R_side c objUb k s₁) =
          midpointVal (binarySearchIter R_side c objUb k s₂) := by
        rw [midpointVal_def, midpointVal_def, ihp1, ihp2]
      dsimp only
      rw [binarySearchIter_succ, binarySearchIter_succ, binarySearchStep_def, binarySearchStep_def]
      dsimp only; rw [hmid, ihp1, ihp2, ihCand, ihCache]
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- `runVariableSearchLiteral` explores the exact same candidate branching points as
`runVariableSearch`, differing only in which bound slot receives the pruning updates. -/
theorem runVariableSearchLiteral_candidatePoints_eq {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) :
    (runVariableSearchLiteral R_L R_R c objUb iterMax lb ub i).candidatePoints =
      (runVariableSearch R_L R_R c objUb iterMax lb ub i).candidatePoints := by
  have hL := binarySearchIter_search_fields_eq (R_L i) c objUb iterMax
    (s₁ := initLeftStateLiteral (lb i) (ub i)) (s₂ := initLeftState (lb i) (ub i)) rfl rfl rfl rfl
  have hR := binarySearchIter_search_fields_eq (R_R i) c objUb iterMax
    (s₁ := initRightStateLiteral (lb i) (ub i)) (s₂ := initRightState (lb i) (ub i)) rfl rfl rfl rfl
  rw [VariableSearchResult.candidatePoints_def, VariableSearchResult.candidatePoints_def,
    runVariableSearchLiteral_def, runVariableSearch_def]
  dsimp only; rw [hL.2.2.1, hR.2.2.1]

/-- `extremeStrongBranchingLiteral` produces the exact same branching selection
`(varIdx, alpha, score)` as `extremeStrongBranching`, isolating the discrepancy to `lbTight` and
`ubTight`. -/
theorem extremeStrongBranchingLiteral_selection_eq {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) :
    (extremeStrongBranchingLiteral R_L R_R c objUb objp ε iterMax lb ub).selection =
      (extremeStrongBranching R_L R_R c objUb objp ε iterMax lb ub).selection := by
  rw [extremeStrongBranchingLiteral_def, extremeStrongBranching_def]; dsimp only
  congr 1; funext acc i
  have hL := binarySearchIter_search_fields_eq (R_L i) c objUb iterMax
    (s₁ := initLeftStateLiteral (lb i) (ub i)) (s₂ := initLeftState (lb i) (ub i)) rfl rfl rfl rfl
  have hR := binarySearchIter_search_fields_eq (R_R i) c objUb iterMax
    (s₁ := initRightStateLiteral (lb i) (ub i)) (s₂ := initRightState (lb i) (ub i)) rfl rfl rfl rfl
  rw [selectFromVariableSearch_def, selectFromVariableSearch_def,
    runVariableSearchLiteral_candidatePoints_eq,
    runVariableSearchLiteral_def, runVariableSearch_def]
  dsimp only; rw [hL.2.2.2, hR.2.2.2]

/-! ### Flagship correctness and score-maximality theorems -/

private theorem score_le_evalVariableCandidates {n : ℕ}
    (cacheL cacheR : ℝ → Option EReal) (R_L R_R : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objp ε : ℝ) (i : Fin n) (sel : BranchSelection n) (αs : List ℝ) :
    sel.score ≤ (evalVariableCandidates cacheL cacheR R_L R_R c objp ε i sel αs).score := by
  induction αs generalizing sel with
  | nil => exact le_rfl
  | cons α αs ih =>
      rw [evalVariableCandidates_cons]
      exact (le_score_branchScoreUpdate_left sel i α _).trans (ih _)

private theorem mem_score_le_evalVariableCandidates {n : ℕ}
    (cacheL cacheR : ℝ → Option EReal) (R_L R_R : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objp ε : ℝ) (i : Fin n) (sel : BranchSelection n)
    {αs : List ℝ} {α : ℝ} (hα : α ∈ αs) :
    evalCandidateScore cacheL cacheR R_L R_R c objp ε α ≤
      (evalVariableCandidates cacheL cacheR R_L R_R c objp ε i sel αs).score := by
  induction αs generalizing sel with
  | nil => cases hα
  | cons a αs ih =>
      rw [evalVariableCandidates_cons]
      rcases List.mem_cons.mp hα with rfl | hmem
      · exact (le_score_branchScoreUpdate_right sel i α _).trans
          (score_le_evalVariableCandidates cacheL cacheR R_L R_R c objp ε i _ αs)
      · exact ih _ hmem

private theorem evalVariableCandidates_provenance {n : ℕ}
    (cacheL cacheR : ℝ → Option EReal) (R_L R_R : ℝ → Set (Fin n → ℝ))
    (c : Fin n → ℝ) (objp ε : ℝ) (i : Fin n) (sel : BranchSelection n) (αs : List ℝ)
    {P : BranchSelection n → Prop} (hInit : P sel)
    (hStep : ∀ α ∈ αs, P ⟨some i, α, evalCandidateScore cacheL cacheR R_L R_R c objp ε α⟩) :
    P (evalVariableCandidates cacheL cacheR R_L R_R c objp ε i sel αs) := by
  induction αs generalizing sel with
  | nil => exact hInit
  | cons a αs ih =>
      rw [evalVariableCandidates_cons]
      refine ih _ ?_ fun α hα ↦ hStep α (List.mem_cons_of_mem a hα)
      rw [branchScoreUpdate_def]; split_ifs
      · exact hStep a List.mem_cons_self
      · exact hInit

private theorem runVariableSearch_evalCandidateScore_eq {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) (α : ℝ) :
    let res := runVariableSearch R_L R_R c objUb iterMax lb ub i
    evalCandidateScore res.leftState.cache res.rightState.cache (R_L i) (R_R i) c objp ε α =
      branchingScore objp ε (objL (R_L i) c α) (objR (R_R i) c α) := by
  have hCacheL := (binarySearchIter_cache_sound (R_L i) c objUb iterMax
    (initLeftState_candidates (lb i) (ub i)) (initLeftState_cache (lb i) (ub i))).1
  have hCacheR := (binarySearchIter_cache_sound (R_R i) c objUb iterMax
    (initRightState_candidates (lb i) (ub i)) (initRightState_cache (lb i) (ub i))).1
  exact evalCandidateScore_eq_branchingScore
    (fun β v hv ↦ (hCacheL β v hv).1) (fun β v hv ↦ (hCacheR β v hv).1) objp ε α

private theorem score_le_selectFromVariableSearch {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (objp ε : ℝ)
    (i : Fin n) (res : VariableSearchResult) (sel : BranchSelection n) :
    sel.score ≤ (selectFromVariableSearch R_L R_R c objp ε i res sel).score :=
  score_le_evalVariableCandidates _ _ _ _ _ _ _ _ sel _

private theorem mem_score_le_selectFromVariableSearch {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ) (i : Fin n) (sel : BranchSelection n)
    {α : ℝ} (hα : α ∈ (runVariableSearch R_L R_R c objUb iterMax lb ub i).candidatePoints) :
    let res := runVariableSearch R_L R_R c objUb iterMax lb ub i
    branchingScore objp ε (objL (R_L i) c α) (objR (R_R i) c α) ≤
      (selectFromVariableSearch R_L R_R c objp ε i res sel).score := by
  dsimp only
  rw [← runVariableSearch_evalCandidateScore_eq R_L R_R c objUb objp ε iterMax lb ub i α,
    selectFromVariableSearch_def]
  exact mem_score_le_evalVariableCandidates _ _ _ _ _ _ _ i sel ((Finset.mem_sort (· ≤ ·)).mpr hα)

private theorem foldl_selectFromVariableSearch_dominates {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ)
    (is : List (Fin n)) (sel : BranchSelection n) :
    let varResults := fun j ↦ runVariableSearch R_L R_R c objUb iterMax lb ub j
    let finalSel := is.foldl
      (fun acc j ↦ selectFromVariableSearch R_L R_R c objp ε j (varResults j) acc) sel
    sel.score ≤ finalSel.score ∧
      ∀ j ∈ is, ∀ α ∈ (varResults j).candidatePoints,
        branchingScore objp ε (objL (R_L j) c α) (objR (R_R j) c α) ≤ finalSel.score := by
  induction is generalizing sel with
  | nil => exact ⟨le_rfl, fun _ hj ↦ absurd hj List.not_mem_nil⟩
  | cons i₀ is ih =>
      dsimp only [List.foldl_cons]
      obtain ⟨hMono, hDom⟩ := ih (selectFromVariableSearch R_L R_R c objp ε i₀
        (runVariableSearch R_L R_R c objUb iterMax lb ub i₀) sel)
      refine ⟨(score_le_selectFromVariableSearch R_L R_R c objp ε i₀ _ sel).trans hMono,
        fun j hj α hα ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj_tl
      · exact (mem_score_le_selectFromVariableSearch R_L R_R c objUb objp ε iterMax lb ub
          j sel hα).trans hMono
      · exact hDom j hj_tl α hα

private theorem foldl_selectFromVariableSearch_provenance {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ)
    (is : List (Fin n)) (sel : BranchSelection n)
    (hInit : sel = initBranchSelection n ∨
      ∃ iStar : Fin n,
        sel.varIdx = some iStar ∧
        sel.alpha ∈ (runVariableSearch R_L R_R c objUb iterMax lb ub iStar).candidatePoints ∧
        sel.score = branchingScore objp ε
          (objL (R_L iStar) c sel.alpha) (objR (R_R iStar) c sel.alpha)) :
    let varResults := fun j ↦ runVariableSearch R_L R_R c objUb iterMax lb ub j
    let finalSel := is.foldl
      (fun acc j ↦ selectFromVariableSearch R_L R_R c objp ε j (varResults j) acc) sel
    finalSel = initBranchSelection n ∨
      ∃ iStar : Fin n,
        finalSel.varIdx = some iStar ∧
        finalSel.alpha ∈
          (runVariableSearch R_L R_R c objUb iterMax lb ub iStar).candidatePoints ∧
        finalSel.score = branchingScore objp ε
          (objL (R_L iStar) c finalSel.alpha) (objR (R_R iStar) c finalSel.alpha) := by
  induction is generalizing sel with
  | nil => exact hInit
  | cons i₀ is ih =>
      dsimp only [List.foldl_cons]
      apply ih
      rw [selectFromVariableSearch_def]
      refine evalVariableCandidates_provenance
        (P := fun s ↦ s = initBranchSelection n ∨
          ∃ iStar : Fin n,
            s.varIdx = some iStar ∧
            s.alpha ∈ (runVariableSearch R_L R_R c objUb iterMax lb ub iStar).candidatePoints ∧
            s.score = branchingScore objp ε
              (objL (R_L iStar) c s.alpha) (objR (R_R iStar) c s.alpha))
        _ _ _ _ _ _ _ i₀ sel _ hInit fun α hαSort ↦ ?_
      have hα : α ∈ (runVariableSearch R_L R_R c objUb iterMax lb ub i₀).candidatePoints :=
        (Finset.mem_sort (· ≤ ·)).mp hαSort
      exact Or.inr ⟨i₀, rfl, hα,
        runVariableSearch_evalCandidateScore_eq R_L R_R c objUb objp ε iterMax lb ub i₀ α⟩

/-- Unconditional box-shrinking property of `extremeStrongBranching`: whenever `lb i ≤ ub i` for
every coordinate `i`, `lb i ≤ out.lbTight i` and `out.ubTight i ≤ ub i`. -/
theorem extremeStrongBranching_tight_subset_box {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) {lb ub : Fin n → ℝ} (hBox : ∀ i, lb i ≤ ub i) :
    let out := extremeStrongBranching R_L R_R c objUb objp ε iterMax lb ub
    ∀ i, lb i ≤ out.lbTight i ∧ out.ubTight i ≤ ub i := fun i ↦
  ⟨(leftBinarySearch_bounds (R_L i) c objUb (hBox i) iterMax).2.2.2.1,
    (rightBinarySearch_bounds (R_R i) c objUb (hBox i) iterMax).2.2.2.2.1⟩

/-- Node-level bound-tightening soundness of `extremeStrongBranching`: if `R_L i α` and `R_R i α`
relax `P_k ∩ leftHalfspace i α` and `P_k ∩ rightHalfspace i α` for all `i` and `α`, then every
feasible point `x ∈ P_k` within `[lb, ub]` satisfying `linearObj c x ≤ objUb` remains inside the
tightened box `[out.lbTight, out.ubTight] ⊆ [lb, ub]`. -/
theorem extremeStrongBranching_bounds_sound {n : ℕ}
    {P_k : Set (Fin n → ℝ)} {R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {objUb : ℝ} (objp ε : ℝ) (iterMax : ℕ) {lb ub x : Fin n → ℝ}
    (hRelaxL : ∀ i α, P_k ∩ leftHalfspace i α ⊆ R_L i α)
    (hRelaxR : ∀ i α, P_k ∩ rightHalfspace i α ⊆ R_R i α)
    (hx : x ∈ P_k) (hxBox : ∀ i, lb i ≤ x i ∧ x i ≤ ub i) (hObj : linearObj c x ≤ objUb) :
    let out := extremeStrongBranching R_L R_R c objUb objp ε iterMax lb ub
    ∀ i, (out.lbTight i ≤ x i ∧ x i ≤ out.ubTight i) ∧
      (lb i ≤ out.lbTight i ∧ out.ubTight i ≤ ub i) := by
  intro out i
  have hlu : lb i ≤ ub i := (hxBox i).1.trans (hxBox i).2
  exact ⟨⟨leftBinarySearch_bBar_le (ub i) (hRelaxL i) hx (hxBox i).1 hObj iterMax,
      le_rightBinarySearch_bBar (lb i) (hRelaxR i) hx (hxBox i).2 hObj iterMax⟩,
    (leftBinarySearch_bounds (R_L i) c objUb hlu iterMax).2.2.2.1,
    (rightBinarySearch_bounds (R_R i) c objUb hlu iterMax).2.2.2.2.1⟩

/-- When no variable generates any unpruned candidate branching point, `extremeStrongBranching`
returns the initial sentinel `initBranchSelection n` (`varIdx = none`, `alpha = 0`, `score = ⊥`). -/
theorem extremeStrongBranching_selection_of_candidates_empty {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp ε : ℝ) (iterMax : ℕ) (lb ub : Fin n → ℝ)
    (hEmpty : ∀ i, (runVariableSearch R_L R_R c objUb iterMax lb ub i).candidatePoints = ∅) :
    (extremeStrongBranching R_L R_R c objUb objp ε iterMax lb ub).selection =
      initBranchSelection n := by
  rw [extremeStrongBranching_def]; dsimp only
  suffices ∀ (is : List (Fin n)) (sel : BranchSelection n),
      is.foldl (fun acc i ↦ selectFromVariableSearch R_L R_R c objp ε i
        (runVariableSearch R_L R_R c objUb iterMax lb ub i) acc) sel = sel from
    this (List.finRange n) (initBranchSelection n)
  intro is sel
  induction is generalizing sel with
  | nil => rfl
  | cons i₀ is ih =>
      rw [List.foldl_cons, selectFromVariableSearch_def, hEmpty i₀, Finset.sort_empty,
        evalVariableCandidates_nil, ih]

/-- Score-maximality theorem for `extremeStrongBranching`: for `0 < ε`, whenever at least one
variable has a non-empty candidate set, `out.selection` selects a valid variable `iStar : Fin n`
and explored threshold `out.selection.alpha ∈ (runVariableSearch ... iStar).candidatePoints` whose
score equals the true product branching score, satisfies `((ε ^ 2 : ℝ) : EReal) ≤ score`, and
dominates the product branching score of every candidate threshold across all `i : Fin n`. -/
theorem extremeStrongBranching_score_maximal {n : ℕ}
    (R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ)
    (objUb objp : ℝ) {ε : ℝ} (iterMax : ℕ) (lb ub : Fin n → ℝ) (hε : 0 < ε)
    (hCand : ∃ i, (runVariableSearch R_L R_R c objUb iterMax lb ub i).candidatePoints.Nonempty) :
    let out := extremeStrongBranching R_L R_R c objUb objp ε iterMax lb ub
    ∃ iStar : Fin n,
      out.selection.varIdx = some iStar ∧
      out.selection.alpha ∈
        (runVariableSearch R_L R_R c objUb iterMax lb ub iStar).candidatePoints ∧
      out.selection.score = branchingScore objp ε
        (objL (R_L iStar) c out.selection.alpha) (objR (R_R iStar) c out.selection.alpha) ∧
      ((ε ^ 2 : ℝ) : EReal) ≤ out.selection.score ∧
      ∀ (i : Fin n),
        ∀ α ∈ (runVariableSearch R_L R_R c objUb iterMax lb ub i).candidatePoints,
          branchingScore objp ε (objL (R_L i) c α) (objR (R_R i) c α) ≤ out.selection.score := by
  intro out
  have hDom := (foldl_selectFromVariableSearch_dominates R_L R_R c objUb objp ε iterMax lb ub
    (List.finRange n) (initBranchSelection n)).2
  have hProv := foldl_selectFromVariableSearch_provenance R_L R_R c objUb objp ε iterMax lb ub
    (List.finRange n) (initBranchSelection n) (Or.inl rfl)
  obtain ⟨i₀, α₀, hα₀⟩ := hCand
  have hScorePos : ((ε ^ 2 : ℝ) : EReal) ≤ out.selection.score :=
    (coe_sq_le_branchingScore hε _ _).trans (hDom i₀ (List.mem_finRange i₀) α₀ hα₀)
  rcases hProv with hInit | ⟨iStar, hVar, hAlpha, hScoreEq⟩
  · exfalso
    have hBot : out.selection.score = ⊥ := by
      change ((List.finRange n).foldl _ (initBranchSelection n)).score = ⊥
      rw [hInit, initBranchSelection_score]
    rw [hBot] at hScorePos
    exact (EReal.bot_lt_coe (ε ^ 2)).not_ge hScorePos
  · exact ⟨iStar, hVar, hAlpha, hScoreEq, hScorePos,
      fun i α hα ↦ hDom i (List.mem_finRange i) α hα⟩

/-- Complete node-level theorem for unpruned Extreme Strong Branching: when `0 < n`,
`1 ≤ iterMax`, `0 < ε`, `R_L` and `R_R` are valid left and right relaxations of `P_k`, and `P_k`
contains an incumbent-competitive feasible point within `[lb, ub]`, `extremeStrongBranching`
produces a non-empty tightened box `[out.lbTight, out.ubTight] ⊆ [lb, ub]` containing all
incumbent-competitive feasible points in `P_k ∩ [lb, ub]`, and selects `iStar : Fin n` and
`out.selection.alpha ∈ Set.Icc (lb iStar) (ub iStar)` maximizing `branchingScore`. -/
theorem extremeStrongBranching_unpruned_complete {n : ℕ}
    {P_k : Set (Fin n → ℝ)} {R_L R_R : Fin n → ℝ → Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {objUb : ℝ} (objp : ℝ) {ε : ℝ} {iterMax : ℕ} {lb ub : Fin n → ℝ}
    (hn : 0 < n) (hIter : 1 ≤ iterMax) (hε : 0 < ε)
    (hRelaxL : ∀ i α, P_k ∩ leftHalfspace i α ⊆ R_L i α)
    (hRelaxR : ∀ i α, P_k ∩ rightHalfspace i α ⊆ R_R i α)
    (hFeas : ∃ x ∈ P_k, (∀ i, lb i ≤ x i ∧ x i ≤ ub i) ∧ linearObj c x ≤ objUb) :
    let out := extremeStrongBranching R_L R_R c objUb objp ε iterMax lb ub
    (∀ i, lb i ≤ out.lbTight i ∧ out.lbTight i ≤ out.ubTight i ∧ out.ubTight i ≤ ub i) ∧
    (∀ x ∈ P_k, (∀ i, lb i ≤ x i ∧ x i ≤ ub i) → linearObj c x ≤ objUb →
      ∀ i, out.lbTight i ≤ x i ∧ x i ≤ out.ubTight i) ∧
    ∃ iStar : Fin n,
      out.selection.varIdx = some iStar ∧
      out.selection.alpha ∈
        (runVariableSearch R_L R_R c objUb iterMax lb ub iStar).candidatePoints ∧
      out.selection.alpha ∈ Set.Icc (lb iStar) (ub iStar) ∧
      out.selection.score = branchingScore objp ε
        (objL (R_L iStar) c out.selection.alpha) (objR (R_R iStar) c out.selection.alpha) ∧
      ((ε ^ 2 : ℝ) : EReal) ≤ out.selection.score ∧
      ∀ (i : Fin n),
        ∀ α ∈ (runVariableSearch R_L R_R c objUb iterMax lb ub i).candidatePoints,
          branchingScore objp ε (objL (R_L i) c α) (objR (R_R i) c α) ≤ out.selection.score := by
  intro out
  obtain ⟨x₀, hx₀P, hx₀Box, hx₀Ub⟩ := hFeas
  have hBounds₀ :=
    extremeStrongBranching_bounds_sound objp ε iterMax hRelaxL hRelaxR hx₀P hx₀Box hx₀Ub
  have hBox : ∀ i, lb i ≤ ub i := fun i ↦ (hx₀Box i).1.trans (hx₀Box i).2
  let i₀ : Fin n := ⟨0, hn⟩
  have hCand : ∃ i, (runVariableSearch R_L R_R c objUb iterMax lb ub i).candidatePoints.Nonempty :=
    ⟨i₀, candidatePoints_nonempty_of_feasible hIter
      (hRelaxL i₀ _) (hRelaxR i₀ _) ⟨x₀, hx₀P, hx₀Ub⟩⟩
  obtain ⟨iStar, hVar, hAlphaCand, hScoreEq, hScorePos, hMax⟩ :=
    extremeStrongBranching_score_maximal R_L R_R c objUb objp iterMax lb ub hε hCand
  have hAlphaIcc : out.selection.alpha ∈ Set.Icc (lb iStar) (ub iStar) :=
    runVariableSearch_candidates_mem_Icc R_L R_R c objUb iterMax (hBox iStar)
      out.selection.alpha hAlphaCand
  refine ⟨fun i ↦ ⟨(hBounds₀ i).2.1, (hBounds₀ i).1.1.trans (hBounds₀ i).1.2, (hBounds₀ i).2.2⟩,
    fun x hx hxb hxo i ↦
      (extremeStrongBranching_bounds_sound objp ε iterMax hRelaxL hRelaxR hx hxb hxo i).1,
    iStar, hVar, hAlphaCand, hAlphaIcc, hScoreEq, hScorePos, hMax⟩

/-- Nonlinear-objective bound-tightening soundness via epigraph reformulation: applying
`extremeStrongBranching` with `epigraphCost n` to relaxations `R_L, R_R` of `epigraphLift f P_k`
in `Fin (n + 1) → ℝ` validly tightens every original coordinate `i.castSucc` around any `x ∈ P_k`
with `f x ≤ objUb`, as well as the epigraph coordinate `Fin.last n` around `f x`. -/
theorem extremeStrongBranching_epigraphLift_bounds_sound {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {P_k : Set (Fin n → ℝ)}
    {R_L R_R : Fin (n + 1) → ℝ → Set (Fin (n + 1) → ℝ)}
    {objUb : ℝ} (objp ε : ℝ) (iterMax : ℕ) {lb ub : Fin (n + 1) → ℝ} {x : Fin n → ℝ}
    (hRelaxL : ∀ j α, epigraphLift f P_k ∩ leftHalfspace j α ⊆ R_L j α)
    (hRelaxR : ∀ j α, epigraphLift f P_k ∩ rightHalfspace j α ⊆ R_R j α)
    (hx : x ∈ P_k) (hxBox : ∀ i : Fin n, lb i.castSucc ≤ x i ∧ x i ≤ ub i.castSucc)
    (htBox : lb (Fin.last n) ≤ f x ∧ f x ≤ ub (Fin.last n)) (hObj : f x ≤ objUb) :
    let out := extremeStrongBranching R_L R_R (epigraphCost n) objUb objp ε iterMax lb ub
    (∀ i : Fin n, out.lbTight i.castSucc ≤ x i ∧ x i ≤ out.ubTight i.castSucc) ∧
      (out.lbTight (Fin.last n) ≤ f x ∧ f x ≤ out.ubTight (Fin.last n)) := by
  intro out
  let xt : Fin (n + 1) → ℝ := Fin.snoc x (f x)
  have hproj : xt ∘ Fin.castSucc = x := by ext i; simp [xt]
  have hlast : xt (Fin.last n) = f x := by simp [xt]
  have hxtMem : xt ∈ epigraphLift f P_k := by
    rw [mem_epigraphLift_iff, hproj, hlast]; exact ⟨hx, le_rfl⟩
  have hxtBox : ∀ j : Fin (n + 1), lb j ≤ xt j ∧ xt j ≤ ub j :=
    Fin.lastCases (by simpa [hlast] using htBox) (fun i ↦ by simpa [xt] using hxBox i)
  have hxtObj : linearObj (epigraphCost n) xt ≤ objUb := by
    rw [linearObj_epigraphCost, hlast]; exact hObj
  have hAll :=
    extremeStrongBranching_bounds_sound objp ε iterMax hRelaxL hRelaxR hxtMem hxtBox hxtObj
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hxt_i : xt i.castSucc = x i := by simp [xt]
    rw [← hxt_i]
    exact (hAll i.castSucc).1
  · rw [← hlast]
    exact (hAll (Fin.last n)).1

end Papers.arxiv_2510_20650
