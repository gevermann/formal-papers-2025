module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikram Singh, Min Sun, "An Algorithm to
   Solve Cardinality Constrained Quadratic Optimization Problem with an Application to the Best
   Subset Selection in Regression", arXiv:2504.04043, https://arxiv.org/abs/2504.04043, DOI:
   https://doi.org/10.14736/kyb-2026-3-0373. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04043.BoxDeletion

import Mathlib.Tactic.Linarith

/-!
# Interval Branch-and-Bound Algorithm (`IBB+`) for CCQO

Formalization of Algorithm `IBB+`, finite-step termination, global optimality, and node selection
and coordinate branching rules (Section 3 and Section 5) from Singh and Sun (`arXiv:2504.04043`),
carried out under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04043.IBBState`, `Papers.arxiv_2504_04043.initialState`,
  `Papers.arxiv_2504_04043.queuePotential`: algorithm state, initial root-box state, and
  termination potential.
- `Papers.arxiv_2504_04043.ibbUpdateBest`, `Papers.arxiv_2504_04043.ibbProcessChild`,
  `Papers.arxiv_2504_04043.pickBranchCoord`, `Papers.arxiv_2504_04043.ibbStep`,
  `Papers.arxiv_2504_04043.ibbRun`, `Papers.arxiv_2504_04043.ibbIterCount`: Algorithm
  `IBB+` transition rules and total execution state machine.
- `Papers.arxiv_2504_04043.ibbRun_steps_le`,
  `Papers.arxiv_2504_04043.ibbRun_isCCQOMin`,
  `Papers.arxiv_2504_04043.ibbRun_isCCQOMin_posSemidef`: `3 ^ |κ|` iteration bound and global
  optimality theorems for general and positive semidefinite quadratic objectives.
- `Papers.arxiv_2504_04043.ibbPickBFS`, `Papers.arxiv_2504_04043.ibbPickDFS`,
  `Papers.arxiv_2504_04043.ibbBranchMaxAbs`,
  `Papers.arxiv_2504_04043.ibbRun_bfs_isCCQOMin`,
  `Papers.arxiv_2504_04043.ibbRun_dfs_isCCQOMin`: concrete BFS/DFS node selection and
  maximum-magnitude coordinate branching rules, with global optimality corollaries.

## Source correspondence

From `main.tex` (Section 3 and Section 5):

- Section 3 (Algorithm `IBB+`, termination, and global optimality): `IBBState`,
  `initialState`, `queuePotential`, `ibbUpdateBest`, `ibbProcessChild`, `pickBranchCoord`,
  `ibbStep`, `ibbRun`, `ibbIterCount`, `ibbUpdateBest_bestVal_le`,
  `ibbUpdateBest_bestVal_le_obj`, `queuePotential_ibbStep_lt`,
  `ibbIterCount_le_queuePotential`, `ibbRun_steps_le`, `ibbRun_isCCQOMin`,
  `ibbRun_isCCQOMin_posSemidef`.
- Section 3 and Section 5 (Node selection and branching rules): `ibbPickBFS`, `ibbPickBFS_lt`,
  `ibbPickBFS_min`, `ibbPickDFS`, `ibbPickDFS_lt`, `ibbPickDFS_max`, `ibbBranchMaxAbs`,
  `ibbBranchMaxAbs_mem_oneSet`, `ibbBranchMaxAbs_max`, `ibbRun_bfs_isCCQOMin`,
  `ibbRun_dfs_isCCQOMin`.

## Formalization Notes

- Deletion condition `(D2, V)`: Subsection 3.3 classifies `(D2, V)` as infeasible and discards
  `V_j` in `IBB+`. Since every point in such a box (within the search box when `k ≤ p`) is in
  fact feasible (proved in `BoxDeletion`), `ibbProcessChild` repairs `(D2, V)` by fathoming it
  via incumbent update on `boxArgMin ... (activeSet V)` alongside `(D4, V)` rather than
  discarding it.
- Deletion condition `(D3, V)`: when `(nonzeroSet V).card = k`, minimizing over all of `V` can
  violate sparsity via remaining `.containsZero` coordinates. `ibbProcessChild` repairs
  `(D3, V)` by collapsing remaining `.containsZero` flags to `.zero` (as proved sound in
  `BoxDeletion`) and updating the incumbent with `boxArgMin ... (nonzeroSet V)`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2504_04043

/-! ### Algorithm `IBB+`, Finite Termination, and Global Optimality (§3) -/

section IBBAlgorithm

/-- Mutable state of Algorithm `IBB+`: remaining node queue, best feasible point `bestX`,
and its objective value `bestVal`. -/
@[ext]
structure IBBState (κ : Type*) where
  /-- Active queue of unpruned working boxes in flag representation. -/
  queue : List (κ → CoordFlag)
  /-- Best feasible point found so far (incumbent $\tilde{\beta}$). -/
  bestX : κ → ℝ
  /-- Objective value at `bestX` (incumbent $\tilde{f}$). -/
  bestVal : ℝ

/-- Initial `IBB+` state starting at the all-`containsZero` root box with incumbent `0`. -/
noncomputable def initialState {κ : Type*} [Fintype κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ)
    (c : ℝ) : IBBState κ :=
  ⟨[initialFlag κ], 0, ccqoObj Q q c 0⟩

lemma initialState_def {κ : Type*} [Fintype κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) :
    initialState Q q c = ⟨[initialFlag κ], 0, ccqoObj Q q c 0⟩ := rfl

section PotentialSection

variable {κ : Type*} [Fintype κ]

/-- Termination potential `∑ V ∈ L, 3 ^ |oneSet V|` measuring remaining unbranched coordinates
across the `IBB+` queue. -/
def queuePotential (L : List (κ → CoordFlag)) : ℕ :=
  (L.map fun V ↦ 3 ^ (oneSet V).card).sum

lemma queuePotential_def (L : List (κ → CoordFlag)) :
    queuePotential L = (L.map fun V ↦ 3 ^ (oneSet V).card).sum := rfl

@[simp, grind =]
lemma queuePotential_nil : queuePotential ([] : List (κ → CoordFlag)) = 0 := by
  simp [queuePotential_def]

@[simp, grind =]
lemma queuePotential_cons (V : κ → CoordFlag) (L : List (κ → CoordFlag)) :
    queuePotential (V :: L) = 3 ^ (oneSet V).card + queuePotential L := by
  simp [queuePotential_def]

@[simp, grind =]
lemma queuePotential_append (L₁ L₂ : List (κ → CoordFlag)) :
    queuePotential (L₁ ++ L₂) = queuePotential L₁ + queuePotential L₂ := by
  simp [queuePotential_def]

private lemma queuePotential_split_eq {L : List (κ → CoordFlag)} {i : ℕ}
    {V : κ → CoordFlag} {rest : List (κ → CoordFlag)} (hdrop : L.drop i = V :: rest) :
    queuePotential L = 3 ^ (oneSet V).card + queuePotential (L.take i ++ rest) := by
  have hsplit : L = L.take i ++ V :: rest := by
    calc L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
      _ = L.take i ++ V :: rest := by rw [hdrop]
  calc queuePotential L
      = queuePotential (L.take i) + queuePotential (V :: rest) := by
          conv_lhs => rw [hsplit]; exact queuePotential_append _ _
    _ = 3 ^ (oneSet V).card + (queuePotential (L.take i) + queuePotential rest) := by
          rw [queuePotential_cons]; ring
    _ = 3 ^ (oneSet V).card + queuePotential (L.take i ++ rest) := by
          rw [queuePotential_append]

end PotentialSection

section StepAndInvariant

variable {κ : Type*} [Fintype κ]

/-- Update the `IBB+` incumbent `(bestX, bestVal)` whenever `x` improves the current best
objective value. -/
noncomputable def ibbUpdateBest (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (x : κ → ℝ)
    (st : IBBState κ) : IBBState κ :=
  if ccqoObj Q q c x < st.bestVal then
    { st with bestX := x, bestVal := ccqoObj Q q c x }
  else st

lemma ibbUpdateBest_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (x : κ → ℝ) (st : IBBState κ) :
    ibbUpdateBest Q q c x st =
      if ccqoObj Q q c x < st.bestVal then
        { st with bestX := x, bestVal := ccqoObj Q q c x }
      else st := rfl

@[simp, grind =]
lemma ibbUpdateBest_queue (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (x : κ → ℝ)
    (st : IBBState κ) : (ibbUpdateBest Q q c x st).queue = st.queue := by
  rw [ibbUpdateBest_def]; split_ifs <;> rfl

/-- Updating the incumbent with `x` never increases `bestVal`. -/
lemma ibbUpdateBest_bestVal_le (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (x : κ → ℝ)
    (st : IBBState κ) : (ibbUpdateBest Q q c x st).bestVal ≤ st.bestVal := by
  rw [ibbUpdateBest_def]; split_ifs with h <;> [exact h.le; exact le_rfl]

/-- After updating the incumbent with `x`, `bestVal` is at most `ccqoObj Q q c x`. -/
lemma ibbUpdateBest_bestVal_le_obj (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (x : κ → ℝ)
    (st : IBBState κ) : (ibbUpdateBest Q q c x st).bestVal ≤ ccqoObj Q q c x := by
  rw [ibbUpdateBest_def]; split_ifs with h <;> [exact le_rfl; exact le_of_not_gt h]

private lemma ibbUpdateBest_preserves_feasible {Q : Matrix κ κ ℝ} {q : κ → ℝ} {c : ℝ}
    {lb ub : κ → ℝ} {k : ℕ} {x : κ → ℝ} {st : IBBState κ}
    (hst : st.bestX ∈ ccqoFeasibleSet lb ub k ∧ st.bestVal = ccqoObj Q q c st.bestX)
    (hx : x ∈ ccqoFeasibleSet lb ub k) :
    (ibbUpdateBest Q q c x st).bestX ∈ ccqoFeasibleSet lb ub k ∧
      (ibbUpdateBest Q q c x st).bestVal = ccqoObj Q q c (ibbUpdateBest Q q c x st).bestX := by
  rw [ibbUpdateBest_def]; split_ifs <;> [exact ⟨hx, rfl⟩; exact hst]

/-- Process a working box `V` in `IBB+`: delete via `(D1)`, fathom via `(D3)` (after
zero-collapse) or `(D2)`/`(D4)`, else sample a feasible point, apply optional bound pruning
when `boundPrune = true`, and otherwise append `V` to the queue. -/
noncomputable def ibbProcessChild (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (V : κ → CoordFlag) (st : IBBState κ) : IBBState κ :=
  let _ := Classical.propDecidable
  if k < (nonzeroSet V).card then st
  else if (nonzeroSet V).card = k then
    ibbUpdateBest Q q c (boxArgMin Q q c lb ub h0 (nonzeroSet V)) st
  else if (activeSet V).card ≤ k then
    ibbUpdateBest Q q c (boxArgMin Q q c lb ub h0 (activeSet V)) st
  else
    let st1 := if sampleFeas V ∈ ccqoFeasibleSet lb ub k then
      ibbUpdateBest Q q c (sampleFeas V) st else st
    if boundPrune = true ∧ st1.bestVal < subsetBoxMin Q q c lb ub (activeSet V) then st1
    else { st1 with queue := st1.queue ++ [V] }

lemma ibbProcessChild_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (V : κ → CoordFlag) (st : IBBState κ) :
    ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune V st =
      let _ := Classical.propDecidable
      if k < (nonzeroSet V).card then st
      else if (nonzeroSet V).card = k then
        ibbUpdateBest Q q c (boxArgMin Q q c lb ub h0 (nonzeroSet V)) st
      else if (activeSet V).card ≤ k then
        ibbUpdateBest Q q c (boxArgMin Q q c lb ub h0 (activeSet V)) st
      else
        let st1 := if sampleFeas V ∈ ccqoFeasibleSet lb ub k then
          ibbUpdateBest Q q c (sampleFeas V) st else st
        if boundPrune = true ∧ st1.bestVal < subsetBoxMin Q q c lb ub (activeSet V) then st1
        else { st1 with queue := st1.queue ++ [V] } := rfl

private lemma queuePotential_ibbProcessChild_le (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (V : κ → CoordFlag) (st : IBBState κ) :
    queuePotential (ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune V st).queue ≤
      queuePotential st.queue + 3 ^ (oneSet V).card := by
  classical
  rw [ibbProcessChild_def]
  dsimp only
  split_ifs <;> simp [queuePotential_append]

private lemma ibbProcessChild_queue_eq_of_oneSet_empty (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {V : κ → CoordFlag} (hEmpty : oneSet V = ∅) (st : IBBState κ) :
    (ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune V st).queue = st.queue := by
  have hcardEq : (nonzeroSet V).card = (activeSet V).card := by
    have hsum := oneSet_card_add_nonzeroSet_card_eq_activeSet_card V
    rwa [hEmpty, Finset.card_empty, zero_add] at hsum
  rw [ibbProcessChild_def]
  dsimp only
  split_ifs with h1 h2 h3
  · rfl
  · simp
  · simp
  all_goals (exfalso; omega)

private lemma ibbProcessChild_preserves (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (V : κ → CoordFlag) {st : IBBState κ}
    (hst : st.bestX ∈ ccqoFeasibleSet lb ub k ∧ st.bestVal = ccqoObj Q q c st.bestX) :
    let st' := ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune V st
    st'.bestX ∈ ccqoFeasibleSet lb ub k ∧
      st'.bestVal = ccqoObj Q q c st'.bestX ∧
      st'.bestVal ≤ st.bestVal ∧
      (∀ W ∈ st.queue, W ∈ st'.queue) ∧
      (∀ x ∈ ccqoFeasibleSet lb ub k, x ∈ flagBoxSet lb ub V →
        st'.bestVal ≤ ccqoObj Q q c x ∨ ∃ W ∈ st'.queue, x ∈ flagBoxSet lb ub W) := by
  intro st'
  dsimp only [st']
  rw [ibbProcessChild_def]
  dsimp only
  split_ifs with hD1 hD3 hD24 hS hBP hBP'
  · exact ⟨hst.1, hst.2, le_rfl, fun _ hW ↦ hW, fun x hx hV ↦
      False.elim (not_mem_ccqoFeasibleSet_of_flag_d1 hD1 x hV hx)⟩
  · have hf := ibbUpdateBest_preserves_feasible hst
      (boxArgMin_mem_ccqoFeasibleSet Q q c h0 hD3.le)
    refine ⟨hf.1, hf.2, ibbUpdateBest_bestVal_le _ _ _ _ _, fun _ hW ↦ by simpa using hW,
      fun x hx hV ↦ Or.inl ?_⟩
    have hmin := (flagBoxSet_d3_fathom Q q c h0 hD3).2.2.2 x hV hx
    calc (ibbUpdateBest Q q c (boxArgMin Q q c lb ub h0 (nonzeroSet V)) st).bestVal
        ≤ ccqoObj Q q c (boxArgMin Q q c lb ub h0 (nonzeroSet V)) :=
          ibbUpdateBest_bestVal_le_obj _ _ _ _ _
      _ = subsetBoxMin Q q c lb ub (nonzeroSet V) := ccqoObj_boxArgMin_eq_subsetBoxMin _ _ _ _ _
      _ ≤ ccqoObj Q q c x := hmin
  · have hf := ibbUpdateBest_preserves_feasible hst
      (boxArgMin_mem_ccqoFeasibleSet Q q c h0 hD24)
    refine ⟨hf.1, hf.2, ibbUpdateBest_bestVal_le _ _ _ _ _, fun _ hW ↦ by simpa using hW,
      fun x _ hV ↦ Or.inl ?_⟩
    have hmin := (flagBoxSet_d24_fathom Q q c h0 hD24 x hV).2
    calc (ibbUpdateBest Q q c (boxArgMin Q q c lb ub h0 (activeSet V)) st).bestVal
        ≤ ccqoObj Q q c (boxArgMin Q q c lb ub h0 (activeSet V)) :=
          ibbUpdateBest_bestVal_le_obj _ _ _ _ _
      _ = subsetBoxMin Q q c lb ub (activeSet V) := ccqoObj_boxArgMin_eq_subsetBoxMin _ _ _ _ _
      _ ≤ ccqoObj Q q c x := hmin
  · have hf := ibbUpdateBest_preserves_feasible hst hS
    refine ⟨hf.1, hf.2, ibbUpdateBest_bestVal_le _ _ _ _ _, fun _ hW ↦ by simpa using hW,
      fun x _ hV ↦ Or.inl ?_⟩
    exact hBP.2.le.trans (subsetBoxMin_le_of_mem Q q c (flagBoxSet_subset_subBoxSet h0 V hV))
  · have hf := ibbUpdateBest_preserves_feasible hst hS
    refine ⟨hf.1, hf.2, ibbUpdateBest_bestVal_le _ _ _ _ _, fun W hW ↦ ?_,
      fun x _ hV ↦ Or.inr ⟨V, by simp, hV⟩⟩
    exact List.mem_append_left [V] (by simpa using hW)
  · refine ⟨hst.1, hst.2, le_rfl, fun _ hW ↦ hW, fun x _ hV ↦ Or.inl ?_⟩
    exact hBP'.2.le.trans (subsetBoxMin_le_of_mem Q q c (flagBoxSet_subset_subBoxSet h0 V hV))
  · refine ⟨hst.1, hst.2, le_rfl, fun W hW ↦ ?_, fun x _ hV ↦ Or.inr ⟨V, by simp, hV⟩⟩
    exact List.mem_append_left [V] hW

/-- Chosen `.containsZero` coordinate used for branching on a box `V`. -/
noncomputable def pickBranchCoord (chooseCoord : (κ → CoordFlag) → κ)
    (V : κ → CoordFlag) (hne : (oneSet V).Nonempty) : κ :=
  if V (chooseCoord V) = .containsZero then chooseCoord V else Classical.choose hne

lemma pickBranchCoord_def (chooseCoord : (κ → CoordFlag) → κ)
    (V : κ → CoordFlag) (hne : (oneSet V).Nonempty) :
    pickBranchCoord chooseCoord V hne =
      if V (chooseCoord V) = .containsZero then chooseCoord V else Classical.choose hne := rfl

private lemma pickBranchCoord_spec (chooseCoord : (κ → CoordFlag) → κ)
    (V : κ → CoordFlag) (hne : (oneSet V).Nonempty) :
    V (pickBranchCoord chooseCoord V hne) = .containsZero := by
  dsimp only [pickBranchCoord]
  split_ifs with hcc
  · exact hcc
  · exact (mem_oneSet_iff V _).mp (Classical.choose_spec hne)

/-- Single iteration of Algorithm `IBB+`, selecting an index `chooseIdx st.queue % length`
and branching on `chooseCoord V` (falling back to any `.containsZero` coordinate in `oneSet V`,
or fathoming `V` when `oneSet V = ∅`). -/
noncomputable def ibbStep [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (st : IBBState κ) : IBBState κ :=
  match st.queue with
  | [] => st
  | _ :: _ =>
      let i := chooseIdx st.queue % st.queue.length
      match st.queue.drop i with
      | [] => st
      | V :: rest =>
          let st0 := { st with queue := st.queue.take i ++ rest }
          if hne : (oneSet V).Nonempty then
            let η := pickBranchCoord chooseCoord V hne
            let st1 := ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune
              (Function.update V η .zero) st0
            ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune
              (Function.update V η .nonzero) st1
          else
            ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune V st0

lemma ibbStep_def [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (st : IBBState κ) :
    ibbStep Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st =
      match st.queue with
      | [] => st
      | _ :: _ =>
          let i := chooseIdx st.queue % st.queue.length
          match st.queue.drop i with
          | [] => st
          | V :: rest =>
              let st0 := { st with queue := st.queue.take i ++ rest }
              if hne : (oneSet V).Nonempty then
                let η := pickBranchCoord chooseCoord V hne
                let st1 := ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune
                  (Function.update V η .zero) st0
                ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune
                  (Function.update V η .nonzero) st1
              else
                ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune V st0 := rfl

@[simp, grind =]
lemma ibbStep_nil [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {st : IBBState κ} (h : st.queue = []) :
    ibbStep Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st = st := by
  rw [ibbStep_def, h]

private lemma queue_split_of_ne_nil {α : Type*} (L : List α) (idx : ℕ) (hne : L ≠ []) :
    ∃ (V : α) (rest : List α),
      L.drop (idx % L.length) = V :: rest ∧ L = L.take (idx % L.length) ++ V :: rest := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
  have hi : idx % L.length < L.length := Nat.mod_lt _ hlen
  have hdrop_ne : L.drop (idx % L.length) ≠ [] := by
    intro hnil; rw [List.drop_eq_nil_iff] at hnil; omega
  obtain ⟨V, rest, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
  refine ⟨V, rest, hdrop, ?_⟩
  calc L = L.take (idx % L.length) ++ L.drop (idx % L.length) := (List.take_append_drop _ _).symm
    _ = L.take (idx % L.length) ++ V :: rest := by rw [hdrop]

private lemma ibbStep_eq_of_split [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {st : IBBState κ} (hne : st.queue ≠ []) {V : κ → CoordFlag} {rest : List (κ → CoordFlag)}
    (hdrop : st.queue.drop (chooseIdx st.queue % st.queue.length) = V :: rest) :
    ibbStep Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st =
      let st0 := { st with queue := st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest }
      if hne1 : (oneSet V).Nonempty then
        let η := pickBranchCoord chooseCoord V hne1
        let st1 := ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune
          (Function.update V η .zero) st0
        ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune
          (Function.update V η .nonzero) st1
      else
        ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune V st0 := by
  rw [ibbStep_def]
  cases hq : st.queue with
  | nil => exact False.elim (hne hq)
  | cons hd tl =>
      dsimp only
      have hdrop' : (hd :: tl).drop (chooseIdx (hd :: tl) % (hd :: tl).length) = V :: rest := by
        simpa [hq] using hdrop
      rw [hdrop']

/-- Whenever `st.queue` is nonempty, one `ibbStep` iteration strictly decreases
`queuePotential st.queue`. -/
theorem queuePotential_ibbStep_lt [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {st : IBBState κ} (hne : st.queue ≠ []) :
    queuePotential (ibbStep Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st).queue
      < queuePotential st.queue := by
  obtain ⟨V, rest, hdrop, _⟩ := queue_split_of_ne_nil st.queue (chooseIdx st.queue) hne
  have hpot := queuePotential_split_eq hdrop
  rw [ibbStep_eq_of_split Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune hne hdrop]
  by_cases hne1 : (oneSet V).Nonempty
  · simp only [hne1, ↓reduceDIte]
    set η := pickBranchCoord chooseCoord V hne1
    have hVη : V η = .containsZero := pickBranchCoord_spec chooseCoord V hne1
    have hc0 : (oneSet (Function.update V η .zero)).card + 1 = (oneSet V).card :=
      oneSet_update_zero_card hVη
    have hc2 : (oneSet (Function.update V η .nonzero)).card + 1 = (oneSet V).card :=
      oneSet_update_nonzero_card hVη
    let st0 : IBBState κ :=
      { st with queue := st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest }
    let st1 := ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune
      (Function.update V η .zero) st0
    have h1 := queuePotential_ibbProcessChild_le Q q c lb ub h0 k sampleFeas boundPrune
      (Function.update V η .zero) st0
    have h2 := queuePotential_ibbProcessChild_le Q q c lb ub h0 k sampleFeas boundPrune
      (Function.update V η .nonzero) st1
    have hm : 1 ≤ (oneSet V).card := Finset.Nonempty.card_pos hne1
    obtain ⟨m, hmEq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (oneSet V).card ≠ 0)
    have hc0m : (oneSet (Function.update V η .zero)).card = m := by omega
    have hc2m : (oneSet (Function.update V η .nonzero)).card = m := by omega
    have h3pos : 0 < 3 ^ m := Nat.pow_pos (by omega)
    rw [hc0m] at h1; rw [hc2m] at h2; rw [hpot, hmEq, pow_succ]
    dsimp only [st0, st1] at h1 h2
    omega
  · simp only [hne1, ↓reduceDIte]
    have hempty : oneSet V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne1
    have hqeq := ibbProcessChild_queue_eq_of_oneSet_empty Q q c lb ub h0 k sampleFeas boundPrune
      hempty { st with queue := st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest }
    have hpos : 0 < 3 ^ (oneSet V).card := Nat.pow_pos (by omega)
    rw [hqeq, hpot]
    dsimp only
    omega

/-- Invariant maintained by `IBB+`: feasible incumbent matching `bestVal`, and every feasible
point either has objective at least `bestVal` or belongs to some queued box. -/
private def IBBInv (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (k : ℕ)
    (st : IBBState κ) : Prop :=
  st.bestX ∈ ccqoFeasibleSet lb ub k ∧
    st.bestVal = ccqoObj Q q c st.bestX ∧
    ∀ x ∈ ccqoFeasibleSet lb ub k,
      st.bestVal ≤ ccqoObj Q q c x ∨ ∃ V ∈ st.queue, x ∈ flagBoxSet lb ub V

private lemma ibbInv_initialState (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ) :
    IBBInv Q q c lb ub k (initialState Q q c) := by
  refine ⟨⟨(zero_mem_boxSet_iff lb ub).mpr h0, by simp [initialState]⟩, rfl, fun x hx ↦ Or.inr ?_⟩
  rw [mem_ccqoFeasibleSet_iff] at hx
  refine ⟨initialFlag κ, by simp [initialState], ?_⟩
  rw [flagBoxSet_initialFlag]
  exact hx.1

private lemma ibbStep_preserves [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {st : IBBState κ} (hinv : IBBInv Q q c lb ub k st) :
    IBBInv Q q c lb ub k
      (ibbStep Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st) := by
  by_cases hne : st.queue = []
  · rw [ibbStep_nil _ _ _ _ _ _ _ _ _ _ _ hne]; exact hinv
  · obtain ⟨V, rest, hdrop, hsplit⟩ := queue_split_of_ne_nil st.queue (chooseIdx st.queue) hne
    have hmem_split : ∀ W ∈ st.queue,
        W = V ∨ W ∈ st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest := by
      intro W hW
      rw [hsplit, List.mem_append, List.mem_cons] at hW
      rcases hW with hW1 | rfl | hW2
      · exact Or.inr (List.mem_append_left _ hW1)
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ hW2)
    rw [ibbStep_eq_of_split Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune hne hdrop]
    set st0 : IBBState κ :=
      { st with queue := st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest }
    have hst0 : st0.bestX ∈ ccqoFeasibleSet lb ub k ∧
        st0.bestVal = ccqoObj Q q c st0.bestX := ⟨hinv.1, hinv.2.1⟩
    by_cases hne1 : (oneSet V).Nonempty
    · simp only [hne1, ↓reduceDIte]
      set η := pickBranchCoord chooseCoord V hne1
      have hVη : V η = .containsZero := pickBranchCoord_spec chooseCoord V hne1
      set st1 := ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune
        (Function.update V η .zero) st0
      set st2 := ibbProcessChild Q q c lb ub h0 k sampleFeas boundPrune
        (Function.update V η .nonzero) st1
      have hp1 := ibbProcessChild_preserves Q q c lb ub h0 k sampleFeas boundPrune
        (Function.update V η .zero) hst0
      have hp2 := ibbProcessChild_preserves Q q c lb ub h0 k sampleFeas boundPrune
        (Function.update V η .nonzero) ⟨hp1.1, hp1.2.1⟩
      refine ⟨hp2.1, hp2.2.1, fun x hx ↦ ?_⟩
      rcases hinv.2.2 x hx with hle | ⟨W, hW, hxW⟩
      · exact Or.inl (hp2.2.2.1.trans (hp1.2.2.1.trans hle))
      · rcases hmem_split W hW with rfl | hWrest
        · rw [flagBoxSet_branch_eq_union (h0 η) hVη] at hxW
          rcases hxW with hx0 | hx2
          · rcases hp1.2.2.2.2 x hx hx0 with hle1 | ⟨U, hU1, hxU⟩
            · exact Or.inl (hp2.2.2.1.trans hle1)
            · exact Or.inr ⟨U, hp2.2.2.2.1 U hU1, hxU⟩
          · exact hp2.2.2.2.2 x hx hx2
        · exact Or.inr ⟨W, hp2.2.2.2.1 W (hp1.2.2.2.1 W hWrest), hxW⟩
    · simp only [hne1, ↓reduceDIte]
      have hp1 := ibbProcessChild_preserves Q q c lb ub h0 k sampleFeas boundPrune V hst0
      refine ⟨hp1.1, hp1.2.1, fun x hx ↦ ?_⟩
      rcases hinv.2.2 x hx with hle | ⟨W, hW, hxW⟩
      · exact Or.inl (hp1.2.2.1.trans hle)
      · rcases hmem_split W hW with rfl | hWrest
        · exact hp1.2.2.2.2 x hx hxW
        · exact Or.inr ⟨W, hp1.2.2.2.1 W hWrest, hxW⟩

end StepAndInvariant

section RunAndTheorem1

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Total recursive execution of Algorithm `IBB+` until the node queue becomes empty. -/
noncomputable def ibbRun (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (st : IBBState κ) : IBBState κ :=
  if st.queue = [] then st
  else ibbRun Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune
    (ibbStep Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st)
termination_by queuePotential st.queue
decreasing_by
  exact queuePotential_ibbStep_lt Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune
    (by assumption)

lemma ibbRun_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) (st : IBBState κ) :
    ibbRun Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st =
      if st.queue = [] then st
      else ibbRun Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune
        (ibbStep Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st) := by
  rw [ibbRun]

@[simp, grind =]
lemma ibbRun_nil (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {st : IBBState κ} (h : st.queue = []) :
    ibbRun Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st = st := by
  rw [ibbRun_def, h]; simp

/-- Iteration count taken by `ibbRun` starting from `st`. -/
noncomputable def ibbIterCount (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (st : IBBState κ) : ℕ :=
  if st.queue = [] then 0
  else 1 + ibbIterCount Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune
    (ibbStep Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st)
termination_by queuePotential st.queue
decreasing_by
  exact queuePotential_ibbStep_lt Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune
    (by assumption)

lemma ibbIterCount_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) (st : IBBState κ) :
    ibbIterCount Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st =
      if st.queue = [] then 0
      else 1 + ibbIterCount Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune
        (ibbStep Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st) := by
  rw [ibbIterCount]

@[simp, grind =]
lemma ibbIterCount_nil (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {st : IBBState κ} (h : st.queue = []) :
    ibbIterCount Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st = 0 := by
  rw [ibbIterCount_def, h]; simp

/-- The number of `ibbStep` iterations from `st` to termination is at most
`queuePotential st.queue`. -/
lemma ibbIterCount_le_queuePotential (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (st : IBBState κ) :
    ibbIterCount Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st ≤
      queuePotential st.queue := by
  fun_induction ibbIterCount Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st with
  | case1 st _ => simp
  | case2 st h ih =>
      have hlt := queuePotential_ibbStep_lt Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas
        boundPrune h
      omega

/-- Starting from `initialState Q q c`, Algorithm `IBB+` terminates in at most
`3 ^ Fintype.card κ` iterations. -/
theorem ibbRun_steps_le (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    ibbIterCount Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune
      (initialState Q q c) ≤ 3 ^ Fintype.card κ := by
  refine (ibbIterCount_le_queuePotential Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas
    boundPrune (initialState Q q c)).trans_eq ?_
  simp [initialState, queuePotential]

private lemma ibbRun_queue_eq_nil (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (st : IBBState κ) :
    (ibbRun Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st).queue = [] := by
  fun_induction ibbRun Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st with
  | case1 st h => exact h
  | case2 st _ ih => exact ih

private lemma ibbRun_inv (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (st : IBBState κ) (hinv : IBBInv Q q c lb ub k st) :
    IBBInv Q q c lb ub k
      (ibbRun Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st) := by
  fun_induction ibbRun Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune st with
  | case1 st _ => exact hinv
  | case2 st _ ih =>
      exact ih (ibbStep_preserves Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune hinv)

/-- For any node selection, coordinate branching, feasible sampling, and pruning choices, the
final incumbent `bestX` returned by `ibbRun` from `initialState Q q c` is a global minimizer
in `IsCCQOMin Q q c lb ub k`. -/
theorem ibbRun_isCCQOMin (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    IsCCQOMin Q q c lb ub k
      (ibbRun Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune
        (initialState Q q c)).bestX := by
  have hinv := ibbRun_inv Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune
    (initialState Q q c) (ibbInv_initialState Q q c h0 k)
  have hnil := ibbRun_queue_eq_nil Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune
    (initialState Q q c)
  refine ⟨hinv.1, fun x hx ↦ ?_⟩
  rcases hinv.2.2 x hx with hle | ⟨V, hV, _⟩
  · rwa [← hinv.2.1]
  · rw [hnil] at hV; cases hV

end RunAndTheorem1

section ConvexObjective

variable {κ : Type*} [Fintype κ]

private lemma convex_ccqoObj_of_posSemidef {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef)
    (q : κ → ℝ) (c : ℝ) {x y : κ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ccqoObj Q q c (a • x + b • y) ≤ a * ccqoObj Q q c x + b * ccqoObj Q q c y := by
  have hsymm : Q.IsSymm := hQ.isHermitian
  have hcross : y ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsymm.eq]
  have hquad : 0 ≤ (x - y) ⬝ᵥ (Q *ᵥ (x - y)) := hQ.dotProduct_mulVec_nonneg (x - y)
  have hq : q ⬝ᵥ (a • x + b • y) = a * (q ⬝ᵥ x) + b * (q ⬝ᵥ y) := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  have ha1 : a - a * a = a * b := by
    calc a - a * a = a * (a + b) - a * a := by rw [hab, mul_one]
      _ = a * b := by ring
  have hb1 : b - b * b = a * b := by
    calc b - b * b = b * (a + b) - b * b := by rw [hab, mul_one]
      _ = a * b := by ring
  have hexp : a * ccqoObj Q q c x + b * ccqoObj Q q c y - ccqoObj Q q c (a • x + b • y) =
      (1 / 2 : ℝ) * (a * b) * ((x - y) ⬝ᵥ (Q *ᵥ (x - y))) := by
    simp only [ccqoObj_apply, hq, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hcross]
    calc a * ((1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + q ⬝ᵥ x + c) +
          b * ((1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + q ⬝ᵥ y + c) -
          ((1 / 2 : ℝ) * (a * (a * (x ⬝ᵥ (Q *ᵥ x)) + b * (x ⬝ᵥ (Q *ᵥ y))) +
            b * (a * (x ⬝ᵥ (Q *ᵥ y)) + b * (y ⬝ᵥ (Q *ᵥ y)))) +
            (a * (q ⬝ᵥ x) + b * (q ⬝ᵥ y)) + c)
        = (1 / 2 : ℝ) * ((a - a * a) * (x ⬝ᵥ (Q *ᵥ x)) -
            2 * (a * b) * (x ⬝ᵥ (Q *ᵥ y)) + (b - b * b) * (y ⬝ᵥ (Q *ᵥ y))) +
            (a * c + b * c - c) := by ring
      _ = (1 / 2 : ℝ) * (a * b) *
            (x ⬝ᵥ (Q *ᵥ x) - x ⬝ᵥ (Q *ᵥ y) - (x ⬝ᵥ (Q *ᵥ y) - y ⬝ᵥ (Q *ᵥ y))) := by
          rw [ha1, hb1, hc]; ring
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (mul_nonneg ha hb)) hquad]

/-- When `Q` is positive semidefinite, `ccqoObj Q q c` is convex on `κ → ℝ` and the final
incumbent returned by `ibbRun` from `initialState Q q c` satisfies
`IsCCQOMin Q q c lb ub k`. -/
theorem ibbRun_isCCQOMin_posSemidef [DecidableEq κ] {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef)
    (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoord : (κ → CoordFlag) → κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    (∀ x y : κ → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ccqoObj Q q c (a • x + b • y) ≤ a * ccqoObj Q q c x + b * ccqoObj Q q c y) ∧
    IsCCQOMin Q q c lb ub k
      (ibbRun Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune
        (initialState Q q c)).bestX :=
  ⟨fun _ _ _ _ ha hb hab ↦ convex_ccqoObj_of_posSemidef hQ q c ha hb hab,
    ibbRun_isCCQOMin Q q c lb ub h0 k chooseIdx chooseCoord sampleFeas boundPrune⟩

end ConvexObjective

section SelectionAndBranchingRules

variable {κ : Type*} [Fintype κ]

/-- Best-first node selection (`BFS`, §3/§5): returns the index in `L` minimizing the tight
submatrix lower bound `subsetBoxMin Q q c lb ub (activeSet L[i])`. -/
noncomputable def ibbPickBFS (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (L : List (κ → CoordFlag)) : ℕ :=
  match hL : L with
  | [] => 0
  | _ :: _ =>
      have hne : (Finset.univ : Finset (Fin L.length)).Nonempty :=
        ⟨⟨0, by simp [hL]⟩, Finset.mem_univ _⟩
      (Classical.choose (Finset.exists_min_image Finset.univ
        (fun i : Fin L.length ↦ subsetBoxMin Q q c lb ub (activeSet L[i.1])) hne)).1

lemma ibbPickBFS_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (L : List (κ → CoordFlag)) :
    ibbPickBFS Q q c lb ub L =
      match hL : L with
      | [] => 0
      | _ :: _ =>
          have hne : (Finset.univ : Finset (Fin L.length)).Nonempty :=
            ⟨⟨0, by simp [hL]⟩, Finset.mem_univ _⟩
          (Classical.choose (Finset.exists_min_image Finset.univ
            (fun i : Fin L.length ↦ subsetBoxMin Q q c lb ub (activeSet L[i.1])) hne)).1 := rfl

/-- For a nonempty queue `L`, `ibbPickBFS Q q c lb ub L` returns a valid index `< L.length`. -/
theorem ibbPickBFS_lt (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) {L : List (κ → CoordFlag)} (hL : L ≠ []) :
    ibbPickBFS Q q c lb ub L < L.length := by
  cases h : L with
  | nil => exact False.elim (hL h)
  | cons _ _ => rw [ibbPickBFS_def]; exact Fin.isLt _

/-- For a nonempty queue `L`, the node selected by `ibbPickBFS Q q c lb ub L` minimizes the
tight lower bound `subsetBoxMin Q q c lb ub (activeSet _)` among all nodes in `L`. -/
theorem ibbPickBFS_min (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) {L : List (κ → CoordFlag)} (hL : L ≠ []) (j : Fin L.length) :
    subsetBoxMin Q q c lb ub
        (activeSet (L[ibbPickBFS Q q c lb ub L]'(ibbPickBFS_lt Q q c lb ub hL))) ≤
      subsetBoxMin Q q c lb ub (activeSet L[j.1]) := by
  revert hL j
  cases L with
  | nil => intro hL; exact False.elim (hL rfl)
  | cons hd tl =>
      intro _ j
      have hne : (Finset.univ : Finset (Fin (hd :: tl).length)).Nonempty :=
        ⟨⟨0, by simp⟩, Finset.mem_univ _⟩
      exact (Classical.choose_spec (Finset.exists_min_image Finset.univ
        (fun i : Fin (hd :: tl).length ↦ subsetBoxMin Q q c lb ub (activeSet (hd :: tl)[i.1]))
        hne)).2 j (Finset.mem_univ j)

/-- Depth-first node selection (`DFS`, §3): returns the index in `L` maximizing the count of
`.nonzero` (`2`) flags `(nonzeroSet L[i]).card`. -/
noncomputable def ibbPickDFS (L : List (κ → CoordFlag)) : ℕ :=
  match hL : L with
  | [] => 0
  | _ :: _ =>
      have hne : (Finset.univ : Finset (Fin L.length)).Nonempty :=
        ⟨⟨0, by simp [hL]⟩, Finset.mem_univ _⟩
      (Classical.choose (Finset.exists_max_image Finset.univ
        (fun i : Fin L.length ↦ (nonzeroSet L[i.1]).card) hne)).1

lemma ibbPickDFS_def (L : List (κ → CoordFlag)) :
    ibbPickDFS L =
      match hL : L with
      | [] => 0
      | _ :: _ =>
          have hne : (Finset.univ : Finset (Fin L.length)).Nonempty :=
            ⟨⟨0, by simp [hL]⟩, Finset.mem_univ _⟩
          (Classical.choose (Finset.exists_max_image Finset.univ
            (fun i : Fin L.length ↦ (nonzeroSet L[i.1]).card) hne)).1 := rfl

/-- For a nonempty queue `L`, `ibbPickDFS L` returns a valid index `< L.length`. -/
theorem ibbPickDFS_lt {L : List (κ → CoordFlag)} (hL : L ≠ []) : ibbPickDFS L < L.length := by
  cases h : L with
  | nil => exact False.elim (hL h)
  | cons _ _ => rw [ibbPickDFS_def]; exact Fin.isLt _

/-- For a nonempty queue `L`, the node selected by `ibbPickDFS L` maximizes the count
`(nonzeroSet _).card` of `.nonzero` flags among all nodes in `L`. -/
theorem ibbPickDFS_max {L : List (κ → CoordFlag)} (hL : L ≠ []) (j : Fin L.length) :
    (nonzeroSet L[j.1]).card ≤ (nonzeroSet (L[ibbPickDFS L]'(ibbPickDFS_lt hL))).card := by
  revert hL j
  cases L with
  | nil => intro hL; exact False.elim (hL rfl)
  | cons hd tl =>
      intro _ j
      have hne : (Finset.univ : Finset (Fin (hd :: tl).length)).Nonempty :=
        ⟨⟨0, by simp⟩, Finset.mem_univ _⟩
      exact (Classical.choose_spec (Finset.exists_max_image Finset.univ
        (fun i : Fin (hd :: tl).length ↦ (nonzeroSet (hd :: tl)[i.1]).card) hne)).2
        j (Finset.mem_univ j)

/-- Maximum-magnitude coordinate branching rule (§5): selects a coordinate in `oneSet V`
maximizing `|x̂_i|`, where `x̂ = boxArgMin ... (activeSet V)` attains `lb f(V)`. -/
noncomputable def ibbBranchMaxAbs [Nonempty κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (V : κ → CoordFlag) : κ :=
  if hne : (oneSet V).Nonempty then
    Classical.choose (Finset.exists_max_image (oneSet V)
      (fun i ↦ |boxArgMin Q q c lb ub h0 (activeSet V) i|) hne)
  else Classical.arbitrary κ

lemma ibbBranchMaxAbs_def [Nonempty κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (V : κ → CoordFlag) :
    ibbBranchMaxAbs Q q c lb ub h0 V =
      if hne : (oneSet V).Nonempty then
        Classical.choose (Finset.exists_max_image (oneSet V)
          (fun i ↦ |boxArgMin Q q c lb ub h0 (activeSet V) i|) hne)
      else Classical.arbitrary κ := rfl

/-- Whenever `oneSet V` is nonempty, `ibbBranchMaxAbs Q q c lb ub h0 V` belongs to
`oneSet V`. -/
theorem ibbBranchMaxAbs_mem_oneSet [Nonempty κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) {V : κ → CoordFlag}
    (hne : (oneSet V).Nonempty) :
    ibbBranchMaxAbs Q q c lb ub h0 V ∈ oneSet V := by
  simp only [ibbBranchMaxAbs_def, hne, ↓reduceDIte]
  exact (Classical.choose_spec (Finset.exists_max_image (oneSet V)
    (fun i ↦ |boxArgMin Q q c lb ub h0 (activeSet V) i|) hne)).1

/-- For every `i ∈ oneSet V`, `ibbBranchMaxAbs Q q c lb ub h0 V` attains at least as large
an entry magnitude `|boxArgMin Q q c lb ub h0 (activeSet V) _|` as `i`. -/
theorem ibbBranchMaxAbs_max [Nonempty κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) {V : κ → CoordFlag}
    {i : κ} (hi : i ∈ oneSet V) :
    |boxArgMin Q q c lb ub h0 (activeSet V) i| ≤
      |boxArgMin Q q c lb ub h0 (activeSet V) (ibbBranchMaxAbs Q q c lb ub h0 V)| := by
  have hne : (oneSet V).Nonempty := ⟨i, hi⟩
  simp only [ibbBranchMaxAbs_def, hne, ↓reduceDIte]
  exact (Classical.choose_spec (Finset.exists_max_image (oneSet V)
    (fun j ↦ |boxArgMin Q q c lb ub h0 (activeSet V) j|) hne)).2 i hi

/-- Running `ibbRun` with best-first selection `ibbPickBFS` and maximum-magnitude branching
`ibbBranchMaxAbs` returns a global minimizer in `IsCCQOMin Q q c lb ub k`. -/
theorem ibbRun_bfs_isCCQOMin [DecidableEq κ] [Nonempty κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ)
    (c : ℝ) (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    IsCCQOMin Q q c lb ub k
      (ibbRun Q q c lb ub h0 k (ibbPickBFS Q q c lb ub)
        (ibbBranchMaxAbs Q q c lb ub h0) sampleFeas boundPrune
        (initialState Q q c)).bestX :=
  ibbRun_isCCQOMin Q q c lb ub h0 k (ibbPickBFS Q q c lb ub)
    (ibbBranchMaxAbs Q q c lb ub h0) sampleFeas boundPrune

/-- Running `ibbRun` with depth-first selection `ibbPickDFS` and maximum-magnitude branching
`ibbBranchMaxAbs` returns a global minimizer in `IsCCQOMin Q q c lb ub k`. -/
theorem ibbRun_dfs_isCCQOMin [DecidableEq κ] [Nonempty κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ)
    (c : ℝ) (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    IsCCQOMin Q q c lb ub k
      (ibbRun Q q c lb ub h0 k ibbPickDFS
        (ibbBranchMaxAbs Q q c lb ub h0) sampleFeas boundPrune
        (initialState Q q c)).bestX :=
  ibbRun_isCCQOMin Q q c lb ub h0 k ibbPickDFS
    (ibbBranchMaxAbs Q q c lb ub h0) sampleFeas boundPrune

end SelectionAndBranchingRules

end IBBAlgorithm

end Papers.arxiv_2504_04043
