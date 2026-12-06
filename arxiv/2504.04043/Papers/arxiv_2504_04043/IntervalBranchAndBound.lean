module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikram Singh, Min Sun, "An Algorithm to
   Solve Cardinality Constrained Quadratic Optimization Problem with an Application to the Best
   Subset Selection in Regression", arXiv:2504.04043v1, https://arxiv.org/abs/2504.04043, DOI:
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

Formalization of Algorithm `IBB+`, finite-step termination, global optimality, node selection,
multi-coordinate branching, and interval 0-partition branching (Section 3 and Section 5) from
Singh and Sun (`arXiv:2504.04043v1`), carried out under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04043.IBBState`, `Papers.arxiv_2504_04043.initialState`,
  `Papers.arxiv_2504_04043.initialFlagForBox`, `Papers.arxiv_2504_04043.initialStateForBox`,
  `Papers.arxiv_2504_04043.queuePotential`: algorithm state, initial root-box state (both when
  $0 \in B$ and for an arbitrary feasible box $B = [\underline{B}, \overline{B}]$), and
  termination potential.
- `Papers.arxiv_2504_04043.ibbUpdateBest`, `Papers.arxiv_2504_04043.ibbProcessChild`,
  `Papers.arxiv_2504_04043.pickBranchCoords`, `Papers.arxiv_2504_04043.branchOnList`,
  `Papers.arxiv_2504_04043.ibbStep`, `Papers.arxiv_2504_04043.ibbRun`,
  `Papers.arxiv_2504_04043.ibbIterCount`: Algorithm `IBB+` transition rules (supporting
  multi-coordinate branching and general boxes $B$) and total execution state machine.
- `Papers.arxiv_2504_04043.ibbRun_steps_le`,
  `Papers.arxiv_2504_04043.ibbRun_isCCQOMin`,
  `Papers.arxiv_2504_04043.ibbRun_isCCQOMin_posSemidef`: `3 ^ |κ|` iteration bound and global
  optimality theorems for arbitrary feasible boxes $B$ and positive semidefinite quadratic
  objectives.
- `Papers.arxiv_2504_04043.ibbPickBFS`, `Papers.arxiv_2504_04043.ibbPickDFS`,
  `Papers.arxiv_2504_04043.ibbBranchMaxAbs`,
  `Papers.arxiv_2504_04043.ibbRun_bfs_isCCQOMin`,
  `Papers.arxiv_2504_04043.ibbRun_dfs_isCCQOMin`: concrete BFS/DFS node selection and
  maximum-magnitude coordinate branching rules, with global optimality corollaries.

## Source correspondence

From `main.tex` (Section 3 and Section 5):

- Section 3 (Algorithm `IBB+`, termination, and global optimality): `IBBState`,
  `initialState`, `initialFlagForBox`, `initialStateForBox`, `queuePotential`, `ibbUpdateBest`,
  `ibbProcessChild`, `pickBranchCoords`, `branchOnList`, `ibbStep`, `ibbRun`, `ibbIterCount`,
  `ibbUpdateBest_bestVal_le`, `ibbUpdateBest_bestVal_le_obj`, `queuePotential_ibbStep_lt`,
  `ibbIterCount_le_queuePotential`, `ibbRun_steps_le`, `ibbRun_isCCQOMin`,
  `ibbRun_isCCQOMin_of_feasible`, `ibbRun_isCCQOMin_of_zero_mem`, `ibbRun_isCCQOMin_posSemidef`.
- Section 3 and Section 5 (Node selection and branching rules): `ibbPickBFS`, `ibbPickBFS_lt`,
  `ibbPickBFS_min`, `ibbPickDFS`, `ibbPickDFS_lt`, `ibbPickDFS_max`, `ibbBranchMaxAbs`,
  `ibbBranchMaxAbs_mem_oneSet`, `ibbBranchMaxAbs_max`, `ibbRun_bfs_isCCQOMin`,
  `ibbRun_dfs_isCCQOMin`.

## Formalization Notes

- Deletion condition `(D2, V)`: Subsection 3.3 classifies `(D2, V)` as infeasible and discards
  `V_j` in `IBB+`. Since every point in such a box (within the search box when `k ≤ p`) is in
  fact feasible (proved in `BoxDeletion`), `ibbProcessChild` repairs `(D2, V)` by fathoming it
  via incumbent update on `boxArgMinTotal ... (activeSet V)` alongside `(D4, V)` rather than
  discarding it.
- Deletion condition `(D3, V)`: when `(nonzeroSet V).card = k`, minimizing over all of `V` can
  violate sparsity via remaining `.containsZero` coordinates. `ibbProcessChild` repairs
  `(D3, V)` by collapsing remaining `.containsZero` flags to `.zero` (as proved sound in
  `BoxDeletion`) and updating the incumbent with `boxArgMinTotal ... (nonzeroSet V)`.
-/

public section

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

/-- Initial `IBB+` state starting at the all-`containsZero` root box with incumbent `0`
(for boxes containing `0`). -/
noncomputable def initialState {κ : Type*} [Fintype κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ)
    (c : ℝ) : IBBState κ :=
  ⟨[initialFlag κ], 0, ccqoObj Q q c 0⟩

lemma initialState_def {κ : Type*} [Fintype κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) :
    initialState Q q c = ⟨[initialFlag κ], 0, ccqoObj Q q c 0⟩ := by
  simp [initialState]

/-- Initial flag vector for an arbitrary coordinate box `[lb, ub]`: coordinates with
`[lb i, ub i] = [0, 0]` receive `.zero`, coordinates containing `0` receive `.containsZero`, and
coordinates avoiding `0` receive `.nonzero` (no branching needed). -/
noncomputable def initialFlagForBox {κ : Type*} (lb ub : κ → ℝ) (i : κ) : CoordFlag :=
  let _ := Classical.propDecidable
  if lb i ≤ 0 ∧ 0 ≤ ub i then
    if lb i = 0 ∧ ub i = 0 then .zero else .containsZero
  else .nonzero

lemma initialFlagForBox_def {κ : Type*} (lb ub : κ → ℝ) (i : κ) :
    initialFlagForBox lb ub i =
      let _ := Classical.propDecidable
      if lb i ≤ 0 ∧ 0 ≤ ub i then
        if lb i = 0 ∧ ub i = 0 then .zero else .containsZero
      else .nonzero := by
  simp [initialFlagForBox]

/-- Initial `IBB+` state for an arbitrary coordinate box `[lb, ub]` seeded with an initial
feasible point `y₀`. -/
noncomputable def initialStateForBox {κ : Type*} [Fintype κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ)
    (c : ℝ) (lb ub : κ → ℝ) (y₀ : κ → ℝ) : IBBState κ :=
  ⟨[initialFlagForBox lb ub], y₀, ccqoObj Q q c y₀⟩

lemma initialStateForBox_def {κ : Type*} [Fintype κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (y₀ : κ → ℝ) :
    initialStateForBox Q q c lb ub y₀ = ⟨[initialFlagForBox lb ub], y₀, ccqoObj Q q c y₀⟩ := by
  simp [initialStateForBox]

section PotentialSection

variable {κ : Type*} [Fintype κ]

/-- Termination potential `∑ V ∈ L, 3 ^ |oneSet V|` measuring remaining unbranched coordinates
across the `IBB+` queue. -/
def queuePotential (L : List (κ → CoordFlag)) : ℕ :=
  (L.map fun V ↦ 3 ^ (oneSet V).card).sum

lemma queuePotential_def (L : List (κ → CoordFlag)) :
    queuePotential L = (L.map fun V ↦ 3 ^ (oneSet V).card).sum := by
  simp [queuePotential]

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
      else st := by
  simp [ibbUpdateBest]

@[simp, grind =]
lemma ibbUpdateBest_queue (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (x : κ → ℝ)
    (st : IBBState κ) : (ibbUpdateBest Q q c x st).queue = st.queue := by
  rw [ibbUpdateBest_def]
  by_cases h : ccqoObj Q q c x < st.bestVal <;> simp only [h, ↓reduceIte]

/-- Updating the incumbent with `x` never increases `bestVal`. -/
lemma ibbUpdateBest_bestVal_le (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (x : κ → ℝ)
    (st : IBBState κ) : (ibbUpdateBest Q q c x st).bestVal ≤ st.bestVal := by
  rw [ibbUpdateBest_def]
  by_cases h : ccqoObj Q q c x < st.bestVal
  · simp only [h, ↓reduceIte, h.le]
  · simp only [h, ↓reduceIte, le_rfl]

/-- After updating the incumbent with `x`, `bestVal` is at most `ccqoObj Q q c x`. -/
lemma ibbUpdateBest_bestVal_le_obj (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (x : κ → ℝ)
    (st : IBBState κ) : (ibbUpdateBest Q q c x st).bestVal ≤ ccqoObj Q q c x := by
  rw [ibbUpdateBest_def]
  by_cases h : ccqoObj Q q c x < st.bestVal
  · simp only [h, ↓reduceIte, le_rfl]
  · simp only [h, ↓reduceIte, le_of_not_gt h]

private lemma ibbUpdateBest_preserves_feasible {Q : Matrix κ κ ℝ} {q : κ → ℝ} {c : ℝ}
    {lb ub : κ → ℝ} {k : ℕ} {x : κ → ℝ} {st : IBBState κ}
    (hst : st.bestX ∈ ccqoFeasibleSet lb ub k ∧ st.bestVal = ccqoObj Q q c st.bestX)
    (hx : x ∈ ccqoFeasibleSet lb ub k) :
    (ibbUpdateBest Q q c x st).bestX ∈ ccqoFeasibleSet lb ub k ∧
      (ibbUpdateBest Q q c x st).bestVal = ccqoObj Q q c (ibbUpdateBest Q q c x st).bestX := by
  rw [ibbUpdateBest_def]; split_ifs <;> [exact ⟨hx, rfl⟩; exact hst]

/-- Totalized tight box minimizer on `subBoxSet lb ub I`, returning an actual minimizer whenever
`subBoxSet lb ub I` is nonempty and `0` otherwise. -/
noncomputable def boxArgMinTotal (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (I : Finset κ) : κ → ℝ :=
  let _ := Classical.propDecidable
  if hne : (subBoxSet lb ub I).Nonempty then
    Classical.choose (exists_isMinOn_subBoxSet Q q c hne)
  else 0

lemma boxArgMinTotal_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (I : Finset κ) :
    boxArgMinTotal Q q c lb ub I =
      let _ := Classical.propDecidable
      if hne : (subBoxSet lb ub I).Nonempty then
        Classical.choose (exists_isMinOn_subBoxSet Q q c hne)
      else 0 := by
  simp [boxArgMinTotal]

lemma boxArgMinTotal_mem_subBoxSet (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} {I : Finset κ} (hne : (subBoxSet lb ub I).Nonempty) :
    boxArgMinTotal Q q c lb ub I ∈ subBoxSet lb ub I := by
  classical
  rw [boxArgMinTotal_def]
  simp only [hne, ↓reduceDIte]
  exact (Classical.choose_spec (exists_isMinOn_subBoxSet Q q c hne)).1

lemma boxArgMinTotal_isMinOn (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} {I : Finset κ} (hne : (subBoxSet lb ub I).Nonempty) :
    IsMinOn (ccqoObj Q q c) (subBoxSet lb ub I) (boxArgMinTotal Q q c lb ub I) := by
  classical
  rw [boxArgMinTotal_def]
  simp only [hne, ↓reduceDIte]
  exact (Classical.choose_spec (exists_isMinOn_subBoxSet Q q c hne)).2

lemma ccqoObj_boxArgMinTotal_eq_subsetBoxMin (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} {I : Finset κ} (hne : (subBoxSet lb ub I).Nonempty) :
    ccqoObj Q q c (boxArgMinTotal Q q c lb ub I) = subsetBoxMin Q q c lb ub I :=
  (subsetBoxMin_eq_of_isMinOn Q q c (boxArgMinTotal_mem_subBoxSet Q q c hne)
    (boxArgMinTotal_isMinOn Q q c hne)).symm

private lemma boxArgMinTotal_mem_ccqoFeasibleSet (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} {I : Finset κ} {k : ℕ} (hne : (subBoxSet lb ub I).Nonempty)
    (hIk : I.card ≤ k) :
    boxArgMinTotal Q q c lb ub I ∈ ccqoFeasibleSet lb ub k :=
  subBoxSet_subset_ccqoFeasibleSet lb ub hIk (boxArgMinTotal_mem_subBoxSet Q q c hne)

/-- Compatibility predicate between a flag vector `V` and a coordinate box `[lb, ub]`: the box
is nonempty coordinatewise and every coordinate with flag `.zero` or `.containsZero` contains `0`.
-/
def FlagBoxCompat (lb ub : κ → ℝ) (V : κ → CoordFlag) : Prop :=
  (∀ i, lb i ≤ ub i) ∧ ∀ i, V i ≠ .nonzero → lb i ≤ 0 ∧ 0 ≤ ub i

omit [Fintype κ] in
private lemma flagBoxCompat_initialFlag {lb ub : κ → ℝ}
    (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) :
    FlagBoxCompat lb ub (initialFlag κ) :=
  ⟨fun i ↦ (h0 i).1.trans (h0 i).2, fun i _ ↦ h0 i⟩

omit [Fintype κ] in
private lemma flagBoxCompat_initialFlagForBox {lb ub : κ → ℝ}
    (hBox : ∀ i, lb i ≤ ub i) :
    FlagBoxCompat lb ub (initialFlagForBox lb ub) := by
  refine ⟨hBox, fun i hi ↦ ?_⟩
  rw [initialFlagForBox_def] at hi
  dsimp only at hi
  by_cases h0i : lb i ≤ 0 ∧ 0 ≤ ub i
  · exact h0i
  · exfalso; apply hi; simp [h0i]

omit [Fintype κ] in
private lemma flagBoxSet_initialFlagForBox (lb ub : κ → ℝ) :
    flagBoxSet lb ub (initialFlagForBox lb ub) = boxSet lb ub := by
  ext x
  simp only [mem_flagBoxSet_iff, mem_boxSet_iff]
  refine forall_congr' fun i ↦ ?_
  rw [initialFlagForBox_def]
  dsimp only
  split_ifs with h0i heq
  · simp only [CoordFlag.toSet_zero, Set.mem_singleton_iff, heq.1, heq.2]
    constructor
    · intro hx; rw [hx]; exact ⟨le_rfl, le_rfl⟩
    · intro ⟨h1, h2⟩; linarith
  · simp [CoordFlag.toSet_containsZero]
  · simp only [CoordFlag.toSet_nonzero, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · exact fun h ↦ h.1
    · intro hx
      refine ⟨hx, fun hx0 ↦ h0i ?_⟩
      rw [hx0] at hx; exact hx

private lemma nonempty_subBoxSet_nonzeroSet_of_compat {lb ub : κ → ℝ} {V : κ → CoordFlag}
    (hcompat : FlagBoxCompat lb ub V) :
    (subBoxSet lb ub (nonzeroSet V)).Nonempty := by
  classical
  refine ⟨fun i ↦ if lb i ≤ 0 ∧ 0 ≤ ub i then 0 else lb i, ?_⟩
  rw [mem_subBoxSet_iff, mem_boxSet_iff]
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · split_ifs with h0i
    · exact h0i
    · exact ⟨le_rfl, hcompat.1 i⟩
  · have hne : V i ≠ .nonzero := by simpa [mem_nonzeroSet_iff] using hi
    simp [hcompat.2 i hne]

private lemma nonempty_subBoxSet_activeSet_of_compat {lb ub : κ → ℝ} {V : κ → CoordFlag}
    (hcompat : FlagBoxCompat lb ub V) :
    (subBoxSet lb ub (activeSet V)).Nonempty :=
  (nonempty_subBoxSet_nonzeroSet_of_compat hcompat).mono
    (subBoxSet_mono lb ub fun _ hi ↦ by
      rw [mem_nonzeroSet_iff] at hi; rw [mem_activeSet_iff, hi]; decide)

omit [Fintype κ] in
private lemma flagBoxSet_subset_boxSet_of_compat {lb ub : κ → ℝ} {V : κ → CoordFlag}
    (hcompat : FlagBoxCompat lb ub V) :
    flagBoxSet lb ub V ⊆ boxSet lb ub := by
  intro x hx
  rw [mem_flagBoxSet_iff] at hx
  rw [mem_boxSet_iff]
  intro i
  have hxi := hx i
  cases hVi : V i with
  | zero =>
      rw [hVi, CoordFlag.toSet_zero, Set.mem_singleton_iff] at hxi
      rw [hxi]
      exact hcompat.2 i (by rw [hVi]; decide)
  | containsZero =>
      simpa [hVi, CoordFlag.toSet_containsZero] using hxi
  | nonzero =>
      rw [hVi, CoordFlag.toSet_nonzero, Set.mem_sdiff, Set.mem_Icc] at hxi
      exact hxi.1

private lemma flagBoxSet_subset_subBoxSet_of_compat {lb ub : κ → ℝ} {V : κ → CoordFlag}
    (hcompat : FlagBoxCompat lb ub V) :
    flagBoxSet lb ub V ⊆ subBoxSet lb ub (activeSet V) := by
  intro x hx
  rw [mem_subBoxSet_iff]
  refine ⟨flagBoxSet_subset_boxSet_of_compat hcompat hx, fun i hi ↦ ?_⟩
  rw [mem_activeSet_iff, not_not] at hi
  have hxi := (mem_flagBoxSet_iff lb ub V x).mp hx i
  simpa [hi, CoordFlag.toSet_zero] using hxi

private lemma flagBoxSet_d3_fathom_of_compat (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} {k : ℕ} {V : κ → CoordFlag} (hcompat : FlagBoxCompat lb ub V)
    (hD3 : (nonzeroSet V).card = k) :
    boxArgMinTotal Q q c lb ub (nonzeroSet V) ∈ ccqoFeasibleSet lb ub k ∧
      ∀ x ∈ flagBoxSet lb ub V, x ∈ ccqoFeasibleSet lb ub k →
        subsetBoxMin Q q c lb ub (nonzeroSet V) ≤ ccqoObj Q q c x := by
  classical
  have hneN := nonempty_subBoxSet_nonzeroSet_of_compat hcompat
  refine ⟨boxArgMinTotal_mem_ccqoFeasibleSet Q q c hneN hD3.le, fun x hx hfeas ↦ ?_⟩
  rw [mem_ccqoFeasibleSet_iff] at hfeas
  have hsub : nonzeroSet V ⊆ Finset.univ.filter fun i ↦ x i ≠ 0 := by
    intro i hi
    rw [mem_nonzeroSet_iff] at hi
    rw [mem_flagBoxSet_iff] at hx
    have hxi := hx i
    rw [hi, CoordFlag.toSet_nonzero, Set.mem_sdiff, Set.mem_singleton_iff] at hxi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi.2⟩
  have hcard : (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ (nonzeroSet V).card := by
    rw [hD3]; simpa [l0Norm_def] using hfeas.2
  have heq : Finset.univ.filter (fun i ↦ x i ≠ 0) = nonzeroSet V :=
    (Finset.eq_of_subset_of_card_le hsub hcard).symm
  have hxsub : x ∈ subBoxSet lb ub (nonzeroSet V) := by
    rw [mem_subBoxSet_iff]
    refine ⟨hfeas.1, fun i hi ↦ ?_⟩
    rw [← heq, Finset.mem_filter] at hi
    push Not at hi
    exact hi (Finset.mem_univ i)
  exact subsetBoxMin_le_of_mem Q q c hxsub

private lemma flagBoxSet_d24_fathom_of_compat (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} {k : ℕ} {V : κ → CoordFlag} (hcompat : FlagBoxCompat lb ub V)
    (hD24 : (activeSet V).card ≤ k) :
    boxArgMinTotal Q q c lb ub (activeSet V) ∈ ccqoFeasibleSet lb ub k ∧
      ∀ x ∈ flagBoxSet lb ub V,
        x ∈ ccqoFeasibleSet lb ub k ∧
          subsetBoxMin Q q c lb ub (activeSet V) ≤ ccqoObj Q q c x := by
  have hneA := nonempty_subBoxSet_activeSet_of_compat hcompat
  refine ⟨boxArgMinTotal_mem_ccqoFeasibleSet Q q c hneA hD24, fun x hx ↦ ?_⟩
  have hxsub := flagBoxSet_subset_subBoxSet_of_compat hcompat hx
  exact ⟨subBoxSet_subset_ccqoFeasibleSet lb ub hD24 hxsub,
    subsetBoxMin_le_of_mem Q q c hxsub⟩

/-- Process a working box `V` in `IBB+`: delete via `(D1)`, fathom via `(D3)` (after
zero-collapse) or `(D2)`/`(D4)`, else sample a feasible point, apply optional bound pruning
when `boundPrune = true`, and otherwise append `V` to the queue. -/
noncomputable def ibbProcessChild (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (V : κ → CoordFlag) (st : IBBState κ) : IBBState κ :=
  let _ := Classical.propDecidable
  if k < (nonzeroSet V).card then st
  else if (nonzeroSet V).card = k then
    if (subBoxSet lb ub (nonzeroSet V)).Nonempty then
      ibbUpdateBest Q q c (boxArgMinTotal Q q c lb ub (nonzeroSet V)) st
    else st
  else if (activeSet V).card ≤ k then
    if (subBoxSet lb ub (activeSet V)).Nonempty then
      ibbUpdateBest Q q c (boxArgMinTotal Q q c lb ub (activeSet V)) st
    else st
  else
    let st1 := if sampleFeas V ∈ ccqoFeasibleSet lb ub k then
      ibbUpdateBest Q q c (sampleFeas V) st else st
    if boundPrune = true ∧ st1.bestVal < subsetBoxMin Q q c lb ub (activeSet V) then st1
    else { st1 with queue := st1.queue ++ [V] }

lemma ibbProcessChild_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (V : κ → CoordFlag) (st : IBBState κ) :
    ibbProcessChild Q q c lb ub k sampleFeas boundPrune V st =
      let _ := Classical.propDecidable
      if k < (nonzeroSet V).card then st
      else if (nonzeroSet V).card = k then
        if (subBoxSet lb ub (nonzeroSet V)).Nonempty then
          ibbUpdateBest Q q c (boxArgMinTotal Q q c lb ub (nonzeroSet V)) st
        else st
      else if (activeSet V).card ≤ k then
        if (subBoxSet lb ub (activeSet V)).Nonempty then
          ibbUpdateBest Q q c (boxArgMinTotal Q q c lb ub (activeSet V)) st
        else st
      else
        let st1 := if sampleFeas V ∈ ccqoFeasibleSet lb ub k then
          ibbUpdateBest Q q c (sampleFeas V) st else st
        if boundPrune = true ∧ st1.bestVal < subsetBoxMin Q q c lb ub (activeSet V) then st1
        else { st1 with queue := st1.queue ++ [V] } := by
  unfold ibbProcessChild
  rfl

private lemma queuePotential_ibbProcessChild_le (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (V : κ → CoordFlag) (st : IBBState κ) :
    queuePotential (ibbProcessChild Q q c lb ub k sampleFeas boundPrune V st).queue ≤
      queuePotential st.queue + 3 ^ (oneSet V).card := by
  classical
  rw [ibbProcessChild_def]
  dsimp only
  split_ifs <;> simp [queuePotential_append]

private lemma ibbProcessChild_queue_eq_of_oneSet_empty (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {V : κ → CoordFlag} (hEmpty : oneSet V = ∅) (st : IBBState κ) :
    (ibbProcessChild Q q c lb ub k sampleFeas boundPrune V st).queue = st.queue := by
  have hcardEq : (nonzeroSet V).card = (activeSet V).card := by
    have hsum := oneSet_card_add_nonzeroSet_card_eq_activeSet_card V
    rwa [hEmpty, Finset.card_empty, zero_add] at hsum
  rw [ibbProcessChild_def]
  dsimp only
  split_ifs with h1 h2 h2n h3 h3n
  · rfl
  · simp
  · rfl
  · simp
  · rfl
  all_goals (exfalso; omega)

private lemma ibbProcessChild_preserves (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (V : κ → CoordFlag) (hcompat : FlagBoxCompat lb ub V) {st : IBBState κ}
    (hst : st.bestX ∈ ccqoFeasibleSet lb ub k ∧ st.bestVal = ccqoObj Q q c st.bestX ∧
      ∀ U ∈ st.queue, FlagBoxCompat lb ub U) :
    let st' := ibbProcessChild Q q c lb ub k sampleFeas boundPrune V st
    st'.bestX ∈ ccqoFeasibleSet lb ub k ∧
      st'.bestVal = ccqoObj Q q c st'.bestX ∧
      st'.bestVal ≤ st.bestVal ∧
      (∀ W ∈ st.queue, W ∈ st'.queue) ∧
      (∀ U ∈ st'.queue, FlagBoxCompat lb ub U) ∧
      (∀ x ∈ ccqoFeasibleSet lb ub k, x ∈ flagBoxSet lb ub V →
        st'.bestVal ≤ ccqoObj Q q c x ∨ ∃ W ∈ st'.queue, x ∈ flagBoxSet lb ub W) := by
  intro st'
  classical
  dsimp only [st']
  rw [ibbProcessChild_def]
  dsimp only
  have hneN := nonempty_subBoxSet_nonzeroSet_of_compat hcompat
  have hneA := nonempty_subBoxSet_activeSet_of_compat hcompat
  by_cases hD1 : k < (nonzeroSet V).card
  · simp only [hD1, ↓reduceIte]
    exact ⟨hst.1, hst.2.1, le_rfl, fun _ hW ↦ hW, hst.2.2, fun x hx hV ↦
      False.elim (not_mem_ccqoFeasibleSet_of_flag_d1 hD1 x hV hx)⟩
  · simp only [hD1, ↓reduceIte]
    by_cases hD3 : (nonzeroSet V).card = k
    · simp only [hD3, ↓reduceIte, hneN]
      have hfath := flagBoxSet_d3_fathom_of_compat Q q c hcompat hD3
      have hf := ibbUpdateBest_preserves_feasible ⟨hst.1, hst.2.1⟩ hfath.1
      refine ⟨hf.1, hf.2, ibbUpdateBest_bestVal_le _ _ _ _ _, fun _ hW ↦ by simpa using hW,
        fun U hU ↦ hst.2.2 U (by simpa using hU), fun x hx hV ↦ Or.inl ?_⟩
      calc (ibbUpdateBest Q q c (boxArgMinTotal Q q c lb ub (nonzeroSet V)) st).bestVal
          ≤ ccqoObj Q q c (boxArgMinTotal Q q c lb ub (nonzeroSet V)) :=
            ibbUpdateBest_bestVal_le_obj _ _ _ _ _
        _ = subsetBoxMin Q q c lb ub (nonzeroSet V) :=
            ccqoObj_boxArgMinTotal_eq_subsetBoxMin _ _ _ hneN
        _ ≤ ccqoObj Q q c x := hfath.2 x hV hx
    · simp only [hD3, ↓reduceIte]
      by_cases hD24 : (activeSet V).card ≤ k
      · simp only [hD24, ↓reduceIte, hneA]
        have hfath := flagBoxSet_d24_fathom_of_compat Q q c hcompat hD24
        have hf := ibbUpdateBest_preserves_feasible ⟨hst.1, hst.2.1⟩ hfath.1
        refine ⟨hf.1, hf.2, ibbUpdateBest_bestVal_le _ _ _ _ _, fun _ hW ↦ by simpa using hW,
          fun U hU ↦ hst.2.2 U (by simpa using hU), fun x _ hV ↦ Or.inl ?_⟩
        calc (ibbUpdateBest Q q c (boxArgMinTotal Q q c lb ub (activeSet V)) st).bestVal
            ≤ ccqoObj Q q c (boxArgMinTotal Q q c lb ub (activeSet V)) :=
              ibbUpdateBest_bestVal_le_obj _ _ _ _ _
          _ = subsetBoxMin Q q c lb ub (activeSet V) :=
              ccqoObj_boxArgMinTotal_eq_subsetBoxMin _ _ _ hneA
          _ ≤ ccqoObj Q q c x := (hfath.2 x hV).2
      · simp only [hD24, ↓reduceIte]
        set st1 : IBBState κ := @ite (IBBState κ) (sampleFeas V ∈ ccqoFeasibleSet lb ub k)
          (Classical.propDecidable _) (ibbUpdateBest Q q c (sampleFeas V) st) st
        have hst1 : st1.bestX ∈ ccqoFeasibleSet lb ub k ∧
            st1.bestVal = ccqoObj Q q c st1.bestX ∧
            st1.bestVal ≤ st.bestVal ∧
            st1.queue = st.queue := by
          by_cases hS : sampleFeas V ∈ ccqoFeasibleSet lb ub k
          · simp only [st1, hS, ↓reduceIte]
            have hf := ibbUpdateBest_preserves_feasible ⟨hst.1, hst.2.1⟩ hS
            exact ⟨hf.1, hf.2, ibbUpdateBest_bestVal_le _ _ _ _ _, ibbUpdateBest_queue _ _ _ _ _⟩
          · simp only [st1, hS, ↓reduceIte]
            exact ⟨hst.1, hst.2.1, le_rfl, trivial⟩
        change (@ite (IBBState κ)
            (boundPrune = true ∧ st1.bestVal < subsetBoxMin Q q c lb ub (activeSet V))
            (Classical.propDecidable _) st1
            { st1 with queue := st1.queue ++ [V] }).bestX ∈ ccqoFeasibleSet lb ub k ∧ _
        split_ifs with hBP
        · refine ⟨hst1.1, hst1.2.1, hst1.2.2.1, fun _ hW ↦ by rwa [hst1.2.2.2],
            fun U hU ↦ hst.2.2 U (by rwa [← hst1.2.2.2]), fun x _ hV ↦ Or.inl ?_⟩
          exact hBP.2.le.trans
            (subsetBoxMin_le_of_mem Q q c (flagBoxSet_subset_subBoxSet_of_compat hcompat hV))
        · refine ⟨hst1.1, hst1.2.1, hst1.2.2.1, fun W hW ↦ ?_, fun U hU ↦ ?_,
            fun x _ hV ↦ Or.inr ⟨V, by simp, hV⟩⟩
          · exact List.mem_append_left [V] (by rwa [hst1.2.2.2])
          · simp only [List.mem_append, List.mem_singleton, hst1.2.2.2] at hU
            rcases hU with hU | rfl <;> [exact hst.2.2 U hU; exact hcompat]

/-- Recursively branch a flag vector `V` along every `.containsZero` coordinate appearing in
`coords`, producing `2 ^ m` child boxes (`m` = distinct `.containsZero` coordinates in `coords`).
When `coords = [η]`, this produces `[update V η .zero, update V η .nonzero]`. -/
def branchOnList [DecidableEq κ] (V : κ → CoordFlag) : List κ → List (κ → CoordFlag)
  | [] => [V]
  | η :: rest =>
      if V η = .containsZero then
        branchOnList (Function.update V η .zero) rest ++
          branchOnList (Function.update V η .nonzero) rest
      else branchOnList V rest

omit [Fintype κ] in
lemma branchOnList_nil [DecidableEq κ] (V : κ → CoordFlag) :
    branchOnList V [] = [V] := by
  simp [branchOnList]

omit [Fintype κ] in
lemma branchOnList_cons [DecidableEq κ] (V : κ → CoordFlag) (η : κ) (rest : List κ) :
    branchOnList V (η :: rest) =
      if V η = .containsZero then
        branchOnList (Function.update V η .zero) rest ++
          branchOnList (Function.update V η .nonzero) rest
      else branchOnList V rest := by
  simp [branchOnList]

/-- Filter `chooseCoords V` to active `.containsZero` coordinates, falling back to a single
`.containsZero` coordinate from `oneSet V` whenever the filtered list is empty. -/
noncomputable def pickBranchCoords (chooseCoords : (κ → CoordFlag) → List κ)
    (V : κ → CoordFlag) (hne : (oneSet V).Nonempty) : List κ :=
  let cs := (chooseCoords V).filter (fun i ↦ decide (V i = .containsZero))
  if cs = [] then [Classical.choose hne] else cs

lemma pickBranchCoords_def (chooseCoords : (κ → CoordFlag) → List κ)
    (V : κ → CoordFlag) (hne : (oneSet V).Nonempty) :
    pickBranchCoords chooseCoords V hne =
      let cs := (chooseCoords V).filter (fun i ↦ decide (V i = .containsZero))
      if cs = [] then [Classical.choose hne] else cs := by
  unfold pickBranchCoords
  rfl

private lemma pickBranchCoords_spec (chooseCoords : (κ → CoordFlag) → List κ)
    (V : κ → CoordFlag) (hne : (oneSet V).Nonempty) :
    ∃ η ∈ pickBranchCoords chooseCoords V hne, V η = .containsZero := by
  rw [pickBranchCoords_def]
  dsimp only
  split_ifs with hcs
  · exact ⟨Classical.choose hne, by simp, (mem_oneSet_iff V _).mp (Classical.choose_spec hne)⟩
  · obtain ⟨η, hη⟩ := List.exists_mem_of_ne_nil _ hcs
    have hη' := List.mem_filter.mp hη
    exact ⟨η, hη, of_decide_eq_true hη'.2⟩

private lemma queuePotential_branchOnList_le [DecidableEq κ] (V : κ → CoordFlag)
    (cs : List κ) :
    queuePotential (branchOnList V cs) ≤ 3 ^ (oneSet V).card := by
  induction cs generalizing V with
  | nil => simp [branchOnList_nil]
  | cons η rest ih =>
      rw [branchOnList_cons]
      split_ifs with hVη
      · rw [queuePotential_append]
        have hc0 : (oneSet (Function.update V η .zero)).card + 1 = (oneSet V).card :=
          oneSet_update_zero_card hVη
        have hc2 : (oneSet (Function.update V η .nonzero)).card + 1 = (oneSet V).card :=
          oneSet_update_nonzero_card hVη
        have h0 := ih (Function.update V η .zero)
        have h2 := ih (Function.update V η .nonzero)
        rw [← hc0, pow_succ]
        have h2' : queuePotential (branchOnList (Function.update V η .nonzero) rest) ≤
            3 ^ (oneSet (Function.update V η .zero)).card := by
          have hcard : (oneSet (Function.update V η .nonzero)).card =
              (oneSet (Function.update V η .zero)).card := by omega
          simpa [hcard] using h2
        omega
      · exact ih V

private lemma queuePotential_branchOnList_lt [DecidableEq κ] (V : κ → CoordFlag)
    {cs : List κ} (hcs : ∃ η ∈ cs, V η = .containsZero) :
    queuePotential (branchOnList V cs) < 3 ^ (oneSet V).card := by
  induction cs generalizing V with
  | nil => obtain ⟨_, hmem, _⟩ := hcs; cases hmem
  | cons η rest ih =>
      rw [branchOnList_cons]
      split_ifs with hVη
      · rw [queuePotential_append]
        have hc0 : (oneSet (Function.update V η .zero)).card + 1 = (oneSet V).card :=
          oneSet_update_zero_card hVη
        have hc2 : (oneSet (Function.update V η .nonzero)).card + 1 = (oneSet V).card :=
          oneSet_update_nonzero_card hVη
        have h0 := queuePotential_branchOnList_le (Function.update V η .zero) rest
        have h2 := queuePotential_branchOnList_le (Function.update V η .nonzero) rest
        have hcard : (oneSet (Function.update V η .nonzero)).card =
            (oneSet (Function.update V η .zero)).card := by omega
        have h3pos : 0 < 3 ^ (oneSet (Function.update V η .zero)).card := Nat.pow_pos (by omega)
        rw [← hc0, pow_succ]
        rw [hcard] at h2
        omega
      · obtain ⟨η', hmem, hVη'⟩ := hcs
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact False.elim (hVη hVη')
        · exact ih V ⟨η', hrest, hVη'⟩

omit [Fintype κ] in
private lemma flagBoxCompat_update_zero {lb ub : κ → ℝ} [DecidableEq κ] {V : κ → CoordFlag}
    (hcompat : FlagBoxCompat lb ub V) {η : κ} (hVη : V η = .containsZero) :
    FlagBoxCompat lb ub (Function.update V η .zero) := by
  refine ⟨hcompat.1, fun i _ ↦ ?_⟩
  by_cases hi : i = η
  · subst hi; exact hcompat.2 i (by rw [hVη]; decide)
  · rw [Function.update_of_ne hi] at *
    apply hcompat.2 i
    simpa [Function.update_of_ne hi] using ‹_›

omit [Fintype κ] in
private lemma flagBoxCompat_update_nonzero {lb ub : κ → ℝ} [DecidableEq κ] {V : κ → CoordFlag}
    (hcompat : FlagBoxCompat lb ub V) (η : κ) :
    FlagBoxCompat lb ub (Function.update V η .nonzero) := by
  refine ⟨hcompat.1, fun i hi ↦ ?_⟩
  by_cases h : i = η
  · subst h; simp at hi
  · rw [Function.update_of_ne h] at hi
    exact hcompat.2 i hi

omit [Fintype κ] in
private lemma flagBoxCompat_branchOnList [DecidableEq κ] {lb ub : κ → ℝ} {V : κ → CoordFlag}
    (hcompat : FlagBoxCompat lb ub V) (cs : List κ) :
    ∀ W ∈ branchOnList V cs, FlagBoxCompat lb ub W := by
  induction cs generalizing V with
  | nil => intro W hW; simp only [branchOnList_nil, List.mem_singleton] at hW; rwa [hW]
  | cons η rest ih =>
      rw [branchOnList_cons]
      split_ifs with hVη
      · intro W hW
        rw [List.mem_append] at hW
        rcases hW with hW | hW
        · exact ih (flagBoxCompat_update_zero hcompat hVη) W hW
        · exact ih (flagBoxCompat_update_nonzero hcompat η) W hW
      · exact ih hcompat

omit [Fintype κ] in
private lemma mem_flagBoxSet_branchOnList_iff [DecidableEq κ] {lb ub : κ → ℝ}
    {V : κ → CoordFlag} (hcompat : FlagBoxCompat lb ub V) (cs : List κ) (x : κ → ℝ) :
    x ∈ flagBoxSet lb ub V ↔ ∃ W ∈ branchOnList V cs, x ∈ flagBoxSet lb ub W := by
  induction cs generalizing V with
  | nil => simp [branchOnList_nil]
  | cons η rest ih =>
      rw [branchOnList_cons]
      split_ifs with hVη
      · have h0η : lb η ≤ 0 ∧ 0 ≤ ub η := hcompat.2 η (by rw [hVη]; decide)
        rw [flagBoxSet_branch_eq_union h0η hVη, Set.mem_union]
        rw [ih (flagBoxCompat_update_zero hcompat hVη),
          ih (flagBoxCompat_update_nonzero hcompat η)]
        simp [or_and_right, exists_or]
      · exact ih hcompat

private lemma queuePotential_foldl_ibbProcessChild_le (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (children : List (κ → CoordFlag)) (st : IBBState κ) :
    queuePotential
        (children.foldl
          (fun acc W ↦ ibbProcessChild Q q c lb ub k sampleFeas boundPrune W acc) st).queue ≤
      queuePotential st.queue + queuePotential children := by
  induction children generalizing st with
  | nil => simp
  | cons W rest ih =>
      rw [List.foldl_cons, queuePotential_cons]
      have h1 := (ih (ibbProcessChild Q q c lb ub k sampleFeas boundPrune W st))
      have h2 := queuePotential_ibbProcessChild_le Q q c lb ub k sampleFeas boundPrune W st
      omega

private lemma foldl_ibbProcessChild_preserves (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (children : List (κ → CoordFlag))
    (hcompat : ∀ W ∈ children, FlagBoxCompat lb ub W) {st : IBBState κ}
    (hst : st.bestX ∈ ccqoFeasibleSet lb ub k ∧ st.bestVal = ccqoObj Q q c st.bestX ∧
      ∀ U ∈ st.queue, FlagBoxCompat lb ub U) :
    let st' := children.foldl
      (fun acc W ↦ ibbProcessChild Q q c lb ub k sampleFeas boundPrune W acc) st
    st'.bestX ∈ ccqoFeasibleSet lb ub k ∧
      st'.bestVal = ccqoObj Q q c st'.bestX ∧
      st'.bestVal ≤ st.bestVal ∧
      (∀ U ∈ st.queue, U ∈ st'.queue) ∧
      (∀ U ∈ st'.queue, FlagBoxCompat lb ub U) ∧
      (∀ W ∈ children, ∀ x ∈ ccqoFeasibleSet lb ub k, x ∈ flagBoxSet lb ub W →
        st'.bestVal ≤ ccqoObj Q q c x ∨ ∃ U ∈ st'.queue, x ∈ flagBoxSet lb ub U) := by
  induction children generalizing st with
  | nil =>
      simp only [List.foldl_nil, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hst.1, hst.2.1, le_rfl, fun _ hU ↦ hU, hst.2.2⟩
  | cons W rest ih =>
      rw [List.foldl_cons]
      have hWcompat : FlagBoxCompat lb ub W := hcompat W (by simp)
      have hrestCompat : ∀ W' ∈ rest, FlagBoxCompat lb ub W' :=
        fun W' hW' ↦ hcompat W' (by simp [hW'])
      have hp1 := ibbProcessChild_preserves Q q c lb ub k sampleFeas boundPrune W hWcompat hst
      have hp2 := ih hrestCompat ⟨hp1.1, hp1.2.1, hp1.2.2.2.2.1⟩
      refine ⟨hp2.1, hp2.2.1, hp2.2.2.1.trans hp1.2.2.1,
        fun U hU ↦ hp2.2.2.2.1 U (hp1.2.2.2.1 U hU), hp2.2.2.2.2.1, fun W' hW' x hx hxW' ↦ ?_⟩
      rcases List.mem_cons.mp hW' with rfl | hW'rest
      · rcases hp1.2.2.2.2.2 x hx hxW' with hle | ⟨U, hU1, hxU⟩
        · exact Or.inl (hp2.2.2.1.trans hle)
        · exact Or.inr ⟨U, hp2.2.2.2.1 U hU1, hxU⟩
      · exact hp2.2.2.2.2.2 W' hW'rest x hx hxW'

/-- Single iteration of Algorithm `IBB+`, selecting an index `chooseIdx st.queue % length`
and branching on `pickBranchCoords chooseCoords V hne` (supporting single- or multi-coordinate
branching over an arbitrary feasible box `[lb, ub]`, or fathoming `V` when `oneSet V = ∅`). -/
noncomputable def ibbStep [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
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
            let cs := pickBranchCoords chooseCoords V hne
            (branchOnList V cs).foldl
              (fun acc W ↦ ibbProcessChild Q q c lb ub k sampleFeas boundPrune W acc) st0
          else
            ibbProcessChild Q q c lb ub k sampleFeas boundPrune V st0

lemma ibbStep_def [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (st : IBBState κ) :
    ibbStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st =
      match st.queue with
      | [] => st
      | _ :: _ =>
          let i := chooseIdx st.queue % st.queue.length
          match st.queue.drop i with
          | [] => st
          | V :: rest =>
              let st0 := { st with queue := st.queue.take i ++ rest }
              if hne : (oneSet V).Nonempty then
                let cs := pickBranchCoords chooseCoords V hne
                (branchOnList V cs).foldl
                  (fun acc W ↦ ibbProcessChild Q q c lb ub k sampleFeas boundPrune W acc) st0
              else
                ibbProcessChild Q q c lb ub k sampleFeas boundPrune V st0 := by
  unfold ibbStep
  rfl

@[simp, grind =]
lemma ibbStep_nil [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {st : IBBState κ} (h : st.queue = []) :
    ibbStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st = st := by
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
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {st : IBBState κ} (hne : st.queue ≠ []) {V : κ → CoordFlag} {rest : List (κ → CoordFlag)}
    (hdrop : st.queue.drop (chooseIdx st.queue % st.queue.length) = V :: rest) :
    ibbStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st =
      let st0 := { st with queue := st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest }
      if hne1 : (oneSet V).Nonempty then
        let cs := pickBranchCoords chooseCoords V hne1
        (branchOnList V cs).foldl
          (fun acc W ↦ ibbProcessChild Q q c lb ub k sampleFeas boundPrune W acc) st0
      else
        ibbProcessChild Q q c lb ub k sampleFeas boundPrune V st0 := by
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
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {st : IBBState κ} (hne : st.queue ≠ []) :
    queuePotential (ibbStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st).queue
      < queuePotential st.queue := by
  obtain ⟨V, rest, hdrop, _⟩ := queue_split_of_ne_nil st.queue (chooseIdx st.queue) hne
  have hpot := queuePotential_split_eq hdrop
  rw [ibbStep_eq_of_split Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune hne hdrop]
  by_cases hne1 : (oneSet V).Nonempty
  · simp only [hne1, ↓reduceDIte]
    set cs := pickBranchCoords chooseCoords V hne1
    have hcs : ∃ η ∈ cs, V η = .containsZero := pickBranchCoords_spec chooseCoords V hne1
    let st0 : IBBState κ :=
      { st with queue := st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest }
    have hfold := queuePotential_foldl_ibbProcessChild_le Q q c lb ub k sampleFeas boundPrune
      (branchOnList V cs) st0
    have hlt := queuePotential_branchOnList_lt V hcs
    dsimp only [st0] at hfold
    omega
  · simp only [hne1, ↓reduceDIte]
    have hempty : oneSet V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne1
    have hqeq := ibbProcessChild_queue_eq_of_oneSet_empty Q q c lb ub k sampleFeas boundPrune
      hempty { st with queue := st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest }
    have hpos : 0 < 3 ^ (oneSet V).card := Nat.pow_pos (by omega)
    rw [hqeq, hpot]
    dsimp only
    omega

/-- Invariant maintained by `IBB+`: feasible incumbent matching `bestVal`, every queued box is
compatible with `[lb, ub]`, and every feasible point either has objective at least `bestVal` or
belongs to some queued box. -/
private def IBBInv (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (k : ℕ)
    (st : IBBState κ) : Prop :=
  st.bestX ∈ ccqoFeasibleSet lb ub k ∧
    st.bestVal = ccqoObj Q q c st.bestX ∧
    (∀ V ∈ st.queue, FlagBoxCompat lb ub V) ∧
    ∀ x ∈ ccqoFeasibleSet lb ub k,
      st.bestVal ≤ ccqoObj Q q c x ∨ ∃ V ∈ st.queue, x ∈ flagBoxSet lb ub V

private lemma ibbInv_initialStateForBox (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} {k : ℕ} {y₀ : κ → ℝ} (hy₀ : y₀ ∈ ccqoFeasibleSet lb ub k) :
    IBBInv Q q c lb ub k (initialStateForBox Q q c lb ub y₀) := by
  have hy₀' := (mem_ccqoFeasibleSet_iff lb ub k y₀).mp hy₀
  have hBox : ∀ i, lb i ≤ ub i := (nonempty_boxSet_iff lb ub).mp ⟨y₀, hy₀'.1⟩
  refine ⟨hy₀, rfl, fun V hV ↦ ?_, fun x hx ↦ Or.inr ?_⟩
  · simp only [initialStateForBox_def, List.mem_singleton] at hV
    subst hV
    exact flagBoxCompat_initialFlagForBox hBox
  · refine ⟨initialFlagForBox lb ub, by simp [initialStateForBox_def], ?_⟩
    rw [flagBoxSet_initialFlagForBox]
    exact ((mem_ccqoFeasibleSet_iff lb ub k x).mp hx).1

private lemma ibbInv_initialState (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ) :
    IBBInv Q q c lb ub k (initialState Q q c) := by
  refine ⟨(mem_ccqoFeasibleSet_iff lb ub k _).mpr
    ⟨(zero_mem_boxSet_iff lb ub).mpr h0, by simp [initialState]⟩, rfl, fun V hV ↦ ?_,
    fun x hx ↦ Or.inr ?_⟩
  · simp only [initialState_def, List.mem_singleton] at hV
    subst hV
    exact flagBoxCompat_initialFlag h0
  · refine ⟨initialFlag κ, by simp [initialState], ?_⟩
    rw [flagBoxSet_initialFlag]
    exact ((mem_ccqoFeasibleSet_iff lb ub k x).mp hx).1

private lemma ibbStep_preserves [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {st : IBBState κ} (hinv : IBBInv Q q c lb ub k st) :
    IBBInv Q q c lb ub k
      (ibbStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st) := by
  by_cases hne : st.queue = []
  · rw [ibbStep_nil _ _ _ _ _ _ _ _ _ _ hne]; exact hinv
  · obtain ⟨V, rest, hdrop, hsplit⟩ := queue_split_of_ne_nil st.queue (chooseIdx st.queue) hne
    have hmem_split : ∀ W ∈ st.queue,
        W = V ∨ W ∈ st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest := by
      intro W hW
      rw [hsplit, List.mem_append, List.mem_cons] at hW
      rcases hW with hW1 | rfl | hW2
      · exact Or.inr (List.mem_append_left _ hW1)
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ hW2)
    have hVmem : V ∈ st.queue := by
      rw [hsplit]; exact List.mem_append_right _ (by simp)
    have hVcompat : FlagBoxCompat lb ub V := hinv.2.2.1 V hVmem
    have hrestCompat : ∀ U ∈ st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest,
        FlagBoxCompat lb ub U := by
      intro U hU
      apply hinv.2.2.1 U
      rw [hsplit]
      rw [List.mem_append] at hU ⊢
      rcases hU with hU | hU
      · exact Or.inl hU
      · exact Or.inr (List.mem_cons_of_mem V hU)
    rw [ibbStep_eq_of_split Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune hne hdrop]
    set st0 : IBBState κ :=
      { st with queue := st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest }
    have hst0 : st0.bestX ∈ ccqoFeasibleSet lb ub k ∧
        st0.bestVal = ccqoObj Q q c st0.bestX ∧
        ∀ U ∈ st0.queue, FlagBoxCompat lb ub U :=
      ⟨hinv.1, hinv.2.1, hrestCompat⟩
    by_cases hne1 : (oneSet V).Nonempty
    · simp only [hne1, ↓reduceDIte]
      set cs := pickBranchCoords chooseCoords V hne1
      have hchildrenCompat : ∀ W ∈ branchOnList V cs, FlagBoxCompat lb ub W :=
        flagBoxCompat_branchOnList hVcompat cs
      have hfold := foldl_ibbProcessChild_preserves Q q c lb ub k sampleFeas boundPrune
        (branchOnList V cs) hchildrenCompat hst0
      refine ⟨hfold.1, hfold.2.1, hfold.2.2.2.2.1, fun x hx ↦ ?_⟩
      rcases hinv.2.2.2 x hx with hle | ⟨W, hW, hxW⟩
      · exact Or.inl (hfold.2.2.1.trans hle)
      · rcases hmem_split W hW with rfl | hWrest
        · rw [mem_flagBoxSet_branchOnList_iff hVcompat cs x] at hxW
          obtain ⟨W', hW', hxW'⟩ := hxW
          exact hfold.2.2.2.2.2 W' hW' x hx hxW'
        · exact Or.inr ⟨W, hfold.2.2.2.1 W hWrest, hxW⟩
    · simp only [hne1, ↓reduceDIte]
      have hp1 := ibbProcessChild_preserves Q q c lb ub k sampleFeas boundPrune V hVcompat hst0
      refine ⟨hp1.1, hp1.2.1, hp1.2.2.2.2.1, fun x hx ↦ ?_⟩
      rcases hinv.2.2.2 x hx with hle | ⟨W, hW, hxW⟩
      · exact Or.inl (hp1.2.2.1.trans hle)
      · rcases hmem_split W hW with rfl | hWrest
        · exact hp1.2.2.2.2.2 x hx hxW
        · exact Or.inr ⟨W, hp1.2.2.2.1 W hWrest, hxW⟩

end StepAndInvariant

section RunAndTheorem1

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Total recursive execution of Algorithm `IBB+` until the node queue becomes empty. -/
noncomputable def ibbRun (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (st : IBBState κ) : IBBState κ :=
  if st.queue = [] then st
  else ibbRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (ibbStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st)
termination_by queuePotential st.queue
decreasing_by
  exact queuePotential_ibbStep_lt Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (by assumption)

lemma ibbRun_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) (st : IBBState κ) :
    ibbRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st =
      if st.queue = [] then st
      else ibbRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
        (ibbStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st) := by
  by_cases h : st.queue = [] <;>
    (simp only [h, ↓reduceIte]; conv_lhs => rw [ibbRun]; simp only [h, ↓reduceIte])

@[simp, grind =]
lemma ibbRun_nil (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {st : IBBState κ} (h : st.queue = []) :
    ibbRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st = st := by
  rw [ibbRun_def, h]; simp

/-- Iteration count taken by `ibbRun` starting from `st`. -/
noncomputable def ibbIterCount (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (st : IBBState κ) : ℕ :=
  if st.queue = [] then 0
  else 1 + ibbIterCount Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (ibbStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st)
termination_by queuePotential st.queue
decreasing_by
  exact queuePotential_ibbStep_lt Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (by assumption)

lemma ibbIterCount_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) (st : IBBState κ) :
    ibbIterCount Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st =
      if st.queue = [] then 0
      else 1 + ibbIterCount Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
        (ibbStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st) := by
  by_cases h : st.queue = [] <;>
    (simp only [h, ↓reduceIte]; conv_lhs => rw [ibbIterCount]; simp only [h, ↓reduceIte])

@[simp, grind =]
lemma ibbIterCount_nil (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    {st : IBBState κ} (h : st.queue = []) :
    ibbIterCount Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st = 0 := by
  rw [ibbIterCount_def, h]; simp

/-- The number of `ibbStep` iterations from `st` to termination is at most
`queuePotential st.queue`. -/
lemma ibbIterCount_le_queuePotential (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (st : IBBState κ) :
    ibbIterCount Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st ≤
      queuePotential st.queue := by
  fun_induction ibbIterCount Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st with
  | case1 st _ => simp
  | case2 st h ih =>
      have hlt := queuePotential_ibbStep_lt Q q c lb ub k chooseIdx chooseCoords sampleFeas
        boundPrune h
      omega

/-- Starting from `initialStateForBox Q q c lb ub y₀`, Algorithm `IBB+` terminates in at most
`3 ^ Fintype.card κ` iterations. -/
theorem ibbRun_steps_le (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ) (y₀ : κ → ℝ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    ibbIterCount Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
      (initialStateForBox Q q c lb ub y₀) ≤ 3 ^ Fintype.card κ := by
  refine (ibbIterCount_le_queuePotential Q q c lb ub k chooseIdx chooseCoords sampleFeas
    boundPrune (initialStateForBox Q q c lb ub y₀)).trans ?_
  simp only [initialStateForBox_def, queuePotential_cons, queuePotential_nil, add_zero, oneSet_def]
  exact Nat.pow_le_pow_right (by omega)
    ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

/-- Starting from `initialState Q q c`, Algorithm `IBB+` terminates in at most
`3 ^ Fintype.card κ` iterations. -/
theorem ibbRun_steps_le_initialState (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    ibbIterCount Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
      (initialState Q q c) ≤ 3 ^ Fintype.card κ := by
  refine (ibbIterCount_le_queuePotential Q q c lb ub k chooseIdx chooseCoords sampleFeas
    boundPrune (initialState Q q c)).trans_eq ?_
  simp [initialState, queuePotential]

private lemma ibbRun_queue_eq_nil (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (st : IBBState κ) :
    (ibbRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st).queue = [] := by
  fun_induction ibbRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st with
  | case1 st h => exact h
  | case2 st _ ih => exact ih

private lemma ibbRun_inv (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool)
    (st : IBBState κ) (hinv : IBBInv Q q c lb ub k st) :
    IBBInv Q q c lb ub k
      (ibbRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st) := by
  fun_induction ibbRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st with
  | case1 st _ => exact hinv
  | case2 st _ ih =>
      exact ih (ibbStep_preserves Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune hinv)

/-- For any feasible starting point `y₀ ∈ ccqoFeasibleSet lb ub k` and any node selection,
single- or multi-coordinate branching, feasible sampling, and pruning choices, `ibbRun` from
`initialStateForBox Q q c lb ub y₀` returns a global minimizer in `IsCCQOMin Q q c lb ub k`. -/
theorem ibbRun_isCCQOMin_of_feasible (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ) {y₀ : κ → ℝ} (hy₀ : y₀ ∈ ccqoFeasibleSet lb ub k)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    IsCCQOMin Q q c lb ub k
      (ibbRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
        (initialStateForBox Q q c lb ub y₀)).bestX := by
  have hinv := ibbRun_inv Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (initialStateForBox Q q c lb ub y₀) (ibbInv_initialStateForBox Q q c hy₀)
  have hnil := ibbRun_queue_eq_nil Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (initialStateForBox Q q c lb ub y₀)
  refine (isCCQOMin_def _ _ _ _ _ _ _).mpr ⟨hinv.1, fun x hx ↦ ?_⟩
  rcases hinv.2.2.2 x hx with hle | ⟨V, hV, _⟩
  · rwa [← hinv.2.1]
  · rw [hnil] at hV; cases hV

/-- For an arbitrary feasible CCQO box `B = [lb, ub]` (`(ccqoFeasibleSet lb ub k).Nonempty`,
without assuming `0 ∈ B`) and any node selection, single- or multi-coordinate branching, feasible
sampling, and pruning choices, `ibbRun` returns a global minimizer in
`IsCCQOMin Q q c lb ub k`. -/
theorem ibbRun_isCCQOMin (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ) (hne : (ccqoFeasibleSet lb ub k).Nonempty)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    IsCCQOMin Q q c lb ub k
      (ibbRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
        (initialStateForBox Q q c lb ub (Classical.choose hne))).bestX :=
  ibbRun_isCCQOMin_of_feasible Q q c lb ub k (Classical.choose_spec hne)
    chooseIdx chooseCoords sampleFeas boundPrune

/-- When `0 ∈ boxSet lb ub`, `ibbRun` starting from `initialState Q q c` returns a global
minimizer in `IsCCQOMin Q q c lb ub k`. -/
theorem ibbRun_isCCQOMin_of_zero_mem (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    IsCCQOMin Q q c lb ub k
      (ibbRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
        (initialState Q q c)).bestX := by
  have hinv := ibbRun_inv Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (initialState Q q c) (ibbInv_initialState Q q c h0 k)
  have hnil := ibbRun_queue_eq_nil Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (initialState Q q c)
  refine (isCCQOMin_def _ _ _ _ _ _ _).mpr ⟨hinv.1, fun x hx ↦ ?_⟩
  rcases hinv.2.2.2 x hx with hle | ⟨V, hV, _⟩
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
incumbent returned by `ibbRun` over any feasible box `[lb, ub]` satisfies
`IsCCQOMin Q q c lb ub k`. -/
theorem ibbRun_isCCQOMin_posSemidef [DecidableEq κ] {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef)
    (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (k : ℕ) (hne : (ccqoFeasibleSet lb ub k).Nonempty)
    (chooseIdx : List (κ → CoordFlag) → ℕ) (chooseCoords : (κ → CoordFlag) → List κ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    (∀ x y : κ → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ccqoObj Q q c (a • x + b • y) ≤ a * ccqoObj Q q c x + b * ccqoObj Q q c y) ∧
    IsCCQOMin Q q c lb ub k
      (ibbRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
        (initialStateForBox Q q c lb ub (Classical.choose hne))).bestX :=
  ⟨fun _ _ _ _ ha hb hab ↦ convex_ccqoObj_of_posSemidef hQ q c ha hb hab,
    ibbRun_isCCQOMin Q q c lb ub k hne chooseIdx chooseCoords sampleFeas boundPrune⟩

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
            (fun i : Fin L.length ↦ subsetBoxMin Q q c lb ub (activeSet L[i.1])) hne)).1 := by
  unfold ibbPickBFS
  rfl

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
            (fun i : Fin L.length ↦ (nonzeroSet L[i.1]).card) hne)).1 := by
  unfold ibbPickDFS
  rfl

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
maximizing `|x̂_i|`, where `x̂ = boxArgMinTotal ... (activeSet V)` attains `lb f(V)`. -/
noncomputable def ibbBranchMaxAbs [Nonempty κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (V : κ → CoordFlag) : κ :=
  if hne : (oneSet V).Nonempty then
    Classical.choose (Finset.exists_max_image (oneSet V)
      (fun i ↦ |boxArgMinTotal Q q c lb ub (activeSet V) i|) hne)
  else Classical.arbitrary κ

lemma ibbBranchMaxAbs_def [Nonempty κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (V : κ → CoordFlag) :
    ibbBranchMaxAbs Q q c lb ub V =
      if hne : (oneSet V).Nonempty then
        Classical.choose (Finset.exists_max_image (oneSet V)
          (fun i ↦ |boxArgMinTotal Q q c lb ub (activeSet V) i|) hne)
      else Classical.arbitrary κ := by
  unfold ibbBranchMaxAbs
  rfl

/-- Whenever `oneSet V` is nonempty, `ibbBranchMaxAbs Q q c lb ub V` belongs to
`oneSet V`. -/
theorem ibbBranchMaxAbs_mem_oneSet [Nonempty κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) {V : κ → CoordFlag}
    (hne : (oneSet V).Nonempty) :
    ibbBranchMaxAbs Q q c lb ub V ∈ oneSet V := by
  simp only [ibbBranchMaxAbs_def, hne, ↓reduceDIte]
  exact (Classical.choose_spec (Finset.exists_max_image (oneSet V)
    (fun i ↦ |boxArgMinTotal Q q c lb ub (activeSet V) i|) hne)).1

/-- For every `i ∈ oneSet V`, `ibbBranchMaxAbs Q q c lb ub V` attains at least as large
an entry magnitude `|boxArgMinTotal Q q c lb ub (activeSet V) _|` as `i`. -/
theorem ibbBranchMaxAbs_max [Nonempty κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) {V : κ → CoordFlag}
    {i : κ} (hi : i ∈ oneSet V) :
    |boxArgMinTotal Q q c lb ub (activeSet V) i| ≤
      |boxArgMinTotal Q q c lb ub (activeSet V) (ibbBranchMaxAbs Q q c lb ub V)| := by
  have hne : (oneSet V).Nonempty := ⟨i, hi⟩
  simp only [ibbBranchMaxAbs_def, hne, ↓reduceDIte]
  exact (Classical.choose_spec (Finset.exists_max_image (oneSet V)
    (fun j ↦ |boxArgMinTotal Q q c lb ub (activeSet V) j|) hne)).2 i hi

/-- Running `ibbRun` over any feasible box `[lb, ub]` with best-first selection `ibbPickBFS` and
maximum-magnitude branching `ibbBranchMaxAbs` returns a global minimizer in
`IsCCQOMin Q q c lb ub k`. -/
theorem ibbRun_bfs_isCCQOMin [DecidableEq κ] [Nonempty κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ)
    (c : ℝ) (lb ub : κ → ℝ) (k : ℕ) (hne : (ccqoFeasibleSet lb ub k).Nonempty)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    IsCCQOMin Q q c lb ub k
      (ibbRun Q q c lb ub k (ibbPickBFS Q q c lb ub)
        (fun V ↦ [ibbBranchMaxAbs Q q c lb ub V]) sampleFeas boundPrune
        (initialStateForBox Q q c lb ub (Classical.choose hne))).bestX :=
  ibbRun_isCCQOMin Q q c lb ub k hne (ibbPickBFS Q q c lb ub)
    (fun V ↦ [ibbBranchMaxAbs Q q c lb ub V]) sampleFeas boundPrune

/-- Running `ibbRun` over any feasible box `[lb, ub]` with depth-first selection `ibbPickDFS` and
maximum-magnitude branching `ibbBranchMaxAbs` returns a global minimizer in
`IsCCQOMin Q q c lb ub k`. -/
theorem ibbRun_dfs_isCCQOMin [DecidableEq κ] [Nonempty κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ)
    (c : ℝ) (lb ub : κ → ℝ) (k : ℕ) (hne : (ccqoFeasibleSet lb ub k).Nonempty)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    IsCCQOMin Q q c lb ub k
      (ibbRun Q q c lb ub k ibbPickDFS
        (fun V ↦ [ibbBranchMaxAbs Q q c lb ub V]) sampleFeas boundPrune
        (initialStateForBox Q q c lb ub (Classical.choose hne))).bestX :=
  ibbRun_isCCQOMin Q q c lb ub k hne ibbPickDFS
    (fun V ↦ [ibbBranchMaxAbs Q q c lb ub V]) sampleFeas boundPrune

/-- When `0 ∈ boxSet lb ub`, running `ibbRun` from `initialState Q q c` with `ibbPickBFS` and
`ibbBranchMaxAbs` returns a global minimizer in `IsCCQOMin Q q c lb ub k`. -/
theorem ibbRun_bfs_isCCQOMin_of_zero_mem [DecidableEq κ] [Nonempty κ] (Q : Matrix κ κ ℝ)
    (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    IsCCQOMin Q q c lb ub k
      (ibbRun Q q c lb ub k (ibbPickBFS Q q c lb ub)
        (fun V ↦ [ibbBranchMaxAbs Q q c lb ub V]) sampleFeas boundPrune
        (initialState Q q c)).bestX :=
  ibbRun_isCCQOMin_of_zero_mem Q q c lb ub h0 k (ibbPickBFS Q q c lb ub)
    (fun V ↦ [ibbBranchMaxAbs Q q c lb ub V]) sampleFeas boundPrune

/-- When `0 ∈ boxSet lb ub`, running `ibbRun` from `initialState Q q c` with `ibbPickDFS` and
`ibbBranchMaxAbs` returns a global minimizer in `IsCCQOMin Q q c lb ub k`. -/
theorem ibbRun_dfs_isCCQOMin_of_zero_mem [DecidableEq κ] [Nonempty κ] (Q : Matrix κ κ ℝ)
    (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ)
    (sampleFeas : (κ → CoordFlag) → κ → ℝ) (boundPrune : Bool) :
    IsCCQOMin Q q c lb ub k
      (ibbRun Q q c lb ub k ibbPickDFS
        (fun V ↦ [ibbBranchMaxAbs Q q c lb ub V]) sampleFeas boundPrune
        (initialState Q q c)).bestX :=
  ibbRun_isCCQOMin_of_zero_mem Q q c lb ub h0 k ibbPickDFS
    (fun V ↦ [ibbBranchMaxAbs Q q c lb ub V]) sampleFeas boundPrune

end SelectionAndBranchingRules

end IBBAlgorithm

end Papers.arxiv_2504_04043
