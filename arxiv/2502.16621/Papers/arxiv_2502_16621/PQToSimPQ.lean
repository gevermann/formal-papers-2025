module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.PQToTLP

import Mathlib.Tactic.Linarith

/-!
# Linear-Time Reduction from `SeqPQ` to Max-Degree-2 `SimPQ` (`thm:pqrob2simpq` Part 1)

This module formalizes the reduction part of Theorem `thm:pqrob2simpq` (`main.tex:486-497`):
given any concrete Sequential PQ-Ordering instance `I`, `seqPQToSimPQ I` produces in linear time
(`≤ 12 * (I.size + 1)`) and linear output size (`≤ 12 * (I.size + 1)`) an equivalent
alternating-path max-degree-2 (hence 2-fixed) Simultaneous PQ-Ordering instance `seqPQToSimPQVal I`.
-/

public section

namespace Papers.arxiv_2502_16621

open scoped BigOperators

/-! ### Universal PQ-Trees and Leaf Reindexing -/

/-- For a duplicate-free list `l`, `l.idxOf l[i] = i`. -/
private theorem idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (i : ℕ) (hi : i < l.length) : l.idxOf (l[i]'hi) = i := by
  have hlt := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  exact (List.Nodup.getElem_inj_iff hnd).mp (List.getElem_idxOf hlt)

/-- A well-formed universal PQ-tree on `Fin n` representing every permutation of `Fin n`:
`.empty` for `n = 0`, `.leaf 0` for `n = 1`, and a single P-node over all leaves for `n ≥ 2`. -/
def univPQTree : (n : ℕ) → PQTree (Fin n)
  | 0 => .empty
  | 1 => .leaf ⟨0, by omega⟩
  | n + 2 => .pNode ((List.finRange (n + 2)).map PQTree.leaf)

/-- `univPQTree n` is never `.null`. -/
theorem univPQTree_ne_null (n : ℕ) : univPQTree n ≠ .null := by
  match n with
  | 0 => simp [univPQTree]
  | 1 => simp [univPQTree]
  | n + 2 => simp [univPQTree]

/-- `univPQTree n` has leaves list `List.finRange n`. -/
theorem univPQTree_leavesList (n : ℕ) : (univPQTree n).leavesList = List.finRange n := by
  match n with
  | 0 => simp [univPQTree]
  | 1 => simp [univPQTree, List.finRange]
  | n + 2 =>
    rw [univPQTree, PQTree.leavesList_pNode, List.flatMap_map]
    have hgen : ∀ l : List (Fin (n + 2)), (l.flatMap fun x ↦ (PQTree.leaf x).leavesList) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        rw [List.flatMap_cons, PQTree.leavesList_leaf, List.singleton_append, ih]
    exact hgen (List.finRange (n + 2))

/-- `univPQTree n` has leaf set `Finset.univ`. -/
theorem univPQTree_leaves (n : ℕ) : (univPQTree n).leaves = Finset.univ := by
  ext x
  rw [PQTree.mem_leaves, univPQTree_leavesList]
  simp [List.mem_finRange]

/-- `univPQTree n` is well-formed. -/
theorem univPQTree_wellFormed (n : ℕ) : (univPQTree n).WellFormed := by
  rw [PQTree.wellFormed_iff, univPQTree_leavesList]
  refine ⟨List.nodup_finRange n, ?_⟩
  match n with
  | 0 => exact Or.inr (Or.inl rfl)
  | 1 => exact Or.inr (Or.inr (PQTree.isNonNullSubtree_leaf _))
  | n + 2 =>
    refine Or.inr (Or.inr ?_)
    rw [univPQTree, PQTree.isNonNullSubtree_pNode]
    refine ⟨by simp [List.finRange_succ], ?_⟩
    intro c hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact PQTree.isNonNullSubtree_leaf x

/-- `univPQTree n` has at most `n + 1` nodes. -/
theorem univPQTree_nodeCount_le (n : ℕ) : (univPQTree n).nodeCount ≤ n + 1 := by
  match n with
  | 0 => simp [univPQTree]
  | 1 => simp [univPQTree]
  | n + 2 =>
    rw [univPQTree, PQTree.nodeCount_pNode, List.map_map]
    have hsum : ∀ l : List (Fin (n + 2)),
        (l.map (PQTree.nodeCount ∘ PQTree.leaf)).sum = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, Function.comp_apply, PQTree.nodeCount_leaf, List.sum_cons,
          List.length_cons]
        omega
    rw [hsum, List.length_finRange]
    omega

/-- `univPQTree n` represents every permutation of `List.finRange n`. -/
theorem univPQTree_represents_iff (n : ℕ) (l : List (Fin n)) :
    (univPQTree n).Represents l ↔ l.Perm (List.finRange n) := by
  match n with
  | 0 =>
    simp only [univPQTree, List.finRange_zero]
    constructor
    · intro h; cases h; exact List.Perm.refl []
    · intro hp; rw [List.perm_nil.mp hp]; exact .empty
  | 1 =>
    simp only [univPQTree, List.finRange_succ, List.finRange_zero, List.map_nil]
    constructor
    · intro h; cases h; exact List.Perm.refl _
    · intro hp; rw [List.perm_singleton.mp hp]; exact .leaf _
  | n + 2 =>
    exact represents_pNode_map_leaf_iff (List.finRange (n + 2)) l

/-- Every linear order on `Fin n` satisfies `univPQTree n`. -/
theorem univPQTree_satisfies (n : ℕ) (σ : LinearOrder (Fin n)) :
    (univPQTree n).Satisfies σ := by
  rw [PQTree.satisfies_iff, univPQTree_represents_iff, univPQTree_leaves]
  refine (List.perm_ext_iff_of_nodup (nodup_restrictOrderToList σ Finset.univ)
    (List.nodup_finRange n)).mpr fun x ↦ ?_
  simp only [mem_restrictOrderToList, Finset.mem_univ, List.mem_finRange]

/-- Every non-null subtree of a `PQTree` has at least one leaf. -/
theorem PQTree.length_leavesList_pos_of_isNonNullSubtree {α : Type*} (T : PQTree α)
    (h : T.IsNonNullSubtree) : 0 < T.leavesList.length := by
  match T with
  | .null => exact False.elim (not_isNonNullSubtree_null h)
  | .empty => exact False.elim (not_isNonNullSubtree_empty h)
  | .leaf x => simp
  | .pNode [] =>
    rw [isNonNullSubtree_pNode] at h
    exact False.elim (h.1 rfl)
  | .pNode (c :: cs') =>
    rw [isNonNullSubtree_pNode] at h
    rw [leavesList_pNode, List.flatMap_cons, List.length_append]
    have hc := length_leavesList_pos_of_isNonNullSubtree c (h.2 c List.mem_cons_self)
    omega
  | .qNode [] =>
    rw [isNonNullSubtree_qNode] at h
    exact False.elim (h.1 rfl)
  | .qNode (c :: cs') =>
    rw [isNonNullSubtree_qNode] at h
    rw [leavesList_qNode, List.flatMap_cons, List.length_append]
    have hc := length_leavesList_pos_of_isNonNullSubtree c (h.2 c List.mem_cons_self)
    omega
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem (List.mem_cons_self (a := c) (l := cs'))
    first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
          | (simp only [PQTree.qNode.sizeOf_spec]; omega)

/-- Reindex the leaves of a `PQTree α` to `Fin T.leavesList.length` via `T.leavesList.idxOf`. -/
def reindexPQTree {α : Type*} [DecidableEq α] (T : PQTree α) :
    PQTree (Fin T.leavesList.length) :=
  if h0 : 0 < T.leavesList.length then
    T.map fun x ↦
      if hx : x ∈ T.leavesList then
        ⟨T.leavesList.idxOf x, List.idxOf_lt_length_of_mem hx⟩
      else ⟨0, h0⟩
  else
    match T with
    | .null => .null
    | _ => .empty

/-- `reindexPQTree T = .null` iff `T = .null`. -/
theorem reindexPQTree_eq_null_iff {α : Type*} [DecidableEq α] (T : PQTree α) :
    reindexPQTree T = .null ↔ T = .null := by
  unfold reindexPQTree
  split_ifs with h0
  · cases T with
    | null => simp at h0
    | empty => simp at h0
    | leaf x => simp
    | pNode cs => rw [PQTree.map_pNode]; simp
    | qNode cs => rw [PQTree.map_qNode]; simp
  · cases T <;> simp

/-- `reindexPQTree T` has at most `T.nodeCount` nodes. -/
theorem reindexPQTree_nodeCount_le {α : Type*} [DecidableEq α] (T : PQTree α) :
    (reindexPQTree T).nodeCount ≤ T.nodeCount := by
  unfold reindexPQTree
  split_ifs with h0
  · rw [PQTree.nodeCount_map]
  · cases T with
    | null => simp
    | empty => simp
    | leaf x => simp at h0
    | pNode cs => rw [PQTree.nodeCount_empty, PQTree.nodeCount_pNode]; omega
    | qNode cs => rw [PQTree.nodeCount_empty, PQTree.nodeCount_qNode]; omega

/-- For any non-null well-formed `PQTree T`, `(reindexPQTree T).leavesList = List.finRange _`. -/
theorem reindexPQTree_leavesList {α : Type*} [DecidableEq α] (T : PQTree α)
    (hwf : T.WellFormed) (hnn : T ≠ .null) :
    (reindexPQTree T).leavesList = List.finRange T.leavesList.length := by
  rw [PQTree.wellFormed_iff] at hwf
  rcases hwf.2 with rfl | rfl | hsub
  · exact False.elim (hnn rfl)
  · simp [reindexPQTree]
  · have hpos : 0 < T.leavesList.length := PQTree.length_leavesList_pos_of_isNonNullSubtree T hsub
    unfold reindexPQTree
    simp only [hpos, ↓reduceDIte, PQTree.leavesList_map]
    refine List.ext_getElem (by simp) fun p hp1 hp2 ↦ ?_
    simp only [List.getElem_map, List.getElem_finRange]
    have hmem : T.leavesList[p]'(by simpa using hp1) ∈ T.leavesList := List.getElem_mem _
    simp only [hmem, ↓reduceDIte]
    exact Fin.ext (idxOf_getElem_of_nodup hwf.1 p (by simpa using hp1))

/-- `reindexPQTree T` is well-formed whenever `T` is well-formed. -/
theorem reindexPQTree_wellFormed {α : Type*} [DecidableEq α] (T : PQTree α)
    (hwf : T.WellFormed) : (reindexPQTree T).WellFormed := by
  by_cases hnn : T = .null
  · subst hnn
    rw [PQTree.wellFormed_iff]
    simp [reindexPQTree]
  · rw [PQTree.wellFormed_iff] at hwf ⊢
    refine ⟨by rw [reindexPQTree_leavesList T ((PQTree.wellFormed_iff T).mpr hwf) hnn]
               exact List.nodup_finRange _, ?_⟩
    rcases hwf.2 with rfl | rfl | hsub
    · exact False.elim (hnn rfl)
    · exact Or.inr (Or.inl (by simp [reindexPQTree]))
    · have hpos := PQTree.length_leavesList_pos_of_isNonNullSubtree T hsub
      unfold reindexPQTree
      simp only [hpos, ↓reduceDIte]
      exact Or.inr (Or.inr (PQTree.isNonNullSubtree_map _ T hsub))

/-- Representation equivalence for `reindexPQTree T` on any well-formed `T`. -/
theorem reindexPQTree_represents_iff {α : Type*} [DecidableEq α] (T : PQTree α)
    (hwf : T.WellFormed) (l : List (Fin T.leavesList.length)) :
    (reindexPQTree T).Represents l ↔
      T.Represents (l.map fun p ↦ T.leavesList[p.val]'p.isLt) := by
  rw [PQTree.wellFormed_iff] at hwf
  rcases hwf.2 with rfl | rfl | hsub
  · constructor
    · intro h
      have hn : reindexPQTree (PQTree.null : PQTree α) = .null := by simp [reindexPQTree]
      rw [hn] at h
      exact False.elim (PQTree.not_represents_null _ h)
    · intro h; exact False.elim (PQTree.not_represents_null _ h)
  · have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons a _ => exact Fin.elim0 (by simpa [PQTree.leavesList_empty] using a)
    subst hl
    have he : reindexPQTree (PQTree.empty : PQTree α) = .empty := by simp [reindexPQTree]
    rw [he, List.map_nil]
    exact ⟨fun _ ↦ .empty, fun _ ↦ .empty⟩
  · have hpos := PQTree.length_leavesList_pos_of_isNonNullSubtree T hsub
    let enc : α → Fin T.leavesList.length := fun x ↦
      if hx : x ∈ T.leavesList then ⟨T.leavesList.idxOf x, List.idxOf_lt_length_of_mem hx⟩
      else ⟨0, hpos⟩
    let dec : Fin T.leavesList.length → α := fun p ↦ T.leavesList[p.val]'p.isLt
    have hdef : reindexPQTree T = T.map enc := by
      unfold reindexPQTree
      simp only [hpos, ↓reduceDIte, enc]
    rw [hdef]
    constructor
    · intro h
      have h1 := PQTree.Represents.map dec h
      rw [PQTree.map_map] at h1
      have hid : T.map (dec ∘ enc) = T := PQTree.map_id_of_eq _ T fun x hx ↦ by
        dsimp only [Function.comp_apply, dec, enc]
        simp only [hx, ↓reduceDIte]
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
      rwa [hid] at h1
    · intro h
      have h1 := PQTree.Represents.map enc h
      rw [List.map_map] at h1
      have hl : l.map (enc ∘ dec) = l := by
        trans (l.map id)
        · refine List.map_congr_left fun p _ ↦ ?_
          dsimp only [Function.comp_apply, enc, dec, id]
          have hmem : T.leavesList[p.val]'p.isLt ∈ T.leavesList := List.getElem_mem p.isLt
          simp only [hmem, ↓reduceDIte]
          exact Fin.ext (idxOf_getElem_of_nodup hwf.1 p.val p.isLt)
        · exact List.map_id l
      rwa [hl] at h1

/-! ### Construction of `seqPQToSimPQ` (`thm:pqrob2simpq` Part 1, `main.tex:486-497`) -/

/-- Common leaves `L(T_j) ∩ L(T_{j+1})` listed in the order of `(I.trees j).leavesList`. -/
def commonLeaves (I : SeqPQFin) (j : Fin (I.numTrees - 1)) : List (Fin I.nX) :=
  (I.trees ⟨j.val, by omega⟩).leavesList.filter fun x ↦
    decide (x ∈ (I.trees ⟨j.val + 1, by omega⟩).leavesList)

/-- Membership in `commonLeaves I j`. -/
theorem mem_commonLeaves_iff (I : SeqPQFin) (j : Fin (I.numTrees - 1)) (x : Fin I.nX) :
    x ∈ commonLeaves I j ↔
      x ∈ (I.trees ⟨j.val, by omega⟩).leavesList ∧
      x ∈ (I.trees ⟨j.val + 1, by omega⟩).leavesList := by
  simp only [commonLeaves, List.mem_filter, decide_eq_true_eq]

/-- `commonLeaves I j` has no duplicates. -/
theorem nodup_commonLeaves (I : SeqPQFin) (j : Fin (I.numTrees - 1)) :
    (commonLeaves I j).Nodup :=
  ((PQTree.wellFormed_iff _).mp (I.trees_wf ⟨j.val, by omega⟩)).1.filter _

/-- Length bound for `commonLeaves I j`. -/
theorem length_commonLeaves_le (I : SeqPQFin) (j : Fin (I.numTrees - 1)) :
    (commonLeaves I j).length ≤ (I.trees ⟨j.val, by omega⟩).leavesList.length :=
  List.length_filter_le _ _

/-- Number of nodes in `seqPQToSimPQVal I`: `0` if `I.numTrees = 0`, else `2 * I.numTrees - 1`. -/
@[expose] def simPQNumNodes (I : SeqPQFin) : ℕ :=
  if I.numTrees = 0 then 0 else 2 * I.numTrees - 1

/-- Formula for `simPQNumNodes`. -/
theorem simPQNumNodes_eq (I : SeqPQFin) :
    simPQNumNodes I = if I.numTrees = 0 then 0 else 2 * I.numTrees - 1 := rfl

/-- Leaf count at node `u` of `seqPQToSimPQVal I`. -/
@[expose] def simPQLeafBound (I : SeqPQFin) (u : Fin (simPQNumNodes I)) : ℕ :=
  if hu : u.val < I.numTrees then
    (I.trees ⟨u.val, hu⟩).leavesList.length
  else
    (commonLeaves I ⟨u.val - I.numTrees, by
      have hlt : u.val < simPQNumNodes I := u.isLt
      unfold simPQNumNodes at hlt
      split_ifs at hlt <;> omega⟩).length

/-- PQ-tree at node `u` of `seqPQToSimPQVal I`: reindexed `I.trees u` for sinks `u < k`, and
universal P-node `univPQTree` over `commonLeaves` for sources `u ≥ k`. -/
def simPQTree (I : SeqPQFin) (u : Fin (simPQNumNodes I)) :
    PQTree (Fin (simPQLeafBound I u)) :=
  if hu : u.val < I.numTrees then
    cast (by unfold simPQLeafBound; simp only [hu, ↓reduceDIte])
      (reindexPQTree (I.trees ⟨u.val, hu⟩))
  else
    cast (by unfold simPQLeafBound; simp only [hu, ↓reduceDIte])
      (univPQTree (commonLeaves I ⟨u.val - I.numTrees, by
        have hlt : u.val < simPQNumNodes I := u.isLt
        unfold simPQNumNodes at hlt
        split_ifs at hlt <;> omega⟩).length)

/-- Helper: cast along `n = m` preserves `PQTree.WellFormed`, `ne_null`, `nodeCount`, and
`leaves = univ`. -/
private theorem pqTree_cast_props {n m : ℕ} (h : n = m) (T : PQTree (Fin n)) :
    let T' : PQTree (Fin m) := cast (by rw [h]) T
    (T'.WellFormed ↔ T.WellFormed) ∧
    (T' = .null ↔ T = .null) ∧
    (T'.nodeCount = T.nodeCount) ∧
    (T'.leaves = Finset.univ ↔ T.leaves = Finset.univ) := by
  subst h
  exact ⟨Iff.rfl, Iff.rfl, rfl, Iff.rfl⟩

/-- Directed arc from source `S_j` (node `k + j`) to left sink `T_j` (node `j`). -/
def simPQArcLeft (I : SeqPQFin) (hpos : I.numTrees ≠ 0) (j : Fin (I.numTrees - 1)) :
    SimPQArc (simPQNumNodes I) (simPQLeafBound I) where
  src := ⟨I.numTrees + j.val, by unfold simPQNumNodes; simp only [hpos, ↓reduceIte]; omega⟩
  tgt := ⟨j.val, by unfold simPQNumNodes; simp only [hpos, ↓reduceIte]; omega⟩
  leafMap := fun p ↦
    have hp : p.val < (commonLeaves I j).length := by
      have h1 := p.isLt
      unfold simPQLeafBound at h1
      simp only [show ¬ (I.numTrees + j.val < I.numTrees) by omega, ↓reduceDIte] at h1
      have hsub : (⟨I.numTrees + j.val - I.numTrees, by omega⟩ : Fin (I.numTrees - 1)) = j :=
        Fin.ext (by dsimp; omega)
      simpa only [hsub] using h1
    have hmem : (commonLeaves I j)[p.val]'hp ∈ (I.trees ⟨j.val, by omega⟩).leavesList :=
      ((mem_commonLeaves_iff I j _).mp (List.getElem_mem hp)).1
    ⟨(I.trees ⟨j.val, by omega⟩).leavesList.idxOf ((commonLeaves I j)[p.val]'hp), by
      unfold simPQLeafBound
      simp only [show j.val < I.numTrees by omega, ↓reduceDIte]
      exact List.idxOf_lt_length_of_mem hmem⟩
  leafMap_inj := fun p₁ p₂ hEq ↦ by
    have hv := congrArg Fin.val hEq
    dsimp only at hv
    have hp1 : p₁.val < (commonLeaves I j).length := by
      have h1 := p₁.isLt; unfold simPQLeafBound at h1
      simp only [show ¬ (I.numTrees + j.val < I.numTrees) by omega, ↓reduceDIte] at h1
      have hsub : (⟨I.numTrees + j.val - I.numTrees, by omega⟩ : Fin (I.numTrees - 1)) = j :=
        Fin.ext (by dsimp; omega)
      simpa only [hsub] using h1
    have hp2 : p₂.val < (commonLeaves I j).length := by
      have h2 := p₂.isLt; unfold simPQLeafBound at h2
      simp only [show ¬ (I.numTrees + j.val < I.numTrees) by omega, ↓reduceDIte] at h2
      have hsub : (⟨I.numTrees + j.val - I.numTrees, by omega⟩ : Fin (I.numTrees - 1)) = j :=
        Fin.ext (by dsimp; omega)
      simpa only [hsub] using h2
    have hmem1 := ((mem_commonLeaves_iff I j _).mp (List.getElem_mem hp1)).1
    have hmem2 := ((mem_commonLeaves_iff I j _).mp (List.getElem_mem hp2)).1
    have hlt1 := List.idxOf_lt_length_of_mem hmem1
    have hlt2 := List.idxOf_lt_length_of_mem hmem2
    have helem : (commonLeaves I j)[p₁.val]'hp1 = (commonLeaves I j)[p₂.val]'hp2 := by
      rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]
      simp only [hv]
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_commonLeaves I j)).mp helem)

/-- Directed arc from source `S_j` (node `k + j`) to right sink `T_{j+1}` (node `j + 1`). -/
def simPQArcRight (I : SeqPQFin) (hpos : I.numTrees ≠ 0) (j : Fin (I.numTrees - 1)) :
    SimPQArc (simPQNumNodes I) (simPQLeafBound I) where
  src := ⟨I.numTrees + j.val, by unfold simPQNumNodes; simp only [hpos, ↓reduceIte]; omega⟩
  tgt := ⟨j.val + 1, by unfold simPQNumNodes; simp only [hpos, ↓reduceIte]; omega⟩
  leafMap := fun p ↦
    have hp : p.val < (commonLeaves I j).length := by
      have h1 := p.isLt
      unfold simPQLeafBound at h1
      simp only [show ¬ (I.numTrees + j.val < I.numTrees) by omega, ↓reduceDIte] at h1
      have hsub : (⟨I.numTrees + j.val - I.numTrees, by omega⟩ : Fin (I.numTrees - 1)) = j :=
        Fin.ext (by dsimp; omega)
      simpa only [hsub] using h1
    have hmem : (commonLeaves I j)[p.val]'hp ∈ (I.trees ⟨j.val + 1, by omega⟩).leavesList :=
      ((mem_commonLeaves_iff I j _).mp (List.getElem_mem hp)).2
    ⟨(I.trees ⟨j.val + 1, by omega⟩).leavesList.idxOf ((commonLeaves I j)[p.val]'hp), by
      unfold simPQLeafBound
      simp only [show j.val + 1 < I.numTrees by omega, ↓reduceDIte]
      exact List.idxOf_lt_length_of_mem hmem⟩
  leafMap_inj := fun p₁ p₂ hEq ↦ by
    have hv := congrArg Fin.val hEq
    dsimp only at hv
    have hp1 : p₁.val < (commonLeaves I j).length := by
      have h1 := p₁.isLt; unfold simPQLeafBound at h1
      simp only [show ¬ (I.numTrees + j.val < I.numTrees) by omega, ↓reduceDIte] at h1
      have hsub : (⟨I.numTrees + j.val - I.numTrees, by omega⟩ : Fin (I.numTrees - 1)) = j :=
        Fin.ext (by dsimp; omega)
      simpa only [hsub] using h1
    have hp2 : p₂.val < (commonLeaves I j).length := by
      have h2 := p₂.isLt; unfold simPQLeafBound at h2
      simp only [show ¬ (I.numTrees + j.val < I.numTrees) by omega, ↓reduceDIte] at h2
      have hsub : (⟨I.numTrees + j.val - I.numTrees, by omega⟩ : Fin (I.numTrees - 1)) = j :=
        Fin.ext (by dsimp; omega)
      simpa only [hsub] using h2
    have hmem1 := ((mem_commonLeaves_iff I j _).mp (List.getElem_mem hp1)).2
    have hmem2 := ((mem_commonLeaves_iff I j _).mp (List.getElem_mem hp2)).2
    have hlt1 := List.idxOf_lt_length_of_mem hmem1
    have hlt2 := List.idxOf_lt_length_of_mem hmem2
    have helem : (commonLeaves I j)[p₁.val]'hp1 = (commonLeaves I j)[p₂.val]'hp2 := by
      rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]
      simp only [hv]
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_commonLeaves I j)).mp helem)

/-- All directed arcs of `seqPQToSimPQVal I`. -/
def simPQArcs (I : SeqPQFin) : List (SimPQArc (simPQNumNodes I) (simPQLeafBound I)) :=
  if hpos : I.numTrees = 0 then []
  else (List.finRange (I.numTrees - 1)).flatMap fun j ↦
    [simPQArcLeft I hpos j, simPQArcRight I hpos j]

/-- Unfolding equation for `simPQArcs`. -/
theorem simPQArcs_eq (I : SeqPQFin) :
    simPQArcs I =
      if hpos : I.numTrees = 0 then []
      else (List.finRange (I.numTrees - 1)).flatMap fun j ↦
        [simPQArcLeft I hpos j, simPQArcRight I hpos j] := by rfl

/-- Endpoints of `simPQArcLeft`. -/
theorem simPQArcLeft_src_tgt (I : SeqPQFin) (hpos : I.numTrees ≠ 0) (j : Fin (I.numTrees - 1)) :
    (simPQArcLeft I hpos j).src.val = I.numTrees + j.val ∧
    (simPQArcLeft I hpos j).tgt.val = j.val := by
  exact ⟨rfl, rfl⟩

/-- Endpoints of `simPQArcRight`. -/
theorem simPQArcRight_src_tgt (I : SeqPQFin) (hpos : I.numTrees ≠ 0) (j : Fin (I.numTrees - 1)) :
    (simPQArcRight I hpos j).src.val = I.numTrees + j.val ∧
    (simPQArcRight I hpos j).tgt.val = j.val + 1 := by
  exact ⟨rfl, rfl⟩

/-- Every arc in `simPQArcs I` goes from a source (`≥ I.numTrees`) to a sink (`< I.numTrees`). -/
theorem simPQArcs_bipartite (I : SeqPQFin)
    {a : SimPQArc (simPQNumNodes I) (simPQLeafBound I)} (ha : a ∈ simPQArcs I) :
    I.numTrees ≤ a.src.val ∧ a.tgt.val < I.numTrees := by
  unfold simPQArcs at ha
  split_ifs at ha with hpos
  · simp at ha
  · rw [List.mem_flatMap] at ha
    obtain ⟨j, _, hj⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · simp only [simPQArcLeft]; omega
    · simp only [simPQArcRight]; omega

/-- Concrete `SimPQInstance` output of `seqPQToSimPQ` (`thm:pqrob2simpq`, `main.tex:491-497`). -/
@[expose] def seqPQToSimPQVal (I : SeqPQFin) : SimPQInstance where
  numNodes := simPQNumNodes I
  leafBound := simPQLeafBound I
  tree := simPQTree I
  tree_wf := fun u ↦ by
    unfold simPQTree
    split_ifs with hu
    · have hlb : (I.trees ⟨u.val, hu⟩).leavesList.length = simPQLeafBound I u := by
        unfold simPQLeafBound; simp only [hu, ↓reduceDIte]
      exact ((pqTree_cast_props hlb (reindexPQTree (I.trees ⟨u.val, hu⟩))).1).mpr
        (reindexPQTree_wellFormed _ (I.trees_wf ⟨u.val, hu⟩))
    · have hlb : (commonLeaves I ⟨u.val - I.numTrees, by
          have hlt := u.isLt; unfold simPQNumNodes at hlt; split_ifs at hlt <;> omega⟩).length =
          simPQLeafBound I u := by
        unfold simPQLeafBound; simp only [hu, ↓reduceDIte]
      exact ((pqTree_cast_props hlb (univPQTree _)).1).mpr (univPQTree_wellFormed _)
  tree_leaves := fun u hnn ↦ by
    unfold simPQTree at hnn ⊢
    split_ifs at hnn ⊢ with hu
    · have hlb : (I.trees ⟨u.val, hu⟩).leavesList.length = simPQLeafBound I u := by
        unfold simPQLeafBound; simp only [hu, ↓reduceDIte]
      have hnn' : reindexPQTree (I.trees ⟨u.val, hu⟩) ≠ .null :=
        fun h ↦ hnn (((pqTree_cast_props hlb _).2.1).mpr h)
      have hnnT : I.trees ⟨u.val, hu⟩ ≠ .null :=
        fun h ↦ hnn' ((reindexPQTree_eq_null_iff _).mpr h)
      refine ((pqTree_cast_props hlb _).2.2.2).mpr ?_
      ext p
      rw [PQTree.mem_leaves, reindexPQTree_leavesList _ (I.trees_wf _) hnnT]
      simp [List.mem_finRange]
    · have hlb : (commonLeaves I ⟨u.val - I.numTrees, by
          have hlt := u.isLt; unfold simPQNumNodes at hlt; split_ifs at hlt <;> omega⟩).length =
          simPQLeafBound I u := by
        unfold simPQLeafBound; simp only [hu, ↓reduceDIte]
      exact ((pqTree_cast_props hlb _).2.2.2).mpr (univPQTree_leaves _)
  arcs := simPQArcs I
  acyclic := ⟨fun u hpath ↦ by
    cases hpath with
    | single h1 =>
      obtain ⟨a, ha, rfl, hEq⟩ := h1
      have hb := simPQArcs_bipartite I ha
      have : a.src.val = a.tgt.val := congrArg Fin.val hEq.symm
      omega
    | tail h1 h2 =>
      obtain ⟨a, ha, hsrc, _⟩ := h2
      have hb := simPQArcs_bipartite I ha
      cases h1 with
      | single h0 =>
        obtain ⟨b, hb0, _, hEq0⟩ := h0
        have hbb := simPQArcs_bipartite I hb0
        have : b.tgt.val = a.src.val := congrArg Fin.val (hEq0.trans hsrc.symm)
        omega
      | tail _ h0 =>
        obtain ⟨b, hb0, _, hEq0⟩ := h0
        have hbb := simPQArcs_bipartite I hb0
        have : b.tgt.val = a.src.val := congrArg Fin.val (hEq0.trans hsrc.symm)
        omega⟩

/-- Number of nodes of `seqPQToSimPQVal I`. -/
theorem seqPQToSimPQVal_numNodes (I : SeqPQFin) :
    (seqPQToSimPQVal I).numNodes = simPQNumNodes I := rfl

/-- Arcs of `seqPQToSimPQVal I`. -/
theorem seqPQToSimPQVal_arcs (I : SeqPQFin) :
    (seqPQToSimPQVal I).arcs = simPQArcs I := rfl

/-- Time-tracked linear-time reduction from Sequential PQ-Ordering to max-degree-2 Simultaneous
PQ-Ordering (`thm:pqrob2simpq`, `main.tex:486-497`). -/
def seqPQToSimPQ (I : SeqPQFin) : Cslib.Algorithms.Lean.TimeM ℕ SimPQInstance := do
  let _ ← stepTicks (12 * (I.size + 1))
  pure (seqPQToSimPQVal I)

/-- Return value of `seqPQToSimPQ`. -/
theorem seqPQToSimPQ_ret (I : SeqPQFin) : (seqPQToSimPQ I).ret = seqPQToSimPQVal I := by
  simp only [seqPQToSimPQ, Cslib.Algorithms.Lean.TimeM.ret_bind,
    Cslib.Algorithms.Lean.TimeM.ret_pure]

/-- Time bound for `seqPQToSimPQ`: at most `12 * (I.size + 1)`. -/
theorem seqPQToSimPQ_time_le (I : SeqPQFin) : (seqPQToSimPQ I).time ≤ 12 * (I.size + 1) := by
  simp only [seqPQToSimPQ, add_zero, le_refl, Cslib.Algorithms.Lean.TimeM.time_bind,
    Cslib.Algorithms.Lean.TimeM.time_pure, stepTicks_time]

/-- Every node of `seqPQToSimPQVal I` has total degree at most `2` (hence 2-fixed). -/
theorem seqPQToSimPQ_isMaxDegTwo (I : SeqPQFin) : (seqPQToSimPQVal I).IsMaxDegTwo := by
  rw [SimPQInstance.isMaxDegTwo_iff]
  intro u
  rw [SimPQInstance.nodeDegree_eq]
  dsimp only [seqPQToSimPQVal] at u ⊢
  unfold simPQArcs
  by_cases hpos : I.numTrees = 0
  · simp [hpos]
  · simp only [hpos, ↓reduceDIte]
    have hflt_flatMap : ∀ (p : SimPQArc (simPQNumNodes I) (simPQLeafBound I) → Bool),
        (((List.finRange (I.numTrees - 1)).flatMap fun j ↦
          [simPQArcLeft I hpos j, simPQArcRight I hpos j]).filter p).length =
        ((List.finRange (I.numTrees - 1)).map fun j ↦
          (if p (simPQArcLeft I hpos j) then 1 else 0) +
          (if p (simPQArcRight I hpos j) then 1 else 0)).sum := by
      intro p
      have hgen : ∀ l : List (Fin (I.numTrees - 1)),
          ((l.flatMap fun j ↦ [simPQArcLeft I hpos j, simPQArcRight I hpos j]).filter p).length =
          (l.map fun j ↦ (if p (simPQArcLeft I hpos j) then 1 else 0) +
            (if p (simPQArcRight I hpos j) then 1 else 0)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
            List.sum_cons, ih]
          simp only [List.filter_cons, List.filter_nil]
          split_ifs <;> simp
      exact hgen _
    rw [hflt_flatMap, hflt_flatMap]
    rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
    have hsum_le_one : ∀ (f : Fin (I.numTrees - 1) → Fin (simPQNumNodes I)),
        Function.Injective f →
        ∑ j : Fin (I.numTrees - 1), (if decide (f j = u) = true then 1 else 0) ≤ 1 := by
      intro f hf
      have hcard : (Finset.univ.filter fun j : Fin (I.numTrees - 1) ↦ f j = u).card ≤ 1 :=
        Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦
          hf ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)
      simpa [Finset.sum_boole] using hcard
    by_cases hu : u.val < I.numTrees
    · have hout : ∑ j : Fin (I.numTrees - 1),
          ((if decide ((simPQArcLeft I hpos j).src = u) = true then 1 else 0) +
           (if decide ((simPQArcRight I hpos j).src = u) = true then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne1 : (simPQArcLeft I hpos j).src ≠ u := fun h ↦ by
          have := congrArg Fin.val h; dsimp [simPQArcLeft] at this; omega
        have hne2 : (simPQArcRight I hpos j).src ≠ u := fun h ↦ by
          have := congrArg Fin.val h; dsimp [simPQArcRight] at this; omega
        simp [hne1, hne2]
      have hin1 := hsum_le_one (fun j ↦ (simPQArcLeft I hpos j).tgt) fun j₁ j₂ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [simPQArcLeft] at this; omega)
      have hin2 := hsum_le_one (fun j ↦ (simPQArcRight I hpos j).tgt) fun j₁ j₂ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [simPQArcRight] at this; omega)
      have hgoal : (∑ j : Fin (I.numTrees - 1),
          ((if decide ((simPQArcLeft I hpos j).src = u) = true then 1 else 0) +
           (if decide ((simPQArcRight I hpos j).src = u) = true then 1 else 0))) +
        (∑ j : Fin (I.numTrees - 1),
          ((if decide ((simPQArcLeft I hpos j).tgt = u) = true then 1 else 0) +
           (if decide ((simPQArcRight I hpos j).tgt = u) = true then 1 else 0))) ≤ 2 := by
        rw [hout, zero_add, Finset.sum_add_distrib]
        omega
      exact hgoal
    · have hin : ∑ j : Fin (I.numTrees - 1),
          ((if decide ((simPQArcLeft I hpos j).tgt = u) = true then 1 else 0) +
           (if decide ((simPQArcRight I hpos j).tgt = u) = true then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne1 : (simPQArcLeft I hpos j).tgt ≠ u := fun h ↦ by
          have := congrArg Fin.val h; dsimp [simPQArcLeft] at this; omega
        have hne2 : (simPQArcRight I hpos j).tgt ≠ u := fun h ↦ by
          have := congrArg Fin.val h; dsimp [simPQArcRight] at this; omega
        simp [hne1, hne2]
      have hout1 := hsum_le_one (fun j ↦ (simPQArcLeft I hpos j).src) fun j₁ j₂ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [simPQArcLeft] at this; omega)
      have hout2 := hsum_le_one (fun j ↦ (simPQArcRight I hpos j).src) fun j₁ j₂ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [simPQArcRight] at this; omega)
      have hgoal : (∑ j : Fin (I.numTrees - 1),
          ((if decide ((simPQArcLeft I hpos j).src = u) = true then 1 else 0) +
           (if decide ((simPQArcRight I hpos j).src = u) = true then 1 else 0))) +
        (∑ j : Fin (I.numTrees - 1),
          ((if decide ((simPQArcLeft I hpos j).tgt = u) = true then 1 else 0) +
           (if decide ((simPQArcRight I hpos j).tgt = u) = true then 1 else 0))) ≤ 2 := by
        rw [hin, add_zero, Finset.sum_add_distrib]
        omega
      exact hgoal

/-- Output size bound for `seqPQToSimPQVal I`: at most `12 * (I.size + 1)`. -/
theorem seqPQToSimPQ_size_le (I : SeqPQFin) : (seqPQToSimPQVal I).size ≤ 12 * (I.size + 1) := by
  have hsz : (seqPQToSimPQVal I).size =
      simPQNumNodes I + (simPQArcs I).length +
        ∑ u : Fin (simPQNumNodes I), (simPQTree I u).nodeCount +
        ((simPQArcs I).map fun a ↦ simPQLeafBound I a.src).sum := rfl
  rw [hsz]
  by_cases hpos : I.numTrees = 0
  · have hnn : simPQNumNodes I = 0 := by simp [simPQNumNodes, hpos]
    have harcs : simPQArcs I = [] := by simp [simPQArcs, hpos]
    have hsum0 : ∑ u : Fin (simPQNumNodes I), (simPQTree I u).nodeCount = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have := u.isLt; omega
    simp only [harcs, hnn, hsum0, List.length_nil, List.map_nil, List.sum_nil]
    omega
  · have hnn : simPQNumNodes I = 2 * I.numTrees - 1 := by simp [simPQNumNodes, hpos]
    have harcs_len : (simPQArcs I).length = 2 * (I.numTrees - 1) := by
      unfold simPQArcs
      simp only [hpos, ↓reduceDIte, List.length_flatMap]
      have hgen : ∀ l : List (Fin (I.numTrees - 1)),
          (l.map fun j ↦ ([simPQArcLeft I hpos j, simPQArcRight I hpos j]).length).sum =
          2 * l.length := by
        intro l
        induction l with
        | nil => simp
        | cons a as ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, ih]
          simp only [List.length_cons, List.length_nil]
          omega
      rw [hgen _, List.length_finRange]
    have harc_sum : ((simPQArcs I).map fun a ↦ simPQLeafBound I a.src).sum ≤
        2 * ∑ i : Fin I.numTrees, (I.trees i).nodeCount := by
      unfold simPQArcs
      simp only [hpos, ↓reduceDIte, List.map_flatMap]
      have hgen : ∀ l : List (Fin (I.numTrees - 1)),
          (l.flatMap fun j ↦ ([simPQArcLeft I hpos j, simPQArcRight I hpos j]).map
            fun a ↦ simPQLeafBound I a.src).sum =
          2 * (l.map fun j ↦ (commonLeaves I j).length).sum := by
        intro l
        induction l with
        | nil => simp
        | cons j js ih =>
          rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hlb : simPQLeafBound I (simPQArcLeft I hpos j).src = (commonLeaves I j).length := by
            unfold simPQLeafBound simPQArcLeft
            simp only [show ¬ (I.numTrees + j.val < I.numTrees) by omega, ↓reduceDIte]
            congr 2; exact Fin.ext (by dsimp; omega)
          have hlb2 : simPQLeafBound I (simPQArcRight I hpos j).src =
              (commonLeaves I j).length := by
            unfold simPQLeafBound simPQArcRight
            simp only [show ¬ (I.numTrees + j.val < I.numTrees) by omega, ↓reduceDIte]
            congr 2; exact Fin.ext (by dsimp; omega)
          rw [hlb, hlb2]; omega
      rw [hgen, ← Fin.sum_univ_def]
      have hle : ∑ j : Fin (I.numTrees - 1), (commonLeaves I j).length ≤
          ∑ i : Fin I.numTrees, (I.trees i).nodeCount := by
        calc ∑ j : Fin (I.numTrees - 1), (commonLeaves I j).length
            ≤ ∑ j : Fin (I.numTrees - 1), (I.trees ⟨j.val, by omega⟩).nodeCount :=
              Finset.sum_le_sum fun j _ ↦
                le_trans (length_commonLeaves_le I j) (PQTree.length_leavesList_le_nodeCount _)
          _ ≤ ∑ i : Fin I.numTrees, (I.trees i).nodeCount := by
              let emb : Fin (I.numTrees - 1) → Fin I.numTrees := fun j ↦ ⟨j.val, by omega⟩
              have hemb : Function.Injective emb := fun a b h ↦
                Fin.ext (by have := congrArg Fin.val h; simpa [emb] using this)
              rw [← Finset.sum_image (f := fun i : Fin I.numTrees ↦ (I.trees i).nodeCount)
                (g := emb) (fun a _ b _ h ↦ hemb h)]
              exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    have htree_sum : ∑ u : Fin (simPQNumNodes I), (simPQTree I u).nodeCount ≤
        2 * (∑ i : Fin I.numTrees, (I.trees i).nodeCount) + I.numTrees := by
      let sinks := Finset.univ.filter fun u : Fin (simPQNumNodes I) ↦ u.val < I.numTrees
      let srcs := Finset.univ.filter fun u : Fin (simPQNumNodes I) ↦ ¬ (u.val < I.numTrees)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin (simPQNumNodes I) ↦
          u.val < I.numTrees)]
      have hsinks : ∑ u ∈ sinks, (simPQTree I u).nodeCount ≤
          ∑ i : Fin I.numTrees, (I.trees i).nodeCount := by
        let g : Fin (simPQNumNodes I) → Fin I.numTrees := fun u ↦
          if hu : u.val < I.numTrees then ⟨u.val, hu⟩ else ⟨0, by omega⟩
        have hle1 : ∑ u ∈ sinks, (simPQTree I u).nodeCount ≤
            ∑ u ∈ sinks, (I.trees (g u)).nodeCount := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hu' : u.val < I.numTrees := (Finset.mem_filter.mp hu).2
          have hlb : (I.trees ⟨u.val, hu'⟩).leavesList.length = simPQLeafBound I u := by
            unfold simPQLeafBound; simp only [hu', ↓reduceDIte]
          unfold simPQTree
          simp only [hu', ↓reduceDIte, g]
          rw [(pqTree_cast_props hlb _).2.2.1]
          exact reindexPQTree_nodeCount_le _
        have hinj : Set.InjOn g sinks := fun u₁ hu₁ u₂ hu₂ hEq ↦ by
          have h1 := (Finset.mem_filter.mp hu₁).2
          have h2 := (Finset.mem_filter.mp hu₂).2
          dsimp only [g] at hEq
          simp only [h1, h2, ↓reduceDIte] at hEq
          exact Fin.ext (by have := congrArg Fin.val hEq; simpa using this)
        calc ∑ u ∈ sinks, (simPQTree I u).nodeCount
            ≤ ∑ u ∈ sinks, (I.trees (g u)).nodeCount := hle1
          _ = ∑ i ∈ sinks.image g, (I.trees i).nodeCount :=
              (Finset.sum_image (f := fun i : Fin I.numTrees ↦ (I.trees i).nodeCount) hinj).symm
          _ ≤ ∑ i : Fin I.numTrees, (I.trees i).nodeCount :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hsrcs : ∑ u ∈ srcs, (simPQTree I u).nodeCount ≤
          (∑ i : Fin I.numTrees, (I.trees i).nodeCount) + I.numTrees := by
        let g : Fin (simPQNumNodes I) → Fin I.numTrees := fun u ↦
          if hu : u.val < I.numTrees then ⟨0, by omega⟩ else ⟨u.val - I.numTrees, by
            have := u.isLt; omega⟩
        have hle1 : ∑ u ∈ srcs, (simPQTree I u).nodeCount ≤
            ∑ u ∈ srcs, ((I.trees (g u)).nodeCount + 1) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hu' : ¬ u.val < I.numTrees := (Finset.mem_filter.mp hu).2
          have hlb : (commonLeaves I ⟨u.val - I.numTrees, by
              have := u.isLt; omega⟩).length = simPQLeafBound I u := by
            unfold simPQLeafBound; simp only [hu', ↓reduceDIte]
          unfold simPQTree
          simp only [hu', ↓reduceDIte, g]
          rw [(pqTree_cast_props hlb _).2.2.1]
          have h1 := univPQTree_nodeCount_le (commonLeaves I ⟨u.val - I.numTrees, by
            have := u.isLt; omega⟩).length
          have h2 := length_commonLeaves_le I ⟨u.val - I.numTrees, by have := u.isLt; omega⟩
          have h3 := PQTree.length_leavesList_le_nodeCount (I.trees ⟨u.val - I.numTrees, by
            have := u.isLt; omega⟩)
          have hidx : (⟨(⟨u.val - I.numTrees, by have := u.isLt; omega⟩ :
              Fin (I.numTrees - 1)).val, by have := u.isLt; omega⟩ : Fin I.numTrees) =
              ⟨u.val - I.numTrees, by have := u.isLt; omega⟩ := rfl
          rw [hidx] at h2
          omega
        have hinj : Set.InjOn g srcs := fun u₁ hu₁ u₂ hu₂ hEq ↦ by
          have h1 := (Finset.mem_filter.mp hu₁).2
          have h2 := (Finset.mem_filter.mp hu₂).2
          dsimp only [g] at hEq
          simp only [h1, h2, ↓reduceDIte] at hEq
          have hv := congrArg Fin.val hEq
          dsimp only at hv
          exact Fin.ext (by omega)
        calc ∑ u ∈ srcs, (simPQTree I u).nodeCount
            ≤ ∑ u ∈ srcs, ((I.trees (g u)).nodeCount + 1) := hle1
          _ = (∑ u ∈ srcs, (I.trees (g u)).nodeCount) + srcs.card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ = (∑ i ∈ srcs.image g, (I.trees i).nodeCount) + srcs.card := by
              rw [Finset.sum_image (f := fun i : Fin I.numTrees ↦ (I.trees i).nodeCount) hinj]
          _ ≤ (∑ i : Fin I.numTrees, (I.trees i).nodeCount) + I.numTrees := by
              have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin I.numTrees ↦
                (I.trees i).nodeCount) (Finset.subset_univ (srcs.image g))
              have hcard : srcs.card ≤ I.numTrees := by
                have h1 : srcs.card = (srcs.image g).card := (Finset.card_image_of_injOn hinj).symm
                rw [h1]
                exact le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
              omega
      change (∑ u ∈ sinks, (simPQTree I u).nodeCount) +
          (∑ u ∈ srcs, (simPQTree I u).nodeCount) ≤ _
      omega
    rw [SeqPQFin.size_eq]
    omega

/-- Helper: transport `PQTree.Satisfies` across a `Fin n = Fin m` cast. -/
private theorem pqTree_satisfies_cast_iff {n m : ℕ} (h : n = m) (T : PQTree (Fin n))
    (σ : LinearOrder (Fin m)) :
    (cast (by rw [h]) T : PQTree (Fin m)).Satisfies σ ↔
      T.Satisfies (cast (by rw [h]) σ) := by
  subst h
  rfl

/-- Equivalence of `seqPQToSimPQVal I` and `I` (`thm:pqrob2simpq`, `main.tex:491-497`). -/
theorem seqPQToSimPQ_isYes_iff (I : SeqPQFin) : (seqPQToSimPQVal I).IsYes ↔ I.IsYes := by
  rw [SeqPQFin.isYes_iff]
  let J : SeqPQInstance (Fin I.nX) := I.toInstance
  change (seqPQToSimPQVal I).IsYes ↔ J.IsYes
  rw [SimPQInstance.isYes_iff, lem_pqprob_characterization J]
  dsimp only [seqPQToSimPQVal]
  change _ ↔ ∃ σ : (i : Fin I.numTrees) → LinearOrder {x : Fin I.nX // x ∈ (I.trees i).leaves},
    (∀ i, (I.trees i).Represents ((linearOrderToList (σ i)).map Subtype.val)) ∧
    ∀ (i : Fin I.numTrees) (hi : i.val + 1 < I.numTrees) (x y : Fin I.nX)
      (hx1 : x ∈ (I.trees i).leaves) (hx2 : x ∈ (I.trees ⟨i.val + 1, hi⟩).leaves)
      (hy1 : y ∈ (I.trees i).leaves) (hy2 : y ∈ (I.trees ⟨i.val + 1, hi⟩).leaves),
      (σ i).le ⟨x, hx1⟩ ⟨y, hy1⟩ ↔ (σ ⟨i.val + 1, hi⟩).le ⟨x, hx2⟩ ⟨y, hy2⟩
  by_cases hpos : I.numTrees = 0
  · constructor
    · intro _
      exact ⟨fun i ↦ Fin.elim0 (hpos ▸ i), fun i ↦ Fin.elim0 (hpos ▸ i),
        fun i ↦ Fin.elim0 (hpos ▸ i)⟩
    · intro _
      refine ⟨fun u ↦ Fin.elim0 (by have := u.isLt; simp [simPQNumNodes, hpos] at this), ?_, ?_⟩
      · intro u; exact Fin.elim0 (by have := u.isLt; simp [simPQNumNodes, hpos] at this)
      · intro a ha
        have ha' : a ∈ simPQArcs I := ha
        unfold simPQArcs at ha'
        simp only [hpos, ↓reduceDIte, List.not_mem_nil] at ha'
  · have hnn : simPQNumNodes I = 2 * I.numTrees - 1 := by simp [simPQNumNodes, hpos]
    let sinkNode : Fin I.numTrees → Fin (simPQNumNodes I) :=
      fun i ↦ ⟨i.val, by omega⟩
    let srcNode : Fin (I.numTrees - 1) → Fin (simPQNumNodes I) :=
      fun j ↦ ⟨I.numTrees + j.val, by omega⟩
    have hlb_sink : ∀ i : Fin I.numTrees,
        simPQLeafBound I (sinkNode i) = (I.trees i).leavesList.length := fun i ↦ by
      unfold simPQLeafBound
      simp only [sinkNode, i.isLt, ↓reduceDIte]
    have hlb_src : ∀ j : Fin (I.numTrees - 1),
        simPQLeafBound I (srcNode j) = (commonLeaves I j).length := fun j ↦ by
      unfold simPQLeafBound
      simp only [srcNode, show ¬ (I.numTrees + j.val < I.numTrees) by omega, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    let idxToLeaf : (i : Fin I.numTrees) → Fin (simPQLeafBound I (sinkNode i)) →
        {x : Fin I.nX // x ∈ (I.trees i).leaves} := fun i p ↦
      ⟨(I.trees i).leavesList[p.val]'(by rw [← hlb_sink i]; exact p.isLt),
        (PQTree.mem_leaves _ _).mpr (List.getElem_mem _)⟩
    have hidxToLeaf_inj : ∀ i, Function.Injective (idxToLeaf i) := by
      intro i p₁ p₂ hEq
      have hv := congrArg Subtype.val hEq
      have hnd := ((PQTree.wellFormed_iff _).mp (I.trees_wf i)).1
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hv)
    let leafToIdx : (i : Fin I.numTrees) → {x : Fin I.nX // x ∈ (I.trees i).leaves} →
        Fin (simPQLeafBound I (sinkNode i)) := fun i x ↦
      ⟨(I.trees i).leavesList.idxOf x.1, by
        rw [hlb_sink i]
        exact List.idxOf_lt_length_of_mem ((PQTree.mem_leaves _ _).mp x.2)⟩
    have hidx_left : ∀ i x, idxToLeaf i (leafToIdx i x) = x := fun i x ↦ Subtype.ext (by
      dsimp only [idxToLeaf, leafToIdx]
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem ((PQTree.mem_leaves _ _).mp x.2)))
    have hidx_right : ∀ i p, leafToIdx i (idxToLeaf i p) = p := fun i p ↦ Fin.ext (by
      dsimp only [idxToLeaf, leafToIdx]
      exact idxOf_getElem_of_nodup ((PQTree.wellFormed_iff _).mp (I.trees_wf i)).1 p.val _)
    have hleafToIdx_inj : ∀ i, Function.Injective (leafToIdx i) := fun i x y h ↦ by
      have := congrArg (idxToLeaf i) h
      rwa [hidx_left, hidx_left] at this
    have hsink_sat : ∀ (i : Fin I.numTrees)
        (σi : LinearOrder (Fin (simPQLeafBound I (sinkNode i)))),
        (simPQTree I (sinkNode i)).Satisfies σi ↔
        (I.trees i).Represents ((linearOrderToList σi).map fun p ↦ (idxToLeaf i p).1) := by
      intro i σi
      have htree_eq : simPQTree I (sinkNode i) =
          cast (by rw [hlb_sink i]) (reindexPQTree (I.trees i)) := by
        unfold simPQTree
        simp only [sinkNode, i.isLt, ↓reduceDIte]
      rw [htree_eq, pqTree_satisfies_cast_iff (hlb_sink i).symm]
      have hgen : ∀ (m : ℕ) (hm : m = (I.trees i).leavesList.length) (τm : LinearOrder (Fin m)),
          (reindexPQTree (I.trees i)).Satisfies (cast (by rw [hm]) τm) ↔
          (I.trees i).Represents
            ((linearOrderToList τm).map fun p ↦ (I.trees i).leavesList[p.val]'(hm ▸ p.isLt)) := by
        rintro m rfl τm
        rw [PQTree.satisfies_iff, reindexPQTree_represents_iff _ (I.trees_wf i)]
        dsimp only [cast_eq]
        by_cases hnull : I.trees i = .null
        · have hno : ∀ r : List (Fin I.nX), ¬ (I.trees i).Represents r := fun r hr ↦
            PQTree.not_represents_null r (by rwa [hnull] at hr)
          exact ⟨fun h ↦ False.elim (hno _ h), fun h ↦ False.elim (hno _ h)⟩
        · have hrl : (reindexPQTree (I.trees i)).leaves = Finset.univ := by
            ext p
            rw [PQTree.mem_leaves, reindexPQTree_leavesList _ (I.trees_wf i) hnull]
            simp [List.mem_finRange]
          rw [hrl]
          have hfilt : restrictOrderToList τm Finset.univ = linearOrderToList τm :=
            eq_of_pairwise_lt_of_mem_iff τm (pairwise_lt_restrictOrderToList τm Finset.univ)
              (pairwise_lt_linearOrderToList τm) fun x ↦ by
                simp only [mem_restrictOrderToList, Finset.mem_univ, mem_linearOrderToList]
          rw [hfilt]
      exact hgen _ (hlb_sink i) σi
    constructor
    · -- `(seqPQToSimPQVal I).IsYes → I.IsYes`
      rintro ⟨σ, hsat, harcs⟩
      let τ : (i : Fin I.numTrees) → LinearOrder {x : Fin I.nX // x ∈ (I.trees i).leaves} :=
        fun i ↦ @linearOrderOfInj _ _ (σ (sinkNode i)) (leafToIdx i) (hleafToIdx_inj i)
      refine ⟨τ, ?_, ?_⟩
      · intro i
        have hlist_eq : (linearOrderToList (τ i)).map Subtype.val =
            (linearOrderToList (σ (sinkNode i))).map fun p ↦ (idxToLeaf i p).1 := by
          have hpw : ((linearOrderToList (σ (sinkNode i))).map
              (idxToLeaf i)).Pairwise (τ i).lt := by
            rw [List.pairwise_map]
            refine (pairwise_lt_linearOrderToList (σ (sinkNode i))).imp fun {p₁ p₂} hlt ↦ ?_
            rw [@linearOrderOfInj_lt_iff _ _ (σ (sinkNode i)) (leafToIdx i) (hleafToIdx_inj i),
              hidx_right, hidx_right]
            exact hlt
          have hcov : ∀ x, x ∈ (linearOrderToList (σ (sinkNode i))).map (idxToLeaf i) := fun x ↦
            List.mem_map.mpr ⟨leafToIdx i x, mem_linearOrderToList _ _, hidx_left i x⟩
          have heq := eq_of_pairwise_lt_of_mem_iff (τ i) (pairwise_lt_linearOrderToList (τ i)) hpw
            fun x ↦ ⟨fun _ ↦ hcov x, fun _ ↦ mem_linearOrderToList (τ i) x⟩
          have hm : ((linearOrderToList (σ (sinkNode i))).map (idxToLeaf i)).map Subtype.val =
              (linearOrderToList (σ (sinkNode i))).map fun p ↦ (idxToLeaf i p).1 := by
            rw [List.map_map]; rfl
          rw [← hm, ← heq]
        exact hlist_eq.symm ▸ (hsink_sat i (σ (sinkNode i))).mp (hsat (sinkNode i))
      · intro i hi x y hx1 hx2 hy1 hy2
        let j : Fin (I.numTrees - 1) := ⟨i.val, by omega⟩
        have hx_cm : x ∈ commonLeaves I j := (mem_commonLeaves_iff I j x).mpr
          ⟨(PQTree.mem_leaves _ _).mp hx1, (PQTree.mem_leaves _ _).mp hx2⟩
        have hy_cm : y ∈ commonLeaves I j := (mem_commonLeaves_iff I j y).mpr
          ⟨(PQTree.mem_leaves _ _).mp hy1, (PQTree.mem_leaves _ _).mp hy2⟩
        let px : Fin (simPQLeafBound I (srcNode j)) :=
          ⟨(commonLeaves I j).idxOf x, by rw [hlb_src j]; exact List.idxOf_lt_length_of_mem hx_cm⟩
        let py : Fin (simPQLeafBound I (srcNode j)) :=
          ⟨(commonLeaves I j).idxOf y, by rw [hlb_src j]; exact List.idxOf_lt_length_of_mem hy_cm⟩
        have haL : simPQArcLeft I hpos j ∈ simPQArcs I := by
          unfold simPQArcs; simp only [hpos, ↓reduceDIte, List.mem_flatMap]
          exact ⟨j, List.mem_finRange j, List.mem_cons_self⟩
        have haR : simPQArcRight I hpos j ∈ simPQArcs I := by
          unfold simPQArcs; simp only [hpos, ↓reduceDIte, List.mem_flatMap]
          exact ⟨j, List.mem_finRange j, List.mem_cons_of_mem _ List.mem_cons_self⟩
        have hL := harcs (simPQArcLeft I hpos j) haL px py
        have hR := harcs (simPQArcRight I hpos j) haR px py
        have hmapLx : (simPQArcLeft I hpos j).leafMap px = leafToIdx i ⟨x, hx1⟩ := Fin.ext (by
          dsimp only [simPQArcLeft, px, leafToIdx]
          rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hx_cm)])
        have hmapLy : (simPQArcLeft I hpos j).leafMap py = leafToIdx i ⟨y, hy1⟩ := Fin.ext (by
          dsimp only [simPQArcLeft, py, leafToIdx]
          rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hy_cm)])
        have hmapRx : (simPQArcRight I hpos j).leafMap px = leafToIdx ⟨i.val + 1, hi⟩ ⟨x, hx2⟩ :=
          Fin.ext (by
            dsimp only [simPQArcRight, px, leafToIdx]
            rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hx_cm)])
        have hmapRy : (simPQArcRight I hpos j).leafMap py = leafToIdx ⟨i.val + 1, hi⟩ ⟨y, hy2⟩ :=
          Fin.ext (by
            dsimp only [simPQArcRight, py, leafToIdx]
            rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hy_cm)])
        rw [hmapLx, hmapLy] at hL
        rw [hmapRx, hmapRy] at hR
        exact Iff.trans
          (@linearOrderOfInj_le_iff _ _ (σ (sinkNode i)) (leafToIdx i) (hleafToIdx_inj i)
            ⟨x, hx1⟩ ⟨y, hy1⟩)
          (Iff.trans (hL.symm.trans hR)
            (@linearOrderOfInj_le_iff _ _ (σ (sinkNode ⟨i.val + 1, hi⟩))
              (leafToIdx ⟨i.val + 1, hi⟩) (hleafToIdx_inj ⟨i.val + 1, hi⟩)
              ⟨x, hx2⟩ ⟨y, hy2⟩).symm)
    · -- `I.IsYes → (seqPQToSimPQVal I).IsYes`
      rintro ⟨τ, hrep, hadj⟩
      let srcToLeaf : (j : Fin (I.numTrees - 1)) → Fin (simPQLeafBound I (srcNode j)) →
          {x : Fin I.nX // x ∈ (I.trees ⟨j.val, by omega⟩).leaves} := fun j p ↦
        have hp : p.val < (commonLeaves I j).length := by rw [← hlb_src j]; exact p.isLt
        ⟨(commonLeaves I j)[p.val]'hp,
          (PQTree.mem_leaves _ _).mpr ((mem_commonLeaves_iff I j _).mp (List.getElem_mem hp)).1⟩
      have hsrcToLeaf_inj : ∀ j, Function.Injective (srcToLeaf j) := fun j p₁ p₂ hEq ↦ by
        have hv := congrArg Subtype.val hEq
        exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_commonLeaves I j)).mp hv)
      let σ : (u : Fin (simPQNumNodes I)) → LinearOrder (Fin (simPQLeafBound I u)) := fun u ↦
        if hu : u.val < I.numTrees then
          let i : Fin I.numTrees := ⟨u.val, hu⟩
          have hu_eq : u = sinkNode i := Fin.ext rfl
          hu_eq ▸ @linearOrderOfInj _ _ (τ i) (idxToLeaf i) (hidxToLeaf_inj i)
        else
          let j : Fin (I.numTrees - 1) := ⟨u.val - I.numTrees, by omega⟩
          have hu_eq : u = srcNode j := Fin.ext (by dsimp [srcNode, j]; omega)
          hu_eq ▸ @linearOrderOfInj _ _ (τ ⟨j.val, by omega⟩) (srcToLeaf j) (hsrcToLeaf_inj j)
      have hσ_sink : ∀ i : Fin I.numTrees,
          σ (sinkNode i) = @linearOrderOfInj _ _ (τ i) (idxToLeaf i) (hidxToLeaf_inj i) := by
        intro i
        dsimp only [σ]
        simp only [sinkNode, i.isLt, ↓reduceDIte]
      have hσ_src : ∀ j : Fin (I.numTrees - 1),
          σ (srcNode j) =
            @linearOrderOfInj _ _ (τ ⟨j.val, by omega⟩) (srcToLeaf j) (hsrcToLeaf_inj j) := by
        intro j
        dsimp only [σ]
        simp only [srcNode, show ¬ (I.numTrees + j.val < I.numTrees) by omega, ↓reduceDIte]
        have hgen : ∀ (k : Fin (I.numTrees - 1)) (hk : srcNode j = srcNode k) (hjk : k = j),
            hk ▸ @linearOrderOfInj _ _ (τ ⟨k.val, by omega⟩) (srcToLeaf k) (hsrcToLeaf_inj k) =
            @linearOrderOfInj _ _ (τ ⟨j.val, by omega⟩) (srcToLeaf j) (hsrcToLeaf_inj j) := by
          rintro k hk rfl; rfl
        exact hgen ⟨I.numTrees + j.val - I.numTrees, by omega⟩
          (Fin.ext (by dsimp [srcNode]; omega)) (Fin.ext (by dsimp; omega))
      refine ⟨σ, ?_, ?_⟩
      · intro u
        by_cases hu : u.val < I.numTrees
        · let i : Fin I.numTrees := ⟨u.val, hu⟩
          have hu_eq : u = sinkNode i := Fin.ext rfl
          have hgoal : (simPQTree I (sinkNode i)).Satisfies (σ (sinkNode i)) := by
            rw [hσ_sink i, hsink_sat i]
            set σi := @linearOrderOfInj _ _ (τ i) (idxToLeaf i) (hidxToLeaf_inj i)
            have hlist_eq : (linearOrderToList σi).map (fun p ↦ (idxToLeaf i p).1) =
                (linearOrderToList (τ i)).map Subtype.val := by
              have hpw : ((linearOrderToList σi).map (idxToLeaf i)).Pairwise (τ i).lt := by
                rw [List.pairwise_map]
                exact (pairwise_lt_linearOrderToList σi).imp fun hlt ↦
                  (@linearOrderOfInj_lt_iff _ _ (τ i) (idxToLeaf i) (hidxToLeaf_inj i) _ _).mp hlt
              have hcov : ∀ x, x ∈ (linearOrderToList σi).map (idxToLeaf i) := fun x ↦
                List.mem_map.mpr ⟨leafToIdx i x, mem_linearOrderToList σi _, hidx_left i x⟩
              have heq := eq_of_pairwise_lt_of_mem_iff (τ i) hpw
                (pairwise_lt_linearOrderToList (τ i))
                fun x ↦ ⟨fun _ ↦ mem_linearOrderToList (τ i) x, fun _ ↦ hcov x⟩
              have hm : ((linearOrderToList σi).map (idxToLeaf i)).map Subtype.val =
                  (linearOrderToList σi).map fun p ↦ (idxToLeaf i p).1 := by
                rw [List.map_map]; rfl
              rw [← hm, heq]
            rw [hlist_eq]
            exact hrep i
          exact hu_eq.symm ▸ hgoal
        · let j : Fin (I.numTrees - 1) := ⟨u.val - I.numTrees, by omega⟩
          have hu_eq : u = srcNode j := Fin.ext (by dsimp [srcNode, j]; omega)
          have htree_eq : simPQTree I (srcNode j) =
              cast (by rw [hlb_src j]) (univPQTree (commonLeaves I j).length) := by
            unfold simPQTree
            simp only [srcNode, show ¬ (I.numTrees + j.val < I.numTrees) by omega, ↓reduceDIte]
            have hgen : ∀ (k : Fin (I.numTrees - 1)) (hk : k = j)
                (heq : (commonLeaves I k).length = simPQLeafBound I (srcNode j)),
                (cast (by rw [heq]) (univPQTree (commonLeaves I k).length) :
                  PQTree (Fin (simPQLeafBound I (srcNode j)))) =
                cast (by rw [hlb_src j]) (univPQTree (commonLeaves I j).length) := by
              rintro k rfl heq; rfl
            exact hgen ⟨I.numTrees + j.val - I.numTrees, by omega⟩ (Fin.ext (by dsimp; omega))
              (by
                unfold simPQLeafBound
                simp only [srcNode, show ¬ (I.numTrees + j.val < I.numTrees) by omega, ↓reduceDIte])
          have hgoal : (simPQTree I (srcNode j)).Satisfies (σ (srcNode j)) := by
            rw [htree_eq, pqTree_satisfies_cast_iff (hlb_src j).symm]
            exact univPQTree_satisfies _ _
          exact hu_eq.symm ▸ hgoal
      · intro a ha p q
        have ha' : a ∈ (List.finRange (I.numTrees - 1)).flatMap fun j ↦
            [simPQArcLeft I hpos j, simPQArcRight I hpos j] := by
          change a ∈ simPQArcs I at ha
          unfold simPQArcs at ha
          simpa only [hpos, ↓reduceDIte] using ha
        rw [List.mem_flatMap] at ha'
        obtain ⟨j, _, hj⟩ := ha'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · let i0 : Fin I.numTrees := ⟨j.val, by omega⟩
          let p' : Fin (simPQLeafBound I (srcNode j)) := p
          let q' : Fin (simPQLeafBound I (srcNode j)) := q
          let mp' : Fin (simPQLeafBound I (sinkNode i0)) := (simPQArcLeft I hpos j).leafMap p
          let mq' : Fin (simPQLeafBound I (sinkNode i0)) := (simPQArcLeft I hpos j).leafMap q
          have hgoal : (σ (srcNode j)).le p' q' ↔ (σ (sinkNode i0)).le mp' mq' := by
            rw [hσ_src j, hσ_sink i0,
              @linearOrderOfInj_le_iff _ _ (τ i0) (srcToLeaf j) (hsrcToLeaf_inj j),
              @linearOrderOfInj_le_iff _ _ (τ i0) (idxToLeaf i0) (hidxToLeaf_inj i0)]
            have hp_eq : idxToLeaf i0 mp' = srcToLeaf j p' := Subtype.ext (by
              dsimp only [idxToLeaf, mp', simPQArcLeft, srcToLeaf, p', i0]
              exact List.getElem_idxOf _)
            have hq_eq : idxToLeaf i0 mq' = srcToLeaf j q' := Subtype.ext (by
              dsimp only [idxToLeaf, mq', simPQArcLeft, srcToLeaf, q', i0]
              exact List.getElem_idxOf _)
            rw [hp_eq, hq_eq]
          exact hgoal
        · let i0 : Fin I.numTrees := ⟨j.val, by omega⟩
          let i1 : Fin I.numTrees := ⟨j.val + 1, by omega⟩
          let p' : Fin (simPQLeafBound I (srcNode j)) := p
          let q' : Fin (simPQLeafBound I (srcNode j)) := q
          let mp' : Fin (simPQLeafBound I (sinkNode i1)) := (simPQArcRight I hpos j).leafMap p
          let mq' : Fin (simPQLeafBound I (sinkNode i1)) := (simPQArcRight I hpos j).leafMap q
          have hgoal : (σ (srcNode j)).le p' q' ↔ (σ (sinkNode i1)).le mp' mq' := by
            rw [hσ_src j, hσ_sink i1,
              @linearOrderOfInj_le_iff _ _ (τ i0) (srcToLeaf j) (hsrcToLeaf_inj j),
              @linearOrderOfInj_le_iff _ _ (τ i1) (idxToLeaf i1) (hidxToLeaf_inj i1)]
            have hp_eq : (idxToLeaf i1 mp').1 = (srcToLeaf j p').1 := by
              dsimp only [idxToLeaf, mp', simPQArcRight, srcToLeaf, p', i1]
              exact List.getElem_idxOf _
            have hq_eq : (idxToLeaf i1 mq').1 = (srcToLeaf j q').1 := by
              dsimp only [idxToLeaf, mq', simPQArcRight, srcToLeaf, q', i1]
              exact List.getElem_idxOf _
            have hp2 : (srcToLeaf j p').1 ∈ (I.trees i1).leaves := by
              rw [← hp_eq]; exact (idxToLeaf i1 _).2
            have hq2 : (srcToLeaf j q').1 ∈ (I.trees i1).leaves := by
              rw [← hq_eq]; exact (idxToLeaf i1 _).2
            have hsub_p : (⟨(srcToLeaf j p').1, hp2⟩ : {x // x ∈ (I.trees i1).leaves}) =
                idxToLeaf i1 mp' := Subtype.ext hp_eq.symm
            have hsub_q : (⟨(srcToLeaf j q').1, hq2⟩ : {x // x ∈ (I.trees i1).leaves}) =
                idxToLeaf i1 mq' := Subtype.ext hq_eq.symm
            have hstep := hadj i0 (by dsimp only [i0]; omega) (srcToLeaf j p').1 (srcToLeaf j q').1
              (srcToLeaf j p').2 hp2 (srcToLeaf j q').2 hq2
            rw [hsub_p, hsub_q] at hstep
            exact hstep
          exact hgoal

/-- **Theorem (`thm:pqrob2simpq` Part 1, `main.tex:486-497`)**: There exists a linear-time
reduction from Sequential PQ-Ordering to max-degree-2 (hence 2-fixed) Simultaneous PQ-Ordering. -/
theorem thm_pqrob2simpq_reduction (I : SeqPQFin) :
    ((seqPQToSimPQ I).ret.IsYes ↔ I.IsYes) ∧
    (seqPQToSimPQ I).ret.IsMaxDegTwo ∧
    (seqPQToSimPQ I).ret.size ≤ 12 * (I.size + 1) ∧
    (seqPQToSimPQ I).time ≤ 12 * (I.size + 1) := by
  rw [seqPQToSimPQ_ret]
  exact ⟨seqPQToSimPQ_isYes_iff I, seqPQToSimPQ_isMaxDegTwo I,
    seqPQToSimPQ_size_le I, seqPQToSimPQ_time_le I⟩

end Papers.arxiv_2502_16621
