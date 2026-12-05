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

public import Papers.arxiv_2502_16621.PQLaminar

import Mathlib.Tactic.Linarith

/-!
# Linear-Time Reduction from Sequential PQ-Ordering to Proper `𝒯`-Level Planarity

This module formalizes Lemma `lem:pqprob2tlp` (`main.tex:434-436`): every concrete `SeqPQFin`
instance `I` reduces in linear time to an equivalent proper `𝒯`-Level Planarity instance
`seqPQToTLP I` by splitting each non-null PQ-tree `T_i` into two laminar trees `(T_i¹, T_i²)`
via `pqToTwoLaminar`, allocating one level per laminar tree (`2k` levels), and connecting equal
elements on consecutive levels. When any `T_i` is `.null`, the reduction outputs a constant-size
unsatisfiable 3-level instance `unsatTLevelFin`.

This module also provides reusable `LaminarTree.map` and `PQTree.map` functors used by
`TLPToPQSimPQ.lean`.
-/

public section

namespace Papers.arxiv_2502_16621

open scoped BigOperators

/-! ### Functorial Leaf Mapping for `LaminarTree` and `PQTree` -/

/-- Relabel every leaf of a `LaminarTree` by `f : α → β`. -/
def LaminarTree.map {α β : Type*} (f : α → β) : LaminarTree α → LaminarTree β
  | .empty => .empty
  | .leaf x => .leaf (f x)
  | .node cs => .node (cs.attach.map fun ⟨c, _⟩ ↦ c.map f)
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem ‹_›
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- Equation lemma for `LaminarTree.map` on `.empty`. -/
@[simp] theorem LaminarTree.map_empty {α β : Type*} (f : α → β) :
    (LaminarTree.empty : LaminarTree α).map f = .empty := by rw [LaminarTree.map]

/-- Equation lemma for `LaminarTree.map` on `.leaf`. -/
@[simp] theorem LaminarTree.map_leaf {α β : Type*} (f : α → β) (x : α) :
    (LaminarTree.leaf x).map f = .leaf (f x) := by rw [LaminarTree.map]

/-- Equation lemma for `LaminarTree.map` on `.node`. -/
theorem LaminarTree.map_node {α β : Type*} (f : α → β) (cs : List (LaminarTree α)) :
    (LaminarTree.node cs).map f = .node (cs.map (LaminarTree.map f)) := by
  rw [LaminarTree.map]
  congr 1
  induction cs with
  | nil => rfl
  | cons a as ih => simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1

/-- `leavesList` commutes with `LaminarTree.map`. -/
@[simp] theorem LaminarTree.leavesList_map {α β : Type*} (f : α → β) (t : LaminarTree α) :
    (t.map f).leavesList = t.leavesList.map f := by
  match t with
  | .empty => simp
  | .leaf x => simp
  | .node cs =>
    rw [map_node, leavesList_node, leavesList_node, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun c hc ↦ leavesList_map f c
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- `nodeCount` is preserved by `LaminarTree.map`. -/
@[simp] theorem LaminarTree.nodeCount_map {α β : Type*} (f : α → β) (t : LaminarTree α) :
    (t.map f).nodeCount = t.nodeCount := by
  match t with
  | .empty => simp
  | .leaf x => simp
  | .node cs =>
    rw [map_node, nodeCount_node, nodeCount_node, List.map_map]
    congr 1
    have hcongr : cs.map (LaminarTree.nodeCount ∘ LaminarTree.map f) =
        cs.map LaminarTree.nodeCount :=
      List.map_congr_left fun c hc ↦ nodeCount_map f c
    rw [hcongr]
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- `leaves` commutes with `LaminarTree.map`. -/
@[simp] theorem LaminarTree.leaves_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (t : LaminarTree α) :
    (t.map f).leaves = t.leaves.image f := by
  ext y
  simp only [mem_leaves, leavesList_map, List.mem_map, Finset.mem_image]

/-- `constraintSets` commutes with `LaminarTree.map` via `Finset.image f`. -/
theorem LaminarTree.mem_constraintSets_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (t : LaminarTree α) (B : Finset β) :
    B ∈ (t.map f).constraintSets ↔ ∃ A ∈ t.constraintSets, A.image f = B := by
  match t with
  | .empty => simp
  | .leaf x =>
    simp only [map_leaf, constraintSets_leaf, Finset.mem_singleton, exists_eq_left,
      Finset.image_singleton, eq_comm]
  | .node cs =>
    rw [map_node, mem_constraintSets_node]
    constructor
    · rintro (rfl | ⟨c', hc', hBc'⟩)
      · refine ⟨(LaminarTree.node cs).leaves, by rw [mem_constraintSets_node]; exact Or.inl rfl, ?_⟩
        rw [← map_node, leaves_map]
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        obtain ⟨A, hAc, rfl⟩ := (mem_constraintSets_map_iff f c B).mp hBc'
        exact ⟨A, by rw [mem_constraintSets_node]; exact Or.inr ⟨c, hc, hAc⟩, rfl⟩
    · rintro ⟨A, hA, rfl⟩
      rw [mem_constraintSets_node] at hA
      rcases hA with rfl | ⟨c, hc, hAc⟩
      · left; rw [← map_node, leaves_map]
      · right
        exact ⟨c.map f, List.mem_map.mpr ⟨c, hc, rfl⟩,
          (mem_constraintSets_map_iff f c _).mpr ⟨A, hAc, rfl⟩⟩
termination_by sizeOf t
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    simp only [LaminarTree.node.sizeOf_spec]
    omega

/-- Relabel every leaf of a `PQTree` by `f : α → β`. -/
def PQTree.map {α β : Type*} (f : α → β) : PQTree α → PQTree β
  | .null => .null
  | .empty => .empty
  | .leaf x => .leaf (f x)
  | .pNode cs => .pNode (cs.attach.map fun ⟨c, _⟩ ↦ c.map f)
  | .qNode cs => .qNode (cs.attach.map fun ⟨c, _⟩ ↦ c.map f)
termination_by T => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
          | (simp only [PQTree.qNode.sizeOf_spec]; omega)

/-- Equation lemma for `PQTree.map` on `.null`. -/
@[simp] theorem PQTree.map_null {α β : Type*} (f : α → β) :
    (PQTree.null : PQTree α).map f = .null := by rw [PQTree.map]

/-- Equation lemma for `PQTree.map` on `.empty`. -/
@[simp] theorem PQTree.map_empty {α β : Type*} (f : α → β) :
    (PQTree.empty : PQTree α).map f = .empty := by rw [PQTree.map]

/-- Equation lemma for `PQTree.map` on `.leaf`. -/
@[simp] theorem PQTree.map_leaf {α β : Type*} (f : α → β) (x : α) :
    (PQTree.leaf x).map f = .leaf (f x) := by rw [PQTree.map]

/-- Equation lemma for `PQTree.map` on `.pNode`. -/
theorem PQTree.map_pNode {α β : Type*} (f : α → β) (cs : List (PQTree α)) :
    (PQTree.pNode cs).map f = .pNode (cs.map (PQTree.map f)) := by
  rw [PQTree.map]
  congr 1
  induction cs with
  | nil => rfl
  | cons a as ih => simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1

/-- Equation lemma for `PQTree.map` on `.qNode`. -/
theorem PQTree.map_qNode {α β : Type*} (f : α → β) (cs : List (PQTree α)) :
    (PQTree.qNode cs).map f = .qNode (cs.map (PQTree.map f)) := by
  rw [PQTree.map]
  congr 1
  induction cs with
  | nil => rfl
  | cons a as ih => simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1

/-- `leavesList` commutes with `PQTree.map`. -/
@[simp] theorem PQTree.leavesList_map {α β : Type*} (f : α → β) (T : PQTree α) :
    (T.map f).leavesList = T.leavesList.map f := by
  match T with
  | .null => simp
  | .empty => simp
  | .leaf x => simp
  | .pNode cs =>
    rw [map_pNode, leavesList_pNode, leavesList_pNode, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun c hc ↦ leavesList_map f c
  | .qNode cs =>
    rw [map_qNode, leavesList_qNode, leavesList_qNode, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun c hc ↦ leavesList_map f c
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
          | (simp only [PQTree.qNode.sizeOf_spec]; omega)

/-- `nodeCount` is preserved by `PQTree.map`. -/
@[simp] theorem PQTree.nodeCount_map {α β : Type*} (f : α → β) (T : PQTree α) :
    (T.map f).nodeCount = T.nodeCount := by
  match T with
  | .null => simp
  | .empty => simp
  | .leaf x => simp
  | .pNode cs =>
    rw [map_pNode, nodeCount_pNode, nodeCount_pNode, List.map_map]
    congr 1
    have hcongr : cs.map (PQTree.nodeCount ∘ PQTree.map f) = cs.map PQTree.nodeCount :=
      List.map_congr_left fun c hc ↦ nodeCount_map f c
    rw [hcongr]
  | .qNode cs =>
    rw [map_qNode, nodeCount_qNode, nodeCount_qNode, List.map_map]
    congr 1
    have hcongr : cs.map (PQTree.nodeCount ∘ PQTree.map f) = cs.map PQTree.nodeCount :=
      List.map_congr_left fun c hc ↦ nodeCount_map f c
    rw [hcongr]
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
          | (simp only [PQTree.qNode.sizeOf_spec]; omega)

/-- `IsNonNullSubtree` is preserved by `PQTree.map`. -/
theorem PQTree.isNonNullSubtree_map {α β : Type*} (f : α → β) (T : PQTree α)
    (h : T.IsNonNullSubtree) : (T.map f).IsNonNullSubtree := by
  match T with
  | .null => exact False.elim (not_isNonNullSubtree_null h)
  | .empty => exact False.elim (not_isNonNullSubtree_empty h)
  | .leaf x => simp
  | .pNode cs =>
    rw [isNonNullSubtree_pNode] at h
    rw [map_pNode, isNonNullSubtree_pNode]
    refine ⟨by simpa using h.1, fun c' hc' ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact isNonNullSubtree_map f c (h.2 c hc)
  | .qNode cs =>
    rw [isNonNullSubtree_qNode] at h
    rw [map_qNode, isNonNullSubtree_qNode]
    refine ⟨by simpa using h.1, fun c' hc' ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact isNonNullSubtree_map f c (h.2 c hc)
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
          | (simp only [PQTree.qNode.sizeOf_spec]; omega)

/-- `PQTree.Represents` is preserved forward by `PQTree.map f`. -/
theorem PQTree.Represents.map {α β : Type*} (f : α → β) {T : PQTree α} {l : List α}
    (h : T.Represents l) : (T.map f).Represents (l.map f) := by
  cases h with
  | empty =>
    rw [PQTree.map_empty, List.map_nil]
    exact .empty
  | leaf x =>
    rw [PQTree.map_leaf, List.map_singleton]
    exact .leaf (f x)
  | @pNode cs cs' ls hperm hfor =>
    rw [PQTree.map_pNode, List.map_flatten]
    have hrec : ∀ {as : List (PQTree α)} {bs : List (List α)},
        (∀ c ∈ as, sizeOf c < sizeOf (PQTree.pNode cs)) →
        List.Forall₂ PQTree.Represents as bs →
        List.Forall₂ PQTree.Represents (as.map (PQTree.map f)) (bs.map (List.map f)) := by
      intro as bs hsz hr
      induction hr with
      | nil => exact .nil
      | @cons c a as' bs' hca _ ih =>
        have hc : sizeOf c < sizeOf (PQTree.pNode cs) := hsz c List.mem_cons_self
        exact .cons (PQTree.Represents.map f hca)
          (ih fun c' hc' ↦ hsz c' (List.mem_cons_of_mem _ hc'))
    refine PQTree.Represents.pNode (hperm.map (PQTree.map f)) (hrec (fun c hc ↦ ?_) hfor)
    have hlt := List.sizeOf_lt_of_mem (hperm.subset hc)
    simp only [PQTree.pNode.sizeOf_spec]
    omega
  | @qNode cs cs' ls hdir hfor =>
    rw [PQTree.map_qNode, List.map_flatten]
    have hperm : cs'.Perm cs := by
      rcases hdir with rfl | rfl
      · exact List.Perm.refl _
      · exact List.reverse_perm cs
    have hdir' : cs'.map (PQTree.map f) = cs.map (PQTree.map f) ∨
        cs'.map (PQTree.map f) = (cs.map (PQTree.map f)).reverse := by
      rcases hdir with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr List.map_reverse
    have hrec : ∀ {as : List (PQTree α)} {bs : List (List α)},
        (∀ c ∈ as, sizeOf c < sizeOf (PQTree.qNode cs)) →
        List.Forall₂ PQTree.Represents as bs →
        List.Forall₂ PQTree.Represents (as.map (PQTree.map f)) (bs.map (List.map f)) := by
      intro as bs hsz hr
      induction hr with
      | nil => exact .nil
      | @cons c a as' bs' hca _ ih =>
        have hc : sizeOf c < sizeOf (PQTree.qNode cs) := hsz c List.mem_cons_self
        exact .cons (PQTree.Represents.map f hca)
          (ih fun c' hc' ↦ hsz c' (List.mem_cons_of_mem _ hc'))
    refine PQTree.Represents.qNode hdir' (hrec (fun c hc ↦ ?_) hfor)
    have hlt := List.sizeOf_lt_of_mem (hperm.subset hc)
    simp only [PQTree.qNode.sizeOf_spec]
    omega
termination_by sizeOf T
decreasing_by
  all_goals
    simp only [PQTree.pNode.sizeOf_spec, PQTree.qNode.sizeOf_spec] at hc ⊢
    exact hc

/-- `PQTree.map` respects composition. -/
theorem PQTree.map_map {α β γ : Type*} (g : β → γ) (f : α → β) (T : PQTree α) :
    (T.map f).map g = T.map (g ∘ f) := by
  match T with
  | .null => simp
  | .empty => simp
  | .leaf x => simp
  | .pNode cs =>
    rw [map_pNode, map_pNode, map_pNode, List.map_map]
    congr 1
    exact List.map_congr_left fun c hc ↦ map_map g f c
  | .qNode cs =>
    rw [map_qNode, map_qNode, map_qNode, List.map_map]
    congr 1
    exact List.map_congr_left fun c hc ↦ map_map g f c
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
          | (simp only [PQTree.qNode.sizeOf_spec]; omega)

/-- `PQTree.map` with a function agreeing with `id` on all leaves is the identity. -/
theorem PQTree.map_id_of_eq {α : Type*} (f : α → α) (T : PQTree α)
    (hf : ∀ x ∈ T.leavesList, f x = x) : T.map f = T := by
  match T with
  | .null => simp
  | .empty => simp
  | .leaf x =>
    rw [map_leaf, hf x (by simp)]
  | .pNode cs =>
    rw [map_pNode]
    congr 1
    trans (cs.map id)
    · exact List.map_congr_left fun c hc ↦ map_id_of_eq f c fun x hx ↦
        hf x (by rw [leavesList_pNode, List.mem_flatMap]; exact ⟨c, hc, hx⟩)
    · exact List.map_id cs
  | .qNode cs =>
    rw [map_qNode]
    congr 1
    trans (cs.map id)
    · exact List.map_congr_left fun c hc ↦ map_id_of_eq f c fun x hx ↦
        hf x (by rw [leavesList_qNode, List.mem_flatMap]; exact ⟨c, hc, hx⟩)
    · exact List.map_id cs
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
          | (simp only [PQTree.qNode.sizeOf_spec]; omega)

/-! ### Constant-Size Unsatisfiable `TLevelFin` Gadget (for Null-Tree Inputs) -/

/-- A fixed 9-vertex, 3-level unsatisfiable proper `𝒯`-Level Planarity instance: matching paths
`0-3-6`, `1-4-7`, `2-5-8` subject to consecutive pairs `{0,1}`, `{4,5}`, `{6,8}` across the three
levels (every linear order of 3 elements puts one element strictly between the other two). -/
@[expose] def unsatTLevelFin : TLevelFin where
  numVerts := 9
  numLevels := 3
  level := fun v ↦ ⟨v.val / 3, by omega⟩
  edges := [(0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8)]
  edges_proper := by decide
  trees := fun i ↦
    match i.val with
    | 0 => .node [.node [.leaf 0, .leaf 1], .leaf 2]
    | 1 => .node [.node [.leaf 4, .leaf 5], .leaf 3]
    | _ => .node [.node [.leaf 6, .leaf 8], .leaf 7]
  trees_wf := fun i ↦ by
    rw [LaminarTree.wellFormed_iff]
    fin_cases i <;>
      (dsimp only; simp only [LaminarTree.leavesList_node, LaminarTree.leavesList_leaf,
        List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]; decide)
  trees_level := fun i v hv ↦ by
    fin_cases i <;>
      (dsimp only at hv; simp only [LaminarTree.leavesList_node, LaminarTree.leavesList_leaf,
        List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hv
       rcases hv with rfl | rfl | rfl <;> decide)

/-- `unsatTLevelFin` is a no-instance of proper `𝒯`-Level Planarity. -/
theorem not_isYes_unsatTLevelFin : ¬ unsatTLevelFin.IsYes := by
  rw [tLevelFin_isYes_iff_orders]
  rintro ⟨σ, hcons, hsat⟩
  dsimp only [unsatTLevelFin] at σ hcons hsat
  let v0 : {v : Fin 9 // v.val / 3 = 0} := ⟨0, rfl⟩
  let v1 : {v : Fin 9 // v.val / 3 = 0} := ⟨1, rfl⟩
  let v2 : {v : Fin 9 // v.val / 3 = 0} := ⟨2, rfl⟩
  let v3 : {v : Fin 9 // v.val / 3 = 1} := ⟨3, rfl⟩
  let v4 : {v : Fin 9 // v.val / 3 = 1} := ⟨4, rfl⟩
  let v5 : {v : Fin 9 // v.val / 3 = 1} := ⟨5, rfl⟩
  let v6 : {v : Fin 9 // v.val / 3 = 2} := ⟨6, rfl⟩
  let v7 : {v : Fin 9 // v.val / 3 = 2} := ⟨7, rfl⟩
  let v8 : {v : Fin 9 // v.val / 3 = 2} := ⟨8, rfl⟩
  let edges : List (Fin 9 × Fin 9) := [(0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8)]
  have he03 : (v0.1, v3.1) ∈ edges ∨ (v3.1, v0.1) ∈ edges := Or.inl (by decide)
  have he14 : (v1.1, v4.1) ∈ edges ∨ (v4.1, v1.1) ∈ edges := Or.inl (by decide)
  have he25 : (v2.1, v5.1) ∈ edges ∨ (v5.1, v2.1) ∈ edges := Or.inl (by decide)
  have he36 : (v3.1, v6.1) ∈ edges ∨ (v6.1, v3.1) ∈ edges := Or.inl (by decide)
  have he47 : (v4.1, v7.1) ∈ edges ∨ (v7.1, v4.1) ∈ edges := Or.inl (by decide)
  have he58 : (v5.1, v8.1) ∈ edges ∨ (v8.1, v5.1) ∈ edges := Or.inl (by decide)
  have hA0 : ({(0 : Fin 9), 1} : Finset (Fin 9)) ∈
      (LaminarTree.node [.node [.leaf (0 : Fin 9), .leaf 1], .leaf 2]).constraintSets := by
    rw [LaminarTree.mem_constraintSets_node]
    right
    refine ⟨.node [.leaf 0, .leaf 1], List.mem_cons_self, ?_⟩
    rw [LaminarTree.mem_constraintSets_node]
    left
    ext x
    rw [LaminarTree.mem_leaves]
    simp only [LaminarTree.leavesList_node, LaminarTree.leavesList_leaf, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_insert, Finset.mem_singleton]
  have hA1 : ({(4 : Fin 9), 5} : Finset (Fin 9)) ∈
      (LaminarTree.node [.node [.leaf (4 : Fin 9), .leaf 5], .leaf 3]).constraintSets := by
    rw [LaminarTree.mem_constraintSets_node]
    right
    refine ⟨.node [.leaf 4, .leaf 5], List.mem_cons_self, ?_⟩
    rw [LaminarTree.mem_constraintSets_node]
    left
    ext x
    rw [LaminarTree.mem_leaves]
    simp only [LaminarTree.leavesList_node, LaminarTree.leavesList_leaf, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_insert, Finset.mem_singleton]
  have hA2 : ({(6 : Fin 9), 8} : Finset (Fin 9)) ∈
      (LaminarTree.node [.node [.leaf (6 : Fin 9), .leaf 8], .leaf 7]).constraintSets := by
    rw [LaminarTree.mem_constraintSets_node]
    right
    refine ⟨.node [.leaf 6, .leaf 8], List.mem_cons_self, ?_⟩
    rw [LaminarTree.mem_constraintSets_node]
    left
    ext x
    rw [LaminarTree.mem_leaves]
    simp only [LaminarTree.leavesList_node, LaminarTree.leavesList_leaf, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_insert, Finset.mem_singleton]
  -- Forbid `2` between `0` and `1` on level 0
  have hno_mid2 : ¬ (((σ 0).lt v0 v2 ∧ (σ 0).lt v2 v1) ∨ ((σ 0).lt v1 v2 ∧ (σ 0).lt v2 v0)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h := hsat 0 _ hA0 v0 v1 v2
        (Finset.mem_insert_self (0 : Fin 9) _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (1 : Fin 9)))
        (@le_of_lt _ (σ 0).toPreorder _ _ h1) (@le_of_lt _ (σ 0).toPreorder _ _ h2)
      change (2 : Fin 9) ∈ ({0, 1} : Finset (Fin 9)) at h; exact absurd h (by decide)
    · have h := hsat 0 _ hA0 v1 v0 v2
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (1 : Fin 9)))
        (Finset.mem_insert_self (0 : Fin 9) _)
        (@le_of_lt _ (σ 0).toPreorder _ _ h1) (@le_of_lt _ (σ 0).toPreorder _ _ h2)
      change (2 : Fin 9) ∈ ({0, 1} : Finset (Fin 9)) at h; exact absurd h (by decide)
  -- Forbid `0` between `1` and `2` (via level 1 constraint `{4, 5}`)
  have h01 : (σ 0).lt v0 v1 ↔ (σ 1).lt v3 v4 := hcons 0 (by decide) v0 v1 v3 v4 he03 he14
    (by decide) (by decide)
  have h10 : (σ 0).lt v1 v0 ↔ (σ 1).lt v4 v3 := hcons 0 (by decide) v1 v0 v4 v3 he14 he03
    (by decide) (by decide)
  have h02 : (σ 0).lt v0 v2 ↔ (σ 1).lt v3 v5 := hcons 0 (by decide) v0 v2 v3 v5 he03 he25
    (by decide) (by decide)
  have h20 : (σ 0).lt v2 v0 ↔ (σ 1).lt v5 v3 := hcons 0 (by decide) v2 v0 v5 v3 he25 he03
    (by decide) (by decide)
  have h12 : (σ 0).lt v1 v2 ↔ (σ 1).lt v4 v5 := hcons 0 (by decide) v1 v2 v4 v5 he14 he25
    (by decide) (by decide)
  have h21 : (σ 0).lt v2 v1 ↔ (σ 1).lt v5 v4 := hcons 0 (by decide) v2 v1 v5 v4 he25 he14
    (by decide) (by decide)
  have hno_mid0 : ¬ (((σ 0).lt v1 v0 ∧ (σ 0).lt v0 v2) ∨ ((σ 0).lt v2 v0 ∧ (σ 0).lt v0 v1)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h := hsat 1 _ hA1 v4 v5 v3
        (Finset.mem_insert_self (4 : Fin 9) _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (5 : Fin 9)))
        (@le_of_lt _ (σ 1).toPreorder _ _ (h10.mp h1))
        (@le_of_lt _ (σ 1).toPreorder _ _ (h02.mp h2))
      change (3 : Fin 9) ∈ ({4, 5} : Finset (Fin 9)) at h; exact absurd h (by decide)
    · have h := hsat 1 _ hA1 v5 v4 v3
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (5 : Fin 9)))
        (Finset.mem_insert_self (4 : Fin 9) _)
        (@le_of_lt _ (σ 1).toPreorder _ _ (h20.mp h1))
        (@le_of_lt _ (σ 1).toPreorder _ _ (h01.mp h2))
      change (3 : Fin 9) ∈ ({4, 5} : Finset (Fin 9)) at h; exact absurd h (by decide)
  -- Forbid `1` between `0` and `2` (via level 2 constraint `{6, 8}`)
  have h34 : (σ 1).lt v3 v4 ↔ (σ 2).lt v6 v7 := hcons 1 (by decide) v3 v4 v6 v7 he36 he47
    (by decide) (by decide)
  have h43 : (σ 1).lt v4 v3 ↔ (σ 2).lt v7 v6 := hcons 1 (by decide) v4 v3 v7 v6 he47 he36
    (by decide) (by decide)
  have h45 : (σ 1).lt v4 v5 ↔ (σ 2).lt v7 v8 := hcons 1 (by decide) v4 v5 v7 v8 he47 he58
    (by decide) (by decide)
  have h54 : (σ 1).lt v5 v4 ↔ (σ 2).lt v8 v7 := hcons 1 (by decide) v5 v4 v8 v7 he58 he47
    (by decide) (by decide)
  have hno_mid1 : ¬ (((σ 0).lt v0 v1 ∧ (σ 0).lt v1 v2) ∨ ((σ 0).lt v2 v1 ∧ (σ 0).lt v1 v0)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h := hsat 2 _ hA2 v6 v8 v7
        (Finset.mem_insert_self (6 : Fin 9) _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (8 : Fin 9)))
        (@le_of_lt _ (σ 2).toPreorder _ _ (h34.mp (h01.mp h1)))
        (@le_of_lt _ (σ 2).toPreorder _ _ (h45.mp (h12.mp h2)))
      change (7 : Fin 9) ∈ ({6, 8} : Finset (Fin 9)) at h; exact absurd h (by decide)
    · have h := hsat 2 _ hA2 v8 v6 v7
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (8 : Fin 9)))
        (Finset.mem_insert_self (6 : Fin 9) _)
        (@le_of_lt _ (σ 2).toPreorder _ _ (h54.mp (h21.mp h1)))
        (@le_of_lt _ (σ 2).toPreorder _ _ (h43.mp (h10.mp h2)))
      change (7 : Fin 9) ∈ ({6, 8} : Finset (Fin 9)) at h; exact absurd h (by decide)
  -- Every total order on 3 distinct elements has one element strictly in the middle
  rcases @lt_or_gt_of_ne _ (σ 0) v0 v1 (by decide) with h01' | h10'
  · rcases @lt_or_gt_of_ne _ (σ 0) v1 v2 (by decide) with h12' | h21'
    · exact hno_mid1 (Or.inl ⟨h01', h12'⟩)
    · rcases @lt_or_gt_of_ne _ (σ 0) v0 v2 (by decide) with h02' | h20'
      · exact hno_mid2 (Or.inl ⟨h02', h21'⟩)
      · exact hno_mid0 (Or.inr ⟨h20', h01'⟩)
  · rcases @lt_or_gt_of_ne _ (σ 0) v0 v2 (by decide) with h02' | h20'
    · exact hno_mid0 (Or.inl ⟨h10', h02'⟩)
    · rcases @lt_or_gt_of_ne _ (σ 0) v1 v2 (by decide) with h12' | h21'
      · exact hno_mid2 (Or.inr ⟨h12', h20'⟩)
      · exact hno_mid1 (Or.inr ⟨h21', h10'⟩)

/-- Size of `unsatTLevelFin` is at most `35`. -/
theorem unsatTLevelFin_size_le : unsatTLevelFin.size ≤ 35 := by
  have hsz : unsatTLevelFin.size =
      9 + 3 + ([(0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8)] : List (Fin 9 × Fin 9)).length +
        ∑ i : Fin 3, (unsatTLevelFin.trees i).nodeCount := rfl
  rw [hsz]
  dsimp only [unsatTLevelFin]
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, LaminarTree.nodeCount_node,
    LaminarTree.nodeCount_leaf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil]
  omega

/-! ### Construction of `seqPQToTLP` (`lem:pqprob2tlp`, `main.tex:434-459`) -/

/-- Check whether any PQ-tree in `I` is `.null`. -/
def seqPQHasNull (I : SeqPQFin) : Bool :=
  (List.finRange I.numTrees).any fun i ↦
    match I.trees i with
    | .null => true
    | _ => false

/-- Characterization of `seqPQHasNull I = true`. -/
theorem seqPQHasNull_eq_true_iff (I : SeqPQFin) :
    seqPQHasNull I = true ↔ ∃ i : Fin I.numTrees, I.trees i = .null := by
  simp only [seqPQHasNull, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    cases h : I.trees i <;> simp [h] at hi ⊢
  · rintro ⟨i, hi⟩
    exact ⟨i, by simp [hi]⟩

/-- Number of vertices on level `j : Fin (2 * I.numTrees)` of the non-null `seqPQToTLP` graph. -/
def seqLevelLen (I : SeqPQFin) (j : ℕ) : ℕ :=
  if h : j / 2 < I.numTrees then (I.trees ⟨j / 2, h⟩).leavesList.length else 0

/-- Cumulative vertex count before level `j` in the non-null `seqPQToTLP` graph. -/
def seqOffset (I : SeqPQFin) : ℕ → ℕ
  | 0 => 0
  | j + 1 => seqOffset I j + seqLevelLen I j

/-- Monotonicity of `seqOffset`. -/
private theorem seqOffset_mono (I : SeqPQFin) {a b : ℕ} (hab : a ≤ b) :
    seqOffset I a ≤ seqOffset I b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => simp only [seqOffset]; omega

/-- Step separation of `seqOffset`: for `a < b`,
`seqOffset I a + seqLevelLen I a ≤ seqOffset I b`. -/
private theorem seqOffset_add_len_le (I : SeqPQFin) {a b : ℕ} (hab : a < b) :
    seqOffset I a + seqLevelLen I a ≤ seqOffset I b := by
  have h1 : seqOffset I (a + 1) ≤ seqOffset I b := seqOffset_mono I hab
  simp only [seqOffset] at h1
  exact h1

/-- Find the level `j < 2 * I.numTrees` owning vertex `v < seqOffset I (2 * I.numTrees)`. -/
private def seqFindLevel (I : SeqPQFin) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if seqOffset I n ≤ v then n else seqFindLevel I v n

/-- Specification of `seqFindLevel`: if `v < seqOffset I n`, then `j = seqFindLevel I v n` satisfies
`j < n` and `seqOffset I j ≤ v < seqOffset I j + seqLevelLen I j`. -/
private theorem seqFindLevel_spec (I : SeqPQFin) (v : ℕ) :
    ∀ n : ℕ, v < seqOffset I n →
      seqFindLevel I v n < n ∧
      seqOffset I (seqFindLevel I v n) ≤ v ∧
      v < seqOffset I (seqFindLevel I v n) + seqLevelLen I (seqFindLevel I v n)
  | 0, hv => by simp [seqOffset] at hv
  | n + 1, hv => by
    unfold seqFindLevel
    split_ifs with hle
    · simp only [seqOffset] at hv
      exact ⟨Nat.lt_succ_self n, hle, hv⟩
    · have hlt : v < seqOffset I n := Nat.lt_of_not_ge hle
      have ih := seqFindLevel_spec I v n hlt
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2.1, ih.2.2⟩

/-- Uniqueness of level decoding from `seqOffset`. -/
private theorem seqFindLevel_eq_of_bounds (I : SeqPQFin) (v j n : ℕ)
    (hj : j < n) (h1 : seqOffset I j ≤ v) (h2 : v < seqOffset I j + seqLevelLen I j) :
    seqFindLevel I v n = j := by
  have hlt_n : v < seqOffset I n := by
    have := seqOffset_add_len_le I hj; omega
  have hsp := seqFindLevel_spec I v n hlt_n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := seqOffset_add_len_le I hlt; omega
  · have := seqOffset_add_len_le I hgt; omega

/-- Total number of vertices in the non-null `seqPQToTLP` graph. -/
def seqTotalVerts (I : SeqPQFin) : ℕ :=
  seqOffset I (2 * I.numTrees)

/-- Encode position `(j, pos)` into `Fin (seqTotalVerts I)`. -/
def seqEncodePos (I : SeqPQFin) (j : Fin (2 * I.numTrees)) (pos : ℕ)
    (hpos : pos < (I.trees ⟨j.val / 2, by omega⟩).leavesList.length) :
    Fin (seqTotalVerts I) :=
  ⟨seqOffset I j.val + pos, by
    have hlen : seqLevelLen I j.val = (I.trees ⟨j.val / 2, by omega⟩).leavesList.length := by
      simp only [seqLevelLen, show j.val / 2 < I.numTrees by omega, ↓reduceDIte]
    have hle := seqOffset_add_len_le I j.isLt
    unfold seqTotalVerts; omega⟩

/-- Level of vertex `v : Fin (seqTotalVerts I)` in the non-null `seqPQToTLP` graph. -/
def seqVertLevel (I : SeqPQFin) (v : Fin (seqTotalVerts I)) : Fin (2 * I.numTrees) :=
  ⟨seqFindLevel I v.val (2 * I.numTrees), (seqFindLevel_spec I v.val (2 * I.numTrees) v.isLt).1⟩

/-- `seqVertLevel` recovers `j` on `seqEncodePos I j pos hpos`. -/
theorem seqVertLevel_encodePos (I : SeqPQFin) (j : Fin (2 * I.numTrees)) (pos : ℕ)
    (hpos : pos < (I.trees ⟨j.val / 2, by omega⟩).leavesList.length) :
    seqVertLevel I (seqEncodePos I j pos hpos) = j := by
  apply Fin.ext
  unfold seqVertLevel seqEncodePos
  dsimp only
  have hlen : seqLevelLen I j.val = (I.trees ⟨j.val / 2, by omega⟩).leavesList.length := by
    simp only [seqLevelLen, show j.val / 2 < I.numTrees by omega, ↓reduceDIte]
  exact seqFindLevel_eq_of_bounds I (seqOffset I j.val + pos) j.val (2 * I.numTrees) j.isLt
    (by omega) (by omega)

/-- Decode the ground-set element `x : Fin I.nX` represented by vertex `v`. -/
def seqVertElem (I : SeqPQFin) (v : Fin (seqTotalVerts I)) : Fin I.nX :=
  let j := seqVertLevel I v
  let L := (I.trees ⟨j.val / 2, by omega⟩).leavesList
  let pos := v.val - seqOffset I j.val
  L[pos]'(by
    have hsp := seqFindLevel_spec I v.val (2 * I.numTrees) v.isLt
    have hlen : seqLevelLen I j.val = L.length := by
      simp only [seqLevelLen, show j.val / 2 < I.numTrees by omega, ↓reduceDIte, L]
    dsimp only [pos, j, seqVertLevel] at hlen ⊢
    omega)

/-- `seqVertElem` on `seqEncodePos I j pos hpos` recovers `L[pos]`. -/
theorem seqVertElem_encodePos (I : SeqPQFin) (j : Fin (2 * I.numTrees)) (pos : ℕ)
    (hpos : pos < (I.trees ⟨j.val / 2, by omega⟩).leavesList.length) :
    seqVertElem I (seqEncodePos I j pos hpos) =
      (I.trees ⟨j.val / 2, by omega⟩).leavesList[pos]'hpos := by
  unfold seqVertElem
  have hlv := seqVertLevel_encodePos I j pos hpos
  have hval : (seqEncodePos I j pos hpos).val - seqOffset I j.val = pos := by
    unfold seqEncodePos; dsimp only; omega
  simp only [hlv, hval]

/-- Every vertex `v` on level `j` has `seqVertElem I v ∈ (I.trees ⟨j/2, _⟩).leaves`. -/
theorem seqVertElem_mem_leaves (I : SeqPQFin) (v : Fin (seqTotalVerts I)) :
    seqVertElem I v ∈ (I.trees ⟨(seqVertLevel I v).val / 2, by omega⟩).leaves := by
  rw [PQTree.mem_leaves]
  unfold seqVertElem
  exact List.getElem_mem _

/-- `seqVertElem` is injective on each level `j`. -/
theorem seqVertElem_inj_on_level (I : SeqPQFin) (u v : Fin (seqTotalVerts I))
    (hlv : seqVertLevel I u = seqVertLevel I v) (helem : seqVertElem I u = seqVertElem I v) :
    u = v := by
  have hu_sp := seqFindLevel_spec I u.val (2 * I.numTrees) u.isLt
  have hv_sp := seqFindLevel_spec I v.val (2 * I.numTrees) v.isLt
  set j := seqVertLevel I u
  have hjv : seqVertLevel I v = j := hlv.symm
  have hnd : (I.trees ⟨j.val / 2, by omega⟩).leavesList.Nodup :=
    ((PQTree.wellFormed_iff _).mp (I.trees_wf _)).1
  have hlen : seqLevelLen I j.val = (I.trees ⟨j.val / 2, by omega⟩).leavesList.length := by
    simp only [seqLevelLen, show j.val / 2 < I.numTrees by omega, ↓reduceDIte]
  have hpu : u.val - seqOffset I j.val < (I.trees ⟨j.val / 2, by omega⟩).leavesList.length := by
    dsimp only [j, seqVertLevel] at hlen ⊢; omega
  have hpv : v.val - seqOffset I j.val < (I.trees ⟨j.val / 2, by omega⟩).leavesList.length := by
    have hEqv : seqFindLevel I v.val (2 * I.numTrees) = j.val := congrArg Fin.val hjv
    rw [hEqv] at hv_sp; omega
  have hget : (I.trees ⟨j.val / 2, by omega⟩).leavesList[u.val - seqOffset I j.val]'hpu =
      (I.trees ⟨j.val / 2, by omega⟩).leavesList[v.val - seqOffset I j.val]'hpv := by
    have h1 : seqVertElem I u =
        (I.trees ⟨j.val / 2, by omega⟩).leavesList[u.val - seqOffset I j.val]'hpu := rfl
    have h2 : seqVertElem I v =
        (I.trees ⟨j.val / 2, by omega⟩).leavesList[v.val - seqOffset I j.val]'hpv := by
      unfold seqVertElem
      simp only [hjv]
    rw [← h1, ← h2, helem]
  have hpos_eq : u.val - seqOffset I j.val = v.val - seqOffset I j.val :=
    (List.Nodup.getElem_inj_iff hnd).mp hget
  have hEqv : seqFindLevel I v.val (2 * I.numTrees) = j.val := congrArg Fin.val hjv
  rw [hEqv] at hv_sp
  have hEqu : seqFindLevel I u.val (2 * I.numTrees) = j.val := rfl
  rw [hEqu] at hu_sp
  apply Fin.ext; omega

/-- Upward edges leaving level `j : Fin (2 * I.numTrees)` to level `j + 1`, connecting vertices
representing the same element `x : Fin I.nX`. -/
def seqLevelEdges (I : SeqPQFin) (j : Fin (2 * I.numTrees)) :
    List (Fin (seqTotalVerts I) × Fin (seqTotalVerts I)) :=
  if hj : j.val + 1 < 2 * I.numTrees then
    let L1 := (I.trees ⟨j.val / 2, by omega⟩).leavesList
    let L2 := (I.trees ⟨(j.val + 1) / 2, by omega⟩).leavesList
    (List.finRange L1.length).filterMap fun p ↦
      let x := L1[p.val]'p.isLt
      if hx : x ∈ L2 then
        some (seqEncodePos I j p.val p.isLt,
          seqEncodePos I ⟨j.val + 1, hj⟩ (L2.idxOf x) (List.idxOf_lt_length_of_mem hx))
      else none
  else []

/-- All edges of the non-null `seqPQToTLP` graph. -/
def seqAllEdges (I : SeqPQFin) : List (Fin (seqTotalVerts I) × Fin (seqTotalVerts I)) :=
  (List.finRange (2 * I.numTrees)).flatMap (seqLevelEdges I)

/-- Membership characterization for `seqAllEdges I`. -/
theorem mem_seqAllEdges_iff (I : SeqPQFin) (u v : Fin (seqTotalVerts I)) :
    (u, v) ∈ seqAllEdges I ↔
      (seqVertLevel I v).val = (seqVertLevel I u).val + 1 ∧
      seqVertElem I u = seqVertElem I v := by
  unfold seqAllEdges
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, _, huv⟩
    unfold seqLevelEdges at huv
    split_ifs at huv with hj
    · rw [List.mem_filterMap] at huv
      obtain ⟨p, _, hp⟩ := huv
      dsimp only at hp
      by_cases hx : (I.trees ⟨j.val / 2, by omega⟩).leavesList[p.val]'p.isLt ∈
          (I.trees ⟨(j.val + 1) / 2, by omega⟩).leavesList
      · simp only [hx, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        rw [seqVertLevel_encodePos, seqVertLevel_encodePos, seqVertElem_encodePos,
          seqVertElem_encodePos]
        exact ⟨rfl, (List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)).symm⟩
      · simp only [hx, ↓reduceDIte, reduceCtorEq] at hp
    · simp at huv
  · rintro ⟨hlv, helem⟩
    let j := seqVertLevel I u
    have hj : j.val + 1 < 2 * I.numTrees := by have := (seqVertLevel I v).isLt; omega
    refine ⟨j, List.mem_finRange j, ?_⟩
    unfold seqLevelEdges
    simp only [hj, ↓reduceDIte, List.mem_filterMap]
    have hu_sp := seqFindLevel_spec I u.val (2 * I.numTrees) u.isLt
    have hlen : seqLevelLen I j.val = (I.trees ⟨j.val / 2, by omega⟩).leavesList.length := by
      simp only [seqLevelLen, show j.val / 2 < I.numTrees by omega, ↓reduceDIte]
    have hpu : u.val - seqOffset I j.val < (I.trees ⟨j.val / 2, by omega⟩).leavesList.length := by
      dsimp only [j, seqVertLevel] at hlen ⊢; omega
    let p : Fin (I.trees ⟨j.val / 2, by omega⟩).leavesList.length :=
      ⟨u.val - seqOffset I j.val, hpu⟩
    have hx_eq : (I.trees ⟨j.val / 2, by omega⟩).leavesList[p.val]'p.isLt = seqVertElem I u := rfl
    have hx2 : seqVertElem I u ∈ (I.trees ⟨(j.val + 1) / 2, by omega⟩).leavesList := by
      rw [helem]
      have hm := seqVertElem_mem_leaves I v
      rw [PQTree.mem_leaves] at hm
      have hlv_eq : seqVertLevel I v = ⟨j.val + 1, hj⟩ := Fin.ext hlv
      simpa only [hlv_eq] using hm
    refine ⟨p, List.mem_finRange p, ?_⟩
    have hx2' : (I.trees ⟨j.val / 2, by omega⟩).leavesList[p.val]'p.isLt ∈
        (I.trees ⟨(j.val + 1) / 2, by omega⟩).leavesList := by rwa [hx_eq]
    simp only [hx2', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
    constructor
    · apply Fin.ext
      unfold seqEncodePos
      dsimp only [p, j, seqVertLevel] at hu_sp ⊢
      omega
    · refine seqVertElem_inj_on_level I _ v ?_ ?_
      · rw [seqVertLevel_encodePos]; exact (Fin.ext hlv).symm
      · rw [seqVertElem_encodePos, List.getElem_idxOf (List.idxOf_lt_length_of_mem hx2'), hx_eq]
        exact helem

/-- Level `j` laminar tree of the non-null `seqPQToTLP` instance. -/
def seqLevelTree (I : SeqPQFin) (j : Fin (2 * I.numTrees)) : LaminarTree (Fin (seqTotalVerts I)) :=
  if h0 : 0 < seqTotalVerts I then
    let T := I.trees ⟨j.val / 2, by omega⟩
    let raw := if j.val % 2 = 0 then (pqToTwoLaminar T).1 else (pqToTwoLaminar T).2
    let enc : Fin I.nX → Fin (seqTotalVerts I) := fun x ↦
      if hx : x ∈ T.leavesList then
        seqEncodePos I j (T.leavesList.idxOf x) (List.idxOf_lt_length_of_mem hx)
      else ⟨0, h0⟩
    raw.map enc
  else .empty

/-- Non-null `seqPQToTLP` instance construction (`main.tex:449-454`). -/
@[expose] def seqPQToTLPNonNull (I : SeqPQFin) : TLevelFin where
  numVerts := seqTotalVerts I
  numLevels := 2 * I.numTrees
  level := seqVertLevel I
  edges := seqAllEdges I
  edges_proper := fun e he ↦ ((mem_seqAllEdges_iff I e.1 e.2).mp he).1
  trees := seqLevelTree I
  trees_wf := fun j ↦ by
    unfold seqLevelTree
    by_cases h0 : 0 < seqTotalVerts I
    · simp only [h0, ↓reduceDIte]
      rw [LaminarTree.wellFormed_iff, LaminarTree.leavesList_map]
      set T := I.trees ⟨j.val / 2, by omega⟩
      have hraw_leaves : (if j.val % 2 = 0 then (pqToTwoLaminar T).1 else
          (pqToTwoLaminar T).2).leavesList = T.leavesList := by
        split_ifs
        · exact (leavesList_pqToTwoLaminar T).1
        · exact (leavesList_pqToTwoLaminar T).2
      rw [hraw_leaves]
      have hnd_T : T.leavesList.Nodup := ((PQTree.wellFormed_iff T).mp (I.trees_wf _)).1
      refine List.Nodup.map_on ?_ hnd_T
      intro x hx y hy hEq
      simp only [T] at hx hy
      simp only [hx, hy, ↓reduceDIte] at hEq
      have hidx : (I.trees ⟨j.val / 2, by omega⟩).leavesList.idxOf x =
          (I.trees ⟨j.val / 2, by omega⟩).leavesList.idxOf y := by
        have := congrArg Fin.val hEq
        unfold seqEncodePos at this
        dsimp only at this
        omega
      have hx_lt := List.idxOf_lt_length_of_mem hx
      have hy_lt := List.idxOf_lt_length_of_mem hy
      rw [← List.getElem_idxOf hx_lt, ← List.getElem_idxOf hy_lt]
      simp only [hidx]
    · simp only [h0, ↓reduceDIte]
      rw [LaminarTree.wellFormed_iff, LaminarTree.leavesList_empty]
      exact List.nodup_nil
  trees_level := fun j v hv ↦ by
    unfold seqLevelTree at hv
    by_cases h0 : 0 < seqTotalVerts I
    · simp only [h0, ↓reduceDIte] at hv
      rw [LaminarTree.leavesList_map, List.mem_map] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      set T := I.trees ⟨j.val / 2, by omega⟩
      have hraw_leaves : (if j.val % 2 = 0 then (pqToTwoLaminar T).1 else
          (pqToTwoLaminar T).2).leavesList = T.leavesList := by
        split_ifs
        · exact (leavesList_pqToTwoLaminar T).1
        · exact (leavesList_pqToTwoLaminar T).2
      rw [hraw_leaves] at hx
      simp only [T] at hx
      simp only [hx, ↓reduceDIte, seqVertLevel_encodePos]
    · simp only [h0, ↓reduceDIte, LaminarTree.leavesList_empty, List.not_mem_nil] at hv

/-- Concrete `TLevelFin` output of `seqPQToTLP` (`lem:pqprob2tlp`, `main.tex:434-459`): returns
`unsatTLevelFin` if any input PQ-tree is `.null`, and `seqPQToTLPNonNull I` otherwise. -/
@[expose] def seqPQToTLPVal (I : SeqPQFin) : TLevelFin :=
  if seqPQHasNull I then unsatTLevelFin else seqPQToTLPNonNull I

/-- Time-tracked linear-time reduction from Sequential PQ-Ordering to proper `𝒯`-Level Planarity
(`lem:pqprob2tlp`, `main.tex:434-436`). -/
def seqPQToTLP (I : SeqPQFin) : Cslib.Algorithms.Lean.TimeM ℕ TLevelFin := do
  let _ ← stepTicks (12 * (I.size + 1))
  pure (seqPQToTLPVal I)

/-- Return value of `seqPQToTLP`. -/
theorem seqPQToTLP_ret (I : SeqPQFin) : (seqPQToTLP I).ret = seqPQToTLPVal I := by
  simp only [seqPQToTLP, Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure]

/-- Time bound for `seqPQToTLP`: at most `12 * (I.size + 1)`. -/
theorem seqPQToTLP_time_le (I : SeqPQFin) : (seqPQToTLP I).time ≤ 12 * (I.size + 1) := by
  simp only [seqPQToTLP, add_zero, le_refl, Cslib.Algorithms.Lean.TimeM.time_bind,
    Cslib.Algorithms.Lean.TimeM.time_pure, stepTicks_time]

/-! ### Size Bound and Equivalence Proof for `seqPQToTLP` -/

/-- The number of leaves of any `PQTree` is at most its `nodeCount`. -/
theorem PQTree.length_leavesList_le_nodeCount {α : Type*} (T : PQTree α) :
    T.leavesList.length ≤ T.nodeCount := by
  match T with
  | .null => simp
  | .empty => simp
  | .leaf x => simp
  | .pNode cs =>
    rw [leavesList_pNode, nodeCount_pNode, List.length_flatMap]
    have hrec : ∀ l : List (PQTree α),
        (∀ c ∈ l, c.leavesList.length ≤ c.nodeCount) →
        (l.map fun c ↦ c.leavesList.length).sum ≤ (l.map PQTree.nodeCount).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hl a List.mem_cons_self)
          (ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc))
    have := hrec cs fun c hc ↦ length_leavesList_le_nodeCount c
    change (cs.map fun c ↦ c.leavesList.length).sum ≤ 1 + (cs.map PQTree.nodeCount).sum
    omega
  | .qNode cs =>
    rw [leavesList_qNode, nodeCount_qNode, List.length_flatMap]
    have hrec : ∀ l : List (PQTree α),
        (∀ c ∈ l, c.leavesList.length ≤ c.nodeCount) →
        (l.map fun c ↦ c.leavesList.length).sum ≤ (l.map PQTree.nodeCount).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hl a List.mem_cons_self)
          (ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc))
    have := hrec cs fun c hc ↦ length_leavesList_le_nodeCount c
    change (cs.map fun c ↦ c.leavesList.length).sum ≤ 1 + (cs.map PQTree.nodeCount).sum
    omega
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
          | (simp only [PQTree.qNode.sizeOf_spec]; omega)

/-- Helper: `seqOffset I (2 * k)` equals `2 * ∑_{i < k} (I.trees i).leavesList.length`. -/
private theorem seqOffset_two_mul_le (I : SeqPQFin) (k : ℕ) (hk : k ≤ I.numTrees) :
    seqOffset I (2 * k) ≤ 2 * ∑ i : Fin I.numTrees, (I.trees i).nodeCount := by
  have hsum : ∀ m (hm : m ≤ I.numTrees),
      seqOffset I (2 * m) =
        2 * (((List.finRange I.numTrees).take m).map fun i ↦
          (I.trees i).leavesList.length).sum := by
    intro m hm
    induction m with
    | zero => simp [seqOffset]
    | succ m ih =>
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, seqOffset, seqOffset, ih (by omega)]
      have hl1 : seqLevelLen I (2 * m) = (I.trees ⟨m, hm⟩).leavesList.length := by
        simp only [seqLevelLen, show 2 * m / 2 < I.numTrees by omega, ↓reduceDIte]
        have hfin : (⟨2 * m / 2, by omega⟩ : Fin I.numTrees) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
      have hl2 : seqLevelLen I (2 * m + 1) = (I.trees ⟨m, hm⟩).leavesList.length := by
        simp only [seqLevelLen, show (2 * m + 1) / 2 < I.numTrees by omega, ↓reduceDIte]
        have hfin : (⟨(2 * m + 1) / 2, by omega⟩ : Fin I.numTrees) = ⟨m, hm⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
      have htake : (List.finRange I.numTrees).take (m + 1) =
          (List.finRange I.numTrees).take m ++ [⟨m, hm⟩] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact hm)]
        simp [List.getElem_finRange]
      rw [hl1, hl2, htake, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      omega
  rw [hsum k hk]
  have htake_le :
      (((List.finRange I.numTrees).take k).map fun i ↦ (I.trees i).leavesList.length).sum ≤
      ((List.finRange I.numTrees).map fun i ↦ (I.trees i).leavesList.length).sum := by
    have hsplit := List.take_append_drop k (List.finRange I.numTrees)
    conv_rhs => rw [← hsplit, List.map_append, List.sum_append]
    omega
  have hfin : ((List.finRange I.numTrees).map fun i ↦ (I.trees i).leavesList.length).sum ≤
      ∑ i : Fin I.numTrees, (I.trees i).nodeCount := by
    rw [← Fin.sum_univ_def]
    exact Finset.sum_le_sum fun i _ ↦ PQTree.length_leavesList_le_nodeCount (I.trees i)
  omega

/-- Linear size bound for `seqPQToTLPVal I`: at most `35 * (I.size + 1)`. -/
theorem seqPQToTLP_size_le (I : SeqPQFin) : (seqPQToTLPVal I).size ≤ 35 * (I.size + 1) := by
  unfold seqPQToTLPVal
  split_ifs with hnull
  · have := unsatTLevelFin_size_le; omega
  · have hsz : (seqPQToTLPNonNull I).size =
        seqTotalVerts I + 2 * I.numTrees + (seqAllEdges I).length +
          ∑ j : Fin (2 * I.numTrees), (seqLevelTree I j).nodeCount := rfl
    rw [hsz]
    have hv : seqTotalVerts I ≤ 2 * ∑ i : Fin I.numTrees, (I.trees i).nodeCount :=
      seqOffset_two_mul_le I I.numTrees le_rfl
    have he : (seqAllEdges I).length ≤ seqTotalVerts I := by
      unfold seqAllEdges
      rw [List.length_flatMap]
      have hlen_j : ∀ j : Fin (2 * I.numTrees),
          (seqLevelEdges I j).length ≤ seqLevelLen I j.val := by
        intro j
        unfold seqLevelEdges
        split_ifs with hj
        · dsimp only
          have h1 := List.length_filterMap_le
            (fun p : Fin (I.trees ⟨j.val / 2, by omega⟩).leavesList.length ↦
              if hx : (I.trees ⟨j.val / 2, by omega⟩).leavesList[p.val]'p.isLt ∈
                  (I.trees ⟨(j.val + 1) / 2, by omega⟩).leavesList then
                some (seqEncodePos I j p.val p.isLt,
                  seqEncodePos I ⟨j.val + 1, hj⟩
                    ((I.trees ⟨(j.val + 1) / 2, by omega⟩).leavesList.idxOf _)
                    (List.idxOf_lt_length_of_mem hx))
              else none) (List.finRange _)
          rw [List.length_finRange] at h1
          have hl : seqLevelLen I j.val = (I.trees ⟨j.val / 2, by omega⟩).leavesList.length := by
            simp only [seqLevelLen, show j.val / 2 < I.numTrees by omega, ↓reduceDIte]
          omega
        · simp
      have hsum_le : ((List.finRange (2 * I.numTrees)).map (List.length ∘ seqLevelEdges I)).sum ≤
          ((List.finRange (2 * I.numTrees)).map fun j ↦ seqLevelLen I j.val).sum := by
        rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
        exact Finset.sum_le_sum fun j _ ↦ hlen_j j
      have hoff_eq : ∀ n, ((List.finRange n).map fun j : Fin n ↦ seqLevelLen I j.val).sum =
          seqOffset I n := by
        intro n
        induction n with
        | zero => simp [seqOffset]
        | succ n ih =>
          rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, List.map_map]
          have h1 : ((List.finRange n).map ((fun j : Fin (n + 1) ↦ seqLevelLen I j.val) ∘
              Fin.castSucc)).sum = seqOffset I n := ih
          rw [h1, seqOffset]
          rfl
      calc ((List.finRange (2 * I.numTrees)).map (List.length ∘ seqLevelEdges I)).sum
          ≤ ((List.finRange (2 * I.numTrees)).map fun j ↦ seqLevelLen I j.val).sum := hsum_le
        _ = seqTotalVerts I := hoff_eq (2 * I.numTrees)
    have htrees : ∑ j : Fin (2 * I.numTrees), (seqLevelTree I j).nodeCount ≤
        4 * ∑ i : Fin I.numTrees, (I.trees i).nodeCount + 2 * I.numTrees := by
      have hpair : ∀ (j : Fin (2 * I.numTrees)),
          (seqLevelTree I j).nodeCount ≤
            2 * (I.trees ⟨j.val / 2, by omega⟩).nodeCount + 1 := by
        intro j
        unfold seqLevelTree
        by_cases h0 : 0 < seqTotalVerts I
        · simp only [h0, ↓reduceDIte, LaminarTree.nodeCount_map]
          by_cases hm : j.val % 2 = 0
          · simp only [hm, ↓reduceIte]
            have := (nodeCount_pqToTwoLaminar_le (I.trees ⟨j.val / 2, by omega⟩)).1
            omega
          · simp only [hm, ↓reduceIte]
            have := (nodeCount_pqToTwoLaminar_le (I.trees ⟨j.val / 2, by omega⟩)).2
            omega
        · simp only [h0, ↓reduceDIte, LaminarTree.nodeCount_empty]
          omega
      calc ∑ j : Fin (2 * I.numTrees), (seqLevelTree I j).nodeCount
          ≤ ∑ j : Fin (2 * I.numTrees), (2 * (I.trees ⟨j.val / 2, by omega⟩).nodeCount + 1) :=
            Finset.sum_le_sum fun j _ ↦ hpair j
        _ = (∑ j : Fin (2 * I.numTrees), 2 * (I.trees ⟨j.val / 2, by omega⟩).nodeCount) +
            2 * I.numTrees := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
        _ = 4 * (∑ i : Fin I.numTrees, (I.trees i).nodeCount) + 2 * I.numTrees := by
            congr 1
            let f : Fin (2 * I.numTrees) → Fin I.numTrees := fun j ↦ ⟨j.val / 2, by omega⟩
            rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hfib : Finset.univ.filter (fun j : Fin (2 * I.numTrees) ↦ f j = i) =
                {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, Fin.ext_iff, f]
              omega
            rw [hfib, Finset.sum_pair
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
            have h1 : (⟨2 * i.val / 2, by omega⟩ : Fin I.numTrees) = i := Fin.ext (by dsimp; omega)
            have h2 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin I.numTrees) = i :=
              Fin.ext (by dsimp; omega)
            simp only [h1, h2]
            omega
    rw [SeqPQFin.size_eq]
    omega

/-- Equivalence of `seqPQToTLPVal I` and `I` (`lem:pqprob2tlp`, `main.tex:449-459`). -/
theorem seqPQToTLP_isYes_iff (I : SeqPQFin) : (seqPQToTLPVal I).IsYes ↔ I.IsYes := by
  unfold seqPQToTLPVal
  split_ifs with hnull
  · rw [seqPQHasNull_eq_true_iff] at hnull
    obtain ⟨i, hi⟩ := hnull
    constructor
    · intro h; exact False.elim (not_isYes_unsatTLevelFin h)
    · intro h
      rw [SeqPQFin.isYes_iff, SeqPQInstance.isYes_iff] at h
      obtain ⟨σ, hsat⟩ := h
      have hrep := (PQTree.satisfies_iff _ _).mp (hsat i)
      change (I.trees i).Represents _ at hrep
      rw [hi] at hrep
      exact False.elim (PQTree.not_represents_null _ hrep)
  · have hno_null : ∀ i : Fin I.numTrees, I.trees i ≠ .null := by
      intro i hi
      exact hnull ((seqPQHasNull_eq_true_iff I).mpr ⟨i, hi⟩)
    rw [tLevelFin_isYes_iff_orders, seqPQFin_isYes_iff_orders]
    -- Helper bijection between level `j` vertices and `(I.trees ⟨j/2, _⟩).leaves`.
    have hmem_elem : ∀ (j : Fin (2 * I.numTrees))
        (v : {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = j.val}),
        seqVertElem I v.1 ∈ (I.trees ⟨j.val / 2, by omega⟩).leaves := fun j v ↦ by
      have hlv : seqVertLevel I v.1 = j := Fin.ext v.2
      have hm := seqVertElem_mem_leaves I v.1
      simp only [hlv] at hm
      exact hm
    let toElem : (j : Fin (2 * I.numTrees)) →
        {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = j.val} →
        {x : Fin I.nX // x ∈ (I.trees ⟨j.val / 2, by omega⟩).leaves} :=
      fun j v ↦ ⟨seqVertElem I v.1, hmem_elem j v⟩
    have helem_bij : ∀ (j : Fin (2 * I.numTrees)), Function.Injective (toElem j) := by
      intro j u v hEq
      exact Subtype.ext (seqVertElem_inj_on_level I u.1 v.1
        (Fin.ext (u.2.trans v.2.symm)) (congrArg Subtype.val hEq))
    have helem_surj : ∀ (j : Fin (2 * I.numTrees)) (x : Fin I.nX)
        (hx : x ∈ (I.trees ⟨j.val / 2, by omega⟩).leaves),
        ∃ v : {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = j.val},
          seqVertElem I v.1 = x := by
      intro j x hx
      have hxl : x ∈ (I.trees ⟨j.val / 2, by omega⟩).leavesList := (PQTree.mem_leaves _ x).mp hx
      let v := seqEncodePos I j ((I.trees ⟨j.val / 2, by omega⟩).leavesList.idxOf x)
        (List.idxOf_lt_length_of_mem hxl)
      refine ⟨⟨v, congrArg Fin.val (seqVertLevel_encodePos I j _ _)⟩, ?_⟩
      rw [seqVertElem_encodePos]
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hxl)
    have htree_cons : ∀ (j : Fin (2 * I.numTrees))
        (σj : LinearOrder {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = j.val}),
        (∀ B ∈ (seqLevelTree I j).constraintSets,
          ∀ (x y z : {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = j.val}),
            x.1 ∈ B → y.1 ∈ B → σj.le x z → σj.le z y → z.1 ∈ B) ↔
        ∀ A ∈ (if j.val % 2 = 0 then (pqToTwoLaminar (I.trees ⟨j.val / 2, by omega⟩)).1
            else (pqToTwoLaminar (I.trees ⟨j.val / 2, by omega⟩)).2).constraintSets,
          IsConsecutiveList ((linearOrderToList σj).map fun v ↦ seqVertElem I v.1) A := by
      intro j σj
      set T := I.trees ⟨j.val / 2, by omega⟩
      set raw := if j.val % 2 = 0 then (pqToTwoLaminar T).1 else (pqToTwoLaminar T).2
      have hraw_leaves : raw.leavesList = T.leavesList := by
        dsimp only [raw]; split_ifs
        · exact (leavesList_pqToTwoLaminar T).1
        · exact (leavesList_pqToTwoLaminar T).2
      have hcons_list : ∀ (A : Finset (Fin I.nX)),
          IsConsecutiveList ((linearOrderToList σj).map fun v ↦ seqVertElem I v.1) A ↔
          ∀ (x y z : {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = j.val}),
            seqVertElem I x.1 ∈ A → seqVertElem I y.1 ∈ A →
            σj.le x z → σj.le z y → seqVertElem I z.1 ∈ A := by
        intro A
        rw [isConsecutiveList_iff]
        constructor
        · intro h x y z hxA hyA hxz hzy
          obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem (mem_linearOrderToList σj x)
          obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem (mem_linearOrderToList σj y)
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (mem_linearOrderToList σj z)
          have hpr : p ≤ r := (linearOrderToList_getElem_le_iff σj hp hr).mp hxz
          have hrq : r ≤ q := (linearOrderToList_getElem_le_iff σj hr hq).mp hzy
          have := h p r q (by simp [hp]) (by simp [hr]) (by simp [hq]) hpr hrq
            (by simpa using hxA) (by simpa using hyA)
          simpa using this
        · intro h p r q hp hr hq hpr hrq hpA hqA
          simp only [List.length_map] at hp hr hq
          simp only [List.getElem_map] at hpA hqA ⊢
          exact h _ _ _ hpA hqA ((linearOrderToList_getElem_le_iff σj hp hr).mpr hpr)
            ((linearOrderToList_getElem_le_iff σj hr hq).mpr hrq)
      by_cases h0 : 0 < seqTotalVerts I
      · let enc : Fin I.nX → Fin (seqTotalVerts I) := fun x ↦
          if hx : x ∈ T.leavesList then
            seqEncodePos I j (T.leavesList.idxOf x) (List.idxOf_lt_length_of_mem hx)
          else ⟨0, h0⟩
        have henc_elem : ∀ (x : Fin I.nX) (hx : x ∈ T.leavesList),
            seqVertElem I (enc x) = x ∧ seqVertLevel I (enc x) = j := by
          intro x hx
          dsimp only [enc]
          simp only [hx, ↓reduceDIte, seqVertElem_encodePos, seqVertLevel_encodePos]
          exact ⟨List.getElem_idxOf (List.idxOf_lt_length_of_mem hx), trivial⟩
        have hmem_img : ∀ (A : Finset (Fin I.nX)),
            (∀ x ∈ A, x ∈ T.leavesList) →
            ∀ (v : {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = j.val}),
              v.1 ∈ A.image enc ↔ seqVertElem I v.1 ∈ A := by
          intro A hAT v
          rw [Finset.mem_image]
          constructor
          · rintro ⟨x, hxA, hxv⟩
            rw [← hxv, (henc_elem x (hAT x hxA)).1]
            exact hxA
          · intro hvA
            refine ⟨seqVertElem I v.1, hvA, ?_⟩
            have hmem := hAT _ hvA
            refine seqVertElem_inj_on_level I _ v.1 ?_ ?_
            · rw [(henc_elem _ hmem).2]; exact (Fin.ext v.2).symm
            · exact (henc_elem _ hmem).1
        have htree_eq : (seqLevelTree I j).constraintSets =
            (raw.map enc).constraintSets := by
          unfold seqLevelTree
          simp only [h0, ↓reduceDIte]
          rfl
        rw [htree_eq]
        constructor
        · intro h B hB
          rw [hcons_list]
          have hB_sub : ∀ x ∈ B, x ∈ T.leavesList := fun x hx ↦ by
            have := LaminarTree.subset_leaves_of_mem_constraintSets raw B hB hx
            rwa [LaminarTree.mem_leaves, hraw_leaves] at this
          have hB_img : B.image enc ∈ (raw.map enc).constraintSets :=
            (LaminarTree.mem_constraintSets_map_iff enc raw _).mpr ⟨B, hB, rfl⟩
          intro x y z hxB hyB hxz hzy
          exact (hmem_img B hB_sub z).mp (h (B.image enc) hB_img x y z
            ((hmem_img B hB_sub x).mpr hxB) ((hmem_img B hB_sub y).mpr hyB) hxz hzy)
        · intro h B hB x y z hxB hyB hxz hzy
          obtain ⟨A, hA, rfl⟩ := (LaminarTree.mem_constraintSets_map_iff enc raw B).mp hB
          have hA_sub : ∀ w ∈ A, w ∈ T.leavesList := fun w hw ↦ by
            have := LaminarTree.subset_leaves_of_mem_constraintSets raw A hA hw
            rwa [LaminarTree.mem_leaves, hraw_leaves] at this
          have hA_cons := (hcons_list A).mp (h A hA)
          exact (hmem_img A hA_sub z).mpr (hA_cons x y z
            ((hmem_img A hA_sub x).mp hxB) ((hmem_img A hA_sub y).mp hyB) hxz hzy)
      · have hno_v : ∀ v : Fin (seqTotalVerts I), False :=
          fun v ↦ h0 (Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt)
        constructor
        · intro _ A _
          rw [hcons_list]; intro x; exact False.elim (hno_v x.1)
        · intro _ _ _ x; exact False.elim (hno_v x.1)
    constructor
    · -- `(seqPQToTLPNonNull I).IsYes → I.IsYes`
      rintro ⟨σ, hcons, hsat⟩
      dsimp only [seqPQToTLPNonNull] at σ hcons hsat
      -- Lift each level `2 * i` order onto `{x // x ∈ (I.trees i).leaves}`.
      have hbij_even : ∀ (i : Fin I.numTrees),
          ∃ f : {x : Fin I.nX // x ∈ (I.trees i).leaves} →
            {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = (2 * i.val)},
            Function.Injective f ∧ ∀ x, seqVertElem I (f x).1 = x.1 := by
        intro i
        let j : Fin (2 * I.numTrees) := ⟨2 * i.val, by omega⟩
        have hdiv : (⟨j.val / 2, by omega⟩ : Fin I.numTrees) = i :=
          Fin.ext (by dsimp only [j]; omega)
        refine ⟨fun x ↦
          let hxl : x.1 ∈ (I.trees ⟨j.val / 2, by omega⟩).leavesList := by
            rw [hdiv]; exact (PQTree.mem_leaves _ _).mp x.2
          ⟨seqEncodePos I j ((I.trees ⟨j.val / 2, by omega⟩).leavesList.idxOf x.1)
              (List.idxOf_lt_length_of_mem hxl),
            congrArg Fin.val (seqVertLevel_encodePos I j _ _)⟩, ?_, ?_⟩
        · intro x y hEq
          have hv := congrArg (fun p ↦ seqVertElem I p.1) hEq
          dsimp only at hv
          rw [seqVertElem_encodePos, seqVertElem_encodePos,
            List.getElem_idxOf _, List.getElem_idxOf _] at hv
          exact Subtype.ext hv
        · intro x
          dsimp only
          rw [seqVertElem_encodePos, List.getElem_idxOf _]
      have hadj_elem : ∀ (j : Fin (2 * I.numTrees)) (hj : j.val + 1 < 2 * I.numTrees)
          (u₁ u₂ : {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = j.val})
          (v₁ v₂ : {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = j.val + 1}),
          seqVertElem I u₁.1 = seqVertElem I v₁.1 →
          seqVertElem I u₂.1 = seqVertElem I v₂.1 →
          ((σ j).le u₁ u₂ ↔ (σ ⟨j.val + 1, hj⟩).le v₁ v₂) := by
        intro j hj u₁ u₂ v₁ v₂ he1 he2
        by_cases hu : u₁ = u₂
        · subst hu
          have hv : v₁ = v₂ := Subtype.ext (seqVertElem_inj_on_level I v₁.1 v₂.1
            (Fin.ext (v₁.2.trans v₂.2.symm)) (he1.symm.trans he2))
          subst hv
          exact ⟨fun _ ↦ (σ ⟨j.val + 1, hj⟩).le_refl _, fun _ ↦ (σ j).le_refl _⟩
        · have hv : v₁ ≠ v₂ := fun h ↦ hu (Subtype.ext (seqVertElem_inj_on_level I u₁.1 u₂.1
            (Fin.ext (u₁.2.trans u₂.2.symm))
            (he1.trans ((congrArg (fun p ↦ seqVertElem I p.1) h).trans he2.symm))))
          have hadj1 : (u₁.1, v₁.1) ∈ seqAllEdges I ∨ (v₁.1, u₁.1) ∈ seqAllEdges I :=
            Or.inl ((mem_seqAllEdges_iff I u₁.1 v₁.1).mpr ⟨by rw [u₁.2, v₁.2], he1⟩)
          have hadj2 : (u₂.1, v₂.1) ∈ seqAllEdges I ∨ (v₂.1, u₂.1) ∈ seqAllEdges I :=
            Or.inl ((mem_seqAllEdges_iff I u₂.1 v₂.1).mpr ⟨by rw [u₂.2, v₂.2], he2⟩)
          have hlt := hcons j hj u₁ u₂ v₁ v₂ hadj1 hadj2 hu hv
          constructor
          · intro hle
            exact @le_of_lt _ (σ ⟨j.val + 1, hj⟩).toPreorder _ _
              (hlt.mp (@lt_of_le_of_ne _ (σ j).toPartialOrder _ _ hle hu))
          · intro hle
            exact @le_of_lt _ (σ j).toPreorder _ _
              (hlt.mpr (@lt_of_le_of_ne _ (σ ⟨j.val + 1, hj⟩).toPartialOrder _ _ hle hv))
      let τ : (i : Fin I.numTrees) → LinearOrder {x : Fin I.nX // x ∈ (I.trees i).leaves} :=
        fun i ↦ @linearOrderOfInj _ _ (σ ⟨2 * i.val, by omega⟩)
          (hbij_even i).choose (hbij_even i).choose_spec.1
      refine ⟨τ, ?_, ?_⟩
      · intro i
        let j0 : Fin (2 * I.numTrees) := ⟨2 * i.val, by omega⟩
        let j1 : Fin (2 * I.numTrees) := ⟨2 * i.val + 1, by omega⟩
        have hdiv0 : (⟨j0.val / 2, by omega⟩ : Fin I.numTrees) = i :=
          Fin.ext (by dsimp only [j0]; omega)
        have hdiv1 : (⟨j1.val / 2, by omega⟩ : Fin I.numTrees) = i :=
          Fin.ext (by dsimp only [j1]; omega)
        let l0 := (linearOrderToList (σ j0)).map fun v ↦ seqVertElem I v.1
        let l1 := (linearOrderToList (σ j1)).map fun v ↦ seqVertElem I v.1
        let lτ := (linearOrderToList (τ i)).map Subtype.val
        let f := (hbij_even i).choose
        have hf_inj := (hbij_even i).choose_spec.1
        have hf_elem := (hbij_even i).choose_spec.2
        have hperm0 : l0.Perm (I.trees i).leavesList := by
          have hnd0 : l0.Nodup := by
            refine List.Nodup.map_on (fun u _ v _ hEq ↦ ?_) (nodup_linearOrderToList (σ j0))
            exact Subtype.ext (seqVertElem_inj_on_level I u.1 v.1
              (Fin.ext (u.2.trans v.2.symm)) hEq)
          refine (List.perm_ext_iff_of_nodup hnd0
            ((PQTree.wellFormed_iff _).mp (I.trees_wf i)).1).mpr fun x ↦ ?_
          rw [List.mem_map]
          constructor
          · rintro ⟨v, _, rfl⟩
            have hm := hmem_elem j0 v
            rw [hdiv0, PQTree.mem_leaves] at hm
            exact hm
          · intro hx
            obtain ⟨v, hv⟩ := helem_surj j0 x (by rw [hdiv0, PQTree.mem_leaves]; exact hx)
            exact ⟨v, mem_linearOrderToList (σ j0) v, hv⟩
        have hmap_eq : ∀ (x y : {x : Fin I.nX // x ∈ (I.trees i).leaves})
            (u v : {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = j0.val}),
            seqVertElem I u.1 = x.1 → seqVertElem I v.1 = y.1 →
            ((τ i).le x y ↔ (σ j0).le u v) := by
          intro x y u v hu hv
          have hfu : f x = u := Subtype.ext (seqVertElem_inj_on_level I (f x).1 u.1
            (Fin.ext ((f x).2.trans u.2.symm)) ((hf_elem x).trans hu.symm))
          have hfv : f y = v := Subtype.ext (seqVertElem_inj_on_level I (f y).1 v.1
            (Fin.ext ((f y).2.trans v.2.symm)) ((hf_elem y).trans hv.symm))
          rw [← hfu, ← hfv]
          exact @linearOrderOfInj_le_iff _ _ (σ j0) f hf_inj x y
        have hlτ_eq_l0 : lτ = l0 := by
          let g : {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = j0.val} →
              {x : Fin I.nX // x ∈ (I.trees i).leaves} := fun v ↦
            ⟨seqVertElem I v.1, by have hm := hmem_elem j0 v; rwa [hdiv0] at hm⟩
          have hpw : ((linearOrderToList (σ j0)).map g).Pairwise (τ i).lt := by
            rw [List.pairwise_map]
            refine (pairwise_lt_linearOrderToList (σ j0)).imp fun {u v} hlt ↦ ?_
            have hle := (hmap_eq (g u) (g v) u v rfl rfl).mpr
              (@le_of_lt _ (σ j0).toPreorder _ _ hlt)
            have hne : g u ≠ g v := fun h ↦
              (@ne_of_lt _ (σ j0).toPreorder _ _ hlt) (Subtype.ext
                (seqVertElem_inj_on_level I u.1 v.1 (Fin.ext (u.2.trans v.2.symm))
                  (congrArg Subtype.val h)))
            exact @lt_of_le_of_ne _ (τ i).toPartialOrder _ _ hle hne
          have hcov : ∀ x, x ∈ (linearOrderToList (σ j0)).map g := fun x ↦
            List.mem_map.mpr ⟨f x, mem_linearOrderToList (σ j0) (f x), Subtype.ext (hf_elem x)⟩
          have heq_m := eq_of_pairwise_lt_of_mem_iff (τ i) (pairwise_lt_linearOrderToList (τ i))
            hpw fun x ↦ ⟨fun _ ↦ hcov x, fun _ ↦ mem_linearOrderToList (τ i) x⟩
          have hm0 : ((linearOrderToList (σ j0)).map g).map Subtype.val = l0 := by
            rw [List.map_map]; rfl
          rw [← hm0, ← heq_m]
        have hl0_eq_l1 : l0 = l1 := by
          let g1 : {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = j1.val} →
              {x : Fin I.nX // x ∈ (I.trees i).leaves} := fun v ↦
            ⟨seqVertElem I v.1, by have hm := hmem_elem j1 v; rwa [hdiv1] at hm⟩
          have hpw : ((linearOrderToList (σ j1)).map g1).Pairwise (τ i).lt := by
            rw [List.pairwise_map]
            refine (pairwise_lt_linearOrderToList (σ j1)).imp fun {v₁ v₂} hlt ↦ ?_
            have hle1 : (σ j1).le v₁ v₂ := @le_of_lt _ (σ j1).toPreorder _ _ hlt
            have hle0 : (σ j0).le (f (g1 v₁)) (f (g1 v₂)) :=
              (hadj_elem j0 (by dsimp only [j0]; omega) (f (g1 v₁)) (f (g1 v₂)) v₁ v₂
                (hf_elem (g1 v₁)) (hf_elem (g1 v₂))).mpr hle1
            have hle_τ : (τ i).le (g1 v₁) (g1 v₂) :=
              (@linearOrderOfInj_le_iff _ _ (σ j0) f hf_inj (g1 v₁) (g1 v₂)).mpr hle0
            have hne : g1 v₁ ≠ g1 v₂ := fun h ↦
              (@ne_of_lt _ (σ j1).toPreorder _ _ hlt) (Subtype.ext
                (seqVertElem_inj_on_level I v₁.1 v₂.1 (Fin.ext (v₁.2.trans v₂.2.symm))
                  (congrArg Subtype.val h)))
            exact @lt_of_le_of_ne _ (τ i).toPartialOrder _ _ hle_τ hne
          have hcov : ∀ x, x ∈ (linearOrderToList (σ j1)).map g1 := fun x ↦ by
            rw [List.mem_map]
            obtain ⟨v, hv⟩ := helem_surj j1 x.1 (by rw [hdiv1]; exact x.2)
            exact ⟨v, mem_linearOrderToList (σ j1) v, Subtype.ext hv⟩
          have heq_m := eq_of_pairwise_lt_of_mem_iff (τ i) (pairwise_lt_linearOrderToList (τ i))
            hpw fun x ↦ ⟨fun _ ↦ hcov x, fun _ ↦ mem_linearOrderToList (τ i) x⟩
          have hm1 : ((linearOrderToList (σ j1)).map g1).map Subtype.val = l1 := by
            rw [List.map_map]; rfl
          rw [← hlτ_eq_l0, ← hm1, ← heq_m]
        rw [pqToTwoLaminar_represents_iff (I.trees i) (I.trees_wf i) (hno_null i)]
        refine ⟨?_, ?_, ?_⟩
        · change lτ.Perm _; exact hlτ_eq_l0.symm ▸ hperm0
        · have h0 := (htree_cons j0 (σ j0)).mp (hsat j0)
          have hm0 : j0.val % 2 = 0 := by dsimp only [j0]; omega
          simp only [hm0, ↓reduceIte, hdiv0] at h0
          change ∀ A ∈ _, IsConsecutiveList lτ A
          exact hlτ_eq_l0.symm ▸ h0
        · have h1 := (htree_cons j1 (σ j1)).mp (hsat j1)
          have hm1 : ¬ j1.val % 2 = 0 := by dsimp only [j1]; omega
          simp only [hm1, ↓reduceIte, hdiv1] at h1
          change ∀ A ∈ _, IsConsecutiveList lτ A
          exact (hlτ_eq_l0.trans hl0_eq_l1).symm ▸ h1
      · intro i hi x y hx1 hx2 hy1 hy2
        let j0 : Fin (2 * I.numTrees) := ⟨2 * i.val, by omega⟩
        let j1 : Fin (2 * I.numTrees) := ⟨2 * i.val + 1, by omega⟩
        let j2 : Fin (2 * I.numTrees) := ⟨2 * (i.val + 1), by omega⟩
        have hdiv1 : (⟨j1.val / 2, by omega⟩ : Fin I.numTrees) = i :=
          Fin.ext (by dsimp only [j1]; omega)
        obtain ⟨vx1, hvx1⟩ := helem_surj j1 x (by rw [hdiv1]; exact hx1)
        obtain ⟨vy1, hvy1⟩ := helem_surj j1 y (by rw [hdiv1]; exact hy1)
        have hstep1 := hadj_elem j0 (by dsimp only [j0]; omega)
          ((hbij_even i).choose ⟨x, hx1⟩) ((hbij_even i).choose ⟨y, hy1⟩) vx1 vy1
          (((hbij_even i).choose_spec.2 ⟨x, hx1⟩).trans hvx1.symm)
          (((hbij_even i).choose_spec.2 ⟨y, hy1⟩).trans hvy1.symm)
        have hstep2 := hadj_elem j1 (by dsimp only [j1]; omega)
          vx1 vy1 ((hbij_even ⟨i.val + 1, hi⟩).choose ⟨x, hx2⟩)
          ((hbij_even ⟨i.val + 1, hi⟩).choose ⟨y, hy2⟩)
          (hvx1.trans ((hbij_even ⟨i.val + 1, hi⟩).choose_spec.2 ⟨x, hx2⟩).symm)
          (hvy1.trans ((hbij_even ⟨i.val + 1, hi⟩).choose_spec.2 ⟨y, hy2⟩).symm)
        exact Iff.trans
          (@linearOrderOfInj_le_iff _ _ (σ j0) (hbij_even i).choose
            (hbij_even i).choose_spec.1 ⟨x, hx1⟩ ⟨y, hy1⟩)
          (Iff.trans (hstep1.trans hstep2)
            (@linearOrderOfInj_le_iff _ _ (σ j2) (hbij_even ⟨i.val + 1, hi⟩).choose
              (hbij_even ⟨i.val + 1, hi⟩).choose_spec.1 ⟨x, hx2⟩ ⟨y, hy2⟩).symm)
    · -- `I.IsYes → (seqPQToTLPNonNull I).IsYes`
      rintro ⟨τ, hrep, hadj⟩
      let σ : (j : Fin (seqPQToTLPNonNull I).numLevels) →
          LinearOrder {v : Fin (seqPQToTLPNonNull I).numVerts //
            ((seqPQToTLPNonNull I).level v).val = j.val} := fun j ↦
        have hj : j.val < 2 * I.numTrees := j.isLt
        @linearOrderOfInj _ _ (τ ⟨j.val / 2, by omega⟩) (toElem j) (helem_bij j)
      have htree_lt_eq : ∀ (i₁ i₂ : Fin I.numTrees) (hi : i₁ = i₂)
          (x₁ y₁ x₂ y₂ : Fin I.nX) (hx : x₁ = x₂) (hy : y₁ = y₂)
          (hx1 : x₁ ∈ (I.trees i₁).leaves) (hy1 : y₁ ∈ (I.trees i₁).leaves)
          (hx2 : x₂ ∈ (I.trees i₂).leaves) (hy2 : y₂ ∈ (I.trees i₂).leaves),
          (τ i₁).lt ⟨x₁, hx1⟩ ⟨y₁, hy1⟩ ↔ (τ i₂).lt ⟨x₂, hx2⟩ ⟨y₂, hy2⟩ := by
        rintro i₁ _ rfl x₁ y₁ _ _ rfl rfl hx1 hy1 hx2 hy2; rfl
      have htree_le_eq : ∀ (i₁ i₂ : Fin I.numTrees) (hi : i₁ = i₂)
          (x₁ y₁ x₂ y₂ : Fin I.nX) (hx : x₁ = x₂) (hy : y₁ = y₂)
          (hx1 : x₁ ∈ (I.trees i₁).leaves) (hy1 : y₁ ∈ (I.trees i₁).leaves)
          (hx2 : x₂ ∈ (I.trees i₂).leaves) (hy2 : y₂ ∈ (I.trees i₂).leaves),
          (τ i₁).le ⟨x₁, hx1⟩ ⟨y₁, hy1⟩ ↔ (τ i₂).le ⟨x₂, hx2⟩ ⟨y₂, hy2⟩ := by
        rintro i₁ _ rfl x₁ y₁ _ _ rfl rfl hx1 hy1 hx2 hy2; rfl
      refine ⟨σ, ?_, ?_⟩
      · dsimp only [seqPQToTLPNonNull, σ]
        intro j hj a u b v hab huv _ _
        have hab' : seqVertElem I a.1 = seqVertElem I b.1 := by
          rcases hab with h | h
          · exact ((mem_seqAllEdges_iff I a.1 b.1).mp h).2
          · exfalso
            have hlv := ((mem_seqAllEdges_iff I b.1 a.1).mp h).1
            have ha2 : (seqVertLevel I a.1).val = j.val := a.2
            have hb2 : (seqVertLevel I b.1).val = j.val + 1 := b.2
            omega
        have huv' : seqVertElem I u.1 = seqVertElem I v.1 := by
          rcases huv with h | h
          · exact ((mem_seqAllEdges_iff I u.1 v.1).mp h).2
          · exfalso
            have hlv := ((mem_seqAllEdges_iff I v.1 u.1).mp h).1
            have hu2 : (seqVertLevel I u.1).val = j.val := u.2
            have hv2 : (seqVertLevel I v.1).val = j.val + 1 := v.2
            omega
        have hlt_a := @linearOrderOfInj_lt_iff _ _ (τ ⟨j.val / 2, by omega⟩)
          (toElem j) (helem_bij j) a u
        have hlt_b := @linearOrderOfInj_lt_iff _ _ (τ ⟨(j.val + 1) / 2, by omega⟩)
          (toElem ⟨j.val + 1, hj⟩) (helem_bij ⟨j.val + 1, hj⟩) b v
        refine Iff.trans hlt_a (Iff.trans ?_ hlt_b.symm)
        by_cases hm : j.val % 2 = 0
        · exact htree_lt_eq ⟨j.val / 2, by omega⟩ ⟨(j.val + 1) / 2, by omega⟩
            (Fin.ext (by dsimp only; omega)) _ _ _ _ hab' huv' _ _ _ _
        · have hhi : j.val / 2 + 1 < I.numTrees := by omega
          have hdiv : (⟨j.val / 2 + 1, hhi⟩ : Fin I.numTrees) =
              ⟨(j.val + 1) / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hba : seqVertElem I a.1 ∈ (I.trees ⟨j.val / 2 + 1, hhi⟩).leaves := by
            rw [hdiv, hab']; exact hmem_elem ⟨j.val + 1, hj⟩ b
          have hvu : seqVertElem I u.1 ∈ (I.trees ⟨j.val / 2 + 1, hhi⟩).leaves := by
            rw [hdiv, huv']; exact hmem_elem ⟨j.val + 1, hj⟩ v
          have hle1 := (hadj ⟨j.val / 2, by omega⟩ hhi _ _
            (hmem_elem j a) hba (hmem_elem j u) hvu).trans
            (htree_le_eq _ _ hdiv _ _ _ _ hab' huv' hba hvu
              (hmem_elem ⟨j.val + 1, hj⟩ b) (hmem_elem ⟨j.val + 1, hj⟩ v))
          have hle2 := (hadj ⟨j.val / 2, by omega⟩ hhi _ _
            (hmem_elem j u) hvu (hmem_elem j a) hba).trans
            (htree_le_eq _ _ hdiv _ _ _ _ huv' hab' hvu hba
              (hmem_elem ⟨j.val + 1, hj⟩ v) (hmem_elem ⟨j.val + 1, hj⟩ b))
          rw [@lt_iff_le_not_ge _ (τ ⟨j.val / 2, by omega⟩).toPreorder,
            @lt_iff_le_not_ge _ (τ ⟨(j.val + 1) / 2, by omega⟩).toPreorder]
          exact and_congr hle1 (not_congr hle2)
      · dsimp only [seqPQToTLPNonNull, σ]
        intro j
        set σj : LinearOrder {v : Fin (seqTotalVerts I) // (seqVertLevel I v).val = j.val} :=
          @linearOrderOfInj _ _ (τ ⟨j.val / 2, by omega⟩) (toElem j) (helem_bij j)
        refine (htree_cons j σj).mpr ?_
        set i : Fin I.numTrees := ⟨j.val / 2, by omega⟩
        have hlist_eq : (linearOrderToList σj).map (fun v ↦ seqVertElem I v.1) =
            (linearOrderToList (τ i)).map Subtype.val := by
          have hpw : ((linearOrderToList σj).map (toElem j)).Pairwise (τ i).lt := by
            rw [List.pairwise_map]
            exact (pairwise_lt_linearOrderToList σj).imp fun hlt ↦
              (@linearOrderOfInj_lt_iff _ _ (τ i) (toElem j) (helem_bij j) _ _).mp hlt
          have hcov : ∀ x : {x : Fin I.nX // x ∈ (I.trees i).leaves},
              x ∈ (linearOrderToList σj).map (toElem j) := by
            intro x
            rw [List.mem_map]
            obtain ⟨v, hv⟩ := helem_surj j x.1 x.2
            exact ⟨v, mem_linearOrderToList σj v, Subtype.ext hv⟩
          have heq := eq_of_pairwise_lt_of_mem_iff (τ i) hpw (pairwise_lt_linearOrderToList (τ i))
            fun x ↦ ⟨fun _ ↦ mem_linearOrderToList (τ i) x, fun _ ↦ hcov x⟩
          have hm : ((linearOrderToList σj).map (toElem j)).map Subtype.val =
              (linearOrderToList σj).map fun v ↦ seqVertElem I v.1 := by
            rw [List.map_map]; rfl
          rw [← hm, heq]
        rw [hlist_eq]
        have hrep_i := (pqToTwoLaminar_represents_iff (I.trees i) (I.trees_wf i) (hno_null i)
          ((linearOrderToList (τ i)).map Subtype.val)).mp (hrep i)
        split_ifs
        · exact hrep_i.2.1
        · exact hrep_i.2.2

/-- **Lemma (`lem:pqprob2tlp`, `main.tex:434-436`)**: There exists a linear-time reduction from
Sequential PQ-Ordering to proper `𝒯`-Level Planarity. -/
theorem lem_pqprob2tlp (I : SeqPQFin) :
    ((seqPQToTLP I).ret.IsYes ↔ I.IsYes) ∧
    (seqPQToTLP I).ret.size ≤ 35 * (I.size + 1) ∧
    (seqPQToTLP I).time ≤ 12 * (I.size + 1) := by
  rw [seqPQToTLP_ret]
  exact ⟨seqPQToTLP_isYes_iff I, seqPQToTLP_size_le I, seqPQToTLP_time_le I⟩

end Papers.arxiv_2502_16621
