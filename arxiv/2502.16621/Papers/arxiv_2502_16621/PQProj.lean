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

public import Papers.arxiv_2502_16621.PQToSimPQ

import Mathlib.Tactic.Linarith

/-!
# Canonical PQ-Trees, Projection, and List Consecutivity Predicates

This module provides foundational PQ-tree infrastructure for the unconditional quadratic-time
solver of `thm:pqrob2simpq` (`main.tex:486-497`):

1. **Reversal invariance & canonical PQ-trees** (`PQTree.IsCanonical`, `mkP`, `mkQ`, `optMkP`,
   `PQTree.canonicalize`).
2. **Projection (`PQTree.proj`)** and the **Fundamental Projection Theorem**
   (`PQTree.proj_represents_iff`).
3. **List consecutivity predicates** (`NoneIn`, `AllIn`, `EndsWithS`, `ConsecIn`) and their
   decomposition characterizations for Booth–Lueker reduction.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### List Helpers and Reversal Invariance of `PQTree.Represents` -/

/-- `List.Forall₂` on appended lists. -/
theorem forall₂_append_of {α β : Type*} {R : α → β → Prop}
    {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

/-- Reversal of `ls.flatten` equals `(ls.reverse.map List.reverse).flatten`. -/
theorem flatten_map_reverse_eq_reverse_flatten {α : Type*} (ls : List (List α)) :
    (ls.reverse.map List.reverse).flatten = ls.flatten.reverse := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.reverse_append, ih]

/-- Partitioning a list by `p` and `!p` yields a permutation of the original list. -/
theorem perm_filter_append_filter_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p ++ l.filter (fun x ↦ !p x)).Perm l := by
  induction l with
  | nil => exact .nil
  | cons x rest ih =>
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (ih.cons x)
    · simp only [List.filter_cons, hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons x

/-- Every non-null well-formed PQ-tree represents its own `leavesList`. -/
theorem PQTree.represents_leavesList {α : Type*} {T : PQTree α}
    (hnn : T = .empty ∨ T.IsNonNullSubtree) : T.Represents T.leavesList := by
  match T with
  | .null =>
    rcases hnn with h | h
    · cases h
    · exact absurd h not_isNonNullSubtree_null
  | .empty => simp only [leavesList_empty]; exact .empty
  | .leaf x => simp only [leavesList_leaf]; exact .leaf x
  | .pNode cs =>
    rcases hnn with h | h
    · cases h
    · rw [isNonNullSubtree_pNode] at h
      have hrep : List.Forall₂ PQTree.Represents cs (cs.map PQTree.leavesList) := by
        rw [List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr fun c hc ↦
          PQTree.represents_leavesList (Or.inr (h.2 c hc))
      simpa only [leavesList_pNode, List.flatMap_def] using
        PQTree.Represents.pNode (List.Perm.refl cs) hrep
  | .qNode cs =>
    rcases hnn with h | h
    · cases h
    · rw [isNonNullSubtree_qNode] at h
      have hrep : List.Forall₂ PQTree.Represents cs (cs.map PQTree.leavesList) := by
        rw [List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr fun c hc ↦
          PQTree.represents_leavesList (Or.inr (h.2 c hc))
      simpa only [leavesList_qNode, List.flatMap_def] using
        PQTree.Represents.qNode (Or.inl rfl) hrep
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `PQTree.Represents` is closed under list reversal. -/
theorem PQTree.Represents.reverse {α : Type*} {T : PQTree α} {l : List α}
    (h : T.Represents l) : T.Represents l.reverse := by
  cases h with
  | empty => exact .empty
  | leaf x => exact .leaf x
  | @pNode cs cs' ls hperm hrep =>
    have hrev : ∀ {as : List (PQTree α)} {bs : List (List α)},
        (∀ c ∈ as, sizeOf c < sizeOf (PQTree.pNode cs)) →
        List.Forall₂ PQTree.Represents as bs →
        List.Forall₂ PQTree.Represents as.reverse (bs.reverse.map List.reverse) := by
      intro as bs hsz hr
      induction hr with
      | nil => exact .nil
      | @cons c a as' bs' hca _ ih =>
        have hc : sizeOf c < sizeOf (PQTree.pNode cs) := hsz c List.mem_cons_self
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
        exact forall₂_append_of (ih fun c' hc' ↦ hsz c' (List.mem_cons_of_mem _ hc'))
          (.cons hca.reverse .nil)
    have hrep' := hrev (fun c hc ↦ by
      have hc' : c ∈ cs := hperm.subset hc
      have hlt := List.sizeOf_lt_of_mem hc'
      simp only [PQTree.pNode.sizeOf_spec]; omega) hrep
    rw [← flatten_map_reverse_eq_reverse_flatten]
    exact .pNode ((List.reverse_perm cs').trans hperm) hrep'
  | @qNode cs cs' ls hdir hrep =>
    have hperm : cs'.Perm cs := by
      rcases hdir with rfl | rfl
      · exact List.Perm.refl _
      · exact List.reverse_perm cs
    have hrev : ∀ {as : List (PQTree α)} {bs : List (List α)},
        (∀ c ∈ as, sizeOf c < sizeOf (PQTree.qNode cs)) →
        List.Forall₂ PQTree.Represents as bs →
        List.Forall₂ PQTree.Represents as.reverse (bs.reverse.map List.reverse) := by
      intro as bs hsz hr
      induction hr with
      | nil => exact .nil
      | @cons c a as' bs' hca _ ih =>
        have hc : sizeOf c < sizeOf (PQTree.qNode cs) := hsz c List.mem_cons_self
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
        exact forall₂_append_of (ih fun c' hc' ↦ hsz c' (List.mem_cons_of_mem _ hc'))
          (.cons hca.reverse .nil)
    have hrep' := hrev (fun c hc ↦ by
      have hc' : c ∈ cs := hperm.subset hc
      have hlt := List.sizeOf_lt_of_mem hc'
      simp only [PQTree.qNode.sizeOf_spec]; omega) hrep
    have hdir' : cs'.reverse = cs ∨ cs'.reverse = cs.reverse := by
      rcases hdir with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (List.reverse_reverse cs)
    rw [← flatten_map_reverse_eq_reverse_flatten]
    exact .qNode hdir' hrep'
termination_by sizeOf T
decreasing_by
  all_goals
    simp only [PQTree.pNode.sizeOf_spec, PQTree.qNode.sizeOf_spec] at hc ⊢
    exact hc

/-- Reversal equivalence for `PQTree.Represents`. -/
theorem PQTree.represents_reverse_iff {α : Type*} (T : PQTree α) (l : List α) :
    T.Represents l.reverse ↔ T.Represents l :=
  ⟨fun h ↦ List.reverse_reverse l ▸ h.reverse, PQTree.Represents.reverse⟩

/-- Every list represented by an `IsNonNullSubtree` PQ-tree is nonempty. -/
theorem PQTree.Represents.ne_nil {α : Type*} {T : PQTree α} {l : List α}
    (hnn : T.IsNonNullSubtree) (hrep : T.Represents l) : l ≠ [] := by
  intro hnil
  have hperm := hrep.perm_leavesList
  rw [hnil] at hperm
  have hlen : 0 < T.leavesList.length := PQTree.length_leavesList_pos_of_isNonNullSubtree T hnn
  have heq : T.leavesList = [] := hperm.nil_eq.symm
  rw [heq] at hlen
  exact Nat.not_lt_zero 0 hlen

/-! ### Canonical PQ-Trees and Smart Constructors -/

/-- A non-null, non-empty PQ-tree is canonical if every P-node has at least 2 children and every
Q-node has at least 3 children, recursively. -/
def PQTree.IsCanonicalSubtree {α : Type*} : PQTree α → Prop
  | .null => False
  | .empty => False
  | .leaf _ => True
  | .pNode cs => 2 ≤ cs.length ∧ ∀ c ∈ cs, PQTree.IsCanonicalSubtree c
  | .qNode cs => 3 ≤ cs.length ∧ ∀ c ∈ cs, PQTree.IsCanonicalSubtree c
termination_by t => sizeOf t
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Characterization of `IsCanonicalSubtree` on `leaf`. -/
@[simp] theorem PQTree.isCanonicalSubtree_leaf {α : Type*} (x : α) :
    (PQTree.leaf x).IsCanonicalSubtree := by unfold IsCanonicalSubtree; trivial

/-- Characterization of `IsCanonicalSubtree` on `null`. -/
@[simp] theorem PQTree.not_isCanonicalSubtree_null {α : Type*} :
    ¬ (PQTree.null : PQTree α).IsCanonicalSubtree := by unfold IsCanonicalSubtree; exact id

/-- Characterization of `IsCanonicalSubtree` on `empty`. -/
@[simp] theorem PQTree.not_isCanonicalSubtree_empty {α : Type*} :
    ¬ (PQTree.empty : PQTree α).IsCanonicalSubtree := by unfold IsCanonicalSubtree; exact id

/-- Characterization of `IsCanonicalSubtree` on `pNode`. -/
theorem PQTree.isCanonicalSubtree_pNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.pNode cs).IsCanonicalSubtree ↔ 2 ≤ cs.length ∧ ∀ c ∈ cs, c.IsCanonicalSubtree := by
  rw [IsCanonicalSubtree]

/-- Characterization of `IsCanonicalSubtree` on `qNode`. -/
theorem PQTree.isCanonicalSubtree_qNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.qNode cs).IsCanonicalSubtree ↔ 3 ≤ cs.length ∧ ∀ c ∈ cs, c.IsCanonicalSubtree := by
  rw [IsCanonicalSubtree]

/-- Every canonical subtree is a non-null subtree. -/
theorem PQTree.IsCanonicalSubtree.isNonNullSubtree {α : Type*} {T : PQTree α}
    (h : T.IsCanonicalSubtree) : T.IsNonNullSubtree := by
  match T with
  | .null => exact absurd h not_isCanonicalSubtree_null
  | .empty => exact absurd h not_isCanonicalSubtree_empty
  | .leaf _ => exact isNonNullSubtree_leaf _
  | .pNode cs =>
    rw [isCanonicalSubtree_pNode] at h
    rw [isNonNullSubtree_pNode]
    exact ⟨by intro hnil; subst hnil; simp at h, fun c hc ↦ (h.2 c hc).isNonNullSubtree⟩
  | .qNode cs =>
    rw [isCanonicalSubtree_qNode] at h
    rw [isNonNullSubtree_qNode]
    exact ⟨by intro hnil; subst hnil; simp at h, fun c hc ↦ (h.2 c hc).isNonNullSubtree⟩
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Full canonicality of a PQ-tree: duplicate-free leaves, and either `null`, `empty`, or a
canonical subtree. -/
def PQTree.IsCanonical {α : Type*} (T : PQTree α) : Prop :=
  T.leavesList.Nodup ∧ (T = .null ∨ T = .empty ∨ T.IsCanonicalSubtree)

/-- Characterization of `PQTree.IsCanonical`. -/
theorem PQTree.isCanonical_iff {α : Type*} (T : PQTree α) :
    T.IsCanonical ↔ T.leavesList.Nodup ∧ (T = .null ∨ T = .empty ∨ T.IsCanonicalSubtree) := Iff.rfl

/-- Every canonical PQ-tree is well-formed. -/
theorem PQTree.IsCanonical.wellFormed {α : Type*} {T : PQTree α} (h : T.IsCanonical) :
    T.WellFormed := by
  rw [PQTree.wellFormed_iff]
  exact ⟨h.1, h.2.imp_right fun h' ↦ h'.imp_right PQTree.IsCanonicalSubtree.isNonNullSubtree⟩

/-- A canonical subtree satisfies `nodeCount + 1 ≤ 2 * leavesList.length`. -/
theorem PQTree.IsCanonicalSubtree.nodeCount_le {α : Type*} {T : PQTree α}
    (h : T.IsCanonicalSubtree) : T.nodeCount + 1 ≤ 2 * T.leavesList.length := by
  match T with
  | .null => exact absurd h not_isCanonicalSubtree_null
  | .empty => exact absurd h not_isCanonicalSubtree_empty
  | .leaf x => simp
  | .pNode cs =>
    rw [isCanonicalSubtree_pNode] at h
    simp only [nodeCount_pNode, leavesList_pNode, List.length_flatMap]
    have hsum : ∀ (ds : List (PQTree α)),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.pNode cs)) →
        (∀ c ∈ ds, c.IsCanonicalSubtree) →
        (ds.map PQTree.nodeCount).sum + ds.length ≤
          2 * (ds.map fun c ↦ c.leavesList.length).sum := by
      intro ds hsz hcan
      induction ds with
      | nil => simp
      | cons c rest ih =>
        have hc : sizeOf c < sizeOf (PQTree.pNode cs) := hsz c List.mem_cons_self
        have h1 := (hcan c List.mem_cons_self).nodeCount_le
        have h2 := ih (fun c' hc' ↦ hsz c' (List.mem_cons_of_mem _ hc'))
          (fun c' hc' ↦ hcan c' (List.mem_cons_of_mem _ hc'))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    have hle := hsum cs (fun c hc ↦ by
      have hlt := List.sizeOf_lt_of_mem hc; simp only [PQTree.pNode.sizeOf_spec]; omega) h.2
    omega
  | .qNode cs =>
    rw [isCanonicalSubtree_qNode] at h
    simp only [nodeCount_qNode, leavesList_qNode, List.length_flatMap]
    have hsum : ∀ (ds : List (PQTree α)),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.qNode cs)) →
        (∀ c ∈ ds, c.IsCanonicalSubtree) →
        (ds.map PQTree.nodeCount).sum + ds.length ≤
          2 * (ds.map fun c ↦ c.leavesList.length).sum := by
      intro ds hsz hcan
      induction ds with
      | nil => simp
      | cons c rest ih =>
        have hc : sizeOf c < sizeOf (PQTree.qNode cs) := hsz c List.mem_cons_self
        have h1 := (hcan c List.mem_cons_self).nodeCount_le
        have h2 := ih (fun c' hc' ↦ hsz c' (List.mem_cons_of_mem _ hc'))
          (fun c' hc' ↦ hcan c' (List.mem_cons_of_mem _ hc'))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    have hle := hsum cs (fun c hc ↦ by
      have hlt := List.sizeOf_lt_of_mem hc; simp only [PQTree.qNode.sizeOf_spec]; omega) h.2
    omega
termination_by sizeOf T
decreasing_by
  all_goals
    simp only [PQTree.pNode.sizeOf_spec, PQTree.qNode.sizeOf_spec] at hc ⊢
    exact hc

/-- Every canonical PQ-tree has `nodeCount ≤ 2 * leavesList.length + 1`. -/
theorem PQTree.IsCanonical.nodeCount_le {α : Type*} {T : PQTree α} (h : T.IsCanonical) :
    T.nodeCount ≤ 2 * T.leavesList.length + 1 := by
  rcases h.2 with rfl | rfl | hc
  · simp
  · simp
  · have := hc.nodeCount_le; omega

/-- Smart P-node constructor producing canonical trees. -/
def mkP {α : Type*} : List (PQTree α) → PQTree α
  | [] => .empty
  | [c] => c
  | cs => .pNode cs

/-- Smart Q-node constructor producing canonical trees (degree-2 Q-nodes become P-nodes). -/
def mkQ {α : Type*} : List (PQTree α) → PQTree α
  | [] => .empty
  | [c] => c
  | [c₁, c₂] => .pNode [c₁, c₂]
  | cs => .qNode cs

/-- Optional P-node wrapper returning 0 or 1 canonical subtrees. -/
def optMkP {α : Type*} : List (PQTree α) → List (PQTree α)
  | [] => []
  | [c] => [c]
  | cs => [.pNode cs]

/-- `leavesList` of `mkP`. -/
theorem leavesList_mkP {α : Type*} (cs : List (PQTree α)) :
    (mkP cs).leavesList = cs.flatMap PQTree.leavesList := by
  rcases cs with _ | ⟨c, _ | ⟨c₂, rest⟩⟩
  · simp [mkP]
  · simp [mkP]
  · simp [mkP]

/-- `leavesList` of `mkQ`. -/
theorem leavesList_mkQ {α : Type*} (cs : List (PQTree α)) :
    (mkQ cs).leavesList = cs.flatMap PQTree.leavesList := by
  rcases cs with _ | ⟨c, _ | ⟨c₂, _ | ⟨c₃, rest⟩⟩⟩
  · simp [mkQ]
  · simp [mkQ]
  · simp [mkQ]
  · simp [mkQ]

/-- `leavesList` of `optMkP` flattened. -/
theorem flatMap_leavesList_optMkP {α : Type*} (cs : List (PQTree α)) :
    (optMkP cs).flatMap PQTree.leavesList = cs.flatMap PQTree.leavesList := by
  rcases cs with _ | ⟨c, _ | ⟨c₂, rest⟩⟩
  · simp [optMkP]
  · simp [optMkP]
  · simp [optMkP]

/-- `mkP` preserves canonicality on nonempty lists of canonical subtrees. -/
theorem isCanonicalSubtree_mkP {α : Type*} {cs : List (PQTree α)} (hne : cs ≠ [])
    (hcan : ∀ c ∈ cs, c.IsCanonicalSubtree) : (mkP cs).IsCanonicalSubtree := by
  rcases cs with _ | ⟨c, _ | ⟨c₂, rest⟩⟩
  · exact absurd rfl hne
  · exact hcan c List.mem_cons_self
  · simp only [mkP, PQTree.isCanonicalSubtree_pNode, List.length_cons]
    exact ⟨by omega, hcan⟩

/-- `mkQ` preserves canonicality on nonempty lists of canonical subtrees. -/
theorem isCanonicalSubtree_mkQ {α : Type*} {cs : List (PQTree α)} (hne : cs ≠ [])
    (hcan : ∀ c ∈ cs, c.IsCanonicalSubtree) : (mkQ cs).IsCanonicalSubtree := by
  rcases cs with _ | ⟨c, _ | ⟨c₂, _ | ⟨c₃, rest⟩⟩⟩
  · exact absurd rfl hne
  · exact hcan c List.mem_cons_self
  · simp only [mkQ, PQTree.isCanonicalSubtree_pNode, List.length_cons, List.length_nil]
    exact ⟨by omega, hcan⟩
  · simp only [mkQ, PQTree.isCanonicalSubtree_qNode, List.length_cons]
    exact ⟨by omega, hcan⟩

/-- Every element of `optMkP cs` is a canonical subtree when all elements of `cs` are. -/
theorem isCanonicalSubtree_of_mem_optMkP {α : Type*} {cs : List (PQTree α)}
    (hcan : ∀ c ∈ cs, c.IsCanonicalSubtree) :
    ∀ t ∈ optMkP cs, t.IsCanonicalSubtree := by
  rcases cs with _ | ⟨c, _ | ⟨c₂, rest⟩⟩
  · intro t ht; simp [optMkP] at ht
  · intro t ht
    simp only [optMkP, List.mem_singleton] at ht
    subst ht; exact hcan t List.mem_cons_self
  · intro t ht
    simp only [optMkP, List.mem_singleton] at ht
    subst ht
    rw [PQTree.isCanonicalSubtree_pNode]
    exact ⟨by simp, hcan⟩

/-- `optMkP cs` is nonempty whenever `cs` is nonempty. -/
theorem optMkP_length_pos {α : Type*} {cs : List (PQTree α)} (hne : cs ≠ []) :
    1 ≤ (optMkP cs).length := by
  rcases cs with _ | ⟨c, _ | ⟨c₂, rest⟩⟩
  · exact absurd rfl hne
  · simp [optMkP]
  · simp [optMkP]

/-- Representation characterization of `mkP`. -/
theorem represents_mkP_iff {α : Type*} (cs : List (PQTree α)) (l : List α) :
    (mkP cs).Represents l ↔
      ∃ cs' ls, cs'.Perm cs ∧ List.Forall₂ PQTree.Represents cs' ls ∧ l = ls.flatten := by
  rcases cs with _ | ⟨c, _ | ⟨c₂, rest⟩⟩
  · simp only [mkP]
    constructor
    · intro h; cases h; exact ⟨[], [], .nil, .nil, rfl⟩
    · rintro ⟨cs', ls, hp, hrep, rfl⟩
      have hcs' : cs' = [] := hp.symm.nil_eq.symm
      subst hcs'; cases hrep; exact .empty
  · simp only [mkP]
    constructor
    · intro h; exact ⟨[c], [l], List.Perm.refl _, .cons h .nil, by simp⟩
    · rintro ⟨cs', ls, hp, hrep, rfl⟩
      have hcs' : cs' = [c] := List.perm_singleton.mp hp
      subst hcs'
      cases hrep with
      | cons h₁ h₂ => cases h₂; simpa using h₁
  · simp only [mkP]
    constructor
    · intro h
      cases h with
      | pNode hp hrep => exact ⟨_, _, hp, hrep, rfl⟩
    · rintro ⟨cs', ls, hp, hrep, rfl⟩
      exact .pNode hp hrep

/-- Representation characterization of `mkQ`. -/
theorem represents_mkQ_iff {α : Type*} (cs : List (PQTree α)) (l : List α) :
    (mkQ cs).Represents l ↔
      ∃ cs' ls, (cs' = cs ∨ cs' = cs.reverse) ∧
        List.Forall₂ PQTree.Represents cs' ls ∧ l = ls.flatten := by
  rcases cs with _ | ⟨c, _ | ⟨c₂, _ | ⟨c₃, rest⟩⟩⟩
  · simp only [mkQ]
    constructor
    · intro h; cases h; exact ⟨[], [], Or.inl rfl, .nil, rfl⟩
    · rintro ⟨cs', ls, hd, hrep, rfl⟩
      have hcs' : cs' = [] := by rcases hd with rfl | rfl <;> rfl
      subst hcs'; cases hrep; exact .empty
  · simp only [mkQ]
    constructor
    · intro h; exact ⟨[c], [l], Or.inl rfl, .cons h .nil, by simp⟩
    · rintro ⟨cs', ls, hd, hrep, rfl⟩
      have hcs' : cs' = [c] := by rcases hd with rfl | rfl <;> rfl
      subst hcs'
      cases hrep with
      | cons h₁ h₂ => cases h₂; simpa using h₁
  · simp only [mkQ]
    have hperm2 : ∀ cs' : List (PQTree α),
        cs'.Perm [c, c₂] ↔ cs' = [c, c₂] ∨ cs' = [c₂, c] := by
      intro cs'
      constructor
      · intro hp
        have hlen : cs'.length = 2 := hp.length_eq
        rcases cs' with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩
        · simp at hlen
        · simp at hlen
        · have hmem : a ∈ [c, c₂] := hp.subset List.mem_cons_self
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · have hp2 : [b].Perm [c₂] := (List.perm_cons a).mp hp
            have hb : b = c₂ := List.cons.inj (List.perm_singleton.mp hp2) |>.1
            exact Or.inl (by subst hb; rfl)
          · have hp' : [a, b].Perm [a, c] := hp.trans (List.Perm.swap a c [])
            have hp2 : [b].Perm [c] := (List.perm_cons a).mp hp'
            have hb : b = c := List.cons.inj (List.perm_singleton.mp hp2) |>.1
            exact Or.inr (by subst hb; rfl)
        · simp at hlen
      · rintro (rfl | rfl)
        · exact List.Perm.refl _
        · exact List.Perm.swap c c₂ []
    constructor
    · intro h
      cases h with
      | pNode hp hrep => exact ⟨_, _, (hperm2 _).mp hp, hrep, rfl⟩
    · rintro ⟨cs', ls, hd, hrep, rfl⟩
      exact .pNode ((hperm2 cs').mpr hd) hrep
  · simp only [mkQ]
    constructor
    · intro h
      cases h with
      | qNode hd hrep => exact ⟨_, _, hd, hrep, rfl⟩
    · rintro ⟨cs', ls, hd, hrep, rfl⟩
      exact .qNode hd hrep

/-- Characterization of forward representation of `optMkP cs`. -/
theorem exists_forall₂_optMkP_iff {α : Type*} (cs : List (PQTree α)) (l : List α) :
    (∃ ls, List.Forall₂ PQTree.Represents (optMkP cs) ls ∧ l = ls.flatten) ↔
      ∃ cs' ls, cs'.Perm cs ∧ List.Forall₂ PQTree.Represents cs' ls ∧ l = ls.flatten := by
  rcases cs with _ | ⟨c, _ | ⟨c₂, rest⟩⟩
  · simp only [optMkP]
    constructor
    · rintro ⟨ls, hr, rfl⟩; cases hr; exact ⟨[], [], .nil, .nil, rfl⟩
    · rintro ⟨cs', ls, hp, hr, rfl⟩
      have hnil := hp.symm.nil_eq; subst hnil; cases hr; exact ⟨[], .nil, rfl⟩
  · simp only [optMkP]
    constructor
    · rintro ⟨ls, hr, rfl⟩
      cases hr with
      | cons h₁ h₂ => cases h₂; exact ⟨[c], [_], List.Perm.refl _, .cons h₁ .nil, rfl⟩
    · rintro ⟨cs', ls, hp, hr, rfl⟩
      have h1 := List.perm_singleton.mp hp; subst h1
      cases hr with
      | cons h₁ h₂ => cases h₂; exact ⟨[_], .cons h₁ .nil, rfl⟩
  · simp only [optMkP]
    constructor
    · rintro ⟨ls, hr, rfl⟩
      cases hr with
      | cons h₁ h₂ =>
        cases h₂
        cases h₁ with
        | pNode hp hrep => exact ⟨_, _, hp, hrep, by simp⟩
    · rintro ⟨cs', ls, hp, hr, rfl⟩
      exact ⟨[ls.flatten], .cons (.pNode hp hr) .nil, by simp⟩

/-! ### Projection and Canonicalization -/

/-- Predicate checking whether a `PQTree` is `.null` or `.empty`. -/
def PQTree.isEmptyOrNull {α : Type*} : PQTree α → Bool
  | .null => true
  | .empty => true
  | _ => false

/-- Helper: filtering out `.null`/`.empty` trees does not change flattened `leavesList`. -/
private theorem flatMap_leavesList_filter_not_isEmptyOrNull {α : Type*} (ds : List (PQTree α)) :
    (ds.filter fun t ↦ !t.isEmptyOrNull).flatMap PQTree.leavesList =
      ds.flatMap PQTree.leavesList := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    cases d with
    | null =>
      have h : (!PQTree.isEmptyOrNull (PQTree.null : PQTree α)) = false := rfl
      simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
        PQTree.leavesList_null, List.nil_append, ih]
    | empty =>
      have h : (!PQTree.isEmptyOrNull (PQTree.empty : PQTree α)) = false := rfl
      simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
        PQTree.leavesList_empty, List.nil_append, ih]
    | leaf x =>
      have h : (!PQTree.isEmptyOrNull (PQTree.leaf x)) = true := rfl
      simp only [List.filter_cons, h, ↓reduceIte, List.flatMap_cons, ih]
    | pNode cs =>
      have h : (!PQTree.isEmptyOrNull (PQTree.pNode cs)) = true := rfl
      simp only [List.filter_cons, h, ↓reduceIte, List.flatMap_cons, ih]
    | qNode cs =>
      have h : (!PQTree.isEmptyOrNull (PQTree.qNode cs)) = true := rfl
      simp only [List.filter_cons, h, ↓reduceIte, List.flatMap_cons, ih]

/-- Canonicalize any well-formed PQ-tree in linear time. -/
def PQTree.canonicalize {α : Type*} : PQTree α → PQTree α
  | .null => .null
  | .empty => .empty
  | .leaf x => .leaf x
  | .pNode cs =>
    mkP ((cs.map PQTree.canonicalize).filter fun t ↦ !t.isEmptyOrNull)
  | .qNode cs =>
    mkQ ((cs.map PQTree.canonicalize).filter fun t ↦ !t.isEmptyOrNull)
termination_by t => sizeOf t
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Projection of a PQ-tree onto leaves satisfying `p : α → Bool`. -/
def PQTree.proj {α : Type*} (p : α → Bool) : PQTree α → PQTree α
  | .null => .null
  | .empty => .empty
  | .leaf x => if p x then .leaf x else .empty
  | .pNode cs =>
    mkP ((cs.map (PQTree.proj p)).filter fun t ↦ !t.isEmptyOrNull)
  | .qNode cs =>
    mkQ ((cs.map (PQTree.proj p)).filter fun t ↦ !t.isEmptyOrNull)
termination_by t => sizeOf t
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Equation lemma for `PQTree.proj` on `.null`. -/
theorem PQTree.proj_null {α : Type*} (p : α → Bool) :
    (PQTree.null : PQTree α).proj p = .null := by rw [proj]

/-- Equation lemma for `PQTree.proj` on `.empty`. -/
theorem PQTree.proj_empty {α : Type*} (p : α → Bool) :
    (PQTree.empty : PQTree α).proj p = .empty := by rw [proj]

/-- Equation lemma for `PQTree.proj` on `.leaf`. -/
theorem PQTree.proj_leaf {α : Type*} (p : α → Bool) (x : α) :
    (PQTree.leaf x).proj p = if p x then .leaf x else .empty := by rw [proj]

/-- Equation lemma for `PQTree.proj` on `.pNode`. -/
theorem PQTree.proj_pNode {α : Type*} (p : α → Bool) (cs : List (PQTree α)) :
    (PQTree.pNode cs).proj p =
      mkP ((cs.map (PQTree.proj p)).filter fun t ↦ !t.isEmptyOrNull) := by rw [proj]

/-- Equation lemma for `PQTree.proj` on `.qNode`. -/
theorem PQTree.proj_qNode {α : Type*} (p : α → Bool) (cs : List (PQTree α)) :
    (PQTree.qNode cs).proj p =
      mkQ ((cs.map (PQTree.proj p)).filter fun t ↦ !t.isEmptyOrNull) := by rw [proj]

/-- `canonicalize` equals `proj (fun _ ↦ true)`. -/
theorem PQTree.canonicalize_eq_proj_true {α : Type*} (T : PQTree α) :
    T.canonicalize = T.proj (fun _ ↦ true) := by
  match T with
  | .null => rw [canonicalize, proj]
  | .empty => rw [canonicalize, proj]
  | .leaf x => rw [canonicalize, proj]; rfl
  | .pNode cs =>
    rw [canonicalize, proj]
    congr 2
    exact List.map_congr_left fun c hc ↦ PQTree.canonicalize_eq_proj_true c
  | .qNode cs =>
    rw [canonicalize, proj]
    congr 2
    exact List.map_congr_left fun c hc ↦ PQTree.canonicalize_eq_proj_true c
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `leavesList` of `T.proj p` equals `T.leavesList.filter p`. -/
theorem PQTree.leavesList_proj {α : Type*} (p : α → Bool) (T : PQTree α) :
    (T.proj p).leavesList = T.leavesList.filter p := by
  match T with
  | .null => rw [proj]; simp
  | .empty => rw [proj]; simp
  | .leaf x =>
    rw [proj]
    cases hp : p x <;> simp [hp]
  | .pNode cs =>
    rw [proj, leavesList_mkP, leavesList_pNode, List.filter_flatMap,
      flatMap_leavesList_filter_not_isEmptyOrNull, List.flatMap_map]
    exact List.flatMap_congr fun c hc ↦ PQTree.leavesList_proj p c
  | .qNode cs =>
    rw [proj, leavesList_mkQ, leavesList_qNode, List.filter_flatMap,
      flatMap_leavesList_filter_not_isEmptyOrNull, List.flatMap_map]
    exact List.flatMap_congr fun c hc ↦ PQTree.leavesList_proj p c
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `T.proj p` is either `.empty` or a canonical subtree when `T.IsNonNullSubtree`. -/
theorem PQTree.proj_empty_or_canonical {α : Type*} (p : α → Bool) {T : PQTree α}
    (hnn : T.IsNonNullSubtree) :
    T.proj p = .empty ∨ (T.proj p).IsCanonicalSubtree := by
  match T with
  | .null => exact absurd hnn not_isNonNullSubtree_null
  | .empty => exact absurd hnn not_isNonNullSubtree_empty
  | .leaf x =>
    rw [proj]
    cases p x
    · exact Or.inl rfl
    · exact Or.inr (isCanonicalSubtree_leaf x)
  | .pNode cs =>
    rw [isNonNullSubtree_pNode] at hnn
    rw [proj]
    set fs := (cs.map (PQTree.proj p)).filter fun t ↦ !t.isEmptyOrNull
    by_cases hnil : fs = []
    · rw [hnil]; exact Or.inl rfl
    · refine Or.inr (isCanonicalSubtree_mkP hnil fun t ht ↦ ?_)
      simp only [fs, List.mem_filter, List.mem_map, Bool.not_eq_true'] at ht
      obtain ⟨⟨c, hc, rfl⟩, hne⟩ := ht
      rcases PQTree.proj_empty_or_canonical p (hnn.2 c hc) with he | hcan
      · rw [he] at hne; simp [isEmptyOrNull] at hne
      · exact hcan
  | .qNode cs =>
    rw [isNonNullSubtree_qNode] at hnn
    rw [proj]
    set fs := (cs.map (PQTree.proj p)).filter fun t ↦ !t.isEmptyOrNull
    by_cases hnil : fs = []
    · rw [hnil]; exact Or.inl rfl
    · refine Or.inr (isCanonicalSubtree_mkQ hnil fun t ht ↦ ?_)
      simp only [fs, List.mem_filter, List.mem_map, Bool.not_eq_true'] at ht
      obtain ⟨⟨c, hc, rfl⟩, hne⟩ := ht
      rcases PQTree.proj_empty_or_canonical p (hnn.2 c hc) with he | hcan
      · rw [he] at hne; simp [isEmptyOrNull] at hne
      · exact hcan
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `T.proj p` is canonical whenever `T` is well-formed. -/
theorem PQTree.proj_isCanonical {α : Type*} (p : α → Bool) {T : PQTree α} (hwf : T.WellFormed) :
    (T.proj p).IsCanonical := by
  rw [PQTree.wellFormed_iff] at hwf
  refine ⟨?_, ?_⟩
  · rw [leavesList_proj]; exact hwf.1.filter p
  · rcases hwf.2 with rfl | rfl | hnn
    · rw [proj]; exact Or.inl rfl
    · rw [proj]; exact Or.inr (Or.inl rfl)
    · exact Or.inr (proj_empty_or_canonical p hnn)

/-- Helper: `(c.proj p).isEmptyOrNull = true` (for non-null `c`) iff `c.proj p = .empty`. -/
private theorem proj_isEmptyOrNull_iff {α : Type*} (p : α → Bool) {c : PQTree α}
    (hnn : c.IsNonNullSubtree) :
    (c.proj p).isEmptyOrNull = true ↔ c.proj p = .empty := by
  rcases PQTree.proj_empty_or_canonical p hnn with he | hcan
  · simp [he, PQTree.isEmptyOrNull]
  · constructor
    · intro h
      cases htp : c.proj p with
      | null => rw [htp] at hcan; exact absurd hcan PQTree.not_isCanonicalSubtree_null
      | empty => rfl
      | leaf _ => rw [htp] at h; simp [PQTree.isEmptyOrNull] at h
      | pNode _ => rw [htp] at h; simp [PQTree.isEmptyOrNull] at h
      | qNode _ => rw [htp] at h; simp [PQTree.isEmptyOrNull] at h
    · intro h; rw [h]; rfl

/-- Helper: if `c.proj p = .empty` and `c.Represents L`, then `L.filter p = []`. -/
private theorem filter_eq_nil_of_proj_eq_empty {α : Type*} (p : α → Bool) {c : PQTree α}
    {L : List α} (he : c.proj p = .empty) (hrep : c.Represents L) : L.filter p = [] := by
  have hperm := (hrep.perm_leavesList).filter p
  rw [← PQTree.leavesList_proj p c, he, PQTree.leavesList_empty] at hperm
  exact hperm.symm.nil_eq.symm

/-- **Fundamental Projection Theorem**: for any non-null well-formed PQ-tree `T` and predicate
`p : α → Bool`, `T.proj p` represents `l` if and only if `l = L.filter p` for some `L` represented
by `T`. -/
theorem PQTree.proj_represents_iff {α : Type*} (p : α → Bool) {T : PQTree α}
    (hnn : T = .empty ∨ T.IsNonNullSubtree) (l : List α) :
    (T.proj p).Represents l ↔ ∃ L, T.Represents L ∧ L.filter p = l := by
  match T with
  | .null =>
    rcases hnn with h | h
    · cases h
    · exact absurd h not_isNonNullSubtree_null
  | .empty =>
    rw [proj]
    constructor
    · intro h; cases h; exact ⟨[], .empty, rfl⟩
    · rintro ⟨L, hrep, rfl⟩; cases hrep; exact .empty
  | .leaf x =>
    rw [proj]
    cases hp : p x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · constructor
      · intro h; cases h; exact ⟨[x], .leaf x, by simp [hp]⟩
      · rintro ⟨L, hrep, rfl⟩
        cases hrep
        simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
        exact .empty
    · constructor
      · intro h; cases h; exact ⟨[x], .leaf x, by simp [hp]⟩
      · rintro ⟨L, hrep, rfl⟩
        cases hrep
        simp only [List.filter_cons, hp, ↓reduceIte, List.filter_nil]
        exact .leaf x
  | .pNode cs =>
    rcases hnn with h | h
    · cases h
    · rw [isNonNullSubtree_pNode] at h
      rw [proj, represents_mkP_iff]
      constructor
      · rintro ⟨fs', ls, hperm, hrep, rfl⟩
        have hpart : ∀ {ds : List (PQTree α)},
            (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.pNode cs)) →
            (∀ c ∈ ds, c.IsNonNullSubtree) →
            ∀ {gs : List (PQTree α)} {ks : List (List α)},
            gs.Perm ((ds.map (PQTree.proj p)).filter fun t ↦ !t.isEmptyOrNull) →
            List.Forall₂ PQTree.Represents gs ks →
            ∃ ds' Ls, ds'.Perm ds ∧ List.Forall₂ PQTree.Represents ds' Ls ∧
              Ls.flatten.filter p = ks.flatten := by
          intro ds hsz hdnn gs ks hgp hgr
          let dsS := ds.filter fun c ↦ !(c.proj p).isEmptyOrNull
          let dsD := ds.filter fun c ↦ (c.proj p).isEmptyOrNull
          have hds_perm : (dsS ++ dsD).Perm ds := by
            have h1 := perm_filter_append_filter_not
              (fun c : PQTree α ↦ !(c.proj p).isEmptyOrNull) ds
            simpa only [dsS, dsD, Bool.not_not] using h1
          have hmap_eq : dsS.map (PQTree.proj p) =
              (ds.map (PQTree.proj p)).filter fun t ↦ !t.isEmptyOrNull := by
            simp only [dsS, List.filter_map]; rfl
          rw [← hmap_eq] at hgp
          have hlift : ∀ {as : List (PQTree α)} {gs₀ : List (PQTree α)} {ks₀ : List (List α)},
              (∀ c ∈ as, sizeOf c < sizeOf (PQTree.pNode cs)) →
              (∀ c ∈ as, c.IsNonNullSubtree) →
              gs₀.Perm (as.map (PQTree.proj p)) →
              List.Forall₂ PQTree.Represents gs₀ ks₀ →
              ∃ as' Ls₀, as'.Perm as ∧ List.Forall₂ PQTree.Represents as' Ls₀ ∧
                Ls₀.flatten.filter p = ks₀.flatten := by
            intro as gs₀ ks₀ hasz hann hgp₀ hgr₀
            induction hgr₀ generalizing as with
            | nil =>
              have hnil : as.map (PQTree.proj p) = [] := hgp₀.nil_eq.symm
              have ha : as = [] := List.map_eq_nil_iff.mp hnil
              subst ha
              exact ⟨[], [], .nil, .nil, rfl⟩
            | @cons g k gs₁ ks₁ hgk hrest ih =>
              have hg_mem : g ∈ as.map (PQTree.proj p) := hgp₀.subset List.mem_cons_self
              rw [List.mem_map] at hg_mem
              obtain ⟨c, hc_mem, rfl⟩ := hg_mem
              have hc : sizeOf c < sizeOf (PQTree.pNode cs) := hasz c hc_mem
              obtain ⟨L, hLrep, hLflt⟩ :=
                (PQTree.proj_represents_iff p (Or.inr (hann c hc_mem)) k).mp hgk
              obtain ⟨as₁, as₂, rfl⟩ := List.append_of_mem hc_mem
              have hperm_as : (c :: (as₁ ++ as₂)).Perm (as₁ ++ c :: as₂) :=
                List.perm_middle.symm
              have hgp₁ : gs₁.Perm ((as₁ ++ as₂).map (PQTree.proj p)) := by
                have htmp : (c.proj p :: gs₁).Perm (c.proj p :: (as₁ ++ as₂).map (PQTree.proj p)) :=
                  hgp₀.trans (hperm_as.symm.map _)
                exact (List.perm_cons _).mp htmp
              obtain ⟨as', Ls₁, hap', hrep₁, hflt₁⟩ := ih
                (fun x hx ↦ hasz x (hperm_as.subset (List.mem_cons_of_mem _ hx)))
                (fun x hx ↦ hann x (hperm_as.subset (List.mem_cons_of_mem _ hx))) hgp₁
              exact ⟨c :: as', L :: Ls₁, (hap'.cons c).trans hperm_as, .cons hLrep hrep₁, by
                simp only [List.flatten_cons, List.filter_append, hLflt, hflt₁]⟩
          obtain ⟨dsS', LsS, hSperm, hSrep, hSflt⟩ := hlift
            (fun c hc ↦ hsz c (List.mem_of_mem_filter hc))
            (fun c hc ↦ hdnn c (List.mem_of_mem_filter hc)) hgp hgr
          have hDrep : List.Forall₂ PQTree.Represents dsD (dsD.map PQTree.leavesList) := by
            rw [List.forall₂_map_right_iff]
            exact List.forall₂_same.mpr fun c hc ↦
              PQTree.represents_leavesList (Or.inr (hdnn c (List.mem_of_mem_filter hc)))
          have hDflt : (dsD.map PQTree.leavesList).flatten.filter p = [] := by
            rw [List.filter_flatten, List.flatten_eq_nil_iff]
            intro b hb
            rw [List.mem_map] at hb
            obtain ⟨l₀, hl₀, rfl⟩ := hb
            rw [List.mem_map] at hl₀
            obtain ⟨c, hc, rfl⟩ := hl₀
            have hce_flag : (c.proj p).isEmptyOrNull = true := (List.mem_filter.mp hc).2
            have hce : c.proj p = .empty := (proj_isEmptyOrNull_iff p
              (hdnn c (List.mem_of_mem_filter hc))).mp hce_flag
            exact filter_eq_nil_of_proj_eq_empty p hce
              (PQTree.represents_leavesList (Or.inr (hdnn c (List.mem_of_mem_filter hc))))
          exact ⟨dsS' ++ dsD, LsS ++ dsD.map PQTree.leavesList,
            (hSperm.append_right dsD).trans hds_perm,
            forall₂_append_of hSrep hDrep, by
              simp only [List.flatten_append, List.filter_append, hSflt, hDflt, List.append_nil]⟩
        obtain ⟨cs', Ls, hcp, hLrep, hLflt⟩ := hpart
          (fun c hc ↦ by
            have := List.sizeOf_lt_of_mem hc; simp only [PQTree.pNode.sizeOf_spec]; omega)
          h.2 hperm hrep
        exact ⟨Ls.flatten, .pNode hcp hLrep, hLflt⟩
      · rintro ⟨L, hrep, rfl⟩
        cases hrep with
        | @pNode _ cs' Ls hperm hLrep =>
          have hstep : ∀ {as : List (PQTree α)} {Bs : List (List α)},
              (∀ c ∈ as, sizeOf c < sizeOf (PQTree.pNode cs)) →
              (∀ c ∈ as, c.IsNonNullSubtree) →
              List.Forall₂ PQTree.Represents as Bs →
              ∃ gs ks, gs = ((as.map (PQTree.proj p)).filter fun t ↦ !t.isEmptyOrNull) ∧
                List.Forall₂ PQTree.Represents gs ks ∧ ks.flatten = Bs.flatten.filter p := by
            intro as Bs hasz hann hr
            induction hr with
            | nil => exact ⟨[], [], rfl, .nil, rfl⟩
            | @cons c b as' Bs' hcb _ ih =>
              have hc : sizeOf c < sizeOf (PQTree.pNode cs) := hasz c List.mem_cons_self
              obtain ⟨gs, ks, rfl, hgk, hflt⟩ := ih
                (fun x hx ↦ hasz x (List.mem_cons_of_mem _ hx))
                (fun x hx ↦ hann x (List.mem_cons_of_mem _ hx))
              have hproj_rep : (c.proj p).Represents (b.filter p) :=
                (PQTree.proj_represents_iff p (Or.inr (hann c List.mem_cons_self)) _).mpr
                  ⟨b, hcb, rfl⟩
              by_cases he : (c.proj p).isEmptyOrNull = true
              · have hce := (proj_isEmptyOrNull_iff p (hann c List.mem_cons_self)).mp he
                have hb0 := filter_eq_nil_of_proj_eq_empty p hce hcb
                refine ⟨_, ks, by simp [he], hgk, ?_⟩
                simp [hb0, hflt]
              · have hne : (!(c.proj p).isEmptyOrNull) = true := by
                  cases hq : (c.proj p).isEmptyOrNull <;> simp_all
                refine ⟨_, b.filter p :: ks, by simp [hne], .cons hproj_rep hgk, ?_⟩
                simp [hflt]
          obtain ⟨gs, ks, rfl, hgk, hflt⟩ := hstep
            (fun c hc ↦ by
              have hc' := hperm.subset hc
              have := List.sizeOf_lt_of_mem hc'; simp only [PQTree.pNode.sizeOf_spec]; omega)
            (fun c hc ↦ h.2 c (hperm.subset hc)) hLrep
          exact ⟨_, ks, (hperm.map (PQTree.proj p)).filter _, hgk, hflt.symm⟩
  | .qNode cs =>
    rcases hnn with h | h
    · cases h
    · rw [isNonNullSubtree_qNode] at h
      rw [proj, represents_mkQ_iff]
      constructor
      · rintro ⟨fs', ls, hdir, hrep, rfl⟩
        have hliftQ : ∀ {as : List (PQTree α)} {ks : List (List α)},
            (∀ c ∈ as, sizeOf c < sizeOf (PQTree.qNode cs)) →
            (∀ c ∈ as, c.IsNonNullSubtree) →
            List.Forall₂ PQTree.Represents
              ((as.map (PQTree.proj p)).filter fun t ↦ !t.isEmptyOrNull) ks →
            ∃ Ls, List.Forall₂ PQTree.Represents as Ls ∧ Ls.flatten.filter p = ks.flatten := by
          intro as ks hasz hann hr
          induction as generalizing ks with
          | nil =>
            simp only [List.map_nil, List.filter_nil] at hr
            cases hr; exact ⟨[], .nil, rfl⟩
          | cons c rest ih =>
            have hc : sizeOf c < sizeOf (PQTree.qNode cs) := hasz c List.mem_cons_self
            simp only [List.map_cons, List.filter_cons] at hr
            by_cases he : (c.proj p).isEmptyOrNull = true
            · have hne : (!(c.proj p).isEmptyOrNull) = false := by simp [he]
              simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
              obtain ⟨Ls, hLrep, hLflt⟩ := ih
                (fun x hx ↦ hasz x (List.mem_cons_of_mem _ hx))
                (fun x hx ↦ hann x (List.mem_cons_of_mem _ hx)) hr
              have hce := (proj_isEmptyOrNull_iff p (hann c List.mem_cons_self)).mp he
              have hc_rep := PQTree.represents_leavesList (Or.inr (hann c List.mem_cons_self))
              have hc0 := filter_eq_nil_of_proj_eq_empty p hce hc_rep
              exact ⟨c.leavesList :: Ls, .cons hc_rep hLrep, by simp [hc0, hLflt]⟩
            · have hne : (!(c.proj p).isEmptyOrNull) = true := by
                cases hq : (c.proj p).isEmptyOrNull <;> simp_all
              simp only [hne, ↓reduceIte] at hr
              cases hr with
              | @cons _ k _ ks₁ hck hrest =>
                obtain ⟨L, hLrep, hLflt⟩ :=
                  (PQTree.proj_represents_iff p (Or.inr (hann c List.mem_cons_self)) k).mp hck
                obtain ⟨Ls, hLsrep, hLsflt⟩ := ih
                  (fun x hx ↦ hasz x (List.mem_cons_of_mem _ hx))
                  (fun x hx ↦ hann x (List.mem_cons_of_mem _ hx)) hrest
                exact ⟨L :: Ls, .cons hLrep hLsrep, by simp [hLflt, hLsflt]⟩
        rcases hdir with rfl | rfl
        · obtain ⟨Ls, hLsrep, hLsflt⟩ := hliftQ
            (fun c hc ↦ by
              have := List.sizeOf_lt_of_mem hc; simp only [PQTree.qNode.sizeOf_spec]; omega)
            h.2 hrep
          exact ⟨Ls.flatten, .qNode (Or.inl rfl) hLsrep, hLsflt⟩
        · have hrev_flt : ((cs.map (PQTree.proj p)).filter fun t ↦ !t.isEmptyOrNull).reverse =
              ((cs.reverse.map (PQTree.proj p)).filter fun t ↦ !t.isEmptyOrNull) := by
            rw [← List.filter_reverse, ← List.map_reverse]
          rw [hrev_flt] at hrep
          obtain ⟨Ls, hLsrep, hLsflt⟩ := hliftQ
            (fun c hc ↦ by
              have hc' : c ∈ cs := List.mem_reverse.mp hc
              have := List.sizeOf_lt_of_mem hc'; simp only [PQTree.qNode.sizeOf_spec]; omega)
            (fun c hc ↦ h.2 c (List.mem_reverse.mp hc)) hrep
          exact ⟨Ls.flatten, .qNode (Or.inr rfl) hLsrep, hLsflt⟩
      · rintro ⟨L, hrep, rfl⟩
        cases hrep with
        | @qNode _ cs' Ls hdir hLrep =>
          have hstepQ : ∀ {as : List (PQTree α)} {Bs : List (List α)},
              (∀ c ∈ as, sizeOf c < sizeOf (PQTree.qNode cs)) →
              (∀ c ∈ as, c.IsNonNullSubtree) →
              List.Forall₂ PQTree.Represents as Bs →
              ∃ ks, List.Forall₂ PQTree.Represents
                ((as.map (PQTree.proj p)).filter fun t ↦ !t.isEmptyOrNull) ks ∧
                ks.flatten = Bs.flatten.filter p := by
            intro as Bs hasz hann hr
            induction hr with
            | nil => exact ⟨[], .nil, rfl⟩
            | @cons c b as' Bs' hcb _ ih =>
              have hc : sizeOf c < sizeOf (PQTree.qNode cs) := hasz c List.mem_cons_self
              obtain ⟨ks, hgk, hflt⟩ := ih
                (fun x hx ↦ hasz x (List.mem_cons_of_mem _ hx))
                (fun x hx ↦ hann x (List.mem_cons_of_mem _ hx))
              have hproj_rep : (c.proj p).Represents (b.filter p) :=
                (PQTree.proj_represents_iff p (Or.inr (hann c List.mem_cons_self)) _).mpr
                  ⟨b, hcb, rfl⟩
              by_cases he : (c.proj p).isEmptyOrNull = true
              · have hce := (proj_isEmptyOrNull_iff p (hann c List.mem_cons_self)).mp he
                have hb0 := filter_eq_nil_of_proj_eq_empty p hce hcb
                refine ⟨ks, by simp [he, hgk], by simp [hb0, hflt]⟩
              · have hne : (!(c.proj p).isEmptyOrNull) = true := by
                  cases hq : (c.proj p).isEmptyOrNull <;> simp_all
                refine ⟨b.filter p :: ks, ?_, by simp [hflt]⟩
                simp only [List.map_cons, List.filter_cons, hne, ↓reduceIte]
                exact .cons hproj_rep hgk
          have hcs'_mem : ∀ c ∈ cs', c ∈ cs := by
            rcases hdir with rfl | rfl
            · exact fun _ h ↦ h
            · exact fun _ h ↦ List.mem_reverse.mp h
          obtain ⟨ks, hgk, hflt⟩ := hstepQ
            (fun c hc ↦ by
              have := List.sizeOf_lt_of_mem (hcs'_mem c hc)
              simp only [PQTree.qNode.sizeOf_spec]; omega)
            (fun c hc ↦ h.2 c (hcs'_mem c hc)) hLrep
          refine ⟨_, ks, ?_, hgk, hflt.symm⟩
          rcases hdir with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (by rw [← List.filter_reverse, ← List.map_reverse])
termination_by sizeOf T
decreasing_by
  all_goals
    simp only [PQTree.pNode.sizeOf_spec, PQTree.qNode.sizeOf_spec] at hc ⊢
    exact hc

/-- `canonicalize` preserves represented orderings on every well-formed PQ-tree. -/
theorem PQTree.canonicalize_represents_iff {α : Type*} {T : PQTree α} (hwf : T.WellFormed)
    (l : List α) : T.canonicalize.Represents l ↔ T.Represents l := by
  rw [canonicalize_eq_proj_true]
  rw [PQTree.wellFormed_iff] at hwf
  rcases hwf.2 with rfl | hnn
  · rw [proj]
  · rw [proj_represents_iff _ hnn]
    constructor
    · rintro ⟨L, hL, rfl⟩; simpa using hL
    · intro h; exact ⟨l, h, by simp⟩

/-- `canonicalize` always produces a canonical PQ-tree from a well-formed PQ-tree. -/
theorem PQTree.canonicalize_isCanonical {α : Type*} {T : PQTree α} (hwf : T.WellFormed) :
    T.canonicalize.IsCanonical := by
  rw [canonicalize_eq_proj_true]
  exact proj_isCanonical _ hwf

/-- `canonicalize` preserves `leavesList`. -/
theorem PQTree.leavesList_canonicalize {α : Type*} (T : PQTree α) :
    T.canonicalize.leavesList = T.leavesList := by
  rw [canonicalize_eq_proj_true, leavesList_proj]
  simp

/-! ### List Consecutivity Predicates -/

/-- All elements of `l` fail predicate `p`. -/
def NoneIn {α : Type*} (p : α → Bool) (l : List α) : Prop :=
  ∀ x ∈ l, p x = false

/-- Characterization of `NoneIn`. -/
theorem noneIn_iff {α : Type*} {p : α → Bool} {l : List α} :
    NoneIn p l ↔ ∀ x ∈ l, p x = false := Iff.rfl

/-- All elements of `l` satisfy predicate `p`. -/
def AllIn {α : Type*} (p : α → Bool) (l : List α) : Prop :=
  ∀ x ∈ l, p x = true

/-- Characterization of `AllIn`. -/
theorem allIn_iff {α : Type*} {p : α → Bool} {l : List α} :
    AllIn p l ↔ ∀ x ∈ l, p x = true := Iff.rfl

/-- All elements satisfying `p` form a suffix of `l` (all `false` before all `true`). -/
def EndsWithS {α : Type*} (p : α → Bool) (l : List α) : Prop :=
  ∃ a b, l = a ++ b ∧ NoneIn p a ∧ AllIn p b

/-- All elements satisfying `p` appear consecutively in `l`. -/
def ConsecIn {α : Type*} (p : α → Bool) (l : List α) : Prop :=
  ∃ a b c, l = a ++ b ++ c ∧ NoneIn p a ∧ AllIn p b ∧ NoneIn p c

/-- `NoneIn` on append. -/
theorem noneIn_append {α : Type*} {p : α → Bool} {l₁ l₂ : List α} :
    NoneIn p (l₁ ++ l₂) ↔ NoneIn p l₁ ∧ NoneIn p l₂ := by
  simp only [NoneIn, List.mem_append]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ hx.elim (h₁ x) (h₂ x)⟩

/-- `AllIn` on append. -/
theorem allIn_append {α : Type*} {p : α → Bool} {l₁ l₂ : List α} :
    AllIn p (l₁ ++ l₂) ↔ AllIn p l₁ ∧ AllIn p l₂ := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ hx.elim (h₁ x) (h₂ x)⟩

/-- `NoneIn` on reverse. -/
theorem noneIn_reverse {α : Type*} {p : α → Bool} {l : List α} :
    NoneIn p l.reverse ↔ NoneIn p l := by
  simp only [NoneIn, List.mem_reverse]

/-- `AllIn` on reverse. -/
theorem allIn_reverse {α : Type*} {p : α → Bool} {l : List α} :
    AllIn p l.reverse ↔ AllIn p l := by
  simp only [AllIn, List.mem_reverse]

/-- `ConsecIn` is invariant under list reversal. -/
theorem consecIn_reverse {α : Type*} {p : α → Bool} {l : List α} :
    ConsecIn p l.reverse ↔ ConsecIn p l := by
  constructor
  · rintro ⟨a, b, c, h, ha, hb, hc⟩
    refine ⟨c.reverse, b.reverse, a.reverse, ?_,
      noneIn_reverse.mpr hc, allIn_reverse.mpr hb, noneIn_reverse.mpr ha⟩
    have := congrArg List.reverse h
    simpa [List.reverse_append, List.append_assoc] using this
  · rintro ⟨a, b, c, h, ha, hb, hc⟩
    refine ⟨c.reverse, b.reverse, a.reverse, ?_,
      noneIn_reverse.mpr hc, allIn_reverse.mpr hb, noneIn_reverse.mpr ha⟩
    simp [h, List.reverse_append, List.append_assoc]

/-- `EndsWithS` implies `ConsecIn`. -/
theorem EndsWithS.consecIn {α : Type*} {p : α → Bool} {l : List α} (h : EndsWithS p l) :
    ConsecIn p l := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  exact ⟨a, b, [], by simp, ha, hb, fun _ h ↦ absurd h List.not_mem_nil⟩

/-- `NoneIn` implies `EndsWithS`. -/
theorem NoneIn.endsWithS {α : Type*} {p : α → Bool} {l : List α} (h : NoneIn p l) :
    EndsWithS p l :=
  ⟨l, [], by simp, h, fun _ h ↦ absurd h List.not_mem_nil⟩

/-- `AllIn` implies `EndsWithS`. -/
theorem AllIn.endsWithS {α : Type*} {p : α → Bool} {l : List α} (h : AllIn p l) :
    EndsWithS p l :=
  ⟨[], l, rfl, fun _ h ↦ absurd h List.not_mem_nil, h⟩

/-- `NoneIn` is preserved under `List.Perm`. -/
theorem NoneIn.perm {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (h : NoneIn p l₂) : NoneIn p l₁ :=
  fun x hx ↦ h x (hp.subset hx)

/-- `AllIn` is preserved under `List.Perm`. -/
theorem AllIn.perm {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (h : AllIn p l₂) : AllIn p l₁ :=
  fun x hx ↦ h x (hp.subset hx)

/-- `(l.filter p).length = 0 ↔ NoneIn p l`. -/
theorem filter_length_eq_zero_iff {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length = 0 ↔ NoneIn p l := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h x hx
    cases hpx : p x
    · rfl
    · exact absurd hpx (h x hx)
  · intro h x hx hpx
    have := h x hx; rw [this] at hpx; exact Bool.false_ne_true hpx

/-- `(l.filter p).length = l.length ↔ AllIn p l`. -/
theorem filter_length_eq_length_iff {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.length ↔ AllIn p l := by
  induction l with
  | nil => simp [AllIn]
  | cons x rest ih =>
    cases hpx : p x
    · have hle : (rest.filter p).length ≤ rest.length := List.length_filter_le p rest
      simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      constructor
      · intro h; omega
      · intro hall
        have hx := hall x List.mem_cons_self
        rw [hpx] at hx
        exact False.elim (Bool.false_ne_true hx)
    · simp only [List.filter_cons, hpx, ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff, ih]
      constructor
      · intro hall y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hpx
        · exact hall y hy
      · intro hall y hy
        exact hall y (List.mem_cons_of_mem _ hy)

/-- If `0 < (l.filter p).length`, there exists `x ∈ l` with `p x = true`. -/
theorem exists_true_of_filter_pos {α : Type*} {p : α → Bool} {l : List α}
    (h : 0 < (l.filter p).length) : ∃ x ∈ l, p x = true := by
  have hne : l.filter p ≠ [] := List.ne_nil_of_length_pos h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  rw [List.mem_filter] at hx
  exact ⟨x, hx.1, hx.2⟩

/-- If `(l.filter p).length < l.length`, there exists `x ∈ l` with `p x = false`. -/
theorem exists_false_of_filter_lt {α : Type*} {p : α → Bool} {l : List α}
    (h : (l.filter p).length < l.length) : ∃ x ∈ l, p x = false := by
  by_contra hall
  push Not at hall
  have htrue : AllIn p l := fun x hx ↦ by
    cases hpx : p x
    · exact absurd hpx (hall x hx)
    · rfl
  have heq := (filter_length_eq_length_iff p l).mpr htrue
  omega

/-- Equivalent characterization of `EndsWithS`: no `true` precedes a `false`. -/
theorem endsWithS_iff_no_true_before_false {α : Type*} (p : α → Bool) (l : List α) :
    EndsWithS p l ↔ ∀ l₁ x l₂ y l₃, l = l₁ ++ x :: l₂ ++ y :: l₃ →
      p x = true → p y = false → False := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩ l₁ x l₂ y l₃ heq hpx hpy
    have hab : a ++ b = l₁ ++ (x :: (l₂ ++ y :: l₃)) := by
      simpa [List.append_assoc] using h.symm.trans heq
    rcases List.append_eq_append_iff.mp hab with ⟨s, rfl, hbs⟩ | ⟨s, rfl, hsb⟩
    · have hy : y ∈ b := by rw [hbs]; simp
      exact absurd (hb y hy) (by rw [hpy]; decide)
    · cases s with
      | nil =>
        have hy : y ∈ b := by simp only [List.nil_append] at hsb; rw [← hsb]; simp
        exact absurd (hb y hy) (by rw [hpy]; decide)
      | cons x' s' =>
        simp only [List.cons_append, List.cons.injEq] at hsb
        have hx : x ∈ l₁ ++ x' :: s' := by rw [← hsb.1]; simp
        exact absurd (ha x hx) (by rw [hpx]; decide)
  · intro hno
    induction l with
    | nil => exact ⟨[], [], rfl, fun _ h ↦ absurd h List.not_mem_nil,
        fun _ h ↦ absurd h List.not_mem_nil⟩
    | cons x rest ih =>
      cases hpx : p x
      · obtain ⟨a, b, hrest, ha, hb⟩ := ih fun l₁ u l₂ v l₃ heq hu hv ↦
          hno (x :: l₁) u l₂ v l₃ (by simpa using congrArg (x :: ·) heq) hu hv
        refine ⟨x :: a, b, by simp [hrest], ?_, hb⟩
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hpx
        · exact ha z hz
      · refine ⟨[], x :: rest, rfl, fun _ h ↦ absurd h List.not_mem_nil, ?_⟩
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hpx
        · cases hpz : p z
          · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hz
            exact False.elim (hno [] x l₂ z l₃ (by simp) hpx hpz)
          · rfl

/-- Equivalent triple characterization of `ConsecIn`: no `false` lies between two `true`s. -/
theorem consecIn_iff_no_false_between_trues {α : Type*} (p : α → Bool) (l : List α) :
    ConsecIn p l ↔ ∀ l₁ x l₂ y l₃ z l₄,
      l = l₁ ++ x :: l₂ ++ y :: l₃ ++ z :: l₄ →
      p x = true → p y = false → p z = true → False := by
  constructor
  · rintro ⟨a, b, c, h, ha, hb, hc⟩ l₁ x l₂ y l₃ z l₄ heq hpx hpy hpz
    have habc : a ++ (b ++ c) = l₁ ++ (x :: (l₂ ++ y :: l₃ ++ z :: l₄)) := by
      simpa [List.append_assoc] using h.symm.trans heq
    rcases List.append_eq_append_iff.mp habc with ⟨s, rfl, hbc⟩ | ⟨s, rfl, hsb⟩
    · -- `b ++ c = (s ++ x :: l₂) ++ (y :: (l₃ ++ z :: l₄))`
      have hbc' : b ++ c = (s ++ x :: l₂) ++ (y :: (l₃ ++ z :: l₄)) := by
        simpa [List.append_assoc] using hbc
      rcases List.append_eq_append_iff.mp hbc' with ⟨t, _, hct⟩ | ⟨t, rfl, htc⟩
      · have hz : z ∈ c := by rw [hct]; simp
        exact absurd (hc z hz) (by rw [hpz]; decide)
      · cases t with
        | nil =>
          have hz : z ∈ c := by simp only [List.nil_append] at htc; rw [← htc]; simp
          exact absurd (hc z hz) (by rw [hpz]; decide)
        | cons y' t' =>
          simp only [List.cons_append, List.cons.injEq] at htc
          have hy : y ∈ s ++ x :: l₂ ++ y' :: t' := by rw [← htc.1]; simp
          exact absurd (hb y hy) (by rw [hpy]; decide)
    · cases s with
      | nil =>
        have hbc' : b ++ c = (x :: l₂) ++ (y :: (l₃ ++ z :: l₄)) := by
          simpa [List.append_assoc] using hsb.symm
        rcases List.append_eq_append_iff.mp hbc' with ⟨t, _, hct⟩ | ⟨t, rfl, htc⟩
        · have hz : z ∈ c := by rw [hct]; simp
          exact absurd (hc z hz) (by rw [hpz]; decide)
        · cases t with
          | nil =>
            have hz : z ∈ c := by simp only [List.nil_append] at htc; rw [← htc]; simp
            exact absurd (hc z hz) (by rw [hpz]; decide)
          | cons y' t' =>
            simp only [List.cons_append, List.cons.injEq] at htc
            have hy : y ∈ x :: l₂ ++ y' :: t' := by rw [← htc.1]; simp
            exact absurd (hb y hy) (by rw [hpy]; decide)
      | cons x' s' =>
        simp only [List.cons_append, List.cons.injEq] at hsb
        have hx : x ∈ l₁ ++ x' :: s' := by rw [← hsb.1]; simp
        exact absurd (ha x hx) (by rw [hpx]; decide)
  · intro hno
    induction l with
    | nil =>
      exact ⟨[], [], [], rfl, fun _ h ↦ absurd h List.not_mem_nil,
        fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
    | cons x rest ih =>
      cases hpx : p x
      · obtain ⟨a, b, c, hrest, ha, hb, hc⟩ := ih fun l₁ u l₂ v l₃ w l₄ heq hu hv hw ↦
          hno (x :: l₁) u l₂ v l₃ w l₄ (by simpa using congrArg (x :: ·) heq) hu hv hw
        refine ⟨x :: a, b, c, by simp [hrest], ?_, hb, hc⟩
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact hpx
        · exact ha u hu
      · have hstart : EndsWithS p rest.reverse := by
          rw [endsWithS_iff_no_true_before_false]
          intro l₁ u l₂ v l₃ heq hpu hpv
          have hrev := congrArg List.reverse heq
          simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
            List.append_assoc, List.cons_append, List.nil_append] at hrev
          exact hno [] x l₃.reverse v l₂.reverse u l₁.reverse
            (by simpa [List.append_assoc] using congrArg (x :: ·) hrev) hpx hpv hpu
        obtain ⟨cR, bR, hrev, hcR, hbR⟩ := hstart
        have hrest : rest = bR.reverse ++ cR.reverse := by
          have := congrArg List.reverse hrev
          simpa [List.reverse_append] using this
        refine ⟨[], x :: bR.reverse, cR.reverse, by simp [hrest],
          fun _ h ↦ absurd h List.not_mem_nil, ?_, noneIn_reverse.mpr hcR⟩
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact hpx
        · exact allIn_reverse.mpr hbR u hu

/-- `EndsWithS` on `l₁ ++ l₂` with an all-false left piece. -/
theorem endsWithS_append_of_none_left {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (h₁ : NoneIn p l₁) (h₂ : EndsWithS p l₂) : EndsWithS p (l₁ ++ l₂) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h₂
  exact ⟨l₁ ++ a, b, by simp [List.append_assoc], noneIn_append.mpr ⟨h₁, ha⟩, hb⟩

/-- `EndsWithS` on `l₁ ++ l₂` with an all-true right piece. -/
theorem endsWithS_append_of_all_right {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (h₁ : EndsWithS p l₁) (h₂ : AllIn p l₂) : EndsWithS p (l₁ ++ l₂) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h₁
  exact ⟨a, b ++ l₂, by simp [List.append_assoc], ha, allIn_append.mpr ⟨hb, h₂⟩⟩

/-- `ConsecIn` on `l₁ ++ l₂ ++ l₃` where `l₁` is `NoneIn`, `l₂` is `ConsecIn`, `l₃` is `NoneIn`. -/
theorem consecIn_sandwich {α : Type*} {p : α → Bool} {l₁ l₂ l₃ : List α}
    (h₁ : NoneIn p l₁) (h₂ : ConsecIn p l₂) (h₃ : NoneIn p l₃) :
    ConsecIn p (l₁ ++ l₂ ++ l₃) := by
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := h₂
  exact ⟨l₁ ++ a, b, c ++ l₃, by simp [List.append_assoc],
    noneIn_append.mpr ⟨h₁, ha⟩, hb, noneIn_append.mpr ⟨hc, h₃⟩⟩

/-- `ConsecIn` on `l₁ ++ l₂` where `l₁` ends with `S` and `l₂` starts with `S`. -/
theorem consecIn_endsWithS_startsWithS {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (h₁ : EndsWithS p l₁) (h₂ : EndsWithS p l₂.reverse) : ConsecIn p (l₁ ++ l₂) := by
  obtain ⟨a, b₁, rfl, ha, hb₁⟩ := h₁
  obtain ⟨cR, b₂R, hrev, hcR, hb₂R⟩ := h₂
  have hl₂ : l₂ = b₂R.reverse ++ cR.reverse := by
    have := congrArg List.reverse hrev
    simpa [List.reverse_append] using this
  rw [hl₂]
  exact ⟨a, b₁ ++ b₂R.reverse, cR.reverse, by simp [List.append_assoc],
    ha, allIn_append.mpr ⟨hb₁, allIn_reverse.mpr hb₂R⟩, noneIn_reverse.mpr hcR⟩

/-- Inversion of `EndsWithS` on `l₁ ++ l₂`. -/
theorem endsWithS_append_inv {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (h : EndsWithS p (l₁ ++ l₂)) :
    EndsWithS p l₁ ∧ EndsWithS p l₂ ∧
    ((∃ x ∈ l₁, p x = true) → AllIn p l₂) ∧
    ((∃ y ∈ l₂, p y = false) → NoneIn p l₁) := by
  rw [endsWithS_iff_no_true_before_false] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [endsWithS_iff_no_true_before_false]
    intro a x b y c heq hx hy
    exact h a x b y (c ++ l₂) (by simp [heq, List.append_assoc]) hx hy
  · rw [endsWithS_iff_no_true_before_false]
    intro a x b y c heq hx hy
    exact h (l₁ ++ a) x b y c (by simp [heq, List.append_assoc]) hx hy
  · rintro ⟨x, hx, hpx⟩ y hy
    cases hpy : p y
    · obtain ⟨a₁, b₁, rfl⟩ := List.append_of_mem hx
      obtain ⟨a₂, b₂, rfl⟩ := List.append_of_mem hy
      exact False.elim (h a₁ x (b₁ ++ a₂) y b₂ (by simp [List.append_assoc]) hpx hpy)
    · rfl
  · rintro ⟨y, hy, hpy⟩ x hx
    cases hpx : p x
    · rfl
    · obtain ⟨a₁, b₁, rfl⟩ := List.append_of_mem hx
      obtain ⟨a₂, b₂, rfl⟩ := List.append_of_mem hy
      exact False.elim (h a₁ x (b₁ ++ a₂) y b₂ (by simp [List.append_assoc]) hpx hpy)

/-- If `ConsecIn p (l₁ ++ l₂)` and both `l₁` and `l₂` contain a `true`, then `EndsWithS p l₁` and
`EndsWithS p l₂.reverse`. -/
theorem consecIn_append_both_true {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (h : ConsecIn p (l₁ ++ l₂)) (h₁ : ∃ x ∈ l₁, p x = true) (h₂ : ∃ z ∈ l₂, p z = true) :
    EndsWithS p l₁ ∧ EndsWithS p l₂.reverse := by
  rw [consecIn_iff_no_false_between_trues] at h
  obtain ⟨z, hz, hpz⟩ := h₂
  obtain ⟨x, hx, hpx⟩ := h₁
  constructor
  · rw [endsWithS_iff_no_true_before_false]
    intro a u b v c heq hpu hpv
    obtain ⟨d₁, d₂, rfl⟩ := List.append_of_mem hz
    exact h a u b v (c ++ d₁) z d₂ (by simp [heq, List.append_assoc]) hpu hpv hpz
  · rw [endsWithS_iff_no_true_before_false]
    intro a u b v c heq hpu hpv
    have hrev := congrArg List.reverse heq
    simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
      List.append_assoc, List.cons_append, List.nil_append] at hrev
    obtain ⟨d₁, d₂, rfl⟩ := List.append_of_mem hx
    exact h d₁ x (d₂ ++ c.reverse) v b.reverse u a.reverse
      (by simp [hrev, List.append_assoc]) hpx hpv hpu

/-- If `ConsecIn p (l₁ ++ l₂ ++ l₃)` and both `l₁` and `l₃` contain a `true`, then `AllIn p l₂`. -/
theorem consecIn_middle_allIn {α : Type*} {p : α → Bool} {l₁ l₂ l₃ : List α}
    (h : ConsecIn p (l₁ ++ l₂ ++ l₃)) (h₁ : ∃ x ∈ l₁, p x = true) (h₃ : ∃ z ∈ l₃, p z = true) :
    AllIn p l₂ := by
  rw [consecIn_iff_no_false_between_trues] at h
  obtain ⟨x, hx, hpx⟩ := h₁
  obtain ⟨z, hz, hpz⟩ := h₃
  intro y hy
  cases hpy : p y
  · obtain ⟨a₁, b₁, rfl⟩ := List.append_of_mem hx
    obtain ⟨a₂, b₂, rfl⟩ := List.append_of_mem hy
    obtain ⟨a₃, b₃, rfl⟩ := List.append_of_mem hz
    exact False.elim (h a₁ x (b₁ ++ a₂) y (b₂ ++ a₃) z b₃
      (by simp [List.append_assoc]) hpx hpy hpz)
  · rfl

/-- If `ConsecIn p (l₁ ++ l₂ ++ l₃)` then `ConsecIn p l₂`. -/
theorem consecIn_sublist_middle {α : Type*} {p : α → Bool} {l₁ l₂ l₃ : List α}
    (h : ConsecIn p (l₁ ++ l₂ ++ l₃)) : ConsecIn p l₂ := by
  rw [consecIn_iff_no_false_between_trues] at h ⊢
  intro a x b y c z d heq hx hy hz
  exact h (l₁ ++ a) x b y c z (d ++ l₃) (by simp [heq, List.append_assoc]) hx hy hz

/-- Any list with at most 1 element satisfying `p` automatically satisfies `ConsecIn p l`. -/
theorem consecIn_of_filter_length_le_one {α : Type*} {p : α → Bool} {l : List α}
    (h : (l.filter p).length ≤ 1) : ConsecIn p l := by
  rw [consecIn_iff_no_false_between_trues]
  intro l₁ x l₂ y l₃ z l₄ heq hpx _ hpz
  rw [heq] at h
  simp only [List.filter_append, List.filter_cons, hpx, hpz, ↓reduceIte,
    List.length_append, List.length_cons] at h
  omega

end Papers.arxiv_2502_16621
