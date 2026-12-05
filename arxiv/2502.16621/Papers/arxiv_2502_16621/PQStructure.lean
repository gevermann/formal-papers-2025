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

public import Papers.arxiv_2502_16621.TwoColor

import Mathlib.Tactic.Linarith

/-!
# Structural Theory of Canonical PQ-Trees

This module develops the foundational structural API on canonical PQ-trees needed for the
quadratic-time pyramid solver of `thm:pqrob2simpq` (`main.tex:486-497`):

* `Precedes`: relative order of two elements in a list, with reversal/filter/flatten/consecutivity
  lemmas.
* `PQTree.IsSubtreeOf`, `PQTree.IsBinaryNode`, `PQTree.IsPNode3`, `PQTree.phi`,
  `PQTree.pNode3DegSum`, `PQTree.pNodes3`, `PQTree.binaryNodes`: subtree hierarchy and P-node
  potential $\Phi(T) = \sum_{\deg(\mu) \ge 3} (\deg(\mu) - 2)$.
* `IsSplitNode`, `exists_splitNode_of_mem_leavesList`, `unique_splitNode`: unique lowest common
  ancestor of two distinct leaves in a canonical PQ-tree.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Relative Element Order (`Precedes`) -/

/-- Element `x` precedes `y` in list `l`. -/
def Precedes {α : Type*} (l : List α) (x y : α) : Prop :=
  ∃ l₁ l₂ l₃, l = l₁ ++ x :: l₂ ++ y :: l₃

/-- Characterization of `Precedes`. -/
theorem precedes_iff {α : Type*} {l : List α} {x y : α} :
    Precedes l x y ↔ ∃ l₁ l₂ l₃, l = l₁ ++ x :: l₂ ++ y :: l₃ := Iff.rfl

/-- First element of `Precedes l x y` belongs to `l`. -/
theorem Precedes.mem_left {α : Type*} {l : List α} {x y : α} (h : Precedes l x y) : x ∈ l := by
  obtain ⟨l₁, l₂, l₃, rfl⟩ := h
  simp

/-- Second element of `Precedes l x y` belongs to `l`. -/
theorem Precedes.mem_right {α : Type*} {l : List α} {x y : α} (h : Precedes l x y) : y ∈ l := by
  obtain ⟨l₁, l₂, l₃, rfl⟩ := h
  simp

/-- `Precedes` in an appended list when `x ∈ a` and `y ∈ b`. -/
theorem precedes_append_of_mem {α : Type*} {a b : List α} {x y : α}
    (hx : x ∈ a) (hy : y ∈ b) : Precedes (a ++ b) x y := by
  obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem hx
  obtain ⟨b₁, b₂, rfl⟩ := List.append_of_mem hy
  exact ⟨a₁, a₂ ++ b₁, b₂, by simp [List.append_assoc]⟩

/-- `Precedes` lifts from the left half of an append. -/
theorem Precedes.append_right {α : Type*} {a b : List α} {x y : α}
    (h : Precedes a x y) : Precedes (a ++ b) x y := by
  obtain ⟨l₁, l₂, l₃, rfl⟩ := h
  exact ⟨l₁, l₂, l₃ ++ b, by simp [List.append_assoc]⟩

/-- `Precedes` lifts from the right half of an append. -/
theorem Precedes.append_left {α : Type*} {a b : List α} {x y : α}
    (h : Precedes b x y) : Precedes (a ++ b) x y := by
  obtain ⟨l₁, l₂, l₃, rfl⟩ := h
  exact ⟨a ++ l₁, l₂, l₃, by simp [List.append_assoc]⟩

/-- Reversal flips `Precedes`. -/
theorem precedes_reverse_iff {α : Type*} {l : List α} {x y : α} :
    Precedes l.reverse x y ↔ Precedes l y x := by
  constructor
  · rintro ⟨l₁, l₂, l₃, h⟩
    have hrev := congrArg List.reverse h
    exact ⟨l₃.reverse, l₂.reverse, l₁.reverse, by
      simpa [List.reverse_append, List.append_assoc] using hrev⟩
  · rintro ⟨l₁, l₂, l₃, rfl⟩
    exact ⟨l₃.reverse, l₂.reverse, l₁.reverse, by simp [List.append_assoc]⟩

/-- On a duplicate-free list, `Precedes` is irreflexive. -/
theorem Precedes.ne {α : Type*} {l : List α} (hnd : l.Nodup) {x y : α}
    (h : Precedes l x y) : x ≠ y := by
  rintro rfl
  obtain ⟨l₁, l₂, l₃, rfl⟩ := h
  rw [List.nodup_append] at hnd
  exact hnd.2.2 x (by simp) x (by simp) rfl

/-- On a duplicate-free list, `Precedes` is asymmetric. -/
theorem Precedes.not_symm {α : Type*} {l : List α} (hnd : l.Nodup) {x y : α}
    (hxy : Precedes l x y) (hyx : Precedes l y x) : False := by
  induction l with
  | nil => exact List.not_mem_nil hxy.mem_left
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have hstep : ∀ {u v : α}, Precedes (a :: rest) u v →
        (u = a ∧ v ∈ rest) ∨ Precedes rest u v := by
      intro u v ⟨l₁, l₂, l₃, heq⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        exact Or.inl ⟨heq.1.symm, by rw [heq.2]; simp⟩
      | cons b l₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact Or.inr ⟨l₁', l₂, l₃, heq.2⟩
    rcases hstep hxy with ⟨rfl, hy⟩ | hxy'
    · rcases hstep hyx with ⟨rfl, hx⟩ | hyx'
      · exact hnd.1 hx
      · exact hnd.1 hyx'.mem_right
    · rcases hstep hyx with ⟨rfl, _⟩ | hyx'
      · exact hnd.1 hxy'.mem_right
      · exact ih hnd.2 hxy' hyx'

/-- On any list, two distinct members satisfy `Precedes l x y ∨ Precedes l y x`. -/
theorem precedes_or_precedes_of_ne {α : Type*} {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : Precedes l x y ∨ Precedes l y x := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons a rest ih =>
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact absurd rfl hne
      · obtain ⟨b₁, b₂, rfl⟩ := List.append_of_mem hy
        exact Or.inl ⟨[], b₁, b₂, rfl⟩
    · rcases hy with rfl | hy
      · obtain ⟨b₁, b₂, rfl⟩ := List.append_of_mem hx
        exact Or.inr ⟨[], b₁, b₂, rfl⟩
      · exact (ih hx hy).imp (fun ⟨l₁, l₂, l₃, h⟩ ↦ ⟨a :: l₁, l₂, l₃, by simp [h]⟩)
          (fun ⟨l₁, l₂, l₃, h⟩ ↦ ⟨a :: l₁, l₂, l₃, by simp [h]⟩)

/-- Decomposition of a duplicate-free list witnessing `Precedes l x z ∧ Precedes l z y`. -/
theorem exists_split_three_of_precedes {α : Type*} {l : List α} (hnd : l.Nodup) {x z y : α}
    (hxz : Precedes l x z) (hzy : Precedes l z y) :
    ∃ l₁ l₂ l₃ l₄, l = l₁ ++ x :: l₂ ++ z :: l₃ ++ y :: l₄ := by
  obtain ⟨l₁, l₂, l₃, rfl⟩ := hxz
  have hmem_y : y ∈ l₁ ++ x :: l₂ ++ z :: l₃ := hzy.mem_right
  simp only [List.mem_append, List.mem_cons] at hmem_y
  rcases hmem_y with (hy | rfl | hy) | rfl | hy
  · exfalso
    obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem hy
    exact hzy.not_symm hnd ⟨a₁, a₂ ++ x :: l₂, l₃, by simp [List.append_assoc]⟩
  · exfalso
    exact hzy.not_symm hnd ⟨l₁, l₂, l₃, rfl⟩
  · exfalso
    obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem hy
    exact hzy.not_symm hnd ⟨l₁ ++ x :: a₁, a₂, l₃, by simp [List.append_assoc]⟩
  · exfalso
    exact hzy.ne hnd rfl
  · obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem hy
    exact ⟨l₁, l₂, a₁, a₂, by simp [List.append_assoc]⟩

/-- `Precedes` on a duplicate-free list is transitive. -/
theorem Precedes.trans {α : Type*} {l : List α} (hnd : l.Nodup) {x y z : α}
    (hxy : Precedes l x y) (hyz : Precedes l y z) : Precedes l x z := by
  obtain ⟨l₁, l₂, l₃, l₄, rfl⟩ := exists_split_three_of_precedes hnd hxy hyz
  exact ⟨l₁, l₂ ++ y :: l₃, l₄, by simp [List.append_assoc]⟩

/-- Filtering by `p` preserves and reflects `Precedes` on elements satisfying `p`. -/
theorem precedes_filter_iff {α : Type*} {p : α → Bool} {l : List α} {x y : α}
    (hnd : l.Nodup) (hx : p x = true) (hy : p y = true) :
    Precedes (l.filter p) x y ↔ Precedes l x y := by
  constructor
  · intro h
    have hxm : x ∈ l := (List.mem_filter.mp h.mem_left).1
    have hym : y ∈ l := (List.mem_filter.mp h.mem_right).1
    have hne : x ≠ y := h.ne (hnd.filter p)
    rcases precedes_or_precedes_of_ne hxm hym hne with hxy | hyx
    · exact hxy
    · exfalso
      obtain ⟨l₁, l₂, l₃, rfl⟩ := hyx
      have hyx' : Precedes ((l₁ ++ y :: l₂ ++ x :: l₃).filter p) y x := by
        refine ⟨l₁.filter p, l₂.filter p, l₃.filter p, ?_⟩
        simp [List.filter_append, hx, hy, List.append_assoc]
      exact h.not_symm (hnd.filter p) hyx'
  · rintro ⟨l₁, l₂, l₃, rfl⟩
    refine ⟨l₁.filter p, l₂.filter p, l₃.filter p, ?_⟩
    simp [List.filter_append, hx, hy, List.append_assoc]

/-- Mapping by an injective function preserves and reflects `Precedes`. -/
theorem precedes_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l : List α} {x y : α} :
    Precedes (l.map f) (f x) (f y) ↔ Precedes l x y := by
  constructor
  · rintro ⟨l₁, l₂, l₃, heq⟩
    have hgen : ∀ (as : List α) (b₁ b₂ b₃ : List β),
        as.map f = b₁ ++ f x :: b₂ ++ f y :: b₃ → Precedes as x y := by
      intro as b₁ b₂ b₃ h
      induction b₁ generalizing as with
      | nil =>
        cases as with
        | nil => simp at h
        | cons a as' =>
          simp only [List.map_cons, List.nil_append, List.cons_append, List.cons.injEq] at h
          have hax : a = x := hf h.1
          subst hax
          have hmem : f y ∈ as'.map f := by rw [h.2]; simp
          obtain ⟨y', hy', hfy⟩ := List.mem_map.mp hmem
          have hyy : y' = y := hf hfy
          subst hyy
          obtain ⟨c₁, c₂, rfl⟩ := List.append_of_mem hy'
          exact ⟨[], c₁, c₂, rfl⟩
      | cons b b₁' ih =>
        cases as with
        | nil => simp at h
        | cons a as' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
          obtain ⟨c₁, c₂, c₃, hc⟩ := ih as' h.2
          exact ⟨a :: c₁, c₂, c₃, by simp [hc]⟩
    exact hgen l l₁ l₂ l₃ heq
  · rintro ⟨l₁, l₂, l₃, rfl⟩
    exact ⟨l₁.map f, l₂.map f, l₃.map f, by simp [List.append_assoc]⟩

/-- `Precedes` in a flattened list when `x` and `y` lie in indexed blocks `i < j`. -/
theorem precedes_flatten_of_lt {α : Type*} {ls : List (List α)}
    {i j : ℕ} (hi : i < ls.length) (hj : j < ls.length) (hij : i < j)
    {x y : α} (hx : x ∈ ls[i]'hi) (hy : y ∈ ls[j]'hj) :
    Precedes ls.flatten x y := by
  induction ls generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        rw [List.flatten_cons]
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        have hy' : y ∈ rest.flatten :=
          List.mem_flatten.mpr ⟨rest[j']'hj', List.getElem_mem hj', hy⟩
        exact precedes_append_of_mem hx hy'
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        rw [List.flatten_cons]
        exact (ih (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (Nat.lt_of_succ_lt_succ hij) hx hy).append_left

/-- `Precedes` in a flattened list when `x` and `y` lie in the same block `i`. -/
theorem precedes_flatten_of_same {α : Type*} {ls : List (List α)}
    {i : ℕ} (hi : i < ls.length) {x y : α} (h : Precedes (ls[i]'hi) x y) :
    Precedes ls.flatten x y := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero =>
      rw [List.flatten_cons]
      exact h.append_right
    | succ i' =>
      rw [List.flatten_cons]
      exact (ih (Nat.lt_of_succ_lt_succ hi) h).append_left

/-- `Precedes` on a duplicate-free list equals `idxOf x < idxOf y`. -/
theorem precedes_iff_idxOf_lt {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) :
    Precedes l x y ↔ l.idxOf x < l.idxOf y := by
  have hlt_x := List.idxOf_lt_length_of_mem hx
  have hlt_y := List.idxOf_lt_length_of_mem hy
  have hget : ∀ {a b : α}, a ∈ l → b ∈ l → l.idxOf a < l.idxOf b → Precedes l a b := by
    intro a b ha hb hlt
    have haux : ∀ (as : List α) (i j : ℕ) (hi : i < as.length) (hj : j < as.length),
        i < j → Precedes as (as[i]'hi) (as[j]'hj) := by
      intro as i j hi hj hij
      induction as generalizing i j with
      | nil => simp at hi
      | cons c rest ih =>
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
            obtain ⟨b₁, b₂, hb'⟩ := List.append_of_mem (List.getElem_mem hj')
            exact ⟨[], b₁, b₂, by
              rw [List.nil_append, List.cons_append]; exact congrArg (c :: ·) hb'⟩
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            obtain ⟨b₁, b₂, b₃, hrec⟩ := ih i' j' (Nat.lt_of_succ_lt_succ hi)
              (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)
            exact ⟨c :: b₁, b₂, b₃, by
              rw [List.cons_append, List.cons_append]; exact congrArg (c :: ·) hrec⟩
    have hp := haux l (l.idxOf a) (l.idxOf b)
      (List.idxOf_lt_length_of_mem ha) (List.idxOf_lt_length_of_mem hb) hlt
    rwa [List.getElem_idxOf, List.getElem_idxOf] at hp
  constructor
  · intro h
    have hne : x ≠ y := h.ne hnd
    have hine : l.idxOf x ≠ l.idxOf y := fun heq ↦ hne (by
      have h1 := List.getElem_idxOf hlt_x
      have h2 := List.getElem_idxOf hlt_y
      rw [← h1, ← h2]
      congr 1)
    by_contra hge
    exact h.not_symm hnd (hget hy hx (by omega))
  · exact hget hx hy

/-- In a `ConsecIn p l` list, no `p`-false element can be sandwiched between two `p`-true
elements. -/
theorem consecIn_not_sandwiched {α : Type*} {p : α → Bool} {l : List α} (hnd : l.Nodup)
    (hc : ConsecIn p l) {x z y : α} (hx : p x = true) (hz : p z = false) (hy : p y = true)
    (hxz : Precedes l x z) (hzy : Precedes l z y) : False := by
  obtain ⟨l₁, l₂, l₃, l₄, rfl⟩ := exists_split_three_of_precedes hnd hxz hzy
  exact (consecIn_iff_no_false_between_trues p _).mp hc l₁ x l₂ z l₃ y l₄ rfl hx hz hy

/-- `ConsecIn` restricts to any contiguous sublist. -/
theorem consecIn_sublist_mid {α : Type*} {p : α → Bool} {pre mid suf : List α}
    (hc : ConsecIn p (pre ++ mid ++ suf)) : ConsecIn p mid := by
  rw [consecIn_iff_no_false_between_trues] at hc ⊢
  intro l₁ x l₂ y l₃ z l₄ rfl hpx hpy hpz
  exact hc (pre ++ l₁) x l₂ y l₃ z (l₄ ++ suf) (by simp [List.append_assoc]) hpx hpy hpz

/-! ### Subtrees, Node Classification, and Potential `Phi` -/

/-- Direct children of a PQ-tree node (empty for `null`, `empty`, `leaf`). -/
def PQTree.children {α : Type*} : PQTree α → List (PQTree α)
  | .pNode cs => cs
  | .qNode cs => cs
  | _ => []

/-- Children of `null`. -/
@[simp] theorem PQTree.children_null {α : Type*} :
    (PQTree.null : PQTree α).children = [] := by rfl

/-- Children of `empty`. -/
@[simp] theorem PQTree.children_empty {α : Type*} :
    (PQTree.empty : PQTree α).children = [] := by rfl

/-- Children of `leaf`. -/
@[simp] theorem PQTree.children_leaf {α : Type*} (x : α) :
    (PQTree.leaf x).children = [] := by rfl

/-- Children of a `pNode`. -/
@[simp] theorem PQTree.children_pNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.pNode cs).children = cs := by rfl

/-- Children of a `qNode`. -/
@[simp] theorem PQTree.children_qNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.qNode cs).children = cs := by rfl

/-- Predicate: `μ` is a subtree of `T`. -/
inductive PQTree.IsSubtreeOf {α : Type*} (μ : PQTree α) : PQTree α → Prop
  | refl : PQTree.IsSubtreeOf μ μ
  | pChild {cs : List (PQTree α)} {c : PQTree α} (hc : c ∈ cs)
      (h : PQTree.IsSubtreeOf μ c) : PQTree.IsSubtreeOf μ (.pNode cs)
  | qChild {cs : List (PQTree α)} {c : PQTree α} (hc : c ∈ cs)
      (h : PQTree.IsSubtreeOf μ c) : PQTree.IsSubtreeOf μ (.qNode cs)

/-- Characterization of `IsSubtreeOf` on `null`. -/
theorem PQTree.isSubtreeOf_null {α : Type*} (μ : PQTree α) :
    μ.IsSubtreeOf .null ↔ μ = .null :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .refl⟩

/-- Characterization of `IsSubtreeOf` on `empty`. -/
theorem PQTree.isSubtreeOf_empty {α : Type*} (μ : PQTree α) :
    μ.IsSubtreeOf .empty ↔ μ = .empty :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .refl⟩

/-- Characterization of `IsSubtreeOf` on `leaf`. -/
theorem PQTree.isSubtreeOf_leaf {α : Type*} (μ : PQTree α) (x : α) :
    μ.IsSubtreeOf (.leaf x) ↔ μ = .leaf x :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .refl⟩

/-- Characterization of `IsSubtreeOf` on `pNode`. -/
theorem PQTree.isSubtreeOf_pNode {α : Type*} (μ : PQTree α) (cs : List (PQTree α)) :
    μ.IsSubtreeOf (.pNode cs) ↔ μ = .pNode cs ∨ ∃ c ∈ cs, μ.IsSubtreeOf c := by
  constructor
  · intro h; cases h with
    | refl => exact Or.inl rfl
    | pChild hc hs => exact Or.inr ⟨_, hc, hs⟩
  · rintro (rfl | ⟨c, hc, hs⟩)
    · exact .refl
    · exact .pChild hc hs

/-- Characterization of `IsSubtreeOf` on `qNode`. -/
theorem PQTree.isSubtreeOf_qNode {α : Type*} (μ : PQTree α) (cs : List (PQTree α)) :
    μ.IsSubtreeOf (.qNode cs) ↔ μ = .qNode cs ∨ ∃ c ∈ cs, μ.IsSubtreeOf c := by
  constructor
  · intro h; cases h with
    | refl => exact Or.inl rfl
    | qChild hc hs => exact Or.inr ⟨_, hc, hs⟩
  · rintro (rfl | ⟨c, hc, hs⟩)
    · exact .refl
    · exact .qChild hc hs

/-- `IsSubtreeOf` is reflexive. -/
theorem PQTree.isSubtreeOf_refl {α : Type*} (T : PQTree α) : T.IsSubtreeOf T := .refl

/-- `IsSubtreeOf` implies `sizeOf μ ≤ sizeOf T`. -/
theorem PQTree.IsSubtreeOf.sizeOf_le {α : Type*} {μ T : PQTree α} (h : μ.IsSubtreeOf T) :
    sizeOf μ ≤ sizeOf T := by
  induction h with
  | refl => omega
  | pChild hc _ ih =>
    have hlt := List.sizeOf_lt_of_mem hc
    simp only [PQTree.pNode.sizeOf_spec]; omega
  | qChild hc _ ih =>
    have hlt := List.sizeOf_lt_of_mem hc
    simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `IsSubtreeOf` is transitive. -/
theorem PQTree.IsSubtreeOf.trans {α : Type*} {μ ν T : PQTree α}
    (h₁ : μ.IsSubtreeOf ν) (h₂ : ν.IsSubtreeOf T) : μ.IsSubtreeOf T := by
  induction h₂ with
  | refl => exact h₁
  | pChild hc _ ih => exact .pChild hc ih
  | qChild hc _ ih => exact .qChild hc ih

/-- `IsSubtreeOf` is antisymmetric. -/
theorem PQTree.IsSubtreeOf.antisymm {α : Type*} {μ ν : PQTree α}
    (h₁ : μ.IsSubtreeOf ν) (h₂ : ν.IsSubtreeOf μ) : μ = ν := by
  cases h₁ with
  | refl => rfl
  | pChild hc hs =>
    have hlt := List.sizeOf_lt_of_mem hc
    have h1 := hs.sizeOf_le
    have h2 := h₂.sizeOf_le
    simp only [PQTree.pNode.sizeOf_spec] at h2; omega
  | qChild hc hs =>
    have hlt := List.sizeOf_lt_of_mem hc
    have h1 := hs.sizeOf_le
    have h2 := h₂.sizeOf_le
    simp only [PQTree.qNode.sizeOf_spec] at h2; omega

/-- Leaves of a subtree are leaves of the ambient tree. -/
theorem PQTree.IsSubtreeOf.leavesList_subset {α : Type*} {μ T : PQTree α}
    (h : μ.IsSubtreeOf T) : ∀ x ∈ μ.leavesList, x ∈ T.leavesList := by
  induction h with
  | refl => exact fun _ hx ↦ hx
  | pChild hc _ ih =>
    intro x hx
    rw [PQTree.leavesList_pNode, List.mem_flatMap]
    exact ⟨_, hc, ih x hx⟩
  | qChild hc _ ih =>
    intro x hx
    rw [PQTree.leavesList_qNode, List.mem_flatMap]
    exact ⟨_, hc, ih x hx⟩

/-- Every subtree of a canonical subtree is a canonical subtree. -/
theorem PQTree.IsSubtreeOf.isCanonicalSubtree {α : Type*} {μ T : PQTree α}
    (h : μ.IsSubtreeOf T) (hcan : T.IsCanonicalSubtree) : μ.IsCanonicalSubtree := by
  induction h with
  | refl => exact hcan
  | pChild hc _ ih =>
    rw [PQTree.isCanonicalSubtree_pNode] at hcan
    exact ih (hcan.2 _ hc)
  | qChild hc _ ih =>
    rw [PQTree.isCanonicalSubtree_qNode] at hcan
    exact ih (hcan.2 _ hc)

/-- Helper: every child of a duplicate-free flatMap has duplicate-free leaves. -/
theorem nodup_child_leavesList {α : Type*} {cs : List (PQTree α)}
    (hnd : (cs.flatMap PQTree.leavesList).Nodup) {c : PQTree α} (hc : c ∈ cs) :
    c.leavesList.Nodup := by
  induction cs with
  | nil => exact absurd hc List.not_mem_nil
  | cons a rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rw [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hnd.1
    · exact ih hnd.2.1 hc

/-- Distinct indexed children in a duplicate-free flatMap have disjoint leaf lists. -/
theorem disjoint_getElem_leavesList {α : Type*} {cs : List (PQTree α)}
    (hnd : (cs.flatMap PQTree.leavesList).Nodup)
    {i j : ℕ} (hi : i < cs.length) (hj : j < cs.length) (hij : i ≠ j)
    {x : α} (hx : x ∈ (cs[i]'hi).leavesList) : x ∉ (cs[j]'hj).leavesList := by
  induction cs generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j' =>
        intro hy
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        have hy' : x ∈ rest.flatMap PQTree.leavesList :=
          List.mem_flatMap.mpr ⟨rest[j']'hj', List.getElem_mem hj', hy⟩
        exact hnd.2.2 x hx x hy' rfl
    | succ i' =>
      cases j with
      | zero =>
        intro hy
        have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
        have hx' : x ∈ rest.flatMap PQTree.leavesList :=
          List.mem_flatMap.mpr ⟨rest[i']'hi', List.getElem_mem hi', hx⟩
        exact hnd.2.2 x hy x hx' rfl
      | succ j' =>
        exact ih hnd.2.1 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega) hx

/-- If every child has nonempty leaves and their flattened leaves are `Nodup`, then `cs.Nodup`. -/
theorem nodup_children_of_nodup_flatMap {α : Type*} {cs : List (PQTree α)}
    (hnd : (cs.flatMap PQTree.leavesList).Nodup)
    (hpos : ∀ c ∈ cs, 0 < c.leavesList.length) : cs.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  dsimp only at heq
  apply Fin.ext
  by_contra hij
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (hpos (cs[i.1]'i.2) (List.getElem_mem i.2))
  have hx' : x ∈ (cs[j.1]'j.2).leavesList := heq ▸ hx
  exact disjoint_getElem_leavesList hnd i.2 j.2 hij hx hx'

/-- Every subtree of a tree with `Nodup` leaves has `Nodup` leaves. -/
theorem PQTree.IsSubtreeOf.nodup {α : Type*} {μ T : PQTree α}
    (h : μ.IsSubtreeOf T) (hnd : T.leavesList.Nodup) : μ.leavesList.Nodup := by
  induction h with
  | refl => exact hnd
  | pChild hc _ ih =>
    rw [PQTree.leavesList_pNode] at hnd
    exact ih (nodup_child_leavesList hnd hc)
  | qChild hc _ ih =>
    rw [PQTree.leavesList_qNode] at hnd
    exact ih (nodup_child_leavesList hnd hc)

/-- Two subtrees of a `Nodup` tree are either nested or have disjoint leaf lists. -/
theorem PQTree.isSubtreeOf_or_disjoint {α : Type*} {T μ₁ μ₂ : PQTree α}
    (hnd : T.leavesList.Nodup) (h₁ : μ₁.IsSubtreeOf T) (h₂ : μ₂.IsSubtreeOf T) :
    μ₁.IsSubtreeOf μ₂ ∨ μ₂.IsSubtreeOf μ₁ ∨
      (∀ x ∈ μ₁.leavesList, x ∉ μ₂.leavesList) := by
  match T with
  | .null =>
    rw [isSubtreeOf_null] at h₁ h₂; subst h₁; subst h₂; exact Or.inl .refl
  | .empty =>
    rw [isSubtreeOf_empty] at h₁ h₂; subst h₁; subst h₂; exact Or.inl .refl
  | .leaf a =>
    rw [isSubtreeOf_leaf] at h₁ h₂; subst h₁; subst h₂; exact Or.inl .refl
  | .pNode cs =>
    rw [isSubtreeOf_pNode] at h₁ h₂
    rw [PQTree.leavesList_pNode] at hnd
    rcases h₁ with rfl | ⟨c₁, hc₁, hs₁⟩
    · rcases h₂ with rfl | ⟨c₂, hc₂, hs₂⟩
      · exact Or.inl .refl
      · exact Or.inr (Or.inl (.pChild hc₂ hs₂))
    · rcases h₂ with rfl | ⟨c₂, hc₂, hs₂⟩
      · exact Or.inl (.pChild hc₁ hs₁)
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc₁
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc₂
        by_cases hij : i = j
        · subst hij
          exact PQTree.isSubtreeOf_or_disjoint (nodup_child_leavesList hnd hc₁) hs₁ hs₂
        · refine Or.inr (Or.inr fun x hx₁ hx₂ ↦ ?_)
          exact disjoint_getElem_leavesList hnd hi hj hij
            (hs₁.leavesList_subset x hx₁) (hs₂.leavesList_subset x hx₂)
  | .qNode cs =>
    rw [isSubtreeOf_qNode] at h₁ h₂
    rw [PQTree.leavesList_qNode] at hnd
    rcases h₁ with rfl | ⟨c₁, hc₁, hs₁⟩
    · rcases h₂ with rfl | ⟨c₂, hc₂, hs₂⟩
      · exact Or.inl .refl
      · exact Or.inr (Or.inl (.qChild hc₂ hs₂))
    · rcases h₂ with rfl | ⟨c₂, hc₂, hs₂⟩
      · exact Or.inl (.qChild hc₁ hs₁)
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc₁
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc₂
        by_cases hij : i = j
        · subst hij
          exact PQTree.isSubtreeOf_or_disjoint (nodup_child_leavesList hnd hc₁) hs₁ hs₂
        · refine Or.inr (Or.inr fun x hx₁ hx₂ ↦ ?_)
          exact disjoint_getElem_leavesList hnd hi hj hij
            (hs₁.leavesList_subset x hx₁) (hs₂.leavesList_subset x hx₂)
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc₁
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- A node is binary if it is a Q-node of degree `≥ 3` or a P-node of degree `2`. -/
def PQTree.IsBinaryNode {α : Type*} (T : PQTree α) : Prop :=
  ∃ cs, (T = .qNode cs ∧ 3 ≤ cs.length) ∨ (T = .pNode cs ∧ cs.length = 2)

/-- Characterization of `PQTree.IsBinaryNode`. -/
theorem PQTree.isBinaryNode_iff {α : Type*} (T : PQTree α) :
    T.IsBinaryNode ↔ ∃ cs, (T = .qNode cs ∧ 3 ≤ cs.length) ∨ (T = .pNode cs ∧ cs.length = 2) :=
  Iff.rfl

/-- A node is a high-degree P-node if it is a P-node of degree `≥ 3`. -/
def PQTree.IsPNode3 {α : Type*} (T : PQTree α) : Prop :=
  ∃ cs, T = .pNode cs ∧ 3 ≤ cs.length

/-- Characterization of `PQTree.IsPNode3`. -/
theorem PQTree.isPNode3_iff {α : Type*} (T : PQTree α) :
    T.IsPNode3 ↔ ∃ cs, T = .pNode cs ∧ 3 ≤ cs.length := Iff.rfl

/-- `IsBinaryNode` and `IsPNode3` are mutually exclusive. -/
theorem PQTree.not_isBinaryNode_and_isPNode3 {α : Type*} {T : PQTree α}
    (hb : T.IsBinaryNode) (hp : T.IsPNode3) : False := by
  obtain ⟨cs, (⟨rfl, _⟩ | ⟨rfl, hlen⟩)⟩ := hb
  · obtain ⟨_, h, _⟩ := hp; cases h
  · obtain ⟨ds, h, h3⟩ := hp; cases h; omega

/-- Every canonical internal subtree is either binary or a degree-`≥ 3` P-node. -/
theorem PQTree.isBinaryNode_or_isPNode3 {α : Type*} {T : PQTree α}
    (hcan : T.IsCanonicalSubtree) (hnotleaf : ∀ x, T ≠ .leaf x) :
    T.IsBinaryNode ∨ T.IsPNode3 := by
  cases T with
  | null => exact absurd hcan not_isCanonicalSubtree_null
  | empty => exact absurd hcan not_isCanonicalSubtree_empty
  | leaf x => exact absurd rfl (hnotleaf x)
  | pNode cs =>
    rw [isCanonicalSubtree_pNode] at hcan
    by_cases h2 : cs.length = 2
    · exact Or.inl ⟨cs, Or.inr ⟨rfl, h2⟩⟩
    · exact Or.inr ⟨cs, rfl, by omega⟩
  | qNode cs =>
    rw [isCanonicalSubtree_qNode] at hcan
    exact Or.inl ⟨cs, Or.inl ⟨rfl, hcan.1⟩⟩

/-- P-node potential $\Phi(T) = \sum_{\mu \text{ P-node},\, \deg(\mu) \ge 3} (\deg(\mu) - 2)$. -/
def PQTree.phi {α : Type*} : PQTree α → ℕ
  | .null => 0
  | .empty => 0
  | .leaf _ => 0
  | .pNode cs => (cs.length - 2) + (cs.map PQTree.phi).sum
  | .qNode cs => (cs.map PQTree.phi).sum
termination_by T => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Equation lemma for `PQTree.phi` on `null`. -/
theorem PQTree.phi_null {α : Type*} : (PQTree.null : PQTree α).phi = 0 := by rw [phi]

/-- Equation lemma for `PQTree.phi` on `empty`. -/
theorem PQTree.phi_empty {α : Type*} : (PQTree.empty : PQTree α).phi = 0 := by rw [phi]

/-- Equation lemma for `PQTree.phi` on `leaf`. -/
theorem PQTree.phi_leaf {α : Type*} (x : α) : (PQTree.leaf x).phi = 0 := by rw [phi]

/-- Equation lemma for `PQTree.phi` on `pNode`. -/
theorem PQTree.phi_pNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.pNode cs).phi = (cs.length - 2) + (cs.map PQTree.phi).sum := by rw [phi]

/-- Equation lemma for `PQTree.phi` on `qNode`. -/
theorem PQTree.phi_qNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.qNode cs).phi = (cs.map PQTree.phi).sum := by rw [phi]

/-- Every canonical subtree satisfies `T.phi + 1 ≤ T.leavesList.length`. -/
theorem PQTree.phi_add_one_le_leavesList_length {α : Type*} {T : PQTree α}
    (hcan : T.IsCanonicalSubtree) : T.phi + 1 ≤ T.leavesList.length := by
  match T with
  | .null => exact absurd hcan not_isCanonicalSubtree_null
  | .empty => exact absurd hcan not_isCanonicalSubtree_empty
  | .leaf x => simp [phi]
  | .pNode cs =>
    rw [isCanonicalSubtree_pNode] at hcan
    rw [phi_pNode, leavesList_pNode, List.length_flatMap]
    have hsum : ∀ ds : List (PQTree α),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.pNode cs)) →
        (∀ c ∈ ds, c.IsCanonicalSubtree) →
        (ds.map PQTree.phi).sum + ds.length ≤ (ds.map fun c ↦ c.leavesList.length).sum := by
      intro ds hsz hc
      induction ds with
      | nil => simp
      | cons c rest ih =>
        have h1 := phi_add_one_le_leavesList_length (hc c List.mem_cons_self)
        have h2 := ih (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ hc x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    have hle := hsum cs (fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.pNode.sizeOf_spec]; omega) hcan.2
    omega
  | .qNode cs =>
    rw [isCanonicalSubtree_qNode] at hcan
    rw [phi_qNode, leavesList_qNode, List.length_flatMap]
    have hsum : ∀ ds : List (PQTree α),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.qNode cs)) →
        (∀ c ∈ ds, c.IsCanonicalSubtree) →
        (ds.map PQTree.phi).sum + ds.length ≤ (ds.map fun c ↦ c.leavesList.length).sum := by
      intro ds hsz hc
      induction ds with
      | nil => simp
      | cons c rest ih =>
        have h1 := phi_add_one_le_leavesList_length (hc c List.mem_cons_self)
        have h2 := ih (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ hc x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    have hle := hsum cs (fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.qNode.sizeOf_spec]; omega) hcan.2
    omega
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := hsz c List.mem_cons_self
    first | simp only [PQTree.pNode.sizeOf_spec] at hlt ⊢; exact hlt
          | simp only [PQTree.qNode.sizeOf_spec] at hlt ⊢; exact hlt

/-- Every canonical tree satisfies `T.phi ≤ T.leavesList.length`. -/
theorem PQTree.phi_le_leavesList_length {α : Type*} {T : PQTree α}
    (hcan : T.IsCanonical) : T.phi ≤ T.leavesList.length := by
  rw [PQTree.isCanonical_iff] at hcan
  rcases hcan.2 with rfl | rfl | hs
  · simp [phi]
  · simp [phi]
  · have := phi_add_one_le_leavesList_length hs; omega

/-- Sum of degrees of all degree-`≥ 3` P-nodes of `T`. -/
def PQTree.pNode3DegSum {α : Type*} : PQTree α → ℕ
  | .null => 0
  | .empty => 0
  | .leaf _ => 0
  | .pNode cs => (if 3 ≤ cs.length then cs.length else 0) + (cs.map PQTree.pNode3DegSum).sum
  | .qNode cs => (cs.map PQTree.pNode3DegSum).sum
termination_by T => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `T.pNode3DegSum ≤ 3 * T.phi` for every PQ-tree. -/
theorem PQTree.pNode3DegSum_le_three_mul_phi {α : Type*} (T : PQTree α) :
    T.pNode3DegSum ≤ 3 * T.phi := by
  match T with
  | .null => simp [pNode3DegSum, phi]
  | .empty => simp [pNode3DegSum, phi]
  | .leaf _ => simp [pNode3DegSum, phi]
  | .pNode cs =>
    rw [pNode3DegSum, phi_pNode]
    have hsum : ∀ ds : List (PQTree α),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.pNode cs)) →
        (ds.map PQTree.pNode3DegSum).sum ≤ 3 * (ds.map PQTree.phi).sum := by
      intro ds hsz
      induction ds with
      | nil => simp
      | cons c rest ih =>
        have h1 := pNode3DegSum_le_three_mul_phi c
        have h2 := ih (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons]
        omega
    have hle := hsum cs (fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.pNode.sizeOf_spec]; omega)
    split_ifs with h3 <;> omega
  | .qNode cs =>
    rw [pNode3DegSum, phi_qNode]
    have hsum : ∀ ds : List (PQTree α),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.qNode cs)) →
        (ds.map PQTree.pNode3DegSum).sum ≤ 3 * (ds.map PQTree.phi).sum := by
      intro ds hsz
      induction ds with
      | nil => simp
      | cons c rest ih =>
        have h1 := pNode3DegSum_le_three_mul_phi c
        have h2 := ih (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons]
        omega
    exact hsum cs (fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.qNode.sizeOf_spec]; omega)
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := hsz c List.mem_cons_self
    first | simp only [PQTree.pNode.sizeOf_spec] at hlt ⊢; exact hlt
          | simp only [PQTree.qNode.sizeOf_spec] at hlt ⊢; exact hlt

/-- List of all degree-`≥ 3` P-node subtrees of `T`. -/
def PQTree.pNodes3 {α : Type*} : PQTree α → List (PQTree α)
  | .null => []
  | .empty => []
  | .leaf _ => []
  | .pNode cs =>
    (if 3 ≤ cs.length then [PQTree.pNode cs] else []) ++ cs.flatMap PQTree.pNodes3
  | .qNode cs => cs.flatMap PQTree.pNodes3
termination_by T => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Equation lemma for `pNodes3` on `null`. -/
theorem PQTree.pNodes3_null {α : Type*} : (PQTree.null : PQTree α).pNodes3 = [] := by rw [pNodes3]

/-- Equation lemma for `pNodes3` on `empty`. -/
theorem PQTree.pNodes3_empty {α : Type*} : (PQTree.empty : PQTree α).pNodes3 = [] := by rw [pNodes3]

/-- Equation lemma for `pNodes3` on `leaf`. -/
theorem PQTree.pNodes3_leaf {α : Type*} (x : α) : (PQTree.leaf x).pNodes3 = [] := by rw [pNodes3]

/-- Equation lemma for `pNodes3` on `pNode`. -/
theorem PQTree.pNodes3_pNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.pNode cs).pNodes3 =
      (if 3 ≤ cs.length then [PQTree.pNode cs] else []) ++ cs.flatMap PQTree.pNodes3 := by
  rw [pNodes3]

/-- Equation lemma for `pNodes3` on `qNode`. -/
theorem PQTree.pNodes3_qNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.qNode cs).pNodes3 = cs.flatMap PQTree.pNodes3 := by rw [pNodes3]

/-- List of all binary node subtrees (Q-nodes of degree `≥ 3` and P-nodes of degree `2`) of `T`. -/
def PQTree.binaryNodes {α : Type*} : PQTree α → List (PQTree α)
  | .null => []
  | .empty => []
  | .leaf _ => []
  | .pNode cs =>
    (if cs.length = 2 then [PQTree.pNode cs] else []) ++ cs.flatMap PQTree.binaryNodes
  | .qNode cs =>
    (if 3 ≤ cs.length then [PQTree.qNode cs] else []) ++ cs.flatMap PQTree.binaryNodes
termination_by T => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Equation lemma for `binaryNodes` on `null`. -/
theorem PQTree.binaryNodes_null {α : Type*} :
    (PQTree.null : PQTree α).binaryNodes = [] := by rw [binaryNodes]

/-- Equation lemma for `binaryNodes` on `empty`. -/
theorem PQTree.binaryNodes_empty {α : Type*} :
    (PQTree.empty : PQTree α).binaryNodes = [] := by rw [binaryNodes]

/-- Equation lemma for `binaryNodes` on `leaf`. -/
theorem PQTree.binaryNodes_leaf {α : Type*} (x : α) :
    (PQTree.leaf x).binaryNodes = [] := by rw [binaryNodes]

/-- Equation lemma for `binaryNodes` on `pNode`. -/
theorem PQTree.binaryNodes_pNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.pNode cs).binaryNodes =
      (if cs.length = 2 then [PQTree.pNode cs] else []) ++ cs.flatMap PQTree.binaryNodes := by
  rw [binaryNodes]

/-- Equation lemma for `binaryNodes` on `qNode`. -/
theorem PQTree.binaryNodes_qNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.qNode cs).binaryNodes =
      (if 3 ≤ cs.length then [PQTree.qNode cs] else []) ++ cs.flatMap PQTree.binaryNodes := by
  rw [binaryNodes]

/-- Membership in `T.pNodes3` characterizes degree-`≥ 3` P-node subtrees. -/
theorem PQTree.mem_pNodes3_iff {α : Type*} (T μ : PQTree α) :
    μ ∈ T.pNodes3 ↔ μ.IsSubtreeOf T ∧ μ.IsPNode3 := by
  match T with
  | .null =>
    simp only [pNodes3, List.not_mem_nil, isSubtreeOf_null, false_iff, not_and]
    rintro rfl ⟨_, h, _⟩; cases h
  | .empty =>
    simp only [pNodes3, List.not_mem_nil, isSubtreeOf_empty, false_iff, not_and]
    rintro rfl ⟨_, h, _⟩; cases h
  | .leaf x =>
    simp only [pNodes3, List.not_mem_nil, isSubtreeOf_leaf, false_iff, not_and]
    rintro rfl ⟨_, h, _⟩; cases h
  | .pNode cs =>
    rw [pNodes3, List.mem_append, List.mem_flatMap, isSubtreeOf_pNode]
    have hrec : ∀ c ∈ cs, μ ∈ c.pNodes3 ↔ μ.IsSubtreeOf c ∧ μ.IsPNode3 :=
      fun c hc ↦ PQTree.mem_pNodes3_iff c μ
    constructor
    · rintro (hself | ⟨c, hc, hmem⟩)
      · split_ifs at hself with h3
        · rw [List.mem_singleton] at hself; subst hself
          exact ⟨Or.inl rfl, ⟨cs, rfl, h3⟩⟩
        · exact absurd hself List.not_mem_nil
      · obtain ⟨hs, hp⟩ := (hrec c hc).mp hmem
        exact ⟨Or.inr ⟨c, hc, hs⟩, hp⟩
    · rintro ⟨rfl | ⟨c, hc, hs⟩, hp⟩
      · obtain ⟨ds, hds, h3⟩ := hp; cases hds
        exact Or.inl (by simp [h3])
      · exact Or.inr ⟨c, hc, (hrec c hc).mpr ⟨hs, hp⟩⟩
  | .qNode cs =>
    rw [pNodes3, List.mem_flatMap, isSubtreeOf_qNode]
    have hrec : ∀ c ∈ cs, μ ∈ c.pNodes3 ↔ μ.IsSubtreeOf c ∧ μ.IsPNode3 :=
      fun c hc ↦ PQTree.mem_pNodes3_iff c μ
    constructor
    · rintro ⟨c, hc, hmem⟩
      obtain ⟨hs, hp⟩ := (hrec c hc).mp hmem
      exact ⟨Or.inr ⟨c, hc, hs⟩, hp⟩
    · rintro ⟨rfl | ⟨c, hc, hs⟩, hp⟩
      · obtain ⟨_, h, _⟩ := hp; cases h
      · exact ⟨c, hc, (hrec c hc).mpr ⟨hs, hp⟩⟩
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Membership in `T.binaryNodes` characterizes binary node subtrees. -/
theorem PQTree.mem_binaryNodes_iff {α : Type*} (T μ : PQTree α) :
    μ ∈ T.binaryNodes ↔ μ.IsSubtreeOf T ∧ μ.IsBinaryNode := by
  match T with
  | .null =>
    simp only [binaryNodes, List.not_mem_nil, isSubtreeOf_null, false_iff, not_and]
    rintro rfl ⟨_, (⟨h, _⟩ | ⟨h, _⟩)⟩ <;> cases h
  | .empty =>
    simp only [binaryNodes, List.not_mem_nil, isSubtreeOf_empty, false_iff, not_and]
    rintro rfl ⟨_, (⟨h, _⟩ | ⟨h, _⟩)⟩ <;> cases h
  | .leaf x =>
    simp only [binaryNodes, List.not_mem_nil, isSubtreeOf_leaf, false_iff, not_and]
    rintro rfl ⟨_, (⟨h, _⟩ | ⟨h, _⟩)⟩ <;> cases h
  | .pNode cs =>
    rw [binaryNodes, List.mem_append, List.mem_flatMap, isSubtreeOf_pNode]
    have hrec : ∀ c ∈ cs, μ ∈ c.binaryNodes ↔ μ.IsSubtreeOf c ∧ μ.IsBinaryNode :=
      fun c hc ↦ PQTree.mem_binaryNodes_iff c μ
    constructor
    · rintro (hself | ⟨c, hc, hmem⟩)
      · split_ifs at hself with h2
        · rw [List.mem_singleton] at hself; subst hself
          exact ⟨Or.inl rfl, ⟨cs, Or.inr ⟨rfl, h2⟩⟩⟩
        · exact absurd hself List.not_mem_nil
      · obtain ⟨hs, hb⟩ := (hrec c hc).mp hmem
        exact ⟨Or.inr ⟨c, hc, hs⟩, hb⟩
    · rintro ⟨rfl | ⟨c, hc, hs⟩, hb⟩
      · obtain ⟨ds, (⟨h, _⟩ | ⟨h, h2⟩)⟩ := hb
        · cases h
        · cases h; exact Or.inl (by simp [h2])
      · exact Or.inr ⟨c, hc, (hrec c hc).mpr ⟨hs, hb⟩⟩
  | .qNode cs =>
    rw [binaryNodes, List.mem_append, List.mem_flatMap, isSubtreeOf_qNode]
    have hrec : ∀ c ∈ cs, μ ∈ c.binaryNodes ↔ μ.IsSubtreeOf c ∧ μ.IsBinaryNode :=
      fun c hc ↦ PQTree.mem_binaryNodes_iff c μ
    constructor
    · rintro (hself | ⟨c, hc, hmem⟩)
      · split_ifs at hself with h3
        · rw [List.mem_singleton] at hself; subst hself
          exact ⟨Or.inl rfl, ⟨cs, Or.inl ⟨rfl, h3⟩⟩⟩
        · exact absurd hself List.not_mem_nil
      · obtain ⟨hs, hb⟩ := (hrec c hc).mp hmem
        exact ⟨Or.inr ⟨c, hc, hs⟩, hb⟩
    · rintro ⟨rfl | ⟨c, hc, hs⟩, hb⟩
      · obtain ⟨ds, (⟨h, h3⟩ | ⟨h, _⟩)⟩ := hb
        · cases h; exact Or.inl (by simp [h3])
        · cases h
      · exact Or.inr ⟨c, hc, (hrec c hc).mpr ⟨hs, hb⟩⟩
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- `T.pNodes3` is duplicate-free when `T` is canonical. -/
theorem PQTree.pNodes3_nodup {α : Type*} {T : PQTree α}
    (hnd : T.leavesList.Nodup) (hcan : T.IsCanonicalSubtree) : T.pNodes3.Nodup := by
  match T with
  | .null => exact absurd hcan not_isCanonicalSubtree_null
  | .empty => exact absurd hcan not_isCanonicalSubtree_empty
  | .leaf _ => simp [pNodes3]
  | .pNode cs =>
    rw [pNodes3, List.nodup_append]
    rw [isCanonicalSubtree_pNode] at hcan
    rw [PQTree.leavesList_pNode] at hnd
    have hflat : ∀ ds : List (PQTree α),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.pNode cs)) →
        (ds.flatMap PQTree.leavesList).Nodup →
        (∀ c ∈ ds, c.IsCanonicalSubtree) →
        (ds.flatMap PQTree.pNodes3).Nodup := by
      intro ds hsz hnd' hc'
      induction ds with
      | nil => simp
      | cons c rest ih =>
        rw [List.flatMap_cons, List.nodup_append] at hnd' ⊢
        refine ⟨pNodes3_nodup hnd'.1 (hc' c List.mem_cons_self),
          ih (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx)) hnd'.2.1
            (fun x hx ↦ hc' x (List.mem_cons_of_mem _ hx)), ?_⟩
        intro a ha b hb hab
        subst hab
        rw [PQTree.mem_pNodes3_iff] at ha
        rw [List.mem_flatMap] at hb
        obtain ⟨c₂, hc₂, ha₂⟩ := hb
        rw [PQTree.mem_pNodes3_iff] at ha₂
        have hpos := PQTree.length_leavesList_pos_of_isNonNullSubtree a
          (ha.1.isCanonicalSubtree (hc' c List.mem_cons_self)).isNonNullSubtree
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hpos
        exact hnd'.2.2 x (ha.1.leavesList_subset x hx) x
          (List.mem_flatMap.mpr ⟨c₂, hc₂, ha₂.1.leavesList_subset x hx⟩) rfl
    refine ⟨by split_ifs <;> simp, hflat cs (fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.pNode.sizeOf_spec]; omega) hnd hcan.2,
      fun a ha b hb hab ↦ ?_⟩
    subst hab
    split_ifs at ha with h3
    · rw [List.mem_singleton] at ha; subst ha
      rw [List.mem_flatMap] at hb
      obtain ⟨c, hc, hmem⟩ := hb
      have hsub := ((mem_pNodes3_iff c _).mp hmem).1
      have h1 := hsub.sizeOf_le
      have h2 := List.sizeOf_lt_of_mem hc
      simp only [PQTree.pNode.sizeOf_spec] at h1
      omega
    · exact absurd ha List.not_mem_nil
  | .qNode cs =>
    rw [pNodes3]
    rw [isCanonicalSubtree_qNode] at hcan
    rw [PQTree.leavesList_qNode] at hnd
    have hflat : ∀ ds : List (PQTree α),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.qNode cs)) →
        (ds.flatMap PQTree.leavesList).Nodup →
        (∀ c ∈ ds, c.IsCanonicalSubtree) →
        (ds.flatMap PQTree.pNodes3).Nodup := by
      intro ds hsz hnd' hc'
      induction ds with
      | nil => simp
      | cons c rest ih =>
        rw [List.flatMap_cons, List.nodup_append] at hnd' ⊢
        refine ⟨pNodes3_nodup hnd'.1 (hc' c List.mem_cons_self),
          ih (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx)) hnd'.2.1
            (fun x hx ↦ hc' x (List.mem_cons_of_mem _ hx)), ?_⟩
        intro a ha b hb hab
        subst hab
        rw [PQTree.mem_pNodes3_iff] at ha
        rw [List.mem_flatMap] at hb
        obtain ⟨c₂, hc₂, ha₂⟩ := hb
        rw [PQTree.mem_pNodes3_iff] at ha₂
        have hpos := PQTree.length_leavesList_pos_of_isNonNullSubtree a
          (ha.1.isCanonicalSubtree (hc' c List.mem_cons_self)).isNonNullSubtree
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hpos
        exact hnd'.2.2 x (ha.1.leavesList_subset x hx) x
          (List.mem_flatMap.mpr ⟨c₂, hc₂, ha₂.1.leavesList_subset x hx⟩) rfl
    exact hflat cs (fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.qNode.sizeOf_spec]; omega) hnd hcan.2
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := hsz c List.mem_cons_self
    first | simp only [PQTree.pNode.sizeOf_spec] at hlt ⊢; exact hlt
          | simp only [PQTree.qNode.sizeOf_spec] at hlt ⊢; exact hlt

/-- Sum of `(μ.children.length - 2)` over `T.pNodes3` equals `T.phi`. -/
theorem PQTree.sum_pNodes3_sub_two {α : Type*} (T : PQTree α) :
    (T.pNodes3.map fun μ ↦ μ.children.length - 2).sum = T.phi := by
  match T with
  | .null => simp [pNodes3, phi]
  | .empty => simp [pNodes3, phi]
  | .leaf _ => simp [pNodes3, phi]
  | .pNode cs =>
    rw [pNodes3, phi_pNode, List.map_append, List.sum_append, List.map_flatMap]
    have hrec : ∀ ds : List (PQTree α),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.pNode cs)) →
        (ds.flatMap fun c ↦ c.pNodes3.map fun μ ↦ μ.children.length - 2).sum =
        (ds.map PQTree.phi).sum := by
      intro ds hsz
      induction ds with
      | nil => simp
      | cons c rest ih =>
        rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons,
          sum_pNodes3_sub_two c, ih (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx))]
    rw [hrec cs (fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.pNode.sizeOf_spec]; omega)]
    split_ifs with h3
    · simp [PQTree.children]
    · simp only [List.map_nil, List.sum_nil, zero_add]
      omega
  | .qNode cs =>
    rw [pNodes3, phi_qNode, List.map_flatMap]
    have hrec : ∀ ds : List (PQTree α),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.qNode cs)) →
        (ds.flatMap fun c ↦ c.pNodes3.map fun μ ↦ μ.children.length - 2).sum =
        (ds.map PQTree.phi).sum := by
      intro ds hsz
      induction ds with
      | nil => simp
      | cons c rest ih =>
        rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons,
          sum_pNodes3_sub_two c, ih (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx))]
    exact hrec cs (fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.qNode.sizeOf_spec]; omega)
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := hsz c List.mem_cons_self
    first | simp only [PQTree.pNode.sizeOf_spec] at hlt ⊢; exact hlt
          | simp only [PQTree.qNode.sizeOf_spec] at hlt ⊢; exact hlt

/-- `T.binaryNodes.length ≤ T.nodeCount`. -/
theorem PQTree.binaryNodes_length_le {α : Type*} (T : PQTree α) :
    T.binaryNodes.length ≤ T.nodeCount := by
  match T with
  | .null => simp [binaryNodes]
  | .empty => simp [binaryNodes]
  | .leaf _ => simp [binaryNodes]
  | .pNode cs =>
    rw [binaryNodes, List.length_append, List.length_flatMap, nodeCount_pNode]
    have hsum : ∀ ds : List (PQTree α),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.pNode cs)) →
        (ds.map fun c ↦ c.binaryNodes.length).sum ≤ (ds.map PQTree.nodeCount).sum := by
      intro ds hsz
      induction ds with
      | nil => simp
      | cons c rest ih =>
        have h1 := binaryNodes_length_le c
        have h2 := ih (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons]; omega
    have hle := hsum cs (fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.pNode.sizeOf_spec]; omega)
    split_ifs <;> simp <;> omega
  | .qNode cs =>
    rw [binaryNodes, List.length_append, List.length_flatMap, nodeCount_qNode]
    have hsum : ∀ ds : List (PQTree α),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.qNode cs)) →
        (ds.map fun c ↦ c.binaryNodes.length).sum ≤ (ds.map PQTree.nodeCount).sum := by
      intro ds hsz
      induction ds with
      | nil => simp
      | cons c rest ih =>
        have h1 := binaryNodes_length_le c
        have h2 := ih (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons]; omega
    have hle := hsum cs (fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.qNode.sizeOf_spec]; omega)
    split_ifs <;> simp <;> omega
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := hsz c List.mem_cons_self
    first | simp only [PQTree.pNode.sizeOf_spec] at hlt ⊢; exact hlt
          | simp only [PQTree.qNode.sizeOf_spec] at hlt ⊢; exact hlt

/-- `T.pNodes3.length ≤ T.phi`. -/
theorem PQTree.pNodes3_length_le_phi {α : Type*} (T : PQTree α) :
    T.pNodes3.length ≤ T.phi := by
  have hsum := sum_pNodes3_sub_two T
  rw [← hsum]
  have hgen : ∀ l : List (PQTree α), (∀ μ ∈ l, μ.IsPNode3) →
      l.length ≤ (l.map fun μ ↦ μ.children.length - 2).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons μ rest ih =>
      obtain ⟨cs, rfl, h3⟩ := hl μ List.mem_cons_self
      have h2 := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
      have hch : (PQTree.pNode cs).children = cs := rfl
      rw [List.length_cons, List.map_cons, List.sum_cons, hch]
      omega
  exact hgen T.pNodes3 fun μ hμ ↦ ((mem_pNodes3_iff T μ).mp hμ).2

/-! ### Unique Lowest Common Ancestor (`IsSplitNode`) -/

/-- Node `v` splits leaves `x` and `y` into two distinct children. -/
def IsSplitNode {α : Type*} (v : PQTree α) (x y : α) : Prop :=
  ∃ (i j : ℕ) (hi : i < v.children.length) (hj : j < v.children.length),
    i ≠ j ∧ x ∈ (v.children[i]'hi).leavesList ∧ y ∈ (v.children[j]'hj).leavesList

/-- Characterization of `IsSplitNode`. -/
theorem isSplitNode_iff {α : Type*} (v : PQTree α) (x y : α) :
    IsSplitNode v x y ↔
      ∃ (i j : ℕ) (hi : i < v.children.length) (hj : j < v.children.length),
        i ≠ j ∧ x ∈ (v.children[i]'hi).leavesList ∧ y ∈ (v.children[j]'hj).leavesList := Iff.rfl

/-- Symmetry of `IsSplitNode`. -/
theorem IsSplitNode.symm {α : Type*} {v : PQTree α} {x y : α} (h : IsSplitNode v x y) :
    IsSplitNode v y x := by
  obtain ⟨i, j, hi, hj, hij, hx, hy⟩ := h
  exact ⟨j, i, hj, hi, hij.symm, hy, hx⟩

/-- Both leaves of `IsSplitNode v x y` belong to `v.leavesList`. -/
theorem IsSplitNode.mem_left {α : Type*} {v : PQTree α} {x y : α} (h : IsSplitNode v x y) :
    x ∈ v.leavesList := by
  obtain ⟨i, _, hi, _, _, hx, _⟩ := h
  cases v with
  | null | empty | leaf _ => simp [PQTree.children] at hi
  | pNode cs =>
    rw [PQTree.leavesList_pNode, List.mem_flatMap]
    exact ⟨cs[i]'hi, List.getElem_mem hi, hx⟩
  | qNode cs =>
    rw [PQTree.leavesList_qNode, List.mem_flatMap]
    exact ⟨cs[i]'hi, List.getElem_mem hi, hx⟩

/-- Right leaf of `IsSplitNode v x y` belongs to `v.leavesList`. -/
theorem IsSplitNode.mem_right {α : Type*} {v : PQTree α} {x y : α} (h : IsSplitNode v x y) :
    y ∈ v.leavesList := h.symm.mem_left

/-- Every two distinct leaves of a canonical subtree have a split-node subtree. -/
theorem exists_splitNode_of_mem_leavesList {α : Type*} {T : PQTree α}
    (hnd : T.leavesList.Nodup) (hcan : T.IsCanonicalSubtree)
    {x y : α} (hx : x ∈ T.leavesList) (hy : y ∈ T.leavesList) (hne : x ≠ y) :
    ∃ v, v.IsSubtreeOf T ∧ IsSplitNode v x y := by
  match T with
  | .null => exact absurd hcan PQTree.not_isCanonicalSubtree_null
  | .empty => exact absurd hcan PQTree.not_isCanonicalSubtree_empty
  | .leaf a =>
    simp only [PQTree.leavesList_leaf, List.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  | .pNode cs =>
    rw [PQTree.isCanonicalSubtree_pNode] at hcan
    rw [PQTree.leavesList_pNode] at hx hy hnd
    obtain ⟨c₁, hc₁, hx₁⟩ := List.mem_flatMap.mp hx
    obtain ⟨c₂, hc₂, hy₂⟩ := List.mem_flatMap.mp hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc₂
    by_cases hij : i = j
    · subst hij
      obtain ⟨v, hv, hsp⟩ := exists_splitNode_of_mem_leavesList
        (nodup_child_leavesList hnd hc₁) (hcan.2 _ hc₁) hx₁ hy₂ hne
      exact ⟨v, .pChild hc₁ hv, hsp⟩
    · exact ⟨.pNode cs, .refl, ⟨i, j, hi, hj, hij, hx₁, hy₂⟩⟩
  | .qNode cs =>
    rw [PQTree.isCanonicalSubtree_qNode] at hcan
    rw [PQTree.leavesList_qNode] at hx hy hnd
    obtain ⟨c₁, hc₁, hx₁⟩ := List.mem_flatMap.mp hx
    obtain ⟨c₂, hc₂, hy₂⟩ := List.mem_flatMap.mp hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc₂
    by_cases hij : i = j
    · subst hij
      obtain ⟨v, hv, hsp⟩ := exists_splitNode_of_mem_leavesList
        (nodup_child_leavesList hnd hc₁) (hcan.2 _ hc₁) hx₁ hy₂ hne
      exact ⟨v, .qChild hc₁ hv, hsp⟩
    · exact ⟨.qNode cs, .refl, ⟨i, j, hi, hj, hij, hx₁, hy₂⟩⟩
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc₁
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- The split node of two leaves in a `Nodup` PQ-tree is unique. -/
theorem unique_splitNode {α : Type*} {T v₁ v₂ : PQTree α}
    (hnd : T.leavesList.Nodup) {x y : α}
    (hv₁ : v₁.IsSubtreeOf T) (hs₁ : IsSplitNode v₁ x y)
    (hv₂ : v₂.IsSubtreeOf T) (hs₂ : IsSplitNode v₂ x y) : v₁ = v₂ := by
  have haux : ∀ {a b : PQTree α}, a.IsSubtreeOf b → b.leavesList.Nodup →
      IsSplitNode a x y → IsSplitNode b x y → a = b := by
    intro a b hab hndb hsa hsb
    cases hab with
    | refl => rfl
    | pChild hc hsub =>
      exfalso
      rw [PQTree.leavesList_pNode] at hndb
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨i, j, hi, hj, hij, hxi, hyj⟩ := hsb
      have hxk := hsub.leavesList_subset x hsa.mem_left
      have hyk := hsub.leavesList_subset y hsa.mem_right
      have hik : i = k := by
        by_contra hne; exact disjoint_getElem_leavesList hndb hi hk hne hxi hxk
      have hjk : j = k := by
        by_contra hne; exact disjoint_getElem_leavesList hndb hj hk hne hyj hyk
      exact hij (hik.trans hjk.symm)
    | qChild hc hsub =>
      exfalso
      rw [PQTree.leavesList_qNode] at hndb
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨i, j, hi, hj, hij, hxi, hyj⟩ := hsb
      have hxk := hsub.leavesList_subset x hsa.mem_left
      have hyk := hsub.leavesList_subset y hsa.mem_right
      have hik : i = k := by
        by_contra hne; exact disjoint_getElem_leavesList hndb hi hk hne hxi hxk
      have hjk : j = k := by
        by_contra hne; exact disjoint_getElem_leavesList hndb hj hk hne hyj hyk
      exact hij (hik.trans hjk.symm)
  rcases PQTree.isSubtreeOf_or_disjoint hnd hv₁ hv₂ with h12 | h21 | hdisj
  · exact haux h12 (hv₂.nodup hnd) hs₁ hs₂
  · exact (haux h21 (hv₁.nodup hnd) hs₂ hs₁).symm
  · exact absurd hs₂.mem_left (hdisj x hs₁.mem_left)

end Papers.arxiv_2502_16621
