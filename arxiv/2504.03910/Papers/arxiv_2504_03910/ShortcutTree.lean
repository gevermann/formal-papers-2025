module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Tight analysis of the
   primal-dual method for edge-covering pliable set families", arXiv:2504.03910,
   https://arxiv.org/abs/2504.03910. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Weighted Black-White Rooted Trees and Token Charging Bounds

Abstract rooted-tree combinatorics underlying Sections 2, 3, and 4 of `arXiv:2504.03910`:

* `RootedTree` and `BlackWhiteTree`: finite rooted trees where every leaf and every non-root
  node with exactly one child is black (`main.tex:449-454`).
* Size bounds: $|W| \le |L| \le |B|$, and $|W| \le |B| - 1$ when the root is black or has at
  least $2$ children (`main.tex:453`).
* Lemma `l:7` (`main.tex:494-509`): if a black-white tree with edge weights $\le 5$ has no bad
  pair, then $w(I) \le 7|B| - 2$.
* Weight-redistribution argument (`main.tex:528-534`): Lemma `l:pliable` properties imply
  $w(I) \le 7|B| - 2$.
* Lemma `l:tree''` (`main.tex:786-843`): token-charging bound
  $w(I) \le 3|B| + |L| + 2|B^*| - 2$ (and $-4$ when the root is black or has $\ge 2$ children),
  plus leaf-avoiding selection of $B^*$ for Lemma `l:5C`.
-/

public section

namespace Papers.arxiv_2504_03910

open Finset

variable {α : Type*}

section RootedTree

/-- A finite rooted tree on a vertex set `nodes : Finset α`, represented by its root, parent
map, and a strict depth witness ensuring acyclicity. -/
structure RootedTree (α : Type*) where
  /-- The finite set of tree nodes. -/
  nodes : Finset α
  /-- The root node. -/
  root : α
  /-- The parent map on non-root nodes. -/
  parent : α → α
  /-- A depth function strictly decreasing along `parent`, certifying acyclicity. -/
  depth : α → ℕ
  /-- The root belongs to `nodes`. -/
  root_mem : root ∈ nodes
  /-- Every non-root node has its parent in `nodes`. -/
  parent_mem : ∀ v ∈ nodes, v ≠ root → parent v ∈ nodes
  /-- Moving to the parent strictly decreases `depth`. -/
  depth_parent_lt : ∀ v ∈ nodes, v ≠ root → depth (parent v) < depth v

/-- `T.IsDesc v u` means `v` is a descendant of `u` (equivalently `u` is an ancestor of `v`,
reflexive-transitive closure of `parent`). -/
inductive RootedTree.IsDesc (T : RootedTree α) : α → α → Prop
  | refl (v : α) (hv : v ∈ T.nodes) : T.IsDesc v v
  | step {v u : α} (hv : v ∈ T.nodes) (hne : v ≠ T.root)
      (h : T.IsDesc (T.parent v) u) : T.IsDesc v u

/-- Both endpoints of `IsDesc` lie in `T.nodes`. -/
theorem RootedTree.IsDesc.mem_left {T : RootedTree α} {v u : α} (h : T.IsDesc v u) :
    v ∈ T.nodes := by
  cases h with
  | refl _ hv => exact hv
  | step hv _ _ => exact hv

/-- Both endpoints of `IsDesc` lie in `T.nodes`. -/
theorem RootedTree.IsDesc.mem_right {T : RootedTree α} {v u : α} (h : T.IsDesc v u) :
    u ∈ T.nodes := by
  induction h with
  | refl _ hv => exact hv
  | step _ _ _ ih => exact ih

/-- Transitivity of `IsDesc`. -/
theorem RootedTree.IsDesc.trans {T : RootedTree α} {x y z : α}
    (h1 : T.IsDesc x y) (h2 : T.IsDesc y z) : T.IsDesc x z := by
  induction h1 with
  | refl _ _ => exact h2
  | step hv hne _ ih => exact .step hv hne (ih h2)

/-- `IsDesc v u` implies `depth u ≤ depth v`. -/
theorem RootedTree.IsDesc.depth_le {T : RootedTree α} {v u : α} (h : T.IsDesc v u) :
    T.depth u ≤ T.depth v := by
  induction h with
  | refl _ _ => exact le_rfl
  | step hv hne _ ih => exact le_trans ih (le_of_lt (T.depth_parent_lt _ hv hne))

/-- If `v` is a proper descendant of `u`, then `depth u < depth v`. -/
theorem RootedTree.IsDesc.depth_lt_of_ne {T : RootedTree α} {v u : α}
    (h : T.IsDesc v u) (hne : v ≠ u) : T.depth u < T.depth v := by
  cases h with
  | refl _ _ => exact False.elim (hne rfl)
  | step hv hnr h' => exact lt_of_le_of_lt h'.depth_le (T.depth_parent_lt _ hv hnr)

/-- Antisymmetry of `IsDesc`. -/
theorem RootedTree.IsDesc.antisymm {T : RootedTree α} {v u : α}
    (h1 : T.IsDesc v u) (h2 : T.IsDesc u v) : v = u := by
  by_contra hne
  have hlt1 := h1.depth_lt_of_ne hne
  have hlt2 := h2.depth_lt_of_ne (Ne.symm hne)
  omega

/-- Every node in `T` is a descendant of `T.root`. -/
theorem RootedTree.isDesc_root (T : RootedTree α) : ∀ v ∈ T.nodes, T.IsDesc v T.root := by
  intro v hv
  suffices ∀ d, ∀ x ∈ T.nodes, T.depth x ≤ d → T.IsDesc x T.root from this (T.depth v) v hv le_rfl
  intro d
  induction d with
  | zero =>
    intro x hx hdx
    by_cases hxr : x = T.root
    · exact hxr ▸ .refl T.root T.root_mem
    · have hlt := T.depth_parent_lt x hx hxr
      omega
  | succ d ih =>
    intro x hx hdx
    by_cases hxr : x = T.root
    · exact hxr ▸ .refl T.root T.root_mem
    · have hlt := T.depth_parent_lt x hx hxr
      exact .step hx hxr (ih (T.parent x) (T.parent_mem x hx hxr) (by omega))

/-- If `v` is a proper descendant of `u`, then `v ≠ T.root` and `T.parent v` is a descendant of
`u`. -/
theorem RootedTree.IsDesc.parent_isDesc {T : RootedTree α} {v u : α}
    (h : T.IsDesc v u) (hne : v ≠ u) : v ≠ T.root ∧ T.IsDesc (T.parent v) u := by
  cases h with
  | refl _ _ => exact False.elim (hne rfl)
  | step _ hnr h' => exact ⟨hnr, h'⟩

/-- The ancestors of any node `v` are linearly ordered by `IsDesc`. -/
theorem RootedTree.IsDesc.linear {T : RootedTree α} {v u₁ u₂ : α}
    (h1 : T.IsDesc v u₁) (h2 : T.IsDesc v u₂) : T.IsDesc u₁ u₂ ∨ T.IsDesc u₂ u₁ := by
  induction h1 with
  | refl _ _ => exact Or.inl h2
  | @step v' _ hv hne h1' ih =>
    by_cases hvu₂ : v' = u₂
    · exact Or.inr (hvu₂ ▸ .step hv hne h1')
    · exact ih (h2.parent_isDesc hvu₂).2

/-- Children of a node `u` in `T`. -/
noncomputable def RootedTree.children (T : RootedTree α) (u : α) : Finset α := by
  classical
  exact T.nodes.filter fun v ↦ v ≠ T.root ∧ T.parent v = u

/-- Membership in `T.children u`. -/
theorem RootedTree.mem_children {T : RootedTree α} {u v : α} :
    v ∈ T.children u ↔ v ∈ T.nodes ∧ v ≠ T.root ∧ T.parent v = u := by
  classical
  simp [RootedTree.children]

/-- Leaves of `T` (nodes with no children). -/
noncomputable def RootedTree.leaves (T : RootedTree α) : Finset α := by
  classical
  exact T.nodes.filter fun v ↦ T.children v = ∅

/-- Membership in `T.leaves`. -/
theorem RootedTree.mem_leaves {T : RootedTree α} {v : α} :
    v ∈ T.leaves ↔ v ∈ T.nodes ∧ T.children v = ∅ := by
  classical
  simp [RootedTree.leaves]

/-- The edge set of `T`, indexed by non-root nodes `v ∈ T.nodes \ {T.root}` (representing the
parent edge `(v, T.parent v)`). -/
noncomputable def RootedTree.edges (T : RootedTree α) : Finset α := by
  classical
  exact T.nodes.erase T.root

/-- Membership in `T.edges`. -/
theorem RootedTree.mem_edges {T : RootedTree α} {e : α} :
    e ∈ T.edges ↔ e ≠ T.root ∧ e ∈ T.nodes := by
  classical
  simp [RootedTree.edges]

/-- The rooted subtree `T_u` consisting of `u` and all its descendants (`main.tex:819`). -/
noncomputable def RootedTree.subtree (T : RootedTree α) (u : α) : Finset α := by
  classical
  exact T.nodes.filter fun v ↦ T.IsDesc v u

/-- Membership in `T.subtree u`. -/
theorem RootedTree.mem_subtree {T : RootedTree α} {u v : α} :
    v ∈ T.subtree u ↔ T.IsDesc v u := by
  classical
  simp only [RootedTree.subtree, mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem_left, h⟩⟩

/-- `T.subtree T.root = T.nodes`. -/
theorem RootedTree.subtree_root (T : RootedTree α) : T.subtree T.root = T.nodes := by
  ext v
  rw [RootedTree.mem_subtree]
  exact ⟨fun h ↦ h.mem_left, T.isDesc_root v⟩

/-- `u` belongs to its own subtree `T.subtree u`. -/
theorem RootedTree.mem_subtree_self {T : RootedTree α} {u : α} (hu : u ∈ T.nodes) :
    u ∈ T.subtree u :=
  RootedTree.mem_subtree.mpr (.refl u hu)

/-- Every proper descendant of `u` lies in `T.subtree c` for a unique child `c ∈ T.children u`. -/
theorem RootedTree.exists_unique_child_isDesc {T : RootedTree α} {v u : α}
    (h : T.IsDesc v u) (hne : v ≠ u) :
    ∃ c ∈ T.children u, T.IsDesc v c := by
  induction h with
  | refl _ _ => exact False.elim (hne rfl)
  | @step v' u' hv hnr h' ih =>
    by_cases hp : T.parent v' = u'
    · exact ⟨v', RootedTree.mem_children.mpr ⟨hv, hnr, hp⟩, .refl v' hv⟩
    · obtain ⟨c, hc, hpc⟩ := ih hp
      exact ⟨c, hc, .step hv hnr hpc⟩

/-- Subtrees of distinct children of `u` are pairwise disjoint. -/
theorem RootedTree.subtree_children_disjoint {T : RootedTree α} {u c₁ c₂ : α}
    (hc₁ : c₁ ∈ T.children u) (hc₂ : c₂ ∈ T.children u) (hne : c₁ ≠ c₂) :
    Disjoint (T.subtree c₁) (T.subtree c₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have h1 := RootedTree.mem_subtree.mp hv₁
  have h2 := RootedTree.mem_subtree.mp hv₂
  rcases h1.linear h2 with h12 | h21
  · have ⟨_, hp⟩ := h12.parent_isDesc hne
    have hpu : T.parent c₁ = u := (RootedTree.mem_children.mp hc₁).2.2
    rw [hpu] at hp
    have hc₂_lt : T.depth u < T.depth c₂ :=
      (RootedTree.mem_children.mp hc₂).2.2 ▸
        T.depth_parent_lt c₂ (RootedTree.mem_children.mp hc₂).1 (RootedTree.mem_children.mp hc₂).2.1
    have hle := hp.depth_le
    omega
  · have ⟨_, hp⟩ := h21.parent_isDesc (Ne.symm hne)
    have hpu : T.parent c₂ = u := (RootedTree.mem_children.mp hc₂).2.2
    rw [hpu] at hp
    have hc₁_lt : T.depth u < T.depth c₁ :=
      (RootedTree.mem_children.mp hc₁).2.2 ▸
        T.depth_parent_lt c₁ (RootedTree.mem_children.mp hc₁).1 (RootedTree.mem_children.mp hc₁).2.1
    have hle := hp.depth_le
    omega

/-- Decomposition of `T.subtree u` into `{u}` and the disjoint union of child subtrees. -/
theorem RootedTree.subtree_eq_insert_biUnion [DecidableEq α] {T : RootedTree α} {u : α}
    (hu : u ∈ T.nodes) :
    T.subtree u = insert u ((T.children u).biUnion T.subtree) := by
  ext v
  simp only [RootedTree.mem_subtree, mem_insert, mem_biUnion]
  constructor
  · intro hv
    by_cases hvu : v = u
    · exact Or.inl hvu
    · exact Or.inr (T.exists_unique_child_isDesc hv hvu)
  · rintro (hvu | ⟨c, hc, hvc⟩)
    · exact hvu ▸ .refl u hu
    · have hc' := RootedTree.mem_children.mp hc
      exact hvc.trans (.step hc'.1 hc'.2.1 (hc'.2.2 ▸ .refl u hu))

/-- `u` does not lie in any child's subtree. -/
theorem RootedTree.notMem_subtree_child {T : RootedTree α} {u c : α} (hc : c ∈ T.children u) :
    u ∉ T.subtree c := by
  intro hu
  have h1 := RootedTree.mem_subtree.mp hu
  have hc' := RootedTree.mem_children.mp hc
  have hlt : T.depth u < T.depth c := hc'.2.2 ▸ T.depth_parent_lt c hc'.1 hc'.2.1
  have hle := h1.depth_le
  omega

/-- Every child's subtree has strictly fewer nodes than `T.subtree u`. -/
theorem RootedTree.card_subtree_child_lt {T : RootedTree α} {u c : α}
    (hu : u ∈ T.nodes) (hc : c ∈ T.children u) :
    #(T.subtree c) < #(T.subtree u) := by
  have hsub : T.subtree c ⊂ T.subtree u := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, T.mem_subtree_self hu, T.notMem_subtree_child hc⟩
    · intro v hv
      have hc' := RootedTree.mem_children.mp hc
      exact RootedTree.mem_subtree.mpr
        ((RootedTree.mem_subtree.mp hv).trans (.step hc'.1 hc'.2.1 (hc'.2.2 ▸ .refl u hu)))
  exact Finset.card_lt_card hsub

/-- Bottom-up induction principle on `T.nodes`. -/
theorem RootedTree.bottom_up_ind {T : RootedTree α} (P : α → Prop)
    (hstep : ∀ u ∈ T.nodes, (∀ c ∈ T.children u, P c) → P u) :
    ∀ u ∈ T.nodes, P u := by
  suffices ∀ n, ∀ u ∈ T.nodes, #(T.subtree u) ≤ n → P u from
    fun u hu ↦ this #(T.subtree u) u hu le_rfl
  intro n
  induction n with
  | zero =>
    intro u hu h0
    have hpos : 0 < #(T.subtree u) := Finset.card_pos.mpr ⟨u, T.mem_subtree_self hu⟩
    omega
  | succ n ih =>
    intro u hu hle
    refine hstep u hu fun c hc ↦ ?_
    have hc_mem : c ∈ T.nodes := (RootedTree.mem_children.mp hc).1
    have hlt := T.card_subtree_child_lt hu hc
    exact ih c hc_mem (by omega)

/-- Every node has a leaf in its subtree. -/
theorem RootedTree.exists_leaf_isDesc (T : RootedTree α) :
    ∀ u ∈ T.nodes, ∃ l ∈ T.leaves, T.IsDesc l u := by
  refine T.bottom_up_ind (fun u ↦ ∃ l ∈ T.leaves, T.IsDesc l u) fun u hu ih ↦ ?_
  by_cases hemp : T.children u = ∅
  · exact ⟨u, RootedTree.mem_leaves.mpr ⟨hu, hemp⟩, .refl u hu⟩
  · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨l, hl, hlc⟩ := ih c hc
    have hc' := RootedTree.mem_children.mp hc
    exact ⟨l, hl, hlc.trans (.step hc'.1 hc'.2.1 (hc'.2.2 ▸ .refl u hu))⟩

/-- Sum of any function over `T.subtree u` decomposes into `f u` plus sums over child subtrees. -/
theorem RootedTree.sum_subtree {T : RootedTree α} {u : α} (hu : u ∈ T.nodes) (f : α → ℕ) :
    ∑ v ∈ T.subtree u, f v = f u + ∑ c ∈ T.children u, ∑ v ∈ T.subtree c, f v := by
  classical
  rw [T.subtree_eq_insert_biUnion hu, Finset.sum_insert, Finset.sum_biUnion]
  · intro c₁ hc₁ c₂ hc₂ hne
    exact T.subtree_children_disjoint hc₁ hc₂ hne
  · simp only [mem_biUnion, not_exists, not_and]
    intro c hc
    exact T.notMem_subtree_child hc

end RootedTree

section BlackWhiteTree

/-- A weighted **black-white** rooted tree (`main.tex:438-454`): every leaf and every non-root
node with exactly one child is black. -/
structure BlackWhiteTree (α : Type*) extends RootedTree α where
  /-- The set of black nodes $B$. -/
  isBlack : Set α
  /-- Weight $w(e)$ on each edge `e ∈ edges` (indexed by its lower endpoint). -/
  weight : α → ℕ
  /-- Every leaf is black (`main.tex:449`). -/
  leaf_black : ∀ v ∈ toRootedTree.leaves, v ∈ isBlack
  /-- Every non-root node with exactly one child is black (`main.tex:449`). -/
  one_child_black : ∀ v ∈ toRootedTree.nodes, v ≠ toRootedTree.root →
    #(toRootedTree.children v) = 1 → v ∈ isBlack

/-- The set $B$ of black nodes of `T`. -/
noncomputable def BlackWhiteTree.blackNodes (T : BlackWhiteTree α) : Finset α := by
  classical
  exact T.nodes.filter fun v ↦ v ∈ T.isBlack

/-- The set $W$ of white nodes of `T`. -/
noncomputable def BlackWhiteTree.whiteNodes (T : BlackWhiteTree α) : Finset α := by
  classical
  exact T.nodes.filter fun v ↦ v ∉ T.isBlack

/-- Total edge weight $w(I) = \sum_{e \in I} w(e)$ (`main.tex:445`). -/
noncomputable def BlackWhiteTree.totalWeight (T : BlackWhiteTree α) : ℕ :=
  ∑ e ∈ T.edges, T.weight e

/-- Semantic formula for `T.totalWeight`. -/
theorem BlackWhiteTree.totalWeight_eq (T : BlackWhiteTree α) :
    T.totalWeight = ∑ e ∈ T.edges, T.weight e := by rfl

/-- An edge `e` is **heavy** if $w(e) \ge 3$ (`main.tex:484`). -/
def BlackWhiteTree.IsHeavy (T : BlackWhiteTree α) (e : α) : Prop :=
  e ∈ T.edges ∧ 3 ≤ T.weight e

/-- Semantic characterization of `T.IsHeavy`. -/
theorem BlackWhiteTree.isHeavy_iff {T : BlackWhiteTree α} {e : α} :
    T.IsHeavy e ↔ e ∈ T.edges ∧ 3 ≤ T.weight e := by rfl

/-- Edge `e` lies strictly below edge `e'` ($e \prec e'$, `main.tex:482-483`): `T.parent e` is
a descendant of `e'`. -/
def BlackWhiteTree.EdgeBelow (T : BlackWhiteTree α) (e e' : α) : Prop :=
  e ∈ T.edges ∧ e' ∈ T.edges ∧ T.IsDesc (T.parent e) e'

/-- Semantic characterization of `T.EdgeBelow`. -/
theorem BlackWhiteTree.edgeBelow_iff {T : BlackWhiteTree α} {e e' : α} :
    T.EdgeBelow e e' ↔ e ∈ T.edges ∧ e' ∈ T.edges ∧ T.IsDesc (T.parent e) e' := by rfl

/-- An ordered pair `(e, e')` of heavy edges is a **bad pair** if $e \prec e'$ and every node on
the path between `T.parent e` and `e'` (inclusive) is white (`main.tex:485-486`). -/
def BlackWhiteTree.IsBadPair (T : BlackWhiteTree α) (e e' : α) : Prop :=
  T.IsHeavy e ∧ T.IsHeavy e' ∧ T.EdgeBelow e e' ∧
    ∀ x ∈ T.nodes, T.IsDesc (T.parent e) x → T.IsDesc x e' → x ∉ T.isBlack

/-- Semantic characterization of `T.IsBadPair`. -/
theorem BlackWhiteTree.isBadPair_iff {T : BlackWhiteTree α} {e e' : α} :
    T.IsBadPair e e' ↔
      T.IsHeavy e ∧ T.IsHeavy e' ∧ T.EdgeBelow e e' ∧
        ∀ x ∈ T.nodes, T.IsDesc (T.parent e) x → T.IsDesc x e' → x ∉ T.isBlack := by rfl

/-- Membership in `T.blackNodes`. -/
theorem BlackWhiteTree.mem_blackNodes {T : BlackWhiteTree α} {v : α} :
    v ∈ T.blackNodes ↔ v ∈ T.nodes ∧ v ∈ T.isBlack := by
  classical
  simp [BlackWhiteTree.blackNodes]

/-- Membership in `T.whiteNodes`. -/
theorem BlackWhiteTree.mem_whiteNodes {T : BlackWhiteTree α} {v : α} :
    v ∈ T.whiteNodes ↔ v ∈ T.nodes ∧ v ∉ T.isBlack := by
  classical
  simp [BlackWhiteTree.whiteNodes]

/-- `T.leaves ⊆ T.blackNodes`. -/
theorem BlackWhiteTree.leaves_subset_blackNodes (T : BlackWhiteTree α) :
    T.leaves ⊆ T.blackNodes := fun v hv ↦
  T.mem_blackNodes.mpr ⟨(RootedTree.mem_leaves.mp hv).1, T.leaf_black v hv⟩

/-- `#T.leaves ≤ #T.blackNodes` (`main.tex:453`). -/
theorem BlackWhiteTree.card_leaves_le_card_black (T : BlackWhiteTree α) :
    #T.leaves ≤ #T.blackNodes :=
  Finset.card_le_card T.leaves_subset_blackNodes

/-- `#T.nodes = #T.blackNodes + #T.whiteNodes`. -/
theorem BlackWhiteTree.card_nodes_eq_black_add_white (T : BlackWhiteTree α) :
    #T.nodes = #T.blackNodes + #T.whiteNodes := by
  classical
  simp only [BlackWhiteTree.blackNodes, BlackWhiteTree.whiteNodes]
  exact (Finset.card_filter_add_card_filter_not _).symm

/-- `#T.edges + 1 = #T.blackNodes + #T.whiteNodes` (`main.tex:453`). -/
theorem BlackWhiteTree.card_edges_add_one (T : BlackWhiteTree α) :
    #T.edges + 1 = #T.blackNodes + #T.whiteNodes := by
  classical
  rw [← T.card_nodes_eq_black_add_white, RootedTree.edges,
    Finset.card_erase_add_one T.root_mem]

/-- Every non-root white node has at least $2$ children. -/
theorem BlackWhiteTree.two_le_card_children_of_white {T : BlackWhiteTree α} {v : α}
    (hv : v ∈ T.nodes) (hne : v ≠ T.root) (hw : v ∉ T.isBlack) :
    2 ≤ #(T.children v) := by
  have h0 : #(T.children v) ≠ 0 := by
    intro h
    have hemp : T.children v = ∅ := Finset.card_eq_zero.mp h
    exact hw (T.leaf_black v (RootedTree.mem_leaves.mpr ⟨hv, hemp⟩))
  have h1 : #(T.children v) ≠ 1 := fun h ↦ hw (T.one_child_black v hv hne h)
  omega

/-- Subtree leaf-vs-branching bound: in every subtree $T_u$, the number of nodes in $T_u$ with
$\ge 2$ children is strictly less than the number of leaves in $T_u$. -/
private theorem RootedTree.card_branching_add_one_le_leaves [DecidableEq α] (T : RootedTree α) :
    ∀ u ∈ T.nodes,
      (∑ v ∈ T.subtree u, if 2 ≤ #(T.children v) then (1 : ℕ) else 0) + 1 ≤
      ∑ v ∈ T.subtree u, if v ∈ T.leaves then (1 : ℕ) else 0 := by
  refine T.bottom_up_ind _ fun u hu ih ↦ ?_
  rw [T.sum_subtree hu, T.sum_subtree hu]
  by_cases hleaf : T.children u = ∅
  · have hlu : u ∈ T.leaves := RootedTree.mem_leaves.mpr ⟨hu, hleaf⟩
    simp [hleaf, hlu]
  · have hne : (T.children u).Nonempty := Finset.nonempty_iff_ne_empty.mpr hleaf
    have hnotleaf : u ∉ T.leaves := fun h ↦ hleaf (RootedTree.mem_leaves.mp h).2
    have hsum_le :
        (∑ c ∈ T.children u,
          ∑ v ∈ T.subtree c, if 2 ≤ #(T.children v) then (1 : ℕ) else 0) + #(T.children u) ≤
        ∑ c ∈ T.children u, ∑ v ∈ T.subtree c, if v ∈ T.leaves then (1 : ℕ) else 0 := by
      calc
        (∑ c ∈ T.children u,
            ∑ v ∈ T.subtree c, if 2 ≤ #(T.children v) then (1 : ℕ) else 0) + #(T.children u)
          = ∑ c ∈ T.children u,
              ((∑ v ∈ T.subtree c, if 2 ≤ #(T.children v) then (1 : ℕ) else 0) + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
        _ ≤ ∑ c ∈ T.children u, ∑ v ∈ T.subtree c, if v ∈ T.leaves then (1 : ℕ) else 0 :=
              Finset.sum_le_sum fun c hc ↦ ih c hc
    have hpos : 1 ≤ #(T.children u) := Finset.one_le_card.mpr hne
    by_cases h2 : 2 ≤ #(T.children u)
    · simp only [h2, ↓reduceIte, hnotleaf]
      omega
    · simp only [h2, ↓reduceIte, hnotleaf]
      omega

/-- Key size bound (`main.tex:453`): `#T.whiteNodes ≤ #T.leaves` (hence `≤ #T.blackNodes`),
and if the root is black or has $\ge 2$ children then `#T.whiteNodes + 1 ≤ #T.leaves`. -/
theorem BlackWhiteTree.card_white_le_card_leaves (T : BlackWhiteTree α) :
    #T.whiteNodes ≤ #T.leaves := by
  classical
  have hbr := T.toRootedTree.card_branching_add_one_le_leaves T.root T.root_mem
  rw [T.subtree_root] at hbr
  have hleaf_eq : (∑ v ∈ T.nodes, if v ∈ T.leaves then (1 : ℕ) else 0) = #T.leaves := by
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp only [mem_filter, RootedTree.mem_leaves]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  have hwhite_le : #T.whiteNodes ≤
      (∑ v ∈ T.nodes, if 2 ≤ #(T.children v) then (1 : ℕ) else 0) + 1 := by
    have h1 : #T.whiteNodes = ∑ v ∈ T.nodes, if v ∉ T.isBlack then (1 : ℕ) else 0 := by
      simp only [BlackWhiteTree.whiteNodes, Finset.card_filter]
    rw [h1]
    have hsplit := Finset.add_sum_erase T.nodes (fun v ↦ if v ∉ T.isBlack then (1 : ℕ) else 0)
      T.root_mem
    have hsplit2 := Finset.add_sum_erase T.nodes
      (fun v ↦ if 2 ≤ #(T.children v) then (1 : ℕ) else 0) T.root_mem
    have hrest :
        ∑ v ∈ T.nodes.erase T.root, (if v ∉ T.isBlack then (1 : ℕ) else 0) ≤
        ∑ v ∈ T.nodes.erase T.root, (if 2 ≤ #(T.children v) then (1 : ℕ) else 0) := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hne : v ≠ T.root := (mem_erase.mp hv).1
      have hvn : v ∈ T.nodes := (mem_erase.mp hv).2
      by_cases hb : v ∈ T.isBlack
      · simp [hb]
      · have h2 := T.two_le_card_children_of_white hvn hne hb
        simp [hb, h2]
    have hroot : (if T.root ∉ T.isBlack then (1 : ℕ) else 0) ≤ 1 := by split_ifs <;> omega
    omega
  omega

/-- `#T.whiteNodes ≤ #T.blackNodes` (`main.tex:453`). -/
theorem BlackWhiteTree.card_white_le_card_black (T : BlackWhiteTree α) :
    #T.whiteNodes ≤ #T.blackNodes :=
  T.card_white_le_card_leaves.trans T.card_leaves_le_card_black

/-- `#T.blackNodes ≥ 1` (since every tree has at least one leaf, which is black). -/
theorem BlackWhiteTree.one_le_card_black (T : BlackWhiteTree α) :
    1 ≤ #T.blackNodes := by
  obtain ⟨l, hl, _⟩ := T.exists_leaf_isDesc T.root T.root_mem
  exact Finset.one_le_card.mpr ⟨l, T.leaves_subset_blackNodes hl⟩

/-- Every edge `e ∈ T.edges` has a closest descendant black node `b ∈ T.blackNodes` (minimizing
`T.depth b` among black descendants of `e`). -/
private theorem BlackWhiteTree.exists_closest_black_desc (T : BlackWhiteTree α)
    {e : α} (he : e ∈ T.edges) :
    ∃ b ∈ T.blackNodes, T.IsDesc b e ∧
      ∀ x ∈ T.nodes, T.IsDesc b x → T.IsDesc x e → x ≠ b → x ∉ T.isBlack := by
  classical
  have he_mem : e ∈ T.nodes := (RootedTree.mem_edges.mp he).2
  let S := T.blackNodes.filter fun b ↦ T.IsDesc b e
  have hSne : S.Nonempty := by
    obtain ⟨l, hl, hle⟩ := T.exists_leaf_isDesc e he_mem
    exact ⟨l, mem_filter.mpr ⟨T.leaves_subset_blackNodes hl, hle⟩⟩
  obtain ⟨b, hbS, hbMin⟩ := Finset.exists_min_image S T.depth hSne
  obtain ⟨hbB, hbe⟩ := mem_filter.mp hbS
  refine ⟨b, hbB, hbe, fun x hxn hbx hxe hxb hxb_black ↦ ?_⟩
  have hxS : x ∈ S := mem_filter.mpr ⟨T.mem_blackNodes.mpr ⟨hxn, hxb_black⟩, hxe⟩
  have hle : T.depth b ≤ T.depth x := hbMin x hxS
  have hlt : T.depth x < T.depth b := hbx.depth_lt_of_ne (Ne.symm hxb)
  omega

/-- Lemma `l:7` (`main.tex:494-509`): in a black-white tree with all edge weights $\le 5$ and no
bad pair, $w(I) \le 7|B| - 2$ (stated in $\mathbb{N}$ as `T.totalWeight + 2 ≤ 7 * #T.blackNodes`).
-/
theorem BlackWhiteTree.totalWeight_le_seven_mul_black_sub_two (T : BlackWhiteTree α)
    (hw5 : ∀ e ∈ T.edges, T.weight e ≤ 5)
    (hnoBad : ∀ e e', ¬ T.IsBadPair e e') :
    T.totalWeight + 2 ≤ 7 * #T.blackNodes := by
  classical
  let H := T.edges.filter fun e ↦ 3 ≤ T.weight e
  -- Assign each heavy edge `e ∈ H` its closest descendant black node.
  let assign : α → α := fun e ↦
    if h : e ∈ T.edges then (T.exists_closest_black_desc h).choose else T.root
  have hassign_mem : ∀ e ∈ H, assign e ∈ T.blackNodes := fun e he ↦ by
    have heE : e ∈ T.edges := (mem_filter.mp he).1
    simp only [assign, heE, ↓reduceDIte]
    exact (T.exists_closest_black_desc heE).choose_spec.1
  have hassign_desc : ∀ e ∈ H, T.IsDesc (assign e) e := fun e he ↦ by
    have heE : e ∈ T.edges := (mem_filter.mp he).1
    simp only [assign, heE, ↓reduceDIte]
    exact (T.exists_closest_black_desc heE).choose_spec.2.1
  have hassign_closest : ∀ e ∈ H, ∀ x ∈ T.nodes,
      T.IsDesc (assign e) x → T.IsDesc x e → x ≠ assign e → x ∉ T.isBlack := fun e he ↦ by
    have heE : e ∈ T.edges := (mem_filter.mp he).1
    simp only [assign, heE, ↓reduceDIte]
    exact (T.exists_closest_black_desc heE).choose_spec.2.2
  have hassign_inj : Set.InjOn assign (H : Set α) := by
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_coe] at he₁ he₂
    by_contra hne
    have h1 := hassign_desc e₁ he₁
    have h2 := heq ▸ hassign_desc e₂ he₂
    have he₁_heavy : T.IsHeavy e₁ := ⟨(mem_filter.mp he₁).1, (mem_filter.mp he₁).2⟩
    have he₂_heavy : T.IsHeavy e₂ := ⟨(mem_filter.mp he₂).1, (mem_filter.mp he₂).2⟩
    rcases h1.linear h2 with h12 | h21
    · -- `e₁` is strictly below `e₂`, giving a bad pair `(e₁, e₂)`.
      have ⟨_, hpe₁⟩ := h12.parent_isDesc hne
      refine hnoBad e₁ e₂ ⟨he₁_heavy, he₂_heavy, ⟨he₁_heavy.1, he₂_heavy.1, hpe₁⟩, ?_⟩
      intro x hxn hpx hxe₂
      have hbx : T.IsDesc (assign e₂) x :=
        (heq ▸ h1).trans (.step (RootedTree.mem_edges.mp he₁_heavy.1).2
          (RootedTree.mem_edges.mp he₁_heavy.1).1 hpx)
      have hxne : x ≠ assign e₂ := by
        intro hxe
        subst hxe
        have hlt1 : T.depth (T.parent e₁) < T.depth e₁ :=
          T.depth_parent_lt e₁ (RootedTree.mem_edges.mp he₁_heavy.1).2
            (RootedTree.mem_edges.mp he₁_heavy.1).1
        have hle1 : T.depth e₁ ≤ T.depth (assign e₂) := (heq ▸ h1).depth_le
        have hle2 : T.depth (assign e₂) ≤ T.depth (T.parent e₁) := hpx.depth_le
        omega
      exact hassign_closest e₂ he₂ x hxn hbx hxe₂ hxne
    · have ⟨_, hpe₂⟩ := h21.parent_isDesc (Ne.symm hne)
      refine hnoBad e₂ e₁ ⟨he₂_heavy, he₁_heavy, ⟨he₂_heavy.1, he₁_heavy.1, hpe₂⟩, ?_⟩
      intro x hxn hpx hxe₁
      have hbx : T.IsDesc (assign e₁) x :=
        h2.trans (.step (RootedTree.mem_edges.mp he₂_heavy.1).2
          (RootedTree.mem_edges.mp he₂_heavy.1).1 hpx)
      have hxne : x ≠ assign e₁ := by
        intro hxe
        subst hxe
        have hlt1 : T.depth (T.parent e₂) < T.depth e₂ :=
          T.depth_parent_lt e₂ (RootedTree.mem_edges.mp he₂_heavy.1).2
            (RootedTree.mem_edges.mp he₂_heavy.1).1
        have hle1 : T.depth e₂ ≤ T.depth (assign e₁) := h2.depth_le
        have hle2 : T.depth (assign e₁) ≤ T.depth (T.parent e₂) := hpx.depth_le
        omega
      exact hassign_closest e₁ he₁ x hxn hbx hxe₁ hxne
  have hH_le_B : #H ≤ #T.blackNodes := by
    calc
      #H = #(H.image assign) := (Finset.card_image_of_injOn hassign_inj).symm
      _ ≤ #T.blackNodes := Finset.card_le_card fun b hb ↦ by
            obtain ⟨e, he, rfl⟩ := mem_image.mp hb
            exact hassign_mem e he
  have hw_bound : T.totalWeight ≤ 3 * #H + 2 * #T.edges := by
    have hsplit : T.totalWeight ≤
        ∑ e ∈ T.edges, (if 3 ≤ T.weight e then (3 : ℕ) else 0) + ∑ e ∈ T.edges, (2 : ℕ) := by
      rw [BlackWhiteTree.totalWeight, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e he ↦ ?_
      have h5 := hw5 e he
      split_ifs <;> omega
    have h1 : (∑ e ∈ T.edges, if 3 ≤ T.weight e then (3 : ℕ) else 0) = 3 * #H := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
    have h2 : (∑ _e ∈ T.edges, (2 : ℕ)) = 2 * #T.edges := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
    omega
  have hedges := T.card_edges_add_one
  have hW := T.card_white_le_card_black
  omega

/-- Weight redistribution (`main.tex:528-534`): if a black-white tree with weights $\le 5$
satisfies the two conclusions of Lemma `l:pliable` on every bad pair, then
$w(I) \le 7|B| - 2$. -/
theorem BlackWhiteTree.totalWeight_le_seven_mul_black_sub_two_of_badPair_bounds
    (T : BlackWhiteTree α)
    (hw5 : ∀ e ∈ T.edges, T.weight e ≤ 5)
    (hbad_sum : ∀ e e', T.IsBadPair e e' → T.weight e + T.weight e' ≤ 7)
    (hbad_no_mid : ∀ e e', T.IsBadPair e e' →
      ∀ m, T.IsHeavy m → T.EdgeBelow e m → T.EdgeBelow m e' → False) :
    T.totalWeight + 2 ≤ 7 * #T.blackNodes := by
  classical
  let U := T.edges.filter fun e' ↦ ∃ e, T.IsBadPair e e'
  -- For each `e' ∈ U`, choose one lower partner `partner e'` with `IsBadPair (partner e') e'`.
  let partner : α → α := fun e' ↦
    if h : ∃ e, T.IsBadPair e e' then h.choose else e'
  have hpartner_bad : ∀ e' ∈ U, T.IsBadPair (partner e') e' := fun e' he' ↦ by
    have hex : ∃ e, T.IsBadPair e e' := (mem_filter.mp he').2
    simp only [partner, hex, ↓reduceDIte]
    exact hex.choose_spec
  -- No edge can be both a lower edge of one bad pair and an upper edge of another bad pair.
  have hdisj_UL : ∀ e' ∈ U, partner e' ∉ U := by
    intro e' he' hmem
    have hbad1 := hpartner_bad e' he'
    obtain ⟨e₀, hbad0⟩ := (mem_filter.mp hmem).2
    -- `e₀` is below `partner e'` which is below `e'`, with no black node between `e₀` and `e'`.
    have hbelow0 : T.EdgeBelow e₀ e' := by
      refine ⟨hbad0.1.1, hbad1.2.1.1, ?_⟩
      exact hbad0.2.2.1.2.2.trans (.step (RootedTree.mem_edges.mp hbad1.1.1).2
        (RootedTree.mem_edges.mp hbad1.1.1).1 hbad1.2.2.1.2.2)
    have hbad01 : T.IsBadPair e₀ e' := by
      refine ⟨hbad0.1, hbad1.2.1, hbelow0, fun x hxn hpx hxe' ↦ ?_⟩
      rcases hpx.linear hbad0.2.2.1.2.2 with h1 | h2
      · exact hbad0.2.2.2 x hxn hpx h1
      · by_cases hxp : x = partner e'
        · exact hbad0.2.2.2 x hxn hpx (hxp ▸ .refl _ hxn)
        · exact hbad1.2.2.2 x hxn (h2.parent_isDesc (Ne.symm hxp)).2 hxe'
    exact hbad_no_mid e₀ e' hbad01 (partner e') hbad1.1 hbad0.2.2.1 hbad1.2.2.1
  -- `partner` is injective on `U`.
  have hpartner_inj : Set.InjOn partner (U : Set α) := by
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_coe] at he₁ he₂
    by_contra hne
    have hbad1 := hpartner_bad e₁ he₁
    have hbad2 := hpartner_bad e₂ he₂
    rw [← heq] at hbad2
    rcases hbad1.2.2.1.2.2.linear hbad2.2.2.1.2.2 with h12 | h21
    · have ⟨_, hpe₁⟩ := h12.parent_isDesc hne
      exact hbad_no_mid (partner e₁) e₂ hbad2 e₁ hbad1.2.1 hbad1.2.2.1
        ⟨hbad1.2.1.1, hbad2.2.1.1, hpe₁⟩
    · have ⟨_, hpe₂⟩ := h21.parent_isDesc (Ne.symm hne)
      exact hbad_no_mid (partner e₁) e₁ hbad1 e₂ hbad2.2.1 hbad2.2.2.1
        ⟨hbad2.2.1.1, hbad1.2.1.1, hpe₂⟩
  let L := U.image partner
  have hL_sub : L ⊆ T.edges := fun e he ↦ by
    obtain ⟨e', he', rfl⟩ := mem_image.mp he
    exact (hpartner_bad e' he').1.1
  have hUL_disj : Disjoint U L := by
    rw [Finset.disjoint_right]
    intro e heL heU
    obtain ⟨e', he', rfl⟩ := mem_image.mp heL
    exact hdisj_UL e' he' heU
  -- Inverse partner map on `L`.
  let invPartner : α → α := fun e ↦
    if h : ∃ e' ∈ U, partner e' = e then h.choose else e
  have hinv_eq : ∀ e' ∈ U, invPartner (partner e') = e' := fun e' he' ↦ by
    have hex : ∃ x ∈ U, partner x = partner e' := ⟨e', he', rfl⟩
    simp only [invPartner, hex, ↓reduceDIte]
    exact hpartner_inj hex.choose_spec.1 he' hex.choose_spec.2
  -- Define redistributed weights `w'`.
  let w' : α → ℕ := fun e ↦
    if e ∈ U then 2
    else if e ∈ L then T.weight e + T.weight (invPartner e) - 2
    else T.weight e
  let T' : BlackWhiteTree α :=
    { toRootedTree := T.toRootedTree
      isBlack := T.isBlack
      weight := w'
      leaf_black := T.leaf_black
      one_child_black := T.one_child_black }
  have hw'_le5 : ∀ e ∈ T'.edges, T'.weight e ≤ 5 := by
    intro e he
    simp only [T', w']
    split_ifs with hU hL
    · omega
    · obtain ⟨e', he', rfl⟩ := mem_image.mp hL
      rw [hinv_eq e' he']
      have hsum := hbad_sum (partner e') e' (hpartner_bad e' he')
      omega
    · exact hw5 e he
  have hnoBad' : ∀ e e', ¬ T'.IsBadPair e e' := by
    intro e e' hbad'
    have he_heavy : T.IsHeavy e := by
      refine ⟨hbad'.1.1, ?_⟩
      have h3 : 3 ≤ w' e := hbad'.1.2
      simp only [w'] at h3
      split_ifs at h3 with hU hL
      · omega
      · obtain ⟨e₀, he₀, rfl⟩ := mem_image.mp hL
        exact (hpartner_bad e₀ he₀).1.2
      · exact h3
    have he'_heavy : T.IsHeavy e' := by
      refine ⟨hbad'.2.1.1, ?_⟩
      have h3 : 3 ≤ w' e' := hbad'.2.1.2
      simp only [w'] at h3
      split_ifs at h3 with hU hL
      · omega
      · obtain ⟨e₀, he₀, rfl⟩ := mem_image.mp hL
        exact (hpartner_bad e₀ he₀).1.2
      · exact h3
    have hbad : T.IsBadPair e e' := ⟨he_heavy, he'_heavy, hbad'.2.2.1, hbad'.2.2.2⟩
    have he'U : e' ∈ U := mem_filter.mpr ⟨hbad.2.1.1, e, hbad⟩
    have h3 : 3 ≤ w' e' := hbad'.2.1.2
    simp only [w', he'U, ↓reduceIte] at h3
    omega
  have htot_eq : T'.totalWeight = T.totalWeight := by
    have hpart : T.edges = (U ∪ L) ∪ (T.edges \ (U ∪ L)) := by
      have hsub : U ∪ L ⊆ T.edges := Finset.union_subset (Finset.filter_subset _ _) hL_sub
      exact (Finset.union_sdiff_of_subset hsub).symm
    have hsum_eq : ∀ f : α → ℕ,
        ∑ e ∈ T.edges, f e =
          (∑ e ∈ U, f e) + (∑ e ∈ L, f e) + ∑ e ∈ T.edges \ (U ∪ L), f e := by
      intro f
      conv_lhs => rw [hpart]
      rw [Finset.sum_union disjoint_sdiff_self_right, Finset.sum_union hUL_disj]
    simp only [BlackWhiteTree.totalWeight, T']
    rw [hsum_eq w', hsum_eq T.weight]
    have hrest : ∑ e ∈ T.edges \ (U ∪ L), w' e = ∑ e ∈ T.edges \ (U ∪ L), T.weight e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hnot : e ∉ U ∪ L := (mem_sdiff.mp he).2
      rw [mem_union, not_or] at hnot
      simp [w', hnot.1, hnot.2]
    have hU_sum : ∑ e ∈ U, w' e = ∑ _e ∈ U, (2 : ℕ) :=
      Finset.sum_congr rfl fun e he ↦ by simp [w', he]
    have hL_sum : ∑ e ∈ L, w' e = ∑ e' ∈ U, (T.weight (partner e') + T.weight e' - 2) := by
      rw [Finset.sum_image hpartner_inj]
      refine Finset.sum_congr rfl fun e' he' ↦ ?_
      have hnotU : partner e' ∉ U := hdisj_UL e' he'
      have hmemL : partner e' ∈ L := mem_image.mpr ⟨e', he', rfl⟩
      simp [w', hnotU, hmemL, hinv_eq e' he']
    have hL_orig : ∑ e ∈ L, T.weight e = ∑ e' ∈ U, T.weight (partner e') :=
      Finset.sum_image hpartner_inj
    rw [hrest, hU_sum, hL_sum, hL_orig]
    have hcomb : (∑ _e ∈ U, (2 : ℕ)) + ∑ e' ∈ U, (T.weight (partner e') + T.weight e' - 2) =
        (∑ e' ∈ U, T.weight e') + ∑ e' ∈ U, T.weight (partner e') := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e' he' ↦ ?_
      have hge3 : 3 ≤ T.weight e' := (hpartner_bad e' he').2.1.2
      omega
    omega
  have hmain := T'.totalWeight_le_seven_mul_black_sub_two hw'_le5 hnoBad'
  rw [htot_eq] at hmain
  exact hmain

/-- For a heavy edge `e`, the set $B_e$ of black descendant nodes `b` of `e` with no heavy edge
strictly between `b` and `e` (`main.tex:770-771`). -/
noncomputable def BlackWhiteTree.descBlackNoHeavy (T : BlackWhiteTree α) (e : α) : Finset α := by
  classical
  exact T.blackNodes.filter fun b ↦
    T.IsDesc b e ∧ ∀ f, T.IsHeavy f → T.IsDesc b f → ¬ T.EdgeBelow f e

/-- Membership in `T.descBlackNoHeavy e`. -/
theorem BlackWhiteTree.mem_descBlackNoHeavy {T : BlackWhiteTree α} {e b : α} :
    b ∈ T.descBlackNoHeavy e ↔
      b ∈ T.blackNodes ∧ T.IsDesc b e ∧ ∀ f, T.IsHeavy f → T.IsDesc b f → ¬ T.EdgeBelow f e := by
  classical
  simp [BlackWhiteTree.descBlackNoHeavy]

/-- The set $H^*$ of heavy edges that are not the upper edge of any bad pair (`main.tex:780`). -/
noncomputable def BlackWhiteTree.goodHeavyEdges (T : BlackWhiteTree α) : Finset α := by
  classical
  exact T.edges.filter fun e ↦ 3 ≤ T.weight e ∧ ∀ f, ¬ T.IsBadPair f e

/-- Membership in `T.goodHeavyEdges`. -/
theorem BlackWhiteTree.mem_goodHeavyEdges {T : BlackWhiteTree α} {e : α} :
    e ∈ T.goodHeavyEdges ↔ T.IsHeavy e ∧ ∀ f, ¬ T.IsBadPair f e := by
  classical
  simp only [BlackWhiteTree.goodHeavyEdges, BlackWhiteTree.IsHeavy, mem_filter]
  tauto

/-- Bullet 1 (`main.tex:775`, forward direction): for every `e ∈ H^*`, $B_e \ne \emptyset$. -/
theorem BlackWhiteTree.descBlackNoHeavy_nonempty_of_good (T : BlackWhiteTree α)
    {e : α} (he : e ∈ T.goodHeavyEdges) : (T.descBlackNoHeavy e).Nonempty := by
  classical
  obtain ⟨he_heavy, hnotUpper⟩ := T.mem_goodHeavyEdges.mp he
  have he_mem : e ∈ T.nodes := (RootedTree.mem_edges.mp he_heavy.1).2
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨l, hl, hle⟩ := T.exists_leaf_isDesc e he_mem
  have hlB : l ∈ T.blackNodes := T.leaves_subset_blackNodes hl
  -- Since `l ∉ B_e`, there is a heavy edge below `e` on the path from `l` to `e`.
  let M := T.edges.filter fun f ↦ T.IsHeavy f ∧ T.IsDesc l f ∧ T.EdgeBelow f e
  have hMne : M.Nonempty := by
    by_contra hM
    rw [Finset.not_nonempty_iff_eq_empty] at hM
    have hlBe : l ∈ T.descBlackNoHeavy e := by
      refine T.mem_descBlackNoHeavy.mpr ⟨hlB, hle, fun f hf hlf hfe ↦ ?_⟩
      have : f ∈ M := mem_filter.mpr ⟨hf.1, hf, hlf, hfe⟩
      rw [hM] at this
      exact Finset.notMem_empty f this
    rw [hemp] at hlBe
    exact Finset.notMem_empty l hlBe
  -- Choose the highest heavy edge `f₀ ∈ M` (minimum `T.depth f₀`).
  obtain ⟨f₀, hf₀M, hf₀Min⟩ := Finset.exists_min_image M T.depth hMne
  obtain ⟨_, hf₀_heavy, hlf₀, hf₀e⟩ := mem_filter.mp hf₀M
  -- Show `(f₀, e)` is a bad pair, contradicting `hnotUpper`.
  refine hnotUpper f₀ ⟨hf₀_heavy, he_heavy, hf₀e, fun x hxn hpf₀x hxe hxb ↦ ?_⟩
  -- Then `x ∈ B_e`, contradicting `hemp`.
  have hxBe : x ∈ T.descBlackNoHeavy e := by
    refine T.mem_descBlackNoHeavy.mpr ⟨T.mem_blackNodes.mpr ⟨hxn, hxb⟩, hxe, fun g hg hxg hge ↦ ?_⟩
    have hlg : T.IsDesc l g :=
      (hlf₀.trans (.step (RootedTree.mem_edges.mp hf₀_heavy.1).2
        (RootedTree.mem_edges.mp hf₀_heavy.1).1 hpf₀x)).trans hxg
    have hgM : g ∈ M := mem_filter.mpr ⟨hg.1, hg, hlg, hge⟩
    have hmin_le : T.depth f₀ ≤ T.depth g := hf₀Min g hgM
    have hlt : T.depth g < T.depth f₀ := by
      have h1 : T.depth g ≤ T.depth x := hxg.depth_le
      have h2 : T.depth x ≤ T.depth (T.parent f₀) := hpf₀x.depth_le
      have h3 : T.depth (T.parent f₀) < T.depth f₀ :=
        T.depth_parent_lt f₀ (RootedTree.mem_edges.mp hf₀_heavy.1).2
          (RootedTree.mem_edges.mp hf₀_heavy.1).1
      omega
    omega
  rw [hemp] at hxBe
  exact Finset.notMem_empty x hxBe

/-- Bullet 2 (`main.tex:777`): for distinct heavy edges `e, f`, $B_e \cap B_f = \emptyset$. -/
theorem BlackWhiteTree.descBlackNoHeavy_disjoint (T : BlackWhiteTree α)
    {e f : α} (he : T.IsHeavy e) (hf : T.IsHeavy f) (hne : e ≠ f) :
    Disjoint (T.descBlackNoHeavy e) (T.descBlackNoHeavy f) := by
  rw [Finset.disjoint_left]
  intro b hbe hbf
  obtain ⟨_, hbde, hno_e⟩ := T.mem_descBlackNoHeavy.mp hbe
  obtain ⟨_, hbdf, hno_f⟩ := T.mem_descBlackNoHeavy.mp hbf
  rcases hbde.linear hbdf with hef | hfe
  · have ⟨_, hpe⟩ := hef.parent_isDesc hne
    exact hno_f e he hbde ⟨he.1, hf.1, hpe⟩
  · have ⟨_, hpf⟩ := hfe.parent_isDesc (Ne.symm hne)
    exact hno_e f hf hbdf ⟨hf.1, he.1, hpf⟩

/-- Token-charging subtree inequality used in the proof of Lemma `l:tree''` (`main.tex:820-838`):
after reducing each `e ∈ H^*` by 2 tokens, every edge has modified weight `w' e ≤ 3` and every
edge with `w' e = 3` has a black parent; then for every `u ∈ T.nodes`, the tokens in `T_u` pay
for all edges inside `T_u` with at least `4` tokens left at `u` if `u ≠ T.root` (or if `u = T.root`
is black or has $\ge 2$ children), and at least `2` tokens left at `T.root` unconditionally. -/
private theorem BlackWhiteTree.token_charging_subtree [DecidableEq α] (T : BlackWhiteTree α)
    [DecidablePred (· ∈ T.isBlack)]
    (w' : α → ℕ)
    (hw'3 : ∀ e ∈ T.edges, w' e ≤ 3)
    (hw'3_black : ∀ e ∈ T.edges, w' e = 3 → T.parent e ∈ T.isBlack) :
    ∀ u ∈ T.nodes,
      let subEdges := (T.subtree u).erase u
      let tokens :=
        ∑ v ∈ T.subtree u, if v ∈ T.leaves then (4 : ℕ) else if v ∈ T.isBlack then 3 else 0
      (u ≠ T.root ∨ u ∈ T.isBlack ∨ 2 ≤ #(T.children u) →
        (∑ e ∈ subEdges, w' e) + 4 ≤ tokens) ∧
      (∑ e ∈ subEdges, w' e) + 2 ≤ tokens := by
  refine T.bottom_up_ind _ fun u hu ih ↦ ?_
  have hsubE_eq : (T.subtree u).erase u =
      (T.children u).biUnion T.subtree := by
    rw [T.subtree_eq_insert_biUnion hu, Finset.erase_insert]
    simp only [mem_biUnion, not_exists, not_and]
    intro c hc
    exact T.notMem_subtree_child hc
  have hsum_edges : ∑ e ∈ (T.subtree u).erase u, w' e =
      ∑ c ∈ T.children u, (w' c + ∑ e ∈ (T.subtree c).erase c, w' e) := by
    rw [hsubE_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc_mem : c ∈ T.nodes := (RootedTree.mem_children.mp hc).1
      exact (Finset.add_sum_erase (T.subtree c) w' (T.mem_subtree_self hc_mem)).symm
    · intro c₁ hc₁ c₂ hc₂ hne
      exact T.subtree_children_disjoint hc₁ hc₂ hne
  have hsum_tok :
      (∑ v ∈ T.subtree u, if v ∈ T.leaves then (4 : ℕ) else if v ∈ T.isBlack then 3 else 0) =
      (if u ∈ T.leaves then (4 : ℕ) else if u ∈ T.isBlack then 3 else 0) +
      ∑ c ∈ T.children u,
        ∑ v ∈ T.subtree c, if v ∈ T.leaves then (4 : ℕ) else if v ∈ T.isBlack then 3 else 0 :=
    T.sum_subtree hu _
  have hchild_ih : ∀ c ∈ T.children u,
      (∑ e ∈ (T.subtree c).erase c, w' e) + 4 ≤
      ∑ v ∈ T.subtree c, if v ∈ T.leaves then (4 : ℕ) else if v ∈ T.isBlack then 3 else 0 := by
    intro c hc
    have hc' := RootedTree.mem_children.mp hc
    exact (ih c hc).1 (Or.inl hc'.2.1)
  by_cases hleaf : T.children u = ∅
  · have hlu : u ∈ T.leaves := RootedTree.mem_leaves.mpr ⟨hu, hleaf⟩
    dsimp only
    rw [hsum_edges, hsum_tok]
    simp only [hleaf, Finset.sum_empty, hlu, ↓reduceIte, add_zero]
    omega
  · have hnotleaf : u ∉ T.leaves := fun h ↦ hleaf (RootedTree.mem_leaves.mp h).2
    have hpos : 1 ≤ #(T.children u) :=
      Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hleaf)
    by_cases hbu : u ∈ T.isBlack
    · have hstep : (∑ c ∈ T.children u, (w' c + ∑ e ∈ (T.subtree c).erase c, w' e)) +
          #(T.children u) ≤
          ∑ c ∈ T.children u,
            ∑ v ∈ T.subtree c,
              if v ∈ T.leaves then (4 : ℕ) else if v ∈ T.isBlack then 3 else 0 := by
        calc
          (∑ c ∈ T.children u, (w' c + ∑ e ∈ (T.subtree c).erase c, w' e)) + #(T.children u)
            = ∑ c ∈ T.children u, ((w' c + ∑ e ∈ (T.subtree c).erase c, w' e) + 1) := by
                conv_rhs => rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                  Nat.cast_id, mul_one]
          _ ≤ ∑ c ∈ T.children u,
                ∑ v ∈ T.subtree c,
                  if v ∈ T.leaves then (4 : ℕ) else if v ∈ T.isBlack then 3 else 0 := by
                refine Finset.sum_le_sum fun c hc ↦ ?_
                have hc' := RootedTree.mem_children.mp hc
                have hcE : c ∈ T.edges := RootedTree.mem_edges.mpr ⟨hc'.2.1, hc'.1⟩
                have h3 := hw'3 c hcE
                have hci := hchild_ih c hc
                omega
      dsimp only
      rw [hsum_edges, hsum_tok]
      simp only [hnotleaf, ↓reduceIte, hbu]
      omega
    · have hstep : (∑ c ∈ T.children u, (w' c + ∑ e ∈ (T.subtree c).erase c, w' e)) +
          2 * #(T.children u) ≤
          ∑ c ∈ T.children u,
            ∑ v ∈ T.subtree c,
              if v ∈ T.leaves then (4 : ℕ) else if v ∈ T.isBlack then 3 else 0 := by
        calc
          (∑ c ∈ T.children u, (w' c + ∑ e ∈ (T.subtree c).erase c, w' e)) +
              2 * #(T.children u)
            = ∑ c ∈ T.children u, ((w' c + ∑ e ∈ (T.subtree c).erase c, w' e) + 2) := by
                conv_rhs => rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                  Nat.cast_id, mul_comm]
          _ ≤ ∑ c ∈ T.children u,
                ∑ v ∈ T.subtree c,
                  if v ∈ T.leaves then (4 : ℕ) else if v ∈ T.isBlack then 3 else 0 := by
                refine Finset.sum_le_sum fun c hc ↦ ?_
                have hc' := RootedTree.mem_children.mp hc
                have hcE : c ∈ T.edges := RootedTree.mem_edges.mpr ⟨hc'.2.1, hc'.1⟩
                have h3 := hw'3 c hcE
                have hne3 : w' c ≠ 3 := fun h ↦ hbu (hc'.2.2 ▸ hw'3_black c hcE h)
                have hci := hchild_ih c hc
                omega
      dsimp only
      rw [hsum_edges, hsum_tok]
      simp only [hnotleaf, ↓reduceIte, hbu, zero_add]
      refine ⟨fun hcond ↦ ?_, by omega⟩
      have h2 : 2 ≤ #(T.children u) := by
        rcases hcond with hne | hbu' | h2
        · exact T.two_le_card_children_of_white hu hne hbu
        · exact False.elim hbu'
        · exact h2
      omega

/-- Image of `T.goodHeavyEdges` under a choice map `pick : α → α`. -/
noncomputable def BlackWhiteTree.chosenBlackNodes (T : BlackWhiteTree α) (pick : α → α) :
    Finset α := by
  classical
  exact T.goodHeavyEdges.image pick

/-- Membership in `T.chosenBlackNodes pick`. -/
theorem BlackWhiteTree.mem_chosenBlackNodes {T : BlackWhiteTree α} {pick : α → α} {b : α} :
    b ∈ T.chosenBlackNodes pick ↔ ∃ e ∈ T.goodHeavyEdges, pick e = b := by
  classical
  simp [BlackWhiteTree.chosenBlackNodes]

/-- Lemma `l:tree''` (`main.tex:786-843`): under the sparse weight conditions (Lemma `l:sparse`
and Corollary `c:bad`), for any choice `pick : α → α` picking `pick e ∈ B_e` for each `e ∈ H^*`
and letting $B^* = \{\mathrm{pick}(e) : e \in H^*\}$, we have
$w(I) + 2 \le 3|B| + |L| + 2|B^*|$, and $w(I) + 4 \le 3|B| + |L| + 2|B^*|$ whenever the root
is black or has at least $2$ children. -/
theorem BlackWhiteTree.totalWeight_le_token_bound (T : BlackWhiteTree α)
    (hw5 : ∀ e ∈ T.edges, T.weight e ≤ 5)
    (hw5_parent : ∀ e ∈ T.edges, T.weight e = 5 → T.parent e ∈ T.isBlack)
    (hbad_upper : ∀ e e', T.IsBadPair e e' → T.weight e' = 3 ∧ T.parent e' ∈ T.isBlack)
    (pick : α → α)
    (hpick : ∀ e ∈ T.goodHeavyEdges, pick e ∈ T.descBlackNoHeavy e) :
    let Bstar := T.chosenBlackNodes pick
    T.totalWeight + 2 ≤ 3 * #T.blackNodes + #T.leaves + 2 * #Bstar ∧
    (T.root ∈ T.isBlack ∨ 2 ≤ #(T.children T.root) →
      T.totalWeight + 4 ≤ 3 * #T.blackNodes + #T.leaves + 2 * #Bstar) := by
  classical
  intro Bstar
  have hpick_inj : Set.InjOn pick (T.goodHeavyEdges : Set α) := by
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_coe] at he₁ he₂
    by_contra hne
    have hd := T.descBlackNoHeavy_disjoint (T.mem_goodHeavyEdges.mp he₁).1
      (T.mem_goodHeavyEdges.mp he₂).1 hne
    exact Finset.disjoint_left.mp hd (hpick e₁ he₁) (heq ▸ hpick e₂ he₂)
  have hBstar_card : #Bstar = #T.goodHeavyEdges := by
    simp only [Bstar, BlackWhiteTree.chosenBlackNodes]
    exact Finset.card_image_of_injOn hpick_inj
  let w' : α → ℕ := fun e ↦ if e ∈ T.goodHeavyEdges then T.weight e - 2 else T.weight e
  have hw'3 : ∀ e ∈ T.edges, w' e ≤ 3 := by
    intro e he
    simp only [w']
    split_ifs with hH
    · have := hw5 e he; omega
    · by_cases h3 : 3 ≤ T.weight e
      · have hnot := mt (T.mem_goodHeavyEdges.mpr) hH
        have hbad : ∃ f, T.IsBadPair f e := by
          by_contra hno
          push Not at hno
          exact hnot ⟨⟨he, h3⟩, hno⟩
        obtain ⟨f, hfb⟩ := hbad
        have := (hbad_upper f e hfb).1
        omega
      · omega
  have hw'3_black : ∀ e ∈ T.edges, w' e = 3 → T.parent e ∈ T.isBlack := by
    intro e he h3
    simp only [w'] at h3
    split_ifs at h3 with hH
    · have h5 := hw5 e he
      exact hw5_parent e he (by omega)
    · have hge3 : 3 ≤ T.weight e := by omega
      have hbad : ∃ f, T.IsBadPair f e := by
        by_contra hno
        push Not at hno
        exact hH (T.mem_goodHeavyEdges.mpr ⟨⟨he, hge3⟩, hno⟩)
      obtain ⟨f, hfb⟩ := hbad
      exact (hbad_upper f e hfb).2
  have hsub := T.token_charging_subtree w' hw'3 hw'3_black T.root T.root_mem
  have hsubE : (T.subtree T.root).erase T.root = T.edges := by
    rw [T.subtree_root, RootedTree.edges]
  have htok_eq :
      (∑ v ∈ T.subtree T.root, if v ∈ T.leaves then (4 : ℕ) else if v ∈ T.isBlack then 3 else 0) =
      3 * #T.blackNodes + #T.leaves := by
    rw [T.subtree_root]
    have hpt : ∀ v ∈ T.nodes,
        (if v ∈ T.leaves then (4 : ℕ) else if v ∈ T.isBlack then 3 else 0) =
        (if v ∈ T.isBlack then 3 else 0) + (if v ∈ T.leaves then 1 else 0) := by
      intro v _
      by_cases hl : v ∈ T.leaves
      · have hb : v ∈ T.isBlack := T.leaf_black v hl
        simp [hl, hb]
      · simp [hl]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    have h1 : (∑ v ∈ T.nodes, if v ∈ T.isBlack then (3 : ℕ) else 0) = 3 * #T.blackNodes := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
      rfl
    have h2 : (∑ v ∈ T.nodes, if v ∈ T.leaves then (1 : ℕ) else 0) = #T.leaves := by
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp only [mem_filter, RootedTree.mem_leaves]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
    rw [h1, h2]
  have htot_eq : T.totalWeight = (∑ e ∈ T.edges, w' e) + 2 * #T.goodHeavyEdges := by
    have hpt : ∀ e ∈ T.edges,
        T.weight e = w' e + (if e ∈ T.goodHeavyEdges then 2 else 0) := by
      intro e _
      simp only [w']
      split_ifs with hH
      · have h3 : 3 ≤ T.weight e := (T.mem_goodHeavyEdges.mp hH).1.2
        omega
      · omega
    rw [BlackWhiteTree.totalWeight, Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    have hsubH : T.goodHeavyEdges ⊆ T.edges := fun e he ↦ (T.mem_goodHeavyEdges.mp he).1.1
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsubH,
      Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  rw [hsubE, htok_eq] at hsub
  rw [hBstar_card, htot_eq]
  refine ⟨by omega, fun hcond ↦ ?_⟩
  have hstrong := hsub.1 (Or.inr hcond)
  omega

/-- Leaf-avoiding selection of $b_e \in B_e$ for Lemma `l:5C`: choosing an internal black node
$b_e \in B_e \setminus L$ whenever possible guarantees that no edge in
$I^* = \{e \in H^* : b_e \in L\}$ has any heavy descendant edge (in particular, edges in $I^*$
are pairwise incomparable in the ancestor order). -/
theorem BlackWhiteTree.exists_leafAvoiding_pick (T : BlackWhiteTree α) :
    ∃ pick : α → α,
      (∀ e ∈ T.goodHeavyEdges, pick e ∈ T.descBlackNoHeavy e) ∧
      ∀ e ∈ T.goodHeavyEdges, pick e ∈ T.leaves →
        ∀ f, T.IsHeavy f → ¬ T.EdgeBelow f e := by
  classical
  let pick : α → α := fun e ↦
    if h1 : (T.descBlackNoHeavy e \ T.leaves).Nonempty then h1.choose
    else if h2 : (T.descBlackNoHeavy e).Nonempty then h2.choose
    else T.root
  refine ⟨pick, ?_, ?_⟩
  · intro e he
    have hne := T.descBlackNoHeavy_nonempty_of_good he
    simp only [pick]
    split_ifs with h1
    · exact (mem_sdiff.mp h1.choose_spec).1
    · exact hne.choose_spec
  · intro e he hleaf f hf hfe
    have hsubL : T.descBlackNoHeavy e ⊆ T.leaves := by
      intro b hb
      by_contra hbnl
      have h1 : (T.descBlackNoHeavy e \ T.leaves).Nonempty := ⟨b, mem_sdiff.mpr ⟨hb, hbnl⟩⟩
      simp only [pick, h1, ↓reduceDIte] at hleaf
      exact (mem_sdiff.mp h1.choose_spec).2 hleaf
    -- Choose the highest heavy edge `f₀` with `f₀ ≺ e` on the path above `f`.
    let M := T.edges.filter fun g ↦ T.IsHeavy g ∧ T.IsDesc f g ∧ T.EdgeBelow g e
    have hMne : M.Nonempty :=
      ⟨f, mem_filter.mpr ⟨hf.1, hf, .refl f (RootedTree.mem_edges.mp hf.1).2, hfe⟩⟩
    obtain ⟨f₀, hf₀M, hf₀Min⟩ := Finset.exists_min_image M T.depth hMne
    obtain ⟨_, hf₀_heavy, hff₀, hf₀e⟩ := mem_filter.mp hf₀M
    -- Since `e ∈ H^*`, `(f₀, e)` is not a bad pair, so a black node `b` lies between `f₀` and `e`.
    have hnotBad := (T.mem_goodHeavyEdges.mp he).2 f₀
    have hexB : ∃ b ∈ T.nodes, T.IsDesc (T.parent f₀) b ∧ T.IsDesc b e ∧ b ∈ T.isBlack := by
      by_contra hno
      push Not at hno
      exact hnotBad ⟨hf₀_heavy, (T.mem_goodHeavyEdges.mp he).1, hf₀e, hno⟩
    obtain ⟨b, hbn, hpf₀b, hbe, hbb⟩ := hexB
    -- `b` is NOT a leaf because `f₀` is a proper descendant of `b`.
    have hb_notLeaf : b ∉ T.leaves := by
      intro hbl
      have hdesc : T.IsDesc f₀ b :=
        .step (RootedTree.mem_edges.mp hf₀_heavy.1).2 (RootedTree.mem_edges.mp hf₀_heavy.1).1 hpf₀b
      have hne_fb : f₀ ≠ b := by
        intro heq; subst heq
        have hlt := T.depth_parent_lt f₀ (RootedTree.mem_edges.mp hf₀_heavy.1).2
          (RootedTree.mem_edges.mp hf₀_heavy.1).1
        have hle := hpf₀b.depth_le
        omega
      obtain ⟨c, hc, _⟩ := T.exists_unique_child_isDesc hdesc hne_fb
      rw [(RootedTree.mem_leaves.mp hbl).2] at hc
      exact Finset.notMem_empty c hc
    -- `b ∈ B_e` by maximality of `f₀` (minimum depth in `M`).
    have hbBe : b ∈ T.descBlackNoHeavy e := by
      refine T.mem_descBlackNoHeavy.mpr
        ⟨T.mem_blackNodes.mpr ⟨hbn, hbb⟩, hbe, fun g hg hbg hge ↦ ?_⟩
      have hfg : T.IsDesc f g :=
        (hff₀.trans (.step (RootedTree.mem_edges.mp hf₀_heavy.1).2
          (RootedTree.mem_edges.mp hf₀_heavy.1).1 hpf₀b)).trans hbg
      have hgM : g ∈ M := mem_filter.mpr ⟨hg.1, hg, hfg, hge⟩
      have hmin_le : T.depth f₀ ≤ T.depth g := hf₀Min g hgM
      have hlt : T.depth g < T.depth f₀ := by
        have h1 : T.depth g ≤ T.depth b := hbg.depth_le
        have h2 : T.depth b ≤ T.depth (T.parent f₀) := hpf₀b.depth_le
        have h3 : T.depth (T.parent f₀) < T.depth f₀ :=
          T.depth_parent_lt f₀ (RootedTree.mem_edges.mp hf₀_heavy.1).2
            (RootedTree.mem_edges.mp hf₀_heavy.1).1
        omega
      omega
    exact hb_notLeaf (hsubL hbBe)

end BlackWhiteTree

end Papers.arxiv_2504_03910
