module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Labeled histories and maximally probable labeled topologies with multifurcation",
   arXiv:2511.16799 (v1), https://arxiv.org/abs/2511.16799v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16799.LabeledTopology
public import Papers.arxiv_2511_16799.TotalSimBlocks

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Native Labeled-Tree Posets, Block Contraction, and History Decomposition (`Section 3.2.1`)

This module provides the tree-contraction and history-peeling machinery for Section 3.2.1 of
Emily H. Dickey and Noah A. Rosenberg (`arXiv:2511.16799v1`), establishing:
- `LNode`, `LAncestor`, `LHistory`, `LHistoryTotal`: native internal-node poset and tie-permitting
  labeled histories on `LabeledTree α`.
- `IsBoundedBranching`, `isBoundedBranching_iff_isAtMostRFurcating`: bounded branching on
  `LabeledTree α` and equivalence with `IsAtMostRFurcating` after forgetting leaf labels.
- `blockMin`, `survivors`, `card_survivors`, `survEmb`, `invSurv`: leaf survivors after
  contracting minimal first-event blocks and order-preserving reindexing onto
  `Fin (n - ∑ (j - 1) * x j)`.
- `graftBlocks`, `contractBlocks`, `contractBlocks_spec`, `contractBlocks_expandLeaves_graftBlocks`:
  simultaneous minimal-block contraction and leaf-grafting inversion.
- `firstEventBlocks`, `lHistoryTotalExpandEquiv`: exact poset and tie-permitting history
  equivalence peeling off the simultaneous first event between `s.expandLeaves (graftBlocks P)`
  and `(P, s)`.

All results rely solely on standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_16799

open TauCeti SimpleGraph PhylogeneticTree

/-! ### 1. Native Internal-Node Poset and Tie-Permitting Histories -/

/-- Native internal-node positions of a `LabeledTree α`. -/
inductive LNode {α : Type*} : LabeledTree α → Type _
  | root (cs : List (LabeledTree α)) : LNode (.node cs)
  | child (cs : List (LabeledTree α)) (j : Fin cs.length) :
      LNode cs[j.1] → LNode (.node cs)

/-- Congruence equivalence on `LNode` induced by tree equality. -/
def lNodeCongr {α : Type*} {t₁ t₂ : LabeledTree α} (h : t₁ = t₂) :
    LNode t₁ ≃ LNode t₂ := by subst h; exact Equiv.refl _

/-- `lNodeCongr` for a reflexivity proof is the identity. -/
theorem lNodeCongr_rfl {α : Type*} {t : LabeledTree α} (h : t = t) (u : LNode t) :
    lNodeCongr h u = u := by
  cases h; simp [lNodeCongr]

/-- Transitivity of `lNodeCongr`. -/
theorem lNodeCongr_trans {α : Type*} {t₁ t₂ t₃ : LabeledTree α}
    (h₁ : t₁ = t₂) (h₂ : t₂ = t₃) (u : LNode t₁) :
    lNodeCongr h₂ (lNodeCongr h₁ u) = lNodeCongr (h₁.trans h₂) u := by subst h₁; subst h₂; rfl

/-- Right-cancellation and symmetry formula for `lNodeCongr`. -/
@[simp]
theorem lNodeCongr_symm_apply {α : Type*} {t₁ t₂ : LabeledTree α} (h : t₁ = t₂) (u : LNode t₂) :
    (lNodeCongr h).symm u = lNodeCongr h.symm u := by subst h; rfl

/-- Decomposition of `LNode (.node cs)` into the root and child subtrees. -/
def lNodeNodeEquiv {α : Type*} (cs : List (LabeledTree α)) :
    LNode (.node cs) ≃ Unit ⊕ (Σ j : Fin cs.length, LNode cs[j.1]) where
  toFun | .root _ => .inl () | .child _ j w => .inr ⟨j, w⟩
  invFun | .inl () => .root cs | .inr ⟨j, w⟩ => .child cs j w
  left_inv v := by cases v <;> rfl
  right_inv | .inl () => rfl | .inr ⟨_, _⟩ => rfl

/-- Evaluation of `lNodeNodeEquiv` on the root node. -/
@[simp]
theorem lNodeNodeEquiv_root {α : Type*} (cs : List (LabeledTree α)) :
    lNodeNodeEquiv cs (.root cs) = .inl () := by rfl

/-- Evaluation of `lNodeNodeEquiv` on a child node. -/
@[simp]
theorem lNodeNodeEquiv_child {α : Type*} (cs : List (LabeledTree α))
    (j : Fin cs.length) (w : LNode cs[j.1]) :
    lNodeNodeEquiv cs (.child cs j w) = .inr ⟨j, w⟩ := by rfl

/-- Inverse evaluation of `lNodeNodeEquiv` on `.inl ()`. -/
@[simp]
theorem lNodeNodeEquiv_symm_inl {α : Type*} (cs : List (LabeledTree α)) :
    (lNodeNodeEquiv cs).symm (.inl ()) = .root cs := by rfl

/-- Inverse evaluation of `lNodeNodeEquiv` on `.inr ⟨j, w⟩`. -/
@[simp]
theorem lNodeNodeEquiv_symm_inr {α : Type*} (cs : List (LabeledTree α))
    (j : Fin cs.length) (w : LNode cs[j.1]) :
    (lNodeNodeEquiv cs).symm (.inr ⟨j, w⟩) = .child cs j w := by rfl

/-- `Fintype` instance on `LNode t`. -/
noncomputable instance instFintypeLNode {α : Type*} :
    ∀ t : LabeledTree α, Fintype (LNode t)
  | .leaf _ => ⟨∅, fun v ↦ by cases v⟩
  | .node cs =>
    let _ : ∀ j : Fin cs.length, Fintype (LNode cs[j.1]) := fun j ↦ instFintypeLNode cs[j.1]
    Fintype.ofEquiv _ (lNodeNodeEquiv cs).symm
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem j.2)

/-- Ancestor relation on `LNode t` (`LAncestor u v` means `v` is an ancestor of `u`). -/
inductive LAncestor {α : Type*} : {t : LabeledTree α} → LNode t → LNode t → Prop
  | toRoot (cs : List (LabeledTree α)) (u : LNode (.node cs)) : LAncestor u (.root cs)
  | inChild (cs : List (LabeledTree α)) (j : Fin cs.length) {u v : LNode cs[j.1]} :
      LAncestor u v → LAncestor (.child cs j u) (.child cs j v)

/-- Reflexivity of `LAncestor`. -/
theorem lAncestor_refl {α : Type*} : ∀ {t : LabeledTree α} (u : LNode t), LAncestor u u
  | _, .root cs => .toRoot cs (.root cs)
  | _, .child cs j u => .inChild cs j (lAncestor_refl u)

/-- Invariance of `LAncestor` under `lNodeCongr`. -/
theorem lAncestor_lNodeCongr {α : Type*} {t₁ t₂ : LabeledTree α} (h : t₁ = t₂)
    (u v : LNode t₁) : LAncestor (lNodeCongr h u) (lNodeCongr h v) ↔ LAncestor u v := by
  subst h; rfl

/-- Child-branch characterization of `LAncestor`. -/
theorem lAncestor_child_iff {α : Type*} (cs : List (LabeledTree α))
    (j₁ j₂ : Fin cs.length) (u : LNode cs[j₁.1]) (v : LNode cs[j₂.1]) :
    LAncestor (.child cs j₁ u) (.child cs j₂ v) ↔
      ∃ h : j₁ = j₂, LAncestor (lNodeCongr (congrArg (fun j : Fin cs.length ↦ cs[j.1]) h) u) v :=
  ⟨fun h ↦ by cases h with | inChild _ _ hw => exact ⟨rfl, hw⟩,
   fun ⟨h, hu⟩ ↦ by subst h; exact .inChild cs j₁ hu⟩

/-- Subtree of `t` rooted at internal node `u : LNode t`. -/
def lSubtreeAt {α : Type*} : {t : LabeledTree α} → LNode t → LabeledTree α
  | _, .root cs => .node cs
  | _, .child _ _ u => lSubtreeAt u

/-- Subtree at `.root cs` is `.node cs`. -/
@[simp]
theorem lSubtreeAt_root {α : Type*} (cs : List (LabeledTree α)) :
    lSubtreeAt (.root cs) = .node cs := by rfl

/-- Subtree at `.child cs j u` equals `lSubtreeAt u`. -/
@[simp]
theorem lSubtreeAt_child {α : Type*} (cs : List (LabeledTree α))
    (j : Fin cs.length) (u : LNode cs[j.1]) :
    lSubtreeAt (.child cs j u) = lSubtreeAt u := by rfl

/-- Canonical characterization of `(LabeledTree.node cs).IsCanon`. -/
theorem isCanon_node_iff {α : Type*} [LinearOrder α] {cs : List (LabeledTree α)} :
    (LabeledTree.node cs).IsCanon ↔ 2 ≤ cs.length ∧
      cs.Pairwise (fun t₁ t₂ ↦ ∃ a b, t₁.minLeafOpt = some a ∧ t₂.minLeafOpt = some b ∧ a < b) ∧
      ∀ c ∈ cs, c.IsCanon :=
  ⟨fun ht ↦ by cases ht with | node _ h1 h2 h3 => exact ⟨h1, h2, h3⟩,
   fun ⟨h1, h2, h3⟩ ↦ .node cs h1 h2 h3⟩

/-- Tie-permitting labeled history on `LNode t` with `z` simultaneous events. -/
@[ext]
structure LHistory {α : Type*} (t : LabeledTree α) (z : ℕ) : Type _ where
  /-- Event-index assignment on internal nodes. -/
  toFun : LNode t → Fin z
  /-- Every event index `0, ..., z - 1` is realized by at least one internal node. -/
  surjective : Function.Surjective toFun
  /-- Ancestor strictly increases the event index. -/
  strictMono_ancestor : ∀ u v : LNode t, LAncestor u v → u ≠ v → toFun u < toFun v

/-- `Fintype` instance on `LHistory t z`. -/
noncomputable instance instFintypeLHistory {α : Type*} (t : LabeledTree α) (z : ℕ) :
    Fintype (LHistory t z) := by
  classical exact Fintype.ofInjective (fun f : LHistory t z ↦ f.toFun) fun _ _ h ↦ LHistory.ext h

/-- Total tie-permitting labeled histories of `t` across all admissible event counts `z`. -/
abbrev LHistoryTotal {α : Type*} (t : LabeledTree α) : Type _ :=
  Σ z : Fin (Fintype.card (LNode t) + 1), LHistory t z

/-- Bounded branching predicate on `LabeledTree α`: every node has at most `r` children. -/
def IsBoundedBranching {α : Type*} (r : ℕ) : LabeledTree α → Prop
  | .leaf _ => True
  | .node cs => cs.length ≤ r ∧ ∀ c ∈ cs, IsBoundedBranching r c

/-- `IsBoundedBranching` holds trivially at leaves. -/
@[simp]
theorem isBoundedBranching_leaf {α : Type*} (r : ℕ) (a : α) :
    IsBoundedBranching r (.leaf a) ↔ True := by rw [IsBoundedBranching]

/-- Characterization of `IsBoundedBranching` at an internal node. -/
@[simp]
theorem isBoundedBranching_node {α : Type*} (r : ℕ) (cs : List (LabeledTree α)) :
    IsBoundedBranching r (.node cs) ↔ cs.length ≤ r ∧ ∀ c ∈ cs, IsBoundedBranching r c := by
  rw [IsBoundedBranching]

/-- Equivalence between `IsBoundedBranching r t` and `IsAtMostRFurcating r t.forgetLabels`
for canonical trees. -/
theorem isBoundedBranching_iff_isAtMostRFurcating {α : Type*} [LinearOrder α] (r : ℕ) :
    ∀ {t : LabeledTree α}, t.IsCanon →
      (IsBoundedBranching r t ↔ IsAtMostRFurcating r t.forgetLabels)
  | .leaf _, _ => by simp
  | .node cs, .node _ hlen _ hc => by
    have ih : ∀ i : Fin (cs.length - 2 + 2),
        IsBoundedBranching r (cs[i.1]'(by omega)) ↔
          IsAtMostRFurcating r (cs[i.1]'(by omega)).forgetLabels :=
      fun i ↦ isBoundedBranching_iff_isAtMostRFurcating r (hc _ (List.getElem_mem _))
    rw [isBoundedBranching_node, LabeledTree.forgetLabels_node_of_two_le hlen,
      isAtMostRFurcating_node]
    refine ⟨fun ⟨hcs, hall⟩ ↦ ⟨by omega, fun i ↦ (ih i).mp (hall _ (List.getElem_mem _))⟩,
      fun ⟨hk, hall⟩ ↦ ⟨by omega, fun c hc' ↦ ?_⟩⟩
    obtain ⟨j, _, rfl⟩ := List.mem_iff_getElem.mp hc'
    exact (ih ⟨j, by omega⟩).mpr (hall ⟨j, by omega⟩)
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem _)

/-- Invariance of `IsBoundedBranching` under leaf relabeling. -/
theorem isBoundedBranching_map {α β : Type*} (r : ℕ) (f : α → β) :
    ∀ {t : LabeledTree α}, IsBoundedBranching r t ↔ IsBoundedBranching r (t.map f)
  | .leaf _ => by simp
  | .node cs => by
    have ih : ∀ c ∈ cs, IsBoundedBranching r c ↔ IsBoundedBranching r (c.map f) :=
      fun c _hc ↦ isBoundedBranching_map r f
    rw [LabeledTree.map_node, isBoundedBranching_node, isBoundedBranching_node, List.length_map]
    exact and_congr Iff.rfl ⟨fun h c' hc' ↦ by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'; exact (ih c hc).mp (h c hc),
      fun h c hc ↦ (ih c hc).mpr (h (c.map f) (List.mem_map.mpr ⟨c, hc, rfl⟩))⟩
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt _hc

/-- Leaf-grafting preserves `IsBoundedBranching r` whenever every grafted subtree does. -/
theorem isBoundedBranching_expandLeaves {α : Type*} {r : ℕ} {g : α → LabeledTree α} :
    ∀ {t : LabeledTree α}, IsBoundedBranching r t →
      (∀ a ∈ t.leafLabels, IsBoundedBranching r (g a)) →
      IsBoundedBranching r (t.expandLeaves g)
  | .leaf a, _, hg => by rw [LabeledTree.expandLeaves_leaf]; exact hg a (by simp)
  | .node cs, hb, hg => by
    rw [isBoundedBranching_node] at hb
    rw [LabeledTree.expandLeaves_node, isBoundedBranching_node, List.length_map]
    refine ⟨hb.1, fun c' hc' ↦ ?_⟩
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hc'
    exact isBoundedBranching_expandLeaves (hb.2 c hcm) fun a ha ↦ hg a (by
      rw [LabeledTree.leafLabels_node]
      exact List.mem_flatten.mpr ⟨c.leafLabels, List.mem_map.mpr ⟨c, hcm, rfl⟩, ha⟩)
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt hcm

/-! ### 2. Subtree Leaf-Set Properties -/

/-- Every subtree rooted at an internal node `u : LNode t` is an internal `.node`. -/
theorem lSubtreeAt_isNode {α : Type*} :
    ∀ {t : LabeledTree α} (u : LNode t), ∃ cs, lSubtreeAt u = .node cs
  | _, .root cs => ⟨cs, rfl⟩
  | _, .child _ _ u => lSubtreeAt_isNode u

/-- Every subtree `lSubtreeAt u` of a canonical tree is canonical. -/
theorem lSubtreeAt_isCanon {α : Type*} [LinearOrder α] :
    ∀ {t : LabeledTree α} (u : LNode t), t.IsCanon → (lSubtreeAt u).IsCanon
  | _, .root _, ht => ht
  | _, .child _ j u, ht =>
    lSubtreeAt_isCanon u ((isCanon_node_iff.mp ht).2.2 _ (List.getElem_mem j.2))

/-- Every subtree `lSubtreeAt u` of a bounded-branching tree has bounded branching. -/
theorem lSubtreeAt_isBoundedBranching {α : Type*} (r : ℕ) :
    ∀ {t : LabeledTree α} (u : LNode t),
      IsBoundedBranching r t → IsBoundedBranching r (lSubtreeAt u)
  | _, .root _, hb => hb
  | _, .child _ j u, hb => by
    rw [isBoundedBranching_node] at hb
    exact lSubtreeAt_isBoundedBranching r u (hb.2 _ (List.getElem_mem j.2))

private lemma lSubtreeAt_nodup {α : Type*} :
    ∀ {t : LabeledTree α} (u : LNode t), t.leafLabels.Nodup → (lSubtreeAt u).leafLabels.Nodup
  | _, .root _, hnd => hnd
  | _, .child _ j u, hnd => by
    classical
    exact lSubtreeAt_nodup u ((LabeledTree.nodup_leafLabels_node.mp hnd).1 _ (List.getElem_mem j.2))

/-- Leaf labels of `lSubtreeAt u` are leaf labels of the ambient tree `t`. -/
theorem lSubtreeAt_leafLabels_subset {α : Type*} :
    ∀ {t : LabeledTree α} (u : LNode t) {a : α}, a ∈ (lSubtreeAt u).leafLabels → a ∈ t.leafLabels
  | _, .root _, _, ha => ha
  | _, .child cs j u, _, ha => by
    rw [LabeledTree.leafLabels_node]
    exact List.mem_flatten.mpr ⟨cs[j.1].leafLabels, List.mem_map.mpr ⟨_, List.getElem_mem j.2, rfl⟩,
      lSubtreeAt_leafLabels_subset u ha⟩

/-- Invariance of `lSubtreeAt` under `lNodeCongr`. -/
@[simp]
theorem lSubtreeAt_lNodeCongr {α : Type*} {t₁ t₂ : LabeledTree α} (h : t₁ = t₂)
    (u : LNode t₁) : lSubtreeAt (lNodeCongr h u) = lSubtreeAt u := by subst h; rfl

/-- Incomparable internal nodes in a duplicate-free tree have disjoint leaf-label sets. -/
theorem lSubtreeAt_incomparable_disjoint {α : Type*} [DecidableEq α] :
    ∀ {t : LabeledTree α} {u₁ u₂ : LNode t}, t.leafLabels.Nodup →
      ¬ LAncestor u₁ u₂ → ¬ LAncestor u₂ u₁ →
      Disjoint (lSubtreeAt u₁).leafLabels.toFinset (lSubtreeAt u₂).leafLabels.toFinset
  | .node _, .root _, .root _, _, h12, _ => False.elim (h12 (lAncestor_refl _))
  | .node _, .root _, .child _ _ _, _, _, h21 => False.elim (h21 (.toRoot _ _))
  | .node _, .child _ _ _, .root _, _, h12, _ => False.elim (h12 (.toRoot _ _))
  | .node cs, .child _ j₁ w₁, .child _ j₂ w₂, hnd, h12, h21 => by
    obtain ⟨hnd_c, hpair⟩ := LabeledTree.nodup_leafLabels_node.mp hnd
    by_cases hj : j₁ = j₂
    · subst hj
      exact lSubtreeAt_incomparable_disjoint (u₁ := w₁) (u₂ := w₂)
        (hnd_c _ (List.getElem_mem j₁.2))
        (fun h ↦ h12 (.inChild cs j₁ h)) (fun h ↦ h21 (.inChild cs j₁ h))
    · have hpw := List.pairwise_iff_getElem.mp hpair
      have hdisj : Disjoint cs[j₁.1].leafLabels.toFinset cs[j₂.1].leafLabels.toFinset := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
        · exact hpw j₁.1 j₂.1 j₁.2 j₂.2 hlt
        · exact (hpw j₂.1 j₁.1 j₂.2 j₁.2 hgt).symm
      exact Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ Finset.disjoint_left.mp hdisj
        (List.mem_toFinset.mpr (lSubtreeAt_leafLabels_subset w₁ (List.mem_toFinset.mp ha₁)))
        (List.mem_toFinset.mpr (lSubtreeAt_leafLabels_subset w₂ (List.mem_toFinset.mp ha₂)))

private lemma lSubtreeAt_ssubset_of_lAncestor {α : Type*} [LinearOrder α] :
    ∀ {t : LabeledTree α} {u v : LNode t}, t.IsCanon → t.leafLabels.Nodup →
      LAncestor u v → u ≠ v →
      (lSubtreeAt u).leafLabels.toFinset ⊂ (lSubtreeAt v).leafLabels.toFinset
  | .node cs, _, _, ht, hnd, .toRoot _ u, hne => by
    cases u with
    | root => exact absurd rfl hne
    | child _ j w =>
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha ↦ List.mem_toFinset.mpr
        (lSubtreeAt_leafLabels_subset (.child cs j w) (List.mem_toFinset.mp ha)), fun heq ↦ ?_⟩
      obtain ⟨hlen, _, hc⟩ := isCanon_node_iff.mp ht
      let j' : Fin cs.length := ⟨if j.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hjj' : j' ≠ j := fun h ↦ by
        have hv : (if j.1 = 0 then 1 else 0) = j.1 := congrArg Fin.val h
        split_ifs at hv <;> omega
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
        (length_leafLabels_pos_of_isCanon (hc _ (List.getElem_mem j'.2))))
      have hb_root : b ∈ (LabeledTree.node cs).leafLabels.toFinset := by
        rw [List.mem_toFinset, LabeledTree.leafLabels_node]
        exact List.mem_flatten.mpr ⟨cs[j'.1].leafLabels,
          List.mem_map.mpr ⟨_, List.getElem_mem j'.2, rfl⟩, hb⟩
      have hb_j := lSubtreeAt_leafLabels_subset w (List.mem_toFinset.mp (heq ▸ hb_root))
      have hpw := List.pairwise_iff_getElem.mp (LabeledTree.nodup_leafLabels_node.mp hnd).2
      have hdisj : Disjoint cs[j.1].leafLabels.toFinset cs[j'.1].leafLabels.toFinset := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjj'.symm) with hlt | hgt
        · exact hpw j.1 j'.1 j.2 j'.2 hlt
        · exact (hpw j'.1 j.1 j'.2 j.2 hgt).symm
      exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hb_j) (List.mem_toFinset.mpr hb)
  | .node cs, _, _, ht, hnd, @LAncestor.inChild _ _ j u' v' huv, hne =>
    lSubtreeAt_ssubset_of_lAncestor (u := u') (v := v')
      ((isCanon_node_iff.mp ht).2.2 _ (List.getElem_mem j.2))
      ((LabeledTree.nodup_leafLabels_node.mp hnd).1 _ (List.getElem_mem j.2))
      huv (fun h ↦ hne (congrArg (LNode.child cs j) h))

/-- In a canonical duplicate-free tree, internal nodes are uniquely determined by their subtree
leaf-label sets. -/
theorem lSubtreeAt_leafLabels_inj {α : Type*} [LinearOrder α] {t : LabeledTree α}
    (ht : t.IsCanon) (hnd : t.leafLabels.Nodup) {u₁ u₂ : LNode t}
    (h : (lSubtreeAt u₁).leafLabels.toFinset = (lSubtreeAt u₂).leafLabels.toFinset) : u₁ = u₂ := by
  by_contra hne
  by_cases h12 : LAncestor u₁ u₂
  · exact (lSubtreeAt_ssubset_of_lAncestor ht hnd h12 hne).ne h
  · by_cases h21 : LAncestor u₂ u₁
    · exact (lSubtreeAt_ssubset_of_lAncestor ht hnd h21 (Ne.symm hne)).ne h.symm
    · have hdisj := lSubtreeAt_incomparable_disjoint hnd h12 h21
      rw [h, Finset.disjoint_self_iff_empty] at hdisj
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
        (length_leafLabels_pos_of_isCanon (lSubtreeAt_isCanon u₂ ht)))
      exact Finset.notMem_empty a (hdisj ▸ List.mem_toFinset.mpr ha)

/-- All children of a minimal internal node are leaves. -/
theorem minimal_lSubtreeAt_children_leaf {α : Type*} :
    ∀ {t : LabeledTree α} {u : LNode t}, (∀ v : LNode t, LAncestor v u → v = u) →
      ∀ {cs}, lSubtreeAt u = .node cs → ∀ c ∈ cs, ∃ a, c = .leaf a
  | _, .root cs, hmin, _, rfl, c, hc => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    cases hc' : cs[j] with
    | leaf a => exact ⟨a, rfl⟩
    | node gs =>
      exact nomatch hmin (.child cs ⟨j, hj⟩ (lNodeCongr hc'.symm (.root gs))) (.toRoot _ _)
  | _, .child cs' j _, hmin, _, hcs, c, hc =>
    minimal_lSubtreeAt_children_leaf
      (fun w hw ↦ eq_of_heq (LNode.child.inj (hmin (.child cs' j w) (.inChild cs' j hw))).2)
      hcs c hc

private lemma leafLabels_map_leaf {α : Type*} (l : List α) :
    (LabeledTree.node (l.map LabeledTree.leaf)).leafLabels = l := by
  rw [LabeledTree.leafLabels_node, List.map_map]
  induction l with | nil => rfl | cons _ _ ih => simpa [Function.comp_def] using ih

private lemma isCanon_node_sort_leaf {α : Type*} [LinearOrder α] (B : Finset α) (hB : 2 ≤ B.card) :
    (LabeledTree.node ((B.sort (· ≤ ·)).map LabeledTree.leaf)).IsCanon := by
  refine .node _ (by simpa [Finset.length_sort] using hB) ?_ fun c hc ↦ by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc; exact .leaf a
  rw [List.pairwise_map, List.pairwise_iff_getElem]; intro i j hi hj hij
  have hle := List.pairwise_iff_getElem.mp (B.pairwise_sort (· ≤ ·)) i j hi hj hij
  have hne : (B.sort (· ≤ ·))[i] ≠ (B.sort (· ≤ ·))[j] := fun h ↦ by
    have := ((B.sort_nodup (· ≤ ·)).getElem_inj_iff (i := i) (j := j)).mp h; omega
  exact ⟨_, _, LabeledTree.minLeafOpt_leaf _, LabeledTree.minLeafOpt_leaf _, lt_of_le_of_ne hle hne⟩

private lemma eq_leaf_map_and_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ l : List (LabeledTree α),
      l.Pairwise (fun t₁ t₂ ↦ ∃ a b, t₁.minLeafOpt = some a ∧ t₂.minLeafOpt = some b ∧ a < b) →
      (∀ c ∈ l, ∃ a, c = .leaf a) →
      l = (l.map LabeledTree.leafLabels).flatten.map LabeledTree.leaf ∧
        (l.map LabeledTree.leafLabels).flatten.Pairwise (· < ·)
  | [], _, _ => ⟨rfl, List.Pairwise.nil⟩
  | c :: cs', hp, hl => by
    obtain ⟨a, rfl⟩ := hl c List.mem_cons_self
    rw [List.pairwise_cons] at hp
    obtain ⟨ih1, ih2⟩ := eq_leaf_map_and_pairwise_lt cs' hp.2
      fun d hd ↦ hl d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons, LabeledTree.leafLabels_leaf, List.flatten_cons,
      List.singleton_append, List.map_cons, List.pairwise_cons]
    refine ⟨congrArg (LabeledTree.leaf a :: ·) ih1, fun b hb ↦ ?_, ih2⟩
    obtain ⟨u, hu, hbu⟩ := List.mem_flatten.mp hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b', hdb⟩ := hl d (List.mem_cons_of_mem _ hd)
    rw [hdb, LabeledTree.leafLabels_leaf, List.mem_singleton] at hbu; subst hbu
    obtain ⟨x, y, hx, hy, hxy⟩ := hp.1 (.leaf b) (hdb ▸ hd)
    rw [LabeledTree.minLeafOpt_leaf, Option.some.injEq] at hx hy; rw [hx, hy]; exact hxy

/-- Canonical node whose children are all leaves has duplicate-free leaves, size at least `2`, and
equals the sorted leaf-corolla on its leaf set. -/
theorem eq_node_sort_leaf_of_children_leaf {α : Type*} [LinearOrder α]
    {cs : List (LabeledTree α)} (ht : (LabeledTree.node cs).IsCanon)
    (hleaf : ∀ c ∈ cs, ∃ a, c = .leaf a) :
    (LabeledTree.node cs).leafLabels.Nodup ∧ 2 ≤ (LabeledTree.node cs).leafLabels.toFinset.card ∧
      LabeledTree.node cs =
        .node (((LabeledTree.node cs).leafLabels.toFinset.sort (· ≤ ·)).map LabeledTree.leaf) := by
  have ⟨_, hpair, _⟩ := isCanon_node_iff.mp ht
  obtain ⟨hcs_eq, hlt⟩ := eq_leaf_map_and_pairwise_lt cs hpair hleaf
  rw [← LabeledTree.leafLabels_node] at hcs_eq hlt
  have hnd : (LabeledTree.node cs).leafLabels.Nodup := hlt.imp ne_of_lt
  have hsort : (LabeledTree.node cs).leafLabels =
      (LabeledTree.node cs).leafLabels.toFinset.sort (· ≤ ·) :=
    ((List.perm_ext_iff_of_nodup hnd (Finset.sort_nodup _ _)).mpr (by simp)).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (hlt.imp le_of_lt) (Finset.pairwise_sort _ _)
  have hcard : 2 ≤ (LabeledTree.node cs).leafLabels.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd]
    have hl := congrArg List.length hcs_eq; rw [List.length_map] at hl
    have := (isCanon_node_iff.mp ht).1; omega
  refine ⟨hnd, hcard, ?_⟩; conv_lhs => rw [hcs_eq, hsort]

/-! ### 3. Surviving Leaves, Reindexing, Block Contraction, and Graft Inversion -/

/-- The erased non-minimum elements of a block `B`. -/
def blockMin {n : ℕ} (B : Finset (Fin n)) : Finset (Fin n) :=
  if h : B.Nonempty then B.erase (B.min' h) else ∅

/-- Leaves of `Fin n` surviving contraction of a block collection `P`. -/
def survivors {n : ℕ} (P : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ \ P.biUnion blockMin

/-- `a` is a survivor of `P` iff `a` is the minimum element of any block `B ∈ P` containing `a`. -/
theorem mem_survivors_iff {n : ℕ} {P : Finset (Finset (Fin n))} {a : Fin n} :
    a ∈ survivors P ↔ ∀ B ∈ P, a ∈ B → ∀ b ∈ B, a ≤ b := by
  simp only [survivors, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
    not_exists, not_and]
  refine ⟨fun h B hB ha b hb ↦ ?_, fun h B hB hmem ↦ ?_⟩
  · have hne : B.Nonempty := ⟨a, ha⟩
    have hna := h B hB; simp only [blockMin, hne, ↓reduceDIte, Finset.mem_erase, not_and] at hna
    rw [show a = B.min' hne from by_contra fun hc ↦ hna hc ha]; exact Finset.min'_le B b hb
  · by_cases hne : B.Nonempty
    · simp only [blockMin, hne, ↓reduceDIte, Finset.mem_erase] at hmem
      exact hmem.1
        (le_antisymm (h B hB hmem.2 _ (Finset.min'_mem B hne)) (Finset.min'_le B a hmem.2))
    · simp [blockMin, hne] at hmem

private lemma block_min'_mem_survivors {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP_disj : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂)
    {B : Finset (Fin n)} (hB : B ∈ P) (hBne : B.Nonempty) :
    B.min' hBne ∈ survivors P :=
  mem_survivors_iff.mpr fun B' hB' haB' c hcB' ↦ by
    have hBeq : B' = B := by
      by_contra hne
      exact Finset.disjoint_left.mp (hP_disj B' hB' B hB hne) haB' (Finset.min'_mem _ hBne)
    subst hBeq; exact Finset.min'_le B' c hcB'

/-- Exact count of surviving leaves after contracting a valid block collection `P`. -/
theorem card_survivors {r n : ℕ} {x : ℕ → ℕ} (P : ValidBlockCollection r n x) :
    (survivors P.1).card = n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j := by
  have hP := isValidBlockCollection_iff.mp P.2
  rw [survivors, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]
  have hsub : ∀ B : Finset (Fin n), blockMin B ⊆ B := fun B ↦ by
    dsimp [blockMin]; split_ifs <;> [exact Finset.erase_subset _ _; exact Finset.empty_subset _]
  rw [Finset.card_biUnion fun B₁ h₁ B₂ h₂ hne ↦
    (hP.2.1 B₁ h₁ B₂ h₂ hne).mono (hsub B₁) (hsub B₂)]
  have hsum_bm : (∑ B ∈ P.1, (blockMin B).card) = ∑ B ∈ P.1, (B.card - 1) :=
    Finset.sum_congr rfl fun B hB ↦ by
      have hne : B.Nonempty := Finset.card_pos.mp (by have := (hP.1 B hB).1; omega)
      simp [blockMin, hne, Finset.card_erase_of_mem (Finset.min'_mem B hne)]
  rw [hsum_bm]
  have hsum_add : ∑ B ∈ P.1, (B.card - 1) + P.1.card = ∑ B ∈ P.1, B.card := by
    conv_lhs => rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun B hB ↦ by have := (hP.1 B hB).1; omega
  have hpcard : P.1.card = ∑ j ∈ Finset.Icc 2 r, x j := card_of_validBlockCollection P.2
  have hbiu : ∑ B ∈ P.1, B.card = ∑ j ∈ Finset.Icc 2 r, j * x j := by
    rw [← Finset.card_biUnion (fun B₁ h₁ B₂ h₂ hne ↦ hP.2.1 B₁ h₁ B₂ h₂ hne)]
    exact card_biUnion_of_validBlockCollection P.2
  have hpred := sum_pred_mul_add_sum_eq r x; omega

private noncomputable def survIso {r n : ℕ} {x : ℕ → ℕ} (P : ValidBlockCollection r n x) :
    Fin (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j) ≃o ↥(survivors P.1) :=
  (survivors P.1).orderIsoOfFin (card_survivors P)

/-- Order-preserving embedding of surviving indices into `Fin n`. -/
noncomputable def survEmb {r n : ℕ} {x : ℕ → ℕ} (P : ValidBlockCollection r n x)
    (i : Fin (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j)) : Fin n := (survIso P i).1

/-- Left inverse projection sending `survivors P.1` back to `Fin (n - ∑ (j - 1) * x j)`. -/
noncomputable def invSurv {r n : ℕ} {x : ℕ → ℕ}
    (hx : x ∈ validSimEventTuples r n) (P : ValidBlockCollection r n x) (a : Fin n) :
    Fin (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j) :=
  if ha : a ∈ survivors P.1 then (survIso P).symm ⟨a, ha⟩
  else ⟨0, (sub_sum_pred_mul_bounds hx).2.2.1⟩

/-- Every image of `survEmb P` lies in `survivors P.1`. -/
theorem survEmb_mem {r n : ℕ} {x : ℕ → ℕ} (P : ValidBlockCollection r n x)
    (i : Fin (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j)) : survEmb P i ∈ survivors P.1 :=
  (survIso P i).2

/-- Strict monotonicity of `survEmb P`. -/
theorem survEmb_strictMono {r n : ℕ} {x : ℕ → ℕ} (P : ValidBlockCollection r n x) :
    StrictMono (survEmb P) := fun _ _ h ↦ (survIso P).strictMono h

/-- Left inverse cancellation `invSurv hx P (survEmb P i) = i`. -/
theorem invSurv_survEmb {r n : ℕ} {x : ℕ → ℕ}
    (hx : x ∈ validSimEventTuples r n) (P : ValidBlockCollection r n x) (i) :
    invSurv hx P (survEmb P i) = i := by
  dsimp [invSurv, survEmb]; split_ifs with h
  · exact (survIso P).symm_apply_apply i
  · exact False.elim (h (survIso P i).2)

/-- Right inverse cancellation `survEmb P (invSurv hx P a) = a` on `survivors P.1`. -/
theorem survEmb_invSurv {r n : ℕ} {x : ℕ → ℕ}
    (hx : x ∈ validSimEventTuples r n) (P : ValidBlockCollection r n x) {a : Fin n}
    (ha : a ∈ survivors P.1) : survEmb P (invSurv hx P a) = a := by
  dsimp [invSurv, survEmb]; split_ifs
  exact congrArg Subtype.val ((survIso P).apply_symm_apply ⟨a, ha⟩)

/-- Strict monotonicity of `invSurv hx P` on `survivors P.1`. -/
theorem invSurv_lt_invSurv {r n : ℕ} {x : ℕ → ℕ}
    (hx : x ∈ validSimEventTuples r n) (P : ValidBlockCollection r n x) {a b : Fin n}
    (ha : a ∈ survivors P.1) (hb : b ∈ survivors P.1) (hab : a < b) :
    invSurv hx P a < invSurv hx P b := by
  dsimp [invSurv]; split_ifs; exact (survIso P).symm.strictMono hab

/-- Simultaneous contraction of every maximal block in `P` inside `t`. -/
def contractBlocks {α : Type*} [LinearOrder α] [DecidableEq α]
    (P : Finset (Finset α)) : LabeledTree α → LabeledTree α
  | .leaf a => .leaf a
  | .node cs => match (LabeledTree.node cs).minLeafOpt with
    | some a => if (LabeledTree.node cs).leafLabels.toFinset ∈ P then .leaf a
      else .node (cs.map (contractBlocks P))
    | none => .node (cs.map (contractBlocks P))

/-- Grafting function replacing the minimum element of each `B ∈ P` with the corolla on `B`. -/
noncomputable def graftBlocks {α : Type*} [LinearOrder α]
    (P : Finset (Finset α)) (a : α) : LabeledTree α :=
  if h : ∃ B ∈ P, a ∈ B then .node (((Classical.choose h).sort (· ≤ ·)).map LabeledTree.leaf)
  else .leaf a

/-- Formula for `graftBlocks P a` when `a ∈ B` for `B ∈ P`. -/
theorem graftBlocks_of_mem {α : Type*} [LinearOrder α] {P : Finset (Finset α)}
    (hP : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂)
    {B : Finset α} (hB : B ∈ P) {a : α} (ha : a ∈ B) :
    graftBlocks P a = .node ((B.sort (· ≤ ·)).map LabeledTree.leaf) := by
  have hex : ∃ B' ∈ P, a ∈ B' := ⟨B, hB, ha⟩
  simp only [graftBlocks, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = B := by
    by_contra hne; exact Finset.disjoint_left.mp (hP _ hspec.1 _ hB hne) hspec.2 ha
  rw [heq]

/-- Formula for `graftBlocks P a` when `a` lies in no block of `P`. -/
theorem graftBlocks_of_notMem {α : Type*} [LinearOrder α] {P : Finset (Finset α)}
    {a : α} (ha : ∀ B ∈ P, a ∉ B) : graftBlocks P a = .leaf a :=
  dite_eq_right_iff.mpr fun ⟨B, hB, hm⟩ ↦ absurd hm (ha B hB)

/-- Complete structural specification of `graftBlocks P a` when `a` is minimal in its block. -/
theorem graftBlocks_spec {α : Type*} [LinearOrder α] {r : ℕ} {P : Finset (Finset α)}
    (hP_card : ∀ B ∈ P, 2 ≤ B.card ∧ B.card ≤ r)
    (hP_disj : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂)
    {a : α} (ha : ∀ B ∈ P, a ∈ B → ∀ b ∈ B, a ≤ b) :
    (graftBlocks P a).IsCanon ∧ IsBoundedBranching r (graftBlocks P a) ∧
      (graftBlocks P a).minLeafOpt = some a ∧ (graftBlocks P a).leafLabels.Nodup ∧
      (∀ b, b ∈ (graftBlocks P a).leafLabels ↔
        (∃ B ∈ P, a ∈ B ∧ b ∈ B) ∨ (∀ B ∈ P, a ∉ B) ∧ b = a) := by
  by_cases hex : ∃ B ∈ P, a ∈ B
  · obtain ⟨B, hB, haB⟩ := hex; rw [graftBlocks_of_mem hP_disj hB haB]; have hc := hP_card B hB
    refine ⟨isCanon_node_sort_leaf B hc.1, ?_, ?_, ?_, ?_⟩
    · simp only [isBoundedBranching_node, List.length_map, Finset.length_sort]
      exact ⟨hc.2, fun c hc' ↦ by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc'; simp⟩
    · rw [LabeledTree.minLeafOpt_eq_some_iff, leafLabels_map_leaf]
      exact ⟨(Finset.mem_sort (· ≤ ·)).mpr haB,
        fun b hb ↦ ha B hB haB b ((Finset.mem_sort (· ≤ ·)).mp hb)⟩
    · rw [leafLabels_map_leaf]; exact B.sort_nodup (· ≤ ·)
    · intro b; rw [leafLabels_map_leaf, Finset.mem_sort (· ≤ ·)]
      refine ⟨fun hb ↦ Or.inl ⟨B, hB, haB, hb⟩, ?_⟩
      rintro (⟨B', hB', haB', hb'⟩ | ⟨hno, rfl⟩)
      · by_cases heq : B' = B
        · rwa [← heq]
        · exact False.elim (Finset.disjoint_left.mp (hP_disj B' hB' B hB heq) haB' haB)
      · exact False.elim (hno B hB haB)
  · push Not at hex; rw [graftBlocks_of_notMem hex]
    refine ⟨.leaf a, by simp, by simp, by simp, fun b ↦ ?_⟩
    simp only [LabeledTree.leafLabels_leaf, List.mem_singleton]
    exact ⟨fun h ↦ Or.inr ⟨hex, h⟩, fun h ↦ by
      rcases h with ⟨B, hB, haB, _⟩ | ⟨_, rfl⟩
      · exact False.elim (hex B hB haB)
      · rfl⟩

/-- Decomposition invariant asserting every block in `P` either occurs as a minimal subtree of `s`
or is disjoint from `s.leafLabels`. -/
def BlocksDecomp {α : Type*} [LinearOrder α] (P : Finset (Finset α)) (s : LabeledTree α) : Prop :=
  ∀ B ∈ P, (∃ u : LNode s, (∀ v : LNode s, LAncestor v u → v = u) ∧
      (lSubtreeAt u).leafLabels.toFinset = B) ∨ Disjoint B s.leafLabels.toFinset

/-- Unfolded characterization of `BlocksDecomp`. -/
theorem blocksDecomp_iff {α : Type*} [LinearOrder α] (P : Finset (Finset α))
    (s : LabeledTree α) :
    BlocksDecomp P s ↔
      ∀ B ∈ P, (∃ u : LNode s, (∀ v : LNode s, LAncestor v u → v = u) ∧
        (lSubtreeAt u).leafLabels.toFinset = B) ∨ Disjoint B s.leafLabels.toFinset :=
  Iff.rfl

private lemma blocksDecomp_child {α : Type*} [LinearOrder α] {P : Finset (Finset α)}
    {cs : List (LabeledTree α)} (hnd : (LabeledTree.node cs).leafLabels.Nodup)
    (hnot : (LabeledTree.node cs).leafLabels.toFinset ∉ P)
    (hdec : BlocksDecomp P (.node cs)) (j : Fin cs.length) : BlocksDecomp P cs[j.1] := by
  intro B hB
  rcases hdec B hB with ⟨u, hmin, hu⟩ | hdisj
  · cases u with
    | root => exact False.elim (hnot (hu ▸ hB))
    | child _ j' u' =>
      by_cases hj : j' = j
      · subst hj; exact Or.inl ⟨u', fun w hw ↦
          eq_of_heq (LNode.child.inj (hmin (.child cs j' w) (.inChild cs j' hw))).2, hu⟩
      · have hpw := List.pairwise_iff_getElem.mp (LabeledTree.nodup_leafLabels_node.mp hnd).2
        have hdj : Disjoint cs[j'.1].leafLabels.toFinset cs[j.1].leafLabels.toFinset := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
          · exact hpw j'.1 j.1 j'.2 j.2 hlt
          · exact (hpw j.1 j'.1 j.2 j'.2 hgt).symm
        exact Or.inr (hdj.mono_left fun a ha ↦ List.mem_toFinset.mpr
          (lSubtreeAt_leafLabels_subset u' (List.mem_toFinset.mp (hu.symm ▸ ha))))
  · refine Or.inr (hdisj.mono_right fun a ha ↦ ?_)
    rw [List.mem_toFinset, LabeledTree.leafLabels_node]
    exact List.mem_flatten.mpr ⟨cs[j.1].leafLabels, List.mem_map.mpr ⟨_, List.getElem_mem j.2, rfl⟩,
      List.mem_toFinset.mp ha⟩

/-- Complete structural specification of `contractBlocks P s` under `BlocksDecomp P s`. -/
theorem contractBlocks_spec {r n : ℕ} {P : Finset (Finset (Fin n))}
    (hP_card : ∀ B ∈ P, 2 ≤ B.card ∧ B.card ≤ r)
    (hP_disj : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) :
    ∀ {s : LabeledTree (Fin n)}, s.IsCanon → s.leafLabels.Nodup → IsBoundedBranching r s →
      BlocksDecomp P s →
      (contractBlocks P s).minLeafOpt = s.minLeafOpt ∧ (contractBlocks P s).IsCanon ∧
      IsBoundedBranching r (contractBlocks P s) ∧ (contractBlocks P s).leafLabels.Nodup ∧
      (contractBlocks P s).leafLabels.toFinset = s.leafLabels.toFinset ∩ survivors P ∧
      (contractBlocks P s).expandLeaves (graftBlocks P) = s
  | .leaf a, _, _, _, hdec => by
    have hno : ∀ B ∈ P, a ∉ B := fun B hB ha ↦ by
      rcases hdec B hB with ⟨u, _⟩ | hdisj
      · cases u
      · exact Finset.disjoint_left.mp hdisj ha (by simp)
    have has : a ∈ survivors P := mem_survivors_iff.mpr fun B hB ha ↦ False.elim (hno B hB ha)
    rw [contractBlocks]
    refine ⟨rfl, .leaf a, by simp, by simp, by ext x; simp [has], ?_⟩
    rw [LabeledTree.expandLeaves_leaf, graftBlocks_of_notMem hno]
  | .node cs, ht, hnd, hb, hdec => by
    have hne : (LabeledTree.node cs).leafLabels.toFinset.Nonempty :=
      let ⟨x, hx⟩ := List.exists_mem_of_ne_nil _
        (List.ne_nil_of_length_pos (length_leafLabels_pos_of_isCanon ht))
      ⟨x, List.mem_toFinset.mpr hx⟩
    set a := (LabeledTree.node cs).leafLabels.toFinset.min' hne
    have hmin_opt := LabeledTree.minLeafOpt_eq_some_min' rfl hne
    have ha_mem : a ∈ (LabeledTree.node cs).leafLabels :=
      List.mem_toFinset.mp (Finset.min'_mem _ hne)
    have ha_le : ∀ b ∈ (LabeledTree.node cs).leafLabels, a ≤ b :=
      fun b hb ↦ Finset.min'_le _ b (List.mem_toFinset.mpr hb)
    have ha_surv : a ∈ survivors P := mem_survivors_iff.mpr fun B hB haB b hbB ↦ by
      rcases hdec B hB with ⟨u, _, hu⟩ | hdisj
      · exact ha_le b (lSubtreeAt_leafLabels_subset u (List.mem_toFinset.mp (hu.symm ▸ hbB)))
      · exact False.elim (Finset.disjoint_left.mp hdisj haB (List.mem_toFinset.mpr ha_mem))
    by_cases hmem : (LabeledTree.node cs).leafLabels.toFinset ∈ P
    · have hcb : contractBlocks P (.node cs) = .leaf a := by
        rw [contractBlocks, hmin_opt]; dsimp only; split_ifs; rfl
      rw [hcb]; refine ⟨by rw [LabeledTree.minLeafOpt_leaf, hmin_opt], .leaf a,
        by simp, by simp, ?_, ?_⟩
      · ext x; simp only [LabeledTree.leafLabels_leaf, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.mem_singleton, Finset.mem_inter, List.mem_toFinset]
        exact ⟨fun h ↦ h ▸ ⟨ha_mem, ha_surv⟩, fun ⟨hx, hxs⟩ ↦
          le_antisymm (mem_survivors_iff.mp hxs _ hmem (List.mem_toFinset.mpr hx) a
            (List.mem_toFinset.mpr ha_mem)) (ha_le x hx)⟩
      · rw [LabeledTree.expandLeaves_leaf,
          graftBlocks_of_mem hP_disj hmem (List.mem_toFinset.mpr ha_mem)]
        rcases hdec _ hmem with ⟨u, hmin, hu⟩ | hdisj
        · have hur : u = .root cs := lSubtreeAt_leafLabels_inj ht hnd hu; subst hur
          exact (eq_node_sort_leaf_of_children_leaf ht
            (minimal_lSubtreeAt_children_leaf hmin rfl)).2.2.symm
        · exact False.elim (Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha_mem)
            (List.mem_toFinset.mpr ha_mem))
    · have hcb : contractBlocks P (.node cs) = .node (cs.map (contractBlocks P)) := by
        rw [contractBlocks, hmin_opt]; dsimp only; split_ifs; rfl
      have ⟨hlen, hpair, hc⟩ := isCanon_node_iff.mp ht
      have ⟨hnd_c, hpair_c⟩ := LabeledTree.nodup_leafLabels_node.mp hnd
      rw [isBoundedBranching_node] at hb
      have ih_mem : ∀ c ∈ cs,
          (contractBlocks P c).minLeafOpt = c.minLeafOpt ∧ (contractBlocks P c).IsCanon ∧
          IsBoundedBranching r (contractBlocks P c) ∧ (contractBlocks P c).leafLabels.Nodup ∧
          (contractBlocks P c).leafLabels.toFinset = c.leafLabels.toFinset ∩ survivors P ∧
          (contractBlocks P c).expandLeaves (graftBlocks P) = c := fun c hc' ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
        exact contractBlocks_spec hP_card hP_disj (hc _ (List.getElem_mem hj))
          (hnd_c _ (List.getElem_mem hj)) (hb.2 _ (List.getElem_mem hj))
          (blocksDecomp_child hnd hmem hdec ⟨j, hj⟩)
      have hset : (contractBlocks P (.node cs)).leafLabels.toFinset =
          (LabeledTree.node cs).leafLabels.toFinset ∩ survivors P := by
        rw [hcb]; ext x; simp only [LabeledTree.leafLabels_node, List.mem_toFinset,
          List.mem_flatten, List.mem_map, Finset.mem_inter]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨_, ⟨c, hcm, rfl⟩, rfl⟩, hxl⟩
          obtain ⟨hxc, hxs⟩ := Finset.mem_inter.mp
            ((ih_mem c hcm).2.2.2.2.1 ▸ List.mem_toFinset.mpr hxl)
          exact ⟨⟨c.leafLabels, ⟨c, hcm, rfl⟩, List.mem_toFinset.mp hxc⟩, hxs⟩
        · rintro ⟨⟨_, ⟨c, hcm, rfl⟩, hxc⟩, hxs⟩
          have hxm := (ih_mem c hcm).2.2.2.2.1.symm ▸
            Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxc, hxs⟩
          exact ⟨(contractBlocks P c).leafLabels, ⟨_, ⟨c, hcm, rfl⟩, rfl⟩, List.mem_toFinset.mp hxm⟩
      refine ⟨?_, ?_, ?_, ?_, hset, ?_⟩
      · rw [hmin_opt, LabeledTree.minLeafOpt_eq_some_iff]
        have ha_in := List.mem_toFinset.mp (hset.symm ▸ Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr ha_mem, ha_surv⟩)
        exact ⟨ha_in, fun b hb' ↦ ha_le b
          (List.mem_toFinset.mp (Finset.mem_inter.mp (hset ▸ List.mem_toFinset.mpr hb')).1)⟩
      · rw [hcb]; refine .node _ (by simpa using hlen) ?_ fun c' hc' ↦ by
          obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hc'; exact (ih_mem c hcm).2.1
        rw [List.pairwise_map]; exact hpair.imp_of_mem fun {c₁ c₂} hc₁ hc₂ ⟨x, y, hx, hy, hxy⟩ ↦
          ⟨x, y, (ih_mem c₁ hc₁).1 ▸ hx, (ih_mem c₂ hc₂).1 ▸ hy, hxy⟩
      · rw [hcb, isBoundedBranching_node, List.length_map]
        exact ⟨hb.1, fun c' hc' ↦ by
          obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hc'; exact (ih_mem c hcm).2.2.1⟩
      · rw [hcb, LabeledTree.nodup_leafLabels_node]
        refine ⟨fun c' hc' ↦ by
            obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hc'; exact (ih_mem c hcm).2.2.2.1, ?_⟩
        rw [List.pairwise_map]; refine hpair_c.imp_of_mem fun {c₁ c₂} hc₁ hc₂ hdj ↦ ?_
        rw [(ih_mem c₁ hc₁).2.2.2.2.1, (ih_mem c₂ hc₂).2.2.2.2.1]
        exact hdj.mono Finset.inter_subset_left Finset.inter_subset_left
      · rw [hcb, LabeledTree.expandLeaves_node, List.map_map]; congr 1
        exact (List.map_congr_left fun c hcm ↦ (ih_mem c hcm).2.2.2.2.2).trans (List.map_id cs)
termination_by s => labeledTreeDepth s
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem hj)

private lemma mem_leafLabels_expandLeaves_graftBlocks {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP_disj : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂)
    {s : LabeledTree (Fin n)} {a : Fin n} (ha : a ∈ s.leafLabels) :
    a ∈ (s.expandLeaves (graftBlocks P)).leafLabels := by
  rw [LabeledTree.leafLabels_expandLeaves, List.mem_flatten]
  refine ⟨(graftBlocks P a).leafLabels, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
  by_cases hex : ∃ B ∈ P, a ∈ B
  · obtain ⟨B, hB, haB⟩ := hex
    rw [graftBlocks_of_mem hP_disj hB haB, leafLabels_map_leaf, Finset.mem_sort]
    exact haB
  · push Not at hex; rw [graftBlocks_of_notMem hex]; simp

private lemma expandLeaves_node_notMem_blocks {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP_disj : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂)
    {cs : List (LabeledTree (Fin n))} (ht : (LabeledTree.node cs).IsCanon)
    (hnd : (LabeledTree.node cs).leafLabels.Nodup)
    (hs : ∀ a ∈ (LabeledTree.node cs).leafLabels, a ∈ survivors P) :
    ((LabeledTree.node cs).expandLeaves (graftBlocks P)).leafLabels.toFinset ∉ P := by
  intro hmemP
  have ⟨_, _, hc⟩ := isCanon_node_iff.mp ht
  have hpair_c := (LabeledTree.nodup_leafLabels_node.mp hnd).2
  have h0 : 0 < cs.length := by omega
  have h1 : 1 < cs.length := by omega
  obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
    (length_leafLabels_pos_of_isCanon (hc _ (List.getElem_mem h0))))
  obtain ⟨a₁, ha₁⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
    (length_leafLabels_pos_of_isCanon (hc _ (List.getElem_mem h1))))
  have hdisj01 := (List.pairwise_iff_getElem.mp hpair_c) 0 1 h0 h1 (by omega)
  have hne : a₀ ≠ a₁ := fun heq ↦ Finset.disjoint_left.mp hdisj01
    (List.mem_toFinset.mpr ha₀) (heq ▸ List.mem_toFinset.mpr ha₁)
  have ha₀_s : a₀ ∈ (LabeledTree.node cs).leafLabels := by
    rw [LabeledTree.leafLabels_node]
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem h0, rfl⟩, ha₀⟩
  have ha₁_s : a₁ ∈ (LabeledTree.node cs).leafLabels := by
    rw [LabeledTree.leafLabels_node]
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem h1, rfl⟩, ha₁⟩
  have ha₀_b := List.mem_toFinset.mpr (mem_leafLabels_expandLeaves_graftBlocks hP_disj ha₀_s)
  have ha₁_b := List.mem_toFinset.mpr (mem_leafLabels_expandLeaves_graftBlocks hP_disj ha₁_s)
  exact hne (le_antisymm
    (mem_survivors_iff.mp (hs a₀ ha₀_s) _ hmemP ha₀_b a₁ ha₁_b)
    (mem_survivors_iff.mp (hs a₁ ha₁_s) _ hmemP ha₁_b a₀ ha₀_b))

/-- Contraction is the left inverse of grafting on surviving canonical trees. -/
theorem contractBlocks_expandLeaves_graftBlocks {r n : ℕ} {P : Finset (Finset (Fin n))}
    (hP_card : ∀ B ∈ P, 2 ≤ B.card ∧ B.card ≤ r)
    (hP_disj : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) :
    ∀ {s : LabeledTree (Fin n)}, s.IsCanon → s.leafLabels.Nodup →
      (∀ a ∈ s.leafLabels, a ∈ survivors P) →
      contractBlocks P (s.expandLeaves (graftBlocks P)) = s
  | .leaf a, _, _, hs => by
    have has := hs a (by simp)
    rw [LabeledTree.expandLeaves_leaf]
    by_cases hex : ∃ B ∈ P, a ∈ B
    · obtain ⟨B, hB, haB⟩ := hex
      have hspec := graftBlocks_spec hP_card hP_disj
        (fun B' hB' haB' ↦ mem_survivors_iff.mp has B' hB' haB')
      rw [graftBlocks_of_mem hP_disj hB haB, contractBlocks]
      have hmin : (LabeledTree.node ((B.sort (· ≤ ·)).map LabeledTree.leaf)).minLeafOpt =
          some a := by
        rw [← graftBlocks_of_mem hP_disj hB haB]; exact hspec.2.2.1
      have hset : (LabeledTree.node ((B.sort (· ≤ ·)).map LabeledTree.leaf)).leafLabels.toFinset ∈
          P := by
        rw [leafLabels_map_leaf, Finset.sort_toFinset]; exact hB
      rw [hmin]; dsimp only
      split_ifs with hm
      · rfl
      · exact absurd hset hm
    · push Not at hex; rw [graftBlocks_of_notMem hex, contractBlocks]
  | .node cs, ht, hnd, hs => by
    have ⟨_, _, hc⟩ := isCanon_node_iff.mp ht
    have hnd_c := (LabeledTree.nodup_leafLabels_node.mp hnd).1
    have hnot := expandLeaves_node_notMem_blocks hP_disj ht hnd hs
    rw [LabeledTree.expandLeaves_node, contractBlocks]
    have hrec : (cs.map (fun c ↦ LabeledTree.expandLeaves (graftBlocks P) c)).map
        (contractBlocks P) = cs := by
      rw [List.map_map]
      refine (List.map_congr_left fun c hcm ↦ ?_).trans (List.map_id cs)
      exact contractBlocks_expandLeaves_graftBlocks hP_card hP_disj
        (hc c hcm) (hnd_c c hcm) fun a ha ↦ hs a (by
          rw [LabeledTree.leafLabels_node]
          exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨c, hcm, rfl⟩, ha⟩)
    cases (LabeledTree.node (cs.map
        (fun c ↦ LabeledTree.expandLeaves (graftBlocks P) c))).minLeafOpt with
    | none => dsimp only; rw [hrec]
    | some a =>
      dsimp only
      have hnot' : (LabeledTree.node (cs.map
          (fun c ↦ LabeledTree.expandLeaves (graftBlocks P) c))).leafLabels.toFinset ∉ P := by
        simpa [LabeledTree.expandLeaves_node] using hnot
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot', hrec]
termination_by s => labeledTreeDepth s
decreasing_by exact labeledTreeDepth_mem_lt hcm

/-! ### 4. First-Event Poset and History Equivalence -/

private lemma existsUnique_child_mem_leafLabels {α : Type*}
    {cs : List (LabeledTree α)} {a : α} (ha : a ∈ (LabeledTree.node cs).leafLabels)
    (hnodup : (LabeledTree.node cs).leafLabels.Nodup) :
    ∃! j : Fin cs.length, a ∈ cs[j.1].leafLabels := by
  classical
  have hpair := (LabeledTree.nodup_leafLabels_node.mp hnodup).2
  rw [LabeledTree.leafLabels_node, List.mem_flatten] at ha
  obtain ⟨_, hl, hal⟩ := ha; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  obtain ⟨j₀, hj₀, rfl⟩ := List.mem_iff_getElem.mp hc
  refine ⟨⟨j₀, hj₀⟩, hal, fun j hj ↦ ?_⟩; by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact Finset.disjoint_left.mp ((List.pairwise_iff_getElem.mp hpair) j.1 j₀ j.2 hj₀ hlt)
      (List.mem_toFinset.mpr hj) (List.mem_toFinset.mpr hal)
  · exact Finset.disjoint_left.mp ((List.pairwise_iff_getElem.mp hpair) j₀ j.1 hj₀ j.2 hgt)
      (List.mem_toFinset.mpr hal) (List.mem_toFinset.mpr hj)

private noncomputable def childIdx {α : Type*} {cs : List (LabeledTree α)} {a : α}
    (ha : a ∈ (LabeledTree.node cs).leafLabels)
    (hnodup : (LabeledTree.node cs).leafLabels.Nodup) : Fin cs.length :=
  Classical.choose (existsUnique_child_mem_leafLabels ha hnodup).exists

private lemma mem_childIdx {α : Type*} {cs : List (LabeledTree α)} {a : α}
    (ha : a ∈ (LabeledTree.node cs).leafLabels)
    (hnodup : (LabeledTree.node cs).leafLabels.Nodup) :
    a ∈ cs[(childIdx ha hnodup).1].leafLabels :=
  Classical.choose_spec (existsUnique_child_mem_leafLabels ha hnodup).exists

private lemma childIdx_unique {α : Type*} {cs : List (LabeledTree α)} {a : α}
    (ha : a ∈ (LabeledTree.node cs).leafLabels)
    (hnodup : (LabeledTree.node cs).leafLabels.Nodup) {j : Fin cs.length}
    (hj : a ∈ cs[j.1].leafLabels) : j = childIdx ha hnodup :=
  (existsUnique_child_mem_leafLabels ha hnodup).unique hj (mem_childIdx ha hnodup)

private lemma mem_leafLabels_node_of_mem {α : Type*} {cs : List (LabeledTree α)}
    (j : Fin cs.length) {a : α} (ha : a ∈ cs[j.1].leafLabels) :
    a ∈ (LabeledTree.node cs).leafLabels := by
  rw [LabeledTree.leafLabels_node]
  exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem j.2, rfl⟩, ha⟩

private abbrev ActiveLeaf {α : Type*} (s : LabeledTree α) (P : Finset (Finset α)) : Type _ :=
  {a : α // a ∈ s.leafLabels ∧ ∃ B ∈ P, a ∈ B}

private lemma lNode_graftBlocks_subsingleton {α : Type*} [LinearOrder α]
    (P : Finset (Finset α)) (a : α) : Subsingleton (LNode (graftBlocks P a)) := by
  constructor; intro u v
  by_cases h : ∃ B ∈ P, a ∈ B
  · have hgb : graftBlocks P a =
        .node (((Classical.choose h).sort (· ≤ ·)).map LabeledTree.leaf) := by
      dsimp [graftBlocks]; split_ifs; rfl
    apply (lNodeCongr hgb).injective
    cases hu : lNodeCongr hgb u with
    | root => cases hv : lNodeCongr hgb v with
      | root => rfl
      | child _ j₂ w₂ => exact False.elim (nomatch lNodeCongr (List.getElem_map _) w₂)
    | child _ j₁ w₁ => exact False.elim (nomatch lNodeCongr (List.getElem_map _) w₁)
  · have hgb : graftBlocks P a = .leaf a := by dsimp [graftBlocks]; split_ifs; rfl
    exact False.elim (nomatch lNodeCongr hgb u)

private def lNodeExpandChild {α : Type*} (P : Finset (Finset α))
    (cs : List (LabeledTree α)) (k : Fin cs.length) :
    LNode cs[k.1] ⊕ ActiveLeaf cs[k.1] P → LNode (.node cs) ⊕ ActiveLeaf (.node cs) P
  | .inl u₀ => .inl (.child cs k u₀)
  | .inr x => .inr ⟨x.1, mem_leafLabels_node_of_mem k x.2.1, x.2.2⟩

private noncomputable def lNodeExpandFun {α : Type*} [LinearOrder α] (P : Finset (Finset α)) :
    ∀ {s : LabeledTree α}, LNode (s.expandLeaves (graftBlocks P)) → LNode s ⊕ ActiveLeaf s P
  | .leaf a, u =>
    if h : ∃ B ∈ P, a ∈ B then
      .inr ⟨a, LabeledTree.leafLabels_leaf a ▸ List.mem_singleton_self a, h⟩
    else
      have hgb : (LabeledTree.leaf a).expandLeaves (graftBlocks P) = .leaf a := by
        rw [LabeledTree.expandLeaves_leaf, graftBlocks_of_notMem (by push Not at h; exact h)]
      False.elim (nomatch lNodeCongr hgb u)
  | .node cs, u =>
    match lNodeNodeEquiv _ (lNodeCongr (LabeledTree.expandLeaves_node (graftBlocks P) cs) u) with
    | .inl () => .inl (.root cs)
    | .inr ⟨j', w'⟩ =>
      let k : Fin cs.length := ⟨j'.1, by simpa using j'.2⟩
      lNodeExpandChild P cs k (lNodeExpandFun P (lNodeCongr (List.getElem_map _) w'))
termination_by s => labeledTreeDepth s
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem (by simpa using j'.2))

private noncomputable def lNodeExpandInv {α : Type*} [LinearOrder α] (P : Finset (Finset α)) :
    ∀ {s : LabeledTree α}, s.leafLabels.Nodup →
      LNode s ⊕ ActiveLeaf s P → LNode (s.expandLeaves (graftBlocks P))
  | .leaf _, _, .inl v => nomatch v
  | .leaf a, _, .inr x =>
    have ha : x.1 = a := by simpa [LabeledTree.leafLabels_leaf] using x.2.1
    have h : ∃ B ∈ P, a ∈ B := ha ▸ x.2.2
    have hgb : .node (((Classical.choose h).sort (· ≤ ·)).map LabeledTree.leaf) =
        (LabeledTree.leaf a).expandLeaves (graftBlocks P) := by
      rw [LabeledTree.expandLeaves_leaf]; dsimp [graftBlocks]; split_ifs; rfl
    lNodeCongr hgb (.root _)
  | .node cs, hnd, y =>
    have hnd_c := (LabeledTree.nodup_leafLabels_node.mp hnd).1
    lNodeCongr (LabeledTree.expandLeaves_node (graftBlocks P) cs).symm <|
      match y with
      | .inl (.root _) => .root _
      | .inl (.child _ j w) =>
        .child _ ⟨j.1, by simp⟩ (lNodeCongr (List.getElem_map _).symm
          (lNodeExpandInv P (hnd_c _ (List.getElem_mem j.2)) (.inl w)))
      | .inr x =>
        let j := childIdx x.2.1 hnd
        .child _ ⟨j.1, by simp⟩ (lNodeCongr (List.getElem_map _).symm
          (lNodeExpandInv P (hnd_c _ (List.getElem_mem j.2))
            (.inr ⟨x.1, mem_childIdx x.2.1 hnd, x.2.2⟩)))
termination_by s => labeledTreeDepth s
decreasing_by
  · exact labeledTreeDepth_mem_lt (List.getElem_mem j.2)
  · exact labeledTreeDepth_mem_lt (List.getElem_mem (childIdx x.2.1 hnd).2)

private lemma lNodeExpandInv_fun {α : Type*} [LinearOrder α] (P : Finset (Finset α)) :
    ∀ {s : LabeledTree α} (hnd : s.leafLabels.Nodup)
      (u : LNode (s.expandLeaves (graftBlocks P))),
      lNodeExpandInv P hnd (lNodeExpandFun P u) = u
  | .leaf a, _, u => by
    rw [lNodeExpandFun]; split_ifs with h
    · apply (lNodeCongr (LabeledTree.expandLeaves_leaf (graftBlocks P) a)).injective
      exact @Subsingleton.elim _ (lNode_graftBlocks_subsingleton P a) _ _
    · have hgb : (LabeledTree.leaf a).expandLeaves (graftBlocks P) = .leaf a := by
        rw [LabeledTree.expandLeaves_leaf, graftBlocks_of_notMem (by push Not at h; exact h)]
      exact False.elim (nomatch lNodeCongr hgb u)
  | .node cs, hnd, u => by
    have hnd_c := (LabeledTree.nodup_leafLabels_node.mp hnd).1
    have hfg := LabeledTree.expandLeaves_node (graftBlocks P) cs
    rw [lNodeExpandFun]
    cases hu : lNodeCongr hfg u with
    | root =>
      simp only [lNodeNodeEquiv, Equiv.coe_fn_mk]
      rw [lNodeExpandInv]
      symm; rw [← hu, lNodeCongr_trans, lNodeCongr_rfl]
    | child _ j' w' =>
      simp only [lNodeNodeEquiv, Equiv.coe_fn_mk]
      let j : Fin cs.length := ⟨j'.1, by simpa using j'.2⟩
      have ih := lNodeExpandInv_fun P (hnd_c _ (List.getElem_mem j.2))
        (lNodeCongr (List.getElem_map _) w')
      have hu_eq : u = lNodeCongr hfg.symm (.child _ j' w') := by
        rw [← hu, lNodeCongr_trans, lNodeCongr_rfl]
      cases hsub : lNodeExpandFun P (lNodeCongr (List.getElem_map _) w') with
      | inl u₀ =>
        rw [hsub] at ih; simp only [lNodeExpandChild]; rw [lNodeExpandInv]; dsimp only
        rw [ih, lNodeCongr_trans, lNodeCongr_rfl]
        exact hu_eq.symm
      | inr x =>
        rw [hsub] at ih; simp only [lNodeExpandChild]; rw [lNodeExpandInv]; dsimp only
        have hj : childIdx (mem_leafLabels_node_of_mem j x.2.1) hnd = j :=
          (childIdx_unique _ hnd x.2.1).symm
        have hcast : ∀ (k₁ k₂ : Fin cs.length) (hk : k₁ = k₂)
            (z₁ : LNode (cs.map (fun c ↦ LabeledTree.expandLeaves (graftBlocks P) c))[k₁.1])
            (z₂ : LNode (cs.map (fun c ↦ LabeledTree.expandLeaves (graftBlocks P) c))[k₂.1]),
            HEq z₁ z₂ →
            LNode.child (cs.map (fun c ↦ LabeledTree.expandLeaves (graftBlocks P) c))
              ⟨k₁.1, by simp [k₁.2]⟩ z₁ =
            LNode.child (cs.map (fun c ↦ LabeledTree.expandLeaves (graftBlocks P) c))
              ⟨k₂.1, by simp [k₂.2]⟩ z₂ := by
          intro k₁ k₂ hk _ _ hz; subst hk; cases hz; rfl
        have hinr_heq : ∀ (k k' : Fin cs.length) (_hk : k = k')
            (hx : x.1 ∈ cs[k.1].leafLabels)
            (z : LNode (cs.map (fun c ↦ LabeledTree.expandLeaves (graftBlocks P) c))[k'.1])
            (hx' : x.1 ∈ cs[k'.1].leafLabels),
            lNodeExpandInv P (hnd_c _ (List.getElem_mem k'.2)) (.inr ⟨x.1, hx', x.2.2⟩) =
              lNodeCongr (List.getElem_map (f := LabeledTree.expandLeaves (graftBlocks P))
                (l := cs) (i := k'.1) (h := by simp [k'.2])) z →
            lNodeCongr (List.getElem_map (f := LabeledTree.expandLeaves (graftBlocks P))
                (l := cs) (i := k.1) (h := by simp [k.2])).symm
              (lNodeExpandInv P (hnd_c _ (List.getElem_mem k.2)) (.inr ⟨x.1, hx, x.2.2⟩)) ≍
              z := by
          rintro k k' rfl hx z hx' hz
          have : (⟨x.1, hx, x.2.2⟩ : ActiveLeaf cs[k.1] P) = ⟨x.1, hx', x.2.2⟩ := Subtype.ext rfl
          rw [this, hz, lNodeCongr_trans, lNodeCongr_rfl]
        rw [hu_eq]
        exact congrArg (lNodeCongr hfg.symm)
          (hcast _ j hj _ w'
            (hinr_heq _ j hj (mem_childIdx (mem_leafLabels_node_of_mem j x.2.1) hnd) w' x.2.1 ih))
termination_by s => labeledTreeDepth s
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem (by simpa using j'.2))

private lemma lNodeExpandFun_inv {α : Type*} [LinearOrder α] (P : Finset (Finset α)) :
    ∀ {s : LabeledTree α} (hnd : s.leafLabels.Nodup) (y : LNode s ⊕ ActiveLeaf s P),
      lNodeExpandFun P (lNodeExpandInv P hnd y) = y
  | .leaf a, _, .inl v => nomatch v
  | .leaf a, _, .inr x => by
    have ha : x.1 = a := by simpa [LabeledTree.leafLabels_leaf] using x.2.1
    have hex : ∃ B ∈ P, a ∈ B := ha ▸ x.2.2
    rw [lNodeExpandInv, lNodeExpandFun]; split_ifs
    exact congrArg Sum.inr (Subtype.ext ha.symm)
  | .node cs, _, .inl (.root _) => by
    rw [lNodeExpandInv]
    rw [lNodeExpandFun, lNodeCongr_trans, lNodeCongr_rfl]
    simp only [lNodeNodeEquiv, Equiv.coe_fn_mk]
  | .node cs, hnd, .inl (.child _ j w) => by
    have hnd_c := (LabeledTree.nodup_leafLabels_node.mp hnd).1
    rw [lNodeExpandInv]; dsimp only
    rw [lNodeExpandFun, lNodeCongr_trans, lNodeCongr_rfl]
    simp only [lNodeNodeEquiv, Equiv.coe_fn_mk]
    rw [lNodeCongr_trans, lNodeCongr_rfl,
      lNodeExpandFun_inv P (hnd_c _ (List.getElem_mem j.2)) (.inl w)]
    rfl
  | .node cs, hnd, .inr x => by
    have hnd_c := (LabeledTree.nodup_leafLabels_node.mp hnd).1
    rw [lNodeExpandInv]; dsimp only
    rw [lNodeExpandFun, lNodeCongr_trans, lNodeCongr_rfl]
    simp only [lNodeNodeEquiv, Equiv.coe_fn_mk]
    rw [lNodeCongr_trans, lNodeCongr_rfl,
      lNodeExpandFun_inv P (hnd_c _ (List.getElem_mem _)) (.inr _)]
    rfl
termination_by s => labeledTreeDepth s
decreasing_by
  · exact labeledTreeDepth_mem_lt (List.getElem_mem j.2)
  · exact labeledTreeDepth_mem_lt (List.getElem_mem (childIdx x.2.1 hnd).2)

private noncomputable def lNodeExpandEquiv {α : Type*} [LinearOrder α] (P : Finset (Finset α))
    {s : LabeledTree α} (hnd : s.leafLabels.Nodup) :
    LNode (s.expandLeaves (graftBlocks P)) ≃ LNode s ⊕ ActiveLeaf s P where
  toFun := lNodeExpandFun P
  invFun := lNodeExpandInv P hnd
  left_inv := lNodeExpandInv_fun P hnd
  right_inv := lNodeExpandFun_inv P hnd

private lemma lSubtreeAt_lNodeExpandInv_inl {α : Type*} [LinearOrder α]
    (P : Finset (Finset α)) :
    ∀ {s : LabeledTree α} (hnd : s.leafLabels.Nodup) (v : LNode s),
      lSubtreeAt (lNodeExpandInv P hnd (.inl v)) = (lSubtreeAt v).expandLeaves (graftBlocks P)
  | .leaf _, _, v => nomatch v
  | .node cs, _, .root _ => by
    rw [lNodeExpandInv]
    rw [lSubtreeAt_lNodeCongr, lSubtreeAt, lSubtreeAt, LabeledTree.expandLeaves_node]
  | .node cs, hnd, .child _ j w => by
    rw [lNodeExpandInv]; dsimp only
    rw [lSubtreeAt_lNodeCongr, lSubtreeAt, lSubtreeAt_lNodeCongr, lSubtreeAt]
    exact lSubtreeAt_lNodeExpandInv_inl P _ w

private lemma lSubtreeAt_lNodeExpandInv_inr {α : Type*} [LinearOrder α]
    (P : Finset (Finset α)) :
    ∀ {s : LabeledTree α} (hnd : s.leafLabels.Nodup) (x : ActiveLeaf s P),
      lSubtreeAt (lNodeExpandInv P hnd (.inr x)) = graftBlocks P x.1
  | .leaf a, _, x => by
    have ha : x.1 = a := by simpa [LabeledTree.leafLabels_leaf] using x.2.1
    rw [lNodeExpandInv, lSubtreeAt_lNodeCongr, lSubtreeAt, ha]
    dsimp [graftBlocks]; split_ifs with hex
    · rfl
    · exact absurd (ha ▸ x.2.2) hex
  | .node cs, hnd, x => by
    rw [lNodeExpandInv]; dsimp only
    rw [lSubtreeAt_lNodeCongr, lSubtreeAt, lSubtreeAt_lNodeCongr]
    exact lSubtreeAt_lNodeExpandInv_inr P _ _
termination_by s => labeledTreeDepth s
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem (childIdx x.2.1 hnd).2)

private def GraftedAncestor {α : Type*} (P : Finset (Finset α)) (s : LabeledTree α) :
    LNode s ⊕ ActiveLeaf s P → LNode s ⊕ ActiveLeaf s P → Prop
  | .inl u, .inl v => LAncestor u v
  | .inr a, .inl v => a.1 ∈ (lSubtreeAt v).leafLabels
  | .inl _, .inr _ => False
  | .inr a, .inr b => a = b

private lemma disjoint_children_mem {α : Type*} {cs : List (LabeledTree α)}
    (hnd : (LabeledTree.node cs).leafLabels.Nodup) {k₁ k₂ : Fin cs.length} (hne : k₁ ≠ k₂)
    {a : α} (ha₁ : a ∈ cs[k₁.1].leafLabels) (ha₂ : a ∈ cs[k₂.1].leafLabels) : False := by
  classical
  have hpw := List.pairwise_iff_getElem.mp (LabeledTree.nodup_leafLabels_node.mp hnd).2
  have hdisj : Disjoint cs[k₁.1].leafLabels.toFinset cs[k₂.1].leafLabels.toFinset := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpw k₁.1 k₂.1 k₁.2 k₂.2 hlt
    · exact (hpw k₂.1 k₁.1 k₂.2 k₁.2 hgt).symm
  exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha₁) (List.mem_toFinset.mpr ha₂)

private lemma graftedAncestor_root_expandChild {α : Type*} (P : Finset (Finset α))
    (cs : List (LabeledTree α)) (k : Fin cs.length)
    (y : LNode cs[k.1] ⊕ ActiveLeaf cs[k.1] P) :
    ¬ GraftedAncestor P (.node cs) (.inl (.root cs)) (lNodeExpandChild P cs k y) := by
  cases y with | inl _ => exact fun h ↦ (by cases h) | inr _ => exact id

private lemma graftedAncestor_expandChild_root {α : Type*} (P : Finset (Finset α))
    (cs : List (LabeledTree α)) (k : Fin cs.length)
    (y : LNode cs[k.1] ⊕ ActiveLeaf cs[k.1] P) :
    GraftedAncestor P (.node cs) (lNodeExpandChild P cs k y) (.inl (.root cs)) := by
  cases y with | inl _ => exact .toRoot _ _ | inr x => exact mem_leafLabels_node_of_mem k x.2.1

private lemma graftedAncestor_expandChild_eq {α : Type*} (P : Finset (Finset α))
    (cs : List (LabeledTree α)) (k : Fin cs.length)
    (y₁ y₂ : LNode cs[k.1] ⊕ ActiveLeaf cs[k.1] P) :
    GraftedAncestor P (.node cs) (lNodeExpandChild P cs k y₁) (lNodeExpandChild P cs k y₂) ↔
      GraftedAncestor P cs[k.1] y₁ y₂ := by
  cases y₁ with
  | inl u₁ => cases y₂ with
    | inl u₂ =>
      simp only [lNodeExpandChild, GraftedAncestor, lAncestor_child_iff]
      exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨trivial, hu⟩⟩
    | inr x₂ => simp [lNodeExpandChild, GraftedAncestor]
  | inr x₁ => cases y₂ with
    | inl v₂ => simp [lNodeExpandChild, GraftedAncestor, lSubtreeAt]
    | inr x₂ =>
      simp only [lNodeExpandChild, GraftedAncestor, Subtype.ext_iff]

private lemma graftedAncestor_expandChild_ne {α : Type*}
    (P : Finset (Finset α)) {cs : List (LabeledTree α)}
    (hnd : (LabeledTree.node cs).leafLabels.Nodup) {k₁ k₂ : Fin cs.length} (hne : k₁ ≠ k₂)
    (y₁ : LNode cs[k₁.1] ⊕ ActiveLeaf cs[k₁.1] P)
    (y₂ : LNode cs[k₂.1] ⊕ ActiveLeaf cs[k₂.1] P) :
    ¬ GraftedAncestor P (.node cs) (lNodeExpandChild P cs k₁ y₁) (lNodeExpandChild P cs k₂ y₂) := by
  cases y₁ with
  | inl u₁ => cases y₂ with
    | inl u₂ =>
      simp only [lNodeExpandChild, GraftedAncestor, lAncestor_child_iff]
      exact fun ⟨h, _⟩ ↦ hne h
    | inr x₂ => exact id
  | inr x₁ => cases y₂ with
    | inl v₂ =>
      simp only [lNodeExpandChild, GraftedAncestor, lSubtreeAt]
      exact fun ha ↦ disjoint_children_mem hnd hne x₁.2.1 (lSubtreeAt_leafLabels_subset v₂ ha)
    | inr x₂ =>
      simp only [lNodeExpandChild, GraftedAncestor]
      exact fun h ↦ disjoint_children_mem hnd hne x₁.2.1 ((congrArg Subtype.val h) ▸ x₂.2.1)

private lemma lAncestor_lNodeExpandFun {α : Type*} [LinearOrder α] (P : Finset (Finset α)) :
    ∀ {s : LabeledTree α}, s.leafLabels.Nodup →
      ∀ (u v : LNode (s.expandLeaves (graftBlocks P))),
      LAncestor u v ↔ GraftedAncestor P s (lNodeExpandFun P u) (lNodeExpandFun P v)
  | .leaf a, _, u, v => by
    have heq : u = v := (lNodeCongr (LabeledTree.expandLeaves_leaf (graftBlocks P) a)).injective
      (@Subsingleton.elim _ (lNode_graftBlocks_subsingleton P a) _ _)
    subst heq; rw [lNodeExpandFun]; split_ifs
    · exact ⟨fun _ ↦ rfl, fun _ ↦ lAncestor_refl u⟩
    · have hgb : (LabeledTree.leaf a).expandLeaves (graftBlocks P) = .leaf a := by
        rw [LabeledTree.expandLeaves_leaf, graftBlocks_of_notMem (by push Not at *; assumption)]
      exact False.elim (nomatch lNodeCongr hgb u)
  | .node cs, hnd, u, v => by
    have hnd_c := (LabeledTree.nodup_leafLabels_node.mp hnd).1
    have hfg := LabeledTree.expandLeaves_node (graftBlocks P) cs
    rw [← lAncestor_lNodeCongr hfg u v, lNodeExpandFun, lNodeExpandFun]
    cases hu : lNodeCongr hfg u with
    | root => cases hv : lNodeCongr hfg v with
      | root =>
        simp only [lNodeNodeEquiv, Equiv.coe_fn_mk, GraftedAncestor]
        exact ⟨fun _ ↦ lAncestor_refl _, fun _ ↦ lAncestor_refl _⟩
      | child _ j₂ w₂ =>
        simp only [lNodeNodeEquiv, Equiv.coe_fn_mk]
        exact ⟨fun h ↦ (by cases h),
          fun h ↦ False.elim (graftedAncestor_root_expandChild P cs _ _ h)⟩
    | child _ j₁ w₁ => cases hv : lNodeCongr hfg v with
      | root =>
        simp only [lNodeNodeEquiv, Equiv.coe_fn_mk]
        exact ⟨fun _ ↦ graftedAncestor_expandChild_root P cs _ _, fun _ ↦ .toRoot _ _⟩
      | child _ j₂ w₂ =>
        simp only [lNodeNodeEquiv, Equiv.coe_fn_mk]
        let k₁ : Fin cs.length := ⟨j₁.1, by simpa using j₁.2⟩
        let k₂ : Fin cs.length := ⟨j₂.1, by simpa using j₂.2⟩
        rw [lAncestor_child_iff]
        by_cases hk : k₁ = k₂
        · have hjk : j₁ = j₂ := Fin.ext (@congrArg _ _ k₁ k₂ Fin.val hk)
          subst hjk
          have hiff : (∃ h : j₁ = j₁, LAncestor (lNodeCongr
                (congrArg (fun j : Fin _ ↦ _) h) w₁) w₂) ↔ LAncestor w₁ w₂ :=
            ⟨fun ⟨_, hw⟩ ↦ by rwa [lNodeCongr_rfl] at hw, fun hw ↦ ⟨rfl, by rwa [lNodeCongr_rfl]⟩⟩
          rw [hiff]
          have ih := lAncestor_lNodeExpandFun P (hnd_c _ (List.getElem_mem k₁.2))
            (lNodeCongr (List.getElem_map _) w₁) (lNodeCongr (List.getElem_map _) w₂)
          rw [lAncestor_lNodeCongr] at ih
          exact ih.trans (graftedAncestor_expandChild_eq P cs k₁ _ _).symm
        · exact ⟨fun ⟨hjk, _⟩ ↦
              False.elim (hk (Fin.ext (@congrArg _ _ j₁ j₂ Fin.val hjk))),
            fun h ↦ False.elim (graftedAncestor_expandChild_ne P hnd hk _ _ h)⟩
termination_by s => labeledTreeDepth s
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem k₁.2)

/-- The collection of minimal leaf-block sets realized at time `0` in a history `h`. -/
noncomputable def firstEventBlocks {α : Type*} [DecidableEq α] {t : LabeledTree α}
    (h : LHistoryTotal t) : Finset (Finset α) :=
  (Finset.univ.filter fun u : LNode t ↦ (h.2.toFun u).1 = 0).image
    fun u ↦ (lSubtreeAt u).leafLabels.toFinset

/-- Membership characterization for `firstEventBlocks h`. -/
theorem mem_firstEventBlocks_iff {α : Type*} [DecidableEq α]
    {t : LabeledTree α} {h : LHistoryTotal t} {B : Finset α} :
    B ∈ firstEventBlocks h ↔
      ∃ u : LNode t, (h.2.toFun u).1 = 0 ∧ (lSubtreeAt u).leafLabels.toFinset = B := by
  simp [firstEventBlocks]

/-- Congruence equivalence on `LHistoryTotal` induced by tree equality. -/
noncomputable def lHistoryTotalCongr {α : Type*} {t₁ t₂ : LabeledTree α} (h : t₁ = t₂) :
    LHistoryTotal t₁ ≃ LHistoryTotal t₂ := by subst h; exact Equiv.refl _

/-- `lHistoryTotalCongr` for a reflexivity proof is the identity. -/
@[simp]
theorem lHistoryTotalCongr_rfl {α : Type*} {t : LabeledTree α} (h : t = t) (x : LHistoryTotal t) :
    lHistoryTotalCongr h x = x := by cases h; simp [lHistoryTotalCongr]

/-- Transitivity of `lHistoryTotalCongr`. -/
theorem lHistoryTotalCongr_trans {α : Type*} {t₁ t₂ t₃ : LabeledTree α}
    (h₁ : t₁ = t₂) (h₂ : t₂ = t₃) (x : LHistoryTotal t₁) :
    lHistoryTotalCongr h₂ (lHistoryTotalCongr h₁ x) = lHistoryTotalCongr (h₁.trans h₂) x := by
  subst h₁ h₂; rfl

/-- Symmetry of `lHistoryTotalCongr`. -/
@[simp]
theorem lHistoryTotalCongr_symm_apply {α : Type*} {t₁ t₂ : LabeledTree α}
    (h : t₁ = t₂) (x : LHistoryTotal t₂) :
    (lHistoryTotalCongr h).symm x = lHistoryTotalCongr h.symm x := by subst h; rfl

/-- Event count preservation under `lHistoryTotalCongr`. -/
theorem lHistoryTotalCongr_fst {α : Type*} {t₁ t₂ : LabeledTree α} (h : t₁ = t₂)
    (x : LHistoryTotal t₁) : (lHistoryTotalCongr h x).1.1 = x.1.1 := by subst h; rfl

/-- Evaluation of `(lHistoryTotalCongr h x).2.toFun u` in natural-number rank. -/
theorem lHistoryTotalCongr_toFun_val {α : Type*} {t₁ t₂ : LabeledTree α} (h : t₁ = t₂)
    (x : LHistoryTotal t₁) (u : LNode t₂) :
    ((lHistoryTotalCongr h x).2.toFun u).1 = (x.2.toFun (lNodeCongr h.symm u)).1 := by
  subst h; simp [lHistoryTotalCongr, lNodeCongr_rfl]

/-- Congruence preservation of `firstEventBlocks` under `lHistoryTotalCongr`. -/
theorem firstEventBlocks_lHistoryTotalCongr {α : Type*} [DecidableEq α]
    {t₁ t₂ : LabeledTree α} (ht : t₁ = t₂) (h : LHistoryTotal t₁) :
    firstEventBlocks (lHistoryTotalCongr ht h) = firstEventBlocks h := by subst ht; rfl

/-- Heterogeneous equality criterion for `LHistory` with equal event counts and equal point
ranks. -/
theorem lHistory_heq_of_eq {α : Type*} {t : LabeledTree α} {z₁ z₂ : ℕ} (hz : z₁ = z₂)
    {f₁ : LHistory t z₁} {f₂ : LHistory t z₂}
    (h : ∀ u, (f₁.toFun u).1 = (f₂.toFun u).1) : HEq f₁ f₂ := by
  subst hz; exact heq_of_eq (LHistory.ext (funext fun u ↦ Fin.ext (h u)))

/-- Canonical, bounded-branching, and permutation specification for
`s.expandLeaves (graftBlocks P)` when `s.leafLabels.toFinset = survivors P`. -/
theorem expandLeaves_graftBlocks_spec {r n : ℕ} {P : Finset (Finset (Fin n))}
    (hP_card : ∀ B ∈ P, 2 ≤ B.card ∧ B.card ≤ r)
    (hP_disj : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂)
    {s : LabeledTree (Fin n)} (hs_can : s.IsCanon) (hs_nd : s.leafLabels.Nodup)
    (hs_bb : IsBoundedBranching r s) (hs_set : s.leafLabels.toFinset = survivors P) :
    (s.expandLeaves (graftBlocks P)).IsCanon ∧
      IsBoundedBranching r (s.expandLeaves (graftBlocks P)) ∧
      (s.expandLeaves (graftBlocks P)).leafLabels.Perm (List.finRange n) := by
  have hg : ∀ a ∈ s.leafLabels, (graftBlocks P a).IsCanon ∧
      IsBoundedBranching r (graftBlocks P a) ∧ (graftBlocks P a).minLeafOpt = some a ∧
      (graftBlocks P a).leafLabels.Nodup ∧
      (∀ b, b ∈ (graftBlocks P a).leafLabels ↔
        (∃ B ∈ P, a ∈ B ∧ b ∈ B) ∨ (∀ B ∈ P, a ∉ B) ∧ b = a) := fun a ha ↦
    graftBlocks_spec hP_card hP_disj fun B hB haB ↦
      mem_survivors_iff.mp (hs_set ▸ List.mem_toFinset.mpr ha) B hB haB
  refine ⟨LabeledTree.isCanon_expandLeaves hs_can fun a ha ↦ ⟨(hg a ha).1, (hg a ha).2.2.1⟩,
    isBoundedBranching_expandLeaves hs_bb fun a ha ↦ (hg a ha).2.1, ?_⟩
  rw [LabeledTree.leafLabels_expandLeaves]
  have hnodup : ((s.leafLabels.map fun a ↦ (graftBlocks P a).leafLabels).flatten).Nodup := by
    rw [List.nodup_flatten]; refine ⟨fun l hl ↦ ?_, List.pairwise_map.mpr ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl; exact (hg a ha).2.2.2.1
    · refine (List.nodup_iff_pairwise_ne.mp hs_nd).imp_of_mem fun {a₁ a₂} ha₁ ha₂ hne b hb₁ hb₂ ↦ ?_
      have hs₁ := mem_survivors_iff.mp (hs_set ▸ List.mem_toFinset.mpr ha₁)
      have hs₂ := mem_survivors_iff.mp (hs_set ▸ List.mem_toFinset.mpr ha₂)
      rcases ((hg a₁ ha₁).2.2.2.2 b).mp hb₁ with ⟨B₁, hB₁, ha₁B, hbB₁⟩ | ⟨hno₁, rfl⟩
      · rcases ((hg a₂ ha₂).2.2.2.2 b).mp hb₂ with ⟨B₂, hB₂, ha₂B, hbB₂⟩ | ⟨hno₂, rfl⟩
        · have hBeq : B₁ = B₂ := by
            by_contra hBne
            exact Finset.disjoint_left.mp (hP_disj B₁ hB₁ B₂ hB₂ hBne) hbB₁ hbB₂
          subst hBeq; exact hne (le_antisymm (hs₁ B₁ hB₁ ha₁B a₂ ha₂B) (hs₂ B₁ hB₁ ha₂B a₁ ha₁B))
        · exact hno₂ B₁ hB₁ hbB₁
      · rcases ((hg a₂ ha₂).2.2.2.2 b).mp hb₂ with ⟨B₂, hB₂, _, hbB₂⟩ | ⟨_, h2⟩
        · exact hno₁ B₂ hB₂ hbB₂
        · exact hne h2
  refine (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange n)).mpr fun b ↦ ?_
  simp only [List.mem_finRange, iff_true, List.mem_flatten, List.mem_map]
  by_cases hex : ∃ B ∈ P, b ∈ B
  · obtain ⟨B, hB, hbB⟩ := hex; have hBne : B.Nonempty := ⟨b, hbB⟩
    have ha_s : B.min' hBne ∈ s.leafLabels :=
      List.mem_toFinset.mp (hs_set.symm ▸ block_min'_mem_survivors hP_disj hB hBne)
    exact ⟨_, ⟨B.min' hBne, ha_s, rfl⟩,
      ((hg _ ha_s).2.2.2.2 b).mpr (Or.inl ⟨B, hB, Finset.min'_mem _ hBne, hbB⟩)⟩
  · push Not at hex
    have hb_s : b ∈ s.leafLabels := List.mem_toFinset.mp
      (hs_set.symm ▸ mem_survivors_iff.mpr fun B hB hbB ↦ False.elim (hex B hB hbB))
    exact ⟨_, ⟨b, hb_s, rfl⟩, ((hg b hb_s).2.2.2.2 b).mpr (Or.inr ⟨hex, rfl⟩)⟩

/-- Exact equivalence peeling off the simultaneous first event `P` from `LHistoryTotal` on an
expanded tree `s.expandLeaves (graftBlocks P)`. -/
noncomputable def lHistoryTotalExpandEquiv {r n : ℕ} {P : Finset (Finset (Fin n))}
    (hP_ne : P.Nonempty) (hP_card : ∀ B ∈ P, 2 ≤ B.card ∧ B.card ≤ r)
    (hP_disj : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂)
    {s : LabeledTree (Fin n)} (hs_can : s.IsCanon) (hs_nd : s.leafLabels.Nodup)
    (hs_bb : IsBoundedBranching r s) (hs_set : s.leafLabels.toFinset = survivors P) :
    {h : LHistoryTotal (s.expandLeaves (graftBlocks P)) // firstEventBlocks h = P} ≃
      LHistoryTotal s := by
  let t := s.expandLeaves (graftBlocks P)
  let e := lNodeExpandEquiv P hs_nd
  have hspec := expandLeaves_graftBlocks_spec hP_card hP_disj hs_can hs_nd hs_bb hs_set
  have ht_can : t.IsCanon := hspec.1
  have ht_nd : t.leafLabels.Nodup := hspec.2.2.symm.nodup (List.nodup_finRange n)
  have hact_ne : Nonempty (ActiveLeaf s P) := by
    obtain ⟨B, hB⟩ := hP_ne
    have hBne : B.Nonempty := Finset.card_pos.mp (by have := (hP_card B hB).1; omega)
    exact ⟨⟨B.min' hBne, List.mem_toFinset.mp
      (hs_set.symm ▸ block_min'_mem_survivors hP_disj hB hBne), B, hB, Finset.min'_mem _ hBne⟩⟩
  have hcard_t :
      Fintype.card (LNode t) = Fintype.card (LNode s) + Fintype.card (ActiveLeaf s P) := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  have hcard_act : 1 ≤ Fintype.card (ActiveLeaf s P) := Fintype.card_pos
  have hinr_set : ∀ x : ActiveLeaf s P, ∃ B ∈ P,
      (lSubtreeAt (e.symm (.inr x))).leafLabels.toFinset = B := fun x ↦ by
    obtain ⟨B, hB, hxB⟩ := x.2.2; refine ⟨B, hB, ?_⟩
    change (lSubtreeAt (lNodeExpandInv P hs_nd (.inr x))).leafLabels.toFinset = B
    rw [lSubtreeAt_lNodeExpandInv_inr P hs_nd x, graftBlocks_of_mem hP_disj hB hxB,
      leafLabels_map_leaf, Finset.sort_toFinset]
  have hinl_not : ∀ v : LNode s,
      (lSubtreeAt (e.symm (.inl v))).leafLabels.toFinset ∉ P := fun v ↦ by
    change (lSubtreeAt (lNodeExpandInv P hs_nd (.inl v))).leafLabels.toFinset ∉ P
    rw [lSubtreeAt_lNodeExpandInv_inl P hs_nd v]
    obtain ⟨cs, hcs⟩ := lSubtreeAt_isNode v; rw [hcs]
    exact expandLeaves_node_notMem_blocks hP_disj (hcs ▸ lSubtreeAt_isCanon v hs_can)
      (hcs ▸ lSubtreeAt_nodup v hs_nd) fun a ha ↦
        hs_set ▸ List.mem_toFinset.mpr (lSubtreeAt_leafLabels_subset v (hcs ▸ ha))
  have hB_hit : ∀ B ∈ P, ∃ x : ActiveLeaf s P,
      (lSubtreeAt (e.symm (.inr x))).leafLabels.toFinset = B := fun B hB ↦ by
    have hBne : B.Nonempty := Finset.card_pos.mp (by have := (hP_card B hB).1; omega)
    let x : ActiveLeaf s P := ⟨B.min' hBne, List.mem_toFinset.mp
      (hs_set.symm ▸ block_min'_mem_survivors hP_disj hB hBne), B, hB, Finset.min'_mem _ hBne⟩
    refine ⟨x, ?_⟩
    change (lSubtreeAt (lNodeExpandInv P hs_nd (.inr x))).leafLabels.toFinset = B
    rw [lSubtreeAt_lNodeExpandInv_inr P hs_nd x,
      graftBlocks_of_mem hP_disj hB (Finset.min'_mem _ hBne), leafLabels_map_leaf,
      Finset.sort_toFinset]
  have hzero_iff : ∀ h : LHistoryTotal t, firstEventBlocks h = P →
      (∀ x : ActiveLeaf s P, (h.2.toFun (e.symm (.inr x))).1 = 0) ∧
      (∀ v : LNode s, 0 < (h.2.toFun (e.symm (.inl v))).1) := fun h hP ↦ ⟨fun x ↦ by
    obtain ⟨B, hB, hBx⟩ := hinr_set x
    have hB' : B ∈ firstEventBlocks h := hP ▸ hB
    simp only [firstEventBlocks, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hB'
    obtain ⟨u₀, hu₀, hBu₀⟩ := hB'
    exact lSubtreeAt_leafLabels_inj ht_can ht_nd (hBx.trans hBu₀.symm) ▸ hu₀,
    fun v ↦ by
      by_contra h0; have h0' : (h.2.toFun (e.symm (.inl v))).1 = 0 := by omega
      have hmem' : (lSubtreeAt (e.symm (.inl v))).leafLabels.toFinset ∈ firstEventBlocks h :=
        mem_firstEventBlocks_iff.mpr ⟨e.symm (.inl v), h0', rfl⟩
      rw [hP] at hmem'; exact hinl_not v hmem'⟩
  exact
    { toFun := fun ⟨h, hP⟩ ↦
        have hz := hzero_iff h hP
        let x₀ := Classical.arbitrary (ActiveLeaf s P)
        have h0_eq : (h.2.toFun (e.symm (.inr x₀))).1 = 0 := hz.1 x₀
        have hz_pos : 0 < h.1.1 := lt_of_le_of_lt (Nat.zero_le _)
          (h0_eq ▸ (h.2.toFun (e.symm (.inr x₀))).2)
        let f' : LNode s → Fin (h.1.1 - 1) := fun v ↦ ⟨(h.2.toFun (e.symm (.inl v))).1 - 1,
          by have := (h.2.toFun (e.symm (.inl v))).2; have := hz.2 v; omega⟩
        have hf'_surj : Function.Surjective f' := fun k ↦ by
          have hk := k.2; obtain ⟨u, hu⟩ := h.2.surjective ⟨k.1 + 1, by omega⟩
          have hval : (h.2.toFun u).1 = k.1 + 1 := congrArg Fin.val hu
          cases he : e u with
          | inr x =>
            have hu' : u = e.symm (.inr x) := (e.symm_apply_apply u).symm.trans (congrArg _ he)
            have h0 := hz.1 x; rw [← hu'] at h0; omega
          | inl v =>
            have hu' : u = e.symm (.inl v) := (e.symm_apply_apply u).symm.trans (congrArg _ he)
            have hpos := hz.2 v; rw [← hu'] at hpos
            exact ⟨v, Fin.ext (by dsimp [f']; rw [← hu']; omega)⟩
        have hf'_mono : ∀ v₁ v₂, LAncestor v₁ v₂ → v₁ ≠ v₂ → f' v₁ < f' v₂ := fun v₁ v₂ hv hne ↦ by
          have hanc : LAncestor (e.symm (.inl v₁)) (e.symm (.inl v₂)) :=
            (lAncestor_lNodeExpandFun P hs_nd _ _).mpr (by
              change GraftedAncestor P s (e (e.symm (.inl v₁))) (e (e.symm (.inl v₂)))
              rw [e.apply_symm_apply, e.apply_symm_apply]; exact hv)
          have hlt := h.2.strictMono_ancestor _ _ hanc
            fun hq ↦ hne (Sum.inl.inj (e.symm.injective hq))
          have := hz.2 v₁; have := hz.2 v₂; simp only [f', Fin.lt_def] at hlt ⊢; omega
        ⟨⟨h.1.1 - 1, Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_surjective f' hf'_surj)⟩,
          ⟨f', hf'_surj, hf'_mono⟩⟩
      invFun := fun ⟨z', f'⟩ ↦
        have hz_lt : z'.1 + 1 < Fintype.card (LNode t) + 1 := by have := z'.2; omega
        let g : LNode s ⊕ ActiveLeaf s P → Fin (z'.1 + 1) := fun
          | .inl v => ⟨(f'.toFun v).1 + 1, Nat.succ_lt_succ (f'.toFun v).2⟩
          | .inr _ => ⟨0, Nat.succ_pos z'.1⟩
        let f : LHistory t (z'.1 + 1) :=
          ⟨g ∘ e, fun k ↦ by
            by_cases hk : k.1 = 0
            · obtain ⟨x⟩ := hact_ne; exact ⟨e.symm (.inr x), Fin.ext (by simp [g, hk])⟩
            · obtain ⟨v, hv⟩ := f'.surjective ⟨k.1 - 1, by have := k.2; omega⟩
              exact ⟨e.symm (.inl v), Fin.ext (by simp [g, hv]; omega)⟩,
          fun u₁ u₂ huv hne ↦ by
            have hgr := (lAncestor_lNodeExpandFun P hs_nd u₁ u₂).mp huv
            change GraftedAncestor P s (e u₁) (e u₂) at hgr
            cases hu₁ : e u₁ with
            | inl v₁ => cases hu₂ : e u₂ with
              | inl v₂ =>
                rw [hu₁, hu₂] at hgr
                have hlt := f'.strictMono_ancestor v₁ v₂ hgr
                  fun h ↦ hne (e.injective (by rw [hu₁, hu₂, h]))
                simp only [Function.comp_apply, hu₁, hu₂, g, Fin.lt_def] at hlt ⊢; omega
              | inr x₂ => rw [hu₁, hu₂] at hgr; exact False.elim hgr
            | inr x₁ => cases hu₂ : e u₂ with
              | inl v₂ => simp [g, hu₁, hu₂, Fin.lt_def]
              | inr x₂ =>
                rw [hu₁, hu₂] at hgr; change x₁ = x₂ at hgr
                exact False.elim (hne (e.injective (by rw [hu₁, hu₂, hgr])))⟩
        ⟨⟨⟨z'.1 + 1, hz_lt⟩, f⟩, by
          ext B; simp only [mem_firstEventBlocks_iff]; refine ⟨?_, fun hB ↦ ?_⟩
          · rintro ⟨u, hu0, rfl⟩
            cases hu : e u with
            | inl v => simp [f, g, hu] at hu0
            | inr x =>
              have hu' : u = e.symm (.inr x) := (e.symm_apply_apply u).symm.trans (congrArg _ hu)
              obtain ⟨B', hB', hBx⟩ := hinr_set x; rwa [hu', hBx]
          · obtain ⟨x, hBx⟩ := hB_hit B hB; exact ⟨e.symm (.inr x), by simp [f, g], hBx⟩⟩
      left_inv := fun ⟨⟨⟨z, hz_lt⟩, f⟩, hP⟩ ↦ by
        have hz := hzero_iff ⟨⟨z, hz_lt⟩, f⟩ hP
        let x₀ := Classical.arbitrary (ActiveLeaf s P)
        have hz_pos : 0 < z := lt_of_le_of_lt (Nat.zero_le _)
          (hz.1 x₀ ▸ (f.toFun (e.symm (.inr x₀))).2)
        have hzeq : z - 1 + 1 = z := Nat.sub_add_cancel hz_pos
        refine Subtype.ext (Sigma.ext (Fin.ext hzeq) (lHistory_heq_of_eq hzeq fun u ↦ ?_))
        dsimp only [Function.comp_apply]
        cases hu : e u with
        | inl v =>
          have hu' : u = e.symm (.inl v) := (e.symm_apply_apply u).symm.trans (congrArg _ hu)
          have hpos : 0 < (f.toFun u).1 := by
            have h1 := hz.2 v; rw [← hu'] at h1; exact h1
          dsimp; rw [← hu']; omega
        | inr x =>
          have hu' : u = e.symm (.inr x) := (e.symm_apply_apply u).symm.trans (congrArg _ hu)
          have h0 := hz.1 x; rw [← hu'] at h0; exact h0.symm
      right_inv := fun ⟨⟨z', hz'⟩, f'⟩ ↦ by
        have hzeq : z' + 1 - 1 = z' := Nat.add_sub_cancel z' 1
        refine Sigma.ext (Fin.ext hzeq) (lHistory_heq_of_eq hzeq fun v ↦ ?_)
        dsimp only [Function.comp_apply]; rw [e.apply_symm_apply]; simp }

end Papers.arxiv_2511_16799
