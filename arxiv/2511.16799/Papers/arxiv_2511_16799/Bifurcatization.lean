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

public import Mathlib.Logic.Relation
public import Papers.arxiv_2511_16799.PendantPruning

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card

/-!
# Bifurcatization Transformation (Definition 5), Poset Interface, and Figure 2

This module formalizes the bifurcatization transformation $\mathcal{B}_v(T)$ of Definition 5 and
Figure 2 of Dickey and
Rosenberg (`arXiv:2511.16799v1`), proves its internal-node ancestor-poset decomposition
(`StrictBifurcatizationPosetData`) used in Lemmas 6 and 12, and establishes termination of
sequential bifurcatization into a bifurcatable at-most-$r$-furcating tree
(`exists_bifurcatable_transGen`).

## Main declarations

- `numInternal_add_one_le_numLeaves`, `rootOfNonLeaf`, `isAncestor_rootOfNonLeaf`: structural leaf
  vs. internal-node bounds and root witnesses.
- `otherChildrenList`, `mergedChildVec`, `mergeTwoChildren`: child-merging surgery replacing two
  distinct non-leaf children `i₁ ≠ i₂` with `binaryNode (children i₁) (children i₂)`.
- `IsStrictBifurcatizationAt`, `IsBifurcatizationAt`, `IsStrictBifurcatizationStep`: Definition 5.
- `StrictBifurcatizationPosetData`, `strictBifurcatizationPosetData`: ancestor-poset decomposition
  identifying `InternalNode t'` with `Option (InternalNode t)`.
- `exists_strictBifurcatizationStep_of_not_isBifurcatable`, `exists_bifurcatable_transGen`:
  sequential bifurcatization termination.
- `fig2A`, `fig2B`, `fig2C`, `fig2_spec`: concrete Figure 2 two-step bifurcatization chain.

## Source correspondence

Corresponds to Definition 5 and Figure 2 of Emily H. Dickey and Noah A. Rosenberg,
*Labeled histories and maximally probable labeled topologies with multifurcation*
(`arXiv:2511.16799v1`, `mainForArxiv.tex`, lines 212–230, 323, 439). All results rely solely on
standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_16799

open TauCeti SimpleGraph PhylogeneticTree

/-! ### 1. Basic Bounds and Root Witnesses -/

/-- Every reduced planar tree has `t.numInternal + 1 ≤ t.numLeaves`. -/
theorem numInternal_add_one_le_numLeaves :
    ∀ t : ReducedPlanarTree, t.numInternal + 1 ≤ t.numLeaves
  | .leaf => by simp
  | .node k children => by
    have ih : ∀ i, (children i).numInternal + 1 ≤ (children i).numLeaves :=
      fun i ↦ numInternal_add_one_le_numLeaves (children i)
    have hsum : ∑ i : Fin (k + 2), ((children i).numInternal + 1) ≤
        ∑ i : Fin (k + 2), (children i).numLeaves :=
      Finset.sum_le_sum fun i _ ↦ ih i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hsum
    rw [ReducedPlanarTree.numInternal_node, ReducedPlanarTree.numLeaves_node]
    omega

/-- Any non-leaf reduced planar tree has a root internal node `rootOfNonLeaf t ht`. -/
def rootOfNonLeaf : (t : ReducedPlanarTree) → t ≠ .leaf → InternalNode t
  | .leaf, h => False.elim (h rfl)
  | .node _ _, _ => .inl ()

/-- Every internal node in `t` is descended from `rootOfNonLeaf t ht`. -/
theorem isAncestor_rootOfNonLeaf :
    ∀ (t : ReducedPlanarTree) (ht : t ≠ .leaf) (u : InternalNode t),
      IsAncestor u (rootOfNonLeaf t ht)
  | .leaf, h, _ => False.elim (h rfl)
  | .node _ _, _, u => by simp [rootOfNonLeaf]

/-! ### 2. Child-Merging Surgery and Definition 5 -/

/-- Remaining child indices of `Fin (k + 3)` after removing two distinct indices `i₁ ≠ i₂`. -/
def otherChildrenList {k : ℕ} (i₁ i₂ : Fin (k + 3)) : List (Fin (k + 3)) :=
  (List.finRange (k + 3)).filter (fun j ↦ decide (j ≠ i₁ ∧ j ≠ i₂))

theorem nodup_otherChildrenList {k : ℕ} (i₁ i₂ : Fin (k + 3)) :
    (otherChildrenList i₁ i₂).Nodup :=
  (List.nodup_finRange (k + 3)).filter _

theorem mem_otherChildrenList_iff {k : ℕ} {i₁ i₂ j : Fin (k + 3)} :
    j ∈ otherChildrenList i₁ i₂ ↔ j ≠ i₁ ∧ j ≠ i₂ := by
  simp [otherChildrenList]

theorem length_otherChildrenList {k : ℕ} {i₁ i₂ : Fin (k + 3)} (hne : i₁ ≠ i₂) :
    (otherChildrenList i₁ i₂).length = k + 1 := by
  rw [← List.toFinset_card_of_nodup (nodup_otherChildrenList i₁ i₂)]
  have hset : (otherChildrenList i₁ i₂).toFinset = (Finset.univ.erase i₁).erase i₂ := by
    ext j
    simp [mem_otherChildrenList_iff, and_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin]
  omega

/-- Child vector of `mergeTwoChildren`: index `0` is `.node 0 (Fin.cases (children i₁) ...)`
(equal to `binaryNode (children i₁) (children i₂)`), and indices `m + 1` enumerate the remaining
`k + 1` children. -/
def mergedChildVec {k : ℕ} (children : Fin (k + 3) → ReducedPlanarTree)
    (i₁ i₂ : Fin (k + 3)) (hne : i₁ ≠ i₂) : Fin (k + 2) → ReducedPlanarTree
  | ⟨0, _⟩ => .node 0 (Fin.cases (children i₁) (fun _ ↦ children i₂))
  | ⟨m + 1, hm⟩ =>
    children ((otherChildrenList i₁ i₂)[m]'(by
      rw [length_otherChildrenList hne]; exact Nat.lt_of_succ_lt_succ hm))

/-- Replaces two distinct children `i₁ ≠ i₂` of `.node (k + 1) children` with the single binary
child `binaryNode (children i₁) (children i₂)` followed by the remaining `k + 1` children. -/
def mergeTwoChildren {k : ℕ} (children : Fin (k + 3) → ReducedPlanarTree)
    (i₁ i₂ : Fin (k + 3)) (hne : i₁ ≠ i₂) : ReducedPlanarTree :=
  .node k (mergedChildVec children i₁ i₂ hne)

theorem mergedChildVec_zero {k : ℕ} (children : Fin (k + 3) → ReducedPlanarTree)
    (i₁ i₂ : Fin (k + 3)) (hne : i₁ ≠ i₂) :
    mergedChildVec children i₁ i₂ hne 0 = binaryNode (children i₁) (children i₂) :=
  (binaryNode_def (children i₁) (children i₂)).symm

private lemma sum_otherChildrenList {M : Type*} [AddCommMonoid M] {k : ℕ}
    {i₁ i₂ : Fin (k + 3)} (hne : i₁ ≠ i₂) (f : Fin (k + 3) → M) :
    f i₁ + f i₂ + (∑ m : Fin (k + 1),
        f ((otherChildrenList i₁ i₂)[m.1]'(by rw [length_otherChildrenList hne]; exact m.2))) =
      ∑ j : Fin (k + 3), f j := by
  have hemb : ∑ m : Fin (k + 1),
      f ((otherChildrenList i₁ i₂)[m.1]'(by rw [length_otherChildrenList hne]; exact m.2)) =
      ∑ j ∈ ((Finset.univ.erase i₁).erase i₂), f j := by
    let emb : Fin (k + 1) ↪ Fin (k + 3) :=
      ⟨fun m ↦ (otherChildrenList i₁ i₂)[m.1]'(by rw [length_otherChildrenList hne]; exact m.2),
        fun m₁ m₂ hm ↦ Fin.ext ((nodup_otherChildrenList i₁ i₂).getElem_inj_iff.mp hm)⟩
    have hmap : Finset.univ.map emb = (Finset.univ.erase i₁).erase i₂ := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨m, rfl⟩
        have hmem : emb m ∈ otherChildrenList i₁ i₂ := List.getElem_mem _
        have hne_both := (mem_otherChildrenList_iff (i₁ := i₁) (i₂ := i₂)).mp hmem
        exact ⟨hne_both.2, hne_both.1, trivial⟩
      · rintro ⟨hj₂, hj₁, -⟩
        have hmem : j ∈ otherChildrenList i₁ i₂ :=
          (mem_otherChildrenList_iff (i₁ := i₁) (i₂ := i₂)).mpr ⟨hj₁, hj₂⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
        exact ⟨⟨idx, by rw [length_otherChildrenList hne] at hidx; exact hidx⟩, hget⟩
    rw [← hmap, Finset.sum_map]
    rfl
  rw [hemb]
  have h1 := Finset.add_sum_erase (Finset.univ.erase i₁) f
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₁)
  rw [add_assoc, h1, h2]

/-- Non-trivial bifurcatization step at internal node `v` (Definition 5(ii)): `subtreeAt t v` has
at least `3` non-leaf children, and two distinct non-leaf children `i₁ ≠ i₂` of `v` are replaced
by `binaryNode (children i₁) (children i₂)`. -/
def IsStrictBifurcatizationAt :
    (t : ReducedPlanarTree) → InternalNode t → ReducedPlanarTree → Prop
  | .leaf, v, _ => v.elim
  | .node k children, .inl (), t' =>
    match k, children with
    | 0, _ => False
    | k + 1, children =>
      3 ≤ nonLeafChildCount children ∧
        ∃ (i₁ i₂ : Fin (k + 3)) (hne : i₁ ≠ i₂),
          children i₁ ≠ .leaf ∧ children i₂ ≠ .leaf ∧
          t' = mergeTwoChildren children i₁ i₂ hne
  | .node k children, .inr ⟨i, v⟩, t' =>
    ∃ c' : ReducedPlanarTree, IsStrictBifurcatizationAt (children i) v c' ∧
      t' = .node k (fun j ↦ if j = i then c' else children j)

/-- Definition 5: full bifurcatization $\mathcal{B}_v(T)$ of `t`
at internal node `v` (either `subtreeAt t v` has `≤ 2` non-leaf children and `t' = t`, or
`IsStrictBifurcatizationAt t v t'`). -/
def IsBifurcatizationAt (t : ReducedPlanarTree) (v : InternalNode t) (t' : ReducedPlanarTree) :
    Prop :=
  (∃ (k : ℕ) (children : Fin (k + 2) → ReducedPlanarTree),
    subtreeAt t v = .node k children ∧ nonLeafChildCount children ≤ 2 ∧ t' = t) ∨
  IsStrictBifurcatizationAt t v t'

/-- Single non-trivial bifurcatization step at some internal node `v` with `≥ 3` non-leaf
children. -/
def IsStrictBifurcatizationStep (t t' : ReducedPlanarTree) : Prop :=
  ∃ v : InternalNode t, IsStrictBifurcatizationAt t v t'

/-- A non-trivial bifurcatization step preserves `numLeaves`, increases `numInternal` by `1`, and
preserves `IsAtMostRFurcating r` (for `2 ≤ r`). -/
theorem strictBifurcatizationAt_stats {r : ℕ} (hr : 2 ≤ r) :
    ∀ {t : ReducedPlanarTree} (v : InternalNode t) {t' : ReducedPlanarTree},
      IsStrictBifurcatizationAt t v t' →
      t'.numLeaves = t.numLeaves ∧
      t'.numInternal = t.numInternal + 1 ∧
      (IsAtMostRFurcating r t → IsAtMostRFurcating r t')
  | .leaf, v, _, _ => v.elim
  | .node 0 _, .inl (), _, h => False.elim h
  | .node (k + 1) children, .inl (), _, ⟨_, i₁, i₂, hne, _, _, rfl⟩ => by
    refine ⟨?_, ?_, fun ht ↦ ?_⟩
    · rw [mergeTwoChildren, ReducedPlanarTree.numLeaves_node, Fin.sum_univ_succ,
        mergedChildVec_zero, numLeaves_binaryNode, ReducedPlanarTree.numLeaves_node]
      exact sum_otherChildrenList hne (fun j ↦ (children j).numLeaves)
    · rw [mergeTwoChildren, ReducedPlanarTree.numInternal_node, Fin.sum_univ_succ,
        mergedChildVec_zero, numInternal_binaryNode, ReducedPlanarTree.numInternal_node]
      have hsum : (children i₁).numInternal + (children i₂).numInternal +
          (∑ m : Fin (k + 1), (children ((otherChildrenList i₁ i₂)[m.1]'(by
            rw [length_otherChildrenList hne]; exact m.2))).numInternal) =
          ∑ i : Fin (k + 1 + 2), (children i).numInternal :=
        sum_otherChildrenList hne (fun j ↦ (children j).numInternal)
      have hrest : (∑ x : Fin (k + 1),
          (mergedChildVec children i₁ i₂ hne x.succ).numInternal) =
          ∑ m : Fin (k + 1),
            (children ((otherChildrenList i₁ i₂)[m.1]'(by
              rw [length_otherChildrenList hne]; exact m.2))).numInternal := rfl
      rw [hrest]
      omega
    · obtain ⟨hk_le, hc_r⟩ := (isAtMostRFurcating_node r (k + 1) children).mp ht
      rw [mergeTwoChildren, isAtMostRFurcating_node]
      refine ⟨by omega, Fin.cases ?_ ?_⟩
      · rw [mergedChildVec_zero, isAtMostRFurcating_binaryNode_iff hr]
        exact ⟨hc_r i₁, hc_r i₂⟩
      · intro m
        exact hc_r _
  | .node k children, .inr ⟨i, v⟩, _, h => by
    obtain ⟨c', hc', rfl⟩ := h
    obtain ⟨hl, hi, hr_imp⟩ := strictBifurcatizationAt_stats hr v hc'
    refine ⟨?_, ?_, fun ht ↦ ?_⟩
    · simp only [ReducedPlanarTree.numLeaves_node]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, hl]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hjne]
    · simp only [ReducedPlanarTree.numInternal_node]
      have hsum : (∑ j : Fin (k + 2), (if j = i then c' else children j).numInternal) =
          (∑ j : Fin (k + 2), (children j).numInternal) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, hi]
        have hrest : ∑ j ∈ Finset.univ.erase i, (if j = i then c' else children j).numInternal =
            ∑ j ∈ Finset.univ.erase i, (children j).numInternal :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [hjne]
        rw [hrest]
        omega
      omega
    · obtain ⟨hk_le, hc_r⟩ := (isAtMostRFurcating_node r k children).mp ht
      rw [isAtMostRFurcating_node]
      refine ⟨hk_le, fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simp [hr_imp (hc_r j)]
      · simp [hj, hc_r j]

/-! ### 3. Ancestor-Poset Decomposition of Non-Trivial Bifurcatization -/

/-- Internal-node ancestor-poset decomposition of a non-trivial bifurcatization step `t → t'`,
packaging the node `parent` where the split occurs, the newly created binary internal node
`equiv none`, and three distinct immediate internal children `child₁, child₂, child₃` of `parent`
in `t`. -/
structure StrictBifurcatizationPosetData (t t' : ReducedPlanarTree) : Type where
  /-- Bijection identifying `InternalNode t'` with `Option (InternalNode t)` (`none` = new node). -/
  equiv : Option (InternalNode t) ≃ InternalNode t'
  /-- The internal node of `t` at which the bifurcatization takes place. -/
  parent : InternalNode t
  /-- Root of the first merged non-leaf child subtree of `parent`. -/
  child₁ : InternalNode t
  /-- Root of the second merged non-leaf child subtree of `parent`. -/
  child₂ : InternalNode t
  /-- Root of a third non-leaf child subtree of `parent` not merged under `equiv none`. -/
  child₃ : InternalNode t
  /-- Ancestor relation between two original nodes is unchanged in `t'`. -/
  isAncestor_some_some : ∀ u w : InternalNode t,
    IsAncestor (equiv (some u)) (equiv (some w)) ↔ IsAncestor u w
  /-- Original ancestors of the new node `equiv none` are precisely `parent` and its ancestors. -/
  isAncestor_none_some : ∀ w : InternalNode t,
    IsAncestor (equiv none) (equiv (some w)) ↔ IsAncestor parent w
  /-- Original descendants of the new node `equiv none` are precisely those of `child₁` or
  `child₂`. -/
  isAncestor_some_none : ∀ u : InternalNode t,
    IsAncestor (equiv (some u)) (equiv none) ↔ IsAncestor u child₁ ∨ IsAncestor u child₂
  child₁_anc_parent : IsAncestor child₁ parent
  child₂_anc_parent : IsAncestor child₂ parent
  child₃_anc_parent : IsAncestor child₃ parent
  child₁_ne_parent : child₁ ≠ parent
  child₂_ne_parent : child₂ ≠ parent
  child₃_ne_parent : child₃ ≠ parent
  child₁_ne_child₃ : child₁ ≠ child₃
  child₂_ne_child₃ : child₂ ≠ child₃
  /-- `child₃` is an immediate internal child of `parent`: every proper ancestor of `child₃` in `t`
  is an ancestor of `parent`. -/
  parent_anc_of_child₃_strict_anc : ∀ w : InternalNode t,
    IsAncestor child₃ w → w ≠ child₃ → IsAncestor parent w
  not_isAncestor_child₃_child₁ : ¬ IsAncestor child₃ child₁
  not_isAncestor_child₃_child₂ : ¬ IsAncestor child₃ child₂
  not_isAncestor_child₁_child₃ : ¬ IsAncestor child₁ child₃
  not_isAncestor_child₂_child₃ : ¬ IsAncestor child₂ child₃

private noncomputable def castPosetData {t t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    (d : StrictBifurcatizationPosetData t t₁) : StrictBifurcatizationPosetData t t₂ := by
  subst h; exact d

private noncomputable def castNode {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂) :
    {e : InternalNode t₁ ≃ InternalNode t₂ //
      ∀ u v : InternalNode t₁, IsAncestor (e u) (e v) ↔ IsAncestor u v} := by
  subst h
  exact ⟨Equiv.refl _, fun _ _ ↦ Iff.rfl⟩

private lemma castNode_apply_heq {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    (u : InternalNode t₁) : (castNode h).1 u ≍ u := by
  subst h; rfl

private lemma castNode_rfl {t : ReducedPlanarTree} (h : t = t) (u : InternalNode t) :
    (castNode h).1 u = u :=
  eq_of_heq (castNode_apply_heq h u)

private lemma castNode_trans_rfl {t₁ t₂ : ReducedPlanarTree} (h₁ : t₁ = t₂) (h₂ : t₂ = t₁)
    (u : InternalNode t₁) : (castNode h₂).1 ((castNode h₁).1 u) = u := by
  subst h₁; rfl

private lemma castNode_symm_eq {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    {u : InternalNode t₁} {v : InternalNode t₂} (huv : (castNode h).1 u = v) :
    u = (castNode h.symm).1 v := by
  subst h; rw [← huv]; rfl

private def nodeRoot {k : ℕ} (c : Fin (k + 2) → ReducedPlanarTree) :
    InternalNode (.node k c) := .inl ()

private lemma nodeRoot_eq {k : ℕ} (c : Fin (k + 2) → ReducedPlanarTree) :
    nodeRoot c = (.inl () : InternalNode (.node k c)) := rfl

private def nodeChild {k : ℕ} (c : Fin (k + 2) → ReducedPlanarTree)
    (i : Fin (k + 2)) (u : InternalNode (c i)) : InternalNode (.node k c) :=
  .inr ⟨i, u⟩

private lemma nodeChild_eq {k : ℕ} (c : Fin (k + 2) → ReducedPlanarTree)
    (i : Fin (k + 2)) (u : InternalNode (c i)) :
    nodeChild c i u = (.inr ⟨i, u⟩ : InternalNode (.node k c)) := rfl

private lemma internalNode_eq_inl_or_inr {k : ℕ} {children : Fin (k + 2) → ReducedPlanarTree}
    (u : InternalNode (.node k children)) :
    u = .inl () ∨ ∃ p : Σ i : Fin (k + 2), InternalNode (children i), u = .inr p := by
  cases u with
  | inl u₀ => cases u₀; exact Or.inl rfl
  | inr p => exact Or.inr ⟨p, rfl⟩

private lemma isAncestor_of_inr_same {k : ℕ} {children : Fin (k + 2) → ReducedPlanarTree}
    {i : Fin (k + 2)} {u v : InternalNode (children i)}
    (h : IsAncestor (t := .node k children) (.inr ⟨i, u⟩) (.inr ⟨i, v⟩)) :
    IsAncestor u v := by
  obtain ⟨h0, ha⟩ := (isAncestor_inr_inr _ _).mp h
  have : h0 = rfl := Subsingleton.elim _ _
  subst this
  exact ha

private lemma dite_pos_eq {α : Sort*} {p : Prop} [Decidable p] {t : p → α} {e : ¬p → α}
    (hp : p) : (if h : p then t h else e h) = t hp := by
  split_ifs; rfl

private lemma dite_neg_eq {α : Sort*} {p : Prop} [Decidable p] {t : p → α} {e : ¬p → α}
    (hnp : ¬p) : (if h : p then t h else e h) = e hnp := by
  split_ifs; rfl

/-- Construction of `StrictBifurcatizationPosetData t t'` for any
`IsStrictBifurcatizationAt t v t'`. -/
noncomputable def strictBifurcatizationPosetData :
    ∀ {t : ReducedPlanarTree} (v : InternalNode t) {t' : ReducedPlanarTree},
      IsStrictBifurcatizationAt t v t' → StrictBifurcatizationPosetData t t'
  | .leaf, v, _, _ => v.elim
  | .node 0 _, .inl (), _, h => False.elim h
  | .node (k + 1) children, .inl (), t', h => by
    classical
    have h3 : 3 ≤ nonLeafChildCount children := h.1
    have hex : ∃ p : Fin (k + 3) × Fin (k + 3),
        ∃ (hne : p.1 ≠ p.2), children p.1 ≠ .leaf ∧ children p.2 ≠ .leaf ∧
          t' = mergeTwoChildren children p.1 p.2 hne := by
      obtain ⟨i₁, i₂, hne, hi₁, hi₂, ht'⟩ := h.2
      exact ⟨⟨i₁, i₂⟩, hne, hi₁, hi₂, ht'⟩
    let p := Classical.choose hex
    let i₁ := p.1
    let i₂ := p.2
    have hspec := Classical.choose_spec hex
    have hne : i₁ ≠ i₂ := Classical.choose hspec
    have hspec2 := Classical.choose_spec hspec
    have hi₁ : children i₁ ≠ .leaf := hspec2.1
    have hi₂ : children i₂ ≠ .leaf := hspec2.2.1
    have ht' : t' = .node k (mergedChildVec children i₁ i₂ hne) := hspec2.2.2
    let idxList := otherChildrenList i₁ i₂
    have hlen : idxList.length = k + 1 := length_otherChildrenList hne
    let otherIdx : Fin (k + 1) ↪ Fin (k + 3) :=
      ⟨fun m ↦ idxList[m.1]'(by rw [hlen]; exact m.2),
        fun m₁ m₂ hm ↦ Fin.ext ((nodup_otherChildrenList i₁ i₂).getElem_inj_iff.mp hm)⟩
    have hother_ne : ∀ m, otherIdx m ≠ i₁ ∧ otherIdx m ≠ i₂ := fun m ↦
      (mem_otherChildrenList_iff (i₁ := i₁) (i₂ := i₂)).mp (List.getElem_mem _)
    have htri : ∀ j : Fin (k + 3), j = i₁ ∨ j = i₂ ∨ ∃ m, otherIdx m = j := by
      intro j
      by_cases hj₁ : j = i₁
      · exact Or.inl hj₁
      · by_cases hj₂ : j = i₂
        · exact Or.inr (Or.inl hj₂)
        · obtain ⟨q, hq, hget⟩ :=
            List.getElem_of_mem ((mem_otherChildrenList_iff (i₁ := i₁) (i₂ := i₂)).mpr ⟨hj₁, hj₂⟩)
          exact Or.inr (Or.inr ⟨⟨q, by rw [hlen] at hq; exact hq⟩, hget⟩)
    have hex_m₃ : ∃ m : Fin (k + 1), children (otherIdx m) ≠ .leaf := by
      by_contra hall_leaf
      have hall : ∀ m, children (otherIdx m) = .leaf := fun m ↦ by
        by_contra hm; exact hall_leaf ⟨m, hm⟩
      have hsub : Finset.univ.filter (fun j ↦ children j ≠ .leaf) ⊆ {i₁, i₂} := by
        intro j hj
        have hjne := (Finset.mem_filter.mp hj).2
        rcases htri j with rfl | rfl | ⟨m, rfl⟩
        · simp
        · simp
        · exact False.elim (hjne (hall m))
      have hcard := Finset.card_le_card hsub
      rw [← nonLeafChildCount_eq_card_filter] at hcard
      have hpair : ({i₁, i₂} : Finset (Fin (k + 3))).card ≤ 2 := Finset.card_le_two
      omega
    let m₃ := Classical.choose hex_m₃
    have hi₃ : children (otherIdx m₃) ≠ .leaf := Classical.choose_spec hex_m₃
    let mvec := mergedChildVec children i₁ i₂ hne
    let pairFc : Fin 2 → ReducedPlanarTree := Fin.cases (children i₁) (fun _ ↦ children i₂)
    have hmv0' : .node 0 pairFc = mvec 0 := rfl
    have hfc0' : children i₁ = pairFc 0 := rfl
    have hfc1' : children i₂ = pairFc 1 := rfl
    have hmvSucc : ∀ m : Fin (k + 1), children (otherIdx m) = mvec m.succ := fun _ ↦ rfl
    let mkNone : InternalNode (.node k mvec) :=
      .inr ⟨0, (castNode hmv0').1 (nodeRoot pairFc)⟩
    let mkI₁ : InternalNode (children i₁) → InternalNode (.node k mvec) :=
      fun u ↦ .inr ⟨0, (castNode hmv0').1 (nodeChild pairFc 0 ((castNode hfc0').1 u))⟩
    let mkI₂ : InternalNode (children i₂) → InternalNode (.node k mvec) :=
      fun u ↦ .inr ⟨0, (castNode hmv0').1 (nodeChild pairFc 1 ((castNode hfc1').1 u))⟩
    let mkOther : ∀ m : Fin (k + 1),
        InternalNode (children (otherIdx m)) → InternalNode (.node k mvec) :=
      fun m u ↦ .inr ⟨m.succ, (castNode (hmvSucc m)).1 u⟩
    have hmkOther_eq : ∀ {m₁ m₂ : Fin (k + 1)} (hm : m₁ = m₂)
        {u₁ : InternalNode (children (otherIdx m₁))} {u₂ : InternalNode (children (otherIdx m₂))},
        u₁ ≍ u₂ → mkOther m₁ u₁ = mkOther m₂ u₂ := by
      rintro m₁ m₂ rfl u₁ u₂ hu
      cases eq_of_heq hu
      rfl
    let toFun : Option (InternalNode (.node (k + 1) children)) → InternalNode (.node k mvec) :=
      fun o ↦
      match o with
      | none => mkNone
      | some (.inl ()) => .inl ()
      | some (.inr ⟨j, u⟩) =>
        if hj₁ : j = i₁ then
          mkI₁ ((castNode (congrArg children hj₁)).1 u)
        else if hj₂ : j = i₂ then
          mkI₂ ((castNode (congrArg children hj₂)).1 u)
        else
          let hexm : ∃ m, otherIdx m = j := (htri j).resolve_left hj₁ |>.resolve_left hj₂
          let m := Classical.choose hexm
          mkOther m ((castNode (congrArg children (Classical.choose_spec hexm).symm)).1 u)
    let invFun : InternalNode (.node k mvec) → Option (InternalNode (.node (k + 1) children)) :=
      fun w ↦
      match w with
      | .inl () => some (.inl ())
      | .inr ⟨i, w₀⟩ =>
        if hi : i = 0 then
          match (castNode ((congrArg mvec hi).trans hmv0'.symm)).1 w₀ with
          | .inl () => none
          | .inr ⟨j, u⟩ =>
            if hj : j = 0 then
              some (.inr ⟨i₁, (castNode ((congrArg pairFc hj).trans hfc0'.symm)).1 u⟩)
            else
              have hj1 : j = 1 := Fin.ext (by
                have h0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
                have hlt := j.2
                change j.1 = 1
                omega)
              some (.inr ⟨i₂, (castNode ((congrArg pairFc hj1).trans hfc1'.symm)).1 u⟩)
        else
          let m' : Fin (k + 1) := ⟨i.1 - 1, by omega⟩
          have him : i = m'.succ := Fin.ext (by
            have h0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
            dsimp [m']; omega)
          some (.inr ⟨otherIdx m', (castNode ((congrArg mvec him).trans (hmvSucc m').symm)).1 w₀⟩)
    have hto_none : toFun none = mkNone := rfl
    have hto_inl : toFun (some (.inl ())) = .inl () := rfl
    have hto_i₁ : ∀ {j} (hj : j = i₁) (u), toFun (some (.inr ⟨j, u⟩)) =
        mkI₁ ((castNode (congrArg children hj)).1 u) := fun hj u ↦ by
      dsimp only [toFun]; exact dite_pos_eq hj
    have hto_i₂ : ∀ {j} (h1 : j ≠ i₁) (hj : j = i₂) (u), toFun (some (.inr ⟨j, u⟩)) =
        mkI₂ ((castNode (congrArg children hj)).1 u) := fun h1 hj u ↦ by
      dsimp only [toFun]; exact (dite_neg_eq h1).trans (dite_pos_eq hj)
    have hto_other : ∀ {j} (h1 : j ≠ i₁) (h2 : j ≠ i₂) (u), toFun (some (.inr ⟨j, u⟩)) =
        let hexm := (htri j).resolve_left h1 |>.resolve_left h2
        mkOther (Classical.choose hexm)
          ((castNode (congrArg children (Classical.choose_spec hexm).symm)).1 u) :=
      fun h1 h2 u ↦ by dsimp only [toFun]; exact (dite_neg_eq h1).trans (dite_neg_eq h2)
    have hinv_none : invFun mkNone = none := by
      dsimp only [mkNone, invFun]
      simp only [↓reduceDIte]
      rw [castNode_trans_rfl, nodeRoot_eq]
    have hinv_i₁ : ∀ u, invFun (mkI₁ u) = some (.inr ⟨i₁, u⟩) := fun u ↦ by
      dsimp only [mkI₁, invFun]
      simp only [↓reduceDIte]
      rw [castNode_trans_rfl, nodeChild_eq]
      dsimp only
      simp only [↓reduceDIte, castNode_trans_rfl]
    have hinv_i₂ : ∀ u, invFun (mkI₂ u) = some (.inr ⟨i₂, u⟩) := fun u ↦ by
      dsimp only [mkI₂, invFun]
      simp only [↓reduceDIte]
      rw [castNode_trans_rfl, nodeChild_eq]
      dsimp only
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceDIte, castNode_trans_rfl]
    have hinv_other : ∀ m u, invFun (mkOther m u) = some (.inr ⟨otherIdx m, u⟩) := fun m u ↦ by
      cases m with | mk mv hm =>
      dsimp only [mkOther, invFun]
      simp only [Fin.succ_ne_zero, ↓reduceDIte]
      rw [castNode_trans_rfl]
      rfl
    have hanc_mkI₁_mkI₁ : ∀ u v, IsAncestor (mkI₁ u) (mkI₁ v) ↔ IsAncestor u v := fun u v ↦ by
      dsimp only [mkI₁]
      rw [isAncestor_inr_inr]
      constructor
      · rintro ⟨h0, ha⟩
        have : h0 = rfl := Subsingleton.elim _ _; subst this
        rw [(castNode _).2, nodeChild_eq, nodeChild_eq, isAncestor_inr_inr] at ha
        obtain ⟨h0', ha'⟩ := ha
        have : h0' = rfl := Subsingleton.elim _ _; subst this
        exact ((castNode _).2 u v).mp ha'
      · intro ha
        refine ⟨rfl, ((castNode _).2 _ _).mpr ?_⟩
        rw [nodeChild_eq, nodeChild_eq, isAncestor_inr_inr]
        exact ⟨rfl, ((castNode _).2 u v).mpr ha⟩
    have hanc_mkI₂_mkI₂ : ∀ u v, IsAncestor (mkI₂ u) (mkI₂ v) ↔ IsAncestor u v := fun u v ↦ by
      dsimp only [mkI₂]
      rw [isAncestor_inr_inr]
      constructor
      · rintro ⟨h0, ha⟩
        have : h0 = rfl := Subsingleton.elim _ _; subst this
        rw [(castNode _).2, nodeChild_eq, nodeChild_eq, isAncestor_inr_inr] at ha
        obtain ⟨h0', ha'⟩ := ha
        have : h0' = rfl := Subsingleton.elim _ _; subst this
        exact ((castNode _).2 u v).mp ha'
      · intro ha
        refine ⟨rfl, ((castNode _).2 _ _).mpr ?_⟩
        rw [nodeChild_eq, nodeChild_eq, isAncestor_inr_inr]
        exact ⟨rfl, ((castNode _).2 u v).mpr ha⟩
    have hanc_mkI₁_mkI₂ : ∀ u v, ¬ IsAncestor (mkI₁ u) (mkI₂ v) := fun u v hanc ↦ by
      dsimp only [mkI₁, mkI₂] at hanc
      obtain ⟨h0, ha⟩ := (isAncestor_inr_inr _ _).mp hanc
      have : h0 = rfl := Subsingleton.elim _ _; subst this
      rw [(castNode _).2, nodeChild_eq, nodeChild_eq, isAncestor_inr_inr] at ha
      exact Fin.zero_ne_one ha.1
    have hanc_mkI₂_mkI₁ : ∀ u v, ¬ IsAncestor (mkI₂ u) (mkI₁ v) := fun u v hanc ↦ by
      dsimp only [mkI₂, mkI₁] at hanc
      obtain ⟨h0, ha⟩ := (isAncestor_inr_inr _ _).mp hanc
      have : h0 = rfl := Subsingleton.elim _ _; subst this
      rw [(castNode _).2, nodeChild_eq, nodeChild_eq, isAncestor_inr_inr] at ha
      exact Fin.zero_ne_one ha.1.symm
    have hanc_mkI₁_mkOther : ∀ u m v, ¬ IsAncestor (mkI₁ u) (mkOther m v) := fun u m v hanc ↦ by
      dsimp only [mkI₁, mkOther] at hanc
      exact Fin.succ_ne_zero m (isAncestor_inr_inr _ _ |>.mp hanc).1.symm
    have hanc_mkOther_mkI₁ : ∀ m u v, ¬ IsAncestor (mkOther m u) (mkI₁ v) := fun m u v hanc ↦ by
      dsimp only [mkOther, mkI₁] at hanc
      exact Fin.succ_ne_zero m (isAncestor_inr_inr _ _ |>.mp hanc).1
    have hanc_mkI₂_mkOther : ∀ u m v, ¬ IsAncestor (mkI₂ u) (mkOther m v) := fun u m v hanc ↦ by
      dsimp only [mkI₂, mkOther] at hanc
      exact Fin.succ_ne_zero m (isAncestor_inr_inr _ _ |>.mp hanc).1.symm
    have hanc_mkOther_mkI₂ : ∀ m u v, ¬ IsAncestor (mkOther m u) (mkI₂ v) := fun m u v hanc ↦ by
      dsimp only [mkOther, mkI₂] at hanc
      exact Fin.succ_ne_zero m (isAncestor_inr_inr _ _ |>.mp hanc).1
    have hanc_mkOther_mkOther : ∀ m₁ u m₂ v,
        IsAncestor (mkOther m₁ u) (mkOther m₂ v) ↔ ∃ h : m₁ = m₂, IsAncestor (h ▸ u) v :=
      fun m₁ u m₂ v ↦ by
        dsimp only [mkOther]
        rw [isAncestor_inr_inr]
        constructor
        · rintro ⟨hms, ha⟩
          have hm : m₁ = m₂ := Fin.succ_inj.mp hms
          subst hm
          have : hms = rfl := Subsingleton.elim _ _; subst this
          exact ⟨rfl, ((castNode _).2 u v).mp ha⟩
        · rintro ⟨rfl, ha⟩
          exact ⟨rfl, ((castNode _).2 u v).mpr ha⟩
    have hanc_mkNone_mkI₁ : ∀ v, ¬ IsAncestor mkNone (mkI₁ v) := fun v hanc ↦ by
      dsimp only [mkNone, mkI₁] at hanc
      obtain ⟨h0, ha⟩ := (isAncestor_inr_inr _ _).mp hanc
      have : h0 = rfl := Subsingleton.elim _ _; subst this
      rw [(castNode _).2, nodeRoot_eq, nodeChild_eq, isAncestor_root_left_inr] at ha
      exact ha
    have hanc_mkNone_mkI₂ : ∀ v, ¬ IsAncestor mkNone (mkI₂ v) := fun v hanc ↦ by
      dsimp only [mkNone, mkI₂] at hanc
      obtain ⟨h0, ha⟩ := (isAncestor_inr_inr _ _).mp hanc
      have : h0 = rfl := Subsingleton.elim _ _; subst this
      rw [(castNode _).2, nodeRoot_eq, nodeChild_eq, isAncestor_root_left_inr] at ha
      exact ha
    have hanc_mkNone_mkOther : ∀ m v, ¬ IsAncestor mkNone (mkOther m v) := fun m v hanc ↦ by
      dsimp only [mkNone, mkOther] at hanc
      exact Fin.succ_ne_zero m (isAncestor_inr_inr _ _ |>.mp hanc).1.symm
    have hanc_mkI₁_mkNone : ∀ u, IsAncestor (mkI₁ u) mkNone := fun u ↦ by
      dsimp only [mkI₁, mkNone]
      refine (isAncestor_inr_inr _ _).mpr ⟨rfl, ((castNode _).2 _ _).mpr ?_⟩
      rw [nodeRoot_eq]
      exact (isAncestor_root_right _).mpr trivial
    have hanc_mkI₂_mkNone : ∀ u, IsAncestor (mkI₂ u) mkNone := fun u ↦ by
      dsimp only [mkI₂, mkNone]
      refine (isAncestor_inr_inr _ _).mpr ⟨rfl, ((castNode _).2 _ _).mpr ?_⟩
      rw [nodeRoot_eq]
      exact (isAncestor_root_right _).mpr trivial
    have hanc_mkOther_mkNone : ∀ m u, ¬ IsAncestor (mkOther m u) mkNone := fun m u hanc ↦ by
      dsimp only [mkOther, mkNone] at hanc
      exact Fin.succ_ne_zero m (isAncestor_inr_inr _ _ |>.mp hanc).1
    let e : Option (InternalNode (.node (k + 1) children)) ≃ InternalNode (.node k mvec) :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun o ↦ by
          rcases o with _ | u'
          · exact hinv_none
          · rcases internalNode_eq_inl_or_inr u' with rfl | ⟨⟨j, u⟩, rfl⟩
            · rfl
            · by_cases hj₁ : j = i₁
              · rw [hto_i₁ hj₁, hinv_i₁]
                exact congrArg (Option.some ∘ Sum.inr)
                  (Sigma.ext hj₁.symm (castNode_apply_heq _ u))
              · by_cases hj₂ : j = i₂
                · rw [hto_i₂ hj₁ hj₂, hinv_i₂]
                  exact congrArg (Option.some ∘ Sum.inr)
                    (Sigma.ext hj₂.symm (castNode_apply_heq _ u))
                · let hexm := (htri j).resolve_left hj₁ |>.resolve_left hj₂
                  rw [hto_other hj₁ hj₂, hinv_other]
                  exact congrArg (Option.some ∘ Sum.inr)
                    (Sigma.ext (Classical.choose_spec hexm) (castNode_apply_heq _ u))
        right_inv := fun w ↦ by
          rcases internalNode_eq_inl_or_inr w with rfl | ⟨⟨i, w₀⟩, rfl⟩
          · rfl
          · by_cases hi : i = 0
            · subst hi
              let w₀' := (castNode hmv0'.symm).1 w₀
              have hw₀ : w₀ = (castNode hmv0').1 w₀' := castNode_symm_eq hmv0'.symm rfl
              rcases internalNode_eq_inl_or_inr w₀' with h' | ⟨⟨j, u⟩, h'⟩
              · have hw_eq : (Sum.inr ⟨0, w₀⟩ : InternalNode (.node k mvec)) = mkNone := by
                  rw [hw₀, h']; rfl
                rw [hw_eq, hinv_none, hto_none]
              · by_cases hj : j = 0
                · subst hj
                  let u' := (castNode hfc0'.symm).1 u
                  have hu : u = (castNode hfc0').1 u' := castNode_symm_eq hfc0'.symm rfl
                  have hw_eq : (Sum.inr ⟨0, w₀⟩ : InternalNode (.node k mvec)) = mkI₁ u' := by
                    rw [hw₀, h', hu]; rfl
                  rw [hw_eq, hinv_i₁, hto_i₁ rfl, castNode_rfl]
                · have hj1 : j = 1 := Fin.ext (by
                    have h0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
                    have hlt := j.2
                    change j.1 = 1
                    omega)
                  subst hj1
                  let u' := (castNode hfc1'.symm).1 u
                  have hu : u = (castNode hfc1').1 u' := castNode_symm_eq hfc1'.symm rfl
                  have hw_eq : (Sum.inr ⟨0, w₀⟩ : InternalNode (.node k mvec)) = mkI₂ u' := by
                    rw [hw₀, h', hu]; rfl
                  rw [hw_eq, hinv_i₂, hto_i₂ hne.symm rfl, castNode_rfl]
            · let m' : Fin (k + 1) := ⟨i.1 - 1, by omega⟩
              have him : i = m'.succ := Fin.ext (by
                have h0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
                dsimp [m']; omega)
              let u' := (castNode ((congrArg mvec him).trans (hmvSucc m').symm)).1 w₀
              have hw_eq : (Sum.inr ⟨i, w₀⟩ : InternalNode (.node k mvec)) = mkOther m' u' := by
                refine congrArg Sum.inr (Sigma.ext him ?_)
                exact (castNode_apply_heq _ w₀).symm.trans (castNode_apply_heq (hmvSucc m') u').symm
              let hexm := (htri (otherIdx m')).resolve_left (hother_ne m').1
                |>.resolve_left (hother_ne m').2
              rw [hw_eq, hinv_other, hto_other (hother_ne m').1 (hother_ne m').2]
              exact hmkOther_eq (otherIdx.injective (Classical.choose_spec hexm))
                (castNode_apply_heq _ u') }
    exact castPosetData ht'.symm
      { equiv := e
        parent := .inl ()
        child₁ := .inr ⟨i₁, rootOfNonLeaf (children i₁) hi₁⟩
        child₂ := .inr ⟨i₂, rootOfNonLeaf (children i₂) hi₂⟩
        child₃ := .inr ⟨otherIdx m₃, rootOfNonLeaf (children (otherIdx m₃)) hi₃⟩
        isAncestor_some_some := fun u w ↦ by
          change IsAncestor (toFun (some u)) (toFun (some w)) ↔ IsAncestor u w
          rcases internalNode_eq_inl_or_inr u with rfl | ⟨⟨ju, u₀⟩, rfl⟩ <;>
            rcases internalNode_eq_inl_or_inr w with rfl | ⟨⟨jw, w₀⟩, rfl⟩
          · exact (isAncestor_root_right _).trans (isAncestor_root_right _).symm
          · rw [hto_inl]
            by_cases hjw1 : jw = i₁
            · rw [hto_i₁ hjw1]
              exact (isAncestor_root_left_inr _).trans (isAncestor_root_left_inr _).symm
            · by_cases hjw2 : jw = i₂
              · rw [hto_i₂ hjw1 hjw2]
                exact (isAncestor_root_left_inr _).trans (isAncestor_root_left_inr _).symm
              · rw [hto_other hjw1 hjw2]
                exact (isAncestor_root_left_inr _).trans (isAncestor_root_left_inr _).symm
          · rw [hto_inl]
            exact (isAncestor_root_right _).trans (isAncestor_root_right _).symm
          · by_cases hju1 : ju = i₁ <;> by_cases hjw1 : jw = i₁
            · subst hju1 hjw1
              rw [hto_i₁ rfl, hto_i₁ rfl, hanc_mkI₁_mkI₁, castNode_rfl, castNode_rfl,
                isAncestor_inr_inr]
              exact ⟨fun ha ↦ ⟨rfl, ha⟩, fun ⟨h0, ha⟩ ↦ by
                have : h0 = rfl := Subsingleton.elim _ _; subst this; exact ha⟩
            · subst hju1
              by_cases hjw2 : jw = i₂
              · subst hjw2
                rw [hto_i₁ rfl, hto_i₂ hjw1 rfl]
                exact iff_of_false (hanc_mkI₁_mkI₂ _ _)
                  (fun hanc ↦ hjw1 (isAncestor_inr_inr _ _ |>.mp hanc).1.symm)
              · rw [hto_i₁ rfl, hto_other hjw1 hjw2]
                exact iff_of_false (hanc_mkI₁_mkOther _ _ _)
                  (fun hanc ↦ hjw1 (isAncestor_inr_inr _ _ |>.mp hanc).1.symm)
            · subst hjw1
              by_cases hju2 : ju = i₂
              · subst hju2
                rw [hto_i₂ hju1 rfl, hto_i₁ rfl]
                exact iff_of_false (hanc_mkI₂_mkI₁ _ _)
                  (fun hanc ↦ hju1 (isAncestor_inr_inr _ _ |>.mp hanc).1)
              · rw [hto_other hju1 hju2, hto_i₁ rfl]
                exact iff_of_false (hanc_mkOther_mkI₁ _ _ _)
                  (fun hanc ↦ hju1 (isAncestor_inr_inr _ _ |>.mp hanc).1)
            · by_cases hju2 : ju = i₂ <;> by_cases hjw2 : jw = i₂
              · subst hju2 hjw2
                rw [hto_i₂ hju1 rfl, hto_i₂ hjw1 rfl, hanc_mkI₂_mkI₂, castNode_rfl, castNode_rfl,
                  isAncestor_inr_inr]
                exact ⟨fun ha ↦ ⟨rfl, ha⟩, fun ⟨h0, ha⟩ ↦ by
                  have : h0 = rfl := Subsingleton.elim _ _; subst this; exact ha⟩
              · subst hju2
                rw [hto_i₂ hju1 rfl, hto_other hjw1 hjw2]
                exact iff_of_false (hanc_mkI₂_mkOther _ _ _)
                  (fun hanc ↦ hjw2 (isAncestor_inr_inr _ _ |>.mp hanc).1.symm)
              · subst hjw2
                rw [hto_other hju1 hju2, hto_i₂ hjw1 rfl]
                exact iff_of_false (hanc_mkOther_mkI₂ _ _ _)
                  (fun hanc ↦ hju2 (isAncestor_inr_inr _ _ |>.mp hanc).1)
              · rw [hto_other hju1 hju2, hto_other hjw1 hjw2, hanc_mkOther_mkOther,
                  isAncestor_inr_inr]
                generalize_proofs hexu hexw
                have hmu := Classical.choose_spec hexu
                have hmw := Classical.choose_spec hexw
                constructor
                · rintro ⟨hmeq, ha⟩
                  have hjeq : ju = jw := by rw [← hmu, ← hmw, hmeq]
                  subst hjeq
                  cases hmeq
                  exact ⟨rfl, ((castNode _).2 u₀ w₀).mp ha⟩
                · rintro ⟨hjeq, ha⟩
                  dsimp only at hjeq ha
                  cases hjeq
                  have hmeq : Classical.choose hexu = Classical.choose hexw :=
                    otherIdx.injective (hmu.trans hmw.symm)
                  cases hmeq
                  exact ⟨rfl, ((castNode _).2 u₀ w₀).mpr ha⟩
        isAncestor_none_some := fun w ↦ by
          change IsAncestor (toFun none) (toFun (some w)) ↔ _
          rcases internalNode_eq_inl_or_inr w with rfl | ⟨⟨jw, w₀⟩, rfl⟩
          · exact (isAncestor_root_right _).trans (isAncestor_root_right _).symm
          · rw [hto_none, isAncestor_root_left_inr]
            by_cases hj1 : jw = i₁
            · rw [hto_i₁ hj1]
              exact iff_of_false (hanc_mkNone_mkI₁ _) id
            · by_cases hj2 : jw = i₂
              · rw [hto_i₂ hj1 hj2]
                exact iff_of_false (hanc_mkNone_mkI₂ _) id
              · rw [hto_other hj1 hj2]
                exact iff_of_false (hanc_mkNone_mkOther _ _) id
        isAncestor_some_none := fun u ↦ by
          change IsAncestor (toFun (some u)) (toFun none) ↔ _
          rw [hto_none]
          rcases internalNode_eq_inl_or_inr u with rfl | ⟨⟨ju, u₀⟩, rfl⟩
          · rw [hto_inl]
            exact iff_of_false (isAncestor_root_left_inr _).mp
              (by rintro (h | h) <;> exact (isAncestor_root_left_inr _).mp h)
          · by_cases hju1 : ju = i₁
            · subst hju1
              rw [hto_i₁ rfl]
              exact iff_of_true (hanc_mkI₁_mkNone _)
                (Or.inl ((isAncestor_inr_inr _ _).mpr ⟨rfl, isAncestor_rootOfNonLeaf _ hi₁ u₀⟩))
            · by_cases hju2 : ju = i₂
              · subst hju2
                rw [hto_i₂ hju1 rfl]
                exact iff_of_true (hanc_mkI₂_mkNone _)
                  (Or.inr ((isAncestor_inr_inr _ _).mpr ⟨rfl, isAncestor_rootOfNonLeaf _ hi₂ u₀⟩))
              · rw [hto_other hju1 hju2]
                exact iff_of_false (hanc_mkOther_mkNone _ _) (by
                  rintro (hanc | hanc)
                  · exact hju1 ((isAncestor_inr_inr _ _).mp hanc).1
                  · exact hju2 ((isAncestor_inr_inr _ _).mp hanc).1)
        child₁_anc_parent := (isAncestor_root_right _).mpr trivial
        child₂_anc_parent := (isAncestor_root_right _).mpr trivial
        child₃_anc_parent := (isAncestor_root_right _).mpr trivial
        child₁_ne_parent := fun h ↦ nomatch h
        child₂_ne_parent := fun h ↦ nomatch h
        child₃_ne_parent := fun h ↦ nomatch h
        child₁_ne_child₃ := fun h ↦ (hother_ne m₃).1 (Sigma.mk.inj (Sum.inr.inj h)).1.symm
        child₂_ne_child₃ := fun h ↦ (hother_ne m₃).2 (Sigma.mk.inj (Sum.inr.inj h)).1.symm
        parent_anc_of_child₃_strict_anc := fun w hanc hne_w ↦ by
          rcases internalNode_eq_inl_or_inr w with rfl | ⟨⟨jw, w₀⟩, rfl⟩
          · exact (isAncestor_root_right _).mpr trivial
          · obtain ⟨hjw, ha⟩ := (isAncestor_inr_inr _ _).mp hanc
            dsimp only at hjw ha
            subst hjw
            have heq := isAncestor_antisymm ha (isAncestor_rootOfNonLeaf _ hi₃ w₀)
            subst heq
            exact False.elim (hne_w rfl)
        not_isAncestor_child₃_child₁ := fun h ↦ (hother_ne m₃).1 (isAncestor_inr_inr _ _ |>.mp h).1
        not_isAncestor_child₃_child₂ := fun h ↦ (hother_ne m₃).2 (isAncestor_inr_inr _ _ |>.mp h).1
        not_isAncestor_child₁_child₃ := fun h ↦
          (hother_ne m₃).1 (isAncestor_inr_inr _ _ |>.mp h).1.symm
        not_isAncestor_child₂_child₃ := fun h ↦
          (hother_ne m₃).2 (isAncestor_inr_inr _ _ |>.mp h).1.symm }
  | .node k children, .inr ⟨i, v⟩, t', h => by
    have hex : ∃ c' : ReducedPlanarTree, IsStrictBifurcatizationAt (children i) v c' ∧
        t' = .node k (fun j ↦ if j = i then c' else children j) := h
    let c' := Classical.choose hex
    have hc' : IsStrictBifurcatizationAt (children i) v c' := (Classical.choose_spec hex).1
    have ht' : t' = .node k (fun j ↦ if j = i then c' else children j) :=
      (Classical.choose_spec hex).2
    let ih := strictBifurcatizationPosetData v hc'
    let toFun : Option (InternalNode (.node k children)) →
        InternalNode (.node k (fun j ↦ if j = i then c' else children j)) := fun o ↦
      match o with
      | none => .inr ⟨i, (castNode (by simp)).1 (ih.equiv none)⟩
      | some (.inl ()) => .inl ()
      | some (.inr ⟨j, u⟩) =>
        if hj : j = i then
          .inr ⟨i, (castNode (by simp)).1 (ih.equiv (some ((castNode (congrArg children hj)).1 u)))⟩
        else
          .inr ⟨j, (castNode (by simp [hj])).1 u⟩
    let invFun : InternalNode (.node k (fun j ↦ if j = i then c' else children j)) →
        Option (InternalNode (.node k children)) := fun w ↦
      match w with
      | .inl () => some (.inl ())
      | .inr ⟨j, u⟩ =>
        if hj : j = i then
          match ih.equiv.symm ((castNode (by simp [hj])).1 u) with
          | none => none
          | some u₀ => some (.inr ⟨i, u₀⟩)
        else
          some (.inr ⟨j, (castNode (by simp [hj])).1 u⟩)
    let e : Option (InternalNode (.node k children)) ≃
        InternalNode (.node k (fun j ↦ if j = i then c' else children j)) :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun o ↦ by
          rcases o with _ | u'
          · dsimp only [toFun, invFun]
            simp only [↓reduceDIte, castNode_trans_rfl, Equiv.symm_apply_apply]
          · rcases internalNode_eq_inl_or_inr u' with rfl | ⟨⟨j, u⟩, rfl⟩
            · rfl
            · dsimp only [toFun]
              by_cases hj : j = i
              · subst hj
                simp only [↓reduceDIte, castNode_rfl]
                dsimp only [invFun]
                simp only [↓reduceDIte, castNode_trans_rfl, Equiv.symm_apply_apply]
              · simp only [hj, ↓reduceDIte]
                dsimp only [invFun]
                simp only [hj, ↓reduceDIte, castNode_trans_rfl]
        right_inv := fun w ↦ by
          rcases internalNode_eq_inl_or_inr w with rfl | ⟨⟨j, u⟩, rfl⟩
          · rfl
          · by_cases hj : j = i
            · subst hj
              dsimp only [invFun]
              simp only [↓reduceDIte]
              cases heq : ih.equiv.symm ((castNode (by simp)).1 u) with
              | none =>
                dsimp only [toFun]
                congr 1; refine Sigma.ext rfl ?_
                have happ := ih.equiv.apply_symm_apply ((castNode (by simp)).1 u)
                rw [heq] at happ
                exact (castNode_apply_heq _ _).trans ((congrArg (· ≍ u) happ).mpr
                  (castNode_apply_heq _ u))
              | some u₀ =>
                dsimp only [toFun]
                simp only [↓reduceDIte, castNode_rfl]
                congr 1; refine Sigma.ext rfl ?_
                have happ := ih.equiv.apply_symm_apply ((castNode (by simp)).1 u)
                rw [heq] at happ
                exact (castNode_apply_heq _ _).trans ((congrArg (· ≍ u) happ).mpr
                  (castNode_apply_heq _ u))
            · dsimp only [invFun]
              simp only [hj, ↓reduceDIte]
              dsimp only [toFun]
              simp only [hj, ↓reduceDIte, castNode_trans_rfl]; rfl }
    exact castPosetData ht'.symm
      { equiv := e
        parent := .inr ⟨i, ih.parent⟩
        child₁ := .inr ⟨i, ih.child₁⟩
        child₂ := .inr ⟨i, ih.child₂⟩
        child₃ := .inr ⟨i, ih.child₃⟩
        isAncestor_some_some := fun u w ↦ by
          rcases internalNode_eq_inl_or_inr u with rfl | ⟨⟨ju, u₀⟩, rfl⟩ <;>
            rcases internalNode_eq_inl_or_inr w with rfl | ⟨⟨jw, w₀⟩, rfl⟩
          · exact (isAncestor_root_right _).trans (isAncestor_root_right _).symm
          · have hnot : ¬ IsAncestor (toFun (some (Sum.inl ())))
                (toFun (some (Sum.inr ⟨jw, w₀⟩))) := by
              have hex_inr : ∃ p, toFun (some (Sum.inr ⟨jw, w₀⟩)) =
                  (Sum.inr p : InternalNode
                    (.node k (fun j ↦ if j = i then c' else children j))) := by
                dsimp only [toFun]
                by_cases hjw1 : jw = i
                · simp only [hjw1, ↓reduceDIte]; exact ⟨_, rfl⟩
                · simp only [hjw1, ↓reduceDIte]; exact ⟨_, rfl⟩
              obtain ⟨p, hp⟩ := hex_inr
              rw [hp]
              exact (isAncestor_root_left_inr p).mp
            exact iff_of_false hnot (isAncestor_root_left_inr _).mp
          · exact (isAncestor_root_right _).trans (isAncestor_root_right _).symm
          · change IsAncestor (toFun (some (Sum.inr ⟨ju, u₀⟩)))
                (toFun (some (Sum.inr ⟨jw, w₀⟩))) ↔ _
            dsimp only [toFun]
            by_cases hju : ju = i <;> by_cases hjw : jw = i
            · subst hju hjw
              simp only [↓reduceDIte, castNode_rfl]
              rw [isAncestor_inr_inr, isAncestor_inr_inr]
              constructor
              · rintro ⟨_, ha⟩
                exact ⟨rfl, (ih.isAncestor_some_some _ _).mp (((castNode _).2 _ _).mp ha)⟩
              · rintro ⟨_, ha⟩
                exact ⟨rfl, ((castNode _).2 _ _).mpr ((ih.isAncestor_some_some _ _).mpr ha)⟩
            · subst hju
              simp only [↓reduceDIte, hjw]
              rw [isAncestor_inr_inr, isAncestor_inr_inr]
              exact ⟨fun ⟨heq, _⟩ ↦ False.elim (hjw heq.symm),
                fun ⟨heq, _⟩ ↦ False.elim (hjw heq.symm)⟩
            · subst hjw
              simp only [↓reduceDIte, hju]
              rw [isAncestor_inr_inr, isAncestor_inr_inr]
              exact ⟨fun ⟨heq, _⟩ ↦ False.elim (hju heq),
                fun ⟨heq, _⟩ ↦ False.elim (hju heq)⟩
            · simp only [hju, hjw, ↓reduceDIte]
              rw [isAncestor_inr_inr, isAncestor_inr_inr]
              dsimp only
              constructor
              · rintro ⟨rfl, ha⟩
                exact ⟨rfl, ((castNode _).2 _ _).mp ha⟩
              · rintro ⟨rfl, ha⟩
                exact ⟨rfl, ((castNode _).2 _ _).mpr ha⟩
        isAncestor_none_some := fun w ↦ by
          rcases internalNode_eq_inl_or_inr w with rfl | ⟨⟨jw, w₀⟩, rfl⟩
          · exact (isAncestor_root_right _).trans (isAncestor_root_right _).symm
          · change IsAncestor (toFun none) (toFun (some (Sum.inr ⟨jw, w₀⟩))) ↔ _
            dsimp only [toFun]
            by_cases hjw : jw = i
            · subst hjw
              simp only [↓reduceDIte, castNode_rfl]
              rw [isAncestor_inr_inr, isAncestor_inr_inr]
              constructor
              · rintro ⟨_, ha⟩
                exact ⟨rfl, (ih.isAncestor_none_some _).mp (((castNode _).2 _ _).mp ha)⟩
              · rintro ⟨_, ha⟩
                exact ⟨rfl, ((castNode _).2 _ _).mpr ((ih.isAncestor_none_some _).mpr ha)⟩
            · simp only [hjw, ↓reduceDIte]
              rw [isAncestor_inr_inr, isAncestor_inr_inr]
              exact ⟨fun ⟨heq, _⟩ ↦ False.elim (hjw heq.symm),
                fun ⟨heq, _⟩ ↦ False.elim (hjw heq.symm)⟩
        isAncestor_some_none := fun u ↦ by
          rcases internalNode_eq_inl_or_inr u with rfl | ⟨⟨ju, u₀⟩, rfl⟩
          · change IsAncestor (t := .node k (fun j ↦ if j = i then c' else children j))
                (Sum.inl ()) (toFun none) ↔ _
            dsimp only [toFun]
            simp only [isAncestor_root_left_inr, or_self]
          · change IsAncestor (toFun (some (Sum.inr ⟨ju, u₀⟩))) (toFun none) ↔ _
            dsimp only [toFun]
            by_cases hju : ju = i
            · subst hju
              simp only [↓reduceDIte, castNode_rfl]
              rw [isAncestor_inr_inr, isAncestor_inr_inr, isAncestor_inr_inr]
              constructor
              · rintro ⟨_, ha⟩
                rcases (ih.isAncestor_some_none _).mp (((castNode _).2 _ _).mp ha) with h1 | h2
                · exact Or.inl ⟨rfl, h1⟩
                · exact Or.inr ⟨rfl, h2⟩
              · rintro (⟨_, h1⟩ | ⟨_, h2⟩)
                · exact ⟨rfl, ((castNode _).2 _ _).mpr
                    ((ih.isAncestor_some_none _).mpr (Or.inl h1))⟩
                · exact ⟨rfl, ((castNode _).2 _ _).mpr
                    ((ih.isAncestor_some_none _).mpr (Or.inr h2))⟩
            · simp only [hju, ↓reduceDIte]
              rw [isAncestor_inr_inr, isAncestor_inr_inr, isAncestor_inr_inr]
              exact ⟨fun ⟨heq, _⟩ ↦ False.elim (hju heq),
                by rintro (⟨heq, _⟩ | ⟨heq, _⟩) <;> exact False.elim (hju heq)⟩
        child₁_anc_parent := (isAncestor_inr_inr _ _).mpr ⟨rfl, ih.child₁_anc_parent⟩
        child₂_anc_parent := (isAncestor_inr_inr _ _).mpr ⟨rfl, ih.child₂_anc_parent⟩
        child₃_anc_parent := (isAncestor_inr_inr _ _).mpr ⟨rfl, ih.child₃_anc_parent⟩
        child₁_ne_parent := fun h ↦ ih.child₁_ne_parent (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
        child₂_ne_parent := fun h ↦ ih.child₂_ne_parent (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
        child₃_ne_parent := fun h ↦ ih.child₃_ne_parent (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
        child₁_ne_child₃ := fun h ↦ ih.child₁_ne_child₃ (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
        child₂_ne_child₃ := fun h ↦ ih.child₂_ne_child₃ (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
        parent_anc_of_child₃_strict_anc := fun w hanc hne_w ↦ by
          rcases internalNode_eq_inl_or_inr w with rfl | ⟨⟨jw, w₀⟩, rfl⟩
          · exact (isAncestor_root_right _).mpr trivial
          · obtain ⟨hjw, ha⟩ := (isAncestor_inr_inr _ _).mp hanc
            dsimp only at hjw ha
            subst hjw
            exact (isAncestor_inr_inr _ _).mpr ⟨rfl, ih.parent_anc_of_child₃_strict_anc w₀ ha
              (fun hw ↦ hne_w (by subst hw; rfl))⟩
        not_isAncestor_child₃_child₁ := fun h ↦
          ih.not_isAncestor_child₃_child₁ (isAncestor_of_inr_same h)
        not_isAncestor_child₃_child₂ := fun h ↦
          ih.not_isAncestor_child₃_child₂ (isAncestor_of_inr_same h)
        not_isAncestor_child₁_child₃ := fun h ↦
          ih.not_isAncestor_child₁_child₃ (isAncestor_of_inr_same h)
        not_isAncestor_child₂_child₃ := fun h ↦
          ih.not_isAncestor_child₂_child₃ (isAncestor_of_inr_same h) }

/-! ### 4. Termination of Iterated Bifurcatization and Figure 2 -/

/-- Every non-bifurcatable tree admits at least one non-trivial bifurcatization step. -/
theorem exists_strictBifurcatizationStep_of_not_isBifurcatable :
    ∀ {t : ReducedPlanarTree}, ¬ IsBifurcatable t → ∃ t', IsStrictBifurcatizationStep t t'
  | .leaf, h => False.elim (h (by simp))
  | .node k children, h => by
    rw [isBifurcatable_node] at h
    by_cases hnl : nonLeafChildCount children ≤ 2
    · have hex : ∃ i, ¬ IsBifurcatable (children i) := by
        by_contra hall
        exact h ⟨hnl, fun i ↦ by by_contra hi; exact hall ⟨i, hi⟩⟩
      obtain ⟨i, hi⟩ := hex
      obtain ⟨c', v, hc'⟩ := exists_strictBifurcatizationStep_of_not_isBifurcatable hi
      exact ⟨.node k (fun j ↦ if j = i then c' else children j),
        .inr ⟨i, v⟩, ⟨c', hc', rfl⟩⟩
    · have h3 : 3 ≤ nonLeafChildCount children := by omega
      have hlen_le := nonLeafChildCount_le children
      cases k with
      | zero => omega
      | succ k' =>
        have hlen_idx : 3 ≤ (internalChildIndices children).length := by
          rw [length_internalChildIndices]; exact h3
        let i₁ := (internalChildIndices children)[0]'(by omega)
        let i₂ := (internalChildIndices children)[1]'(by omega)
        have hne : i₁ ≠ i₂ := by
          intro heq
          have := (nodup_internalChildIndices children).getElem_inj_iff.mp heq
          omega
        exact ⟨mergeTwoChildren children i₁ i₂ hne, .inl (),
          ⟨h3, i₁, i₂, hne,
            mem_internalChildIndices_iff.mp (List.getElem_mem _),
            mem_internalChildIndices_iff.mp (List.getElem_mem _), rfl⟩⟩

/-- Sequential bifurcatization applied to any non-bifurcatable at-most-$r$-furcating tree
($r \ge 2$) terminates in a bifurcatable at-most-$r$-furcating tree with the same leaf count. -/
theorem exists_bifurcatable_transGen {r : ℕ} (hr : 2 ≤ r) :
    ∀ {t : ReducedPlanarTree}, IsAtMostRFurcating r t → ¬ IsBifurcatable t →
      ∃ t', Relation.TransGen IsStrictBifurcatizationStep t t' ∧
        IsBifurcatable t' ∧ IsAtMostRFurcating r t' ∧ t'.numLeaves = t.numLeaves := by
  intro t ht hnot
  obtain ⟨t₁, v, hv⟩ := exists_strictBifurcatizationStep_of_not_isBifurcatable hnot
  obtain ⟨hl₁, hi₁, hr₁⟩ := strictBifurcatizationAt_stats hr v hv
  have hstep : IsStrictBifurcatizationStep t t₁ := ⟨v, hv⟩
  by_cases hb₁ : IsBifurcatable t₁
  · exact ⟨t₁, .single hstep, hb₁, hr₁ ht, hl₁⟩
  · obtain ⟨t', htr, hb', hr', hl'⟩ := exists_bifurcatable_transGen hr (hr₁ ht) hb₁
    exact ⟨t', .head hstep htr, hb', hr', hl'.trans hl₁⟩
termination_by t => t.numLeaves - t.numInternal
decreasing_by
  have hbound := numInternal_add_one_le_numLeaves t₁
  omega

private def fig2LeftChildrenA : Fin 3 → ReducedPlanarTree
  | _ => .corolla 0

private def fig2AChildren : Fin 3 → ReducedPlanarTree
  | ⟨0, _⟩ => .node 1 fig2LeftChildrenA
  | ⟨1, _⟩ => .corolla 0
  | ⟨_ + 2, _⟩ => .corolla 1

private def fig2BChildren : Fin 3 → ReducedPlanarTree
  | ⟨0, _⟩ => mergeTwoChildren fig2LeftChildrenA 1 2 (by decide)
  | ⟨1, _⟩ => .corolla 0
  | ⟨_ + 2, _⟩ => .corolla 1

/-- Figure 2(A): non-bifurcatable 11-leaf at-most-trifurcating tree whose root has three non-leaf
children: a trifurcating node of three cherries (red node), a cherry, and a 3-broomstick. -/
def fig2A : ReducedPlanarTree :=
  .node 1 fig2AChildren

/-- Figure 2(B): intermediate non-bifurcatable 11-leaf tree obtained from `fig2A` by
bifurcatization at the red internal node (left child of the root), merging two cherries. -/
def fig2B : ReducedPlanarTree :=
  .node 1 fig2BChildren

/-- Figure 2(C): bifurcatable 11-leaf tree obtained from `fig2B` by bifurcatization at the blue
root node, merging the middle cherry and right 3-broomstick. -/
def fig2C : ReducedPlanarTree :=
  mergeTwoChildren fig2BChildren 1 2 (by decide)

/-- Verification of the Figure 2 two-step bifurcatization chain `fig2A → fig2B → fig2C` at the
red child node and blue root node respectively. -/
theorem fig2_spec :
    IsAtMostRFurcating 3 fig2A ∧
    IsAtMostRFurcating 3 fig2B ∧
    IsAtMostRFurcating 3 fig2C ∧
    fig2A.numLeaves = 11 ∧
    fig2B.numLeaves = 11 ∧
    fig2C.numLeaves = 11 ∧
    ¬ IsBifurcatable fig2A ∧
    ¬ IsBifurcatable fig2B ∧
    IsBifurcatable fig2C ∧
    (∃ v : InternalNode fig2A,
      (subtreeAt fig2A v).numLeaves = 6 ∧ IsStrictBifurcatizationAt fig2A v fig2B) ∧
    (∃ v : InternalNode fig2B,
      (subtreeAt fig2B v).numLeaves = 11 ∧ IsStrictBifurcatizationAt fig2B v fig2C) ∧
    IsStrictBifurcatizationStep fig2A fig2B ∧
    IsStrictBifurcatizationStep fig2B fig2C := by
  have hA3 : IsAtMostRFurcating 3 fig2A := by
    simp [fig2A, fig2AChildren, fig2LeftChildrenA, ReducedPlanarTree.corolla_def,
      isAtMostRFurcating_node, Fin.forall_fin_succ]
  have hA11 : fig2A.numLeaves = 11 := by
    simp [fig2A, fig2AChildren, fig2LeftChildrenA, ReducedPlanarTree.corolla_def,
      ReducedPlanarTree.numLeaves_node, Fin.sum_univ_succ]
  have hfig2A : ReducedPlanarTree.node 1 fig2AChildren = fig2A := by rw [fig2A]
  have hfig2A0 : ReducedPlanarTree.node 1 fig2LeftChildrenA = fig2AChildren 0 := by
    simp [fig2AChildren]
  let v1 : InternalNode fig2A :=
    (castNode hfig2A).1
      (nodeChild fig2AChildren 0 ((castNode hfig2A0).1 (nodeRoot fig2LeftChildrenA)))
  have hv1_eq : v1 = Sum.inr ⟨0, Sum.inl ()⟩ := by
    dsimp only [v1]
    simp only [castNode, nodeChild, nodeRoot]
    rfl
  have hstep1 : IsStrictBifurcatizationAt fig2A v1 fig2B := by
    rw [hv1_eq]
    refine ⟨mergeTwoChildren fig2LeftChildrenA 1 2 (by decide),
      ⟨?_, 1, 2, by decide, ?_, ?_, rfl⟩, ?_⟩
    · simp [fig2LeftChildrenA, ReducedPlanarTree.corolla_def, nonLeafChildCount_def,
        List.ofFn_succ]
    · simp [fig2LeftChildrenA, ReducedPlanarTree.corolla_def]
    · simp [fig2LeftChildrenA, ReducedPlanarTree.corolla_def]
    · rw [fig2B]
      refine congrArg (ReducedPlanarTree.node 1) (funext fun j ↦ ?_)
      fin_cases j <;> rfl
  have subtreeAt_castNode : ∀ {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂) (u : InternalNode t₁),
      subtreeAt t₂ ((castNode h).1 u) = subtreeAt t₁ u := by
    intro t₁ t₂ h u; subst h; rfl
  have hsub1 : (subtreeAt fig2A v1).numLeaves = 6 := by
    dsimp only [v1]
    rw [subtreeAt_castNode hfig2A, nodeChild_eq, subtreeAt_child, subtreeAt_castNode hfig2A0,
      nodeRoot_eq, subtreeAt_root]
    simp [fig2LeftChildrenA, ReducedPlanarTree.corolla_def, ReducedPlanarTree.numLeaves_node]
  let v2 : InternalNode fig2B := rootOfNonLeaf fig2B (by rw [fig2B]; simp)
  have hstep2 : IsStrictBifurcatizationAt fig2B v2 fig2C := by
    change IsStrictBifurcatizationAt (.node 1 fig2BChildren) (.inl ()) fig2C
    refine ⟨?_, 1, 2, by decide, ?_, ?_, rfl⟩
    · simp [fig2BChildren, mergeTwoChildren, ReducedPlanarTree.corolla_def, nonLeafChildCount_def,
        List.ofFn_succ]
    · simp [fig2BChildren, ReducedPlanarTree.corolla_def]
    · simp [fig2BChildren, ReducedPlanarTree.corolla_def]
  have hB11 : fig2B.numLeaves = 11 :=
    (strictBifurcatizationAt_stats (r := 3) (by decide) v1 hstep1).1.trans hA11
  have hB3 : IsAtMostRFurcating 3 fig2B :=
    (strictBifurcatizationAt_stats (r := 3) (by decide) v1 hstep1).2.2 hA3
  have hC11 : fig2C.numLeaves = 11 :=
    (strictBifurcatizationAt_stats (r := 3) (by decide) v2 hstep2).1.trans hB11
  have hC3 : IsAtMostRFurcating 3 fig2C :=
    (strictBifurcatizationAt_stats (r := 3) (by decide) v2 hstep2).2.2 hB3
  have hsub2 : (subtreeAt fig2B v2).numLeaves = 11 := by
    change (subtreeAt (.node 1 fig2BChildren) (.inl ())).numLeaves = 11
    rw [subtreeAt_root]
    exact hB11
  refine ⟨hA3, hB3, hC3, hA11, hB11, hC11, ?_, ?_, ?_,
    ⟨v1, hsub1, hstep1⟩, ⟨v2, hsub2, hstep2⟩, ⟨v1, hstep1⟩, ⟨v2, hstep2⟩⟩
  · simp [fig2A, fig2AChildren, fig2LeftChildrenA, ReducedPlanarTree.corolla_def,
      isBifurcatable_node, nonLeafChildCount_def, List.ofFn_succ, Fin.forall_fin_succ]
  · simp [fig2B, fig2BChildren, mergeTwoChildren, mergedChildVec,
      fig2LeftChildrenA, ReducedPlanarTree.corolla_def, isBifurcatable_node,
      nonLeafChildCount_def, List.ofFn_succ, Fin.forall_fin_succ]
  · simp [fig2C, fig2BChildren, mergeTwoChildren, mergedChildVec, otherChildrenList, List.finRange,
      fig2LeftChildrenA, ReducedPlanarTree.corolla_def, isBifurcatable_node, isBifurcatable_leaf,
      nonLeafChildCount_def, List.ofFn_succ, Fin.forall_fin_succ]

end Papers.arxiv_2511_16799
