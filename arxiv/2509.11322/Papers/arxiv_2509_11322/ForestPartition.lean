module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.TreeCentroid
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forest Partition Trees and Logarithmic-Separator Partitions

This module proves the forest partition-tree theorem (`Lemma partitionlemma5`,
`multi-op.tex:36-43`) and its multi-part corollary (`Lemma partitionlemma4`,
`prelims.tex:191-198`), together with a star-graph counterexample showing why the separator `S_i`
must be allowed to intersect `V_i` (separating `V_i \ S_i` from `V \ (V_i ∪ S_i)`).

## Main definitions

* `Papers.«arxiv-2509.11322».PartitionTree`: binary partition tree over a finite vertex set.

## Main results

* `forest_partition_tree`: logarithmic-separator partition tree (`Lemma partitionlemma5`).
* `forest_partition`: logarithmic-separator `p`-part forest partition (`Lemma partitionlemma4`).
* `star_counterexample_literal_edge_separator`: star-graph witness for `V_i \ S_i`.
-/

public section

namespace Papers.arxiv_2509_11322

open Finset

/-- A binary partition tree over a finite vertex set `V` (`multi-op.tex:34-43`). Each node
carries a subset `V_α ⊆ V`, and each internal node partitions its set into its two children. -/
inductive PartitionTree (V : Type*) where
  | leaf (verts : Finset V) : PartitionTree V
  | node (verts : Finset V) (left right : PartitionTree V) : PartitionTree V

/-- The vertex subset labelling the root of a partition tree. -/
@[expose] def PartitionTree.rootVerts {V : Type*} : PartitionTree V → Finset V
  | .leaf vs => vs
  | .node vs _ _ => vs

/-- Number of leaves in a partition tree. -/
@[expose] def PartitionTree.numLeaves {V : Type*} : PartitionTree V → ℕ
  | .leaf _ => 1
  | .node _ l r => l.numLeaves + r.numLeaves

/-- List of vertex subsets labelling all leaves of a partition tree. -/
@[expose] def PartitionTree.leaves {V : Type*} : PartitionTree V → List (Finset V)
  | .leaf vs => [vs]
  | .node _ l r => l.leaves ++ r.leaves

/-- List of vertex subsets labelling all nodes (internal and leaf) of a partition tree. -/
@[expose] def PartitionTree.allNodes {V : Type*} : PartitionTree V → List (Finset V)
  | .leaf vs => [vs]
  | .node vs l r => vs :: (l.allNodes ++ r.allNodes)

/-- A partition tree is valid for `V` if every internal node disjointly partitions its vertex set
into its two children. -/
@[expose] def PartitionTree.IsValid {V : Type*} [Fintype V] [DecidableEq V] :
    PartitionTree V → Prop
  | .leaf _ => True
  | .node vs l r =>
      Disjoint l.rootVerts r.rootVerts ∧ l.rootVerts ∪ r.rootVerts = vs ∧
      l.IsValid ∧ r.IsValid

lemma PartitionTree.leaves_length {V : Type*} (T : PartitionTree V) :
    T.leaves.length = T.numLeaves := by
  induction T with
  | leaf _ => rfl
  | node _ l r ihl ihr => simp [leaves, numLeaves, ihl, ihr]

@[simp] lemma PartitionTree.rootVerts_leaf {V : Type*} (vs : Finset V) :
    (PartitionTree.leaf vs).rootVerts = vs := rfl

@[simp] lemma PartitionTree.rootVerts_node {V : Type*} (vs : Finset V)
    (l r : PartitionTree V) : (PartitionTree.node vs l r).rootVerts = vs := rfl

@[simp] lemma PartitionTree.leaves_leaf {V : Type*} (vs : Finset V) :
    (PartitionTree.leaf vs).leaves = [vs] := rfl

@[simp] lemma PartitionTree.leaves_node {V : Type*} (vs : Finset V)
    (l r : PartitionTree V) : (PartitionTree.node vs l r).leaves = l.leaves ++ r.leaves := rfl

@[simp] lemma PartitionTree.allNodes_leaf {V : Type*} (vs : Finset V) :
    (PartitionTree.leaf vs).allNodes = [vs] := rfl

@[simp] lemma PartitionTree.allNodes_node {V : Type*} (vs : Finset V)
    (l r : PartitionTree V) :
    (PartitionTree.node vs l r).allNodes = vs :: (l.allNodes ++ r.allNodes) := rfl

lemma PartitionTree.isValid_leaf {V : Type*} [Fintype V] [DecidableEq V] (vs : Finset V) :
    (PartitionTree.leaf vs).IsValid ↔ True := Iff.rfl

lemma PartitionTree.isValid_node {V : Type*} [Fintype V] [DecidableEq V] (vs : Finset V)
    (l r : PartitionTree V) :
    (PartitionTree.node vs l r).IsValid ↔
      Disjoint l.rootVerts r.rootVerts ∧ l.rootVerts ∪ r.rootVerts = vs ∧
        l.IsValid ∧ r.IsValid := Iff.rfl

private abbrev NodeRec (V : Type*) := Finset V × Finset V × Finset V × Finset V × ℕ

/-- Internal augmented partition tree maintaining `(V_α, W_α, U_α, S_α, depth_α)` as in
`multi-op.tex:67-101`. -/
private inductive AugTree (V : Type*) where
  | leaf (verts W U S : Finset V) (depth : ℕ) : AugTree V
  | node (verts W U S : Finset V) (depth : ℕ) (left right : AugTree V) : AugTree V

private def AugTree.toPartitionTree {V : Type*} : AugTree V → PartitionTree V
  | .leaf vs _ _ _ _ => .leaf vs
  | .node vs _ _ _ _ l r => .node vs l.toPartitionTree r.toPartitionTree

private def AugTree.rootV {V : Type*} : AugTree V → Finset V
  | .leaf vs _ _ _ _ => vs
  | .node vs _ _ _ _ _ _ => vs

private lemma AugTree.toPartitionTree_rootVerts {V : Type*} (T : AugTree V) :
    T.toPartitionTree.rootVerts = T.rootV := by
  cases T <;> rfl

private def AugTree.leafData {V : Type*} : AugTree V → List (NodeRec V)
  | .leaf vs W U S d => [(vs, W, U, S, d)]
  | .node _ _ _ _ _ l r => l.leafData ++ r.leafData

private def AugTree.nodeData {V : Type*} : AugTree V → List (NodeRec V)
  | .leaf vs W U S d => [(vs, W, U, S, d)]
  | .node vs W U S d l r => (vs, W, U, S, d) :: (l.nodeData ++ r.nodeData)

private lemma AugTree.toPartitionTree_leaves {V : Type*} (T : AugTree V) :
    T.toPartitionTree.leaves = T.leafData.map (·.1) := by
  induction T with
  | leaf _ _ _ _ _ => rfl
  | node _ _ _ _ _ l r ihl ihr => simp [toPartitionTree, leafData, ihl, ihr]

private lemma AugTree.toPartitionTree_allNodes {V : Type*} (T : AugTree V) :
    T.toPartitionTree.allNodes = T.nodeData.map (·.1) := by
  induction T with
  | leaf _ _ _ _ _ => rfl
  | node _ _ _ _ _ l r ihl ihr =>
    simp [toPartitionTree, nodeData, ihl, ihr]

private def AugTree.Inv {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (V' : Finset V) (T : AugTree V) : Prop :=
  T.rootV = Finset.univ ∧
  T.toPartitionTree.IsValid ∧
  (∀ β ∈ T.leafData, ∀ γ ∈ T.leafData, (V' ∩ β.1).card ≤ 3 * (V' ∩ γ.1).card) ∧
  (∀ x ∈ T.nodeData,
    Disjoint x.2.1 x.2.2.1 ∧
    x.2.1 ∪ x.2.2.1 = x.1 ∧
    x.2.2.1 ⊆ x.2.2.2.1 ∧
    x.2.2.2.1.card ≤ 16 * x.2.2.2.2 ∧
    (3 : ℝ) ^ x.2.2.2.2 * ((V' ∩ x.1).card : ℝ) ≤ (2 : ℝ) ^ x.2.2.2.2 * (V'.card : ℝ) ∧
    (x.2.2.2.2 = 0 ∨ (3 : ℝ) ^ (x.2.2.2.2 - 1) ≤ (V'.card : ℝ) * (2 : ℝ) ^ (x.2.2.2.2 - 1)) ∧
    ∀ a ∈ x.1 \ x.2.2.2.1, ∀ b ∈ Finset.univ \ (x.1 ∪ x.2.2.2.1), ¬ F.Adj a b)

private def AugTree.splitLeaf {V : Type*} (T : AugTree V) (idx : ℕ)
    (lNew rNew : NodeRec V) : AugTree V :=
  match T with
  | .leaf vs W U S d =>
    if idx = 0 then
      .node vs W U S d
        (.leaf lNew.1 lNew.2.1 lNew.2.2.1 lNew.2.2.2.1 lNew.2.2.2.2)
        (.leaf rNew.1 rNew.2.1 rNew.2.2.1 rNew.2.2.2.1 rNew.2.2.2.2)
    else .leaf vs W U S d
  | .node vs W U S d l r =>
    if idx < l.leafData.length then
      .node vs W U S d (l.splitLeaf idx lNew rNew) r
    else
      .node vs W U S d l (r.splitLeaf (idx - l.leafData.length) lNew rNew)

private lemma AugTree.splitLeaf_rootV {V : Type*} (T : AugTree V) (idx : ℕ)
    (lNew rNew : NodeRec V) : (T.splitLeaf idx lNew rNew).rootV = T.rootV := by
  cases T with
  | leaf _ _ _ _ _ => simp only [splitLeaf]; split_ifs <;> rfl
  | node _ _ _ _ _ _ _ => simp only [splitLeaf]; split_ifs <;> rfl

private lemma AugTree.splitLeaf_leafData_length {V : Type*} (T : AugTree V) {idx : ℕ}
    (hidx : idx < T.leafData.length) (lNew rNew : NodeRec V) :
    (T.splitLeaf idx lNew rNew).leafData.length = T.leafData.length + 1 := by
  induction T generalizing idx with
  | leaf _ _ _ _ _ =>
    have h0 : idx = 0 := by simp [leafData] at hidx; omega
    simp [splitLeaf, h0, leafData]
  | node _ _ _ _ _ l r ihl ihr =>
    simp only [leafData, List.length_append] at hidx
    simp only [splitLeaf]
    split_ifs with hlt
    · simp only [leafData, List.length_append, ihl hlt]; omega
    · have hidx' : idx - l.leafData.length < r.leafData.length := by omega
      simp only [leafData, List.length_append, ihr hidx']; omega

private lemma AugTree.splitLeaf_mem_leafData {V : Type*} (T : AugTree V) {idx : ℕ}
    (hidx : idx < T.leafData.length) (lNew rNew x : NodeRec V) :
    x ∈ (T.splitLeaf idx lNew rNew).leafData →
      x = lNew ∨ x = rNew ∨ x ∈ T.leafData := by
  induction T generalizing idx with
  | leaf _ _ _ _ _ =>
    have h0 : idx = 0 := by simp [leafData] at hidx; omega
    simp only [splitLeaf, h0, ↓reduceIte, leafData, List.mem_append, List.mem_singleton]
    rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | node _ _ _ _ _ l r ihl ihr =>
    simp only [leafData, List.length_append] at hidx
    simp only [splitLeaf]
    split_ifs with hlt
    · simp only [leafData, List.mem_append]
      rintro (hx | hx)
      · rcases ihl hlt hx with rfl | rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl hx'))
      · exact Or.inr (Or.inr (Or.inr hx))
    · simp only [leafData, List.mem_append]
      rintro (hx | hx)
      · exact Or.inr (Or.inr (Or.inl hx))
      · rcases ihr (by omega) hx with rfl | rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr hx'))

private lemma AugTree.splitLeaf_mem_nodeData {V : Type*} (T : AugTree V) {idx : ℕ}
    (hidx : idx < T.leafData.length) (lNew rNew x : NodeRec V) :
    x ∈ (T.splitLeaf idx lNew rNew).nodeData →
      x = lNew ∨ x = rNew ∨ x ∈ T.nodeData := by
  induction T generalizing idx with
  | leaf _ _ _ _ _ =>
    have h0 : idx = 0 := by simp [leafData] at hidx; omega
    simp only [splitLeaf, h0, ↓reduceIte, nodeData, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false]
    rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  | node _ _ _ _ _ l r ihl ihr =>
    simp only [leafData, List.length_append] at hidx
    simp only [splitLeaf]
    split_ifs with hlt
    · simp only [nodeData, List.mem_cons, List.mem_append]
      rintro (rfl | hx | hx)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases ihl hlt hx with rfl | rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl hx')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
    · simp only [nodeData, List.mem_cons, List.mem_append]
      rintro (rfl | hx | hx)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
      · rcases ihr (by omega) hx with rfl | rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr hx')))

private lemma AugTree.splitLeaf_isValid {V : Type*} [Fintype V] [DecidableEq V]
    (T : AugTree V) {idx : ℕ} (hidx : idx < T.leafData.length)
    (lNew rNew : NodeRec V) (hV : T.toPartitionTree.IsValid)
    (hdisj : Disjoint lNew.1 rNew.1)
    (hunion : lNew.1 ∪ rNew.1 = T.leafData[idx].1) :
    (T.splitLeaf idx lNew rNew).toPartitionTree.IsValid := by
  induction T generalizing idx with
  | leaf vs W U S d =>
    have h0 : idx = 0 := by simp [leafData] at hidx; omega
    subst h0
    exact ⟨hdisj, hunion, trivial, trivial⟩
  | node vs W U S d l r ihl ihr =>
    obtain ⟨hd, hu, hvl, hvr⟩ := hV
    rw [toPartitionTree_rootVerts, toPartitionTree_rootVerts] at hd hu
    simp only [splitLeaf]
    split_ifs with hlt
    · simp only [toPartitionTree, PartitionTree.IsValid, toPartitionTree_rootVerts, splitLeaf_rootV]
      refine ⟨hd, hu, ihl hlt hvl ?_, hvr⟩
      simpa [leafData, List.getElem_append_left hlt] using hunion
    · simp only [toPartitionTree, PartitionTree.IsValid, toPartitionTree_rootVerts, splitLeaf_rootV]
      have hidx' : idx - l.leafData.length < r.leafData.length := by
        simp only [leafData, List.length_append] at hidx; omega
      refine ⟨hd, hu, hvl, ihr hidx' hvr ?_⟩
      simpa [leafData, List.getElem_append_right (Nat.le_of_not_lt hlt)] using hunion

private lemma AugTree.leafData_sub_nodeData {V : Type*} (T : AugTree V)
    {x : NodeRec V} (hx : x ∈ T.leafData) : x ∈ T.nodeData := by
  induction T with
  | leaf _ _ _ _ _ => exact hx
  | node _ _ _ _ _ l r ihl ihr =>
    simp only [leafData, List.mem_append] at hx
    simp only [nodeData, List.mem_cons, List.mem_append]
    rcases hx with h | h
    · exact Or.inr (Or.inl (ihl h))
    · exact Or.inr (Or.inr (ihr h))

private lemma PartitionTree.sum_leaves_inter_card {V : Type*} [Fintype V] [DecidableEq V]
    (T : PartitionTree V) (hV : T.IsValid) (V' : Finset V) :
    (T.leaves.map fun vs => (V' ∩ vs).card).sum = (V' ∩ T.rootVerts).card := by
  induction T with
  | leaf vs => simp [leaves, rootVerts]
  | node vs l r ihl ihr =>
    obtain ⟨hd, hu, hvl, hvr⟩ := hV
    simp only [leaves, List.map_append, List.sum_append, ihl hvl, ihr hvr]
    change (V' ∩ l.rootVerts).card + (V' ∩ r.rootVerts).card = (V' ∩ vs).card
    rw [← hu, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
        Finset.inter_subset_right hd)]

private lemma exists_finset_partition_inter_card {V : Type*} [DecidableEq V]
    (Z V' : Finset V) (k : ℕ) (hk : k ≤ (V' ∩ Z).card) :
    ∃ Z₀ Z₁ : Finset V, Disjoint Z₀ Z₁ ∧ Z₀ ∪ Z₁ = Z ∧ (V' ∩ Z₀).card = k := by
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hk
  refine ⟨S, Z \ S, Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset (hS_sub.trans Finset.inter_subset_right), ?_⟩
  have heq : V' ∩ S = S := Finset.inter_eq_right.mpr (hS_sub.trans Finset.inter_subset_left)
  rw [heq, hS_card]

/-- **Forest Partition Tree** (`Lemma partitionlemma5`, `multi-op.tex:36-43`): for any forest `F`
on a finite type `V`, any `V' ⊆ V`, and `1 ≤ p ≤ |V'|`, there exists a valid binary partition tree
`T` of `V` with `p` leaves such that:
1. every leaf subset `V_α` satisfies `|V'| / (3p) ≤ |V' ∩ V_α| ≤ 3|V'| / p`, and
2. every node `V_α` of `T` has a separator `S_α` of size `≤ 32 * Nat.log 2 |V'| + 48` separating
   `V_α \ S_α` from `V \ (V_α ∪ S_α)` (no edge joins `V_α \ S_α` and `V \ (V_α ∪ S_α)`). -/
theorem forest_partition_tree {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (V' : Finset V) (p : ℕ)
    (hp1 : 1 ≤ p) (hpp : p ≤ V'.card) :
    ∃ T : PartitionTree V,
      T.rootVerts = Finset.univ ∧
      T.IsValid ∧
      T.numLeaves = p ∧
      (∀ vs ∈ T.leaves,
        (V'.card : ℝ) / (3 * (p : ℝ)) ≤ ((V' ∩ vs).card : ℝ) ∧
        ((V' ∩ vs).card : ℝ) ≤ 3 * (V'.card : ℝ) / (p : ℝ)) ∧
      (∀ vs ∈ T.allNodes, ∃ S : Finset V,
        S.card ≤ 32 * Nat.log 2 V'.card + 48 ∧
        ∀ a ∈ vs \ S, ∀ b ∈ Finset.univ \ (vs ∪ S), ¬ F.Adj a b) := by
  classical
  have hex_aug : ∀ q : ℕ, 1 ≤ q → q ≤ V'.card →
      ∃ T : AugTree V, T.leafData.length = q ∧ T.Inv F V' := by
    intro q
    induction q with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hmV
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · refine ⟨.leaf Finset.univ Finset.univ ∅ ∅ 0, rfl, rfl, trivial, ?_, ?_⟩
        · intro β hβ γ hγ
          simp only [AugTree.leafData, List.mem_singleton] at hβ hγ
          subst hβ; subst hγ; omega
        · intro x hx
          simp only [AugTree.nodeData, List.mem_singleton] at hx
          subst hx
          refine ⟨Finset.disjoint_empty_right _, Finset.union_empty _, Finset.empty_subset _,
            by simp, by simp, Or.inl rfl, fun a _ b hb => by simp at hb⟩
      · obtain ⟨T, hTlen, hTinv⟩ := ih hmpos (by omega)
        obtain ⟨hroot, hvalid, hbal, hnodes⟩ := hTinv
        have hm_pos : 0 < T.leafData.length := by omega
        obtain ⟨iMax, _, hiMax⟩ := Finset.univ.exists_max_image
          (fun i : Fin T.leafData.length => (V' ∩ T.leafData[i.val].1).card)
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm_pos))
        let α := T.leafData[iMax.val]
        let Vα := α.1
        let Wα := α.2.1
        let Uα := α.2.2.1
        let Sα := α.2.2.2.1
        let dα := α.2.2.2.2
        have hα_mem : α ∈ T.leafData := List.getElem_mem iMax.isLt
        have hα_node := hnodes α (T.leafData_sub_nodeData hα_mem)
        obtain ⟨hWU_disj, hWU_union, hU_sub_S, hS_card, hdepth_ub, hdepth_lb, hsep_α⟩ := hα_node
        have hVα_ge2 : 2 ≤ (V' ∩ Vα).card := by
          have hsum_eq : (T.leafData.map fun x => (V' ∩ x.1).card).sum = V'.card := by
            have := T.toPartitionTree.sum_leaves_inter_card hvalid V'
            rw [T.toPartitionTree_leaves, List.map_map, T.toPartitionTree_rootVerts, hroot,
              Finset.inter_univ] at this
            exact this
          have hsum_le : (T.leafData.map fun x => (V' ∩ x.1).card).sum ≤
              T.leafData.length * (V' ∩ Vα).card := by
            have hle_each : ∀ x ∈ T.leafData.map (fun x => (V' ∩ x.1).card),
                x ≤ (V' ∩ Vα).card := by
              intro n hn
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
              exact hiMax ⟨j, hj⟩ (Finset.mem_univ _)
            calc (T.leafData.map fun x => (V' ∩ x.1).card).sum
                ≤ (T.leafData.map fun x => (V' ∩ x.1).card).length * (V' ∩ Vα).card :=
                  List.sum_le_length_nsmul _ _ hle_each
              _ = T.leafData.length * (V' ∩ Vα).card := by simp
          rw [hsum_eq, hTlen] at hsum_le
          by_contra hlt2
          have hle1 : (V' ∩ Vα).card ≤ 1 := by omega
          have : m + 1 ≤ m * 1 := by nlinarith
          omega
        let F_W : SimpleGraph {v : V // v ∈ Wα} := F.induce (Wα : Set V)
        have hF_W : F_W.IsAcyclic := fun _ p hp =>
          hF (p.map (SimpleGraph.Embedding.induce (G := F) (Wα : Set V)).toHom)
            (hp.map (SimpleGraph.Embedding.induce (G := F) (Wα : Set V)).injective)
        let V'_W : Finset {v : V // v ∈ Wα} := Finset.univ.filter fun v => v.val ∈ V'
        obtain ⟨A', B', C', hAB', hAC', hBC', hunion', hC'_card, _, _, hV'A', hV'B', hnoedge'⟩ :=
          forest_two_weight_separator F_W hF_W V'_W
        let A : Finset V := A'.image Subtype.val
        let B : Finset V := B'.image Subtype.val
        let C : Finset V := C'.image Subtype.val
        have hA_sub : A ⊆ Wα := fun x hx => by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.property
        have hB_sub : B ⊆ Wα := fun x hx => by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.property
        have hdisj_img : ∀ X Y : Finset {v : V // v ∈ Wα}, Disjoint X Y →
            Disjoint (X.image Subtype.val) (Y.image Subtype.val) := by
          intro X Y hXY
          refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hx2
          exact Finset.disjoint_left.mp hXY ha (Subtype.ext hab.symm ▸ hb)
        have hAB : Disjoint A B := hdisj_img A' B' hAB'
        have hAC : Disjoint A C := hdisj_img A' C' hAC'
        have hBC : Disjoint B C := hdisj_img B' C' hBC'
        have hABC_union : A ∪ B ∪ C = Wα := by
          ext x
          simp only [Finset.mem_union, A, B, C, Finset.mem_image]
          constructor
          · rintro ((⟨y, _, rfl⟩ | ⟨y, _, rfl⟩) | ⟨y, _, rfl⟩) <;> exact y.property
          · intro hx
            have hmem : (⟨x, hx⟩ : {v : V // v ∈ Wα}) ∈ A' ∪ B' ∪ C' := by
              rw [hunion']; exact Finset.mem_univ _
            simp only [Finset.mem_union] at hmem
            rcases hmem with (h1 | h2) | h3
            · exact Or.inl (Or.inl ⟨⟨x, hx⟩, h1, rfl⟩)
            · exact Or.inl (Or.inr ⟨⟨x, hx⟩, h2, rfl⟩)
            · exact Or.inr ⟨⟨x, hx⟩, h3, rfl⟩
        have hC_card : C.card ≤ 16 := Finset.card_image_le.trans hC'_card
        have hV'W_card : V'_W.card = (V' ∩ Wα).card := by
          refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, x.property⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro x hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            exact ⟨⟨x, hx2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, rfl⟩
        have hV'A_card : (V' ∩ A).card = (V'_W ∩ A').card := by
          symm
          refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
            exact Finset.mem_inter.mpr
              ⟨(Finset.mem_filter.mp h1).2, Finset.mem_image.mpr ⟨x, h2, rfl⟩⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro x hx
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
            exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, hy⟩, rfl⟩
        have hV'B_card : (V' ∩ B).card = (V'_W ∩ B').card := by
          symm
          refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
            exact Finset.mem_inter.mpr
              ⟨(Finset.mem_filter.mp h1).2, Finset.mem_image.mpr ⟨x, h2, rfl⟩⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro x hx
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
            exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, hy⟩, rfl⟩
        have hWU_union' : Wα ∪ Uα = Vα := hWU_union
        have hV'W_le : (V' ∩ Wα).card ≤ (V' ∩ Vα).card :=
          Finset.card_le_card
            (Finset.inter_subset_inter_left (hWU_union' ▸ Finset.subset_union_left))
        have ha_le : 3 * (V' ∩ A).card ≤ 2 * (V' ∩ Vα).card := by
          have : ((V' ∩ A).card : ℝ) ≤ 2 * ((V' ∩ Vα).card : ℝ) / 3 := by
            rw [hV'A_card]
            calc ((V'_W ∩ A').card : ℝ) ≤ 2 * (V'_W.card : ℝ) / 3 := hV'A'
              _ = 2 * ((V' ∩ Wα).card : ℝ) / 3 := by rw [hV'W_card]
              _ ≤ 2 * ((V' ∩ Vα).card : ℝ) / 3 := by
                  have : ((V' ∩ Wα).card : ℝ) ≤ ((V' ∩ Vα).card : ℝ) := by exact_mod_cast hV'W_le
                  linarith
          have h3 : (3 * (V' ∩ A).card : ℝ) ≤ (2 * (V' ∩ Vα).card : ℝ) := by linarith
          exact_mod_cast h3
        have hb_le : 3 * (V' ∩ B).card ≤ 2 * (V' ∩ Vα).card := by
          have : ((V' ∩ B).card : ℝ) ≤ 2 * ((V' ∩ Vα).card : ℝ) / 3 := by
            rw [hV'B_card]
            calc ((V'_W ∩ B').card : ℝ) ≤ 2 * (V'_W.card : ℝ) / 3 := hV'B'
              _ = 2 * ((V' ∩ Wα).card : ℝ) / 3 := by rw [hV'W_card]
              _ ≤ 2 * ((V' ∩ Vα).card : ℝ) / 3 := by
                  have : ((V' ∩ Wα).card : ℝ) ≤ ((V' ∩ Vα).card : ℝ) := by exact_mod_cast hV'W_le
                  linarith
          have h3 : (3 * (V' ∩ B).card : ℝ) ≤ (2 * (V' ∩ Vα).card : ℝ) := by linarith
          exact_mod_cast h3
        let Z : Finset V := Uα ∪ C
        have hdisj_AZ : Disjoint A Z :=
          Finset.disjoint_union_right.mpr ⟨Disjoint.mono_left hA_sub hWU_disj, hAC⟩
        have hdisj_BZ : Disjoint B Z :=
          Finset.disjoint_union_right.mpr ⟨Disjoint.mono_left hB_sub hWU_disj, hBC⟩
        have hABZ_union : A ∪ B ∪ Z = Vα := by
          rw [← hWU_union', ← hABC_union]
          ext x
          simp only [Z, Finset.mem_union]
          constructor
          · rintro ((h | h) | (h | h))
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          · rintro (((h | h) | h) | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
        have hcard_ABZ : (V' ∩ A).card + (V' ∩ B).card + (V' ∩ Z).card = (V' ∩ Vα).card := by
          have h1 : V' ∩ Vα = (V' ∩ (A ∪ B)) ∪ (V' ∩ Z) := by
            rw [← hABZ_union, Finset.inter_union_distrib_left]
          have h2 : V' ∩ (A ∪ B) = (V' ∩ A) ∪ (V' ∩ B) := Finset.inter_union_distrib_left _ _ _
          rw [h1, Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
            Finset.inter_subset_right (Finset.disjoint_union_left.mpr ⟨hdisj_AZ, hdisj_BZ⟩)),
            h2, Finset.card_union_of_disjoint
              (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAB)]
        let t := 2 * (V' ∩ Vα).card / 3
        let k0 := min (V' ∩ Z).card (t - (V' ∩ A).card)
        obtain ⟨U₀, U₁, hU01_disj, hU01_union, hU0_card⟩ :=
          exists_finset_partition_inter_card Z V' k0 (min_le_left _ _)
        have hU1_card : (V' ∩ U₁).card = (V' ∩ Z).card - k0 := by
          have : (V' ∩ U₀).card + (V' ∩ U₁).card = (V' ∩ Z).card := by
            rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
              Finset.inter_subset_right hU01_disj), ← Finset.inter_union_distrib_left, hU01_union]
          omega
        let V₀ := A ∪ U₀
        let V₁ := B ∪ U₁
        let S_new := Sα ∪ C
        have hV0_card : (V' ∩ V₀).card = (V' ∩ A).card + k0 := by
          have hdisj : Disjoint A U₀ :=
            Disjoint.mono_right (hU01_union ▸ Finset.subset_union_left) hdisj_AZ
          rw [Finset.inter_union_distrib_left,
            Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
              Finset.inter_subset_right hdisj), hU0_card]
        have hV1_card : (V' ∩ V₁).card = (V' ∩ B).card + ((V' ∩ Z).card - k0) := by
          have hdisj : Disjoint B U₁ :=
            Disjoint.mono_right (hU01_union ▸ Finset.subset_union_right) hdisj_BZ
          rw [Finset.inter_union_distrib_left,
            Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
              Finset.inter_subset_right hdisj), hU1_card]
        have hV0_le : 3 * (V' ∩ V₀).card ≤ 2 * (V' ∩ Vα).card := by omega
        have hV1_le : 3 * (V' ∩ V₁).card ≤ 2 * (V' ∩ Vα).card := by omega
        have hV0_ge : (V' ∩ Vα).card ≤ 3 * (V' ∩ V₀).card := by omega
        have hV1_ge : (V' ∩ Vα).card ≤ 3 * (V' ∩ V₁).card := by omega
        have hV01_disj : Disjoint V₀ V₁ := by
          refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hAB, ?_⟩,
            Finset.disjoint_union_right.mpr ⟨?_, hU01_disj⟩⟩
          · exact Disjoint.mono_right (hU01_union ▸ Finset.subset_union_right) hdisj_AZ
          · exact (Disjoint.mono_right (hU01_union ▸ Finset.subset_union_left) hdisj_BZ).symm
        have hV01_union : V₀ ∪ V₁ = Vα := by
          rw [← hABZ_union, ← hU01_union]
          ext x
          simp only [V₀, V₁, Finset.mem_union]
          constructor
          · rintro ((h | h) | (h | h))
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h)
          · rintro ((h | h) | (h | h))
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h)
        have hsep_child (P Q : Finset V) (hPQ_sub : P ⊆ Wα)
            (hno : ∀ a ∈ P, ∀ b ∈ Q, ¬ F.Adj a b) (U_c : Finset V) (hUc_sub : U_c ⊆ Z)
            (hQ_eq : Wα \ (P ∪ C) ⊆ Q) :
            ∀ a ∈ (P ∪ U_c) \ S_new, ∀ b ∈ Finset.univ \ ((P ∪ U_c) ∪ S_new), ¬ F.Adj a b := by
          intro a ha b hb hab
          obtain ⟨haPU, haS⟩ := Finset.mem_sdiff.mp ha
          obtain ⟨_, hbS⟩ := Finset.mem_sdiff.mp hb
          have haSα : a ∉ Sα := fun h => haS (Finset.mem_union_left _ h)
          have haC : a ∉ C := fun h => haS (Finset.mem_union_right _ h)
          have hbPU : b ∉ P ∪ U_c := fun h => hbS (Finset.mem_union_left _ h)
          have hbSα : b ∉ Sα := fun h => hbS (Finset.mem_union_right _ (Finset.mem_union_left _ h))
          have hbC : b ∉ C := fun h => hbS (Finset.mem_union_right _ (Finset.mem_union_right _ h))
          have haP : a ∈ P := by
            rcases Finset.mem_union.mp haPU with hP | hU
            · exact hP
            · rcases Finset.mem_union.mp (hUc_sub hU) with hUα | hC'
              · exact absurd (hU_sub_S hUα) haSα
              · exact absurd hC' haC
          have ha_in_Vα : a ∈ Vα := hWU_union' ▸ Finset.mem_union_left _ (hPQ_sub haP)
          by_cases hbVα : b ∈ Vα
          · have hbWα : b ∈ Wα := by
              rw [← hWU_union'] at hbVα
              rcases Finset.mem_union.mp hbVα with hW | hU
              · exact hW
              · exact absurd (hU_sub_S hU) hbSα
            have hbP : b ∉ P := fun h => hbPU (Finset.mem_union_left _ h)
            have hbQ : b ∈ Q := hQ_eq (Finset.mem_sdiff.mpr ⟨hbWα,
              fun h => (Finset.mem_union.mp h).elim hbP hbC⟩)
            exact hno a haP b hbQ hab
          · exact hsep_α a (Finset.mem_sdiff.mpr ⟨ha_in_Vα, haSα⟩)
              b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun h => (Finset.mem_union.mp h).elim hbVα hbSα⟩) hab
        have hno_AB : ∀ a ∈ A, ∀ b ∈ B, ¬ F.Adj a b := by
          intro a ha b hb hab
          obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
          exact hnoedge' a' ha' b' hb' hab
        have hno_BA : ∀ a ∈ B, ∀ b ∈ A, ¬ F.Adj a b :=
          fun a ha b hb hab => hno_AB b hb a ha hab.symm
        let lNew : NodeRec V := (V₀, A, U₀, S_new, dα + 1)
        let rNew : NodeRec V := (V₁, B, U₁, S_new, dα + 1)
        let T' := T.splitLeaf iMax.val lNew rNew
        have hT'_len : T'.leafData.length = m + 1 := by
          rw [AugTree.splitLeaf_leafData_length T iMax.isLt, hTlen]
        have hdepth_lb_new : (3 : ℝ) ^ dα ≤ (V'.card : ℝ) * (2 : ℝ) ^ dα := by
          have hge1 : (1 : ℝ) ≤ ((V' ∩ Vα).card : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ (V' ∩ Vα).card)
          have h3pos : (0 : ℝ) < (3 : ℝ) ^ dα := by positivity
          nlinarith
        have hchild_inv (P U_c : Finset V) (hPU_disj : Disjoint P U_c) (hUc_sub : U_c ⊆ Z)
            (hcard_le : 3 * (V' ∩ (P ∪ U_c)).card ≤ 2 * (V' ∩ Vα).card)
            (hsep : ∀ a ∈ (P ∪ U_c) \ S_new, ∀ b ∈ Finset.univ \ ((P ∪ U_c) ∪ S_new), ¬ F.Adj a b) :
            Disjoint P U_c ∧ P ∪ U_c = P ∪ U_c ∧ U_c ⊆ S_new ∧
            S_new.card ≤ 16 * (dα + 1) ∧
            (3 : ℝ) ^ (dα + 1) * ((V' ∩ (P ∪ U_c)).card : ℝ) ≤
              (2 : ℝ) ^ (dα + 1) * (V'.card : ℝ) ∧
            (dα + 1 = 0 ∨ (3 : ℝ) ^ (dα + 1 - 1) ≤ (V'.card : ℝ) * (2 : ℝ) ^ (dα + 1 - 1)) ∧
            ∀ a ∈ (P ∪ U_c) \ S_new, ∀ b ∈ Finset.univ \ ((P ∪ U_c) ∪ S_new), ¬ F.Adj a b := by
          refine ⟨hPU_disj, rfl, ?_, ?_, ?_, Or.inr (by simpa using hdepth_lb_new), hsep⟩
          · intro x hx
            rcases Finset.mem_union.mp (hUc_sub hx) with hU | hC'
            · exact Finset.mem_union_left _ (hU_sub_S hU)
            · exact Finset.mem_union_right _ hC'
          · calc S_new.card ≤ Sα.card + C.card := Finset.card_union_le _ _
              _ ≤ 16 * dα + 16 := Nat.add_le_add hS_card hC_card
              _ = 16 * (dα + 1) := by ring
          · have hcast : (3 : ℝ) * ((V' ∩ (P ∪ U_c)).card : ℝ) ≤ 2 * ((V' ∩ Vα).card : ℝ) := by
              exact_mod_cast hcard_le
            calc (3 : ℝ) ^ (dα + 1) * ((V' ∩ (P ∪ U_c)).card : ℝ)
                = (3 : ℝ) ^ dα * ((3 : ℝ) * ((V' ∩ (P ∪ U_c)).card : ℝ)) := by ring
              _ ≤ (3 : ℝ) ^ dα * (2 * ((V' ∩ Vα).card : ℝ)) := by
                  have : (0 : ℝ) ≤ (3 : ℝ) ^ dα := by positivity
                  nlinarith
              _ = 2 * ((3 : ℝ) ^ dα * ((V' ∩ Vα).card : ℝ)) := by ring
              _ ≤ 2 * ((2 : ℝ) ^ dα * (V'.card : ℝ)) := by linarith
              _ = (2 : ℝ) ^ (dα + 1) * (V'.card : ℝ) := by ring
        refine ⟨T', hT'_len, ?_, ?_, ?_, ?_⟩
        · rw [AugTree.splitLeaf_rootV]; exact hroot
        · exact T.splitLeaf_isValid iMax.isLt lNew rNew hvalid hV01_disj hV01_union
        · intro β hβ γ hγ
          have hβ_le : (V' ∩ β.1).card ≤ (V' ∩ Vα).card := by
            rcases T.splitLeaf_mem_leafData iMax.isLt lNew rNew β hβ with rfl | rfl | hβ'
            · change (V' ∩ V₀).card ≤ (V' ∩ Vα).card; omega
            · change (V' ∩ V₁).card ≤ (V' ∩ Vα).card; omega
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hβ'
              exact hiMax ⟨j, hj⟩ (Finset.mem_univ _)
          rcases T.splitLeaf_mem_leafData iMax.isLt lNew rNew γ hγ with rfl | rfl | hγ'
          · exact hβ_le.trans hV0_ge
          · exact hβ_le.trans hV1_ge
          · exact hβ_le.trans (hbal α hα_mem γ hγ')
        · intro x hx
          rcases T.splitLeaf_mem_nodeData iMax.isLt lNew rNew x hx with rfl | rfl | hx'
          · exact hchild_inv A U₀
              (Disjoint.mono_right (hU01_union ▸ Finset.subset_union_left) hdisj_AZ)
              (hU01_union ▸ Finset.subset_union_left) hV0_le
              (hsep_child A B hA_sub hno_AB U₀ (hU01_union ▸ Finset.subset_union_left) (by
                intro z hz
                obtain ⟨hzW, hzAC⟩ := Finset.mem_sdiff.mp hz
                rw [← hABC_union] at hzW
                rcases Finset.mem_union.mp hzW with hAB' | hC'
                · rcases Finset.mem_union.mp hAB' with hA' | hB'
                  · exact absurd (Finset.mem_union_left _ hA') hzAC
                  · exact hB'
                · exact absurd (Finset.mem_union_right _ hC') hzAC))
          · exact hchild_inv B U₁
              (Disjoint.mono_right (hU01_union ▸ Finset.subset_union_right) hdisj_BZ)
              (hU01_union ▸ Finset.subset_union_right) hV1_le
              (hsep_child B A hB_sub hno_BA U₁ (hU01_union ▸ Finset.subset_union_right) (by
                intro z hz
                obtain ⟨hzW, hzBC⟩ := Finset.mem_sdiff.mp hz
                rw [← hABC_union] at hzW
                rcases Finset.mem_union.mp hzW with hAB' | hC'
                · rcases Finset.mem_union.mp hAB' with hA' | hB'
                  · exact hA'
                  · exact absurd (Finset.mem_union_left _ hB') hzBC
                · exact absurd (Finset.mem_union_right _ hC') hzBC))
          · exact hnodes x hx'
  obtain ⟨T, hTlen, hroot, hvalid, hbal, hnodes⟩ := hex_aug p hp1 hpp
  refine ⟨T.toPartitionTree, by rw [T.toPartitionTree_rootVerts, hroot], hvalid,
    by rw [← PartitionTree.leaves_length, T.toPartitionTree_leaves, List.length_map, hTlen],
    ?_, ?_⟩
  · intro vs hvs
    rw [T.toPartitionTree_leaves, List.mem_map] at hvs
    obtain ⟨β, hβ, rfl⟩ := hvs
    have hsum_eq : (T.leafData.map fun x => (V' ∩ x.1).card).sum = V'.card := by
      have := T.toPartitionTree.sum_leaves_inter_card hvalid V'
      rw [T.toPartitionTree_leaves, List.map_map, T.toPartitionTree_rootVerts, hroot,
        Finset.inter_univ] at this
      exact this
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo_nat : V'.card ≤ 3 * p * (V' ∩ β.1).card := by
      rw [← hsum_eq, ← hTlen]
      calc (T.leafData.map fun x => (V' ∩ x.1).card).sum
          ≤ (T.leafData.map fun x => (V' ∩ x.1).card).length * (3 * (V' ∩ β.1).card) :=
            List.sum_le_length_nsmul _ _ fun n hn => by
              obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hn
              exact hbal γ hγ β hβ
        _ = 3 * T.leafData.length * (V' ∩ β.1).card := by simp; ring
    have hhi_nat : p * (V' ∩ β.1).card ≤ 3 * V'.card := by
      rw [← hsum_eq, ← hTlen]
      have hmul3 : ∀ x ∈ T.leafData, (V' ∩ β.1).card ≤ 3 * (V' ∩ x.1).card := fun x hx =>
        hbal β hβ x hx
      have hsum3 : T.leafData.length * (V' ∩ β.1).card ≤
          (T.leafData.map fun x => 3 * (V' ∩ x.1).card).sum := by
        have : ∀ l : List (NodeRec V),
            (∀ x ∈ l, (V' ∩ β.1).card ≤ 3 * (V' ∩ x.1).card) →
            l.length * (V' ∩ β.1).card ≤ (l.map fun x => 3 * (V' ∩ x.1).card).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a tl ih =>
            intro hall
            have ha := hall a List.mem_cons_self
            have htl := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            nlinarith
        exact this T.leafData hmul3
      have hpull : (T.leafData.map fun x => 3 * (V' ∩ x.1).card).sum =
          3 * (T.leafData.map fun x => (V' ∩ x.1).card).sum := by
        induction T.leafData with
        | nil => simp
        | cons a tl ih => simp [ih, mul_add]
      omega
    constructor
    · rw [div_le_iff₀ (by positivity)]
      have : (V'.card : ℝ) ≤ (3 * p * (V' ∩ β.1).card : ℝ) := by exact_mod_cast hlo_nat
      linarith
    · rw [le_div_iff₀ hp_pos]
      have : (p * (V' ∩ β.1).card : ℝ) ≤ (3 * V'.card : ℝ) := by exact_mod_cast hhi_nat
      linarith
  · intro vs hvs
    rw [T.toPartitionTree_allNodes, List.mem_map] at hvs
    obtain ⟨x, hx, rfl⟩ := hvs
    obtain ⟨_, _, _, hS_card, _, hdepth_lb, hsep⟩ := hnodes x hx
    refine ⟨x.2.2.2.1, ?_, hsep⟩
    have hd_bound : x.2.2.2.2 ≤ 2 * Nat.log 2 V'.card + 3 := by
      rcases hdepth_lb with h0 | hpow
      · omega
      · let k := x.2.2.2.2 - 1
        have hV'_lt : (V'.card : ℝ) < (2 : ℝ) ^ (Nat.log 2 V'.card + 1) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) V'.card
          exact_mod_cast this
        by_contra hgt
        have hk_ge : 2 * (Nat.log 2 V'.card + 1) ≤ k := by omega
        have hstep : (2 : ℝ) ^ (Nat.log 2 V'.card + 1) ≤ ((3 : ℝ) / 2) ^ k := by
          calc (2 : ℝ) ^ (Nat.log 2 V'.card + 1)
              ≤ ((9 : ℝ) / 4) ^ (Nat.log 2 V'.card + 1) := by gcongr; norm_num
            _ = (((3 : ℝ) / 2) ^ 2) ^ (Nat.log 2 V'.card + 1) := by norm_num
            _ = ((3 : ℝ) / 2) ^ (2 * (Nat.log 2 V'.card + 1)) := by rw [pow_mul]
            _ ≤ ((3 : ℝ) / 2) ^ k := pow_le_pow_right₀ (by norm_num) hk_ge
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hdiv : ((3 : ℝ) / 2) ^ k ≤ (V'.card : ℝ) := by
          rw [div_pow, div_le_iff₀ h2pos]
          exact hpow
        linarith
    omega

/-- **Multi-part forest partition** (`Lemma partitionlemma4`, `prelims.tex:191-198`, direct
corollary of `forest_partition_tree`): partitions `V` into `p` pairwise disjoint sets
`V_1, ..., V_p` with `|V'| / (3p) ≤ |V' ∩ V_i| ≤ 3|V'| / p` and separators `S_i` of size
`O(log |V'|)` separating `V_i \ S_i` from `V \ (V_i ∪ S_i)`. -/
theorem forest_partition {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (V' : Finset V) (p : ℕ)
    (hp1 : 1 ≤ p) (hpp : p ≤ V'.card) :
    ∃ (part : Fin p → Finset V) (sep : Fin p → Finset V),
      (∀ i j : Fin p, i ≠ j → Disjoint (part i) (part j)) ∧
      Finset.univ.biUnion part = Finset.univ ∧
      (∀ i : Fin p,
        (V'.card : ℝ) / (3 * (p : ℝ)) ≤ ((V' ∩ part i).card : ℝ) ∧
        ((V' ∩ part i).card : ℝ) ≤ 3 * (V'.card : ℝ) / (p : ℝ)) ∧
      (∀ i : Fin p,
        (sep i).card ≤ 32 * Nat.log 2 V'.card + 48 ∧
        ∀ a ∈ part i \ sep i, ∀ b ∈ Finset.univ \ (part i ∪ sep i), ¬ F.Adj a b) := by
  classical
  obtain ⟨T, hroot, hvalid, hnum, hleaves, hnodes⟩ := forest_partition_tree F hF V' p hp1 hpp
  have hlen : T.leaves.length = p := (PartitionTree.leaves_length T).trans hnum
  have hleaves_part : ∀ (U : PartitionTree V), U.IsValid →
      (∀ i j : Fin U.leaves.length, i ≠ j → Disjoint U.leaves[i.val] U.leaves[j.val]) ∧
      (Finset.univ : Finset (Fin U.leaves.length)).biUnion (fun i => U.leaves[i.val]) =
        U.rootVerts := by
    intro U
    induction U with
    | leaf vs =>
      intro _
      refine ⟨fun i j hij => absurd (Fin.ext (by
        have hi := i.isLt; have hj := j.isLt
        simp only [PartitionTree.leaves, List.length_singleton] at hi hj; omega)) hij, ?_⟩
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, PartitionTree.rootVerts]
      constructor
      · rintro ⟨i, hi⟩
        have hi0 : i.val = 0 := by
          have := i.isLt; simp only [PartitionTree.leaves, List.length_singleton] at this; omega
        simpa [PartitionTree.leaves, hi0] using hi
      · intro hx
        exact ⟨⟨0, by simp [PartitionTree.leaves]⟩, by simpa [PartitionTree.leaves] using hx⟩
    | node vs l r ihl ihr =>
      rintro ⟨hd, hu, hvl, hvr⟩
      obtain ⟨hdisjl, hcovl⟩ := ihl hvl
      obtain ⟨hdisjr, hcovr⟩ := ihr hvr
      have hsub_l : ∀ i : Fin l.leaves.length, l.leaves[i.val] ⊆ l.rootVerts := fun i x hx => by
        rw [← hcovl]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
      have hsub_r : ∀ i : Fin r.leaves.length, r.leaves[i.val] ⊆ r.rootVerts := fun i x hx => by
        rw [← hcovr]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
      constructor
      · intro i j hij
        simp only [PartitionTree.leaves] at i j ⊢
        have hi_lt : i.val < l.leaves.length + r.leaves.length := List.length_append ▸ i.isLt
        have hj_lt : j.val < l.leaves.length + r.leaves.length := List.length_append ▸ j.isLt
        by_cases hi : i.val < l.leaves.length <;> by_cases hj : j.val < l.leaves.length
        · rw [List.getElem_append_left hi, List.getElem_append_left hj]
          exact hdisjl ⟨i.val, hi⟩ ⟨j.val, hj⟩ fun h =>
            hij (Fin.ext (by simpa using congrArg Fin.val h))
        · rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
          exact Disjoint.mono (hsub_l ⟨i.val, hi⟩)
            (hsub_r ⟨j.val - l.leaves.length, by omega⟩) hd
        · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
          exact (Disjoint.mono (hsub_l ⟨j.val, hj⟩)
            (hsub_r ⟨i.val - l.leaves.length, by omega⟩) hd).symm
        · rw [List.getElem_append_right (Nat.le_of_not_lt hi),
            List.getElem_append_right (Nat.le_of_not_lt hj)]
          exact hdisjr ⟨i.val - l.leaves.length, by omega⟩ ⟨j.val - l.leaves.length, by omega⟩
            fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      · change (Finset.univ.biUnion fun i : Fin (l.leaves ++ r.leaves).length =>
            (l.leaves ++ r.leaves)[i.val]) = vs
        rw [← hu, ← hcovl, ← hcovr]
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨i, hi⟩
          have hi_lt : i.val < l.leaves.length + r.leaves.length := List.length_append ▸ i.isLt
          by_cases hlt : i.val < l.leaves.length
          · rw [List.getElem_append_left hlt] at hi
            exact Or.inl ⟨⟨i.val, hlt⟩, hi⟩
          · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)] at hi
            exact Or.inr ⟨⟨i.val - l.leaves.length, by omega⟩, hi⟩
        · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
          · refine ⟨⟨i.val, by rw [List.length_append]; omega⟩, ?_⟩
            rw [List.getElem_append_left i.isLt]
            exact hi
          · refine ⟨⟨l.leaves.length + j.val, by rw [List.length_append]; omega⟩, ?_⟩
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simpa [Nat.add_sub_cancel_left] using hj
  have hleaves_sub_nodes : ∀ (U : PartitionTree V) (vs : Finset V),
      vs ∈ U.leaves → vs ∈ U.allNodes := by
    intro U vs
    induction U with
    | leaf _ => exact id
    | node _ l r ihl ihr =>
      intro h
      simp only [PartitionTree.leaves, List.mem_append] at h
      simp only [PartitionTree.allNodes, List.mem_cons, List.mem_append]
      exact h.elim (fun h1 => Or.inr (Or.inl (ihl h1))) (fun h2 => Or.inr (Or.inr (ihr h2)))
  obtain ⟨hdisj, hcov⟩ := hleaves_part T hvalid
  let part (i : Fin p) : Finset V := T.leaves[i.val]'(hlen.symm ▸ i.isLt)
  have hex_sep : ∀ i : Fin p, ∃ S : Finset V,
      S.card ≤ 32 * Nat.log 2 V'.card + 48 ∧
      ∀ a ∈ part i \ S, ∀ b ∈ Finset.univ \ (part i ∪ S), ¬ F.Adj a b := fun i =>
    hnodes (part i) (hleaves_sub_nodes T _ (List.getElem_mem _))
  choose sep hsep_card hsep_adj using hex_sep
  refine ⟨part, sep, ?_, ?_, ?_, fun i => ⟨hsep_card i, hsep_adj i⟩⟩
  · intro i j hij
    exact hdisj ⟨i.val, hlen.symm ▸ i.isLt⟩ ⟨j.val, hlen.symm ▸ j.isLt⟩
      (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
  · rw [← hroot, ← hcov]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hlen.symm ▸ i.isLt⟩, hi⟩
    · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hlen ▸ i.isLt⟩, hi⟩
  · intro i; exact hleaves (part i) (List.getElem_mem _)

/-! ### Star-Graph Counterexample to Literal Edge-Absence Without `V_i \ S_i` -/

/-- **Counterexample witness (`prelims.tex:183, 196`, `multi-op.tex:41`)**: on the star tree
`K_{1, m}` (a forest and planar graph on `m + 1` vertices with `V'` the `m` leaves) and `p = 2`,
for any disjoint partition `(V_0, V_1)` of all vertices with `|V' ∩ V_i| ≥ m / 8` and any
separator sizes `< m / 8`, whichever part `V_i` contains the star center `0` has an edge directly
from `V_i` to `V \ (V_i ∪ S_i)`. Thus the separator property in Theorems `partitionthm3` and
`partitionlemma4` necessarily means no edge joins **`V_i \ S_i`** and `V \ (V_i ∪ S_i)`
(equivalently, every path between `V_i` and `V \ (V_i ∪ S_i)` meets `S_i`, as stated in
`multi-op.tex:85`). -/
theorem star_counterexample_literal_edge_separator (m : ℕ) (hm : 16 ≤ m) :
    let star : SimpleGraph (Fin (m + 1)) := SimpleGraph.fromRel fun a b => a.val = 0 ∧ b.val ≠ 0
    let V' : Finset (Fin (m + 1)) := Finset.univ.filter fun v => v.val ≠ 0
    2 ≤ m / 8 ∧ star.IsAcyclic ∧
    ∀ (part : Fin 2 → Finset (Fin (m + 1))) (sep : Fin 2 → Finset (Fin (m + 1))),
      Disjoint (part 0) (part 1) →
      Finset.univ.biUnion part = Finset.univ →
      (∀ i : Fin 2, m / 8 ≤ (V' ∩ part i).card) →
      (∀ i : Fin 2, (sep i).card < m / 8) →
      ∃ i : Fin 2, ∃ a ∈ part i, ∃ b ∈ Finset.univ \ (part i ∪ sep i), star.Adj a b := by
  intro star V'
  refine ⟨by omega, ?_, ?_⟩
  · intro v p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ u _ hvu q =>
      cases q with
      | nil => exact star.ne_of_adj hvu rfl
      | @cons _ w _ huw r =>
        have hadj_zero : ∀ x y : Fin (m + 1), star.Adj x y → (x.val = 0 ∧ y.val ≠ 0) ∨
            (y.val = 0 ∧ x.val ≠ 0) := by
          intro x y h
          rw [SimpleGraph.fromRel_adj] at h
          exact h.2
        rcases hadj_zero v u hvu with ⟨hv0, hu0⟩ | ⟨hu0, hv0⟩
        · rcases hadj_zero u w huw with ⟨hu0', _⟩ | ⟨hw0, _⟩
          · exact absurd hu0' hu0
          · have hvw : w = v := Fin.ext (hw0.trans hv0.symm)
            cases r with
            | nil =>
              have := hp.three_le_length
              simp at this
            | @cons _ z _ hwz q1 =>
              have hnd := hp.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
              have hmem : v ∈ q1.support := SimpleGraph.Walk.end_mem_support q1
              exact hnd.2.1 (hvw.symm ▸ hmem)
        · rcases hadj_zero u w huw with ⟨_, hw0⟩ | ⟨_, hu0'⟩
          · have hu_not_r : u ∉ r.support := by
              have hnd := hp.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
              exact hnd.1
            cases r with
            | nil =>
              have := hp.three_le_length
              simp at this
            | @cons _ z _ hwz r' =>
              rcases hadj_zero w z hwz with ⟨hw0', _⟩ | ⟨hz0, _⟩
              · exact absurd hw0' hw0
              · have hzu : z = u := Fin.ext (hz0.trans hu0.symm)
                rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu_not_r
                exact hu_not_r (Or.inr (hzu ▸ SimpleGraph.Walk.start_mem_support r'))
          · exact absurd hu0 hu0'
  · intro part sep hdisj hcov hbal hsep
    have h0_mem : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ∈ Finset.univ.biUnion part := by
      rw [hcov]; exact Finset.mem_univ _
    obtain ⟨i, _, hi0⟩ := Finset.mem_biUnion.mp h0_mem
    let j : Fin 2 := ⟨1 - i.val, by omega⟩
    have hdisj_ij : Disjoint (part i) (part j) := by
      fin_cases i
      · exact hdisj
      · exact hdisj.symm
    have hlt : (sep i).card < (V' ∩ part j).card := lt_of_lt_of_le (hsep i) (hbal j)
    have hne : ((V' ∩ part j) \ sep i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : V' ∩ part j ⊆ sep i := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    obtain ⟨b, hb⟩ := hne
    obtain ⟨hbVj, hbS⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨hbV', hbj⟩ := Finset.mem_inter.mp hbVj
    have hb_ne0 : b.val ≠ 0 := (Finset.mem_filter.mp hbV').2
    have hb_not_i : b ∉ part i := Finset.disjoint_right.mp hdisj_ij hbj
    refine ⟨i, ⟨0, Nat.zero_lt_succ m⟩, hi0, b,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_union.mp h).elim hb_not_i hbS⟩,
      ?_⟩
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun h => hb_ne0 (congrArg Fin.val h.symm), Or.inl ⟨rfl, hb_ne0⟩⟩

end Papers.arxiv_2509_11322
