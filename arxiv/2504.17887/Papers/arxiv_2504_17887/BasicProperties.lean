module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2504_17887.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Basic Tree, Cost, and `k`-Up-Modularity Properties

This module proves the foundational structural properties of tree search and `k`-up-modular cost
functions from Michał Szyfelbein, "Searching in trees with $k$-up-modular cost functions"
(`arXiv:2504.17887`, Sections 2–3):

* Tree path-separation (`mem_compOf_erase_iff_not_mem_path`, `isSubtreeSet_inter`,
  `existsUnique_adj_of_mem_compSets_erase`) and the tree centroid theorem (`exists_tree_centroid`).
* `basicBoundsOnCost` (Observation `basicBoundsOnCost`, `main.tex:223-225`):
  `1 ≤ OPT(T, c) ≤ ⌊log₂ n⌋ + 1` for normalized cost functions.
* `isKUpModular_one_iff_isUpMonotonic` (Section 2.3, `main.tex:241`): equivalence between
  `1`-up-modularity and up-monotonicity.
* `subtreeOptLemma` (Lemma `subtreeOptLemma`, `main.tex:293-295`): `OPT(T') ≤ OPT(T)` for every
  subtree `T'` of `T`, proved via explicit decision-tree restriction (`restrictDT`).
* `heavyModuleSetSize` (Observation `heavymodulesetsize`, `main.tex:306-311`): `|ℋ| ≤ k(T)`.
* `subtreeKUpModularity` (Observation `subtreeKUpModularity`, `main.tex:313-318`): `k(T') ≤ k(T)`.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

section TreeSeparation

variable {V : Type*}

/-- In a tree `T`, two vertices `u, v ∈ S.erase q` lie in the same connected component of
`T[S \ {q}]` if and only if `q` does not lie on the unique path between `u` and `v`. -/
theorem mem_compOf_erase_iff_not_mem_path [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {q u v : V}
    (hu : u ∈ S.erase q) (hv : v ∈ S.erase q) :
    v ∈ compOf T (S.erase q) u ↔ q ∉ treePathVerts T hT u v := by
  constructor
  · intro hmem hq
    obtain ⟨_, _, hr⟩ := mem_compOf_iff.mp hmem
    obtain ⟨w⟩ := hr
    let p := w.toPath
    let emb : T.induce ((S.erase q : Finset V) : Set V) ↪g T :=
      SimpleGraph.Embedding.induce ((S.erase q : Finset V) : Set V)
    have hp : (p.1.map emb.toHom).IsPath := p.2.map emb.injective
    have heq : p.1.map emb.toHom = hT.uniquePath u v := hT.uniquePath_eq_of_isPath hp
    have hq' : q ∈ (p.1.map emb.toHom).support := by
      rw [mem_treePathVerts_iff] at hq
      rwa [heq]
    have hsupp : (p.1.map emb.toHom).support = p.1.support.map emb.toHom := Walk.support_map _ _
    rw [hsupp, List.mem_map] at hq'
    obtain ⟨⟨y, hy⟩, _, hyq⟩ := hq'
    have hyq' : y = q := hyq
    exact (Finset.mem_erase.mp hy).1 hyq'
  · intro hq
    have hsub : treePathVerts T hT u v ⊆ S :=
      treePathVerts_subset_of_isSubtreeSet hT hS (Finset.mem_of_mem_erase hu)
        (Finset.mem_of_mem_erase hv)
    refine mem_compOf_iff.mpr ⟨hu, hv, ?_⟩
    refine ⟨(hT.uniquePath u v).induce ((S.erase q : Finset V) : Set V) ?_⟩
    intro x hx
    have hxP : x ∈ treePathVerts T hT u v := (mem_treePathVerts_iff hT).mpr hx
    exact Finset.mem_erase.mpr ⟨fun hxq ↦ hq (hxq ▸ hxP), hsub hxP⟩

/-- The unique path from `u` to `w` in a tree `T` is contained in the union of the paths `u` to `v`
and `v` to `w`. -/
theorem treePathVerts_subset_union [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    (u v w : V) : treePathVerts T hT u w ⊆ treePathVerts T hT u v ∪ treePathVerts T hT v w := by
  intro x hx
  have hx' : x ∈ (hT.pathSubgraph u w).verts := by
    rw [hT.mem_verts_pathSubgraph_iff]
    exact (mem_treePathVerts_iff hT).mp hx
  have hmem := hT.verts_pathSubgraph_subset_union u v w hx'
  rw [Finset.mem_union, mem_treePathVerts_iff, mem_treePathVerts_iff]
  rcases hmem with h1 | h2
  · exact Or.inl ((hT.mem_verts_pathSubgraph_iff).mp h1)
  · exact Or.inr ((hT.mem_verts_pathSubgraph_iff).mp h2)

/-- If `x` lies on the unique path from `u` to `v`, then `treePathVerts u v` is the union of
`treePathVerts u x` and `treePathVerts x v`. -/
theorem treePathVerts_eq_union_of_mem [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v x : V} (hx : x ∈ treePathVerts T hT u v) :
    treePathVerts T hT u v = treePathVerts T hT u x ∪ treePathVerts T hT x v := by
  have hx' : x ∈ (hT.uniquePath u v).support := (mem_treePathVerts_iff hT).mp hx
  have happ := hT.uniquePath_append_of_mem_support hx'
  ext w
  rw [Finset.mem_union, mem_treePathVerts_iff, mem_treePathVerts_iff, mem_treePathVerts_iff,
    ← happ, Walk.mem_support_append_iff]

/-- If `x` lies on `treePathVerts T hT u v`, then `treePathVerts T hT u x ⊆ treePathVerts T hT u v`.
-/
theorem treePathVerts_subset_left_of_mem [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v x : V} (hx : x ∈ treePathVerts T hT u v) :
    treePathVerts T hT u x ⊆ treePathVerts T hT u v := by
  rw [treePathVerts_eq_union_of_mem hT hx]
  exact Finset.subset_union_left

/-- If `x` lies on `treePathVerts T hT u v`, then `treePathVerts T hT x v ⊆ treePathVerts T hT u v`.
-/
theorem treePathVerts_subset_right_of_mem [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v x : V} (hx : x ∈ treePathVerts T hT u v) :
    treePathVerts T hT x v ⊆ treePathVerts T hT u v := by
  rw [treePathVerts_eq_union_of_mem hT hx]
  exact Finset.subset_union_right

/-- The nonempty intersection of two subtree sets of a tree is again a subtree set. -/
theorem isSubtreeSet_inter [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {A B : Finset V} (hA : IsSubtreeSet T A) (hB : IsSubtreeSet T B)
    (hne : (A ∩ B).Nonempty) : IsSubtreeSet T (A ∩ B) := by
  rw [isSubtreeSet_iff]
  refine ⟨hne, ?_⟩
  have : Nonempty ((A ∩ B : Finset V) : Set V) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  have huA := (Finset.mem_inter.mp hu).1
  have huB := (Finset.mem_inter.mp hu).2
  have hvA := (Finset.mem_inter.mp hv).1
  have hvB := (Finset.mem_inter.mp hv).2
  have hsubA := treePathVerts_subset_of_isSubtreeSet hT hA huA hvA
  have hsubB := treePathVerts_subset_of_isSubtreeSet hT hB huB hvB
  refine ⟨(hT.uniquePath u v).induce ((A ∩ B : Finset V) : Set V) ?_⟩
  intro x hx
  have hxP := (mem_treePathVerts_iff hT).mpr hx
  exact Finset.mem_inter.mpr ⟨hsubA hxP, hsubB hxP⟩

/-- A subset `A ⊆ S` is a subtree set iff it is nonempty and path-convex in `T`. -/
theorem isSubtreeSet_of_path_convex [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {A : Finset V} (hne : A.Nonempty)
    (hconv : ∀ u ∈ A, ∀ v ∈ A, treePathVerts T hT u v ⊆ A) : IsSubtreeSet T A := by
  rw [isSubtreeSet_iff]
  refine ⟨hne, ?_⟩
  have : Nonempty (A : Set V) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  refine ⟨(hT.uniquePath u v).induce (A : Set V) ?_⟩
  intro x hx
  exact hconv u hu v hv ((mem_treePathVerts_iff hT).mpr hx)

/-- Every connected component `K` of `T[S \ {q}]` has a unique vertex adjacent to `q` in `T`. -/
theorem existsUnique_adj_of_mem_compSets_erase [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {q : V} (hq : q ∈ S)
    {K : Finset V} (hK : K ∈ compSets T (S.erase q)) :
    ∃! w ∈ K, T.Adj q w := by
  obtain ⟨u, huK⟩ := (isSubtreeSet_of_mem_compSets hK).nonempty
  have huE : u ∈ S.erase q := subset_of_mem_compSets hK huK
  have huS : u ∈ S := Finset.mem_of_mem_erase huE
  have huq : q ≠ u := (Finset.mem_erase.mp huE).1.symm
  cases hp : hT.uniquePath q u with
  | nil => exact absurd rfl huq
  | @cons _ w _ hadj rest =>
    have hpath : (Walk.cons hadj rest).IsPath := by rw [← hp]; exact hT.uniquePath_isPath q u
    have hq_not_rest : q ∉ rest.support := by
      have hnd := hpath.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hPsub : treePathVerts T hT q u ⊆ S :=
      treePathVerts_subset_of_isSubtreeSet hT hS hq huS
    have hwS : w ∈ S := hPsub ((mem_treePathVerts_iff hT).mpr (by rw [hp]; simp))
    have hwE : w ∈ S.erase q := Finset.mem_erase.mpr ⟨hadj.ne.symm, hwS⟩
    have hwK : w ∈ K := by
      rw [← compOf_eq_of_mem_compSets hK huK, mem_compOf_erase_iff_not_mem_path hT hS huE hwE]
      have hrest_path : rest.IsPath := hpath.of_cons
      have hwu : hT.uniquePath w u = rest := (hT.uniquePath_eq_of_isPath hrest_path).symm
      rw [treePathVerts_symm, mem_treePathVerts_iff, hwu]
      exact hq_not_rest
    refine ⟨w, ⟨hwK, hadj⟩, ?_⟩
    rintro w' ⟨hw'K, hadj'⟩
    by_contra hne
    have hw'E : w' ∈ S.erase q := subset_of_mem_compSets hK hw'K
    have hnotq : q ∉ treePathVerts T hT w w' := by
      rw [← mem_compOf_erase_iff_not_mem_path hT hS hwE hw'E,
        compOf_eq_of_mem_compSets hK hwK]
      exact hw'K
    have h2 : (Walk.cons hadj.symm (Walk.cons hadj' Walk.nil)).IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, Walk.support_nil]
      simp [hadj.ne.symm, hadj'.ne, Ne.symm hne]
    have hEq : hT.uniquePath w w' = Walk.cons hadj.symm (Walk.cons hadj' Walk.nil) :=
      (hT.uniquePath_eq_of_isPath h2).symm
    exact hnotq ((mem_treePathVerts_iff hT).mpr (by rw [hEq]; simp))

/-- In a tree `T`, if `T.Adj q w` with `q, w ∈ S`, then removing `w` splits `S` so that the
component containing `q` is disjoint from `compOf T (S.erase q) w`, and every other component of
`S.erase w` is contained in `(compOf T (S.erase q) w).erase w`. -/
theorem compOf_erase_adj_dichotomy [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {q w : V} (hq : q ∈ S) (hw : w ∈ S)
    (hadj : T.Adj q w) :
    (compOf T (S.erase w) q ⊆ S \ compOf T (S.erase q) w) ∧
    (∀ L ∈ compSets T (S.erase w), q ∉ L → L ⊆ (compOf T (S.erase q) w).erase w) := by
  have hqw : q ≠ w := hadj.ne
  have hqEw : q ∈ S.erase w := Finset.mem_erase.mpr ⟨hqw, hq⟩
  have hwEq : w ∈ S.erase q := Finset.mem_erase.mpr ⟨hqw.symm, hw⟩
  constructor
  · intro x hx
    have hxEw : x ∈ S.erase w := compOf_subset q hx
    have hxS : x ∈ S := Finset.mem_of_mem_erase hxEw
    refine Finset.mem_sdiff.mpr ⟨hxS, ?_⟩
    intro hxK
    have hxEq : x ∈ S.erase q := compOf_subset w hxK
    have hq_not_wx : q ∉ treePathVerts T hT w x :=
      (mem_compOf_erase_iff_not_mem_path hT hS hwEq hxEq).mp hxK
    have hw_not_qx : w ∉ treePathVerts T hT q x :=
      (mem_compOf_erase_iff_not_mem_path hT hS hqEw hxEw).mp hx
    have hp : (Walk.cons hadj (hT.uniquePath w x)).IsPath := by
      refine Walk.IsPath.cons (hT.uniquePath_isPath w x) ?_
      exact fun h ↦ hq_not_wx ((mem_treePathVerts_iff hT).mpr h)
    have hEq := hT.uniquePath_eq_of_isPath hp
    exact hw_not_qx ((mem_treePathVerts_iff hT).mpr (by rw [← hEq]; simp))
  · intro L hL hqnot x hxL
    have hxEw : x ∈ S.erase w := subset_of_mem_compSets hL hxL
    have hxS : x ∈ S := Finset.mem_of_mem_erase hxEw
    have hxw : x ≠ w := (Finset.mem_erase.mp hxEw).1
    have hxq : x ≠ q := fun h ↦ hqnot (h ▸ hxL)
    have hxEq : x ∈ S.erase q := Finset.mem_erase.mpr ⟨hxq, hxS⟩
    refine Finset.mem_erase.mpr ⟨hxw, ?_⟩
    rw [mem_compOf_erase_iff_not_mem_path hT hS hwEq hxEq]
    intro hqmem
    have hL_ne : compOf T (S.erase w) q ≠ L := by
      intro h; exact hqnot (h ▸ mem_compOf_self hqEw)
    have hx_not_Lq : x ∉ compOf T (S.erase w) q := fun hxQ ↦
      hL_ne ((compOf_eq_of_mem hxQ).symm.trans (compOf_eq_of_mem_compSets hL hxL))
    have hw_in_qx : w ∈ treePathVerts T hT q x := by
      by_contra hwnot
      exact hx_not_Lq ((mem_compOf_erase_iff_not_mem_path hT hS hqEw hxEw).mpr hwnot)
    have hdist1 : T.dist w q + T.dist q x = T.dist w x :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support ((mem_treePathVerts_iff hT).mp hqmem)
    have hdist2 : T.dist q w + T.dist w x = T.dist q x :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support ((mem_treePathVerts_iff hT).mp hw_in_qx)
    have hdqw : T.dist q w = 1 := by
      have hp : (Walk.cons hadj Walk.nil).IsPath := by simp [Walk.isPath_def, hadj.ne]
      have hlen := hT.uniquePath_length_eq_dist q w
      rw [← hT.uniquePath_eq_of_isPath hp] at hlen
      exact hlen.symm
    have hdwq : T.dist w q = 1 := by
      rw [SimpleGraph.dist_comm]; exact hdqw
    omega

/-- **Tree Centroid Theorem**: every finite nonempty subtree `S` of a tree `T` contains a vertex
`v ∈ S` such that every connected component `K` of `T[S \ {v}]` satisfies `2 * |K| ≤ |S|`. -/
theorem exists_tree_centroid [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) :
    ∃ v ∈ S, ∀ K ∈ compSets T (S.erase v), 2 * K.card ≤ S.card := by
  let maxComp (v : V) : ℕ := (compSets T (S.erase v)).sup Finset.card
  obtain ⟨v, hvS, hvMin⟩ := Finset.exists_min_image S maxComp hS.nonempty
  refine ⟨v, hvS, ?_⟩
  intro K hK
  by_contra hgt
  push Not at hgt
  obtain ⟨w, ⟨hwK, hadj⟩, _⟩ := existsUnique_adj_of_mem_compSets_erase hT hS hvS hK
  have hwS : w ∈ S := Finset.mem_of_mem_erase (subset_of_mem_compSets hK hwK)
  have hKeq : compOf T (S.erase v) w = K := compOf_eq_of_mem_compSets hK hwK
  obtain ⟨hback, hother⟩ := compOf_erase_adj_dichotomy hT hS hvS hwS hadj
  rw [hKeq] at hback hother
  have hlt : maxComp w < K.card := by
    change (compSets T (S.erase w)).sup Finset.card < K.card
    have hKne : 0 < K.card := (isSubtreeSet_of_mem_compSets hK).nonempty.card_pos
    rw [Finset.sup_lt_iff hKne]
    intro L hL
    by_cases hvL : v ∈ L
    · have hLeq : L = compOf T (S.erase w) v := (compOf_eq_of_mem_compSets hL hvL).symm
      rw [hLeq]
      have hcard : (compOf T (S.erase w) v).card ≤ (S \ K).card := Finset.card_le_card hback
      have hKsub : K ⊆ S := (subset_of_mem_compSets hK).trans (Finset.erase_subset v S)
      have hsdiff : (S \ K).card = S.card - K.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKsub]
      omega
    · have hsub : L ⊆ K.erase w := hother L hL hvL
      have hcard : L.card ≤ (K.erase w).card := Finset.card_le_card hsub
      have her : (K.erase w).card < K.card := Finset.card_erase_lt_of_mem hwK
      omega
  have hKle : K.card ≤ maxComp v := Finset.le_sup (f := Finset.card) hK
  have hmin := hvMin w hwS
  omega

/-- Every finite nonempty subtree `S` of a tree `T` admits a valid decision tree of depth at most
`Nat.log 2 |S| + 1`. -/
theorem exists_decisionTree_depth_le_log [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) :
    ∃ D : SearchTree V, IsDecisionTree T S D ∧ D.depth ≤ Nat.log 2 S.card + 1 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    obtain ⟨v, hvS, hcent⟩ := exists_tree_centroid hT hS
    have hlt : ∀ K ∈ compSets T (S.erase v), K.card < n := by
      intro K hK
      have h1 := Finset.card_le_card (subset_of_mem_compSets hK)
      have h2 := Finset.card_erase_lt_of_mem hvS
      omega
    have hchild : ∀ K : Finset V, K ∈ compSets T (S.erase v) →
        ∃ D : SearchTree V, IsDecisionTree T K D ∧ D.depth ≤ Nat.log 2 K.card + 1 :=
      fun K hK ↦ ih K.card (hlt K hK) (isSubtreeSet_of_mem_compSets hK) rfl
    classical
    let compList : List (Finset V) := (compSets T (S.erase v)).toList
    let cs : List (SearchTree V) := compList.attach.map fun ⟨K, hK⟩ ↦
      (hchild K (Finset.mem_toList.mp hK)).choose
    refine ⟨.node v cs, ?_, ?_⟩
    · rw [isDecisionTree_node_iff]
      refine ⟨hvS, ?_, ?_, ?_⟩
      · intro c hc
        simp only [cs, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc
        obtain ⟨K, hK, rfl⟩ := hc
        have hKm := Finset.mem_toList.mp hK
        have hspec := (hchild K hKm).choose_spec.1
        rw [hspec.verts_eq]
        exact ⟨hKm, hspec⟩
      · have hmap : cs.map SearchTree.verts = compList := by
          simp only [cs, List.map_map]
          have hEq : (fun x : { K // K ∈ compList } ↦
              ((hchild x.1 (Finset.mem_toList.mp x.2)).choose).verts) = Subtype.val := by
            funext ⟨K, hK⟩
            exact ((hchild K (Finset.mem_toList.mp hK)).choose_spec.1).verts_eq
          rw [show SearchTree.verts ∘ (fun x : { K // K ∈ compList } ↦
              (hchild x.1 (Finset.mem_toList.mp x.2)).choose) = Subtype.val from hEq]
          simp
        rw [hmap]
        exact Finset.nodup_toList _
      · intro K hK
        refine ⟨(hchild K hK).choose, ?_, ((hchild K hK).choose_spec.1).verts_eq⟩
        simp only [cs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
        exact ⟨K, Finset.mem_toList.mpr hK, rfl⟩
    · rw [SearchTree.depth_node, add_comm]
      apply Nat.add_le_add_right
      rw [SearchTree.depthList_le_iff]
      intro c hc
      simp only [cs, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc
      obtain ⟨K, hK, rfl⟩ := hc
      have hKm := Finset.mem_toList.mp hK
      have hd := (hchild K hKm).choose_spec.2
      have h2K : 2 * K.card ≤ S.card := hcent K hKm
      have hKpos : 1 ≤ K.card := (isSubtreeSet_of_mem_compSets hKm).nonempty.card_pos
      have hlog : Nat.log 2 K.card + 1 ≤ Nat.log 2 S.card := by
        have h2 : Nat.log 2 (2 * K.card) = Nat.log 2 K.card + 1 := by
          rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
        rw [← h2]
        exact Nat.log_mono_right h2K
      rw [← hn]
      omega

/-- Exact correspondence between `Nat.log 2 n` and `⌊Real.logb 2 n⌋` for `1 ≤ n`. -/
theorem floor_logb_two_eq_nat_log {n : ℕ} (hn : 1 ≤ n) :
    ⌊Real.logb 2 (n : ℝ)⌋ = (Nat.log 2 n : ℤ) := by
  rw [Int.floor_eq_iff]
  have h1 : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow0 : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n) := by positivity
  constructor
  · have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpow0 h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
    exact_mod_cast hle
  · have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hn0 h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlt
    exact_mod_cast hlt

/-- **Observation `basicBoundsOnCost` (`main.tex:223-225`)**:
For any finite tree `T` on `n = |S|` vertices with normalized positive cost function `c`
(`max_{v ∈ S} c(v) = 1`), we have `1 ≤ OPT(T[S], c) ≤ ⌊log₂ n⌋ + 1`. -/
theorem basicBoundsOnCost [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {c : V → ℝ}
    (hc_pos : ∀ v ∈ S, 0 < c v) (hc_le : ∀ v ∈ S, c v ≤ 1)
    (hc_max : ∃ v ∈ S, c v = 1) :
    1 ≤ optCost T S c ∧ optCost T S c ≤ (⌊Real.logb 2 (S.card : ℝ)⌋ : ℝ) + 1 := by
  constructor
  · obtain ⟨D, hD, hDEq⟩ := exists_optimal_decisionTree T S hS.nonempty c
    rw [← hDEq]
    obtain ⟨v₀, hv₀S, hv₀1⟩ := hc_max
    have hv₀D : v₀ ∈ D.verts := hD.verts_eq ▸ hv₀S
    refine le_trans ?_ (D.pathCost_le_cost hv₀D)
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((D.queryPath_isSome_iff v₀).mpr hv₀D)
    obtain ⟨hsub, hnd, hv₀p, _⟩ := D.queryPath_mem_verts_and_nodup hD.nodupVerts hp
    rw [SearchTree.pathCost_of_queryPath hp, SearchTree.foldr_add_eq_finset_sum c hnd, ← hv₀1]
    exact Finset.single_le_sum (fun x hx ↦ le_of_lt (hc_pos x (hD.verts_eq ▸ hsub x
      (List.mem_toFinset.mp hx)))) (List.mem_toFinset.mpr hv₀p)
  · obtain ⟨D, hD, hdep⟩ := exists_decisionTree_depth_le_log hT hS
    refine le_trans (optCost_le_cost hD) ?_
    have hcost : D.cost c ≤ (D.depth : ℝ) * 1 :=
      D.cost_le_depth_mul_max hD.nodupVerts (fun v hv ↦ hc_le v (hD.verts_eq ▸ hv)) zero_le_one
    rw [mul_one] at hcost
    have hfl : (⌊Real.logb 2 (S.card : ℝ)⌋ : ℝ) = (Nat.log 2 S.card : ℝ) := by
      exact_mod_cast floor_logb_two_eq_nat_log hS.nonempty.card_pos
    rw [hfl]
    exact le_trans hcost (by exact_mod_cast hdep)

end TreeSeparation

section UpModularityProperties

variable {V : Type*}

/-- **Section 2.3 (`main.tex:241`)**: `1`-up-modularity is equivalent to up-monotonicity
for positive cost functions on a tree. -/
theorem isKUpModular_one_iff_isUpMonotonic [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {c : V → ℝ} (hc_pos : ∀ v ∈ S, 0 < c v) :
    IsKUpModular T S c 1 ↔ IsUpMonotonic T hT S c := by
  rw [isKUpModular_iff, isUpMonotonic_iff]
  constructor
  · intro hk
    obtain ⟨z, hzS, hzMax⟩ := Finset.exists_max_image S c hS.nonempty
    refine ⟨z, hzS, hzMax, ?_⟩
    intro u huS v hvP
    by_contra hlt
    push Not at hlt
    have hvS : v ∈ S := treePathVerts_subset_of_isSubtreeSet hT hS hzS huS hvP
    have ht0 : 0 ≤ c v := le_of_lt (hc_pos v hvS)
    have hcz : c v < c z := lt_of_lt_of_le hlt (hzMax u huS)
    have hcu : c v < c u := hlt
    classical
    let A : Finset V := S.filter fun w ↦ c v < c w
    have hzA : z ∈ A := Finset.mem_filter.mpr ⟨hzS, hcz⟩
    have huA : u ∈ A := Finset.mem_filter.mpr ⟨huS, hcu⟩
    have hvNotA : v ∉ A := by simp [A]
    have hcomp_ne : compOf T A z ≠ compOf T A u := by
      intro heq
      have huIn : u ∈ compOf T A z := heq ▸ mem_compOf_self huA
      have hAsub : A ⊆ S.erase v := by
        intro w hw
        have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
        exact Finset.mem_erase.mpr ⟨fun h ↦ hvNotA (h ▸ hw), hwS⟩
      obtain ⟨_, _, hr⟩ := mem_compOf_iff.mp huIn
      obtain ⟨w⟩ := hr
      let f : T.induce (A : Set V) →g T.induce ((S.erase v : Finset V) : Set V) :=
        ⟨fun x ↦ ⟨x.1, hAsub x.2⟩, fun h ↦ h⟩
      have hmem : u ∈ compOf T (S.erase v) z :=
        mem_compOf_iff.mpr ⟨hAsub hzA, hAsub huA, ⟨w.map f⟩⟩
      exact (mem_compOf_erase_iff_not_mem_path hT hS (hAsub hzA) (hAsub huA)).mp hmem hvP
    have hcard : 2 ≤ upModularityAt T S c (c v) := by
      rw [upModularityAt_eq_card, heavyModules_eq_compSets]
      have h1 : compOf T A z ∈ compSets T A := mem_compSets_iff.mpr ⟨z, hzA, rfl⟩
      have h2 : compOf T A u ∈ compSets T A := mem_compSets_iff.mpr ⟨u, huA, rfl⟩
      have hsub : ({compOf T A z, compOf T A u} : Finset (Finset V)) ⊆ compSets T A := by
        intro K hK
        rcases Finset.mem_insert.mp hK with rfl | hK2
        · exact h1
        · rw [Finset.mem_singleton.mp hK2]; exact h2
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hcomp_ne] at this
      exact this
    have hle1 : upModularityAt T S c (c v) ≤ 1 :=
      le_trans (upModularityAt_le_upModularity T S c ht0) hk
    omega
  · rintro ⟨z, hzS, hzMax, hmono⟩
    obtain ⟨t, _, htEq⟩ := exists_upModularityAt_eq T S c
    rw [← htEq, upModularityAt_eq_card]
    classical
    rw [heavyModules_eq_compSets]
    let A : Finset V := S.filter fun w ↦ t < c w
    by_cases hAne : A.Nonempty
    · have hAconn : IsSubtreeSet T A := by
        apply isSubtreeSet_of_path_convex hT hAne
        intro u huA v hvA x hxP
        have huS := (Finset.mem_filter.mp huA).1
        have hvS := (Finset.mem_filter.mp hvA).1
        have htu := (Finset.mem_filter.mp huA).2
        have htv := (Finset.mem_filter.mp hvA).2
        have hxS : x ∈ S := treePathVerts_subset_of_isSubtreeSet hT hS huS hvS hxP
        have hxU := treePathVerts_subset_union hT u z v hxP
        refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
        rcases Finset.mem_union.mp hxU with hx1 | hx2
        · rw [treePathVerts_symm] at hx1
          exact lt_of_lt_of_le htu (hmono u huS x hx1)
        · exact lt_of_lt_of_le htv (hmono v hvS x hx2)
      change (compSets T A).card ≤ 1
      rw [compSets_eq_singleton_of_isSubtreeSet hAconn]
      simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      have hemp : compSets T A = ∅ := by
        ext K; simp [mem_compSets_iff, hAne]
      rw [hemp]; simp

/-- **Observation `heavymodulesetsize` (`main.tex:306-311`)**:
For any threshold `a ≥ 0`, the number of heavy modules `|ℋ_{T[S], c}(a)|` is at most
`k(T[S], c)`. -/
theorem heavyModuleSetSize [DecidableEq V] (T : SimpleGraph V) (S : Finset V) (c : V → ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    (heavyModules T S c a).card ≤ upModularity T S c := by
  rw [← upModularityAt_eq_card]
  exact upModularityAt_le_upModularity T S c ha

/-- **Observation `subtreeKUpModularity` (`main.tex:313-318`)**:
For every subtree `S'` of `S` in a tree `T`, `k(T[S'], c) ≤ k(T[S], c)`. -/
theorem subtreeKUpModularity [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S S' : Finset V} (hS' : IsSubtreeSet T S') (hsub : S' ⊆ S) (c : V → ℝ) :
    upModularity T S' c ≤ upModularity T S c := by
  obtain ⟨t, ht0, htEq⟩ := exists_upModularityAt_eq T S' c
  rw [← htEq]
  refine le_trans ?_ (upModularityAt_le_upModularity T S c ht0)
  rw [upModularityAt_eq_card, upModularityAt_eq_card]
  classical
  rw [heavyModules_eq_compSets, heavyModules_eq_compSets]
  let A' : Finset V := S'.filter fun v ↦ t < c v
  let A : Finset V := S.filter fun v ↦ t < c v
  have hAA : A' ⊆ A := Finset.filter_subset_filter _ hsub
  let f : Finset V → Finset V := fun H' ↦
    if hne : H'.Nonempty then compOf T A hne.choose else ∅
  have hf_maps : Set.MapsTo f (compSets T A' : Set (Finset V))
      (compSets T A : Set (Finset V)) := by
    intro H' hH'
    have hH'sub : IsSubtreeSet T H' := isSubtreeSet_of_mem_compSets hH'
    have hH'A : H' ⊆ A := (subset_of_mem_compSets hH').trans hAA
    simp only [f, hH'sub.nonempty, ↓reduceDIte]
    exact mem_compSets_iff.mpr ⟨hH'sub.nonempty.choose, hH'A hH'sub.nonempty.choose_spec, rfl⟩
  have hf_inj : Set.InjOn f (compSets T A' : Set (Finset V)) := by
    intro H₁ hH₁ H₂ hH₂ hEq
    have h1sub := isSubtreeSet_of_mem_compSets hH₁
    have h2sub := isSubtreeSet_of_mem_compSets hH₂
    simp only [f, h1sub.nonempty, h2sub.nonempty, ↓reduceDIte] at hEq
    let u₁ := h1sub.nonempty.choose
    let u₂ := h2sub.nonempty.choose
    have hu₁H₁ : u₁ ∈ H₁ := h1sub.nonempty.choose_spec
    have hu₂H₂ : u₂ ∈ H₂ := h2sub.nonempty.choose_spec
    have hu₁A' : u₁ ∈ A' := subset_of_mem_compSets hH₁ hu₁H₁
    have hu₂A' : u₂ ∈ A' := subset_of_mem_compSets hH₂ hu₂H₂
    have hu₂_in_H : u₂ ∈ compOf T A u₁ := hEq ▸ mem_compOf_self (hAA hu₂A')
    have hHsub : IsSubtreeSet T (compOf T A u₁) := isSubtreeSet_compOf (hAA hu₁A')
    have hinter_ne : (compOf T A u₁ ∩ S').Nonempty :=
      ⟨u₁, Finset.mem_inter.mpr ⟨mem_compOf_self (hAA hu₁A'), (Finset.mem_filter.mp hu₁A').1⟩⟩
    have hinter_conn : IsSubtreeSet T (compOf T A u₁ ∩ S') :=
      isSubtreeSet_inter hT hHsub hS' hinter_ne
    have hinter_A' : compOf T A u₁ ∩ S' ⊆ A' := by
      intro x hx
      obtain ⟨hxH, hxS'⟩ := Finset.mem_inter.mp hx
      have hxA : x ∈ A := compOf_subset u₁ hxH
      exact Finset.mem_filter.mpr ⟨hxS', (Finset.mem_filter.mp hxA).2⟩
    obtain ⟨K, ⟨hKmem, hinterK⟩, _⟩ := existsUnique_compSets_superset hinter_conn hinter_A'
    have hu₁K : u₁ ∈ K := hinterK (Finset.mem_inter.mpr ⟨mem_compOf_self (hAA hu₁A'),
      (Finset.mem_filter.mp hu₁A').1⟩)
    have hu₂K : u₂ ∈ K := hinterK (Finset.mem_inter.mpr ⟨hu₂_in_H,
      (Finset.mem_filter.mp hu₂A').1⟩)
    have h1K : H₁ = K :=
      (compOf_eq_of_mem_compSets hH₁ hu₁H₁).symm.trans (compOf_eq_of_mem_compSets hKmem hu₁K)
    have h2K : H₂ = K :=
      (compOf_eq_of_mem_compSets hH₂ hu₂H₂).symm.trans (compOf_eq_of_mem_compSets hKmem hu₂K)
    exact h1K.trans h2K.symm
  exact Finset.card_le_card_of_injOn f hf_maps hf_inj

end UpModularityProperties

section SubtreeRestriction

variable {V : Type*}

/-- Find the first child in `cs` whose vertex set contains `S'`. -/
def findContainingChild [DecidableEq V] (S' : Finset V) :
    List (SearchTree V) → Option (SearchTree V)
  | [] => none
  | c :: cs => if S' ⊆ c.verts then some c else findContainingChild S' cs

private theorem findContainingChild_mem [DecidableEq V] {S' : Finset V}
    {cs : List (SearchTree V)} {c : SearchTree V} (h : findContainingChild S' cs = some c) :
    c ∈ cs ∧ S' ⊆ c.verts := by
  induction cs with
  | nil => simp [findContainingChild] at h
  | cons a cs ih =>
    simp only [findContainingChild] at h
    split_ifs at h with hsub
    · cases h; exact ⟨List.mem_cons_self, hsub⟩
    · obtain ⟨hmem, hsub'⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, hsub'⟩

private theorem findContainingChild_eq_some_of_exists [DecidableEq V] {S' : Finset V}
    {cs : List (SearchTree V)} (hex : ∃ c ∈ cs, S' ⊆ c.verts) :
    ∃ c, findContainingChild S' cs = some c ∧ c ∈ cs ∧ S' ⊆ c.verts := by
  induction cs with
  | nil => obtain ⟨_, h, _⟩ := hex; simp at h
  | cons a cs ih =>
    by_cases hsub : S' ⊆ a.verts
    · exact ⟨a, by simp [findContainingChild, hsub], List.mem_cons_self, hsub⟩
    · have hex' : ∃ c ∈ cs, S' ⊆ c.verts := by
        obtain ⟨c, hc, hsc⟩ := hex
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact absurd hsc hsub
        · exact ⟨c, hmem, hsc⟩
      obtain ⟨c, hfc, hmem, hsc⟩ := ih hex'
      exact ⟨c, by simp [findContainingChild, hsub, hfc], List.mem_cons_of_mem _ hmem, hsc⟩

mutual
/-- Restrict a valid decision tree `D` for `(T, S)` to a connected subtree `S' ⊆ S`:
queries inside `S'` are kept (with children filtered to components intersecting `S'`), while
queries outside `S'` are bypassed by descending into the unique child containing `S'`. -/
def restrictDT [DecidableEq V] (S' : Finset V) : SearchTree V → SearchTree V
  | .node q cs =>
    if q ∈ S' then
      .node q (restrictDTList S' cs)
    else
      match h : findContainingChild S' cs with
      | some c =>
        have : sizeOf c < 1 + sizeOf cs := by
          have := List.sizeOf_lt_of_mem (findContainingChild_mem h).1
          omega
        restrictDT S' c
      | none => .node q []
termination_by D => sizeOf D

/-- Map `restrictDT` over children intersecting `S'`, restricting each to `c.verts ∩ S'`. -/
def restrictDTList [DecidableEq V] (S' : Finset V) :
    List (SearchTree V) → List (SearchTree V)
  | [] => []
  | c :: cs =>
    if (c.verts ∩ S').Nonempty then
      restrictDT (c.verts ∩ S') c :: restrictDTList S' cs
    else
      restrictDTList S' cs
termination_by cs => sizeOf cs
end

private theorem mem_restrictDTList_iff [DecidableEq V] {S' : Finset V}
    {cs : List (SearchTree V)} {d : SearchTree V} :
    d ∈ restrictDTList S' cs ↔
      ∃ c ∈ cs, (c.verts ∩ S').Nonempty ∧ restrictDT (c.verts ∩ S') c = d := by
  induction cs with
  | nil => simp [restrictDTList]
  | cons a cs ih =>
    rw [restrictDTList]
    split_ifs with hne
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨c, hc, hcne, rfl⟩)
        · exact ⟨a, Or.inl rfl, hne, rfl⟩
        · exact ⟨c, Or.inr hc, hcne, rfl⟩
      · rintro ⟨c, rfl | hc, hcne, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨c, hc, hcne, rfl⟩
    · simp only [ih, List.mem_cons]
      constructor
      · rintro ⟨c, hc, hcne, rfl⟩
        exact ⟨c, Or.inr hc, hcne, rfl⟩
      · rintro ⟨c, rfl | hc, hcne, rfl⟩
        · exact absurd hcne hne
        · exact ⟨c, hc, hcne, rfl⟩

/-- In a tree `T`, if `S' ⊆ S` is a subtree set and `q ∈ S'`, then the connected components of
`T[S' \ {q}]` are precisely the nonempty intersections `K ∩ S'` for `K ∈ compSets T (S.erase q)`. -/
theorem compSets_erase_inter_eq [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S S' : Finset V} (hS : IsSubtreeSet T S) (hS' : IsSubtreeSet T S') (hsub : S' ⊆ S)
    {q : V} :
    ∀ K ∈ compSets T (S.erase q), (K ∩ S').Nonempty →
      K ∩ S' ∈ compSets T (S'.erase q) := by
  intro K hK hne
  obtain ⟨u, hu⟩ := hne
  have huK := (Finset.mem_inter.mp hu).1
  have huS' := (Finset.mem_inter.mp hu).2
  have huq : u ≠ q := (Finset.mem_erase.mp (subset_of_mem_compSets hK huK)).1
  have huE' : u ∈ S'.erase q := Finset.mem_erase.mpr ⟨huq, huS'⟩
  have hEq : compOf T (S'.erase q) u = K ∩ S' := by
    ext x
    constructor
    · intro hx
      have hxE' : x ∈ S'.erase q := compOf_subset u hx
      have hxS' : x ∈ S' := Finset.mem_of_mem_erase hxE'
      have hxE : x ∈ S.erase q := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxE').1, hsub hxS'⟩
      have hnotq : q ∉ treePathVerts T hT u x :=
        (mem_compOf_erase_iff_not_mem_path hT hS' huE' hxE').mp hx
      have hxK : x ∈ K := by
        rw [← compOf_eq_of_mem_compSets hK huK,
          mem_compOf_erase_iff_not_mem_path hT hS (subset_of_mem_compSets hK huK) hxE]
        exact hnotq
      exact Finset.mem_inter.mpr ⟨hxK, hxS'⟩
    · intro hx
      have hxK := (Finset.mem_inter.mp hx).1
      have hxS' := (Finset.mem_inter.mp hx).2
      have hxq : x ≠ q := (Finset.mem_erase.mp (subset_of_mem_compSets hK hxK)).1
      have hxE' : x ∈ S'.erase q := Finset.mem_erase.mpr ⟨hxq, hxS'⟩
      have hnotq : q ∉ treePathVerts T hT u x := by
        rw [← mem_compOf_erase_iff_not_mem_path hT hS (subset_of_mem_compSets hK huK)
          (subset_of_mem_compSets hK hxK), compOf_eq_of_mem_compSets hK huK]
        exact hxK
      exact (mem_compOf_erase_iff_not_mem_path hT hS' huE' hxE').mpr hnotq
  rw [← hEq]
  exact mem_compSets_iff.mpr ⟨u, huE', rfl⟩

/-- `restrictDT S' D` is a valid decision tree for `(T, S')` with cost at most `D.cost c`. -/
theorem isDecisionTree_restrictDT_and_cost_le [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S S' : Finset V} (hS : IsSubtreeSet T S) (hS' : IsSubtreeSet T S') (hsub : S' ⊆ S)
    {c : V → ℝ} (hc : ∀ v ∈ S, 0 ≤ c v) {D : SearchTree V} (hD : IsDecisionTree T S D) :
    IsDecisionTree T S' (restrictDT S' D) ∧ (restrictDT S' D).cost c ≤ D.cost c := by
  induction D using SearchTree.ind generalizing S S' with
  | h q cs ih =>
    obtain ⟨hqS, hcs, _, hcov⟩ := isDecisionTree_node_iff.mp hD
    by_cases hqS' : q ∈ S'
    · have hrec : ∀ d ∈ cs, (d.verts ∩ S').Nonempty →
          IsDecisionTree T (d.verts ∩ S') (restrictDT (d.verts ∩ S') d) ∧
          (restrictDT (d.verts ∩ S') d).cost c ≤ d.cost c := by
        intro d hd hne
        have hdK := (hcs d hd).1
        have hdSub := isSubtreeSet_of_mem_compSets hdK
        have hinter := isSubtreeSet_inter hT hdSub hS' hne
        exact ih d hd hdSub hinter Finset.inter_subset_left
          (fun v hv ↦ hc v (Finset.erase_subset q S (subset_of_mem_compSets hdK hv))) (hcs d hd).2
      have hres : restrictDT S' (.node q cs) = .node q (restrictDTList S' cs) := by
        rw [restrictDT]
        simp only [hqS', ↓reduceIte]
      rw [hres]
      have hvalid : IsDecisionTree T S' (.node q (restrictDTList S' cs)) := by
        rw [isDecisionTree_node_iff]
        refine ⟨hqS', ?_, ?_, ?_⟩
        · intro d' hd'
          obtain ⟨d, hd, hne, rfl⟩ := mem_restrictDTList_iff.mp hd'
          obtain ⟨hdt, _⟩ := hrec d hd hne
          rw [hdt.verts_eq]
          exact ⟨compSets_erase_inter_eq hT hS hS' hsub d.verts (hcs d hd).1 hne, hdt⟩
        · have hpair_cs : cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.verts c₂.verts) :=
            (SearchTree.nodupVerts_node_iff.mp hD.nodupVerts).2.2
          have haux : ∀ l : List (SearchTree V),
              (∀ d ∈ l, d ∈ cs) →
              l.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.verts c₂.verts) →
              ((restrictDTList S' l).map SearchTree.verts).Nodup := by
            intro l hl hpr
            induction l with
            | nil => simp [restrictDTList]
            | cons a l ihL =>
              rw [List.pairwise_cons] at hpr
              have ha := hl a List.mem_cons_self
              have hrest := ihL (fun d hd ↦ hl d (List.mem_cons_of_mem _ hd)) hpr.2
              rw [restrictDTList]
              split_ifs with hne
              · simp only [List.map_cons, List.nodup_cons]
                refine ⟨?_, hrest⟩
                intro hmem
                rw [List.mem_map] at hmem
                obtain ⟨b', hb', hveq⟩ := hmem
                obtain ⟨b, hb, hbne, rfl⟩ := mem_restrictDTList_iff.mp hb'
                have hba := hl b (List.mem_cons_of_mem _ hb)
                have hva := (hrec a ha hne).1.verts_eq
                have hvb := (hrec b hba hbne).1.verts_eq
                rw [hva, hvb] at hveq
                obtain ⟨u, hu⟩ := hbne
                have huA : u ∈ a.verts := (Finset.mem_inter.mp (hveq ▸ hu)).1
                have huB : u ∈ b.verts := (Finset.mem_inter.mp hu).1
                exact Finset.disjoint_left.mp (hpr.1 b hb) huA huB
              · exact hrest
          exact haux cs (fun _ h ↦ h) hpair_cs
        · intro K' hK'
          obtain ⟨u, huK'⟩ := (isSubtreeSet_of_mem_compSets hK').nonempty
          have huE' : u ∈ S'.erase q := subset_of_mem_compSets hK' huK'
          have huS' : u ∈ S' := Finset.mem_of_mem_erase huE'
          have huE : u ∈ S.erase q :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huE').1, hsub huS'⟩
          have hKm : compOf T (S.erase q) u ∈ compSets T (S.erase q) :=
            mem_compSets_iff.mpr ⟨u, huE, rfl⟩
          obtain ⟨d, hd, hdEq⟩ := hcov _ hKm
          have hne : (d.verts ∩ S').Nonempty :=
            ⟨u, Finset.mem_inter.mpr ⟨hdEq ▸ mem_compOf_self huE, huS'⟩⟩
          refine ⟨restrictDT (d.verts ∩ S') d, mem_restrictDTList_iff.mpr ⟨d, hd, hne, rfl⟩, ?_⟩
          rw [(hrec d hd hne).1.verts_eq]
          have hK'2 := compSets_erase_inter_eq hT hS hS' hsub d.verts (hcs d hd).1 hne
          have hu_in : u ∈ d.verts ∩ S' := Finset.mem_inter.mpr ⟨hdEq ▸ mem_compOf_self huE, huS'⟩
          exact (compOf_eq_of_mem_compSets hK'2 hu_in).symm.trans
            (compOf_eq_of_mem_compSets hK' huK')
      refine ⟨hvalid, ?_⟩
      rw [SearchTree.cost_node hvalid.nodupVerts, SearchTree.cost_node hD.nodupVerts]
      have hle_fold : ∀ l : List (SearchTree V), (∀ d ∈ l, d ∈ cs) →
          (restrictDTList S' l).foldr (fun d acc ↦ max (d.cost c) acc) 0 ≤
          l.foldr (fun d acc ↦ max (d.cost c) acc) 0 := by
        intro l hl
        induction l with
        | nil => simp [restrictDTList]
        | cons a l ihL =>
          have ha := hl a List.mem_cons_self
          have hih := ihL (fun d hd ↦ hl d (List.mem_cons_of_mem _ hd))
          rw [restrictDTList]
          split_ifs with hne
          · simp only [List.foldr_cons]
            exact max_le_max (hrec a ha hne).2 hih
          · simp only [List.foldr_cons]
            exact le_trans hih (le_max_right _ _)
      linarith [hle_fold cs (fun _ h ↦ h)]
    · have hS'E : S' ⊆ S.erase q := fun v hv ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hqS' (h ▸ hv), hsub hv⟩
      obtain ⟨K, ⟨hKm, hS'K⟩, _⟩ := existsUnique_compSets_superset hS' hS'E
      obtain ⟨d₀, hd₀, hd₀Eq⟩ := hcov K hKm
      have hex : ∃ d ∈ cs, S' ⊆ d.verts := ⟨d₀, hd₀, hd₀Eq ▸ hS'K⟩
      obtain ⟨d, hfc, hd, hS'd⟩ := findContainingChild_eq_some_of_exists hex
      have hres : restrictDT S' (.node q cs) = restrictDT S' d := by
        rw [restrictDT]
        simp only [hqS', ↓reduceIte]
        split <;> simp_all
      rw [hres]
      have hdK := (hcs d hd).1
      have hdSub := isSubtreeSet_of_mem_compSets hdK
      obtain ⟨hdt, hcost⟩ := ih d hd hdSub hS' hS'd
        (fun v hv ↦ hc v (Finset.erase_subset q S (subset_of_mem_compSets hdK hv))) (hcs d hd).2
      refine ⟨hdt, le_trans hcost ?_⟩
      rw [SearchTree.cost_node hD.nodupVerts]
      have hfold_ge : ∀ l : List (SearchTree V), d ∈ l →
          d.cost c ≤ l.foldr (fun e acc ↦ max (e.cost c) acc) 0 := by
        intro l hdl
        induction l with
        | nil => simp at hdl
        | cons a l ihL =>
          rcases List.mem_cons.mp hdl with rfl | hmem
          · exact le_max_left _ _
          · exact le_trans (ihL hmem) (le_max_right _ _)
      have hcq : 0 ≤ c q := hc q hqS
      linarith [hfold_ge cs hd]

/-- **Lemma `subtreeOptLemma` (`main.tex:293-295`)**:
For every subtree `S'` of `S` in a tree `T` with nonnegative costs `c`,
`OPT(T[S'], c) ≤ OPT(T[S], c)`. -/
theorem subtreeOptLemma [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S S' : Finset V} (hS : IsSubtreeSet T S) (hS' : IsSubtreeSet T S') (hsub : S' ⊆ S)
    {c : V → ℝ} (hc : ∀ v ∈ S, 0 ≤ c v) :
    optCost T S' c ≤ optCost T S c := by
  obtain ⟨D, hD, hDEq⟩ := exists_optimal_decisionTree T S hS.nonempty c
  rw [← hDEq]
  obtain ⟨hD', hcost⟩ := isDecisionTree_restrictDT_and_cost_le hT hS hS' hsub hc hD
  exact le_trans (optCost_le_cost hD') hcost

end SubtreeRestriction

end Papers.arxiv_2504_17887
