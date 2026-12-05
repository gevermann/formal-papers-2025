module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, "Frequently
   hypercyclic composition operators on the little Lipschitz space of a rooted tree",
   arXiv:2505.02397, https://arxiv.org/abs/2505.02397, DOI:
   https://doi.org/10.1007/s00009-026-03075-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Filter.Cofinite

import Mathlib.Order.SuccPred.Int

/-!
# Rooted Tree Paths, Symmetric Differences, Lipschitz Self-Maps, and Concrete Trees

Formalized under standard Lean axioms for `arXiv:2505.02397`. Builds on the canonical
`PaperLib.Combinatorics.SimpleGraph.RootedTree` API (`SimpleGraph.IsTree.uniquePath`,
`SimpleGraph.vertexLength`, `IsAncestor`, `sector`, `IsChild`, `treeParent`, `children`,
`childrenFinset`, `ancestorFinset`, `ballFinset`, `SimpleGraph.hasse ℤ`) to establish:

1. Path-sum and symmetric-difference decomposition (`treePathDiffFinset`,
   `card_treePathDiffFinset_add`, `sum_ancestorFinset_sub_eq`,
   `sum_ancestorFinset_eq_add_treeParent`, `comap_vertexLength_atTop_eq_cofinite`).
2. Sector and singleton indicator differences (`indicator_sector_root`,
   `indicator_sector_sub_treeParent`, `indicator_singleton_sub_treeParent`).
3. The standing rooted-tree condition (`IsPaperRootedTree`: every vertex has at least one child,
   equivalent to only the root possibly having degree `1`, implying infinitude).
4. Tree Lipschitz self-maps and edge-attainment (`IsTreeLipschitzMap`, `treeLipschitzConst`,
   `isTreeLipschitzMap_iff_bddAbove_parent`, `dist_map_le_treeLipschitzConst_mul`,
   `exists_dist_parent_eq_treeLipschitzConst`, `treeLipschitzConst_eq_iSup_parent`).
5. Concrete rooted-tree specializations for `(SimpleGraph.hasse ℕ, 0)` and
   `(SimpleGraph.hasse ℤ, 0)`.

## Main declarations

- `Papers.arxiv_2505_02397.sum_ancestorFinset_eq_add_treeParent`,
  `Papers.arxiv_2505_02397.adj_imp_treeParent_eq`,
  `Papers.arxiv_2505_02397.treePathDiffFinset`,
  `Papers.arxiv_2505_02397.card_treePathDiffFinset_add`,
  `Papers.arxiv_2505_02397.sum_ancestorFinset_sub_eq`,
  `Papers.arxiv_2505_02397.comap_vertexLength_atTop_eq_cofinite`
- `Papers.arxiv_2505_02397.indicator_sector_root`,
  `Papers.arxiv_2505_02397.indicator_sector_sub_treeParent`,
  `Papers.arxiv_2505_02397.indicator_singleton_root`,
  `Papers.arxiv_2505_02397.indicator_singleton_sub_treeParent`
- `Papers.arxiv_2505_02397.IsPaperRootedTree`,
  `Papers.arxiv_2505_02397.isPaperRootedTree_iff_degree_ne_one`,
  `Papers.arxiv_2505_02397.IsPaperRootedTree.infinite`
- `Papers.arxiv_2505_02397.IsTreeLipschitzMap`,
  `Papers.arxiv_2505_02397.treeLipschitzConst`,
  `Papers.arxiv_2505_02397.isTreeLipschitzMap_iff_bddAbove_parent`,
  `Papers.arxiv_2505_02397.dist_map_le_treeLipschitzConst_mul`,
  `Papers.arxiv_2505_02397.exists_dist_parent_eq_treeLipschitzConst`,
  `Papers.arxiv_2505_02397.treeLipschitzConst_eq_iSup_parent`
- `Papers.arxiv_2505_02397.hasse_nat_adj_iff_dist_eq_one`,
  `Papers.arxiv_2505_02397.isTree_hasse_nat`, `Papers.arxiv_2505_02397.dist_hasse_nat`,
  `Papers.arxiv_2505_02397.treeParent_hasse_nat`,
  `Papers.arxiv_2505_02397.childrenFinset_hasse_nat`,
  `Papers.arxiv_2505_02397.isPaperRootedTree_hasse_nat`,
  `Papers.arxiv_2505_02397.treeParent_hasse_int`,
  `Papers.arxiv_2505_02397.isPaperRootedTree_hasse_int`

## Source correspondence

Corresponds to `2026_03_25_arXiv_Lipschitz_rooted_trees.tex`:
- Section 2 (`\label{Sec_2:preliminar}`, lines 195–200; `\label{Rem:1-isom}`, lines 218–259;
  `\label{Rem:shift}`, line 459).
- Section 2.2 (`\label{SubSec_2.2:composition}`, lines 290–294; `\label{Cor:norm}`, lines 324–345;
  `\label{Exa:NN_0}`, lines 350–355), Section 3 (`\label{The:NN_0}`, lines 571–585), and Section 4
  (lines 831–845).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02397

open SimpleGraph

section AncestorsAndPaths

variable {V : Type*} {G : SimpleGraph V}

/-- Every vertex belongs to its own root-path `ancestorFinset`. -/
theorem self_mem_ancestorFinset [DecidableEq V] (hG : G.IsTree) (o v : V) :
    v ∈ hG.ancestorFinset o v :=
  (hG.mem_ancestorFinset_iff).mpr (hG.isAncestor_refl o v)

/-- The root belongs to every vertex's `ancestorFinset`. -/
theorem root_mem_ancestorFinset [DecidableEq V] (hG : G.IsTree) (o v : V) :
    o ∈ hG.ancestorFinset o v :=
  (hG.mem_ancestorFinset_iff).mpr (hG.isAncestor_root o v)

/-- No non-root vertex belongs to its parent's root-path `ancestorFinset`. -/
theorem not_mem_ancestorFinset_treeParent [DecidableEq V] (hG : G.IsTree) {o v : V} (hv : v ≠ o) :
    v ∉ hG.ancestorFinset o (hG.treeParent o v) := by
  rw [hG.mem_ancestorFinset_iff]
  intro hanc
  exact (hG.adj_treeParent hv).ne
    (hG.isAncestor_antisymm (hG.treeParent_isAncestor hv) hanc)

/-- Inserting a non-root vertex `v` into its parent's root-path `ancestorFinset` recovers
`hG.ancestorFinset o v`. -/
theorem insert_ancestorFinset_treeParent [DecidableEq V] (hG : G.IsTree) {o v : V} (hv : v ≠ o) :
    insert v (hG.ancestorFinset o (hG.treeParent o v)) = hG.ancestorFinset o v := by
  ext w
  rw [Finset.mem_insert, hG.mem_ancestorFinset_iff, hG.mem_ancestorFinset_iff,
    hG.isAncestor_iff_eq_or_isAncestor_treeParent hv]

/-- Summing along the root-to-`v` path for `v ≠ o` decomposes as `x v` plus the sum along
the root-to-`v⁻` path. -/
theorem sum_ancestorFinset_eq_add_treeParent {M : Type*} [AddCommMonoid M] [DecidableEq V]
    (hG : G.IsTree) (x : V → M) {o v : V} (hv : v ≠ o) :
    ∑ w ∈ hG.ancestorFinset o v, x w =
      x v + ∑ w ∈ hG.ancestorFinset o (hG.treeParent o v), x w := by
  rw [← insert_ancestorFinset_treeParent hG hv,
    Finset.sum_insert (not_mem_ancestorFinset_treeParent hG hv)]

/-- Edge dichotomy in a rooted tree: for every edge `G.Adj u w`, one endpoint is non-root and
has the other as its parent. -/
theorem adj_imp_treeParent_eq (hG : G.IsTree) (o : V) {u w : V} (hadj : G.Adj u w) :
    (u ≠ o ∧ hG.treeParent o u = w) ∨ (w ≠ o ∧ hG.treeParent o w = u) := by
  rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hc | hc
  · exact Or.inr ⟨hc.ne_root, hG.isAncestor_treeParent_of_isChild hc⟩
  · exact Or.inl ⟨hc.ne_root, hG.isAncestor_treeParent_of_isChild hc⟩

/-- The one-sided difference `hG.ancestorFinset o a \ hG.ancestorFinset o b` of the root-path
vertex finsets of `a` and `b`. -/
@[expose] noncomputable def treePathDiffFinset [DecidableEq V] (hG : G.IsTree) (o a b : V) :
    Finset V :=
  hG.ancestorFinset o a \ hG.ancestorFinset o b

/-- Defining formula for `treePathDiffFinset`. -/
theorem treePathDiffFinset_def [DecidableEq V] (hG : G.IsTree) (o a b : V) :
    treePathDiffFinset hG o a b = hG.ancestorFinset o a \ hG.ancestorFinset o b :=
  rfl

/-- Membership characterization for `treePathDiffFinset`. -/
@[simp, grind =]
theorem mem_treePathDiffFinset_iff [DecidableEq V] {hG : G.IsTree} {o a b x : V} :
    x ∈ treePathDiffFinset hG o a b ↔ hG.IsAncestor o x a ∧ ¬ hG.IsAncestor o x b := by
  rw [treePathDiffFinset_def, Finset.mem_sdiff, hG.mem_ancestorFinset_iff,
    hG.mem_ancestorFinset_iff]

/-- The two one-sided root-path differences between `a` and `b` are disjoint. -/
theorem disjoint_treePathDiffFinset [DecidableEq V] (hG : G.IsTree) (o a b : V) :
    Disjoint (treePathDiffFinset hG o a b) (treePathDiffFinset hG o b a) :=
  disjoint_sdiff_sdiff

private lemma exists_lca_ancestorFinset (hG : G.IsTree) (o a b : V) :
    ∃ c : V, hG.IsAncestor o c a ∧ hG.IsAncestor o c b ∧
      (∀ w : V, hG.IsAncestor o w a → hG.IsAncestor o w b → hG.IsAncestor o w c) ∧
      G.dist a b = G.dist c a + G.dist c b := by
  classical
  let I : Finset V := hG.ancestorFinset o a ∩ hG.ancestorFinset o b
  have hI_ne : I.Nonempty := ⟨o, Finset.mem_inter.mpr
    ⟨root_mem_ancestorFinset hG o a, root_mem_ancestorFinset hG o b⟩⟩
  obtain ⟨c, hcI, hc_max⟩ := I.exists_max_image (G.dist o) hI_ne
  obtain ⟨hca, hcb⟩ := Finset.mem_inter.mp hcI
  rw [hG.mem_ancestorFinset_iff] at hca hcb
  have hanc_of_mem_ca : ∀ {w : V}, hG.IsAncestor o w a →
      w ∈ (hG.uniquePath c a).support → hG.IsAncestor o c w := by
    intro w hwa hcw
    rw [hG.isAncestor_iff_dist_add_dist_eq]
    have h1 := hG.isAncestor_iff_dist_add_dist_eq.mp hca
    have h2 := hG.isAncestor_iff_dist_add_dist_eq.mp hwa
    have h3 := hG.dist_add_dist_eq_of_mem_uniquePath_support hcw
    omega
  have hI_le : ∀ w : V, hG.IsAncestor o w a → hG.IsAncestor o w b → hG.IsAncestor o w c := by
    intro w hwa hwb
    have hwI : w ∈ I := Finset.mem_inter.mpr
      ⟨(hG.mem_ancestorFinset_iff).mpr hwa, (hG.mem_ancestorFinset_iff).mpr hwb⟩
    have hw_supp : w ∈ (hG.uniquePath o a).support := (hG.isAncestor_def o w a).mp hwa
    rw [← hG.uniquePath_append_of_mem_support ((hG.isAncestor_def o c a).mp hca)] at hw_supp
    rcases (Walk.mem_support_append_iff _ _).mp hw_supp with hwc | hcw
    · exact (hG.isAncestor_def o w c).mpr hwc
    · have hcw_eq : c = w := by
        by_contra hne
        have hlt : G.vertexLength o c < G.vertexLength o w :=
          hG.vertexLength_lt_of_isAncestor_ne (hanc_of_mem_ca hwa hcw) hne
        have hle : G.dist o w ≤ G.dist o c := hc_max w hwI
        rw [G.vertexLength_def, G.vertexLength_def] at hlt
        omega
      subst hcw_eq
      exact hG.isAncestor_refl o c
  refine ⟨c, hca, hcb, hI_le, ?_⟩
  let p : G.Walk a c := hG.uniquePath a c
  let q : G.Walk c b := hG.uniquePath c b
  have hpq_path : (p.append q).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr ⟨(hG.uniquePath_isPath a c).support_nodup,
      (hG.uniquePath_isPath c b).support_nodup.tail, ?_⟩
    rintro x hxp _ hxq rfl
    have hxc_a : x ∈ (hG.uniquePath c a).support := by
      rw [← hG.uniquePath_reverse a c, Walk.support_reverse, List.mem_reverse]
      exact hxp
    have hxa : hG.IsAncestor o x a := by
      rw [hG.isAncestor_def,
        ← hG.uniquePath_append_of_mem_support ((hG.isAncestor_def o c a).mp hca)]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hxc_a)
    have hxb : hG.IsAncestor o x b := by
      rw [hG.isAncestor_def,
        ← hG.uniquePath_append_of_mem_support ((hG.isAncestor_def o c b).mp hcb)]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inr (List.mem_of_mem_tail hxq))
    have hxc : x = c := hG.isAncestor_antisymm (hI_le x hxa hxb) (hanc_of_mem_ca hxa hxc_a)
    subst hxc
    have hnodup : q.support.Nodup := (hG.uniquePath_isPath x b).support_nodup
    cases hq_supp : q.support with
    | nil => exact absurd hq_supp (Walk.support_ne_nil q)
    | cons hd tl =>
      have hhd : hd = x := by simpa [hq_supp] using Walk.head_support q
      subst hhd
      rw [hq_supp] at hnodup hxq
      exact (List.nodup_cons.mp hnodup).1 hxq
  have heq : p.append q = hG.uniquePath a b := hG.uniquePath_eq_of_isPath hpq_path
  rw [← hG.uniquePath_length_eq_dist a b, ← heq, Walk.length_append,
    hG.uniquePath_length_eq_dist a c, hG.uniquePath_length_eq_dist c b,
    dist_comm (u := a) (v := c)]

/-- Symmetric-difference path cardinality identity: the sum of the cardinalities of
`U \ V` and `V \ U` for the root paths `U` of `a` and `V` of `b` equals `G.dist a b`. -/
theorem card_treePathDiffFinset_add [DecidableEq V] (hG : G.IsTree) (o a b : V) :
    (treePathDiffFinset hG o a b).card + (treePathDiffFinset hG o b a).card = G.dist a b := by
  obtain ⟨c, hca, hcb, hI_le, hdist_ab⟩ := exists_lca_ancestorFinset hG o a b
  have hinter : hG.ancestorFinset o a ∩ hG.ancestorFinset o b = hG.ancestorFinset o c := by
    ext w
    simp only [Finset.mem_inter, hG.mem_ancestorFinset_iff]
    exact ⟨fun ⟨hwa, hwb⟩ ↦ hI_le w hwa hwb,
      fun hwc ↦ ⟨hG.isAncestor_trans hwc hca, hG.isAncestor_trans hwc hcb⟩⟩
  have hcard_ab : (treePathDiffFinset hG o a b).card + (hG.ancestorFinset o c).card =
      (hG.ancestorFinset o a).card := by
    rw [treePathDiffFinset_def, ← hinter,
      ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hcard_ba : (treePathDiffFinset hG o b a).card + (hG.ancestorFinset o c).card =
      (hG.ancestorFinset o b).card := by
    rw [treePathDiffFinset_def, ← hinter, Finset.inter_comm,
      ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  simp only [hG.card_ancestorFinset, G.vertexLength_def] at hcard_ab hcard_ba
  have hda := hG.isAncestor_iff_dist_add_dist_eq.mp hca
  have hdb := hG.isAncestor_iff_dist_add_dist_eq.mp hcb
  omega

/-- Subtracting sums over the root-to-`a` and root-to-`b` paths cancels their common ancestor
prefix, leaving the difference of sums over the one-sided path differences. -/
theorem sum_ancestorFinset_sub_eq {M : Type*} [AddCommGroup M] [DecidableEq V]
    (hG : G.IsTree) (o : V) (x : V → M) (a b : V) :
    (∑ w ∈ hG.ancestorFinset o a, x w) - (∑ w ∈ hG.ancestorFinset o b, x w) =
      (∑ w ∈ treePathDiffFinset hG o a b, x w) -
        (∑ w ∈ treePathDiffFinset hG o b a, x w) := by
  let A := hG.ancestorFinset o a
  let B := hG.ancestorFinset o b
  have hA : ∑ w ∈ A, x w = (∑ w ∈ A \ B, x w) + ∑ w ∈ A ∩ B, x w := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∑ w ∈ B, x w = (∑ w ∈ B \ A, x w) + ∑ w ∈ A ∩ B, x w := by
    rw [Finset.inter_comm A B, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  rw [treePathDiffFinset_def, treePathDiffFinset_def]
  change (∑ w ∈ A, x w) - (∑ w ∈ B, x w) = (∑ w ∈ A \ B, x w) - (∑ w ∈ B \ A, x w)
  rw [hA, hB]
  abel

/-- In a locally finite rooted tree `(G, o)`, tending to infinity in root distance
`G.vertexLength o` coincides with tending along `Filter.cofinite`. -/
theorem comap_vertexLength_atTop_eq_cofinite [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    Filter.comap (G.vertexLength o) Filter.atTop = (Filter.cofinite : Filter V) := by
  ext s
  rw [Filter.mem_comap, Filter.mem_cofinite]
  constructor
  · rintro ⟨t, ht, hts⟩
    obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp ht
    refine (hG.finite_vertexLength_le o R).subset fun v hv ↦ ?_
    rw [Set.mem_ofPred_eq]
    by_contra hgt
    exact hv (hts (hR (G.vertexLength o v) (by omega)))
  · intro hs
    obtain ⟨R, hR⟩ := (hs.image (G.vertexLength o)).bddAbove
    refine ⟨Set.Ici (R + 1), Filter.Ici_mem_atTop (R + 1), fun v hv ↦ ?_⟩
    by_contra hnot
    have hle : G.vertexLength o v ≤ R := hR ⟨v, hnot, rfl⟩
    have hge : R + 1 ≤ G.vertexLength o v := hv
    omega

end AncestorsAndPaths

section SectorIndicators

variable {V : Type*} {G : SimpleGraph V}

/-- At the root `o`, the indicator of `hG.sector o w` equals the singleton indicator of `{w}`. -/
theorem indicator_sector_root {R : Type*} [Ring R] (hG : G.IsTree) (o w : V) :
    Set.indicator (hG.sector o w) (fun _ ↦ (1 : R)) o =
      Set.indicator ({w} : Set V) (fun _ ↦ (1 : R)) o := by
  by_cases hwo : o = w
  · subst hwo
    simp
  · have hnot : o ∉ hG.sector o w := by
      rw [hG.mem_sector_iff, hG.isAncestor_root_iff]
      exact Ne.symm hwo
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem (by simpa using hwo)]

/-- Discrete difference of a sector indicator across `(v, v⁻)` for `v ≠ o`: equals the
singleton indicator of `{w}` evaluated at `v`. -/
theorem indicator_sector_sub_treeParent {R : Type*} [Ring R] (hG : G.IsTree) {o v : V}
    (hv : v ≠ o) (w : V) :
    Set.indicator (hG.sector o w) (fun _ ↦ (1 : R)) v -
        Set.indicator (hG.sector o w) (fun _ ↦ (1 : R)) (hG.treeParent o v) =
      Set.indicator ({w} : Set V) (fun _ ↦ (1 : R)) v := by
  by_cases hvw : v = w
  · subst hvw
    have hmem : v ∈ hG.sector o v := hG.self_mem_sector o v
    have hnot : hG.treeParent o v ∉ hG.sector o v := by
      rw [hG.mem_sector_iff]
      intro hanc
      exact (hG.adj_treeParent hv).ne
        (hG.isAncestor_antisymm (hG.treeParent_isAncestor hv) hanc)
    rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, Set.indicator_of_mem (by simp),
      sub_zero]
  · rw [Set.indicator_of_notMem (s := ({w} : Set V)) (by simpa using hvw)]
    by_cases hp : hG.treeParent o v ∈ hG.sector o w
    · have hv_mem : v ∈ hG.sector o w :=
        hG.isAncestor_trans hp (hG.treeParent_isAncestor hv)
      rw [Set.indicator_of_mem hv_mem, Set.indicator_of_mem hp, sub_self]
    · have hv_not : v ∉ hG.sector o w := by
        intro hv_mem
        rw [hG.mem_sector_iff, hG.isAncestor_iff_eq_or_isAncestor_treeParent hv] at hv_mem
        rcases hv_mem with rfl | hp'
        · exact hvw rfl
        · exact hp hp'
      rw [Set.indicator_of_notMem hv_not, Set.indicator_of_notMem hp, sub_self]

/-- At the root `o`, no child of `w` equals `o`, so the child-sum indicator vanishes at `o`. -/
theorem indicator_singleton_root {R : Type*} [Ring R] [G.LocallyFinite] (hG : G.IsTree)
    (o w : V) :
    Set.indicator ({w} : Set V) (fun _ ↦ (1 : R)) o =
      Set.indicator ({w} : Set V) (fun _ ↦ (1 : R)) o -
        ∑ u ∈ hG.childrenFinset o w, Set.indicator ({u} : Set V) (fun _ ↦ (1 : R)) o := by
  have hsum : ∑ u ∈ hG.childrenFinset o w,
      Set.indicator ({u} : Set V) (fun _ ↦ (1 : R)) o = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hu_ne : u ≠ o := ((hG.mem_childrenFinset_iff).mp hu).ne_root
    exact Set.indicator_of_notMem (by simp [Ne.symm hu_ne]) _
  rw [hsum, sub_zero]

/-- Discrete difference of a singleton indicator across `(v, v⁻)` for `v ≠ o` in a locally finite
rooted tree: equals `1` if `v = w`, `-1` if `hG.IsChild o w v`, and `0` otherwise. -/
theorem indicator_singleton_sub_treeParent {R : Type*} [Ring R] [G.LocallyFinite]
    (hG : G.IsTree) {o v : V} (hv : v ≠ o) (w : V) :
    Set.indicator ({w} : Set V) (fun _ ↦ (1 : R)) v -
        Set.indicator ({w} : Set V) (fun _ ↦ (1 : R)) (hG.treeParent o v) =
      Set.indicator ({w} : Set V) (fun _ ↦ (1 : R)) v -
        ∑ u ∈ hG.childrenFinset o w, Set.indicator ({u} : Set V) (fun _ ↦ (1 : R)) v := by
  classical
  have hmem_iff : v ∈ hG.childrenFinset o w ↔ hG.treeParent o v = w := by
    rw [hG.mem_childrenFinset_iff]
    exact ⟨fun hc ↦ hG.isAncestor_treeParent_of_isChild hc,
      fun hpar ↦ hpar ▸ hG.isChild_treeParent hv⟩
  by_cases hpar : hG.treeParent o v = w
  · have hvc : v ∈ hG.childrenFinset o w := hmem_iff.mpr hpar
    have hvne : v ≠ w := by
      intro h
      rw [← h] at hpar
      exact (hG.adj_treeParent hv).ne hpar
    have hsum : ∑ u ∈ hG.childrenFinset o w,
        Set.indicator ({u} : Set V) (fun _ ↦ (1 : R)) v = 1 := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ huv
        simp [Ne.symm huv]
      · intro hnot
        exact absurd hvc hnot
    rw [hpar, Set.indicator_of_notMem (by simpa using hvne),
      Set.indicator_of_mem (by simp), hsum]
  · have hvnot : v ∉ hG.childrenFinset o w := fun hc ↦ hpar (hmem_iff.mp hc)
    have hsum : ∑ u ∈ hG.childrenFinset o w,
        Set.indicator ({u} : Set V) (fun _ ↦ (1 : R)) v = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have huv : v ≠ u := fun h ↦ hvnot (h ▸ hu)
      simp [huv]
    have hnot_par : hG.treeParent o v ∉ ({w} : Set V) := by simpa using hpar
    rw [Set.indicator_of_notMem hnot_par, hsum]

end SectorIndicators

section PaperRootedTree

variable {V : Type*} {G : SimpleGraph V}

/-- The standing rooted-tree hypothesis from the paper: every vertex `v ∈ T` has at least one
child in `(G, o)` (so only the root `o` may have degree `1`, and every branch is infinite). -/
def IsPaperRootedTree (G : SimpleGraph V) (hG : G.IsTree) (o : V) : Prop :=
  ∀ v : V, (hG.children o v).Nonempty

/-- Equivalence characterizing `IsPaperRootedTree`. -/
@[simp, grind =]
theorem isPaperRootedTree_iff {hG : G.IsTree} {o : V} :
    IsPaperRootedTree G hG o ↔ ∀ v : V, (hG.children o v).Nonempty :=
  Iff.rfl

/-- Definitional unfolding of `IsPaperRootedTree`. -/
theorem isPaperRootedTree_def (G : SimpleGraph V) (hG : G.IsTree) (o : V) :
    IsPaperRootedTree G hG o = ∀ v : V, (hG.children o v).Nonempty :=
  propext isPaperRootedTree_iff

/-- Every rooted tree satisfying `IsPaperRootedTree` has a nontrivial vertex type. -/
theorem IsPaperRootedTree.nontrivial {hG : G.IsTree} {o : V} (h : IsPaperRootedTree G hG o) :
    Nontrivial V := by
  obtain ⟨c, hc⟩ := h o
  exact ⟨⟨c, o, hc.ne_root⟩⟩

/-- Every rooted tree satisfying `IsPaperRootedTree` has infinitely many vertices. -/
theorem IsPaperRootedTree.infinite {hG : G.IsTree} {o : V} (h : IsPaperRootedTree G hG o) :
    Infinite V := by
  classical
  let step : V → V := fun v ↦ Classical.choose (h v)
  have hstep : ∀ v : V, hG.IsChild o v (step v) := fun v ↦ Classical.choose_spec (h v)
  have hlen : ∀ n : ℕ, G.vertexLength o (step^[n] o) = n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', (hstep (step^[n] o)).vertexLength_eq, ih]
  refine Infinite.of_injective (fun n : ℕ ↦ step^[n] o) fun m n hmn ↦ ?_
  have hd := congrArg (G.vertexLength o) hmn
  rwa [hlen m, hlen n] at hd

private lemma degree_eq_card_childrenFinset_add_one [G.LocallyFinite] (hG : G.IsTree) {o v : V}
    (hv : v ≠ o) : G.degree v = (hG.childrenFinset o v).card + 1 := by
  classical
  have hnotMem : hG.treeParent o v ∉ hG.childrenFinset o v := by
    rw [hG.mem_childrenFinset_iff]
    intro hc
    have h1 := hG.vertexLength_treeParent_add_one hv
    have h2 := hc.vertexLength_eq
    omega
  have hneig : G.neighborFinset v = insert (hG.treeParent o v) (hG.childrenFinset o v) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, hG.mem_childrenFinset_iff]
    constructor
    · intro hadj
      rcases adj_imp_treeParent_eq hG o hadj with ⟨_, hpar⟩ | ⟨hw, hpar⟩
      · exact Or.inl hpar.symm
      · exact Or.inr (hpar ▸ hG.isChild_treeParent hw)
    · rintro (rfl | hc)
      · exact (hG.adj_treeParent hv).symm
      · exact hc.adj
  rw [← card_neighborFinset_eq_degree, hneig, Finset.card_insert_of_notMem hnotMem]

/-- On a locally finite nontrivial rooted tree `(G, o)`, `IsPaperRootedTree` is equivalent to the
paper's standing condition that no non-root vertex has degree `1`. -/
theorem isPaperRootedTree_iff_degree_ne_one [G.LocallyFinite] [Nontrivial V]
    (hG : G.IsTree) (o : V) :
    IsPaperRootedTree G hG o ↔ ∀ v : V, v ≠ o → G.degree v ≠ 1 := by
  constructor
  · intro h v hv
    rw [degree_eq_card_childrenFinset_add_one hG hv]
    obtain ⟨w, hw⟩ := h v
    have hpos : 0 < (hG.childrenFinset o v).card :=
      Finset.card_pos.mpr ⟨w, (hG.mem_childrenFinset_iff).mpr hw⟩
    omega
  · intro hdeg v
    by_cases hv : v = o
    · subst hv
      obtain ⟨u, hu⟩ := exists_ne v
      have hadj : G.Adj v (hG.uniquePath v u).snd :=
        (hG.uniquePath v u).adj_snd (Walk.not_nil_of_ne hu.symm)
      rcases adj_imp_treeParent_eq hG v hadj with ⟨hno, -⟩ | ⟨hw, hpar⟩
      · exact (hno rfl).elim
      · exact ⟨(hG.uniquePath v u).snd, (hG.treeParent_eq_iff hw).mp hpar⟩
    · have hcard : (hG.childrenFinset o v).card ≠ 0 := by
        have h := hdeg v hv
        rw [degree_eq_card_childrenFinset_add_one hG hv] at h
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
      exact ⟨w, (hG.mem_childrenFinset_iff).mp hw⟩

end PaperRootedTree

section TreeLipschitzMaps

variable {V : Type*}

/-- A self-map `φ : V → V` of a graph `G` is Lipschitz if the metric dilation ratios
`G.dist (φ v) (φ w) / G.dist v w` over distinct vertices `v ≠ w` are bounded above in `ℝ`. -/
def IsTreeLipschitzMap (G : SimpleGraph V) (φ : V → V) : Prop :=
  BddAbove (Set.range fun p : {p : V × V // p.1 ≠ p.2} ↦
    (G.dist (φ p.1.1) (φ p.1.2) : ℝ) / (G.dist p.1.1 p.1.2 : ℝ))

/-- Equivalence characterizing `IsTreeLipschitzMap`. -/
@[simp, grind =]
theorem isTreeLipschitzMap_iff (G : SimpleGraph V) (φ : V → V) :
    IsTreeLipschitzMap G φ ↔
      BddAbove (Set.range fun p : {p : V × V // p.1 ≠ p.2} ↦
        (G.dist (φ p.1.1) (φ p.1.2) : ℝ) / (G.dist p.1.1 p.1.2 : ℝ)) :=
  Iff.rfl

/-- Definitional unfolding of `IsTreeLipschitzMap`. -/
theorem isTreeLipschitzMap_def (G : SimpleGraph V) (φ : V → V) :
    IsTreeLipschitzMap G φ =
      BddAbove (Set.range fun p : {p : V × V // p.1 ≠ p.2} ↦
        (G.dist (φ p.1.1) (φ p.1.2) : ℝ) / (G.dist p.1.1 p.1.2 : ℝ)) :=
  propext (isTreeLipschitzMap_iff G φ)

/-- The Lipschitz constant
`L_φ = sup_{v ≠ w} dist(φ(v), φ(w)) / dist(v, w)` of a self-map `φ : V → V`. -/
@[expose] noncomputable def treeLipschitzConst (G : SimpleGraph V) (φ : V → V) : ℝ :=
  ⨆ p : {p : V × V // p.1 ≠ p.2},
    (G.dist (φ p.1.1) (φ p.1.2) : ℝ) / (G.dist p.1.1 p.1.2 : ℝ)

/-- Definitional unfolding of `treeLipschitzConst`. -/
theorem treeLipschitzConst_def (G : SimpleGraph V) (φ : V → V) :
    treeLipschitzConst G φ =
      ⨆ p : {p : V × V // p.1 ≠ p.2},
        (G.dist (φ p.1.1) (φ p.1.2) : ℝ) / (G.dist p.1.1 p.1.2 : ℝ) :=
  rfl

/-- The Lipschitz constant `treeLipschitzConst G φ` is nonnegative. -/
theorem treeLipschitzConst_nonneg (G : SimpleGraph V) (φ : V → V) :
    0 ≤ treeLipschitzConst G φ := by
  rw [treeLipschitzConst_def]
  exact Real.iSup_nonneg fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

variable {G : SimpleGraph V}

private lemma dist_map_le_mul_of_parent_bound (hG : G.IsTree) (o : V) (φ : V → V) {K : ℕ}
    (hK : ∀ u : V, u ≠ o → G.dist (φ u) (φ (hG.treeParent o u)) ≤ K) (v w : V) :
    G.dist (φ v) (φ w) ≤ K * G.dist v w := by
  have hadj_le : ∀ {x y : V}, G.Adj x y → G.dist (φ x) (φ y) ≤ K := fun {x y} hxy ↦ by
    rcases adj_imp_treeParent_eq hG o hxy with ⟨hx, hpar⟩ | ⟨hy, hpar⟩
    · exact hpar ▸ hK x hx
    · rw [dist_comm]; exact hpar ▸ hK y hy
  have hwalk : ∀ {x y : V} (p : G.Walk x y), G.dist (φ x) (φ y) ≤ K * p.length := by
    intro x y p
    induction p with
    | nil => simp
    | @cons a b c hab tail ih =>
      calc G.dist (φ a) (φ c)
          ≤ G.dist (φ a) (φ b) + G.dist (φ b) (φ c) := hG.connected.dist_triangle
        _ ≤ K + K * tail.length := Nat.add_le_add (hadj_le hab) ih
        _ = K * (Walk.cons hab tail).length := by
          rw [Walk.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  simpa [hG.uniquePath_length_eq_dist v w] using hwalk (hG.uniquePath v w)

private lemma ratio_parent_eq (hG : G.IsTree) (o : V) (φ : V → V) {u : V} (hu : u ≠ o) :
    (G.dist (φ u) (φ (hG.treeParent o u)) : ℝ) /
        (G.dist u (hG.treeParent o u) : ℝ) =
      (G.dist (φ u) (φ (hG.treeParent o u)) : ℝ) := by
  rw [G.dist_comm (u := u) (v := hG.treeParent o u),
    dist_eq_one_iff_adj.mpr (hG.adj_treeParent hu), Nat.cast_one, div_one]

/-- On a rooted tree `(G, o)`, a self-map `φ` is Lipschitz iff the parent-step image distances
`G.dist (φ u) (φ (hG.treeParent o u))` over `u ≠ o` are bounded above. -/
theorem isTreeLipschitzMap_iff_bddAbove_parent (hG : G.IsTree) (o : V) (φ : V → V) :
    IsTreeLipschitzMap G φ ↔
      BddAbove (Set.range fun u : {v : V // v ≠ o} ↦
        G.dist (φ u.1) (φ (hG.treeParent o u.1))) := by
  rw [isTreeLipschitzMap_iff]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨Nat.floor (max B 0), ?_⟩
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    have hle : (G.dist (φ u) (φ (hG.treeParent o u)) : ℝ) ≤ max B 0 := by
      have hp : (G.dist (φ u) (φ (hG.treeParent o u)) : ℝ) /
          (G.dist u (hG.treeParent o u) : ℝ) ≤ B :=
        hB ⟨⟨(u, hG.treeParent o u), (hG.adj_treeParent hu).ne.symm⟩, rfl⟩
      rw [ratio_parent_eq hG o φ hu] at hp
      exact hp.trans (le_max_left B 0)
    exact (Nat.le_floor_iff (le_max_right B 0)).mpr hle
  · rintro ⟨K, hK⟩
    refine ⟨(K : ℝ), ?_⟩
    rintro _ ⟨⟨⟨v, w⟩, hvw⟩, rfl⟩
    have hpos : (0 : ℝ) < (G.dist v w : ℝ) :=
      Nat.cast_pos.mpr (hG.connected.pos_dist_of_ne hvw)
    rw [div_le_iff₀ hpos]
    have hnat : G.dist (φ v) (φ w) ≤ K * G.dist v w :=
      dist_map_le_mul_of_parent_bound hG o φ (fun u hu ↦ hK ⟨⟨u, hu⟩, rfl⟩) v w
    exact_mod_cast hnat

/-- Global Lipschitz inequality on a tree: for every Lipschitz self-map `φ`,
`G.dist (φ v) (φ w) ≤ treeLipschitzConst G φ * G.dist v w`. -/
theorem dist_map_le_treeLipschitzConst_mul (hG : G.IsTree) {φ : V → V}
    (hφ : IsTreeLipschitzMap G φ) (v w : V) :
    (G.dist (φ v) (φ w) : ℝ) ≤ treeLipschitzConst G φ * (G.dist v w : ℝ) := by
  by_cases hvw : v = w
  · subst hvw
    simp
  · have hpos : (0 : ℝ) < (G.dist v w : ℝ) :=
      Nat.cast_pos.mpr (hG.connected.pos_dist_of_ne hvw)
    rw [← div_le_iff₀ hpos, treeLipschitzConst_def]
    exact le_ciSup ((isTreeLipschitzMap_iff G φ).mp hφ) ⟨(v, w), hvw⟩

/-- Allen--Colonna--Easley attainment property: for any Lipschitz self-map `φ` of a nontrivial
rooted tree `(G, o)`, there exists `u ≠ o` achieving `G.dist (φ u) (φ (hG.treeParent o u)) =
treeLipschitzConst G φ`. -/
theorem exists_dist_parent_eq_treeLipschitzConst [Nontrivial V] (hG : G.IsTree) (o : V)
    {φ : V → V} (hφ : IsTreeLipschitzMap G φ) :
    ∃ u : V, u ≠ o ∧
      (G.dist (φ u) (φ (hG.treeParent o u)) : ℝ) = treeLipschitzConst G φ := by
  classical
  obtain ⟨M, hM⟩ := (isTreeLipschitzMap_iff_bddAbove_parent hG o φ).mp hφ
  let S : Finset ℕ := (Finset.range (M + 1)).filter fun k ↦
    ∃ u : V, u ≠ o ∧ G.dist (φ u) (φ (hG.treeParent o u)) = k
  obtain ⟨u₀, hu₀⟩ := exists_ne o
  have hS_ne : S.Nonempty := by
    refine ⟨G.dist (φ u₀) (φ (hG.treeParent o u₀)), Finset.mem_filter.mpr ⟨?_, u₀, hu₀, rfl⟩⟩
    rw [Finset.mem_range]
    have hle : G.dist (φ u₀) (φ (hG.treeParent o u₀)) ≤ M := hM ⟨⟨u₀, hu₀⟩, rfl⟩
    omega
  let K : ℕ := S.max' hS_ne
  obtain ⟨_, u, hu, huK⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  have hK_ub : ∀ v : V, v ≠ o → G.dist (φ v) (φ (hG.treeParent o v)) ≤ K := by
    intro v hv
    refine Finset.le_max' S _ (Finset.mem_filter.mpr ⟨?_, v, hv, rfl⟩)
    rw [Finset.mem_range]
    have hle : G.dist (φ v) (φ (hG.treeParent o v)) ≤ M := hM ⟨⟨v, hv⟩, rfl⟩
    omega
  refine ⟨u, hu, le_antisymm ?_ ?_⟩
  · have hp : (G.dist (φ u) (φ (hG.treeParent o u)) : ℝ) /
        (G.dist u (hG.treeParent o u) : ℝ) ≤ treeLipschitzConst G φ := by
      rw [treeLipschitzConst_def]
      exact le_ciSup ((isTreeLipschitzMap_iff G φ).mp hφ)
        ⟨(u, hG.treeParent o u), (hG.adj_treeParent hu).ne.symm⟩
    rwa [ratio_parent_eq hG o φ hu] at hp
  · rw [huK, treeLipschitzConst_def]
    have hne_pair : Nonempty {p : V × V // p.1 ≠ p.2} := ⟨⟨(u₀, o), hu₀⟩⟩
    refine ciSup_le fun ⟨⟨v, w⟩, hvw⟩ ↦ ?_
    have hpos : (0 : ℝ) < (G.dist v w : ℝ) :=
      Nat.cast_pos.mpr (hG.connected.pos_dist_of_ne hvw)
    rw [div_le_iff₀ hpos]
    exact_mod_cast dist_map_le_mul_of_parent_bound hG o φ hK_ub v w

/-- On a nontrivial rooted tree `(G, o)`, `treeLipschitzConst G φ` equals the supremum of
`G.dist (φ u) (φ (hG.treeParent o u))` over `u ≠ o`. -/
theorem treeLipschitzConst_eq_iSup_parent [Nontrivial V] (hG : G.IsTree) (o : V)
    {φ : V → V} (hφ : IsTreeLipschitzMap G φ) :
    treeLipschitzConst G φ =
      ⨆ u : {v : V // v ≠ o}, (G.dist (φ u.1) (φ (hG.treeParent o u.1)) : ℝ) := by
  obtain ⟨M, hM⟩ := (isTreeLipschitzMap_iff_bddAbove_parent hG o φ).mp hφ
  have hbdd : BddAbove (Set.range fun u : {v : V // v ≠ o} ↦
      (G.dist (φ u.1) (φ (hG.treeParent o u.1)) : ℝ)) := by
    refine ⟨(M : ℝ), ?_⟩
    rintro _ ⟨u, rfl⟩
    exact Nat.cast_le.mpr (hM ⟨u, rfl⟩)
  obtain ⟨u, hu, hu_eq⟩ := exists_dist_parent_eq_treeLipschitzConst hG o hφ
  have hne_sub : Nonempty {v : V // v ≠ o} := ⟨⟨u, hu⟩⟩
  apply le_antisymm
  · rw [← hu_eq]
    exact le_ciSup hbdd ⟨u, hu⟩
  · refine ciSup_le fun ⟨v, hv⟩ ↦ ?_
    have hp : (G.dist (φ v) (φ (hG.treeParent o v)) : ℝ) /
        (G.dist v (hG.treeParent o v) : ℝ) ≤ treeLipschitzConst G φ := by
      rw [treeLipschitzConst_def]
      exact le_ciSup ((isTreeLipschitzMap_iff G φ).mp hφ)
        ⟨(v, hG.treeParent o v), (hG.adj_treeParent hv).ne.symm⟩
    rwa [ratio_parent_eq hG o φ hv] at hp

end TreeLipschitzMaps

section ConcreteTrees

private lemma hasse_nat_adj_iff {k l : ℕ} :
    (hasse ℕ).Adj k l ↔ k + 1 = l ∨ l + 1 = k := by
  simp [hasse_adj, Order.covBy_iff_add_one_eq]

/-- Adjacency on `SimpleGraph.hasse ℕ` holds iff `Nat.dist k l = 1`. -/
theorem hasse_nat_adj_iff_dist_eq_one {k l : ℕ} :
    (hasse ℕ).Adj k l ↔ Nat.dist k l = 1 := by
  rw [hasse_nat_adj_iff, Nat.dist]
  omega

/-- The one-ended ray `SimpleGraph.hasse ℕ` is a tree. -/
theorem isTree_hasse_nat : (hasse ℕ).IsTree :=
  ⟨⟨preconnected_hasse_of_succOrder ℕ⟩, isAcyclic_hasse_of_linearOrder ℕ⟩

/-- Local finiteness of `SimpleGraph.hasse ℕ`. -/
noncomputable scoped instance instLocallyFiniteHasseNat : (hasse ℕ).LocallyFinite := fun k ↦ by
  have hset : (hasse ℕ).neighborSet k ⊆ ({k + 1, k - 1} : Set ℕ) := by
    intro l hl
    rw [mem_neighborSet, hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq] at hl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  exact Set.Finite.fintype ((Set.toFinite ({k + 1, k - 1} : Set ℕ)).subset hset)

/-- Exact graph distance on `SimpleGraph.hasse ℕ`: `(hasse ℕ).dist k l = Nat.dist k l`. -/
@[scoped simp]
theorem dist_hasse_nat (k l : ℕ) : (hasse ℕ).dist k l = Nat.dist k l := by
  wlog hkl : k ≤ l generalizing k l
  · rw [dist_comm, Nat.dist_comm]
    exact this l k (Nat.le_of_not_le hkl)
  have hwalk_le : ∀ {u v : ℕ} (p : (hasse ℕ).Walk u v), Nat.dist u v ≤ p.length := by
    intro u v p
    induction p with
    | nil => simp
    | @cons a b c hab tail ih =>
      have hab' := hasse_nat_adj_iff.mp hab
      rw [Walk.length_cons, Nat.dist] at *
      omega
  have hwalk_up : ∀ (u n : ℕ), ∃ p : (hasse ℕ).Walk u (u + n), p.length = n := by
    intro u n
    induction n generalizing u with
    | zero => exact ⟨.nil, rfl⟩
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih (u + 1)
      have hadj : (hasse ℕ).Adj u (u + 1) := hasse_nat_adj_iff.mpr (Or.inl rfl)
      exact ⟨(Walk.cons hadj p).copy rfl (by omega), by simp [hp]⟩
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hwalk_up k (l - k)
    have hdist : (hasse ℕ).dist k l ≤ l - k := by
      simpa [hp] using (hasse ℕ).dist_le (p.copy rfl (Nat.add_sub_of_le hkl))
    have heq : l - k = Nat.dist k l := by rw [Nat.dist]; omega
    rwa [heq] at hdist
  · obtain ⟨p, hp⟩ := isTree_hasse_nat.connected.exists_walk_length_eq_dist k l
    rw [← hp]
    exact hwalk_le p

/-- Root distance in `(SimpleGraph.hasse ℕ, 0)` equals `j`. -/
@[scoped simp]
theorem vertexLength_hasse_nat (j : ℕ) : (hasse ℕ).vertexLength 0 j = j := by
  rw [vertexLength_def, dist_hasse_nat, Nat.dist_zero_left]

/-- In `(SimpleGraph.hasse ℕ, 0)`, the parent of `j ≠ 0` is `j - 1`. -/
@[scoped simp]
theorem treeParent_hasse_nat {j : ℕ} (hj : j ≠ 0) :
    isTree_hasse_nat.treeParent 0 j = j - 1 := by
  refine (isTree_hasse_nat.treeParent_eq_iff hj).mpr ?_
  rw [isTree_hasse_nat.isChild_iff_adj_and_dist_eq, hasse_nat_adj_iff,
    dist_hasse_nat, dist_hasse_nat, Nat.dist_zero_left, Nat.dist_zero_left]
  exact ⟨Or.inl (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)),
    (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)).symm⟩

/-- In `(SimpleGraph.hasse ℕ, 0)`, the child finset of `j` is `{j + 1}`. -/
@[scoped simp]
theorem childrenFinset_hasse_nat (j : ℕ) :
    isTree_hasse_nat.childrenFinset 0 j = {j + 1} := by
  ext w
  rw [isTree_hasse_nat.mem_childrenFinset_iff, isTree_hasse_nat.isChild_iff_adj_and_dist_eq,
    hasse_nat_adj_iff, dist_hasse_nat, dist_hasse_nat, Nat.dist_zero_left, Nat.dist_zero_left,
    Finset.mem_singleton]
  omega

/-- In `(SimpleGraph.hasse ℕ, 0)`, the root-path `ancestorFinset` of `j` is `Finset.range (j + 1)`.
-/
@[scoped simp]
theorem ancestorFinset_hasse_nat (j : ℕ) :
    isTree_hasse_nat.ancestorFinset 0 j = Finset.range (j + 1) := by
  ext w
  rw [isTree_hasse_nat.mem_ancestorFinset_iff, isTree_hasse_nat.isAncestor_iff_dist_add_dist_eq,
    Finset.mem_range, dist_hasse_nat, dist_hasse_nat, dist_hasse_nat, Nat.dist_zero_left,
    Nat.dist_zero_left, Nat.dist]
  omega

/-- In `(SimpleGraph.hasse ℕ, 0)`, the sector of `w` is `Set.Ici w`. -/
@[scoped simp]
theorem sector_hasse_nat (w : ℕ) : isTree_hasse_nat.sector 0 w = Set.Ici w := by
  ext v
  rw [isTree_hasse_nat.mem_sector_iff, isTree_hasse_nat.isAncestor_iff_dist_add_dist_eq,
    dist_hasse_nat, dist_hasse_nat, dist_hasse_nat, Nat.dist_zero_left, Nat.dist_zero_left,
    Nat.dist, Set.mem_Ici]
  omega

/-- The rooted ray `(SimpleGraph.hasse ℕ, 0)` satisfies `IsPaperRootedTree`. -/
theorem isPaperRootedTree_hasse_nat :
    IsPaperRootedTree (hasse ℕ) isTree_hasse_nat 0 := fun j ↦ by
  refine ⟨j + 1, (isTree_hasse_nat.mem_childrenFinset_iff).mp ?_⟩
  rw [childrenFinset_hasse_nat]
  exact Finset.mem_singleton_self (j + 1)

/-- Root distance in `(SimpleGraph.hasse ℤ, 0)` equals `j.natAbs`. -/
@[scoped simp]
theorem vertexLength_hasse_int (j : ℤ) : (hasse ℤ).vertexLength 0 j = j.natAbs := by
  rw [vertexLength_def, dist_hasse_int]
  simp

/-- In `(SimpleGraph.hasse ℤ, 0)`, the parent of `j ≠ 0` is `j - 1` for `0 < j` and `j + 1`
for `j < 0`. -/
theorem treeParent_hasse_int {j : ℤ} (hj : j ≠ 0) :
    isTree_hasse_int.treeParent 0 j = if 0 < j then j - 1 else j + 1 := by
  refine (isTree_hasse_int.treeParent_eq_iff hj).mpr ?_
  rw [isTree_hasse_int.isChild_iff_adj_and_dist_eq, hasse_int_adj_iff,
    dist_hasse_int, dist_hasse_int]
  split_ifs with hpos <;> omega

/-- The bi-infinite integer line `(SimpleGraph.hasse ℤ, 0)` satisfies `IsPaperRootedTree`. -/
theorem isPaperRootedTree_hasse_int :
    IsPaperRootedTree (hasse ℤ) isTree_hasse_int 0 := fun w ↦
  isTree_hasse_int.children_nonempty_of_hasNoTerminalVertices 0 hasNoTerminalVertices_hasse_int w

end ConcreteTrees

end Papers.arxiv_2505_02397
