module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. A. Buslov (Vasily Buslov), "Digraphs of potential barriers: properties of their tree
structure and algorithm for constructing minimum spanning forests", arXiv:2504.14484
(2025-04-20), https://arxiv.org/abs/2504.14484. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import «Papers».arxiv_2504_14484.MergeStep

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recurrent Algorithm for Minimum Spanning Forests of Barrier Digraphs

Formalizes Sections 7.6–7.8 of V. A. Buslov, *Digraphs of potential barriers: properties of
their tree structure and algorithm for constructing minimum spanning forests*
(`arXiv:2504.14484`, snapshot dated 2025-04-20), under standard Lean axioms:

1. **Enlarged-matrix recalculation (`MatrixRecalculation`)**:
   preservation of root potentials, non-incident enlarged graph adjacencies, potentials, and
   barriers, together with the absorber-row/column minimum recalculation rules and witness-edge
   selection (`enlargedPotentialWeight_mergeTreeStep_absorber`,
   `enlargedBarrierWeight_mergeTreeStep_absorber_right`, `witnessEdge_mergeTreeStep_absorber`).
2. **Zero step and root-indexed undirected edge lists (`ZeroStepAndEdgeLists`)**:
   empty-forest base case (`bot_mem_minEnteringForestsK_card`, `enlargedBarrierWeight_bot`),
   component edge lists `componentEdgeFinset`, exact reconstruction
   `reconstructEnteringForest_eq_self`, and component edge-list updates under merging.
3. **Recurrent algorithm, soundness/completeness, and edge nesting (`RecurrentAlgorithm`)**:
   nondeterministic step relation `IsAlgorithmStep`, trace predicate `AlgorithmReachable`, exact
   soundness and completeness `algorithmReachable_iff_mem_minEnteringForestsK`, constructive
   iteration `barrierForestIter`, and procedural undirected edge-set nesting
   (`isAlgorithmStep_edge_ssubset`, `barrierForestIter_edge_ssubset`).
4. **Complexity bounds (`ComplexityBounds`)**:
   `O(N^2)` matrix-update counts (`sum_stepD_potential_comparisons`, `sum_stepD_barrier_updates`)
   and `O(N^3)` scan and total operation counts (`sum_stepA_offDiag_entries_le`,
   `sum_total_algorithm_ops_le`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2504.14484»`:

- `enteringRootFinset_mergeTreeStep`, `enteringTreeFinset_mergeTreeStep_of_ne`,
  `enteringTreeFinset_mergeTreeStep_absorber`, `liftRemainingRoot`
- `enlargedPotentialWeight_mergeTreeStep_of_ne`, `enlargedPotentialWeight_mergeTreeStep_absorber`,
  `enlargedBarrierWeight_mergeTreeStep_absorber_right`, `witnessEdge_mergeTreeStep_absorber`
- `bot_mem_minEnteringForestsK_card`, `enlargedPotentialWeight_bot`, `enlargedBarrierWeight_bot`
- `componentEdgeFinset`, `reconstructEnteringForest`, `reconstructEnteringForest_eq_self`,
  `componentEdgeFinset_mergeTreeStep_of_ne`, `componentEdgeFinset_mergeTreeStep_absorber`
- `IsAlgorithmStep`, `AlgorithmReachable`, `isAlgorithmStep_sound`,
  `algorithmReachable_iff_mem_minEnteringForestsK`, `exists_isAlgorithmStep_of_connected`
- `barrierForestStep`, `barrierForestIter`, `barrierForestIter_mem_minEnteringForestsK`,
  `barrierForestIter_sub_mem_minEnteringForestsK`
- `isAlgorithmStep_edge_ssubset`, `barrierForestIter_edge_ssubset_of_lt`,
  `barrierForestIter_edge_ssubset`
- `card_other_roots_mergeTreeStep`, `card_offDiag_enlarged_matrix`,
  `sum_stepD_potential_comparisons`, `sum_stepD_barrier_updates`, `six_mul_sum_sq_Icc`,
  `sum_stepA_offDiag_entries_le`, `sum_total_algorithm_ops_le`

## Source correspondence

- `main.tex` (snapshot dated 2025-04-20):
  - Section 7.6 (`lines 1022–1053`): `enteringRootFinset_mergeTreeStep`,
    `enteringTreeFinset_mergeTreeStep_of_ne`, `enteringTreeFinset_mergeTreeStep_absorber`,
    `enlargedPotentialWeight_mergeTreeStep_absorber`,
    `enlargedBarrierWeight_mergeTreeStep_absorber_right`, `witnessEdge_mergeTreeStep_absorber`.
  - Section 7.7 (`lines 1054–1090`): `bot_mem_minEnteringForestsK_card`,
    `componentEdgeFinset`, `reconstructEnteringForest_eq_self`, `IsAlgorithmStep`,
    `AlgorithmReachable`, `algorithmReachable_iff_mem_minEnteringForestsK`,
    `barrierForestIter`, `barrierForestIter_mem_minEnteringForestsK`.
  - Section 7.8 (`lines 1091–1113`): `card_other_roots_mergeTreeStep`,
    `sum_stepD_potential_comparisons`, `sum_stepD_barrier_updates`,
    `sum_stepA_offDiag_entries_le`, `sum_total_algorithm_ops_le`.
  - Section 8 (`line 1116`): `isAlgorithmStep_edge_ssubset`, `barrierForestIter_edge_ssubset`.

-/

public section

open Finset Function Relation Digraph SimpleGraph

namespace Papers.arxiv_2504_14484

section MatrixRecalculation
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {F : Digraph V} {y x a b : V}

/-- Root set after merging tree `y` via `(a, b)`: `y` is removed from `F.enteringRootFinset`. -/
theorem enteringRootFinset_mergeTreeStep (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    (hy : y ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b) :
    (mergeTreeStep F y a b).enteringRootFinset =
      @Finset.erase V (Classical.decEq V) F.enteringRootFinset y := by
  let _ := Classical.decEq V; ext r; rw [mem_enteringRootFinset_iff, ← mem_enteringRoots_iff,
    (mergeTreeStep_isDescendant hFD hF hy ha hb hab).1.2.2.2.2.2.1, Set.mem_sdiff,
    Set.mem_singleton_iff, mem_enteringRoots_iff, Finset.mem_erase, mem_enteringRootFinset_iff,
    and_comm]

/-- The absorbing root `x` (containing `b`) remains a root of `mergeTreeStep F y a b`. -/
theorem mem_enteringRootFinset_mergeTreeStep_absorber (hFD : F ≤ G.toDigraph)
    (hF : F.IsEnteringForest) (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b) :
    x ∈ (mergeTreeStep F y a b).enteringRootFinset := by
  let _ := Classical.decEq V; rw [enteringRootFinset_mergeTreeStep hFD hF hy ha hb hab,
    Finset.mem_erase]; exact ⟨fun h ↦ hb (h ▸ hbx), hx⟩

private lemma rtg_merge_to_a (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    (hy : y ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b) {z : V}
    (hz : z ∈ F.enteringTreeFinset y) : ReflTransGen (mergeTreeStep F y a b).Adj z a := by
  have hd := mergeTreeStep_isDescendant hFD hF hy ha hb hab
  obtain ⟨q, hq, _⟩ := hd.2.existsUnique_sink
  have hqa : q = ⟨a, mem_enteringTreeVerts_iff.mpr (mem_enteringTreeFinset_iff.mp ha)⟩ :=
    (ReflTransGen.cases_head (hq.2 ⟨a, _⟩)).elim Eq.symm fun ⟨d, hcd, _⟩ ↦ (hb
      (mem_enteringTreeFinset_iff.mpr (mem_enteringTreeVerts_iff.mp ((hd.1.2.2.2.1.eq_of_adj_left
        (mergeTreeStep_adj_exit ha) (induce_adj.mp hcd)) ▸ d.2)))).elim
  have hl : ∀ {u w : F.enteringTreeVerts y}, ReflTransGen ((mergeTreeStep F y a b).induce _).Adj
      u w → ReflTransGen (mergeTreeStep F y a b).Adj u.1 w.1 := fun h ↦ by
    induction h with | refl => exact .refl | tail _ e ih => exact ih.tail (induce_adj.mp e)
  exact hl (hqa ▸ hq.2 ⟨z, mem_enteringTreeVerts_iff.mpr (mem_enteringTreeFinset_iff.mp hz)⟩)

private lemma rtg_F_to_merge_of_ne (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest) {l : V}
    (hy : y ∈ F.enteringRootFinset) (hl : l ∈ F.enteringRootFinset) (hly : l ≠ y)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b)
    {z : V} (hz : z ∈ F.enteringTreeFinset l) :
    z ∈ (mergeTreeStep F y a b).enteringTreeFinset l := by
  have hd := mergeTreeStep_isDescendant hFD hF hy ha hb hab
  have hdj := hF.disjoint_enteringTreeVerts (mem_enteringRootFinset_iff.mp hl)
    (mem_enteringRootFinset_iff.mp hy) hly
  have hl' : ∀ {u : V}, ReflTransGen F.Adj u l → ReflTransGen (mergeTreeStep F y a b).Adj u l :=
    fun hu ↦ by
      induction hu using ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head _ _ c e ih => exact .head ((hd.1.adj_iff_of_notMem_enteringTreeVerts
          (Set.disjoint_left.mp hdj (.head c e))).mpr c) ih
  exact mem_enteringTreeFinset_iff.mpr (hl' (mem_enteringTreeFinset_iff.mp hz))

private lemma rtg_merge_not_y_to_F (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest) {u w : V}
    (hy : y ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b)
    (huw : ReflTransGen (mergeTreeStep F y a b).Adj u w) (hu : u ∉ F.enteringTreeFinset y) :
    ReflTransGen F.Adj u w := by
  have hd := mergeTreeStep_isDescendant hFD hF hy ha hb hab
  have hu' : u ∉ F.enteringTreeVerts y := by rwa [← coe_enteringTreeFinset F y, Finset.mem_coe]
  clear hu; induction huw using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head c d hcd _ ih =>
    have hcdF := (hd.1.adj_iff_of_notMem_enteringTreeVerts hu').mp hcd
    exact .head hcdF (ih fun hdV ↦ by
      have hm : c ∈ F.inCutSet (F.enteringTreeVerts y) := ⟨hu', d, hdV, hcdF⟩
      rwa [F.inCutSet_enteringTreeVerts_eq_empty y] at hm)

/-- For every remaining root `l ≠ x`, `enteringTreeFinset l` is unchanged by `mergeTreeStep`. -/
theorem enteringTreeFinset_mergeTreeStep_of_ne (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    {l : V} (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b)
    (hl : l ∈ (mergeTreeStep F y a b).enteringRootFinset) (hlx : l ≠ x) :
    (mergeTreeStep F y a b).enteringTreeFinset l = F.enteringTreeFinset l := by
  let _ := Classical.decEq V
  obtain ⟨hly, hlF⟩ :=
    Finset.mem_erase.mp (enteringRootFinset_mergeTreeStep hFD hF hy ha hb hab ▸ hl)
  have hF' := (mergeTreeStep_isDescendant hFD hF hy ha hb hab).1.2.2.2.1
  ext z; refine ⟨fun hz ↦ ?_, rtg_F_to_merge_of_ne hFD hF hy hlF hly ha hb hab⟩
  by_cases hzy : z ∈ F.enteringTreeFinset y
  · exact (hlx (hF'.eq_root_of_mem_enteringTreeVerts (mem_enteringRootFinset_iff.mp hl)
      (mem_enteringRootFinset_iff.mp (mem_enteringRootFinset_mergeTreeStep_absorber hFD hF hy hx
        ha hb hbx hab)) (mem_enteringTreeVerts_iff.mpr (mem_enteringTreeFinset_iff.mp hz))
      (mem_enteringTreeVerts_iff.mpr ((rtg_merge_to_a hFD hF hy ha hb hab hzy |>.tail
        (mergeTreeStep_adj_exit ha)).trans (mem_enteringTreeFinset_iff.mp (rtg_F_to_merge_of_ne
          hFD hF hy hx (fun h ↦ hb (h ▸ hbx)) ha hb hab hbx)))))).elim
  · exact mem_enteringTreeFinset_iff.mpr
      (rtg_merge_not_y_to_F hFD hF hy ha hb hab (mem_enteringTreeFinset_iff.mp hz) hzy)

/-- Absorbing component `x` has vertex set `F.enteringTreeFinset x ∪ F.enteringTreeFinset y`. -/
theorem enteringTreeFinset_mergeTreeStep_absorber [DecidableEq V] (hFD : F ≤ G.toDigraph)
    (hF : F.IsEnteringForest) (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b) :
    (mergeTreeStep F y a b).enteringTreeFinset x =
      F.enteringTreeFinset x ∪ F.enteringTreeFinset y := by
  have hxy : x ≠ y := fun h ↦ hb (h ▸ hbx); ext z; rw [Finset.mem_union]
  refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (rtg_F_to_merge_of_ne hFD hF hy hx hxy ha hb hab) fun hzy ↦
    mem_enteringTreeFinset_iff.mpr ((rtg_merge_to_a hFD hF hy ha hb hab hzy |>.tail
      (mergeTreeStep_adj_exit ha)).trans (mem_enteringTreeFinset_iff.mp (rtg_F_to_merge_of_ne hFD
        hF hy hx hxy ha hb hab hbx)))⟩
  by_cases hzy : z ∈ F.enteringTreeFinset y; · exact .inr hzy
  exact .inl (mem_enteringTreeFinset_iff.mpr (rtg_merge_not_y_to_F hFD hF hy ha hb hab
    (mem_enteringTreeFinset_iff.mp hz) hzy))

private lemma mem_erase_of_merge (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    (hy : y ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b) {t : V}
    (ht : t ∈ (mergeTreeStep F y a b).enteringRootFinset) : t ≠ y ∧ t ∈ F.enteringRootFinset := by
  let _ := Classical.decEq V
  rwa [enteringRootFinset_mergeTreeStep hFD hF hy ha hb hab, Finset.mem_erase] at ht

/-- Remaining roots of `mergeTreeStep F y a b` embed into the root set of `F`. -/
def liftRemainingRoot (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    (hy : y ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b)
    (t : ↥(mergeTreeStep F y a b).enteringRootFinset) : ↥F.enteringRootFinset :=
  ⟨t.1, (mem_erase_of_merge hFD hF hy ha hb hab t.2).2⟩

@[simp] theorem liftRemainingRoot_val (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    (hy : y ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b)
    (t : ↥(mergeTreeStep F y a b).enteringRootFinset) :
    (liftRemainingRoot hFD hF hy ha hb hab t).1 = t.1 := by rfl

private lemma absorber_ne_triple (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b)
    {l : ↥(mergeTreeStep F y a b).enteringRootFinset} (hlx : l.1 ≠ x) :
    let x' : ↥(mergeTreeStep F y a b).enteringRootFinset :=
      ⟨x, mem_enteringRootFinset_mergeTreeStep_absorber hFD hF hy hx ha hb hbx hab⟩
    let lF := liftRemainingRoot hFD hF hy ha hb hab l
    l ≠ x' ∧ lF ≠ ⟨x, hx⟩ ∧ lF ≠ ⟨y, hy⟩ :=
  ⟨fun h ↦ hlx (congrArg Subtype.val h), fun h ↦ hlx (congrArg Subtype.val h),
    fun h ↦ (mem_erase_of_merge hFD hF hy ha hb hab l.2).1 (congrArg Subtype.val h)⟩

/-- **Loop potential preservation**: every remaining root `t` keeps its diagonal potential. -/
theorem enlargedPotentialWeight_mergeTreeStep_diag (p : V → V → ℝ) (hFD : F ≤ G.toDigraph)
    (hF : F.IsEnteringForest) (hy : y ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hab : G.Adj a b)
    (t : ↥(mergeTreeStep F y a b).enteringRootFinset) :
    enlargedPotentialWeight (mergeTreeStep F y a b) G p t t = enlargedPotentialWeight F G p
      (liftRemainingRoot hFD hF hy ha hb hab t) (liftRemainingRoot hFD hF hy ha hb hab t) := by
  simp

/-- **Non-incident adjacency preservation**: for `l, i ≠ x`, `enlargedGraph` adjacency holds. -/
theorem enlargedGraph_adj_mergeTreeStep_of_ne (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b)
    {l i : ↥(mergeTreeStep F y a b).enteringRootFinset} (hlx : l.1 ≠ x) (hix : i.1 ≠ x) :
    (enlargedGraph (mergeTreeStep F y a b) G).Adj l i ↔ (enlargedGraph F G).Adj
      (liftRemainingRoot hFD hF hy ha hb hab l) (liftRemainingRoot hFD hF hy ha hb hab i) := by
  simp only [enlargedGraph_adj, ne_eq, Subtype.ext_iff, liftRemainingRoot_val,
    enteringTreeFinset_mergeTreeStep_of_ne hFD hF hy hx ha hb hbx hab l.2 hlx,
    enteringTreeFinset_mergeTreeStep_of_ne hFD hF hy hx ha hb hbx hab i.2 hix]

/-- **Non-incident potential preservation**: for `l, i ≠ x`, enlarged potential is preserved. -/
theorem enlargedPotentialWeight_mergeTreeStep_of_ne (p : V → V → ℝ) (hFD : F ≤ G.toDigraph)
    (hF : F.IsEnteringForest) (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b)
    {l i : ↥(mergeTreeStep F y a b).enteringRootFinset} (hlx : l.1 ≠ x) (hix : i.1 ≠ x) :
    enlargedPotentialWeight (mergeTreeStep F y a b) G p l i = enlargedPotentialWeight F G p
      (liftRemainingRoot hFD hF hy ha hb hab l) (liftRemainingRoot hFD hF hy ha hb hab i) := by
  by_cases hli : l = i; · subst hli; simp
  rw [enlargedPotentialWeight_of_ne _ G p hli, enlargedPotentialWeight_of_ne F G p (fun h ↦
      hli (Subtype.ext (congrArg (Subtype.val : ↥F.enteringRootFinset → V) h))),
    liftRemainingRoot_val, liftRemainingRoot_val,
    enteringTreeFinset_mergeTreeStep_of_ne hFD hF hy hx ha hb hbx hab l.2 hlx,
    enteringTreeFinset_mergeTreeStep_of_ne hFD hF hy hx ha hb hbx hab i.2 hix]

/-- **Non-incident barrier preservation**: for `l, i ≠ x`, enlarged barrier is preserved. -/
theorem enlargedBarrierWeight_mergeTreeStep_of_ne (p : V → V → ℝ) (hFD : F ≤ G.toDigraph)
    (hF : F.IsEnteringForest) (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b)
    {l i : ↥(mergeTreeStep F y a b).enteringRootFinset} (hlx : l.1 ≠ x) (hix : i.1 ≠ x) :
    enlargedBarrierWeight (mergeTreeStep F y a b) G p l i = enlargedBarrierWeight F G p
      (liftRemainingRoot hFD hF hy ha hb hab l) (liftRemainingRoot hFD hF hy ha hb hab i) := by
  by_cases hli : l = i; · subst hli; simp
  rw [enlargedBarrierWeight_of_ne _ G p hli, enlargedBarrierWeight_of_ne F G p (fun h ↦
      hli (Subtype.ext (congrArg (Subtype.val : ↥F.enteringRootFinset → V) h))),
    enlargedPotentialWeight_mergeTreeStep_of_ne p hFD hF hy hx ha hb hbx hab hlx hix,
    liftRemainingRoot_val]

/-- **Enlarged adjacency to `x`**: for `l ≠ x`, `l` is adjacent to `x` in `enlargedGraph F' G`
iff `l` was adjacent to `x` or `y` in `enlargedGraph F G`. -/
theorem enlargedGraph_adj_mergeTreeStep_absorber (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b)
    {l : ↥(mergeTreeStep F y a b).enteringRootFinset} (hlx : l.1 ≠ x) :
    let x' : ↥(mergeTreeStep F y a b).enteringRootFinset :=
      ⟨x, mem_enteringRootFinset_mergeTreeStep_absorber hFD hF hy hx ha hb hbx hab⟩
    let lF := liftRemainingRoot hFD hF hy ha hb hab l
    (enlargedGraph (mergeTreeStep F y a b) G).Adj l x' ↔
      (enlargedGraph F G).Adj lF ⟨x, hx⟩ ∨ (enlargedGraph F G).Adj lF ⟨y, hy⟩ := by
  let _ := Classical.decEq V; intro x' lF
  obtain ⟨h1, h2, h3⟩ := absorber_ne_triple hFD hF hy hx ha hb hbx hab hlx
  rw [enlargedGraph_adj, enlargedGraph_adj, enlargedGraph_adj, show x'.1 = x from rfl,
    liftRemainingRoot_val, enteringTreeFinset_mergeTreeStep_of_ne hFD hF hy hx ha hb hbx hab l.2
      hlx, enteringTreeFinset_mergeTreeStep_absorber hFD hF hy hx ha hb hbx hab]
  exact ⟨fun ⟨_, q, hq, r, hr, hqr⟩ ↦ (Finset.mem_union.mp hr).elim
      (fun h ↦ .inl ⟨h2, q, hq, r, h, hqr⟩) (fun h ↦ .inr ⟨h3, q, hq, r, h, hqr⟩),
    (·.elim (fun ⟨_, q, hq, r, hr, hqr⟩ ↦ ⟨h1, q, hq, r, mem_union_left _ hr, hqr⟩)
      (fun ⟨_, q, hq, r, hr, hqr⟩ ↦ ⟨h1, q, hq, r, mem_union_right _ hr, hqr⟩))⟩

/-- **Enlarged potential recalculation**: `p^{k-1}_{lx} = min p^k_{lx} p^k_{ly}`. -/
theorem enlargedPotentialWeight_mergeTreeStep_absorber (p : V → V → ℝ) (hFD : F ≤ G.toDigraph)
    (hF : F.IsEnteringForest) (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b)
    {l : ↥(mergeTreeStep F y a b).enteringRootFinset} (hlx : l.1 ≠ x) :
    let x' : ↥(mergeTreeStep F y a b).enteringRootFinset :=
      ⟨x, mem_enteringRootFinset_mergeTreeStep_absorber hFD hF hy hx ha hb hbx hab⟩
    let lF := liftRemainingRoot hFD hF hy ha hb hab l
    enlargedPotentialWeight (mergeTreeStep F y a b) G p l x' = min
      (enlargedPotentialWeight F G p lF ⟨x, hx⟩) (enlargedPotentialWeight F G p lF ⟨y, hy⟩) := by
  let _ := Classical.decEq V; intro x' lF
  obtain ⟨h1, h2, h3⟩ := absorber_ne_triple hFD hF hy hx ha hb hbx hab hlx
  rw [enlargedPotentialWeight_of_ne _ G p h1, enlargedPotentialWeight_of_ne F G p h2,
    enlargedPotentialWeight_of_ne F G p h3, show x'.1 = x from rfl, liftRemainingRoot_val,
    enteringTreeFinset_mergeTreeStep_of_ne hFD hF hy hx ha hb hbx hab l.2 hlx,
    enteringTreeFinset_mergeTreeStep_absorber hFD hF hy hx ha hb hbx hab, crossMinWeight_def,
    show crossEdgeFinset G (F.enteringTreeFinset l.1) (F.enteringTreeFinset x ∪
      F.enteringTreeFinset y) = crossEdgeFinset G (F.enteringTreeFinset l.1)
      (F.enteringTreeFinset x) ∪ crossEdgeFinset G (F.enteringTreeFinset l.1)
      (F.enteringTreeFinset y) from by ext; simp [mem_crossEdgeFinset_iff]; tauto,
    Finset.inf_union, ← crossMinWeight_def, ← crossMinWeight_def]

/-- Symmetric form `p^{k-1}_{xl} = min p^k_{xl} p^k_{yl}` when `p` is symmetric. -/
theorem enlargedPotentialWeight_mergeTreeStep_absorber_left {p : V → V → ℝ}
    (hp : ∀ u v, p u v = p v u) (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b)
    {l : ↥(mergeTreeStep F y a b).enteringRootFinset} (hlx : l.1 ≠ x) :
    let x' : ↥(mergeTreeStep F y a b).enteringRootFinset :=
      ⟨x, mem_enteringRootFinset_mergeTreeStep_absorber hFD hF hy hx ha hb hbx hab⟩
    let lF := liftRemainingRoot hFD hF hy ha hb hab l
    enlargedPotentialWeight (mergeTreeStep F y a b) G p x' l = min
      (enlargedPotentialWeight F G p ⟨x, hx⟩ lF) (enlargedPotentialWeight F G p ⟨y, hy⟩ lF) := by
  intro x' lF; rw [enlargedPotentialWeight_symm _ G hp x' l,
    enlargedPotentialWeight_mergeTreeStep_absorber p hFD hF hy hx ha hb hbx hab hlx,
    enlargedPotentialWeight_symm F G hp lF ⟨x, hx⟩,
    enlargedPotentialWeight_symm F G hp lF ⟨y, hy⟩]

/-- **Witness-edge selection during potential recalculation**: selecting `e₁` when
`p^k_{lx} ≤ p^k_{ly}` and `e₂` otherwise preserves the realizing cross-edge invariant. -/
theorem witnessEdge_mergeTreeStep_absorber (p : V → V → ℝ) (hFD : F ≤ G.toDigraph)
    (hF : F.IsEnteringForest) (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b)
    {l : ↥(mergeTreeStep F y a b).enteringRootFinset} (hlx : l.1 ≠ x) {e₁ e₂ : V × V}
    (he₁ : enlargedPotentialWeight F G p (liftRemainingRoot hFD hF hy ha hb hab l) ⟨x, hx⟩ ≠ ⊤ →
      e₁ ∈ crossEdgeFinset G (F.enteringTreeFinset l.1) (F.enteringTreeFinset x) ∧
        (p e₁.1 e₁.2 : WithTop ℝ) =
          enlargedPotentialWeight F G p (liftRemainingRoot hFD hF hy ha hb hab l) ⟨x, hx⟩)
    (he₂ : enlargedPotentialWeight F G p (liftRemainingRoot hFD hF hy ha hb hab l) ⟨y, hy⟩ ≠ ⊤ →
      e₂ ∈ crossEdgeFinset G (F.enteringTreeFinset l.1) (F.enteringTreeFinset y) ∧
        (p e₂.1 e₂.2 : WithTop ℝ) =
          enlargedPotentialWeight F G p (liftRemainingRoot hFD hF hy ha hb hab l) ⟨y, hy⟩) :
    let F' := mergeTreeStep F y a b
    let x' : ↥F'.enteringRootFinset :=
      ⟨x, mem_enteringRootFinset_mergeTreeStep_absorber hFD hF hy hx ha hb hbx hab⟩
    let lF := liftRemainingRoot hFD hF hy ha hb hab l
    let e := @ite (V × V)
      (enlargedPotentialWeight F G p lF ⟨x, hx⟩ ≤ enlargedPotentialWeight F G p lF ⟨y, hy⟩)
      (Classical.propDecidable _) e₁ e₂
    enlargedPotentialWeight F' G p l x' ≠ ⊤ →
      e ∈ crossEdgeFinset G (F'.enteringTreeFinset l.1) (F'.enteringTreeFinset x) ∧
        (p e.1 e.2 : WithTop ℝ) = enlargedPotentialWeight F' G p l x' := by
  let _ := Classical.decEq V; intro F' x' lF e hfin
  have hrec := enlargedPotentialWeight_mergeTreeStep_absorber p hFD hF hy hx ha hb hbx hab hlx
  change enlargedPotentialWeight F' G p l x' = _ at hrec; rw [hrec] at hfin ⊢; dsimp only [e]
  have hTx := enteringTreeFinset_mergeTreeStep_absorber hFD hF hy hx ha hb hbx hab
  have hsub : ∀ {S : Finset V} {ez : V × V}, S ⊆ F'.enteringTreeFinset x →
      ez ∈ crossEdgeFinset G (F.enteringTreeFinset l.1) S → ez ∈ crossEdgeFinset G
        (F'.enteringTreeFinset l.1) (F'.enteringTreeFinset x) := fun hS hez ↦ by
    rw [mem_crossEdgeFinset_iff] at hez ⊢
    rw [enteringTreeFinset_mergeTreeStep_of_ne hFD hF hy hx ha hb hbx hab l.2 hlx]
    exact ⟨hez.1, hS hez.2.1, hez.2.2⟩
  split_ifs with hle
  · rw [min_eq_left hle] at hfin ⊢
    exact ⟨hsub (hTx ▸ Finset.subset_union_left) (he₁ hfin).1, (he₁ hfin).2⟩
  · rw [min_eq_right (le_of_not_ge hle)] at hfin ⊢
    exact ⟨hsub (hTx ▸ Finset.subset_union_right) (he₂ hfin).1, (he₂ hfin).2⟩

/-- **Enlarged barrier recalculation (right)**: `v^{k-1}_{lx} = p^{k-1}_{lx} - p^{k-1}_{ll}`
also equals `min v^k_{lx} v^k_{ly}`. -/
theorem enlargedBarrierWeight_mergeTreeStep_absorber_right (p : V → V → ℝ) (hFD : F ≤ G.toDigraph)
    (hF : F.IsEnteringForest) (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b)
    {l : ↥(mergeTreeStep F y a b).enteringRootFinset} (hlx : l.1 ≠ x) :
    let F' := mergeTreeStep F y a b
    let x' : ↥F'.enteringRootFinset :=
      ⟨x, mem_enteringRootFinset_mergeTreeStep_absorber hFD hF hy hx ha hb hbx hab⟩
    let lF := liftRemainingRoot hFD hF hy ha hb hab l
    enlargedBarrierWeight F' G p l x' =
        withTopSub (enlargedPotentialWeight F' G p l x') (enlargedPotentialWeight F' G p l l) ∧
      enlargedBarrierWeight F' G p l x' = min
        (enlargedBarrierWeight F G p lF ⟨x, hx⟩) (enlargedBarrierWeight F G p lF ⟨y, hy⟩) := by
  intro F' x' lF; obtain ⟨h1, h2, h3⟩ := absorber_ne_triple hFD hF hy hx ha hb hbx hab hlx
  have hdef : enlargedBarrierWeight F' G p l x' = withTopSub (enlargedPotentialWeight F' G p l x')
      (enlargedPotentialWeight F' G p l l) := by
    rw [enlargedBarrierWeight_of_ne F' G p h1, enlargedPotentialWeight_diag]
  refine ⟨hdef, ?_⟩; rw [hdef, enlargedPotentialWeight_diag,
    enlargedPotentialWeight_mergeTreeStep_absorber p hFD hF hy hx ha hb hbx hab hlx,
    enlargedBarrierWeight_of_ne F G p h2, enlargedBarrierWeight_of_ne F G p h3,
    liftRemainingRoot_val]
  rcases le_total (enlargedPotentialWeight F G p lF ⟨x, hx⟩)
      (enlargedPotentialWeight F G p lF ⟨y, hy⟩) with hle | hle
  · rw [min_eq_left hle, min_eq_left (withTopSub_le_withTopSub_of_le hle)]
  · rw [min_eq_right hle, min_eq_right (withTopSub_le_withTopSub_of_le hle)]

/-- **Enlarged barrier recalculation (left)**: `v^{k-1}_{xl} = p^{k-1}_{lx} - p^{k-1}_{xx}` for
symmetric potential `p`. -/
theorem enlargedBarrierWeight_mergeTreeStep_absorber_left {p : V → V → ℝ}
    (hp : ∀ u v, p u v = p v u) (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b)
    {l : ↥(mergeTreeStep F y a b).enteringRootFinset} (hlx : l.1 ≠ x) :
    let F' := mergeTreeStep F y a b
    let x' : ↥F'.enteringRootFinset :=
      ⟨x, mem_enteringRootFinset_mergeTreeStep_absorber hFD hF hy hx ha hb hbx hab⟩
    enlargedBarrierWeight F' G p x' l = withTopSub
      (enlargedPotentialWeight F' G p l x') (enlargedPotentialWeight F' G p x' x') := by
  intro F' x'; rw [enlargedBarrierWeight_of_ne F' G p (fun h ↦ hlx (congrArg Subtype.val h).symm),
    enlargedPotentialWeight_symm F' G hp x' l, enlargedPotentialWeight_diag]

end MatrixRecalculation

section ZeroStepAndEdgeLists
variable {V : Type*} [Fintype V]

/-- **Zero step of the algorithm**: `⊥` is the unique minimal `N`-tree entering forest, with
total barrier weight `0`. -/
theorem bot_mem_minEnteringForestsK_card (G : SimpleGraph V) (p : V → V → ℝ) :
    (⊥ : Digraph V) ∈ minEnteringForestsK G.toDigraph (barrierWeight p) (Fintype.card V) ∧
      arcWeight (barrierWeight p) (⊥ : Digraph V) = 0 := by
  rw [mem_minEnteringForestsK_iff, enteringForestsK_card, Finset.mem_singleton, phi_card,
    arcWeight_bot]; exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- At `⊥`, the enlarged potential matrix agrees with `P` (`⊤` on non-edges). -/
theorem enlargedPotentialWeight_bot (G : SimpleGraph V) (p : V → V → ℝ)
    (l i : ↥(⊥ : Digraph V).enteringRootFinset) :
    enlargedPotentialWeight (⊥ : Digraph V) G p l i =
      @ite (WithTop ℝ) (l = i) (Classical.propDecidable _) (p l.1 l.1 : WithTop ℝ)
        (@ite (WithTop ℝ) (G.Adj l.1 i.1) (Classical.propDecidable _)
          (p l.1 i.1 : WithTop ℝ) ⊤) := by
  have hbot : ∀ t : V, (⊥ : Digraph V).enteringTreeFinset t = {t} := fun t ↦ by
    ext z; simp only [mem_enteringTreeFinset_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ by cases h using ReflTransGen.head_induction_on with
      | refl => rfl | head h _ => exact h.elim, (· ▸ .refl)⟩
  by_cases hli : l = i; · subst hli; simp
  rw [enlargedPotentialWeight_of_ne (⊥ : Digraph V) G p hli, crossMinWeight_def, hbot, hbot]
  split_ifs with hadj
  · rw [show crossEdgeFinset G {l.1} {i.1} = {(l.1, i.1)} from by
      ext ⟨u, w⟩; simp only [mem_crossEdgeFinset_iff, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, h.1 ▸ h.2 ▸ hadj⟩⟩, Finset.inf_singleton]
  · rw [show crossEdgeFinset G {l.1} {i.1} = ∅ from Finset.eq_empty_iff_forall_notMem.mpr
      fun ⟨_, _⟩ hm ↦ by simp only [mem_crossEdgeFinset_iff, Finset.mem_singleton] at hm
                         exact hadj (hm.1 ▸ hm.2.1 ▸ hm.2.2), Finset.inf_empty]

/-- At the initial forest `⊥`, the enlarged barrier matrix agrees with `V` (`⊤` off `G`). -/
theorem enlargedBarrierWeight_bot (G : SimpleGraph V) (p : V → V → ℝ)
    (l i : ↥(⊥ : Digraph V).enteringRootFinset) :
    enlargedBarrierWeight (⊥ : Digraph V) G p l i =
      @ite (WithTop ℝ) (G.Adj l.1 i.1) (Classical.propDecidable _)
        (barrierWeight p l.1 i.1 : WithTop ℝ) ⊤ := by
  by_cases hli : l = i
  · subst hli; rw [enlargedBarrierWeight_diag, @ite_eq_right_iff _ _
      (Classical.propDecidable _) |>.mpr fun h ↦ (G.loopless.irrefl _ h).elim]
  rw [enlargedBarrierWeight_of_ne (⊥ : Digraph V) G p hli, enlargedPotentialWeight_bot]
  split_ifs; · rw [withTopSub_coe_coe, barrierWeight_apply]
  · rw [withTopSub_top_left]

omit [Fintype V] in
private lemma toSimpleGraphInclusive_adj_iff (D : Digraph V) (u w : V) :
    D.toSimpleGraphInclusive.Adj u w ↔ u ≠ w ∧ (D.Adj u w ∨ D.Adj w u) := Iff.rfl

/-- Root-indexed undirected edge list of the entering tree rooted at `t` in `F`. -/
noncomputable def componentEdgeFinset (F : Digraph V) (t : V) : Finset (Sym2 V) :=
  simpleGraphEdgeFinset (F.restrictVerts (F.enteringTreeFinset t : Set V)).toSimpleGraphInclusive

theorem componentEdgeFinset_def (F : Digraph V) (t : V) : componentEdgeFinset F t =
    simpleGraphEdgeFinset
      (F.restrictVerts (F.enteringTreeFinset t : Set V)).toSimpleGraphInclusive := by rfl

@[simp] theorem mem_componentEdgeFinset_iff {F : Digraph V} {t : V} {e : Sym2 V} :
    e ∈ componentEdgeFinset F t ↔
      e ∈ (F.restrictVerts (F.enteringTreeFinset t : Set V)).toSimpleGraphInclusive.edgeSet := by
  rw [componentEdgeFinset_def, mem_simpleGraphEdgeFinset_iff]

@[simp] theorem componentEdgeFinset_bot (t : V) : componentEdgeFinset (⊥ : Digraph V) t = ∅ := by
  ext e; induction e using Sym2.ind with | _ u w => simp [mem_componentEdgeFinset_iff]

omit [Fintype V] in
/-- Reconstruct an entering forest from its root finset `roots` and root-indexed undirected
component edge lists `edges` by orienting each component toward its root `t`. -/
noncomputable def reconstructEnteringForest (roots : Finset V) (edges : V → Finset (Sym2 V)) :
    Digraph V := ⟨fun u w ↦ ∃ t ∈ roots,
  (SimpleGraph.fromEdgeSet (edges t : Set (Sym2 V))).orientToRoot t |>.Adj u w⟩

omit [Fintype V] in
theorem reconstructEnteringForest_def (roots : Finset V) (edges : V → Finset (Sym2 V)) :
    reconstructEnteringForest roots edges = ⟨fun u w ↦ ∃ t ∈ roots,
      (SimpleGraph.fromEdgeSet (edges t : Set (Sym2 V))).orientToRoot t |>.Adj u w⟩ := by rfl

omit [Fintype V] in
@[simp] theorem reconstructEnteringForest_adj (roots : Finset V) (edges : V → Finset (Sym2 V))
    (u w : V) : (reconstructEnteringForest roots edges).Adj u w ↔ ∃ t ∈ roots,
      (SimpleGraph.fromEdgeSet (edges t : Set (Sym2 V))).orientToRoot t |>.Adj u w := by rfl

private lemma isEnteringTreeOn_restrictVerts_of_root {F : Digraph V} (hF : F.IsEnteringForest)
    {t : V} (ht : t ∈ F.enteringRootFinset) : F.toSimpleGraphInclusive.toDigraph.IsEnteringTreeOn
      (F.enteringTreeFinset t : Set V) t (F.restrictVerts (F.enteringTreeFinset t : Set V)) := by
  have hT := hF.isEnteringTreeOn_enteringTreeVerts (mem_enteringRootFinset_iff.mp ht)
  rw [← coe_enteringTreeFinset] at hT
  exact ⟨fun _ _ h ↦ ⟨hF.isLoopless.ne_of_adj h.1, .inl h.1⟩, hT.2⟩

private lemma orientToRoot_component_eq_restrictVerts {F : Digraph V} (hF : F.IsEnteringForest)
    {t : V} (ht : t ∈ F.enteringRootFinset) :
    ((F.restrictVerts (F.enteringTreeFinset t : Set V)).toSimpleGraphInclusive).orientToRoot t =
      F.restrictVerts (F.enteringTreeFinset t : Set V) := by
  let St : Set V := (F.enteringTreeFinset t : Set V)
  let T := F.restrictVerts St; let U := T.toSimpleGraphInclusive
  have htS : t ∈ St := Finset.mem_coe.mpr (mem_enteringTreeFinset_iff.mpr .refl)
  have hT' := isEnteringTreeOn_restrictVerts_of_root hF ht
  let e := SimpleGraph.enteringTreeOnEquivUndirTreeOn F.toSimpleGraphInclusive St htS
  have hU_tree := (e ⟨T, hT'⟩).2
  have hdist_eq : ∀ z : V, (hz : z ∈ St) → U.dist t z = (U.induce St).dist ⟨t, htS⟩ ⟨z, hz⟩ :=
    fun z hz ↦ by
      have hreach := hU_tree.2.2.2.connected ⟨t, htS⟩ ⟨z, hz⟩; refine le_antisymm ?_ ?_
      · obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
        exact hw ▸ (U.dist_le (w.map (SimpleGraph.Embedding.induce St).toHom)).trans_eq
          (SimpleGraph.Walk.length_map _ _)
      · obtain ⟨w, hw⟩ := (hreach.elim fun w ↦ ⟨w.map (SimpleGraph.Embedding.induce St).toHom⟩ :
          U.Reachable t z).exists_walk_length_eq_dist
        have hlift : ∀ {a b : V} (p : U.Walk a b) (ha : a ∈ St) (hb : b ∈ St),
            ∃ p' : (U.induce St).Walk ⟨a, ha⟩ ⟨b, hb⟩, p'.length = p.length := fun p ↦ by
          induction p with
          | nil => intro ha hb; cases Subsingleton.elim ha hb; exact ⟨.nil, rfl⟩
          | @cons a b c hab _ ih =>
            intro ha hc; obtain ⟨p', hp'⟩ := ih (hU_tree.2.1 hab).2 hc
            exact ⟨.cons (SimpleGraph.induce_adj.mpr hab) p', by simp [hp']⟩
        obtain ⟨w', hw'⟩ := hlift w htS hz; exact hw ▸ hw' ▸ (U.induce St).dist_le w'
  ext u w; change (U.orientToRoot t).Adj u w ↔ T.Adj u w
  have hT_eq : SimpleGraph.orientToRootOn U St htS = T :=
    congrArg Subtype.val (e.left_inv ⟨T, hT'⟩)
  rw [← hT_eq, SimpleGraph.orientToRootOn_def, SimpleGraph.liftDigraph_adj]
  simp only [SimpleGraph.orientToRoot_adj, SimpleGraph.induce_adj]
  exact ⟨fun ⟨huw, _⟩ ↦ ⟨(hU_tree.2.1 huw).1, (hU_tree.2.1 huw).2, huw, by
      rwa [← hdist_eq w (hU_tree.2.1 huw).2, ← hdist_eq u (hU_tree.2.1 huw).1]⟩,
    fun ⟨hu, hw, huw, _⟩ ↦ ⟨huw, by rwa [hdist_eq w hw, hdist_eq u hu]⟩⟩

/-- **Unique reconstruction from root set and undirected edge lists**: orienting each component
edge list `componentEdgeFinset F t` (`t ∈ F.enteringRootFinset`) toward its root `t` recovers `F`.
-/
theorem reconstructEnteringForest_eq_self {F : Digraph V} (hF : F.IsEnteringForest) :
    reconstructEnteringForest F.enteringRootFinset (componentEdgeFinset F) = F := by
  have hfrom : ∀ t, SimpleGraph.fromEdgeSet (componentEdgeFinset F t : Set (Sym2 V)) =
      (F.restrictVerts (F.enteringTreeFinset t : Set V)).toSimpleGraphInclusive := fun t ↦ by
    rw [componentEdgeFinset_def, coe_simpleGraphEdgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
  ext u w; rw [reconstructEnteringForest_adj]; refine ⟨fun ⟨t, ht, huw⟩ ↦ ?_, fun huw ↦ ?_⟩
  · rw [hfrom, orientToRoot_component_eq_restrictVerts hF ht, Digraph.restrictVerts_adj] at huw
    exact huw.1
  · obtain ⟨t, ⟨ht_sink, hut⟩, _⟩ := hF.existsUnique_root_reflTransGen u
    have ht : t ∈ F.enteringRootFinset := mem_enteringRootFinset_iff.mpr ht_sink
    refine ⟨t, ht, ?_⟩
    rw [hfrom, orientToRoot_component_eq_restrictVerts hF ht, Digraph.restrictVerts_adj]
    have hwt : ReflTransGen F.Adj w t := by
      cases hut using ReflTransGen.head_induction_on with
      | refl => exact (ht_sink w huw).elim
      | @head _ _ huz hzt => exact (hF.eq_of_adj_left huz huw) ▸ hzt
    exact ⟨huw, Finset.mem_coe.mpr (mem_enteringTreeFinset_iff.mpr hut),
      Finset.mem_coe.mpr (mem_enteringTreeFinset_iff.mpr hwt)⟩

/-- For every remaining root `t ≠ x`, `componentEdgeFinset` is unchanged by `mergeTreeStep`. -/
theorem componentEdgeFinset_mergeTreeStep_of_ne {G : SimpleGraph V} {F : Digraph V}
    (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest) {y x t a b : V}
    (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b)
    (ht : t ∈ (mergeTreeStep F y a b).enteringRootFinset) (htx : t ≠ x) :
    componentEdgeFinset (mergeTreeStep F y a b) t = componentEdgeFinset F t := by
  rw [componentEdgeFinset_def, componentEdgeFinset_def,
    enteringTreeFinset_mergeTreeStep_of_ne hFD hF hy hx ha hb hbx hab ht htx,
    coe_enteringTreeFinset, (mergeTreeStep_isDescendant hFD hF hy ha hb hab).1.2.2.2.2.2.2 t
      (mem_enteringRootFinset_iff.mp ht)]

/-- **Edge-list merge update**: under `F' = mergeTreeStep F y a b`, the undirected edge list of
the absorbing component `x` is `insert s(a, b) (Ω_x ∪ Ω_y)` (disjoint union plus `{a, b}`). -/
theorem componentEdgeFinset_mergeTreeStep_absorber [DecidableEq V] {G : SimpleGraph V}
    {F : Digraph V} (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest) {y x a b : V}
    (hy : y ∈ F.enteringRootFinset) (hx : x ∈ F.enteringRootFinset)
    (ha : a ∈ F.enteringTreeFinset y) (hb : b ∉ F.enteringTreeFinset y)
    (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b) :
    componentEdgeFinset (mergeTreeStep F y a b) x =
        insert s(a, b) (componentEdgeFinset F x ∪ componentEdgeFinset F y) ∧
      Disjoint (componentEdgeFinset F x) (componentEdgeFinset F y) ∧
      s(a, b) ∉ componentEdgeFinset F x ∪ componentEdgeFinset F y := by
  let F' := mergeTreeStep F y a b
  let Sy := F.enteringTreeFinset y; let Sx := F.enteringTreeFinset x
  have hdj : Disjoint Sx Sy := Finset.disjoint_left.mpr fun z hzx hzy ↦
    (fun h : x = y ↦ hb (h ▸ hbx)) (hF.eq_root_of_mem_enteringTreeVerts
      (mem_enteringRootFinset_iff.mp hx) (mem_enteringRootFinset_iff.mp hy)
      (mem_enteringTreeFinset_iff.mp hzx) (mem_enteringTreeFinset_iff.mp hzy))
  let U := (F.restrictVerts (Sy : Set V)).toSimpleGraphInclusive
  let Ta := SimpleGraph.orientToRootOn U (Sy : Set V) ha
  have hU_tree : G.IsUndirTreeOn (Sy : Set V) U := ((SimpleGraph.enteringTreeOnEquivUndirTreeOn G
      (Sy : Set V) (Finset.mem_coe.mpr (mem_enteringTreeFinset_iff.mpr .refl))) ⟨_, ⟨le_trans
      (F.restrictVerts_le _) hFD, (isEnteringTreeOn_restrictVerts_of_root hF hy).2⟩⟩).2
  have hTa_inc := SimpleGraph.toSimpleGraphInclusive_orientToRootOn hU_tree ha
  have hF'_adj : ∀ u w, F'.Adj u w ↔ (u ∈ Sy ∧ (Ta.Adj u w ∨ u = a ∧ w = b)) ∨
      (u ∉ Sy ∧ F.Adj u w) := fun u w ↦ by
    change (mergeTreeStep F y a b).Adj u w ↔ _
    rw [mergeTreeStep_of_mem ha, replaceOutArcs_adj, mem_coe]
  have hmem_sub : ∀ {t u w}, s(u, w) ∈ componentEdgeFinset F t → u ∈ F.enteringTreeFinset t ∧
      w ∈ F.enteringTreeFinset t := fun h ↦ by
    simp only [mem_componentEdgeFinset_iff, SimpleGraph.mem_edgeSet,
      toSimpleGraphInclusive_adj_iff, Digraph.restrictVerts_adj, Finset.mem_coe] at h
    exact h.2.elim (fun h1 ↦ ⟨h1.2.1, h1.2.2⟩) (fun h1 ↦ ⟨h1.2.2, h1.2.1⟩)
  refine ⟨?_, Finset.disjoint_left.mpr fun e hex hey ↦ by induction e using Sym2.ind with
      | _ u w => exact Finset.disjoint_left.mp hdj (hmem_sub hex).1 (hmem_sub hey).1,
    Finset.mem_union.not.mpr (not_or.mpr ⟨fun hex ↦
      Finset.disjoint_left.mp hdj (hmem_sub hex).1 ha, fun hey ↦ hb (hmem_sub hey).2⟩)⟩
  have hU_undir : ∀ {p q}, F'.Adj p q ∧ p ∈ Sx ∪ Sy ∧ q ∈ Sx ∪ Sy ↔ (p = a ∧ q = b) ∨
      (F.Adj p q ∧ p ∈ Sx ∧ q ∈ Sx) ∨ Ta.Adj p q := fun {p q} ↦ ⟨fun ⟨hpq, hp, _⟩ ↦ by
      rcases (hF'_adj p q).mp hpq with ⟨_, hTa | ⟨rfl, rfl⟩⟩ | ⟨hn, hFpq⟩
      · exact .inr (.inr hTa)
      · exact .inl ⟨rfl, rfl⟩
      · have hpS := (Finset.mem_union.mp hp).resolve_right hn
        refine .inr (.inl ⟨hFpq, hpS, by_contra fun hq ↦ ?_⟩)
        have hm : q ∈ F.outCutSet (F.enteringTreeVerts x) :=
          ⟨by rwa [← coe_enteringTreeFinset F x, mem_coe], p,
            by rwa [← coe_enteringTreeFinset F x, mem_coe], hFpq⟩
        rwa [hF.outCutSet_enteringTreeVerts_eq_empty (mem_enteringRootFinset_iff.mp hx)] at hm,
    (·.elim (fun ⟨hp, hq⟩ ↦ hp ▸ hq ▸ ⟨mergeTreeStep_adj_exit ha, mem_union_right _ ha,
        mem_union_left _ hbx⟩) (·.elim (fun ⟨hFpq, hpS, hqS⟩ ↦
        ⟨(mergeTreeStep_adj_of_notMem (Finset.disjoint_left.mp hdj hpS)).mpr hFpq,
          mem_union_left _ hpS, mem_union_left _ hqS⟩) fun hTa ↦
        let ⟨hpS, hqS⟩ := hU_tree.2.1 (hTa_inc ▸ ⟨(SimpleGraph.isEnteringTreeOn_orientToRootOn
          hU_tree ha).isEnteringForest.isLoopless.ne_of_adj hTa, .inl hTa⟩)
        ⟨(hF'_adj p q).mpr (.inl ⟨hpS, .inl hTa⟩), mem_union_right _ hpS,
          mem_union_right _ hqS⟩))⟩
  have hTa_iff : ∀ {u w : V}, u ≠ w → ((Ta.Adj u w ∨ Ta.Adj w u) ↔ U.Adj u w) :=
    fun hne ↦ by rw [← hTa_inc, toSimpleGraphInclusive_adj_iff, and_iff_right hne]
  ext e; induction e using Sym2.ind with | _ u w =>
  simp only [mem_componentEdgeFinset_iff, Finset.mem_insert, Finset.mem_union,
    SimpleGraph.mem_edgeSet, Sym2.eq_iff, toSimpleGraphInclusive_adj_iff,
    Digraph.restrictVerts_adj, Finset.mem_coe]
  rw [enteringTreeFinset_mergeTreeStep_absorber hFD hF hy hx ha hb hbx hab, hU_undir, hU_undir]
  refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (⟨rfl, rfl⟩ | hFx | hTa) | (⟨rfl, rfl⟩ | hFx | hTa)
    · exact .inl (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inl ⟨hne, .inl hFx⟩)
    · exact .inr (.inr ((hTa_iff hne).mp (.inl hTa)))
    · exact .inl (.inr ⟨rfl, rfl⟩)
    · exact .inr (.inl ⟨hne, .inr hFx⟩)
    · exact .inr (.inr ((hTa_iff hne).mp (.inr hTa)))
  · rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hne, h⟩ | hU
    · exact ⟨G.ne_of_adj hab, .inl (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨(G.ne_of_adj hab).symm, .inr (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨hne, h.elim (.inl ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inl)⟩
    · exact ⟨hU.1, ((hTa_iff hU.1).mpr hU).elim (.inl ∘ .inr ∘ .inr) (.inr ∘ .inr ∘ .inr)⟩

end ZeroStepAndEdgeLists

section RecurrentAlgorithm
variable {V : Type*} [Fintype V]

/-- **Nondeterministic single step of the recurrent barrier-forest algorithm**:
`F'` merges distinct roots `y, x` attaining `min_{l, i} v^k_{li}` (finite) along a minimizing
cross-edge `(a, b)` of `G` with `p a b = p^k_{yx}`. -/
def IsAlgorithmStep (G : SimpleGraph V) (p : V → V → ℝ) (F F' : Digraph V) : Prop :=
  ∃ (y x : ↥F.enteringRootFinset), y ≠ x ∧
    enlargedBarrierWeight F G p y x = Finset.univ.inf (fun e :
      ↥F.enteringRootFinset × ↥F.enteringRootFinset ↦ enlargedBarrierWeight F G p e.1 e.2) ∧
    enlargedBarrierWeight F G p y x ≠ ⊤ ∧
    ∃ (a b : V), a ∈ F.enteringTreeFinset y.1 ∧ b ∈ F.enteringTreeFinset x.1 ∧ G.Adj a b ∧
      (p a b : WithTop ℝ) = enlargedPotentialWeight F G p y x ∧ F' = mergeTreeStep F y.1 a b

theorem isAlgorithmStep_def (G : SimpleGraph V) (p : V → V → ℝ) (F F' : Digraph V) :
    IsAlgorithmStep G p F F' ↔ ∃ (y x : ↥F.enteringRootFinset), y ≠ x ∧
      enlargedBarrierWeight F G p y x = Finset.univ.inf (fun e :
        ↥F.enteringRootFinset × ↥F.enteringRootFinset ↦ enlargedBarrierWeight F G p e.1 e.2) ∧
      enlargedBarrierWeight F G p y x ≠ ⊤ ∧
      ∃ (a b : V), a ∈ F.enteringTreeFinset y.1 ∧ b ∈ F.enteringTreeFinset x.1 ∧ G.Adj a b ∧
        (p a b : WithTop ℝ) = enlargedPotentialWeight F G p y x ∧
        F' = mergeTreeStep F y.1 a b := Iff.rfl

/-- `AlgorithmReachable G p l F` asserts that `F` is constructed from `⊥` by `l` steps of
`IsAlgorithmStep G p`. -/
inductive AlgorithmReachable (G : SimpleGraph V) (p : V → V → ℝ) : ℕ → Digraph V → Prop
  | zero : AlgorithmReachable G p 0 (⊥ : Digraph V)
  | step {l : ℕ} {F F' : Digraph V} :
      AlgorithmReachable G p l F → IsAlgorithmStep G p F F' → AlgorithmReachable G p (l + 1) F'

@[simp] theorem algorithmReachable_zero_iff (G : SimpleGraph V) (p : V → V → ℝ) (F : Digraph V) :
    AlgorithmReachable G p 0 F ↔ F = ⊥ := ⟨fun h ↦ by cases h; rfl, (· ▸ .zero)⟩

theorem algorithmReachable_succ_iff (G : SimpleGraph V) (p : V → V → ℝ) (l : ℕ) (F' : Digraph V) :
    AlgorithmReachable G p (l + 1) F' ↔
      ∃ F, AlgorithmReachable G p l F ∧ IsAlgorithmStep G p F F' :=
  ⟨fun h ↦ by cases h with | step h1 h2 => exact ⟨_, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ .step h1 h2⟩

/-- **Single-step soundness**: a valid `IsAlgorithmStep` maps a minimal `k`-tree entering forest
to a minimal `(k - 1)`-tree entering forest. -/
theorem isAlgorithmStep_sound {G : SimpleGraph V} {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {k : ℕ} {F F' : Digraph V} (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k)
    (hstep : IsAlgorithmStep G p F F') :
    F' ∈ minEnteringForestsK G.toDigraph (barrierWeight p) (k - 1) := by
  obtain ⟨y, x, hyx, hv_min, _, a, b, ha, hbx, hab, hpab, rfl⟩ := hstep
  have hF_ef := (mem_enteringForestsK_iff.mp (mem_minEnteringForestsK_iff.mp hF).1).2.1
  have hb_not_y : b ∉ F.enteringTreeFinset y.1 := fun hby ↦ hyx (Subtype.ext
    (hF_ef.eq_root_of_mem_enteringTreeVerts (mem_enteringRootFinset_iff.mp y.2)
      (mem_enteringRootFinset_iff.mp x.2) (mem_enteringTreeFinset_iff.mp hby)
      (mem_enteringTreeFinset_iff.mp hbx)))
  have hmin : ((p a b - p y.1 y.1 : ℝ) : WithTop ℝ) = F.enteringRootFinset.inf fun l ↦
      withTopSub (boundaryEdgeMinWeight G p (F.enteringTreeFinset l)) (p l l : WithTop ℝ) := by
    rw [← withTopSub_coe_coe, hpab, ← enlargedBarrierWeight_of_ne F G p hyx, hv_min,
      enlargedBarrier_inf_eq hp hF]
    exact Finset.inf_congr rfl fun l hl ↦ inc_eq_boundaryEdgeMinWeight_sub_diag hp hF hl
  exact mergeTreeStep_mem_minEnteringForestsK hp hF y.2 ha hb_not_y hab hmin

private lemma replaceOutArcs_same_components {G : SimpleGraph V} {F₀ Ty : Digraph V} {y : V}
    (hF₀ : F₀.IsEnteringForest) (hyF₀ : y ∈ F₀.enteringRootFinset)
    (hTy : G.toDigraph.IsEnteringTreeOn (F₀.enteringTreeFinset y : Set V) y Ty) :
    let F₁ := F₀.replaceOutArcs Ty (F₀.enteringTreeFinset y : Set V)
    F₁.enteringRootFinset = F₀.enteringRootFinset ∧
      ∀ l ∈ F₀.enteringRootFinset, F₁.enteringTreeFinset l = F₀.enteringTreeFinset l := by
  intro F₁; let Sy := F₀.enteringTreeFinset y
  have hnot_Sy : ∀ {u w : V}, u ∉ Sy → (F₁.Adj u w ↔ F₀.Adj u w) := fun hu ↦ by
    rw [replaceOutArcs_adj, mem_coe]
    exact ⟨(·.elim (fun h ↦ (hu h.1).elim) (·.2)), (.inr ⟨hu, ·⟩)⟩
  have hstay_out : ∀ {u w : V}, ReflTransGen F₁.Adj u w → u ∉ Sy →
      w ∉ Sy ∧ ReflTransGen F₀.Adj u w := fun huw hu ↦ by
    induction huw using ReflTransGen.head_induction_on with
    | refl => exact ⟨hu, .refl⟩
    | @head c d hcd _ ih =>
      have hcd₀ := (hnot_Sy hu).mp hcd; have hd : d ∉ Sy := fun hdS ↦ by
        have hm : c ∈ F₀.inCutSet (Sy : Set V) := ⟨mem_coe.not.mpr hu, d, mem_coe.mpr hdS, hcd₀⟩
        have hin : F₀.inCutSet (Sy : Set V) = ∅ :=
          coe_enteringTreeFinset F₀ y ▸ F₀.inCutSet_enteringTreeVerts_eq_empty y
        rwa [hin] at hm
      exact ⟨(ih hd).1, .head hcd₀ (ih hd).2⟩
  have hstay_in : ∀ {u w : V}, u ∈ Sy → ReflTransGen F₁.Adj u w → w ∈ Sy := fun hu huw ↦ by
    induction huw with | refl => exact hu | tail _ hcd ih => exact mem_coe.mp (hTy.supportedOn
      (((replaceOutArcs_adj F₀ Ty (Sy : Set V) _ _).mp hcd).elim (·.2)
        (fun h ↦ (h.1 (mem_coe.mpr ih)).elim))).2
  refine ⟨by
    ext r; simp only [F₁, mem_enteringRootFinset_iff, isSink_replaceOutArcs_iff, mem_coe]
    exact ⟨(·.elim (fun ⟨hrS, hrT⟩ ↦ (hrT.eq_of_reflTransGen (hTy.reaches hrS)).symm ▸
        mem_enteringRootFinset_iff.mp hyF₀) (·.2)), fun hrF₀ ↦ by
      by_cases hrS : r ∈ Sy
      · exact .inl ⟨hrS, (hF₀.eq_root_of_mem_enteringTreeVerts hrF₀ (mem_enteringRootFinset_iff.mp
          hyF₀) (self_mem_enteringTreeVerts F₀ r) (mem_enteringTreeVerts_iff.mpr
          (mem_enteringTreeFinset_iff.mp hrS))) ▸ hTy.isSink⟩
      · exact .inr ⟨hrS, hrF₀⟩⟩, fun l hl ↦ ?_⟩
  by_cases hly : l = y
  · subst hly; ext z
    refine ⟨fun hz ↦ by_contra fun hz' ↦ (hstay_out (mem_enteringTreeFinset_iff.mp hz) hz').1
        (mem_enteringTreeFinset_iff.mpr .refl), fun hz ↦ mem_enteringTreeFinset_iff.mpr ?_⟩
    have hlift : ∀ {u w : V}, ReflTransGen Ty.Adj u w → ReflTransGen F₁.Adj u w := fun huw ↦ by
      induction huw with
      | refl => exact .refl
      | @tail _ _ _ hcd ih => exact ih.tail ((replaceOutArcs_adj F₀ Ty (Sy : Set V) _ _).mpr
          (.inl ⟨(hTy.supportedOn hcd).1, hcd⟩))
    exact hlift (hTy.reaches (mem_coe.mpr hz))
  · have hdj_l : Disjoint (F₀.enteringTreeFinset l) Sy := Finset.disjoint_left.mpr fun u hul huy ↦
      hly (hF₀.eq_root_of_mem_enteringTreeVerts (mem_enteringRootFinset_iff.mp hl)
        (mem_enteringRootFinset_iff.mp hyF₀) (mem_enteringTreeFinset_iff.mp hul)
        (mem_enteringTreeFinset_iff.mp huy))
    ext z; refine ⟨fun hz ↦ mem_enteringTreeFinset_iff.mpr (hstay_out
        (mem_enteringTreeFinset_iff.mp hz) fun hzSy ↦ Finset.disjoint_left.mp hdj_l
          (mem_enteringTreeFinset_iff.mpr .refl) (hstay_in hzSy
            (mem_enteringTreeFinset_iff.mp hz))).2, fun hz ↦ mem_enteringTreeFinset_iff.mpr ?_⟩
    have hfwd : ∀ {u : V}, ReflTransGen F₀.Adj u l → ReflTransGen F₁.Adj u l := fun hu ↦ by
      induction hu using ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head _ _ hcd hdl ih => exact .head ((hnot_Sy (Finset.disjoint_left.mp hdj_l
          (mem_enteringTreeFinset_iff.mpr (.head hcd hdl)))).mpr hcd) ih
    exact hfwd (mem_enteringTreeFinset_iff.mp hz)

private lemma exists_algorithmStep_of_min_pred {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ Fintype.card V)
    {F' : Digraph V} (hF' : F' ∈ minEnteringForestsK G.toDigraph (barrierWeight p) (k - 1)) :
    ∃ F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k, IsAlgorithmStep G p F F' := by
  classical
  obtain ⟨F₀, hF₀_min, y, hy_roots, hDesc⟩ := property4_backward (by omega : 1 ≤ k) hkN hF'
  have hyF₀ : y ∈ F₀.enteringRootFinset := mem_enteringRootFinset_iff.mpr hy_roots
  have hF₀_prop := mem_enteringForestsK_iff.mp (mem_minEnteringForestsK_iff.mp hF₀_min).1
  have hF'_prop := mem_enteringForestsK_iff.mp (mem_minEnteringForestsK_iff.mp hF').1
  let Sy := F₀.enteringTreeFinset y; have hySy : y ∈ Sy := mem_enteringTreeFinset_iff.mpr .refl
  obtain ⟨⟨a, ha_verts⟩, ha_spec, _⟩ := hDesc.2.existsUnique_sink
  have haSy : a ∈ Sy := mem_enteringTreeFinset_iff.mpr (mem_enteringTreeVerts_iff.mp ha_verts)
  obtain ⟨b, hab_F'⟩ : ∃ b, F'.Adj a b := by_contra fun hnone ↦ by
    push Not at hnone
    have ha_root : a ∈ F'.enteringRoots := mem_enteringRoots_iff.mpr hnone
    rw [hDesc.1.2.2.2.2.2.1, Set.mem_sdiff, Set.mem_singleton_iff] at ha_root
    exact ha_root.2 (hF₀_prop.2.1.eq_root_of_mem_enteringTreeVerts (mem_enteringRoots_iff.mp
      ha_root.1) (mem_enteringRoots_iff.mp hy_roots) (self_mem_enteringTreeVerts F₀ a) ha_verts)
  have hb_not_Sy : b ∉ Sy := fun hbSy ↦ ha_spec.1 ⟨b, mem_enteringTreeVerts_iff.mpr
    (mem_enteringTreeFinset_iff.mp hbSy)⟩ (induce_adj.mpr hab_F')
  obtain ⟨x, ⟨hx_sink, hbx_reach⟩, _⟩ := hF₀_prop.2.1.existsUnique_root_reflTransGen b
  have hyx_val : y ≠ x := fun h ↦ hb_not_Sy
    (show b ∈ F₀.enteringTreeFinset y from h ▸ mem_enteringTreeFinset_iff.mpr hbx_reach)
  have hF'Sy_tree :
      G.toDigraph.IsEnteringTreeOn (Sy : Set V) a (F'.restrictVerts (Sy : Set V)) := by
    rw [isEnteringTreeOn_def]
    refine ⟨le_trans (F'.restrictVerts_le _) hF'_prop.1, F'.supportedOn_restrictVerts _,
      hF'_prop.2.1.restrictVerts _, mem_coe.mpr haSy, fun w haw ↦ ha_spec.1 ⟨w,
        mem_enteringTreeVerts_iff.mpr (mem_enteringTreeFinset_iff.mp (mem_coe.mp haw.2.2))⟩
        (induce_adj.mpr haw.1), fun u hu ↦ ?_⟩
    have hlift : ∀ {q r : F₀.enteringTreeVerts y}, ReflTransGen
        (F'.induce (F₀.enteringTreeVerts y)).Adj q r →
        ReflTransGen (F'.restrictVerts (Sy : Set V)).Adj q.1 r.1 := fun hqr ↦ by
      induction hqr with
      | refl => exact .refl
      | @tail c d _ hcd ih => exact ih.tail ⟨induce_adj.mp hcd, mem_coe.mpr
          (mem_enteringTreeFinset_iff.mpr (mem_enteringTreeVerts_iff.mp c.2)),
          mem_coe.mpr (mem_enteringTreeFinset_iff.mpr (mem_enteringTreeVerts_iff.mp d.2))⟩
    exact hlift (ha_spec.2 ⟨u, mem_enteringTreeVerts_iff.mpr
      (mem_enteringTreeFinset_iff.mp (mem_coe.mp hu))⟩)
  let Tex : Digraph V := ⟨fun u w ↦ (F'.restrictVerts (Sy : Set V)).Adj u w ∨ u = a ∧ w = b⟩
  have hTex_res : Tex.restrictVerts (Sy : Set V) = F'.restrictVerts (Sy : Set V) := by
    ext u w; simp only [Digraph.restrictVerts_adj, mem_coe, Tex]
    exact ⟨fun ⟨h, _, hw⟩ ↦ h.elim id (fun ⟨_, heq⟩ ↦ (hb_not_Sy (heq ▸ hw)).elim),
      fun h ↦ ⟨.inl h, h.2.1, h.2.2⟩⟩
  have hF'_Sy_adj : ∀ u ∈ Sy, ∀ w : V, F'.Adj u w ↔ Tex.Adj u w := fun u hu w ↦ by
    simp only [Tex, Digraph.restrictVerts_adj, mem_coe]
    refine ⟨fun huw ↦ ?_, (·.elim (·.1) (fun ⟨rfl, rfl⟩ ↦ hab_F'))⟩
    by_cases hw : w ∈ Sy; · exact .inl ⟨huw, hu, hw⟩
    have hua : u = a := by_contra fun hne ↦ by
      cases hF'Sy_tree.reaches (mem_coe.mpr hu) using ReflTransGen.head_induction_on with
      | refl => exact hne rfl
      | @head _ _ huz _ => exact hw ((hF'_prop.2.1.eq_of_adj_left huw huz.1) ▸ mem_coe.mp huz.2.2)
    subst hua; exact .inr ⟨rfl, hF'_prop.2.1.eq_of_adj_left huw hab_F'⟩
  have hF'_Sy_weight : arcWeightOn (barrierWeight p) F' Sy =
      arcWeight (barrierWeight p) (F'.restrictVerts (Sy : Set V)) + barrierWeight p a b := by
    have hTex_compl : arcWeightOn (barrierWeight p) Tex (Finset.univ \ Sy) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun hij ↦
        hij.elim (fun h ↦ ((Finset.mem_sdiff.mp hi).2 (mem_coe.mp h.2.1)).elim)
          (fun ⟨h1, _⟩ ↦ ((Finset.mem_sdiff.mp hi).2 (h1 ▸ haSy)).elim)
    have hTex_w := hTex_res ▸ arcWeight_of_isExitingTreeOn (barrierWeight p)
      (isExitingTreeOn_iff_exists_restrictVerts.mpr ⟨haSy, b, hb_not_Sy, hF'_prop.1 hab_F',
        hTex_res ▸ hF'Sy_tree, fun _ _ ↦ by rw [hTex_res]⟩) (.inr ⟨rfl, rfl⟩) hb_not_Sy
    linarith [arcWeightOn_add_compl (barrierWeight p) Tex Sy,
      arcWeightOn_congr (v := barrierWeight p) hF'_Sy_adj]
  have hThm2 := (theorem2 hF₀_min hyF₀ hDesc).mp hF'
  let Uy := (F'.restrictVerts (Sy : Set V)).toSimpleGraphInclusive
  have hUy_claim2 := claim2 hp haSy hF'Sy_tree
  have hnu_le : nu G p Sy ≤ (undirWeight p Uy : WithTop ℝ) := Finset.inf_le hUy_claim2.1
  have hbd_le : boundaryEdgeMinWeight G p Sy ≤ (p a b : WithTop ℝ) := Finset.inf_le
    (f := fun e : V × V ↦ (p e.1 e.2 : WithTop ℝ))
    (mem_boundaryEdgeFinset_iff (e := (a, b)).mpr ⟨haSy, hb_not_Sy, hF'_prop.1 hab_F'⟩)
  obtain ⟨r_nu, hr_nu⟩ :=
    WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hnu_le)
  obtain ⟨r_bd, hr_bd⟩ :=
    WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hbd_le)
  have hsum_eq : undirWeight p Uy + (-∑ t ∈ Sy, p t t) + p a b =
      r_nu + (-∑ t ∈ Sy, p t t) + r_bd := by
    rw [← WithTop.coe_eq_coe, WithTop.coe_add, WithTop.coe_add, WithTop.coe_add,
      WithTop.coe_add, hr_nu, hr_bd, ← claim6 G hp Sy, ← hThm2.1, hF'_Sy_weight, hUy_claim2.2,
      barrierWeight_apply, ← WithTop.coe_add, ← WithTop.coe_add]
    exact congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) (by ring)
  rw [← hr_nu, WithTop.coe_le_coe] at hnu_le; rw [← hr_bd, WithTop.coe_le_coe] at hbd_le
  have hUy_eq_nu : (undirWeight p Uy : WithTop ℝ) = nu G p Sy :=
    hr_nu ▸ congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) (by linarith : undirWeight p Uy = r_nu)
  have hpab_eq_bd : (p a b : WithTop ℝ) = boundaryEdgeMinWeight G p Sy :=
    hr_bd ▸ congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) (by linarith : p a b = r_bd)
  let Ty := SimpleGraph.orientToRootOn Uy (Sy : Set V) hySy
  have hTy_tree : G.toDigraph.IsEnteringTreeOn (Sy : Set V) y Ty :=
    SimpleGraph.isEnteringTreeOn_orientToRootOn (mem_undirTreesOn_iff.mp hUy_claim2.1) hySy
  let F₁ := F₀.replaceOutArcs Ty (Sy : Set V)
  have hF₁_ef_le := replaceOutArcs_mem_of_inCutSet hF₀_prop.1 hF₀_prop.2.1 hTy_tree.le
    hTy_tree.isEnteringForest
    (coe_enteringTreeFinset F₀ y ▸ F₀.inCutSet_enteringTreeVerts_eq_empty y)
  obtain ⟨hF₁_roots, hF₁_trees⟩ := replaceOutArcs_same_components hF₀_prop.2.1 hyF₀ hTy_tree
  have hF₁_min : F₁ ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k := by
    have hOn_eq : arcWeightOn (barrierWeight p) Ty Sy = arcWeightOn (barrierWeight p) F₀ Sy := by
      rw [arcWeightOn_eq_arcWeight_of_supportedOn (barrierWeight p) hTy_tree.supportedOn]
      exact WithTop.coe_eq_coe.mp ((claim5 hp (mem_minUndirTreesOn_iff.mpr ⟨hUy_claim2.1,
        hUy_eq_nu⟩) hySy hySy (fun t ht ↦ root_min_potential_of_mem_minEnteringForestsK hp hF₀_min
        hyF₀ ht)).2.2.symm.trans (property3 hF₀_min hyF₀).2.2.1)
    rw [mem_minEnteringForestsK_iff] at hF₀_min ⊢
    exact ⟨mem_enteringForestsK_iff.mpr ⟨hF₁_ef_le.1, hF₁_ef_le.2, hF₁_roots ▸ hF₀_prop.2.2⟩,
      by rw [arcWeight_replaceOutArcs, hOn_eq, sub_add_cancel, hF₀_min.2]⟩
  have hF₁_Sy : F₁.enteringTreeFinset y = Sy := hF₁_trees y hyF₀
  have hmerge_eq : mergeTreeStep F₁ y a b = F' := by
    have ha_F₁ : a ∈ F₁.enteringTreeFinset y := hF₁_Sy ▸ haSy
    have hU_eq : (F₁.restrictVerts (Sy : Set V)).toSimpleGraphInclusive = Uy := by
      have hres : F₁.restrictVerts (Sy : Set V) = Ty := by
        ext u w; simp only [F₁, Digraph.restrictVerts_adj, replaceOutArcs_adj, mem_coe]
        exact ⟨fun ⟨h, hu', _⟩ ↦ h.elim (·.2) (fun h' ↦ (h'.1 hu').elim),
          fun h ↦ ⟨.inl ⟨(hTy_tree.supportedOn h).1, h⟩, hTy_tree.supportedOn h⟩⟩
      exact hres ▸ SimpleGraph.toSimpleGraphInclusive_orientToRootOn
        (mem_undirTreesOn_iff.mp hUy_claim2.1) hySy
    have hTa_eq : SimpleGraph.orientToRootOn ((F₁.restrictVerts (F₁.enteringTreeFinset y :
        Set V)).toSimpleGraphInclusive) (F₁.enteringTreeFinset y : Set V) ha_F₁ =
        F'.restrictVerts (Sy : Set V) := by
      rw [show SimpleGraph.orientToRootOn ((F₁.restrictVerts (F₁.enteringTreeFinset y :
        Set V)).toSimpleGraphInclusive) (F₁.enteringTreeFinset y : Set V) ha_F₁ =
        SimpleGraph.orientToRootOn Uy (Sy : Set V) haSy by simp only [hF₁_Sy, hU_eq]]
      exact congrArg Subtype.val ((SimpleGraph.enteringTreeOnEquivUndirTreeOn G (Sy : Set V)
        (mem_coe.mpr haSy)).left_inv ⟨F'.restrictVerts (Sy : Set V), hF'Sy_tree⟩)
    rw [mergeTreeStep_of_mem ha_F₁]; ext u w; rw [replaceOutArcs_adj, hTa_eq, hF₁_Sy, mem_coe]
    by_cases hu : u ∈ Sy
    · simp only [hu, true_and, not_true_eq_false, false_and, or_false]
      exact (hF'_Sy_adj u hu w).symm
    · simp only [hu, false_and, not_false_eq_true, true_and, false_or]
      exact (by rw [replaceOutArcs_adj, mem_coe]; exact ⟨(·.elim (fun h1 ↦ (hu h1.1).elim)
          (·.2)), (.inr ⟨hu, ·⟩)⟩ : F₁.Adj u w ↔ F₀.Adj u w).trans
        (hDesc.1.adj_iff_of_notMem_enteringTreeVerts
          (by rwa [← coe_enteringTreeFinset F₀ y, mem_coe])).symm
  let y_sub : ↥F₁.enteringRootFinset := ⟨y, hF₁_roots ▸ hyF₀⟩
  let x_sub : ↥F₁.enteringRootFinset := ⟨x, hF₁_roots ▸ mem_enteringRootFinset_iff.mpr hx_sink⟩
  have hbx_F₁ : b ∈ F₁.enteringTreeFinset x := hF₁_trees x
    (mem_enteringRootFinset_iff.mpr hx_sink) ▸ mem_enteringTreeFinset_iff.mpr hbx_reach
  have hpab_enlarged : (p a b : WithTop ℝ) = enlargedPotentialWeight F₁ G p y_sub x_sub := by
    rw [enlargedPotentialWeight_of_ne F₁ G p (fun h ↦ hyx_val (congrArg Subtype.val h))]
    refine le_antisymm ?_ ?_
    · rw [hpab_eq_bd, show Sy = F₁.enteringTreeFinset y_sub.1 from (hF₁_trees y hyF₀).symm,
        boundaryEdgeMinWeight_eq_inf_crossMinWeight hF₁_ef_le.2 G p y_sub.2]
      exact Finset.inf_le (Finset.mem_erase.mpr ⟨hyx_val.symm, x_sub.2⟩)
    · rw [crossMinWeight_def]; exact Finset.inf_le (f := fun e : V × V ↦ (p e.1 e.2 : WithTop ℝ))
        (mem_crossEdgeFinset_iff (e := (a, b)).mpr ⟨hF₁_Sy ▸ haSy, hbx_F₁, hF'_prop.1 hab_F'⟩)
  refine ⟨F₁, hF₁_min, y_sub, x_sub, (fun h ↦ hyx_val (congrArg Subtype.val h)), ?_, ?_, a, b,
    hF₁_Sy ▸ haSy, hbx_F₁, hF'_prop.1 hab_F', hpab_enlarged, hmerge_eq.symm⟩
  · rw [enlargedBarrierWeight_of_ne F₁ G p (fun h ↦ hyx_val (congrArg Subtype.val h)),
      ← hpab_enlarged, enlargedBarrier_inf_eq hp hF₁_min, hpab_eq_bd,
      ← inc_eq_boundaryEdgeMinWeight_sub_diag hp hF₀_min hyF₀, hThm2.2, hF₁_roots]
    exact Finset.inf_congr rfl fun l hl ↦ by rw [hF₁_trees l hl]
  · rw [enlargedBarrierWeight_of_ne F₁ G p (fun h ↦ hyx_val (congrArg Subtype.val h)),
      ← hpab_enlarged, withTopSub_coe_coe]; exact WithTop.coe_ne_top

/-- **Exact soundness and completeness of the recurrent barrier-forest algorithm**: for symmetric
`p` and `1 ≤ k ≤ Fintype.card V`, `F` is constructible in `Fintype.card V - k` steps iff
`F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k`. -/
theorem algorithmReachable_iff_mem_minEnteringForestsK {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card V) (F : Digraph V) :
    AlgorithmReachable G p (Fintype.card V - k) F ↔
      F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k := by
  have hmain : ∀ l : ℕ, l < Fintype.card V → ∀ H : Digraph V, AlgorithmReachable G p l H ↔
      H ∈ minEnteringForestsK G.toDigraph (barrierWeight p) (Fintype.card V - l) := fun l ↦ by
    induction l with
    | zero =>
      intro _ H; rw [Nat.sub_zero, algorithmReachable_zero_iff, mem_minEnteringForestsK_iff,
        enteringForestsK_card, Finset.mem_singleton, phi_card]
      exact ⟨fun h ↦ ⟨h, by simp [h]⟩, (·.1)⟩
    | succ l ih =>
      intro hl H; rw [algorithmReachable_succ_iff,
        show Fintype.card V - (l + 1) = (Fintype.card V - l) - 1 by omega]
      refine ⟨fun ⟨Fprev, hr, hs⟩ ↦ isAlgorithmStep_sound hp ((ih (by omega) Fprev).mp hr) hs,
        fun hH ↦ ?_⟩
      obtain ⟨Fprev, hFp, hs⟩ :=
        exists_algorithmStep_of_min_pred hp (by omega) (Nat.sub_le _ _) hH
      exact ⟨Fprev, (ih (by omega) Fprev).mpr hFp, hs⟩
  simpa only [show Fintype.card V - (Fintype.card V - k) = k by omega] using
    hmain (Fintype.card V - k) (by omega) F

/-- Existence of a valid algorithm step from any minimal `k`-tree entering forest (`2 ≤ k`) of a
connected potential graph. -/
theorem exists_isAlgorithmStep_of_connected {G : SimpleGraph V} {p : V → V → ℝ}
    (hG : G.Connected) {k : ℕ} (hk : 2 ≤ k) {F : Digraph V}
    (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k) :
    ∃ F', IsAlgorithmStep G p F F' := by
  have hF_prop := mem_enteringForestsK_iff.mp (mem_minEnteringForestsK_iff.mp hF).1
  have hne : (Finset.univ : Finset (↥F.enteringRootFinset × ↥F.enteringRootFinset)).Nonempty :=
    let ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < F.enteringRootFinset.card)
    ⟨(⟨r, hr⟩, ⟨r, hr⟩), Finset.mem_univ _⟩
  obtain ⟨⟨y, x⟩, _, hmin_eq⟩ := Finset.exists_mem_eq_inf Finset.univ hne
    (fun e : ↥F.enteringRootFinset × ↥F.enteringRootFinset ↦ enlargedBarrierWeight F G p e.1 e.2)
  obtain ⟨r₁, r₂, hradj⟩ : ∃ r₁ r₂ : ↥F.enteringRootFinset, (enlargedGraph F G).Adj r₁ r₂ := by
    obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < F.enteringRootFinset.card)
    obtain ⟨w⟩ :=
      (enlargedGraph_connected_of_connected hF_prop.2.1 hG).preconnected ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
    cases w with | nil => exact (hrne rfl).elim | @cons _ v _ hadj _ => exact ⟨⟨r₁, hr₁⟩, v, hadj⟩
  have hv_ne_top : enlargedBarrierWeight F G p y x ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [enlargedBarrierWeight_eq_barrierWeight_of_adj F G p hradj]; exact WithTop.coe_ne_top)
    (hmin_eq ▸ Finset.inf_le (f := fun e : ↥F.enteringRootFinset × ↥F.enteringRootFinset ↦
      enlargedBarrierWeight F G p e.1 e.2) (Finset.mem_univ (r₁, r₂)))
  have hyx : y ≠ x := fun h ↦ hv_ne_top (h ▸ enlargedBarrierWeight_diag F G p y)
  have hcross_ne :
      (crossEdgeFinset G (F.enteringTreeFinset y.1) (F.enteringTreeFinset x.1)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [enlargedBarrierWeight_of_ne F G p hyx, enlargedPotentialWeight_of_ne F G p hyx,
      crossMinWeight_def, hemp, Finset.inf_empty, withTopSub_top_left] at hv_ne_top
    exact hv_ne_top rfl
  obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ := Finset.exists_mem_eq_inf _ hcross_ne
    (fun e : V × V ↦ (p e.1 e.2 : WithTop ℝ))
  rw [mem_crossEdgeFinset_iff] at hab_mem
  refine ⟨mergeTreeStep F y.1 a b, y, x, hyx, hmin_eq.symm, hv_ne_top, a, b, hab_mem.1,
    hab_mem.2.1, hab_mem.2.2, ?_, rfl⟩
  rw [enlargedPotentialWeight_of_ne F G p hyx, crossMinWeight_def, hab_min]

/-- Constructive single iteration of the recurrent algorithm: chooses a valid `IsAlgorithmStep`
successor when one exists, leaving `F` unchanged otherwise. -/
noncomputable def barrierForestStep (G : SimpleGraph V) (p : V → V → ℝ) (F : Digraph V) :
    Digraph V := @dite (Digraph V) (∃ F', IsAlgorithmStep G p F F') (Classical.propDecidable _)
  (fun h ↦ h.choose) (fun _ ↦ F)

theorem barrierForestStep_def (G : SimpleGraph V) (p : V → V → ℝ) (F : Digraph V) :
    barrierForestStep G p F = @dite (Digraph V) (∃ F', IsAlgorithmStep G p F F')
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ F) := by rfl

/-- `l`-th iterate of the recurrent algorithm starting from the empty forest `⊥`. -/
noncomputable def barrierForestIter (G : SimpleGraph V) (p : V → V → ℝ) : ℕ → Digraph V
  | 0 => ⊥
  | l + 1 => barrierForestStep G p (barrierForestIter G p l)

@[simp] theorem barrierForestIter_zero (G : SimpleGraph V) (p : V → V → ℝ) :
    barrierForestIter G p 0 = ⊥ := by rfl

@[simp] theorem barrierForestIter_succ (G : SimpleGraph V) (p : V → V → ℝ) (l : ℕ) :
    barrierForestIter G p (l + 1) = barrierForestStep G p (barrierForestIter G p l) := by rfl

/-- **Constructive soundness of the iterative algorithm**: for connected `G`, symmetric `p`, and
`l ≤ Fintype.card V - 1`, `barrierForestIter G p l` is `l`-step reachable and minimal. -/
theorem barrierForestIter_mem_minEnteringForestsK {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) (hG : G.Connected) {l : ℕ} (hl : l ≤ Fintype.card V - 1) :
    AlgorithmReachable G p l (barrierForestIter G p l) ∧ barrierForestIter G p l ∈
      minEnteringForestsK G.toDigraph (barrierWeight p) (Fintype.card V - l) := by
  have hN : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  induction l with
  | zero => rw [barrierForestIter_zero, Nat.sub_zero]; exact ⟨.zero,
      (bot_mem_minEnteringForestsK_card G p).1⟩
  | succ l ih =>
    obtain ⟨hreach_l, hmin_l⟩ := ih (by omega)
    have hex := exists_isAlgorithmStep_of_connected hG (by omega) hmin_l
    have hstep_eq : barrierForestIter G p (l + 1) = hex.choose := by
      rw [barrierForestIter_succ, barrierForestStep_def]; split_ifs; rfl
    exact ⟨.step hreach_l (hstep_eq ▸ hex.choose_spec),
      (by omega : Fintype.card V - (l + 1) = (Fintype.card V - l) - 1) ▸
        isAlgorithmStep_sound hp hmin_l (hstep_eq ▸ hex.choose_spec)⟩

/-- Iteration count indexed by target trees `k` (`1 ≤ k ≤ Fintype.card V`): `Fintype.card V - k`
iterations produce a minimal `k`-tree entering forest. -/
theorem barrierForestIter_sub_mem_minEnteringForestsK {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k)
    (hkN : k ≤ Fintype.card V) :
    barrierForestIter G p (Fintype.card V - k) ∈
      minEnteringForestsK G.toDigraph (barrierWeight p) k := by
  have h := (barrierForestIter_mem_minEnteringForestsK hp hG
    (l := Fintype.card V - k) (by omega)).2
  rwa [show Fintype.card V - (Fintype.card V - k) = k by omega] at h

private lemma simpleGraphEdgeFinset_eq_biUnion_componentEdgeFinset [DecidableEq V] {F : Digraph V}
    (hF : F.IsEnteringForest) :
    simpleGraphEdgeFinset F.toSimpleGraphInclusive =
      F.enteringRootFinset.biUnion (componentEdgeFinset F) := by
  ext e; induction e using Sym2.ind with | _ u w =>
  simp only [mem_simpleGraphEdgeFinset_iff, SimpleGraph.mem_edgeSet, Finset.mem_biUnion,
    mem_componentEdgeFinset_iff, toSimpleGraphInclusive_adj_iff, Digraph.restrictVerts_adj,
    mem_coe]
  refine ⟨fun ⟨hne, huw⟩ ↦ ?_, fun ⟨t, _, hne, h⟩ ↦ ⟨hne, h.imp (·.1) (·.1)⟩⟩
  rcases huw with huw | hwu
  · obtain ⟨t, ⟨ht_sink, hwt⟩, _⟩ := hF.existsUnique_root_reflTransGen w
    exact ⟨t, mem_enteringRootFinset_iff.mpr ht_sink, hne, .inl ⟨huw,
      mem_enteringTreeFinset_iff.mpr (.head huw hwt), mem_enteringTreeFinset_iff.mpr hwt⟩⟩
  · obtain ⟨t, ⟨ht_sink, hut⟩, _⟩ := hF.existsUnique_root_reflTransGen u
    exact ⟨t, mem_enteringRootFinset_iff.mpr ht_sink, hne, .inr ⟨hwu,
      mem_enteringTreeFinset_iff.mpr (.head hwu hut), mem_enteringTreeFinset_iff.mpr hut⟩⟩

/-- **Single-step undirected edge-set nesting**: every step of the recurrent algorithm strictly
enlarges the undirected edge finset of the current entering forest. -/
theorem isAlgorithmStep_edge_ssubset {G : SimpleGraph V} {p : V → V → ℝ} {F F' : Digraph V}
    (hstep : IsAlgorithmStep G p F F') (hF : F.IsEnteringForest) (hFD : F ≤ G.toDigraph) :
    simpleGraphEdgeFinset F.toSimpleGraphInclusive ⊂
      simpleGraphEdgeFinset F'.toSimpleGraphInclusive := by
  let _ := Classical.decEq V
  obtain ⟨y, x, hyx, _, _, a, b, ha, hbx, hab, _, rfl⟩ := hstep
  have hb : b ∉ F.enteringTreeFinset y.1 := fun hby ↦ hyx (Subtype.ext
    (hF.eq_root_of_mem_enteringTreeVerts (mem_enteringRootFinset_iff.mp y.2)
      (mem_enteringRootFinset_iff.mp x.2) (mem_enteringTreeFinset_iff.mp hby)
      (mem_enteringTreeFinset_iff.mp hbx)))
  have hF' : (mergeTreeStep F y.1 a b).IsEnteringForest :=
    (mergeTreeStep_isDescendant hFD hF y.2 ha hb hab).1.2.2.2.1
  have hx' : x.1 ∈ (mergeTreeStep F y.1 a b).enteringRootFinset :=
    mem_enteringRootFinset_mergeTreeStep_absorber hFD hF y.2 x.2 ha hb hbx hab
  have hcomp_x := (componentEdgeFinset_mergeTreeStep_absorber hFD hF y.2 x.2 ha hb hbx hab).1
  refine (Finset.ssubset_iff_of_subset fun e he ↦ ?_).mpr ⟨s(a, b), ?_, fun hmem_F ↦ ?_⟩
  · rw [simpleGraphEdgeFinset_eq_biUnion_componentEdgeFinset hF, Finset.mem_biUnion] at he
    rw [simpleGraphEdgeFinset_eq_biUnion_componentEdgeFinset hF', Finset.mem_biUnion]
    obtain ⟨t, ht, het⟩ := he
    by_cases hty : t = y.1
    · refine ⟨x.1, hx', ?_⟩
      rw [hcomp_x]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hty ▸ het))
    · by_cases htx : t = x.1
      · refine ⟨x.1, hx', ?_⟩
        rw [hcomp_x]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (htx ▸ het))
      · have ht' : t ∈ (mergeTreeStep F y.1 a b).enteringRootFinset := by
          rw [enteringRootFinset_mergeTreeStep hFD hF y.2 ha hb hab]
          exact Finset.mem_erase.mpr ⟨hty, ht⟩
        refine ⟨t, ht', ?_⟩
        rw [componentEdgeFinset_mergeTreeStep_of_ne hFD hF y.2 x.2 ha hb hbx hab ht' htx]
        exact het
  · exact mem_simpleGraphEdgeFinset_iff.mpr ⟨G.ne_of_adj hab, .inl (mergeTreeStep_adj_exit ha)⟩
  · rw [mem_simpleGraphEdgeFinset_iff, SimpleGraph.mem_edgeSet, toSimpleGraphInclusive_adj_iff]
      at hmem_F
    rcases hmem_F.2 with habF | hbaF
    · have hm : b ∈ F.outCutSet (F.enteringTreeVerts y.1) :=
        ⟨by rwa [← coe_enteringTreeFinset F y.1, mem_coe], a,
          by rwa [← coe_enteringTreeFinset F y.1, mem_coe], habF⟩
      rwa [hF.outCutSet_enteringTreeVerts_eq_empty (mem_enteringRootFinset_iff.mp y.2)] at hm
    · have ha_not_x : a ∉ F.enteringTreeFinset x.1 := fun hax ↦ hyx (Subtype.ext
        (hF.eq_root_of_mem_enteringTreeVerts (mem_enteringRootFinset_iff.mp y.2)
          (mem_enteringRootFinset_iff.mp x.2) (mem_enteringTreeFinset_iff.mp ha)
          (mem_enteringTreeFinset_iff.mp hax)))
      have hm : a ∈ F.outCutSet (F.enteringTreeVerts x.1) :=
        ⟨by rwa [← coe_enteringTreeFinset F x.1, mem_coe], b,
          by rwa [← coe_enteringTreeFinset F x.1, mem_coe], hbaF⟩
      rwa [hF.outCutSet_enteringTreeVerts_eq_empty (mem_enteringRootFinset_iff.mp x.2)] at hm

/-- **Strict edge-set nesting along algorithm steps**: for `l₁ < l₂ ≤ Fintype.card V - 1`, the
undirected edge finset of `barrierForestIter G p l₁` is a strict subset of that of
`barrierForestIter G p l₂`. -/
theorem barrierForestIter_edge_ssubset_of_lt {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) (hG : G.Connected) {l₁ l₂ : ℕ} (hl₁₂ : l₁ < l₂)
    (hl₂ : l₂ ≤ Fintype.card V - 1) :
    simpleGraphEdgeFinset (barrierForestIter G p l₁).toSimpleGraphInclusive ⊂
      simpleGraphEdgeFinset (barrierForestIter G p l₂).toSimpleGraphInclusive := by
  have hstep1 : ∀ l : ℕ, l < Fintype.card V - 1 →
      simpleGraphEdgeFinset (barrierForestIter G p l).toSimpleGraphInclusive ⊂
        simpleGraphEdgeFinset (barrierForestIter G p (l + 1)).toSimpleGraphInclusive :=
    fun l hl ↦ by
    have hmin_l := (barrierForestIter_mem_minEnteringForestsK hp hG (le_of_lt hl)).2
    have hprop := mem_enteringForestsK_iff.mp (mem_minEnteringForestsK_iff.mp hmin_l).1
    have hex := exists_isAlgorithmStep_of_connected hG (by omega) hmin_l
    have hstep_eq : barrierForestIter G p (l + 1) = hex.choose := by
      rw [barrierForestIter_succ, barrierForestStep_def]; split_ifs; rfl
    exact isAlgorithmStep_edge_ssubset (hstep_eq ▸ hex.choose_spec) hprop.2.1 hprop.1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl₁₂
  clear hl₁₂
  induction d with
  | zero => exact hstep1 l₁ (by omega)
  | succ d ih => exact (ih (by omega)).trans (hstep1 (l₁ + d + 1) (by omega))

/-- **Procedural edge-set nesting of the barrier algorithm**: for tree counts `1 ≤ m < n ≤ N`, the
minimal `n`-tree forest produced by the algorithm has a strictly smaller undirected edge finset than
the minimal `m`-tree forest produced after `N - m` steps. -/
theorem barrierForestIter_edge_ssubset {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) (hG : G.Connected) {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hn : n ≤ Fintype.card V) :
    simpleGraphEdgeFinset (barrierForestIter G p (Fintype.card V - n)).toSimpleGraphInclusive ⊂
      simpleGraphEdgeFinset (barrierForestIter G p (Fintype.card V - m)).toSimpleGraphInclusive :=
  barrierForestIter_edge_ssubset_of_lt hp hG (by omega) (by omega)

end RecurrentAlgorithm

section ComplexityBounds

/-- At a merge step with `k` current roots, `k - 2` remaining roots `l ≠ x` need updates. -/
theorem card_other_roots_mergeTreeStep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Digraph V} {k : ℕ} (hFD : F ≤ G.toDigraph) (hF : F.IsEnteringForest)
    (hcard : F.enteringRootFinset.card = k) {y x a b : V} (hy : y ∈ F.enteringRootFinset)
    (hx : x ∈ F.enteringRootFinset) (ha : a ∈ F.enteringTreeFinset y)
    (hb : b ∉ F.enteringTreeFinset y) (hbx : b ∈ F.enteringTreeFinset x) (hab : G.Adj a b) :
    ((mergeTreeStep F y a b).enteringRootFinset.erase x).card = k - 2 := by
  have hx' := mem_enteringRootFinset_mergeTreeStep_absorber hFD hF hy hx ha hb hbx hab
  have her : (mergeTreeStep F y a b).enteringRootFinset = F.enteringRootFinset.erase y := by
    ext r; rw [enteringRootFinset_mergeTreeStep hFD hF hy ha hb hab]; simp [Finset.mem_erase]
  rw [Finset.card_erase_of_mem hx', her, Finset.card_erase_of_mem hy, hcard, Nat.sub_sub]

/-- Number of off-diagonal entries of the `k × k` enlarged barrier matrix at forest `F`. -/
theorem card_offDiag_enlarged_matrix {V : Type*} [Fintype V] (F : Digraph V) :
    F.enteringRootFinset.offDiag.card =
      F.enteringRootFinset.card * (F.enteringRootFinset.card - 1) := by
  rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

private lemma sum_Icc_insert_right (a b : ℕ) (h : a ≤ b + 1) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc a (b + 1), f k = f (b + 1) + ∑ k ∈ Finset.Icc a b, f k := by
  rw [show Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) from by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]

private lemma two_mul_sum_Icc_sub_two (n : ℕ) :
    2 * ∑ k ∈ Finset.Icc 2 n, (k - 2) = (n - 1) * (n - 2) := by
  induction n with | zero => simp | succ m ih =>
    rcases m with _ | m; · simp
    rw [sum_Icc_insert_right 2 (m + 1) (by omega), mul_add, ih]
    rcases m with _ | m; · simp
    simp only [show m + 1 + 2 - 2 = m + 1 by omega, show m + 1 + 1 - 1 = m + 1 by omega,
      show m + 1 + 1 - 2 = m by omega, show m + 1 + 2 - 1 = m + 2 by omega]; ring

/-- **Matrix-update potential-comparison count (`O(N^2)`)**. -/
theorem sum_stepD_potential_comparisons (N : ℕ) :
    (∑ k ∈ Finset.Icc 2 N, (k - 2)) = (N - 1) * (N - 2) / 2 ∧
      (∑ k ∈ Finset.Icc 2 N, (k - 2)) ≤ N ^ 2 := by
  have heq : (∑ k ∈ Finset.Icc 2 N, (k - 2)) = (N - 1) * (N - 2) / 2 := by
    have := two_mul_sum_Icc_sub_two N; omega
  exact ⟨heq, heq ▸ sq N ▸
    le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul (Nat.sub_le N 1) (Nat.sub_le N 2))⟩

/-- **Matrix-update barrier-arc count (`O(N^2)`)**. -/
theorem sum_stepD_barrier_updates (N : ℕ) :
    (∑ k ∈ Finset.Icc 2 N, 2 * (k - 2)) = (N - 1) * (N - 2) ∧
      (∑ k ∈ Finset.Icc 2 N, 2 * (k - 2)) ≤ N ^ 2 := by
  rw [← Finset.mul_sum, two_mul_sum_Icc_sub_two]
  exact ⟨rfl, by rw [sq]; exact Nat.mul_le_mul (Nat.sub_le N 1) (Nat.sub_le N 2)⟩

/-- Exact closed form `6 * ∑_{k=1}^N k^2 = N (N + 1) (2 N + 1)`. -/
theorem six_mul_sum_sq_Icc (N : ℕ) :
    6 * ∑ k ∈ Finset.Icc 1 N, k ^ 2 = N * (N + 1) * (2 * N + 1) := by
  induction N with | zero => simp | succ m ih =>
    rw [sum_Icc_insert_right 1 m (by omega), mul_add, ih]; ring

/-- **Matrix-scan count (`O(N^3)`)**. -/
theorem sum_stepA_offDiag_entries_le (N : ℕ) :
    3 * ∑ k ∈ Finset.Icc 2 N, k * (k - 1) = (N - 1) * N * (N + 1) ∧
      (∑ k ∈ Finset.Icc 2 N, k * (k - 1)) ≤ N ^ 3 ∧ (∑ k ∈ Finset.Icc 2 N, k ^ 2) ≤ N ^ 3 := by
  have h3 : ∀ n : ℕ, 3 * ∑ k ∈ Finset.Icc 2 n, k * (k - 1) = (n - 1) * n * (n + 1) := fun n ↦ by
    induction n with | zero => simp | succ m ih =>
      rcases m with _ | m; · simp
      rw [sum_Icc_insert_right 2 (m + 1) (by omega), mul_add, ih]
      zify [show 1 ≤ m + 2 by omega, show 1 ≤ m + 1 by omega]; ring
  have hsq_le : ∑ k ∈ Finset.Icc 2 N, k ^ 2 ≤ N ^ 3 := by
    rcases N with _ | m; · simp
    have hsub : ∑ k ∈ Finset.Icc 2 (m + 1), k ^ 2 + 1 = ∑ k ∈ Finset.Icc 1 (m + 1), k ^ 2 := by
      rw [show Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) from by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      ring
    have h6' : 6 * (∑ k ∈ Finset.Icc 2 (m + 1), k ^ 2) + 6 = (m + 1) * (m + 2) * (2 * m + 3) := by
      have := hsub ▸ six_mul_sum_sq_Icc (m + 1); linarith
    have hpoly : (m + 1) * (m + 2) * (2 * m + 3) ≤ 6 * (m + 1) ^ 3 + 6 := by
      rcases m with _ | m'; · norm_num
      nlinarith [sq_nonneg m']
    omega
  exact ⟨h3 N, le_trans (Finset.sum_le_sum fun k _ ↦ by
    rw [sq]; exact Nat.mul_le_mul_left k (Nat.sub_le k 1)) hsq_le, hsq_le⟩

/-- **Total complexity bound (`O(N^3)`)**. -/
theorem sum_total_algorithm_ops_le (N : ℕ) :
    (∑ k ∈ Finset.Icc 2 N, (k * (k - 1) + (k - 2) + 2 * (k - 2))) ≤ 2 * N ^ 3 := by
  calc ∑ k ∈ Finset.Icc 2 N, (k * (k - 1) + (k - 2) + 2 * (k - 2))
      ≤ ∑ k ∈ Finset.Icc 2 N, 2 * k ^ 2 := Finset.sum_le_sum fun k hk ↦ by
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        zify [hk2, le_trans (by decide : 1 ≤ 2) hk2]; nlinarith
    _ = 2 * ∑ k ∈ Finset.Icc 2 N, k ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ 2 * N ^ 3 := Nat.mul_le_mul_left 2 (sum_stepA_offDiag_entries_le N).2.2

end ComplexityBounds

end Papers.arxiv_2504_14484
