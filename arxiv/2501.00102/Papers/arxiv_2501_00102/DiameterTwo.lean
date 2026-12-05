module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Abundancy of $z$-\v
   Solt\'es' digraphs", arXiv:2501.00102 (v1), https://arxiv.org/abs/2501.00102v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2501_00102.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diameter-Two Obstructions and Sparse Negative-Šoltés' Circulant Digraphs

This module formalizes the dense minimum-degree proposition, the general diameter-two obstruction
from the appendix, and the sparse circulant construction of infinitely many negative-Šoltés'
digraphs from Stijn Cambie, *"Abundancy of $z$-\v Solt\'es' digraphs"* (`arXiv:2501.00102v1`),
under standard Lean axioms:

1. **Dense digraphs with `δ⁻(D) + δ⁺(D) ≥ n ≥ 4` and the complete-digraph boundary**:
   every non-adjacent pair of distinct vertices has at least two directed `2`-step midpoints
   (`two_le_ncard_outNeighbor_inter_inNeighbor`), implying strong connectivity and diameter at most
   `2` for both `D` and `deleteVert D v` (with exact diameter `2` if and only if the corresponding
   digraph is not complete loopless), exact preservation of all surviving pairwise distances
   (`dist_deleteVert_eq_of_card_le_minDegree_sum`), and strict total-distance drop
   `W(D) - W(D \ v) ≥ 2(n - 1) > 0` (`totalDist_deleteVert_lt_of_card_le_minDegree_sum`), alongside
   the boundary witness on `(⊤ : Digraph (Fin 4)).loopless`
   (`top_loopless_fin4_minDegree_counterexample`).
2. **Diameter-two obstruction to negative-Šoltés' digraphs**:
   every strongly connected finite digraph `D` on `n > 1` vertices with `D.diam ≤ 2` admits a
   vertex `v` such that either `deleteVert D v` is not strongly connected or
   `totalDist (deleteVert D v) < totalDist D`
   (`exists_not_isStronglyConnected_or_totalDist_deleteVert_lt`), proved via loopless reduction,
   handshaking on minimum degree `2`, unique-midpoint averaging over non-arcs, and disjoint
   `2`-step bypasses of length at most `4`. Consequently, every nontrivial negative-Šoltés' digraph
   (and every nontrivial Šoltés' digraph) has diameter at least `3`
   (`three_le_diam_of_isNegativeSoltesDigraph`, `three_le_diam_of_isSoltesDigraph`).
3. **Sparse circulant digraphs with negative vertex-deletion difference**:
   for any nonempty jump set `S ⊆ [1, n - 2]` with `(S.sup id : ℝ) ≤ Real.sqrt n / 9`,
   `circulantDigraph n S` has diameter at most `n / m + m` (`m = S.sup id`) and satisfies
   `totalDist (circulantDigraph n S) < totalDist (deleteVert (circulantDigraph n S) v)` for every
   vertex `v` (`totalDist_lt_totalDist_deleteVert_circulant`), yielding a `z`-Šoltés' digraph with
   `z < 0` (`exists_neg_isZSoltesDigraph_circulant`, `isNegativeSoltesDigraph_circulant`) and
   infinitely many orders carrying negative-Šoltés' circulant digraphs
   (`infinite_orders_neg_isZSoltesDigraph_circulant`).

## Main declarations

- `Papers.arxiv_2501_00102.two_le_ncard_outNeighbor_inter_inNeighbor`,
  `Papers.arxiv_2501_00102.diam_le_two_of_card_le_minDegree_sum`,
  `Papers.arxiv_2501_00102.diam_eq_two_iff_of_card_le_minDegree_sum`,
  `Papers.arxiv_2501_00102.diam_deleteVert_le_two_of_card_le_minDegree_sum`,
  `Papers.arxiv_2501_00102.diam_deleteVert_eq_two_iff_of_card_le_minDegree_sum`,
  `Papers.arxiv_2501_00102.dist_deleteVert_eq_of_card_le_minDegree_sum`,
  `Papers.arxiv_2501_00102.totalDist_deleteVert_lt_of_card_le_minDegree_sum`,
  `Papers.arxiv_2501_00102.top_loopless_fin4_minDegree_counterexample`
- `Papers.arxiv_2501_00102.exists_not_isStronglyConnected_or_totalDist_deleteVert_lt`,
  `Papers.arxiv_2501_00102.three_le_diam_of_isNegativeSoltesDigraph`,
  `Papers.arxiv_2501_00102.three_le_diam_of_isSoltesDigraph`
- `Papers.arxiv_2501_00102.diam_circulantDigraph_le`,
  `Papers.arxiv_2501_00102.totalDist_sub_deleteVert_circulant_lt_zero`,
  `Papers.arxiv_2501_00102.totalDist_lt_totalDist_deleteVert_circulant`,
  `Papers.arxiv_2501_00102.exists_neg_isZSoltesDigraph_circulant`,
  `Papers.arxiv_2501_00102.isNegativeSoltesDigraph_circulant`,
  `Papers.arxiv_2501_00102.isNegativeSoltesDigraph_circulant_of_sq_le`,
  `Papers.arxiv_2501_00102.infinite_orders_neg_isZSoltesDigraph_circulant`

## Source correspondence

- `SD.tex`:
  - Section 2, Proposition 5 (lines 194–202):
    `two_le_ncard_outNeighbor_inter_inNeighbor`,
    `isStronglyConnected_of_card_le_minDegree_sum`,
    `diam_le_two_of_card_le_minDegree_sum`,
    `diam_eq_two_iff_of_card_le_minDegree_sum`,
    `isStronglyConnected_deleteVert_of_card_le_minDegree_sum`,
    `diam_deleteVert_le_two_of_card_le_minDegree_sum`,
    `diam_deleteVert_eq_two_iff_of_card_le_minDegree_sum`,
    `dist_deleteVert_eq_of_card_le_minDegree_sum`,
    `two_mul_card_sub_one_le_totalDist_sub_deleteVert`,
    `totalDist_deleteVert_lt_of_card_le_minDegree_sum`,
    `not_isNegativeSoltesDigraph_of_card_le_minDegree_sum`,
    `not_isSoltesDigraph_of_card_le_minDegree_sum`,
    `top_loopless_fin4_minDegree_counterexample`.
  - Section 2, Proposition 6 (lines 212–232):
    `diam_circulantDigraph_le`,
    `totalDist_sub_deleteVert_circulant_lt_zero`,
    `totalDist_lt_totalDist_deleteVert_circulant`,
    `exists_neg_isZSoltesDigraph_circulant`,
    `isNegativeSoltesDigraph_circulant`,
    `isNegativeSoltesDigraph_circulant_of_sq_le`,
    `infinite_orders_neg_isZSoltesDigraph_circulant`.
  - Appendix A, Proposition 9 (`\label{prop:diam_ge3}`, lines 325–343):
    `exists_not_isStronglyConnected_or_totalDist_deleteVert_lt`,
    `three_le_diam_of_isNegativeSoltesDigraph`,
    `three_le_diam_of_isSoltesDigraph`.

## Formalization Notes

- **Section 2, Proposition 5 (`SD.tex`, lines 194–197, `arXiv:2501.00102v1`)**:
  The statement asserts that if `δ⁻(D) + δ⁺(D) ≥ n ≥ 4`, then both `D` and `D \ v` have diameter
  equal to `2`, and consequently `W(D) - W(D \ v) > 0`. When `D` is the complete loopless
  bidirected digraph `(⊤ : Digraph V).loopless` on `n ≥ 4` vertices (or when `D \ v` is complete
  loopless on `V \ {v}`, e.g. removing the tail of the single missing arc from `K_5^\leftrightarrow`
  minus one arc), `δ⁻(D) = δ⁺(D) = n - 1` satisfies `δ⁻(D) + δ⁺(D) = 2n - 2 ≥ n ≥ 4`, yet every
  ordered pair of distinct vertices is adjacent so `diam(D) = 1` (respectively `diam(D \ v) = 1`)
  rather than `2`; see `top_loopless_fin4_minDegree_counterexample`. Replacing `diam = 2` by
  `diam ≤ 2` (with exact equality `diam = 2 ↔ ≠ (⊤ : Digraph _).loopless`) leaves the proof's
  distance-preservation identity and strict inequality `W(D) - W(D \ v) > 0` unconditionally valid.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2501_00102

/-! ### Section 1: Transmission Lower Bounds and Dense Minimum-Degree Digraphs -/

section TransmissionBounds
variable {V : Type*} [Fintype V]

/-- In a strongly connected finite digraph, every vertex `v` has out-transmission at least
`Fintype.card V - 1`. -/
theorem card_sub_one_le_outTransmission {D : Digraph V} (hsc : D.IsStronglyConnected) (v : V) :
    Fintype.card V - 1 ≤ outTransmission D v := by
  classical
  rw [outTransmission_def]
  calc
    Fintype.card V - 1 = #(Finset.univ.erase v) := by simp [Finset.card_erase_of_mem]
    _ = ∑ _u ∈ Finset.univ.erase v, 1 := by simp
    _ ≤ ∑ u ∈ Finset.univ.erase v, D.dist v u :=
      Finset.sum_le_sum fun u hu ↦ hsc.dist_pos_of_ne (Finset.ne_of_mem_erase hu).symm
    _ ≤ ∑ u : V, D.dist v u :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset v Finset.univ)

/-- In a strongly connected finite digraph, every vertex `v` has in-transmission at least
`Fintype.card V - 1`. -/
theorem card_sub_one_le_inTransmission {D : Digraph V} (hsc : D.IsStronglyConnected) (v : V) :
    Fintype.card V - 1 ≤ inTransmission D v := by
  rw [← outTransmission_reverse]
  exact card_sub_one_le_outTransmission hsc.reverse v

end TransmissionBounds

section DiamOneHelper

private lemma diam_eq_one_iff_eq_top_loopless {W : Type*} [Finite W] [Nontrivial W]
    {D : Digraph W} (hloop : D.IsLoopless) (hsc : D.IsStronglyConnected) :
    D.diam = 1 ↔ D = (⊤ : Digraph W).loopless := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne W
  have hpos : 1 ≤ D.diam :=
    Nat.succ_le_of_lt ((hsc.dist_pos_of_ne hxy).trans_le (hsc.dist_le_diam x y))
  constructor
  · intro hdiam
    ext u w
    rw [Digraph.loopless_adj]
    simp only [Digraph.top_adj, true_and]
    refine ⟨hloop.ne_of_adj, fun hne ↦ ?_⟩
    have hle : D.dist u w ≤ 1 := (hsc.dist_le_diam u w).trans hdiam.le
    have hge : 1 ≤ D.dist u w := hsc.dist_pos_of_ne hne
    exact (hsc.dist_eq_one_iff.mp (le_antisymm hle hge)).1
  · rintro rfl
    refine le_antisymm ?_ hpos
    rw [hsc.diam_le_iff]
    intro u w
    classical
    rcases eq_or_ne u w with rfl | hne
    · simp
    · exact hsc.dist_le_of_adj (by simp [Digraph.loopless_adj, hne])

end DiamOneHelper

section DenseMinDegree
variable {V : Type*} [Fintype V]

/-- **Common-midpoint lower bound**: in a loopless finite digraph `D` with
`Fintype.card V ≤ D.minInDegree + D.minOutDegree`, any two distinct vertices `u ≠ u'` with
`¬ D.Adj u u'` satisfy `2 ≤ (D.outNeighborSet u ∩ D.inNeighborSet u').ncard`. -/
theorem two_le_ncard_outNeighbor_inter_inNeighbor {D : Digraph V} (hloop : D.IsLoopless)
    (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) {u u' : V} (hne : u ≠ u')
    (hnadj : ¬ D.Adj u u') :
    2 ≤ (D.outNeighborSet u ∩ D.inNeighborSet u').ncard := by
  have hout : D.minOutDegree ≤ (D.outNeighborSet u).ncard := by
    rw [← Digraph.outDegree_def]
    exact D.minOutDegree_le u
  have hin : D.minInDegree ≤ (D.inNeighborSet u').ncard := by
    rw [← Digraph.inDegree_def]
    exact D.minInDegree_le u'
  have hsub : D.outNeighborSet u ∪ D.inNeighborSet u' ⊆ ({u, u'} : Set V)ᶜ := by
    rintro w (hw | hw)
    · rw [Digraph.mem_outNeighborSet_iff] at hw
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨(hloop.ne_of_adj hw).symm, fun hwu' ↦ hnadj (hwu' ▸ hw)⟩
    · rw [Digraph.mem_inNeighborSet_iff] at hw
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun hwu ↦ hnadj (hwu ▸ hw), hloop.ne_of_adj hw⟩
  have hunion_le : (D.outNeighborSet u ∪ D.inNeighborSet u').ncard ≤ (({u, u'} : Set V)ᶜ).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcompl : ({u, u'} : Set V).ncard + (({u, u'} : Set V)ᶜ).ncard = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl ({u, u'} : Set V)
  have hpair : ({u, u'} : Set V).ncard = 2 := Set.ncard_pair hne
  have hmod := Set.ncard_union_add_ncard_inter (D.outNeighborSet u) (D.inNeighborSet u')
    (Set.toFinite _) (Set.toFinite _)
  omega

private lemma exists_midpoint_ne {D : Digraph V} (hloop : D.IsLoopless)
    (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) {u u' : V} (hne : u ≠ u')
    (hnadj : ¬ D.Adj u u') (v : V) :
    ∃ w : V, w ≠ v ∧ D.Adj u w ∧ D.Adj w u' := by
  have h2 := two_le_ncard_outNeighbor_inter_inNeighbor hloop hdeg hne hnadj
  by_contra! hall
  have hsub : D.outNeighborSet u ∩ D.inNeighborSet u' ⊆ ({v} : Set V) := by
    rintro w ⟨hw1, hw2⟩
    rw [Set.mem_singleton_iff]
    by_contra hwv
    exact hall w hwv hw1 hw2
  have hle : (D.outNeighborSet u ∩ D.inNeighborSet u').ncard ≤ 1 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton v)
  omega

private lemma edist_le_two_of_card_le_minDegree_sum {D : Digraph V} (hloop : D.IsLoopless)
    (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) (u u' : V) :
    D.edist u u' ≤ 2 := by
  classical
  rcases eq_or_ne u u' with rfl | hne
  · simp
  · by_cases hadj : D.Adj u u'
    · exact (Digraph.edist_le_of_adj hadj).trans (by norm_num)
    · obtain ⟨w, -, huw, hwu'⟩ := exists_midpoint_ne hloop hdeg hne hadj u
      calc
        D.edist u u' ≤ D.edist u w + D.edist w u' := D.edist_triangle u w u'
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj huw) (Digraph.edist_le_of_adj hwu')
        _ = 2 := by norm_num

/-- Every loopless finite digraph `D` satisfying `Fintype.card V ≤ D.minInDegree + D.minOutDegree`
is strongly connected. -/
theorem isStronglyConnected_of_card_le_minDegree_sum {D : Digraph V} (hloop : D.IsLoopless)
    (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) :
    D.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_ediam_ne_top]
  have hle : D.ediam ≤ 2 :=
    Digraph.ediam_le_iff.mpr (edist_le_two_of_card_le_minDegree_sum hloop hdeg)
  exact ne_top_of_le_ne_top (by simp) hle

/-- Every loopless finite digraph `D` satisfying `Fintype.card V ≤ D.minInDegree + D.minOutDegree`
has diameter at most `2`. -/
theorem diam_le_two_of_card_le_minDegree_sum {D : Digraph V} (hloop : D.IsLoopless)
    (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) :
    D.diam ≤ 2 := by
  have hsc := isStronglyConnected_of_card_le_minDegree_sum hloop hdeg
  rw [hsc.diam_le_iff]
  intro u u'
  rw [← Nat.cast_le (α := ℕ∞), hsc.natCast_dist_eq_edist]
  exact edist_le_two_of_card_le_minDegree_sum hloop hdeg u u'

/-- For a loopless finite digraph `D` on `2 ≤ Fintype.card V` vertices with
`Fintype.card V ≤ D.minInDegree + D.minOutDegree`, `D.diam = 2` holds if and only if
`D ≠ (⊤ : Digraph V).loopless`. -/
theorem diam_eq_two_iff_of_card_le_minDegree_sum {D : Digraph V} (hloop : D.IsLoopless)
    (hn : 2 ≤ Fintype.card V) (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) :
    D.diam = 2 ↔ D ≠ (⊤ : Digraph V).loopless := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hsc := isStronglyConnected_of_card_le_minDegree_sum hloop hdeg
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have h1 : 1 ≤ D.diam :=
    Nat.succ_le_of_lt ((hsc.dist_pos_of_ne hxy).trans_le (hsc.dist_le_diam x y))
  have h2 : D.diam ≤ 2 := diam_le_two_of_card_le_minDegree_sum hloop hdeg
  rw [ne_eq, ← diam_eq_one_iff_eq_top_loopless hloop hsc]
  omega

private lemma edist_deleteVert_eq_of_card_le_minDegree_sum {D : Digraph V} (hloop : D.IsLoopless)
    (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) (v : V) (u u' : {x : V // x ≠ v}) :
    (deleteVert D v).edist u u' = D.edist u.1 u'.1 := by
  classical
  refine le_antisymm ?_ (edist_le_edist_deleteVert D v u u')
  rcases eq_or_ne u u' with rfl | hne
  · simp
  · have hne_val : u.1 ≠ u'.1 := Subtype.coe_ne_coe.mpr hne
    by_cases hadj : D.Adj u.1 u'.1
    · have hadj_del : (deleteVert D v).Adj u u' := (deleteVert_adj D v u u').mpr hadj
      rw [Digraph.edist_eq_one_of_adj_of_ne hadj hne_val]
      exact Digraph.edist_le_of_adj hadj_del
    · obtain ⟨w, hwv, huw, hwu'⟩ := exists_midpoint_ne hloop hdeg hne_val hadj v
      let w' : {x : V // x ≠ v} := ⟨w, hwv⟩
      have hdel_le : (deleteVert D v).edist u u' ≤ 2 := by
        calc
          (deleteVert D v).edist u u'
              ≤ (deleteVert D v).edist u w' + (deleteVert D v).edist w' u' :=
            (deleteVert D v).edist_triangle u w' u'
          _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj ((deleteVert_adj D v u w').mpr huw))
            (Digraph.edist_le_of_adj ((deleteVert_adj D v w' u').mpr hwu'))
          _ = 2 := by norm_num
      have hne0 : D.edist u.1 u'.1 ≠ 0 := Digraph.edist_eq_zero_iff.not.mpr hne_val
      have hne1 : D.edist u.1 u'.1 ≠ 1 :=
        Digraph.edist_eq_one_iff.not.mpr fun h ↦ hadj h.1
      have hge2 : (2 : ℕ∞) ≤ D.edist u.1 u'.1 := by
        have hpos : (1 : ℕ∞) ≤ D.edist u.1 u'.1 := Order.one_le_iff_ne_zero.mpr hne0
        exact Order.succ_le_of_lt (lt_of_le_of_ne hpos hne1.symm)
      exact hdel_le.trans hge2

/-- In a loopless finite digraph `D` satisfying `Fintype.card V ≤ D.minInDegree + D.minOutDegree`,
deleting any vertex `v` preserves all surviving pairwise distances. -/
theorem dist_deleteVert_eq_of_card_le_minDegree_sum {D : Digraph V} (hloop : D.IsLoopless)
    (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) (v : V) (u u' : {x : V // x ≠ v}) :
    (deleteVert D v).dist u u' = D.dist u.1 u'.1 := by
  rw [Digraph.dist_def, Digraph.dist_def,
    edist_deleteVert_eq_of_card_le_minDegree_sum hloop hdeg v u u']

/-- In a loopless finite digraph `D` satisfying `Fintype.card V ≤ D.minInDegree + D.minOutDegree`,
`deleteVert D v` is strongly connected for every `v : V`. -/
theorem isStronglyConnected_deleteVert_of_card_le_minDegree_sum {D : Digraph V}
    (hloop : D.IsLoopless) (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) (v : V) :
    (deleteVert D v).IsStronglyConnected := by
  classical
  rw [Digraph.isStronglyConnected_iff_ediam_ne_top]
  have hle : (deleteVert D v).ediam ≤ 2 := Digraph.ediam_le_iff.mpr fun u u' ↦ by
    rw [edist_deleteVert_eq_of_card_le_minDegree_sum hloop hdeg v u u']
    exact edist_le_two_of_card_le_minDegree_sum hloop hdeg u.1 u'.1
  exact ne_top_of_le_ne_top (by simp) hle

/-- In a loopless finite digraph `D` satisfying `Fintype.card V ≤ D.minInDegree + D.minOutDegree`,
`deleteVert D v` has diameter at most `2` for every `v : V`. -/
theorem diam_deleteVert_le_two_of_card_le_minDegree_sum {D : Digraph V} (hloop : D.IsLoopless)
    (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) (v : V) :
    (deleteVert D v).diam ≤ 2 := by
  classical
  have hsc := isStronglyConnected_deleteVert_of_card_le_minDegree_sum hloop hdeg v
  rw [hsc.diam_le_iff]
  intro u u'
  rw [dist_deleteVert_eq_of_card_le_minDegree_sum hloop hdeg v u u']
  have hscD := isStronglyConnected_of_card_le_minDegree_sum hloop hdeg
  exact (hscD.dist_le_diam u.1 u'.1).trans (diam_le_two_of_card_le_minDegree_sum hloop hdeg)

/-- For a loopless finite digraph `D` on `3 ≤ Fintype.card V` vertices with
`Fintype.card V ≤ D.minInDegree + D.minOutDegree`, `(deleteVert D v).diam = 2` holds if and only
if `deleteVert D v ≠ (⊤ : Digraph {x : V // x ≠ v}).loopless`. -/
theorem diam_deleteVert_eq_two_iff_of_card_le_minDegree_sum {D : Digraph V}
    (hloop : D.IsLoopless) (hn : 3 ≤ Fintype.card V)
    (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) (v : V) :
    (deleteVert D v).diam = 2 ↔ deleteVert D v ≠ (⊤ : Digraph {x : V // x ≠ v}).loopless := by
  classical
  have : Unique {x : V // x = v} := ⟨⟨⟨v, rfl⟩⟩, fun a ↦ Subtype.ext a.2⟩
  have hcard_eq : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
  have hcard_sub : 1 < Fintype.card {x : V // x ≠ v} := by
    rw [Fintype.card_subtype_compl, hcard_eq]
    omega
  have : Nontrivial {x : V // x ≠ v} := Fintype.one_lt_card_iff_nontrivial.mp hcard_sub
  have hsc := isStronglyConnected_deleteVert_of_card_le_minDegree_sum hloop hdeg v
  obtain ⟨x, y, hxy⟩ := exists_pair_ne {x : V // x ≠ v}
  have h1 : 1 ≤ (deleteVert D v).diam :=
    Nat.succ_le_of_lt ((hsc.dist_pos_of_ne hxy).trans_le (hsc.dist_le_diam x y))
  have h2 : (deleteVert D v).diam ≤ 2 :=
    diam_deleteVert_le_two_of_card_le_minDegree_sum hloop hdeg v
  rw [ne_eq, ← diam_eq_one_iff_eq_top_loopless (isLoopless_deleteVert hloop v) hsc]
  omega

/-- Quantitative vertex-deletion drop for dense digraphs: if `D` is loopless and
`Fintype.card V ≤ D.minInDegree + D.minOutDegree`, then
`2 * (Fintype.card V - 1) ≤ W(D) - W(D \ v)` for every `v : V`. -/
theorem two_mul_card_sub_one_le_totalDist_sub_deleteVert [DecidableEq V] {D : Digraph V}
    (hloop : D.IsLoopless) (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) (v : V) :
    (2 * (Fintype.card V - 1 : ℕ) : ℤ) ≤
      (totalDist D : ℤ) - (totalDist (deleteVert D v) : ℤ) := by
  have hsc := isStronglyConnected_of_card_le_minDegree_sum hloop hdeg
  have hout := card_sub_one_le_outTransmission hsc v
  have hin := card_sub_one_le_inTransmission hsc v
  rw [totalDist_sub_totalDist_deleteVert D v]
  have hdetour : ∑ u : {x : V // x ≠ v}, ∑ w : {x : V // x ≠ v},
      (((deleteVert D v).dist u w : ℤ) - (D.dist u.1 w.1 : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    rw [dist_deleteVert_eq_of_card_le_minDegree_sum hloop hdeg v u w, sub_self]
  rw [hdetour, sub_zero]
  omega

/-- **Dense minimum-degree total-distance drop**: if `D` is a loopless finite digraph on
`4 ≤ Fintype.card V` vertices with `Fintype.card V ≤ D.minInDegree + D.minOutDegree`, then
`totalDist (deleteVert D v) < totalDist D` (equivalently `0 < W(D) - W(D \ v)`) for every `v : V`.
-/
theorem totalDist_deleteVert_lt_of_card_le_minDegree_sum [DecidableEq V] {D : Digraph V}
    (hloop : D.IsLoopless) (hn : 4 ≤ Fintype.card V)
    (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) (v : V) :
    totalDist (deleteVert D v) < totalDist D := by
  have hle := two_mul_card_sub_one_le_totalDist_sub_deleteVert hloop hdeg v
  omega

/-- No loopless finite digraph on `4 ≤ Fintype.card V` vertices satisfying
`Fintype.card V ≤ D.minInDegree + D.minOutDegree` is a negative-Šoltés' digraph. -/
theorem not_isNegativeSoltesDigraph_of_card_le_minDegree_sum [DecidableEq V] {D : Digraph V}
    (hloop : D.IsLoopless) (hn : 4 ≤ Fintype.card V)
    (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) :
    ¬ IsNegativeSoltesDigraph D := by
  rintro ⟨z, hz, hD⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v : V := Classical.arbitrary V
  have hlt := totalDist_deleteVert_lt_of_card_le_minDegree_sum hloop hn hdeg v
  have heq := hD.totalDist_sub_totalDist_deleteVert v
  omega

/-- No loopless finite digraph on `4 ≤ Fintype.card V` vertices satisfying
`Fintype.card V ≤ D.minInDegree + D.minOutDegree` is a Šoltés' digraph. -/
theorem not_isSoltesDigraph_of_card_le_minDegree_sum [DecidableEq V] {D : Digraph V}
    (hloop : D.IsLoopless) (hn : 4 ≤ Fintype.card V)
    (hdeg : Fintype.card V ≤ D.minInDegree + D.minOutDegree) :
    ¬ IsSoltesDigraph D :=
  fun h ↦ not_isNegativeSoltesDigraph_of_card_le_minDegree_sum hloop hn hdeg
    h.isNegativeSoltesDigraph

/-- **Complete-digraph boundary witness on `Fin 4`**: `D = (⊤ : Digraph (Fin 4)).loopless` is
loopless, strongly connected, satisfies `4 ≤ Fintype.card (Fin 4)` and
`Fintype.card (Fin 4) ≤ D.minInDegree + D.minOutDegree`, and has
`(deleteVert D v).IsStronglyConnected` and `totalDist (deleteVert D v) < totalDist D` for every
`v : Fin 4`, yet `D.diam = 1` (`D.diam ≠ 2`) and `(deleteVert D 0).diam = 1`
(`(deleteVert D 0).diam ≠ 2`). -/
theorem top_loopless_fin4_minDegree_counterexample :
    let D : Digraph (Fin 4) := (⊤ : Digraph (Fin 4)).loopless
    D.IsLoopless ∧
      4 ≤ Fintype.card (Fin 4) ∧
      Fintype.card (Fin 4) ≤ D.minInDegree + D.minOutDegree ∧
      D.IsStronglyConnected ∧
      (∀ v : Fin 4, (deleteVert D v).IsStronglyConnected) ∧
      (∀ v : Fin 4, totalDist (deleteVert D v) < totalDist D) ∧
      D.diam = 1 ∧ D.diam ≠ 2 ∧
      (deleteVert D 0).diam = 1 ∧ (deleteVert D 0).diam ≠ 2 := by
  intro D
  have hcard_sub : 1 < Fintype.card {x : Fin 4 // x ≠ 0} := by decide
  have : Nontrivial {x : Fin 4 // x ≠ 0} := Fintype.one_lt_card_iff_nontrivial.mp hcard_sub
  have hloop : D.IsLoopless := Digraph.isLoopless_loopless ⊤
  have hout : ∀ v : Fin 4, 3 ≤ D.outDegree v := by
    classical
    intro v
    rw [Digraph.outDegree_eq_card_filter]
    have hcard : #{w : Fin 4 | D.Adj v w} = #(Finset.univ.erase v) := by
      congr 1; ext w
      simp [D, Digraph.loopless_adj, eq_comm]
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hin : ∀ v : Fin 4, 3 ≤ D.inDegree v := by
    classical
    intro v
    rw [Digraph.inDegree_eq_card_filter]
    have hcard : #{u : Fin 4 | D.Adj u v} = #(Finset.univ.erase v) := by
      congr 1; ext u
      simp [D, Digraph.loopless_adj]
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hminOut : 3 ≤ D.minOutDegree := Digraph.le_minOutDegree_iff.mpr hout
  have hminIn : 3 ≤ D.minInDegree := Digraph.le_minInDegree_iff.mpr hin
  have hdeg : Fintype.card (Fin 4) ≤ D.minInDegree + D.minOutDegree := by
    have h4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    omega
  have hsc := isStronglyConnected_of_card_le_minDegree_sum hloop hdeg
  have hsc_del := isStronglyConnected_deleteVert_of_card_le_minDegree_sum hloop hdeg
  have hdiamD : D.diam = 1 :=
    (diam_eq_one_iff_eq_top_loopless hloop hsc).mpr rfl
  have hdel_eq : deleteVert D 0 = (⊤ : Digraph {x : Fin 4 // x ≠ 0}).loopless := by
    ext u w
    simp [D, deleteVert_adj, Digraph.loopless_adj, Subtype.ext_iff]
  have hdiam_del : (deleteVert D 0).diam = 1 :=
    (diam_eq_one_iff_eq_top_loopless (isLoopless_deleteVert hloop 0) (hsc_del 0)).mpr hdel_eq
  exact ⟨hloop, by simp, hdeg, hsc, hsc_del,
    totalDist_deleteVert_lt_of_card_le_minDegree_sum hloop (by simp) hdeg,
    hdiamD, by omega, hdiam_del, by omega⟩

end DenseMinDegree

/-! ### Section 2: Diameter-Two Obstruction to Negative-Šoltés' Digraphs -/

section DiameterTwoObstruction

section LooplessMetricHelpers
variable {W : Type*}

private lemma exists_loopless_arrowWalk {D : Digraph W} {u w : W}
    (p : TauCeti.ArrowWalk D.AdjHom u w) :
    ∃ p' : TauCeti.ArrowWalk D.loopless.AdjHom u w, p'.length ≤ p.length := by
  induction p with
  | nil => exact ⟨TauCeti.ArrowWalk.nil u, le_rfl⟩
  | @cons x y q e ih =>
    obtain ⟨q', hq'⟩ := ih
    classical
    rcases eq_or_ne x y with rfl | hne
    · refine ⟨q', ?_⟩
      change TauCeti.ArrowWalk.length q' ≤ TauCeti.ArrowWalk.length q + 1
      omega
    · refine ⟨q'.cons ⟨(Digraph.loopless_adj D x y).mpr ⟨e.down, hne⟩⟩, ?_⟩
      change TauCeti.ArrowWalk.length q' + 1 ≤ TauCeti.ArrowWalk.length q + 1
      omega

private lemma edist_loopless_eq (D : Digraph W) (u w : W) :
    D.loopless.edist u w = D.edist u w := by
  refine le_antisymm ?_ (Digraph.edist_anti D.loopless_le u w)
  rw [Digraph.edist_def]
  refine le_iInf fun p ↦ ?_
  obtain ⟨p', hp'⟩ := exists_loopless_arrowWalk p
  exact (Digraph.edist_le_length p').trans (Nat.cast_le.mpr hp')

private lemma dist_loopless_eq (D : Digraph W) (u w : W) :
    D.loopless.dist u w = D.dist u w := by
  rw [Digraph.dist_def, Digraph.dist_def, edist_loopless_eq]

private lemma diam_loopless_eq (D : Digraph W) :
    D.loopless.diam = D.diam := by
  rw [Digraph.diam_def, Digraph.diam_def, Digraph.ediam_eq_iSup_prod, Digraph.ediam_eq_iSup_prod]
  congr 1
  exact iSup_congr fun p ↦ edist_loopless_eq D p.1 p.2

private lemma isStronglyConnected_loopless_iff {D : Digraph W} :
    D.loopless.IsStronglyConnected ↔ D.IsStronglyConnected := by
  simp only [Digraph.isStronglyConnected_iff_forall_reflTransGen,
    ← Digraph.edist_ne_top_iff_reflTransGen, edist_loopless_eq]

private lemma deleteVert_loopless_eq (D : Digraph W) (v : W) :
    deleteVert D.loopless v = (deleteVert D v).loopless := by
  ext a b
  simp [deleteVert_adj, Digraph.loopless_adj, Subtype.ext_iff]

private lemma totalDist_loopless_eq [Fintype W] (D : Digraph W) :
    totalDist D.loopless = totalDist D := by
  simp only [totalDist_def, dist_loopless_eq]

private lemma exists_midpoint_of_dist_eq_two {D : Digraph W} (hsc : D.IsStronglyConnected)
    {u u' : W} (hd : D.dist u u' = 2) :
    ∃ x : W, D.Adj u x ∧ D.Adj x u' := by
  obtain ⟨p, -, hp⟩ := hsc.exists_isPath_length_eq_dist u u'
  rw [hd] at hp
  cases p with
  | nil => simp at hp
  | @cons x _ q e₂ =>
    cases q with
    | nil =>
      change 0 + 1 = 2 at hp
      omega
    | @cons y _ r e₁ =>
      have hr : TauCeti.ArrowWalk.length r = 0 := by
        change TauCeti.ArrowWalk.length r + 1 + 1 = 2 at hp
        omega
      have huy : u = y := @Quiver.Path.eq_of_length_zero W ⟨D.AdjHom⟩ u y r hr
      exact ⟨x, huy ▸ e₁.down, e₂.down⟩

end LooplessMetricHelpers

section LooplessDiamTwoFintype
variable {V : Type*} [Fintype V]

private lemma two_le_outDegree_of_forall_deleteVert_stronglyConnected {D : Digraph V}
    (hloop : D.IsLoopless) (hsc : D.IsStronglyConnected) (hn : 3 ≤ Fintype.card V)
    (hsc_del : ∀ v : V, (deleteVert D v).IsStronglyConnected) (u : V) :
    2 ≤ D.outDegree u := by
  classical
  have h1 : 1 < Fintype.card V := by omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨y, hyu⟩ := exists_ne u
  have hout_pos : 0 < D.outDegree u := by
    rw [Digraph.outDegree_pos_iff]
    rcases Relation.ReflTransGen.cases_head (hsc u y) with rfl | ⟨v, huv, _⟩
    · exact (hyu rfl).elim
    · exact ⟨v, huv⟩
  obtain ⟨v, huv⟩ := Digraph.outDegree_pos_iff.mp hout_pos
  have hvu : v ≠ u := (hloop.ne_of_adj huv).symm
  have hcard_rest : 0 < #(Finset.univ \ {u, v}) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair hvu.symm]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_rest
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or,
    true_and] at hz
  obtain ⟨hzu, hzv⟩ := hz
  have hreach := (hsc_del v) ⟨u, hvu.symm⟩ ⟨z, hzv⟩
  rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨w, huw, _⟩
  · exact (hzu (Subtype.ext_iff.mp heq).symm).elim
  · have hadj_uw : D.Adj u w.1 := (deleteVert_adj D v ⟨u, hvu.symm⟩ w).mp huw
    rw [Digraph.outDegree_def]
    have hsub : ({v, w.1} : Set V) ⊆ D.outNeighborSet u := by
      rintro x (rfl | rfl)
      · exact huv
      · exact hadj_uw
    exact (Set.ncard_pair w.2.symm).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))

private lemma two_mul_card_le_arcCount_of_forall_deleteVert_stronglyConnected {D : Digraph V}
    (hloop : D.IsLoopless) (hsc : D.IsStronglyConnected) (hn : 3 ≤ Fintype.card V)
    (hsc_del : ∀ v : V, (deleteVert D v).IsStronglyConnected) :
    2 * Fintype.card V ≤ D.arcCount := by
  rw [← Digraph.sum_outDegree_eq_arcCount]
  calc
    2 * Fintype.card V = ∑ _u : V, 2 := by simp [mul_comm]
    _ ≤ ∑ u : V, D.outDegree u := Finset.sum_le_sum fun u _ ↦
      two_le_outDegree_of_forall_deleteVert_stronglyConnected hloop hsc hn hsc_del u

/-- Set of ordered pairs `(u, u')` avoiding `v` whose distance strictly increases in `D \ v`. -/
private noncomputable def detourPairs (D : Digraph V) (v : V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p : V × V ↦
    ∃ (hu : p.1 ≠ v) (hu' : p.2 ≠ v),
      D.dist p.1 p.2 < (deleteVert D v).dist ⟨p.1, hu⟩ ⟨p.2, hu'⟩

private lemma mem_detourPairs_iff {D : Digraph V} {v : V} {p : V × V} :
    p ∈ detourPairs D v ↔
      ∃ (hu : p.1 ≠ v) (hu' : p.2 ≠ v),
        D.dist p.1 p.2 < (deleteVert D v).dist ⟨p.1, hu⟩ ⟨p.2, hu'⟩ := by
  classical
  simp [detourPairs]

private lemma detourPairs_props {D : Digraph V} (hsc : D.IsStronglyConnected) (hdiam : D.diam ≤ 2)
    {v : V} {p : V × V} (hp : p ∈ detourPairs D v) :
    p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2 ∧ D.dist p.1 p.2 = 2 ∧
      (∀ x : V, D.Adj p.1 x → D.Adj x p.2 → x = v) := by
  obtain ⟨hu, hu', hlt⟩ := mem_detourPairs_iff.mp hp
  have hne : p.1 ≠ p.2 := by
    rcases p with ⟨a, b⟩
    dsimp only at hu hu' hlt ⊢
    rintro rfl
    simp at hlt
  have hnadj : ¬ D.Adj p.1 p.2 := by
    intro hadj
    have hadj_del : (deleteVert D v).Adj ⟨p.1, hu⟩ ⟨p.2, hu'⟩ :=
      (deleteVert_adj D v ⟨p.1, hu⟩ ⟨p.2, hu'⟩).mpr hadj
    have hle1 : (deleteVert D v).dist ⟨p.1, hu⟩ ⟨p.2, hu'⟩ ≤ 1 := by
      rw [Digraph.dist_def]
      exact ENat.toNat_le_of_le_natCast (Digraph.edist_le_of_adj hadj_del)
    have hge1 : 1 ≤ D.dist p.1 p.2 := hsc.dist_pos_of_ne hne
    omega
  have hd2 : D.dist p.1 p.2 = 2 := by
    have hle2 : D.dist p.1 p.2 ≤ 2 := (hsc.dist_le_diam p.1 p.2).trans hdiam
    have hge1 : 1 ≤ D.dist p.1 p.2 := hsc.dist_pos_of_ne hne
    have hne1 : D.dist p.1 p.2 ≠ 1 :=
      hsc.dist_eq_one_iff.not.mpr fun h ↦ hnadj h.1
    omega
  refine ⟨hne, hnadj, hd2, fun x h1x hx2 ↦ ?_⟩
  by_contra hxv
  let x' : {y : V // y ≠ v} := ⟨x, hxv⟩
  have he1 : (deleteVert D v).edist ⟨p.1, hu⟩ x' ≤ 1 :=
    Digraph.edist_le_of_adj ((deleteVert_adj D v ⟨p.1, hu⟩ x').mpr h1x)
  have he2 : (deleteVert D v).edist x' ⟨p.2, hu'⟩ ≤ 1 :=
    Digraph.edist_le_of_adj ((deleteVert_adj D v x' ⟨p.2, hu'⟩).mpr hx2)
  have hed_le : (deleteVert D v).edist ⟨p.1, hu⟩ ⟨p.2, hu'⟩ ≤ (2 : ℕ) := by
    calc
      (deleteVert D v).edist ⟨p.1, hu⟩ ⟨p.2, hu'⟩
          ≤ (deleteVert D v).edist ⟨p.1, hu⟩ x' + (deleteVert D v).edist x' ⟨p.2, hu'⟩ :=
        (deleteVert D v).edist_triangle ⟨p.1, hu⟩ x' ⟨p.2, hu'⟩
      _ ≤ 1 + 1 := add_le_add he1 he2
      _ = (2 : ℕ) := by norm_num
  have hdist_le : (deleteVert D v).dist ⟨p.1, hu⟩ ⟨p.2, hu'⟩ ≤ 2 := by
    rw [Digraph.dist_def]
    exact ENat.toNat_le_of_le_natCast hed_le
  omega

private lemma pairwise_disjoint_detourPairs {D : Digraph V} (hsc : D.IsStronglyConnected)
    (hdiam : D.diam ≤ 2) :
    (Set.univ : Set V).PairwiseDisjoint (detourPairs D) := by
  intro v₁ _ v₂ _ hvne
  refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hvne ?_
  obtain ⟨_, _, hd2, huniq1⟩ := detourPairs_props hsc hdiam hp1
  obtain ⟨_, _, _, huniq2⟩ := detourPairs_props hsc hdiam hp2
  obtain ⟨x, h1x, hx2⟩ := exists_midpoint_of_dist_eq_two hsc hd2
  exact (huniq1 x h1x hx2).symm.trans (huniq2 x h1x hx2)

private lemma exists_card_detourPairs_le {D : Digraph V} (hloop : D.IsLoopless)
    (hsc : D.IsStronglyConnected) (hn : 3 ≤ Fintype.card V) (hdiam : D.diam ≤ 2)
    (hsc_del : ∀ v : V, (deleteVert D v).IsStronglyConnected) :
    ∃ v : V, #(detourPairs D v) ≤ Fintype.card V - 3 := by
  classical
  let nonArcs : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2
  let arcs : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2
  have harcs_card : #arcs = D.arcCount := (Digraph.arcCount_eq_card_filter D).symm
  have hdisj_an : Disjoint arcs nonArcs :=
    Finset.disjoint_filter.mpr fun _ _ ha hna ↦ hna.2 ha
  have hunion_eq : arcs ∪ nonArcs = (Finset.univ : Finset V).offDiag := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, arcs, nonArcs]
    refine ⟨fun h ↦ h.elim (fun ha ↦ hloop.ne_of_adj ha) And.left, fun hne ↦ ?_⟩
    by_cases ha : D.Adj p.1 p.2
    · exact .inl ha
    · exact .inr ⟨hne, ha⟩
  have hoff : #(Finset.univ : Finset V).offDiag =
      Fintype.card V * Fintype.card V - Fintype.card V := by
    rw [Finset.offDiag_card, Finset.card_univ]
  have harc_ge := two_mul_card_le_arcCount_of_forall_deleteVert_stronglyConnected
    hloop hsc hn hsc_del
  have hnonArcs_le : #nonArcs ≤ Fintype.card V * (Fintype.card V - 3) := by
    have hsum : #arcs + #nonArcs = #(Finset.univ : Finset V).offDiag := by
      rw [← Finset.card_union_of_disjoint hdisj_an, hunion_eq]
    rw [harcs_card, hoff] at hsum
    have hmul : Fintype.card V * (Fintype.card V - 3) =
        Fintype.card V * Fintype.card V - 3 * Fintype.card V := by
      rw [Nat.mul_sub_left_distrib, mul_comm 3]
    omega
  have hbi_sub : Finset.univ.biUnion (detourPairs D) ⊆ nonArcs := by
    intro p hp
    obtain ⟨v, -, hpv⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hne, hnadj, -, -⟩ := detourPairs_props hsc hdiam hpv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne, hnadj⟩
  have hdisj_dp : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint (detourPairs D) := by
    rw [Finset.coe_univ]
    exact pairwise_disjoint_detourPairs hsc hdiam
  have hsum_dp : ∑ v : V, #(detourPairs D v) ≤ Fintype.card V * (Fintype.card V - 3) := by
    rw [← Finset.card_biUnion hdisj_dp]
    exact (Finset.card_le_card hbi_sub).trans hnonArcs_le
  by_contra! hall
  have hsum_gt : Fintype.card V * (Fintype.card V - 2) ≤ ∑ v : V, #(detourPairs D v) := by
    calc
      Fintype.card V * (Fintype.card V - 2) = ∑ _v : V, (Fintype.card V - 2) := by simp
      _ ≤ ∑ v : V, #(detourPairs D v) := Finset.sum_le_sum fun v _ ↦ by
        have hv := hall v
        omega
  have hlt_mul : Fintype.card V * (Fintype.card V - 3) <
      Fintype.card V * (Fintype.card V - 2) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

private lemma dist_deleteVert_le_four_of_mem_detourPairs {D : Digraph V}
    (hsc : D.IsStronglyConnected) (hdiam : D.diam ≤ 2) {v : V}
    (hsc_del : (deleteVert D v).IsStronglyConnected)
    (hcard : #(detourPairs D v) ≤ Fintype.card V - 3)
    {u u' : {x : V // x ≠ v}} (hmem : (u.1, u'.1) ∈ detourPairs D v) :
    (deleteVert D v).dist u u' ≤ 4 := by
  classical
  obtain ⟨hne, -, -, -⟩ := detourPairs_props hsc hdiam hmem
  let W : Finset V := Finset.univ \ ({v, u.1, u'.1} : Finset V)
  have h3card : #({v, u.1, u'.1} : Finset V) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
    simp [u.2.symm, u'.2.symm]
  have hWcard : #W = Fintype.card V - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h3card]
  let B' : Finset (V × V) := (detourPairs D v).erase (u.1, u'.1)
  have hB'card : #B' < #W := by
    rw [Finset.card_erase_of_mem hmem, hWcard]
    have hpos : 1 ≤ #(detourPairs D v) := Finset.card_pos.mpr ⟨(u.1, u'.1), hmem⟩
    omega
  let pairSet (w : V) : Finset (V × V) := {(u.1, w), (w, u'.1)}
  have hdisj_ps : (W : Set V).PairwiseDisjoint pairSet := by
    intro w₁ hw₁ w₂ hw₂ hwne
    have hw₁' : w₁ ≠ v ∧ w₁ ≠ u.1 ∧ w₁ ≠ u'.1 := by
      simpa [W, Finset.mem_sdiff] using hw₁
    have hw₂' : w₂ ≠ v ∧ w₂ ≠ u.1 ∧ w₂ ≠ u'.1 := by
      simpa [W, Finset.mem_sdiff] using hw₂
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with heq | heq
    · exact hwne (Prod.mk.inj heq).2
    · exact hw₂'.2.1 (Prod.mk.inj heq).1.symm
    · exact hw₁'.2.1 (Prod.mk.inj heq).1
    · exact hwne (Prod.mk.inj heq).1
  have hexists_bypass : ∃ w ∈ W, (u.1, w) ∉ detourPairs D v ∧ (w, u'.1) ∉ detourPairs D v := by
    by_contra! hbad
    let hit (w : V) : Finset (V × V) := pairSet w ∩ B'
    have hdisj_hit : (W : Set V).PairwiseDisjoint hit :=
      fun w₁ hw₁ w₂ hw₂ hwne ↦
        (hdisj_ps hw₁ hw₂ hwne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hhit_pos : ∀ w ∈ W, 1 ≤ #(hit w) := by
      intro w hw
      have hw' : w ≠ v ∧ w ≠ u.1 ∧ w ≠ u'.1 := by simpa [W, Finset.mem_sdiff] using hw
      by_cases h1 : (u.1, w) ∈ detourPairs D v
      · refine Finset.card_pos.mpr ⟨(u.1, w), Finset.mem_inter.mpr ⟨by simp [pairSet], ?_⟩⟩
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hw'.2.2 (Prod.mk.inj heq).2, h1⟩
      · have h2 := hbad w hw h1
        refine Finset.card_pos.mpr ⟨(w, u'.1), Finset.mem_inter.mpr ⟨by simp [pairSet], ?_⟩⟩
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hw'.2.1 (Prod.mk.inj heq).1, h2⟩
    have hbi_sub : W.biUnion hit ⊆ B' :=
      Finset.biUnion_subset.mpr fun w _ ↦ Finset.inter_subset_right
    have hle_B' : #W ≤ #B' := by
      calc
        #W = ∑ _w ∈ W, 1 := by simp
        _ ≤ ∑ w ∈ W, #(hit w) := Finset.sum_le_sum hhit_pos
        _ = #(W.biUnion hit) := (Finset.card_biUnion hdisj_hit).symm
        _ ≤ #B' := Finset.card_le_card hbi_sub
    omega
  obtain ⟨w, hwW, hnot1, hnot2⟩ := hexists_bypass
  have hwv : w ≠ v := by
    have hw' : w ≠ v ∧ w ≠ u.1 ∧ w ≠ u'.1 := by simpa [W, Finset.mem_sdiff] using hwW
    exact hw'.1
  let w' : {x : V // x ≠ v} := ⟨w, hwv⟩
  have hd1 : (deleteVert D v).dist u w' ≤ 2 := by
    have hleD : (deleteVert D v).dist u w' ≤ D.dist u.1 w := by
      by_contra! hgt
      exact hnot1 (mem_detourPairs_iff.mpr ⟨u.2, hwv, hgt⟩)
    exact hleD.trans ((hsc.dist_le_diam u.1 w).trans hdiam)
  have hd2 : (deleteVert D v).dist w' u' ≤ 2 := by
    have hleD : (deleteVert D v).dist w' u' ≤ D.dist w u'.1 := by
      by_contra! hgt
      exact hnot2 (mem_detourPairs_iff.mpr ⟨hwv, u'.2, hgt⟩)
    exact hleD.trans ((hsc.dist_le_diam w u'.1).trans hdiam)
  calc
    (deleteVert D v).dist u u'
        ≤ (deleteVert D v).dist u w' + (deleteVert D v).dist w' u' := hsc_del.dist_triangle u w' u'
    _ ≤ 2 + 2 := add_le_add hd1 hd2
    _ = 4 := rfl

private theorem exists_not_isStronglyConnected_or_lt_of_isLoopless [DecidableEq V] {D : Digraph V}
    (hloop : D.IsLoopless) (hsc : D.IsStronglyConnected) (hn : 1 < Fintype.card V)
    (hdiam : D.diam ≤ 2) :
    ∃ v : V, ¬ (deleteVert D v).IsStronglyConnected ∨ totalDist (deleteVert D v) < totalDist D := by
  by_cases hdisc : ∃ v : V, ¬ (deleteVert D v).IsStronglyConnected
  · obtain ⟨v, hv⟩ := hdisc
    exact ⟨v, .inl hv⟩
  push Not at hdisc
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hcard2 | hn3
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v : V := Classical.arbitrary V
    refine ⟨v, .inr ?_⟩
    have : Unique {x : V // x = v} := ⟨⟨⟨v, rfl⟩⟩, fun a ↦ Subtype.ext a.2⟩
    have hcard_eq : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
    have hsub_card : Fintype.card {x : V // x ≠ v} ≤ 1 := by
      rw [Fintype.card_subtype_compl, hcard_eq]
      omega
    have : Subsingleton {x : V // x ≠ v} := Fintype.card_le_one_iff_subsingleton.mp hsub_card
    have hdel0 : totalDist (deleteVert D v) = 0 := by
      rw [totalDist_def]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [Subsingleton.elim p.1 p.2, Digraph.dist_self]
    have htot_pos : 0 < totalDist D := by
      rw [totalDist_eq_sum_outTransmission]
      have hv_pos : 0 < outTransmission D v := by
        have := card_sub_one_le_outTransmission hsc v
        omega
      exact lt_of_lt_of_le hv_pos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ v))
    omega
  · obtain ⟨v, hcard_dp⟩ := exists_card_detourPairs_le hloop hsc hn3 hdiam hdisc
    refine ⟨v, .inr ?_⟩
    have hsc_del := hdisc v
    let subToProd : {x : V // x ≠ v} × {x : V // x ≠ v} ↪ V × V :=
      ⟨fun p ↦ (p.1.1, p.2.1),
        fun p₁ p₂ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)⟩
    let f : {x : V // x ≠ v} × {x : V // x ≠ v} → ℤ :=
      fun p ↦ ((deleteVert D v).dist p.1 p.2 : ℤ) - (D.dist p.1.1 p.2.1 : ℤ)
    have hdetour_le : ∑ u : {x : V // x ≠ v}, ∑ w : {x : V // x ≠ v},
        (((deleteVert D v).dist u w : ℤ) - (D.dist u.1 w.1 : ℤ)) ≤
          2 * (#(detourPairs D v) : ℤ) := by
      change (∑ u : {x : V // x ≠ v}, ∑ w : {x : V // x ≠ v}, f (u, w)) ≤
        2 * (#(detourPairs D v) : ℤ)
      rw [← Fintype.sum_prod_type]
      let S_bad : Finset ({x : V // x ≠ v} × {x : V // x ≠ v}) :=
        Finset.univ.filter fun p ↦ (p.1.1, p.2.1) ∈ detourPairs D v
      have hf_zero : ∀ p ∈ Finset.univ, p ∉ S_bad → f p = 0 := by
        intro p _ hpnot
        have hnot : (p.1.1, p.2.1) ∉ detourPairs D v := by simpa [S_bad] using hpnot
        have hge : D.dist p.1.1 p.2.1 ≤ (deleteVert D v).dist p.1 p.2 :=
          dist_le_dist_deleteVert hsc_del p.1 p.2
        have hle : (deleteVert D v).dist p.1 p.2 ≤ D.dist p.1.1 p.2.1 := by
          by_contra! hgt
          exact hnot (mem_detourPairs_iff.mpr ⟨p.1.2, p.2.2, hgt⟩)
        have heq : (deleteVert D v).dist p.1 p.2 = D.dist p.1.1 p.2.1 := le_antisymm hle hge
        simp [f, heq]
      have hsum_eq : ∑ p, f p = ∑ p ∈ S_bad, f p :=
        (Finset.sum_subset (Finset.subset_univ S_bad) hf_zero).symm
      have hf_le2 : ∀ p ∈ S_bad, f p ≤ 2 := by
        intro p hp
        have hmem : (p.1.1, p.2.1) ∈ detourPairs D v := (Finset.mem_filter.mp hp).2
        have hd4 := dist_deleteVert_le_four_of_mem_detourPairs hsc hdiam hsc_del hcard_dp hmem
        have hd2 : D.dist p.1.1 p.2.1 = 2 := (detourPairs_props hsc hdiam hmem).2.2.1
        simp only [f]
        omega
      have hcard_S : #S_bad ≤ #(detourPairs D v) := by
        rw [← Finset.card_map subToProd]
        refine Finset.card_le_card fun q hq ↦ ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
        exact (Finset.mem_filter.mp hp).2
      calc
        ∑ p, f p = ∑ p ∈ S_bad, f p := hsum_eq
        _ ≤ ∑ _p ∈ S_bad, (2 : ℤ) := Finset.sum_le_sum hf_le2
        _ = 2 * (#S_bad : ℤ) := by simp [mul_comm]
        _ ≤ 2 * (#(detourPairs D v) : ℤ) := by
          have : (#S_bad : ℤ) ≤ (#(detourPairs D v) : ℤ) := Nat.cast_le.mpr hcard_S
          linarith
    have hout := card_sub_one_le_outTransmission hsc v
    have hin := card_sub_one_le_inTransmission hsc v
    have hdiff := totalDist_sub_totalDist_deleteVert D v
    omega

end LooplessDiamTwoFintype

/-- **Diameter-two obstruction to negative-Šoltés' digraphs**: in every strongly connected finite
digraph `D` on `1 < Fintype.card V` vertices with `D.diam ≤ 2`, there exists a vertex `v` such that
either `deleteVert D v` is not strongly connected or `totalDist (deleteVert D v) < totalDist D`. -/
theorem exists_not_isStronglyConnected_or_totalDist_deleteVert_lt {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hsc : D.IsStronglyConnected) (hn : 1 < Fintype.card V)
    (hdiam : D.diam ≤ 2) :
    ∃ v : V, ¬ (deleteVert D v).IsStronglyConnected ∨ totalDist (deleteVert D v) < totalDist D := by
  have hsc' : D.loopless.IsStronglyConnected := isStronglyConnected_loopless_iff.mpr hsc
  have hdiam' : D.loopless.diam ≤ 2 := (diam_loopless_eq D).trans_le hdiam
  obtain ⟨v, hv⟩ := exists_not_isStronglyConnected_or_lt_of_isLoopless
    (Digraph.isLoopless_loopless D) hsc' hn hdiam'
  refine ⟨v, hv.imp ?_ ?_⟩
  · rw [deleteVert_loopless_eq, isStronglyConnected_loopless_iff]
    exact id
  · rw [deleteVert_loopless_eq, totalDist_loopless_eq, totalDist_loopless_eq]
    exact id

/-- Every negative-Šoltés' digraph on `1 < Fintype.card V` vertices has diameter at least `3`. -/
theorem three_le_diam_of_isNegativeSoltesDigraph {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hn : 1 < Fintype.card V) (h : IsNegativeSoltesDigraph D) :
    3 ≤ D.diam := by
  obtain ⟨z, hz, hD⟩ := h
  by_contra! hlt
  have hdiam : D.diam ≤ 2 := by omega
  obtain ⟨v, hdisc | hlt_tot⟩ :=
    exists_not_isStronglyConnected_or_totalDist_deleteVert_lt hD.isStronglyConnected hn hdiam
  · exact hdisc (hD.isStronglyConnected_deleteVert v)
  · have heq := hD.totalDist_sub_totalDist_deleteVert v
    omega

/-- Every Šoltés' digraph on `1 < Fintype.card V` vertices has diameter at least `3`. -/
theorem three_le_diam_of_isSoltesDigraph {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hn : 1 < Fintype.card V) (h : IsSoltesDigraph D) :
    3 ≤ D.diam :=
  three_le_diam_of_isNegativeSoltesDigraph hn h.isNegativeSoltesDigraph

end DiameterTwoObstruction

/-! ### Section 3: Sparse Circulant Digraphs with Negative Vertex-Deletion Difference -/

section SparseCirculant

private lemma sup_id_mem_of_nonempty {S : Finset ℕ} (hSne : S.Nonempty) : S.sup id ∈ S := by
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image S id hSne
  have hle : S.sup id ≤ k₀ := Finset.sup_le fun k hk ↦ hmax k hk
  have hge : k₀ ≤ S.sup id := Finset.le_sup (f := id) hk₀
  rwa [le_antisymm hle hge]

private lemma sq_bound_of_sup_le_sqrt_div_nine {n : ℕ} {S : Finset ℕ}
    (hmax : ((S.sup id : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) / 9) :
    81 * (S.sup id) ^ 2 ≤ n := by
  set m : ℕ := S.sup id
  have h9 : 9 * (m : ℝ) ≤ Real.sqrt (n : ℝ) := by linarith
  have hnn : (0 : ℝ) ≤ 9 * (m : ℝ) := by positivity
  have hsq : (9 * (m : ℝ)) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hnn h9 2
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
  have hcast : ((81 * m ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_le.mp hcast

private lemma dist_add_mul_natCast_le {n : ℕ} [NeZero n] {S : Finset ℕ} {k : ℕ} (hk : k ∈ S)
    (u : ZMod n) (t : ℕ) :
    (circulantDigraph n S).dist u (u + ((t * k : ℕ) : ZMod n)) ≤ t := by
  have hsc := isStronglyConnected_circulantDigraph n S
  induction t with
  | zero => simp
  | succ t ih =>
    have hadj : (circulantDigraph n S).Adj
        (u + ((t * k : ℕ) : ZMod n)) (u + (((t + 1) * k : ℕ) : ZMod n)) := by
      rw [circulantDigraph_adj]
      refine .inr ⟨k, hk, ?_⟩
      push_cast
      ring
    calc
      (circulantDigraph n S).dist u (u + (((t + 1) * k : ℕ) : ZMod n))
          ≤ (circulantDigraph n S).dist u (u + ((t * k : ℕ) : ZMod n)) +
              (circulantDigraph n S).dist (u + ((t * k : ℕ) : ZMod n))
                (u + (((t + 1) * k : ℕ) : ZMod n)) :=
        hsc.dist_triangle _ _ _
      _ ≤ t + 1 := add_le_add ih (hsc.dist_le_of_adj hadj)

private lemma dist_sub_natCast_le {n : ℕ} [NeZero n] (S : Finset ℕ) (u : ZMod n) (r : ℕ) :
    (circulantDigraph n S).dist u (u - (r : ZMod n)) ≤ r := by
  have hsc := isStronglyConnected_circulantDigraph n S
  induction r with
  | zero => simp
  | succ r ih =>
    have hadj : (circulantDigraph n S).Adj
        (u - (r : ZMod n)) (u - ((r + 1 : ℕ) : ZMod n)) := by
      rw [circulantDigraph_adj]
      left
      push_cast
      ring
    calc
      (circulantDigraph n S).dist u (u - ((r + 1 : ℕ) : ZMod n))
          ≤ (circulantDigraph n S).dist u (u - (r : ZMod n)) +
              (circulantDigraph n S).dist (u - (r : ZMod n)) (u - ((r + 1 : ℕ) : ZMod n)) :=
        hsc.dist_triangle _ _ _
      _ ≤ r + 1 := add_le_add ih (hsc.dist_le_of_adj hadj)

private lemma dist_zero_le_div_add_sup {n : ℕ} [NeZero n] {S : Finset ℕ} (hSne : S.Nonempty)
    (hSpos : ∀ k ∈ S, 1 ≤ k) (x : ZMod n) :
    (circulantDigraph n S).dist 0 x ≤ x.val / S.sup id + S.sup id := by
  set m : ℕ := S.sup id
  have hmS : m ∈ S := sup_id_mem_of_nonempty hSne
  have hm1 : 1 ≤ m := hSpos m hmS
  have hsc := isStronglyConnected_circulantDigraph n S
  let q₀ : ℕ := x.val / m
  let rem : ℕ := x.val % m
  have hdiv : m * q₀ + rem = x.val := Nat.div_add_mod x.val m
  have hrem_lt : rem < m := Nat.mod_lt x.val (by omega)
  rcases eq_or_ne rem 0 with hrem0 | hrem_ne
  · have hmul : q₀ * m = x.val := by rw [mul_comm]; omega
    have hx_eq : x = 0 + ((q₀ * m : ℕ) : ZMod n) := by
      rw [zero_add, hmul, ZMod.natCast_zmod_val]
    conv_lhs => rw [hx_eq]
    exact (dist_add_mul_natCast_le hmS 0 q₀).trans (Nat.le_add_right q₀ m)
  · let t : ℕ := q₀ + 1
    let r : ℕ := m - rem
    have htm_expand : t * m = m * q₀ + m := by dsimp only [t]; ring
    have htm : t * m = x.val + r := by
      dsimp only [r]
      omega
    have hx_eq : x = (0 + ((t * m : ℕ) : ZMod n)) - (r : ZMod n) := by
      rw [zero_add, htm, Nat.cast_add, add_sub_cancel_right, ZMod.natCast_zmod_val]
    conv_lhs => rw [hx_eq]
    calc
      (circulantDigraph n S).dist 0 ((0 + ((t * m : ℕ) : ZMod n)) - (r : ZMod n))
          ≤ (circulantDigraph n S).dist 0 (0 + ((t * m : ℕ) : ZMod n)) +
              (circulantDigraph n S).dist (0 + ((t * m : ℕ) : ZMod n))
                ((0 + ((t * m : ℕ) : ZMod n)) - (r : ZMod n)) :=
        hsc.dist_triangle _ _ _
      _ ≤ t + r :=
        add_le_add (dist_add_mul_natCast_le hmS 0 t) (dist_sub_natCast_le S _ r)
      _ ≤ q₀ + m := by
        dsimp only [t, r]
        omega

/-- **Diameter upper bound for `circulantDigraph n S`**: for `n ≠ 0` and any nonempty jump set `S`
of positive integers, `(circulantDigraph n S).diam ≤ n / S.sup id + S.sup id`. -/
theorem diam_circulantDigraph_le {n : ℕ} [NeZero n] {S : Finset ℕ} (hSne : S.Nonempty)
    (hSpos : ∀ k ∈ S, 1 ≤ k) :
    (circulantDigraph n S).diam ≤ n / S.sup id + S.sup id := by
  have hsc := isStronglyConnected_circulantDigraph n S
  rw [hsc.diam_le_iff]
  intro u w
  have hshift := (circulantShiftIso n S u).dist_eq 0 (w - u)
  simp only [circulantShiftIso_apply, zero_add, sub_add_cancel] at hshift
  rw [hshift]
  have hle := dist_zero_le_div_add_sup hSne hSpos (w - u)
  have hdiv_le : (w - u).val / S.sup id ≤ n / S.sup id :=
    Nat.div_le_div_right (w - u).val_lt.le
  omega

private lemma val_le_add_sup_of_deleteVert_adj {n : ℕ} [NeZero n] {S : Finset ℕ}
    {u w : {x : ZMod n // x ≠ 0}}
    (hadj : (deleteVert (circulantDigraph n S) 0).Adj u w) :
    w.1.val ≤ u.1.val + S.sup id := by
  rw [deleteVert_adj, circulantDigraph_adj] at hadj
  rcases hadj with hsub | ⟨k, hkS, hadd⟩
  · have hu_pos : 1 ≤ u.1.val :=
      Nat.pos_of_ne_zero fun h ↦ u.2 (ZMod.val_injective n (h.trans ZMod.val_zero.symm))
    have hsub_eq : u.1 - 1 = ((u.1.val - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hu_pos, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hsub, hsub_eq, ZMod.val_natCast_of_lt (by have := u.1.val_lt; omega)]
    omega
  · have hk_le : k ≤ S.sup id := Finset.le_sup (f := id) hkS
    have hadd_eq : u.1 + (k : ZMod n) = ((u.1.val + k : ℕ) : ZMod n) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hadd, hadd_eq, ZMod.val_natCast]
    exact (Nat.mod_le (u.1.val + k) n).trans (by omega)

private lemma val_le_add_length_mul_sup {n : ℕ} [NeZero n] {S : Finset ℕ}
    {u w : {x : ZMod n // x ≠ 0}}
    (p : TauCeti.ArrowWalk (deleteVert (circulantDigraph n S) 0).AdjHom u w) :
    w.1.val ≤ u.1.val + p.length * S.sup id := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    have hstep := val_le_add_sup_of_deleteVert_adj e.down
    change y.1.val ≤ u.1.val + (TauCeti.ArrowWalk.length q + 1) * S.sup id
    rw [Nat.add_mul, one_mul]
    omega

private lemma val_le_add_dist_deleteVert_mul_sup {n : ℕ} [NeZero n] {S : Finset ℕ} (hn : 3 ≤ n)
    (hSne : S.Nonempty) (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 2)
    (u w : {x : ZMod n // x ≠ 0}) :
    w.1.val ≤ u.1.val + (deleteVert (circulantDigraph n S) 0).dist u w * S.sup id := by
  have hsc_del := isStronglyConnected_deleteVert_circulantDigraph hn hSne hS 0
  obtain ⟨p, -, hp⟩ := hsc_del.exists_isPath_length_eq_dist u w
  rw [← hp]
  exact val_le_add_length_mul_sup p

private lemma two_mul_sum_Icc_one (K : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 K, (i : ℤ) = (K : ℤ) * ((K : ℤ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add]
    push_cast
    linarith

private lemma sum_box_detour_linear_eval (K n m : ℕ) :
    ∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K,
        ((n : ℤ) - ((m : ℤ) + 1) * ((p.1 : ℤ) + (p.2 : ℤ))) =
      (K : ℤ) ^ 2 * (n : ℤ) - ((m : ℤ) + 1) * (K : ℤ) ^ 2 * ((K : ℤ) + 1) := by
  rw [Finset.sum_product]
  have hcard_Icc : #(Finset.Icc 1 K) = K := by simp
  have hsum1 := two_mul_sum_Icc_one K
  let S1 : ℤ := ∑ i ∈ Finset.Icc 1 K, (i : ℤ)
  have hinner : ∀ i ∈ Finset.Icc 1 K,
      ∑ j ∈ Finset.Icc 1 K, ((n : ℤ) - ((m : ℤ) + 1) * ((i : ℤ) + (j : ℤ))) =
        (K : ℤ) * (n : ℤ) - ((m : ℤ) + 1) * ((K : ℤ) * (i : ℤ) + S1) := by
    intro i _
    calc
      ∑ j ∈ Finset.Icc 1 K, ((n : ℤ) - ((m : ℤ) + 1) * ((i : ℤ) + (j : ℤ)))
          = ∑ j ∈ Finset.Icc 1 K,
              (((n : ℤ) - ((m : ℤ) + 1) * (i : ℤ)) - ((m : ℤ) + 1) * (j : ℤ)) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ _j ∈ Finset.Icc 1 K, ((n : ℤ) - ((m : ℤ) + 1) * (i : ℤ))) -
            ∑ j ∈ Finset.Icc 1 K, ((m : ℤ) + 1) * (j : ℤ) := Finset.sum_sub_distrib _ _
      _ = (K : ℤ) * ((n : ℤ) - ((m : ℤ) + 1) * (i : ℤ)) - ((m : ℤ) + 1) * S1 := by
        rw [Finset.sum_const, hcard_Icc, nsmul_eq_mul, ← Finset.mul_sum]
      _ = (K : ℤ) * (n : ℤ) - ((m : ℤ) + 1) * ((K : ℤ) * (i : ℤ) + S1) := by ring
  calc
    ∑ i ∈ Finset.Icc 1 K,
        ∑ j ∈ Finset.Icc 1 K, ((n : ℤ) - ((m : ℤ) + 1) * ((i : ℤ) + (j : ℤ)))
        = ∑ i ∈ Finset.Icc 1 K,
            ((K : ℤ) * (n : ℤ) - ((m : ℤ) + 1) * ((K : ℤ) * (i : ℤ) + S1)) :=
      Finset.sum_congr rfl hinner
    _ = ∑ i ∈ Finset.Icc 1 K,
          (((K : ℤ) * (n : ℤ) - ((m : ℤ) + 1) * S1) - ((m : ℤ) + 1) * (K : ℤ) * (i : ℤ)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ _i ∈ Finset.Icc 1 K, ((K : ℤ) * (n : ℤ) - ((m : ℤ) + 1) * S1)) -
          ∑ i ∈ Finset.Icc 1 K, ((m : ℤ) + 1) * (K : ℤ) * (i : ℤ) :=
      Finset.sum_sub_distrib _ _
    _ = (K : ℤ) * ((K : ℤ) * (n : ℤ) - ((m : ℤ) + 1) * S1) -
          ((m : ℤ) + 1) * (K : ℤ) * S1 := by
      rw [Finset.sum_const, hcard_Icc, nsmul_eq_mul, ← Finset.mul_sum]
    _ = (K : ℤ) ^ 2 * (n : ℤ) - ((m : ℤ) + 1) * (K : ℤ) * (2 * S1) := by ring
    _ = (K : ℤ) ^ 2 * (n : ℤ) - ((m : ℤ) + 1) * (K : ℤ) ^ 2 * ((K : ℤ) + 1) := by
      dsimp only [S1]
      rw [hsum1]
      ring

private lemma sparse_circulant_poly_pos {m q n : ℤ} (hm : 1 ≤ m) (hq : 9 * m ≤ q)
    (hnA : 9 * m * q ≤ n) (hnB : n < 9 * m * (q + 1)) :
    2 * n * (n + m ^ 2) < (2 * q) ^ 2 * n - (m + 1) * (2 * q) ^ 2 * (2 * q + 1) := by
  set c : ℤ := m - 1
  set d : ℤ := q - 9 * m
  have hc : 0 ≤ c := by linarith
  have hd : 0 ≤ d := by linarith
  have hm_eq : m = 1 + c := by ring
  have hq_eq : q = 9 * (1 + c) + d := by linarith
  set A : ℤ := 9 * m * q
  set B : ℤ := 9 * m * (q + 1)
  let f (x : ℤ) : ℤ := (2 * q) ^ 2 * x - (m + 1) * (2 * q) ^ 2 * (2 * q + 1) - 2 * x * (x + m ^ 2)
  have hfA_eq : f A =
      648 + 1782 * d + 370 * d ^ 2 + 20 * d ^ 3 +
      9396 * c + 7506 * c * d + 968 * c * d ^ 2 + 28 * c * d ^ 3 +
      23976 * c ^ 2 + 9594 * c ^ 2 * d + 594 * c ^ 2 * d ^ 2 +
      22356 * c ^ 3 + 3870 * c ^ 3 * d + 7128 * c ^ 4 := by
    dsimp only [f, A]
    rw [hq_eq, hm_eq]
    ring
  have hfB_eq : f B =
      468 + 2106 * d + 406 * d ^ 2 + 20 * d ^ 3 +
      9018 * c + 8154 * c * d + 1004 * c * d ^ 2 + 28 * c * d ^ 3 +
      23760 * c ^ 2 + 9918 * c ^ 2 * d + 594 * c ^ 2 * d ^ 2 +
      22338 * c ^ 3 + 3870 * c ^ 3 * d + 7128 * c ^ 4 := by
    dsimp only [f, B]
    rw [hq_eq, hm_eq]
    ring
  have hfA_pos : 0 < f A := by rw [hfA_eq]; positivity
  have hfB_pos : 0 < f B := by rw [hfB_eq]; positivity
  have hBA_pos : 0 < B - A := by dsimp only [A, B]; nlinarith
  have hnA0 : 0 ≤ n - A := by dsimp only [A]; linarith
  have hBn_pos : 0 < B - n := by dsimp only [B]; linarith
  have hident : (B - A) * f n =
      (B - n) * f A + (n - A) * f B + 2 * (B - A) * (n - A) * (B - n) := by
    dsimp only [f, A, B]
    ring
  have hprod_pos : 0 < (B - A) * f n := by
    rw [hident]
    have h1 : 0 < (B - n) * f A := mul_pos hBn_pos hfA_pos
    have h2 : 0 ≤ (n - A) * f B := mul_nonneg hnA0 hfB_pos.le
    have h3 : 0 ≤ 2 * (B - A) * (n - A) * (B - n) := by positivity
    linarith
  have hfn_pos : 0 < f n := (mul_pos_iff_of_pos_left hBA_pos).mp hprod_pos
  dsimp only [f] at hfn_pos
  linarith

/-- **Sparse circulant negative vertex-deletion difference** (`ℤ` form): for any `n : ℕ`
(`[NeZero n]`), nonempty `S : Finset ℕ` with `S ⊆ [1, n - 2]`, and
`(S.sup id : ℝ) ≤ Real.sqrt n / 9`, deleting any vertex `v` from `circulantDigraph n S` strictly
increases total distance (`W(D(n, S)) - W(D(n, S) \ v) < 0`). -/
theorem totalDist_sub_deleteVert_circulant_lt_zero {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hSne : S.Nonempty) (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 2)
    (hmax : ((S.sup id : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) / 9) (v : ZMod n) :
    (totalDist (circulantDigraph n S) : ℤ) -
      (totalDist (deleteVert (circulantDigraph n S) v) : ℤ) < 0 := by
  set m : ℕ := S.sup id
  have hmS : m ∈ S := sup_id_mem_of_nonempty hSne
  have hm1 : 1 ≤ m := (hS m hmS).1
  have h81 : 81 * m ^ 2 ≤ n := sq_bound_of_sup_le_sqrt_div_nine hmax
  have hn3 : 3 ≤ n := by nlinarith
  set D := circulantDigraph n S
  have hvt := isVertexTransitive_circulantDigraph n S
  rw [← totalDist_deleteVert_eq_of_isVertexTransitive hvt 0 v,
    totalDist_sub_totalDist_deleteVert_of_isVertexTransitive hvt 0]
  have hsc_del := isStronglyConnected_deleteVert_circulantDigraph hn3 hSne hS 0
  -- Step 1: Upper bound `m * outTransmission D 0 ≤ n * (n + m ^ 2)`
  have hout_le : m * outTransmission D 0 ≤ n * (n + m ^ 2) := by
    have h1 : outTransmission D 0 ≤ n * (n / m + m) := by
      rw [outTransmission_def]
      calc
        ∑ u : ZMod n, D.dist 0 u ≤ ∑ _u : ZMod n, (n / m + m) := Finset.sum_le_sum fun u _ ↦ by
          have hdu : D.dist 0 u ≤ u.val / m + m :=
            dist_zero_le_div_add_sup hSne (fun k hk ↦ (hS k hk).1) u
          have hdiv : u.val / m ≤ n / m := Nat.div_le_div_right u.val_lt.le
          omega
        _ = n * (n / m + m) := by simp [ZMod.card]
    calc
      m * outTransmission D 0 ≤ m * (n * (n / m + m)) := Nat.mul_le_mul_left m h1
      _ = n * (m * (n / m) + m ^ 2) := by ring
      _ ≤ n * (n + m ^ 2) := Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.mul_div_le n m) _)
  -- Step 2: Lower bound the detour sum over `(i, j) ∈ Icc 1 K ×ˢ Icc 1 K`
  let q : ℕ := n / (9 * m)
  have hq_ge : 9 * m ≤ q := by
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    nlinarith
  have hq_mul_le : 9 * m * q ≤ n := Nat.mul_div_le n (9 * m)
  have hn_lt_q : n < 9 * m * (q + 1) := by
    have hlt : n < q * (9 * m) + 9 * m := Nat.lt_div_mul_add (by positivity)
    have heq : q * (9 * m) + 9 * m = 9 * m * (q + 1) := by ring
    omega
  let K : ℕ := 2 * q
  have hK_lt_n : 2 * K < n := by
    dsimp only [K]
    nlinarith
  let box : Finset (ℕ × ℕ) := Finset.Icc 1 K ×ˢ Finset.Icc 1 K
  have hcast_ne_zero : ∀ {r : ℕ}, 1 ≤ r → r < n → ((r : ZMod n) ≠ 0) := by
    intro r hr1 hrn h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hrn, ZMod.val_zero] at hval
    omega
  let mkPair : {p : ℕ × ℕ // p ∈ box} → {x : ZMod n // x ≠ 0} × {x : ZMod n // x ≠ 0} :=
    fun ⟨p, hp⟩ ↦
      have hp' := Finset.mem_product.mp hp
      have hi1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp'.1).1
      have hiK : p.1 ≤ K := (Finset.mem_Icc.mp hp'.1).2
      have hj1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp'.2).1
      have hjK : p.2 ≤ K := (Finset.mem_Icc.mp hp'.2).2
      (⟨(p.1 : ZMod n), hcast_ne_zero hi1 (by omega)⟩,
        ⟨((n - p.2 : ℕ) : ZMod n), hcast_ne_zero (by omega) (by omega)⟩)
  have hmkPair_inj : Function.Injective mkPair := by
    rintro ⟨⟨i₁, j₁⟩, hp₁⟩ ⟨⟨i₂, j₂⟩, hp₂⟩ heq
    have hp₁' := Finset.mem_product.mp hp₁
    have hp₂' := Finset.mem_product.mp hp₂
    have hi₁ : i₁ < n := by have := (Finset.mem_Icc.mp hp₁'.1).2; omega
    have hi₂ : i₂ < n := by have := (Finset.mem_Icc.mp hp₂'.1).2; omega
    have hj₁1 : 1 ≤ j₁ := (Finset.mem_Icc.mp hp₁'.2).1
    have hj₁K : j₁ ≤ K := (Finset.mem_Icc.mp hp₁'.2).2
    have hj₂1 : 1 ≤ j₂ := (Finset.mem_Icc.mp hp₂'.2).1
    have hj₂K : j₂ ≤ K := (Finset.mem_Icc.mp hp₂'.2).2
    have hfst : ((i₁ : ZMod n)).val = ((i₂ : ZMod n)).val :=
      congrArg (fun x ↦ x.1.1.val) heq
    rw [ZMod.val_natCast_of_lt hi₁, ZMod.val_natCast_of_lt hi₂] at hfst
    have hsnd : (((n - j₁ : ℕ) : ZMod n)).val = (((n - j₂ : ℕ) : ZMod n)).val :=
      congrArg (fun x ↦ x.2.1.val) heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hsnd
    have hj_eq : j₁ = j₂ := by omega
    exact Subtype.ext (Prod.ext hfst hj_eq)
  let δ : {x : ZMod n // x ≠ 0} × {x : ZMod n // x ≠ 0} → ℤ :=
    fun p ↦ ((deleteVert D 0).dist p.1 p.2 : ℤ) - (D.dist p.1.1 p.2.1 : ℤ)
  have hδ_nonneg : ∀ p, 0 ≤ δ p := fun p ↦ by
    have hle : D.dist p.1.1 p.2.1 ≤ (deleteVert D 0).dist p.1 p.2 :=
      dist_le_dist_deleteVert hsc_del p.1 p.2
    dsimp only [δ]
    omega
  have hsum_box_le :
      ∑ p : {p : ℕ × ℕ // p ∈ box}, δ (mkPair p) ≤
        ∑ u : {x : ZMod n // x ≠ 0}, ∑ w : {x : ZMod n // x ≠ 0},
          (((deleteVert D 0).dist u w : ℤ) - (D.dist u.1 w.1 : ℤ)) := by
    let emb : {p : ℕ × ℕ // p ∈ box} ↪ {x : ZMod n // x ≠ 0} × {x : ZMod n // x ≠ 0} :=
      ⟨mkPair, hmkPair_inj⟩
    change (∑ p : {p : ℕ × ℕ // p ∈ box}, δ (emb p)) ≤
      ∑ u : {x : ZMod n // x ≠ 0}, ∑ w : {x : ZMod n // x ≠ 0}, δ (u, w)
    rw [← Fintype.sum_prod_type, ← Finset.sum_map Finset.univ emb δ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦ hδ_nonneg p
  have hterm_lb : ∀ p : {p : ℕ × ℕ // p ∈ box},
      (n : ℤ) - ((m : ℤ) + 1) * ((p.1.1 : ℤ) + (p.1.2 : ℤ)) ≤ (m : ℤ) * δ (mkPair p) := by
    rintro ⟨⟨i, j⟩, hp⟩
    have hp' := Finset.mem_product.mp hp
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hp'.1).1
    have hiK : i ≤ K := (Finset.mem_Icc.mp hp'.1).2
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hp'.2).1
    have hjK : j ≤ K := (Finset.mem_Icc.mp hp'.2).2
    let u_i : {x : ZMod n // x ≠ 0} := (mkPair ⟨(i, j), hp⟩).1
    let w_j : {x : ZMod n // x ≠ 0} := (mkPair ⟨(i, j), hp⟩).2
    have hdel_lb := val_le_add_dist_deleteVert_mul_sup hn3 hSne hS u_i w_j
    have hui_val : u_i.1.val = i := ZMod.val_natCast_of_lt (by omega)
    have hwj_val : w_j.1.val = n - j := ZMod.val_natCast_of_lt (by omega)
    rw [hui_val, hwj_val] at hdel_lb
    have hD_ub : D.dist u_i.1 w_j.1 ≤ i + j := by
      have hw_eq : w_j.1 = u_i.1 - ((i + j : ℕ) : ZMod n) := by
        dsimp only [u_i, w_j, mkPair]
        have hnj : ((n - j : ℕ) : ZMod n) + (j : ZMod n) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
        push_cast
        linear_combination hnj
      rw [hw_eq]
      exact dist_sub_natCast_le S u_i.1 (i + j)
    dsimp only [δ]
    change (n : ℤ) - ((m : ℤ) + 1) * ((i : ℤ) + (j : ℤ)) ≤
      (m : ℤ) * (((deleteVert D 0).dist u_i w_j : ℤ) - (D.dist u_i.1 w_j.1 : ℤ))
    have hdel_z : (n : ℤ) - (j : ℤ) ≤ (i : ℤ) + (m : ℤ) * ((deleteVert D 0).dist u_i w_j : ℤ) := by
      have hcast : ((n - j : ℕ) : ℤ) ≤ (i : ℤ) + ((deleteVert D 0).dist u_i w_j : ℤ) * (m : ℤ) := by
        exact_mod_cast hdel_lb
      rw [Nat.cast_sub (by omega)] at hcast
      linarith
    have hD_z : (D.dist u_i.1 w_j.1 : ℤ) ≤ (i : ℤ) + (j : ℤ) := by exact_mod_cast hD_ub
    have hm_nn : (0 : ℤ) ≤ (m : ℤ) := by positivity
    nlinarith
  have hdetour_lb :
      (K : ℤ) ^ 2 * (n : ℤ) - ((m : ℤ) + 1) * (K : ℤ) ^ 2 * ((K : ℤ) + 1) ≤
        (m : ℤ) * ∑ u : {x : ZMod n // x ≠ 0}, ∑ w : {x : ZMod n // x ≠ 0},
          (((deleteVert D 0).dist u w : ℤ) - (D.dist u.1 w.1 : ℤ)) := by
    calc
      (K : ℤ) ^ 2 * (n : ℤ) - ((m : ℤ) + 1) * (K : ℤ) ^ 2 * ((K : ℤ) + 1)
          = ∑ p ∈ box, ((n : ℤ) - ((m : ℤ) + 1) * ((p.1 : ℤ) + (p.2 : ℤ))) :=
        (sum_box_detour_linear_eval K n m).symm
      _ = ∑ p : {p : ℕ × ℕ // p ∈ box},
            ((n : ℤ) - ((m : ℤ) + 1) * ((p.1.1 : ℤ) + (p.1.2 : ℤ))) :=
        (Finset.sum_coe_sort box _).symm
      _ ≤ ∑ p : {p : ℕ × ℕ // p ∈ box}, (m : ℤ) * δ (mkPair p) :=
        Finset.sum_le_sum fun p _ ↦ hterm_lb p
      _ = (m : ℤ) * ∑ p : {p : ℕ × ℕ // p ∈ box}, δ (mkPair p) := (Finset.mul_sum _ _ _).symm
      _ ≤ (m : ℤ) * ∑ u : {x : ZMod n // x ≠ 0}, ∑ w : {x : ZMod n // x ≠ 0},
            (((deleteVert D 0).dist u w : ℤ) - (D.dist u.1 w.1 : ℤ)) :=
        mul_le_mul_of_nonneg_left hsum_box_le (by positivity)
  -- Step 3: Conclude by `sparse_circulant_poly_pos`
  have hpoly := sparse_circulant_poly_pos (m := (m : ℤ)) (q := (q : ℤ)) (n := (n : ℤ))
    (by exact_mod_cast hm1) (by exact_mod_cast hq_ge) (by exact_mod_cast hq_mul_le)
    (by exact_mod_cast hn_lt_q)
  have hout_z : 2 * (m : ℤ) * (outTransmission D 0 : ℤ) ≤
      2 * (n : ℤ) * ((n : ℤ) + (m : ℤ) ^ 2) := by
    have hz : (m : ℤ) * (outTransmission D 0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) + (m : ℤ) ^ 2) := by
      exact_mod_cast hout_le
    linarith
  have hK_eq : (K : ℤ) = 2 * (q : ℤ) := by dsimp only [K]; push_cast; rfl
  rw [hK_eq] at hdetour_lb
  set detSum : ℤ := ∑ u : {x : ZMod n // x ≠ 0}, ∑ w : {x : ZMod n // x ≠ 0},
    (((deleteVert D 0).dist u w : ℤ) - (D.dist u.1 w.1 : ℤ))
  have hm_mul_neg : (m : ℤ) * (2 * (outTransmission D 0 : ℤ) - detSum) < 0 := by
    linarith
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm1
  exact neg_of_mul_neg_right (by simpa [mul_comm] using hm_mul_neg) hm_pos.le

/-- **Sparse circulant negative vertex-deletion difference** (`ℕ` form): under the hypotheses of
`totalDist_sub_deleteVert_circulant_lt_zero`,
`totalDist (circulantDigraph n S) < totalDist (deleteVert (circulantDigraph n S) v)` for every
`v : ZMod n`. -/
theorem totalDist_lt_totalDist_deleteVert_circulant {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hSne : S.Nonempty) (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 2)
    (hmax : ((S.sup id : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) / 9) (v : ZMod n) :
    totalDist (circulantDigraph n S) < totalDist (deleteVert (circulantDigraph n S) v) := by
  have hlt := totalDist_sub_deleteVert_circulant_lt_zero hSne hS hmax v
  omega

/-- Every sparse circulant digraph `circulantDigraph n S` (`[NeZero n]`) with nonempty
`S ⊆ [1, n - 2]` and `(S.sup id : ℝ) ≤ Real.sqrt n / 9` is a `z`-Šoltés' digraph for a strictly
negative integer `z < 0`. -/
theorem exists_neg_isZSoltesDigraph_circulant {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hSne : S.Nonempty) (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 2)
    (hmax : ((S.sup id : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) / 9) :
    ∃ z : ℤ, z < 0 ∧ IsZSoltesDigraph (circulantDigraph n S) z := by
  have hmS : S.sup id ∈ S := sup_id_mem_of_nonempty hSne
  have hm1 : 1 ≤ S.sup id := (hS _ hmS).1
  have h81 : 81 * (S.sup id) ^ 2 ≤ n := sq_bound_of_sup_le_sqrt_div_nine hmax
  have hn3 : 3 ≤ n := by nlinarith
  let z : ℤ := (totalDist (circulantDigraph n S) : ℤ) -
    (totalDist (deleteVert (circulantDigraph n S) 0) : ℤ)
  refine ⟨z, totalDist_sub_deleteVert_circulant_lt_zero hSne hS hmax 0,
    isZSoltesDigraph_of_isVertexTransitive (isVertexTransitive_circulantDigraph n S) 0
      (isLoopless_circulantDigraph (by omega)
        fun k hk ↦ ⟨(hS k hk).1, by have := (hS k hk).2; omega⟩)
      (isStronglyConnected_circulantDigraph n S)
      (isStronglyConnected_deleteVert_circulantDigraph hn3 hSne hS 0) rfl⟩

/-- Every sparse circulant digraph `circulantDigraph n S` (`[NeZero n]`) with nonempty
`S ⊆ [1, n - 2]` and `(S.sup id : ℝ) ≤ Real.sqrt n / 9` is a negative-Šoltés' digraph. -/
theorem isNegativeSoltesDigraph_circulant {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hSne : S.Nonempty) (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 2)
    (hmax : ((S.sup id : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) / 9) :
    IsNegativeSoltesDigraph (circulantDigraph n S) := by
  obtain ⟨z, hz, hD⟩ := exists_neg_isZSoltesDigraph_circulant hSne hS hmax
  exact ⟨z, hz.le, hD⟩

/-- Asymptotic fixed-`S` form: for any nonempty jump set `S : Finset ℕ` of positive integers and
every `n ≥ 81 * (S.sup id) ^ 2` (`[NeZero n]`), `circulantDigraph n S` is a negative-Šoltés'
digraph with strictly negative `z < 0`. -/
theorem isNegativeSoltesDigraph_circulant_of_sq_le {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hSne : S.Nonempty) (hSpos : ∀ k ∈ S, 1 ≤ k) (hn : 81 * (S.sup id) ^ 2 ≤ n) :
    (∃ z : ℤ, z < 0 ∧ IsZSoltesDigraph (circulantDigraph n S) z) ∧
      IsNegativeSoltesDigraph (circulantDigraph n S) := by
  set m : ℕ := S.sup id
  have hm1 : 1 ≤ m := hSpos m (sup_id_mem_of_nonempty hSne)
  have hmn : m + 2 ≤ n := by nlinarith
  have hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 2 := fun k hk ↦ by
    have hkm : k ≤ m := Finset.le_sup (f := id) hk
    exact ⟨hSpos k hk, by omega⟩
  have hmax : ((m : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) / 9 := by
    have hsq : (9 * (m : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have hcast : ((81 * m ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast at hcast
      linarith
    have hle := Real.le_sqrt_of_sq_le hsq
    linarith
  obtain ⟨z, hz, hD⟩ := exists_neg_isZSoltesDigraph_circulant hSne hS hmax
  exact ⟨⟨z, hz, hD⟩, ⟨z, hz.le, hD⟩⟩

/-- **Infinitude of negative-Šoltés' circulant digraphs**: there are infinitely many orders `n : ℕ`
admitting `[NeZero n]`, a nonempty jump set `S ⊆ [1, n - 2]`, and `z < 0` such that
`circulantDigraph n S` is a `z`-Šoltés' digraph. -/
theorem infinite_orders_neg_isZSoltesDigraph_circulant :
    {n : ℕ | ∃ (_ : NeZero n) (S : Finset ℕ), S.Nonempty ∧ (∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 2) ∧
      ∃ z : ℤ, z < 0 ∧ IsZSoltesDigraph (circulantDigraph n S) z}.Infinite := by
  refine (Set.Ici_infinite 81).mono fun n hn ↦ ?_
  rw [Set.mem_Ici] at hn
  have hne0 : NeZero n := ⟨by omega⟩
  have hS : ∀ k ∈ ({1} : Finset ℕ), 1 ≤ k ∧ k ≤ n - 2 := by
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    omega
  have hsup : ({1} : Finset ℕ).sup id = 1 := by simp
  have hn' : 81 * (({1} : Finset ℕ).sup id) ^ 2 ≤ n := by rw [hsup]; omega
  obtain ⟨⟨z, hz, hD⟩, -⟩ :=
    isNegativeSoltesDigraph_circulant_of_sq_le (Finset.singleton_nonempty 1)
      (fun k hk ↦ (hS k hk).1) hn'
  exact ⟨hne0, {1}, Finset.singleton_nonempty 1, hS, z, hz, hD⟩

end SparseCirculant

end Papers.arxiv_2501_00102
