module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadian, Milad Poursoltani, Behruz
   Tayfeh-Rezaie, "On saturation numbers of complete multipartite graphs and even cycles",
   arXiv:2506.09767, https://arxiv.org/abs/2506.09767. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_09767/README.md.
-/

public import Papers.arxiv_2506_09767.CorePartition

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_09767.CycleNeighbors
import Papers.arxiv_2506_09767.CyclePaths
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Twin Suspended Degree-Two Path Reduction for Even-Cycle Saturation

Formalizes under standard Lean axioms the twin `(2ℓ - 5)`-path reduction at the start of the
main even-cycle saturation lower bound (`14 ≤ ℓ`): suspended degree-two `(2ℓ - 5)`-paths between
two vertices `x` and `y`, exact vertex/edge count and `(1 + α)`-excess invariance under deleting
a fourth twin path when at least four pairwise vertex-disjoint suspended paths connect `x` and
`y`, preservation of `C_{2ℓ}`-saturation via pigeonhole rerouting over three surviving twin
paths, iterated strong-induction reduction to a `C_{2ℓ}`-saturated graph with bounded twin-path
multiplicity, and the resulting distinct-anchor fiber bound for root discharging.

## Main declarations

* `Papers.arxiv_2506_09767.IsSuspendedDegTwoPath`: predicate that `S` is the vertex set of a
  simple path of length `2 * ℓ - 5` on degree-two vertices whose endpoints are adjacent to `x`
  and `y` outside `S`.
* `Papers.arxiv_2506_09767.IsSuspendedDegTwoPath.ne_endpoints`,
  `Papers.arxiv_2506_09767.IsSuspendedDegTwoPath.card_eq`,
  `Papers.arxiv_2506_09767.IsSuspendedDegTwoPath.exists_walk_and_boundary`: endpoint
  distinctness, cardinality `2 * ℓ - 4`, and degree-two boundary characterization of `S`.
* `Papers.arxiv_2506_09767.card_compl_of_isSuspendedDegTwoPath`,
  `Papers.arxiv_2506_09767.card_edgeFinset_induce_compl_of_isSuspendedDegTwoPath`,
  `Papers.arxiv_2506_09767.edge_excess_induce_compl_of_isSuspendedDegTwoPath`,
  `Papers.arxiv_2506_09767.degree_induce_compl_of_isSuspendedDegTwoPath`: vertex count, edge
  count, `(1 + α)`-excess invariance, and non-anchor degree preservation upon deleting `S`.
* `Papers.arxiv_2506_09767.isSaturated_induce_compl_of_four_suspended_paths`: deleting one of
  four pairwise disjoint suspended `(2ℓ - 5)`-paths between `x` and `y` preserves
  `C_{2ℓ}`-saturation.
* `Papers.arxiv_2506_09767.HasBoundedTwinPaths`,
  `Papers.arxiv_2506_09767.exists_reduced_saturated_graph`,
  `Papers.arxiv_2506_09767.exists_distinct_anchors_of_hasBoundedTwinPaths`: bounded twin-path
  multiplicity (`≤ 3` pairwise disjoint suspended paths per pair `(x, y)`), full reduction to a
  reduced `C_{2ℓ}`-saturated graph on `Fin n'`, and distinct-anchor pigeonhole inequality.

## Source correspondence

Corresponds to `arXiv:2506.09767v1` (`MultipartiteCycleSat_6_11.tex`):
* Section 4.2 (`\label{mainEC}`, lines 1485–1490): `IsSuspendedDegTwoPath`,
  `edge_excess_induce_compl_of_isSuspendedDegTwoPath`,
  `isSaturated_induce_compl_of_four_suspended_paths`, `HasBoundedTwinPaths`,
  `exists_reduced_saturated_graph`.
* Section 4.2 (`\label{mainEC}`, lines 1520–1525):
  `exists_distinct_anchors_of_hasBoundedTwinPaths`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_09767

/-- A finset `S` is a suspended degree-two `(2ℓ - 5)`-path between `x` and `y` in `G` when `S`
is the vertex support of a simple path `p` of length `2 * ℓ - 5` whose vertices all have degree
`2` in `G`, with `x` and `y` outside `p` and adjacent to the start and end of `p`,
respectively. -/
def IsSuspendedDegTwoPath (ℓ : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (S : Finset V) : Prop :=
  ∃ (u₀ u_end : V) (p : G.Walk u₀ u_end),
    p.IsPath ∧ p.length = 2 * ℓ - 5 ∧
    (∀ z ∈ p.support, G.degree z = 2) ∧
    x ∉ p.support ∧ y ∉ p.support ∧
    G.Adj x u₀ ∧ G.Adj u_end y ∧
    S = p.support.toFinset

theorem isSuspendedDegTwoPath_def (ℓ : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (S : Finset V) :
    IsSuspendedDegTwoPath ℓ G x y S =
      (∃ (u₀ u_end : V) (p : G.Walk u₀ u_end),
        p.IsPath ∧ p.length = 2 * ℓ - 5 ∧
        (∀ z ∈ p.support, G.degree z = 2) ∧
        x ∉ p.support ∧ y ∉ p.support ∧
        G.Adj x u₀ ∧ G.Adj u_end y ∧
        S = p.support.toFinset) := by rfl

@[simp, grind =]
theorem isSuspendedDegTwoPath_iff {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {S : Finset V} :
    IsSuspendedDegTwoPath ℓ G x y S ↔
      ∃ (u₀ u_end : V) (p : G.Walk u₀ u_end),
        p.IsPath ∧ p.length = 2 * ℓ - 5 ∧
        (∀ z ∈ p.support, G.degree z = 2) ∧
        x ∉ p.support ∧ y ∉ p.support ∧
        G.Adj x u₀ ∧ G.Adj u_end y ∧
        S = p.support.toFinset := by rfl

/-- Every suspended degree-two path vertex set is nonempty. -/
theorem IsSuspendedDegTwoPath.nonempty {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {S : Finset V}
    (hS : IsSuspendedDegTwoPath ℓ G x y S) : S.Nonempty := by
  obtain ⟨u₀, _, p, _, _, _, _, _, _, _, rfl⟩ := hS
  exact ⟨u₀, List.mem_toFinset.mpr p.start_mem_support⟩

/-- The left anchor `x` does not belong to a suspended degree-two path `S`. -/
theorem IsSuspendedDegTwoPath.notMem_left {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {S : Finset V}
    (hS : IsSuspendedDegTwoPath ℓ G x y S) : x ∉ S := by
  obtain ⟨_, _, p, _, _, _, hxp, _, _, _, rfl⟩ := hS
  simpa using hxp

/-- The right anchor `y` does not belong to a suspended degree-two path `S`. -/
theorem IsSuspendedDegTwoPath.notMem_right {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {S : Finset V}
    (hS : IsSuspendedDegTwoPath ℓ G x y S) : y ∉ S := by
  obtain ⟨_, _, p, _, _, _, _, hyp, _, _, rfl⟩ := hS
  simpa using hyp

/-- Every vertex in a suspended degree-two path `S` has degree `2` in `G`. -/
theorem IsSuspendedDegTwoPath.degree_eq_two {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {S : Finset V}
    (hS : IsSuspendedDegTwoPath ℓ G x y S) {z : V} (hz : z ∈ S) : G.degree z = 2 := by
  obtain ⟨_, _, p, _, _, hdeg, _, _, _, _, rfl⟩ := hS
  exact hdeg z (List.mem_toFinset.mp hz)

/-- For `3 ≤ ℓ`, a suspended degree-two `(2ℓ - 5)`-path has exactly `2 * ℓ - 4` vertices. -/
theorem IsSuspendedDegTwoPath.card_eq {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {S : Finset V} (hS : IsSuspendedDegTwoPath ℓ G x y S) :
    S.card = 2 * ℓ - 4 := by
  obtain ⟨_, _, p, hp, hlen, _, _, _, _, _, rfl⟩ := hS
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  omega

/-- Reversing the underlying walk swaps the anchors `x` and `y` of a suspended degree-two path. -/
theorem IsSuspendedDegTwoPath.symm {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {S : Finset V}
    (hS : IsSuspendedDegTwoPath ℓ G x y S) : IsSuspendedDegTwoPath ℓ G y x S := by
  obtain ⟨u₀, u_end, p, hp, hlen, hdeg, hxp, hyp, hxu₀, huy, rfl⟩ := hS
  refine ⟨u_end, u₀, p.reverse, hp.reverse, by simpa using hlen, ?_, ?_, ?_, huy.symm,
    hxu₀.symm, ?_⟩
  · intro z hz
    exact hdeg z (by simpa using hz)
  · simpa using hyp
  · simpa using hxp
  · ext z
    simp

/-- In a finite `C_{2ℓ}`-saturated graph (`4 ≤ ℓ`), the anchors `x` and `y` of a suspended
degree-two `(2ℓ - 5)`-path are distinct. -/
theorem IsSuspendedDegTwoPath.ne_endpoints {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {x y : V} {S : Finset V}
    (hS : IsSuspendedDegTwoPath ℓ G x y S) : x ≠ y := by
  obtain ⟨u₀, u_end, p, hp, hlen, hdeg, hxp, _, hxu₀, huy, _⟩ := hS
  rintro rfl
  exact not_common_neighbor_outside_of_deg_two_path (by omega : 5 ≤ 2 * ℓ) hG p hp
    (by omega) hdeg hxp ⟨hxu₀.symm, huy⟩

/-- Full neighbor and boundary characterization of a suspended degree-two `(2ℓ - 5)`-path
(`3 ≤ ℓ`): `u₀ ≠ u_end`, `u₀` has neighbors `x` and `p.snd ∈ S`, `u_end` has neighbors `y` and
`p.penultimate ∈ S`, and every internal vertex of `p` has all its neighbors inside `S`. -/
theorem IsSuspendedDegTwoPath.exists_walk_and_boundary {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {S : Finset V} (hS : IsSuspendedDegTwoPath ℓ G x y S) :
    ∃ (u₀ u_end : V) (p : G.Walk u₀ u_end),
      p.IsPath ∧ p.length = 2 * ℓ - 5 ∧ u₀ ≠ u_end ∧
      S = p.support.toFinset ∧ p.snd ∈ S ∧ p.penultimate ∈ S ∧
      (∀ w : V, G.Adj u₀ w ↔ w = x ∨ w = p.snd) ∧
      (∀ w : V, G.Adj u_end w ↔ w = y ∨ w = p.penultimate) ∧
      (∀ z ∈ S, z ≠ u₀ → z ≠ u_end → ∀ w : V, G.Adj z w → w ∈ S) := by
  obtain ⟨u₀, u_end, p, hp, hlen, hdeg, hxp, hyp, hxu₀, huy, rfl⟩ := hS
  have hpnil : ¬p.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hu_ne : u₀ ≠ u_end := fun heq ↦ hpnil (hp.nil_iff_eq.mpr heq)
  have hsnd_mem : p.snd ∈ p.support := p.getVert_mem_support 1
  have hpen_mem : p.penultimate ∈ p.support := p.getVert_mem_support (p.length - 1)
  have hxsnd : x ≠ p.snd := fun heq ↦ hxp (heq ▸ hsnd_mem)
  have hypen : y ≠ p.penultimate := fun heq ↦ hyp (heq ▸ hpen_mem)
  have hu₀_iff := adj_iff_of_degree_eq_two (hdeg u₀ p.start_mem_support)
    hxu₀.symm (p.adj_snd hpnil) hxsnd
  have hu_end_iff := adj_iff_of_degree_eq_two (hdeg u_end p.end_mem_support)
    huy (p.adj_penultimate hpnil).symm hypen
  refine ⟨u₀, u_end, p, hp, hlen, hu_ne, rfl, List.mem_toFinset.mpr hsnd_mem,
    List.mem_toFinset.mpr hpen_mem, hu₀_iff, hu_end_iff, ?_⟩
  intro z hz hzu₀ hzu_end w hzw
  have hzp : z ∈ p.support := List.mem_toFinset.mp hz
  exact List.mem_toFinset.mpr
    ((internal_deg_two_mem_support hp hzp hzu₀ hzu_end (hdeg z hzp)).1 w hzw)

private lemma boundary_edge_cases_of_walk {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u₀ u_end : V} (p : G.Walk u₀ u_end)
    (hp : p.IsPath) (hpnil : ¬p.Nil) (hdeg : ∀ z ∈ p.support, G.degree z = 2)
    (hxp : x ∉ p.support) (hyp : y ∉ p.support) (hxu₀ : G.Adj x u₀) (huy : G.Adj u_end y)
    {z w : V} (hz : z ∈ p.support) (hw : w ∉ p.support) (hadj : G.Adj z w) :
    (z = u₀ ∧ w = x) ∨ (z = u_end ∧ w = y) := by
  by_cases hzu₀ : z = u₀
  · subst z
    have hsnd_mem : p.snd ∈ p.support := p.getVert_mem_support 1
    have hxsnd : x ≠ p.snd := fun heq ↦ hxp (heq ▸ hsnd_mem)
    have hiff := adj_iff_of_degree_eq_two (hdeg u₀ p.start_mem_support)
      hxu₀.symm (p.adj_snd hpnil) hxsnd
    rcases (hiff w).mp hadj with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact False.elim (hw hsnd_mem)
  · by_cases hzu_end : z = u_end
    · subst z
      have hpen_mem : p.penultimate ∈ p.support := p.getVert_mem_support (p.length - 1)
      have hypen : y ≠ p.penultimate := fun heq ↦ hyp (heq ▸ hpen_mem)
      have hiff := adj_iff_of_degree_eq_two (hdeg u_end p.end_mem_support)
        huy (p.adj_penultimate hpnil).symm hypen
      rcases (hiff w).mp hadj with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hw hpen_mem)
    · exact False.elim (hw ((internal_deg_two_mem_support hp hz hzu₀ hzu_end (hdeg z hz)).1 w hadj))

/-- Every edge from `z ∈ S` to `w ∉ S` in a suspended degree-two `(2ℓ - 5)`-path (`3 ≤ ℓ`) lands
in `{x, y}`. -/
theorem IsSuspendedDegTwoPath.adj_outside_implies_eq_endpoints {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {S : Finset V} (hS : IsSuspendedDegTwoPath ℓ G x y S)
    {z w : V} (hz : z ∈ S) (hw : w ∉ S) (hadj : G.Adj z w) :
    w = x ∨ w = y := by
  obtain ⟨u₀, u_end, p, hp, hlen, hdeg, hxp, hyp, hxu₀, huy, rfl⟩ := hS
  have hpnil : ¬p.Nil := fun h ↦ by have := h.length_eq_zero; omega
  rcases boundary_edge_cases_of_walk p hp hpnil hdeg hxp hyp hxu₀ huy
      (List.mem_toFinset.mp hz) (by simpa using hw) hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private def extendedSuspendedWalk {V : Type*} {G : SimpleGraph V} {x y u₀ u_end : V}
    (p : G.Walk u₀ u_end) (hxu₀ : G.Adj x u₀) (huy : G.Adj u_end y) : G.Walk x y :=
  Walk.cons hxu₀ (p.concat huy)

private lemma isPath_extendedSuspendedWalk {V : Type*} {G : SimpleGraph V} {x y u₀ u_end : V}
    (p : G.Walk u₀ u_end) (hp : p.IsPath) (hxy : x ≠ y) (hxp : x ∉ p.support)
    (hyp : y ∉ p.support) (hxu₀ : G.Adj x u₀) (huy : G.Adj u_end y) :
    (extendedSuspendedWalk p hxu₀ huy).IsPath := by
  unfold extendedSuspendedWalk
  have hcat : (p.concat huy).IsPath := hp.concat hyp huy
  refine (Walk.cons_isPath_iff hxu₀ (p.concat huy)).mpr ⟨hcat, ?_⟩
  rw [Walk.support_concat]
  simp [hxp, hxy]

private lemma length_extendedSuspendedWalk {V : Type*} {G : SimpleGraph V} {x y u₀ u_end : V}
    (p : G.Walk u₀ u_end) (hxu₀ : G.Adj x u₀) (huy : G.Adj u_end y) :
    (extendedSuspendedWalk p hxu₀ huy).length = p.length + 2 := by
  simp [extendedSuspendedWalk]

private lemma support_extendedSuspendedWalk {V : Type*} {G : SimpleGraph V} {x y u₀ u_end : V}
    (p : G.Walk u₀ u_end) (hxu₀ : G.Adj x u₀) (huy : G.Adj u_end y) :
    (extendedSuspendedWalk p hxu₀ huy).support = x :: (p.support ++ [y]) := by
  simp [extendedSuspendedWalk]

private lemma mem_edges_of_internal_deg_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z w : V} (W : G.Walk x y) (hW : W.IsPath)
    (hz : z ∈ W.support) (hzx : z ≠ x) (hzy : z ≠ y) (hdeg : G.degree z = 2)
    (hadj : G.Adj z w) : s(z, w) ∈ W.edges := by
  classical
  let A : G.Walk x z := W.takeUntil z hz
  let B : G.Walk z y := W.dropUntil z hz
  have hAB : A.append B = W := W.take_spec hz
  have hAnil : ¬A.Nil := fun h ↦ hzx h.eq.symm
  have hBnil : ¬B.Nil := fun h ↦ hzy h.eq
  let u := A.penultimate
  let v := B.snd
  have hA_adj : G.Adj u z := A.adj_penultimate hAnil
  have hB_adj : G.Adj z v := B.adj_snd hBnil
  have hA_eq : A.dropLast.concat hA_adj = A := A.concat_dropLast hA_adj
  have hB_eq : Walk.cons hB_adj B.tail = B := B.cons_tail_eq hBnil
  have hu_mem : u ∈ A.support := A.getVert_mem_support (A.length - 1)
  have hv_tail : v ∈ B.support.tail := by
    have hm : v ∈ (Walk.cons hB_adj B.tail).support.tail := B.tail.start_mem_support
    rwa [hB_eq] at hm
  have hnodup : (A.support ++ B.support.tail).Nodup := by
    rw [← Walk.support_append, hAB]
    exact hW.support_nodup
  have hne : u ≠ v := (List.nodup_append.mp hnodup).2.2 u hu_mem v hv_tail
  have hiff := adj_iff_of_degree_eq_two hdeg hA_adj.symm hB_adj hne
  rw [← hAB, Walk.edges_append, List.mem_append]
  rcases (hiff w).mp hadj with rfl | rfl
  · left
    have hm : s(u, z) ∈ (A.dropLast.concat hA_adj).edges := by
      rw [Walk.edges_concat, List.concat_eq_append]
      exact List.mem_append_right _ (List.Mem.head _)
    rw [hA_eq] at hm
    rwa [Sym2.eq_swap]
  · right
    have hm : s(z, v) ∈ (Walk.cons hB_adj B.tail).edges := List.Mem.head _
    rwa [hB_eq] at hm

/-- Deleting a suspended degree-two `(2ℓ - 5)`-path `S` (`3 ≤ ℓ`) reduces the vertex count by
`2 * ℓ - 4`. -/
theorem card_compl_of_isSuspendedDegTwoPath {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {S : Finset V} (hS : IsSuspendedDegTwoPath ℓ G x y S) :
    Fintype.card V = Fintype.card {v : V // v ∉ S} + (2 * ℓ - 4) := by
  have hcardS : S.card = 2 * ℓ - 4 := hS.card_eq hℓ
  have hcompl : Fintype.card {v : V // v ∉ S} = (Sᶜ : Finset V).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp
  rw [hcompl, ← hcardS, Finset.card_compl_add_card]

/-- Deleting a suspended degree-two `(2ℓ - 5)`-path `S` (`4 ≤ ℓ`) in a `C_{2ℓ}`-saturated graph
reduces the edge count by exactly `2 * ℓ - 3`. -/
theorem card_edgeFinset_induce_compl_of_isSuspendedDegTwoPath {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {x y : V} {S : Finset V}
    (hS : IsSuspendedDegTwoPath ℓ G x y S) :
    G.edgeFinset.card = (G.induce {v : V | v ∉ S}).edgeFinset.card + (2 * ℓ - 3) := by
  have hxy : x ≠ y := hS.ne_endpoints hℓ hG
  obtain ⟨u₀, u_end, p, hp, hlen, hdeg, hxp, hyp, hxu₀, huy, rfl⟩ := hS
  let S : Finset V := p.support.toFinset
  let U : Set V := {v : V | v ∉ S}
  let W : G.Walk x y := extendedSuspendedWalk p hxu₀ huy
  have hW : W.IsPath := isPath_extendedSuspendedWalk p hp hxy hxp hyp hxu₀ huy
  have hWlen : W.length = 2 * ℓ - 3 := by
    rw [length_extendedSuspendedWalk, hlen]
    omega
  have hmap := SimpleGraph.map_edgeFinset_induce (G := G) (s := U)
  have hind_card : (G.induce U).edgeFinset.card = (G.edgeFinset ∩ U.toFinset.sym2).card := by
    rw [← hmap, Finset.card_map]
  have hsub : G.edgeFinset ∩ U.toFinset.sym2 ⊆ G.edgeFinset := Finset.inter_subset_left
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  have hsdiff_eq : G.edgeFinset \ (G.edgeFinset ∩ U.toFinset.sym2) = W.edges.toFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Finset.mem_inter, Finset.mem_sym2_iff, Sym2.mem_iff, Set.mem_toFinset, U, S,
        List.mem_toFinset]
      constructor
      · rintro ⟨hab, hnot⟩
        have hor : a ∈ p.support ∨ b ∈ p.support := by
          by_contra hneither
          push Not at hneither
          exact hnot ⟨hab, fun v hv ↦ by rcases hv with rfl | rfl <;> [exact hneither.1;
            exact hneither.2]⟩
        rcases hor with ha | hb
        · have haW : a ∈ W.support := by
            rw [support_extendedSuspendedWalk]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ ha)
          exact mem_edges_of_internal_deg_two W hW haW (fun h ↦ hxp (h ▸ ha))
            (fun h ↦ hyp (h ▸ ha)) (hdeg a ha) hab
        · have hbW : b ∈ W.support := by
            rw [support_extendedSuspendedWalk]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ hb)
          rw [Sym2.eq_swap]
          exact mem_edges_of_internal_deg_two W hW hbW (fun h ↦ hxp (h ▸ hb))
            (fun h ↦ hyp (h ▸ hb)) (hdeg b hb) hab.symm
      · intro heW
        have hadj : G.Adj a b := W.adj_of_mem_edges heW
        refine ⟨hadj, fun ⟨_, hall⟩ ↦ ?_⟩
        rw [show W.edges = s(x, u₀) :: (p.edges ++ [s(u_end, y)]) by
          simp [W, extendedSuspendedWalk, Walk.edges_cons, Walk.edges_concat,
            List.concat_eq_append]] at heW
        rcases List.mem_cons.mp heW with heq | heW'
        · have hu₀_ab : u₀ ∈ s(a, b) := heq ▸ Sym2.mem_iff.mpr (Or.inr rfl)
          exact hall u₀ (Sym2.mem_iff.mp hu₀_ab) p.start_mem_support
        · rcases List.mem_append.mp heW' with hp_edge | heq_end
          · exact hall a (Or.inl rfl) (p.fst_mem_support_of_mem_edges hp_edge)
          · rw [List.mem_singleton] at heq_end
            have hu_ab : u_end ∈ s(a, b) := heq_end ▸ Sym2.mem_iff.mpr (Or.inl rfl)
            exact hall u_end (Sym2.mem_iff.mp hu_ab) p.end_mem_support
  have hWcard : W.edges.toFinset.card = 2 * ℓ - 3 := by
    rw [List.toFinset_card_of_nodup hW.isTrail.edges_nodup, Walk.length_edges, hWlen]
  rw [← hsplit, hind_card, hsdiff_eq, hWcard, add_comm]

/-- Deleting a suspended degree-two `(2ℓ - 5)`-path `S` (`4 ≤ ℓ`) in a `C_{2ℓ}`-saturated graph
preserves the linear excess `|E| - (1 + α) |V|` identically. -/
theorem edge_excess_induce_compl_of_isSuspendedDegTwoPath {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {x y : V} {S : Finset V}
    (hS : IsSuspendedDegTwoPath ℓ G x y S) :
    (((G.induce {v : V | v ∉ S}).edgeFinset.card : ℝ) -
        (1 + alphaVal ℓ) * (Fintype.card {v : V // v ∉ S} : ℝ)) =
      (G.edgeFinset.card : ℝ) - (1 + alphaVal ℓ) * (Fintype.card V : ℝ) := by
  have hV := card_compl_of_isSuspendedDegTwoPath (by omega : 3 ≤ ℓ) hS
  have hE := card_edgeFinset_induce_compl_of_isSuspendedDegTwoPath hℓ hG hS
  have h2l4 : (2 * (ℓ : ℝ) - 4) ≠ 0 := by
    have : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hcV : ((2 * ℓ - 4 : ℕ) : ℝ) = 2 * (ℓ : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hcE : ((2 * ℓ - 3 : ℕ) : ℝ) = 2 * (ℓ : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hV, hE, Nat.cast_add, Nat.cast_add, hcV, hcE, alphaVal_apply]
  field_simp [h2l4]
  ring

/-- Every vertex `z ∉ S` distinct from the anchors `x` and `y` keeps the exact same degree in
`G.induce {v : V | v ∉ S}` as in `G`. -/
theorem degree_induce_compl_of_isSuspendedDegTwoPath {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {S : Finset V} (hS : IsSuspendedDegTwoPath ℓ G x y S)
    {z : V} (hz : z ∉ S) (hzx : z ≠ x) (hzy : z ≠ y) :
    (G.induce {v : V | v ∉ S}).degree ⟨z, hz⟩ = G.degree z := by
  let U : Set V := {v : V | v ∉ S}
  have hsub : G.neighborSet z ⊆ U := by
    intro w hw hmemS
    rcases hS.adj_outside_implies_eq_endpoints hℓ hmemS hz hw.symm with rfl | rfl
    · exact hzx rfl
    · exact hzy rfl
  have hmap := SimpleGraph.map_neighborFinset_induce_of_neighborSet_subset
    (G := G) (s := U) (v := ⟨z, hz⟩) hsub
  have hcard := congrArg Finset.card hmap
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using hcard

private lemma forced_forward_subwalk_of_suspended_walk {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u₀ u_end a b : V}
    (p : G.Walk u₀ u_end) (hp : p.IsPath) (hpnil : ¬p.Nil)
    (hdeg : ∀ z ∈ p.support, G.degree z = 2) (hxp : x ∉ p.support) (hyp : y ∉ p.support)
    (hxu₀ : G.Adj x u₀) (huy : G.Adj u_end y)
    (Q_pre : G.Walk a x) (Q₂ : G.Walk u₀ b) (hb : b ∉ p.support)
    (Q : G.Walk a b) (hQ : Q.IsPath)
    (hQ_eq : Q = Q_pre.append (Walk.cons hxu₀ Q₂)) :
    ∃ Q_suf : G.Walk y b, Q = Q_pre.append ((extendedSuspendedWalk p hxu₀ huy).append Q_suf) := by
  classical
  have hcons_path : (Walk.cons hxu₀ Q₂).IsPath := (hQ_eq ▸ hQ).of_append_right
  have hQ₂_pair := (Walk.cons_isPath_iff hxu₀ Q₂).mp hcons_path
  obtain ⟨R, hR⟩ := deg_two_chain_forced p hp hxp hxu₀ (fun z hz _ ↦ hdeg z hz)
    Q₂ hQ₂_pair.1 hQ₂_pair.2 (fun z hz _ hbz ↦ hb (hbz ▸ hz))
  have hRnil : ¬R.Nil := fun h ↦ hb (h.eq ▸ p.end_mem_support)
  have hpen_mem : p.penultimate ∈ p.support := p.getVert_mem_support (p.length - 1)
  have hypen : y ≠ p.penultimate := fun heq ↦ hyp (heq ▸ hpen_mem)
  have hu_end_iff := adj_iff_of_degree_eq_two (hdeg u_end p.end_mem_support)
    huy (p.adj_penultimate hpnil).symm hypen
  have hR_eq : Walk.cons (R.adj_snd hRnil) R.tail = R := R.cons_tail_eq hRnil
  have hsnd_ne_pen : R.snd ≠ p.penultimate := by
    have hsnd_tl : R.snd ∈ R.support.tail := by
      have hm : R.snd ∈ (Walk.cons (R.adj_snd hRnil) R.tail).support.tail :=
        R.tail.start_mem_support
      rwa [hR_eq] at hm
    have hnodup : (p.support ++ R.support.tail).Nodup := by
      rw [← Walk.support_append, ← hR]
      exact hQ₂_pair.1.support_nodup
    exact ((List.nodup_append.mp hnodup).2.2 p.penultimate hpen_mem R.snd hsnd_tl).symm
  have hsnd_y : R.snd = y :=
    ((hu_end_iff R.snd).mp (R.adj_snd hRnil)).resolve_right hsnd_ne_pen
  let Q_suf : G.Walk y b := R.tail.copy hsnd_y rfl
  have hR_cons : R = Walk.cons huy Q_suf := by
    apply Walk.ext_support
    rw [← hR_eq, Walk.support_cons, Walk.support_cons]
    simp [Q_suf]
  refine ⟨Q_suf, ?_⟩
  rw [hQ_eq, hR, hR_cons]
  simp only [extendedSuspendedWalk, Walk.cons_append, Walk.concat_append]

private lemma forced_decomposition_of_meets_suspended_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u₀ u_end a b : V}
    (p : G.Walk u₀ u_end) (hp : p.IsPath) (hpnil : ¬p.Nil)
    (hdeg : ∀ z ∈ p.support, G.degree z = 2) (hxp : x ∉ p.support) (hyp : y ∉ p.support)
    (hxu₀ : G.Adj x u₀) (huy : G.Adj u_end y)
    (ha : a ∉ p.support) (hb : b ∉ p.support)
    (Q : G.Walk a b) (hQ : Q.IsPath) (hhit : ∃ z ∈ Q.support, z ∈ p.support.toFinset) :
    (∃ (Q_pre : G.Walk a x) (Q_suf : G.Walk y b),
      Q = Q_pre.append ((extendedSuspendedWalk p hxu₀ huy).append Q_suf)) ∨
    (∃ (Q_pre : G.Walk a y) (Q_suf : G.Walk x b),
      Q = Q_pre.append ((extendedSuspendedWalk p hxu₀ huy).reverse.append Q_suf)) := by
  obtain ⟨z₀, B, Q₂, hQ_split, hz₀S, hB_first, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support p.support.toFinset Q hhit
  have hz₀ : z₀ ∈ p.support := List.mem_toFinset.mp hz₀S
  have hBnil : ¬B.Nil := fun h ↦ ha (h.eq ▸ hz₀)
  let x₀ := B.penultimate
  let Q_pre₀ : G.Walk a x₀ := B.dropLast
  have hx₀_adj : G.Adj x₀ z₀ := B.adj_penultimate hBnil
  have hB_eq : Q_pre₀.concat hx₀_adj = B := B.concat_dropLast hx₀_adj
  have hx₀_ne_z₀ : x₀ ≠ z₀ := G.ne_of_adj hx₀_adj
  have hx₀_mem : x₀ ∈ B.support := B.getVert_mem_support (B.length - 1)
  have hx₀_not : x₀ ∉ p.support := by
    have := hB_first x₀ hx₀_mem hx₀_ne_z₀
    simpa using this
  have hQ_cons : Q = Q_pre₀.append (Walk.cons hx₀_adj Q₂) := by
    rw [hQ_split, ← hB_eq, Walk.concat_append]
  rcases boundary_edge_cases_of_walk p hp hpnil hdeg hxp hyp hxu₀ huy hz₀ hx₀_not hx₀_adj.symm with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    obtain ⟨Q_suf, hQ_eq⟩ := forced_forward_subwalk_of_suspended_walk p hp hpnil hdeg hxp hyp
      hxu₀ huy Q_pre₀ Q₂ hb Q hQ hQ_cons
    exact ⟨Q_pre₀, Q_suf, hQ_eq⟩
  · right
    have hp_rev_nil : ¬p.reverse.Nil := fun h ↦ by
      have := h.length_eq_zero
      rw [Walk.length_reverse] at this
      exact hpnil (Walk.length_eq_zero_iff.mp this)
    obtain ⟨Q_suf, hQ_eq⟩ := forced_forward_subwalk_of_suspended_walk p.reverse hp.reverse
      hp_rev_nil (fun z hz ↦ hdeg z (by simpa using hz)) (by simpa using hyp)
      (by simpa using hxp) huy.symm hxu₀.symm Q_pre₀ Q₂ (by simpa using hb) Q hQ hQ_cons
    refine ⟨Q_pre₀, Q_suf, ?_⟩
    have hrev_eq : extendedSuspendedWalk p.reverse huy.symm hxu₀.symm =
        (extendedSuspendedWalk p hxu₀ huy).reverse := by
      apply Walk.ext_support
      simp only [support_extendedSuspendedWalk, Walk.support_reverse, List.reverse_cons,
        List.reverse_append, List.reverse_nil, List.nil_append, List.cons_append]
    rwa [hrev_eq] at hQ_eq

private lemma exists_disjoint_twin_of_length_add_eq_two {V : Type*}
    {G : SimpleGraph V} {a b x y : V} (Q_pre : G.Walk a x) (Q_suf : G.Walk y b)
    (hlen : Q_pre.length + Q_suf.length = 2)
    {S₁ S₂ S₃ : Finset V} (hd12 : Disjoint S₁ S₂) (hd13 : Disjoint S₁ S₃) (hd23 : Disjoint S₂ S₃)
    (hx1 : x ∉ S₁) (hy1 : y ∉ S₁) (hx2 : x ∉ S₂) (hy2 : y ∉ S₂)
    (hx3 : x ∉ S₃) (hy3 : y ∉ S₃) :
    (∀ v ∈ Q_pre.support, v ∉ S₁) ∧ (∀ v ∈ Q_suf.support, v ∉ S₁) ∨
    (∀ v ∈ Q_pre.support, v ∉ S₂) ∧ (∀ v ∈ Q_suf.support, v ∉ S₂) ∨
    (∀ v ∈ Q_pre.support, v ∉ S₃) ∧ (∀ v ∈ Q_suf.support, v ∉ S₃) := by
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨h1, h2, h3⟩ := hnone
  let A₁ : Finset V := Q_pre.support.toFinset.erase x
  let A₂ : Finset V := Q_suf.support.toFinset.erase y
  let A : Finset V := A₁ ∪ A₂
  have hx_mem : x ∈ Q_pre.support.toFinset := List.mem_toFinset.mpr Q_pre.end_mem_support
  have hy_mem : y ∈ Q_suf.support.toFinset := List.mem_toFinset.mpr Q_suf.start_mem_support
  have hcard1 : A₁.card ≤ Q_pre.length := by
    have hle : Q_pre.support.toFinset.card ≤ Q_pre.support.length := List.toFinset_card_le _
    rw [Finset.card_erase_of_mem hx_mem]
    rw [Walk.length_support] at hle
    omega
  have hcard2 : A₂.card ≤ Q_suf.length := by
    have hle : Q_suf.support.toFinset.card ≤ Q_suf.support.length := List.toFinset_card_le _
    rw [Finset.card_erase_of_mem hy_mem]
    rw [Walk.length_support] at hle
    omega
  have hcardA : A.card ≤ 2 := by
    calc A.card ≤ A₁.card + A₂.card := Finset.card_union_le A₁ A₂
      _ ≤ Q_pre.length + Q_suf.length := Nat.add_le_add hcard1 hcard2
      _ = 2 := hlen
  have hex_mem : ∀ {S : Finset V}, x ∉ S → y ∉ S →
      (¬((∀ v ∈ Q_pre.support, v ∉ S) ∧ (∀ v ∈ Q_suf.support, v ∉ S))) →
      ∃ z ∈ S, z ∈ A := by
    intro S hxS hyS hnot
    by_cases hpre : ∀ v ∈ Q_pre.support, v ∉ S
    · have hsuf : ∃ z ∈ Q_suf.support, z ∈ S := by
        by_contra hc
        push Not at hc
        exact hnot ⟨hpre, hc⟩
      obtain ⟨z, hz_suf, hzS⟩ := hsuf
      refine ⟨z, hzS, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, ?_⟩)⟩
      · exact fun h ↦ hyS (h ▸ hzS)
      · exact List.mem_toFinset.mpr hz_suf
    · push Not at hpre
      obtain ⟨z, hz_pre, hzS⟩ := hpre
      refine ⟨z, hzS, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, ?_⟩)⟩
      · exact fun h ↦ hxS (h ▸ hzS)
      · exact List.mem_toFinset.mpr hz_pre
  obtain ⟨z₁, hz₁S, hz₁A⟩ := hex_mem hx1 hy1 (by tauto)
  obtain ⟨z₂, hz₂S, hz₂A⟩ := hex_mem hx2 hy2 (by tauto)
  obtain ⟨z₃, hz₃S, hz₃A⟩ := hex_mem hx3 hy3 (by tauto)
  have h12 : z₁ ≠ z₂ := fun h ↦ Finset.disjoint_left.mp hd12 hz₁S (h ▸ hz₂S)
  have h13 : z₁ ≠ z₃ := fun h ↦ Finset.disjoint_left.mp hd13 hz₁S (h ▸ hz₃S)
  have h23 : z₂ ≠ z₃ := fun h ↦ Finset.disjoint_left.mp hd23 hz₂S (h ▸ hz₃S)
  have hsub : ({z₁, z₂, z₃} : Finset V) ⊆ A := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h3 : ({z₁, z₂, z₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hle3 : 3 ≤ A.card := h3 ▸ Finset.card_le_card hsub
  omega

private lemma mem_tail_support_of_mem_support_ne {V : Type*} {G : SimpleGraph V} {u v z : V}
    (Q : G.Walk u v) (hz : z ∈ Q.support) (hzu : z ≠ u) : z ∈ Q.support.tail := by
  have hQnil : ¬Q.Nil := by
    intro h
    cases h
    rw [Walk.support_nil, List.mem_singleton] at hz
    exact hzu hz
  have hcons := congrArg Walk.support (Q.cons_tail_eq hQnil)
  rw [Walk.support_cons] at hcons
  have hmem : z ∈ u :: Q.tail.support := hcons ▸ hz
  have htl : z ∈ Q.tail.support := (List.mem_cons.mp hmem).resolve_left hzu
  have htail_eq : Q.tail.support = Q.support.tail := by
    have := congrArg List.tail hcons
    simpa using this
  exact htail_eq ▸ htl

private lemma reroute_forward_suspended_path {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y a b : V} (hxy : x ≠ y)
    {S₄ : Finset V} (W₄ : G.Walk x y) (hW₄len : W₄.length = 2 * ℓ - 3)
    (hS₄_sub : ∀ z ∈ S₄, z ∈ W₄.support.tail) (hy_in_W₄_tl : y ∈ W₄.support.tail)
    (hxS₄ : x ∉ S₄) (hyS₄ : y ∉ S₄)
    {S₁ S₂ S₃ : Finset V}
    (hS₁ : IsSuspendedDegTwoPath ℓ G x y S₁)
    (hS₂ : IsSuspendedDegTwoPath ℓ G x y S₂)
    (hS₃ : IsSuspendedDegTwoPath ℓ G x y S₃)
    (hd12 : Disjoint S₁ S₂) (hd13 : Disjoint S₁ S₃) (hd23 : Disjoint S₂ S₃)
    (hd14 : Disjoint S₁ S₄) (hd24 : Disjoint S₂ S₄) (hd34 : Disjoint S₃ S₄)
    (Q_pre : G.Walk a x) (Q_suf : G.Walk y b)
    (hQ : (Q_pre.append (W₄.append Q_suf)).IsPath)
    (hQlen : (Q_pre.append (W₄.append Q_suf)).length = 2 * ℓ - 1) :
    ∃ Q' : G.Walk a b, Q'.IsPath ∧ Q'.length = 2 * ℓ - 1 ∧ ∀ z ∈ Q'.support, z ∉ S₄ := by
  have hnodup_orig : (Q_pre.support ++ (W₄.support.tail ++ Q_suf.support.tail)).Nodup := by
    have h := hQ.support_nodup
    rwa [Walk.support_append, Walk.tail_support_append] at h
  obtain ⟨hnodup_pre, hnodup_rest, hdisj_pre_rest⟩ := List.nodup_append.mp hnodup_orig
  obtain ⟨_, hnodup_suf_tl, hdisj_W₄_suf⟩ := List.nodup_append.mp hnodup_rest
  have hpre_avoid_S₄ : ∀ z ∈ Q_pre.support, z ∉ S₄ := fun z hz hzS₄ ↦
    hdisj_pre_rest z hz z (List.mem_append_left _ (hS₄_sub z hzS₄)) rfl
  have hy_not_pre : y ∉ Q_pre.support := fun hy_pre ↦
    hdisj_pre_rest y hy_pre y (List.mem_append_left _ hy_in_W₄_tl) rfl
  have hy_not_suf_tl : y ∉ Q_suf.support.tail := fun hy_tl ↦
    hdisj_W₄_suf y hy_in_W₄_tl y hy_tl rfl
  have hsuf_avoid_S₄ : ∀ z ∈ Q_suf.support, z ∉ S₄ := by
    intro z hz hzS₄
    by_cases hzy : z = y
    · exact hyS₄ (hzy ▸ hzS₄)
    · exact hdisj_W₄_suf z (hS₄_sub z hzS₄) z (mem_tail_support_of_mem_support_ne Q_suf hz hzy) rfl
  have hlen_sum : Q_pre.length + Q_suf.length = 2 := by
    rw [Walk.length_append, Walk.length_append, hW₄len] at hQlen
    omega
  have hchoice := exists_disjoint_twin_of_length_add_eq_two Q_pre Q_suf hlen_sum
    hd12 hd13 hd23 hS₁.notMem_left hS₁.notMem_right hS₂.notMem_left hS₂.notMem_right
    hS₃.notMem_left hS₃.notMem_right
  have hbuild : ∀ {S' : Finset V}, IsSuspendedDegTwoPath ℓ G x y S' → Disjoint S' S₄ →
      (∀ v ∈ Q_pre.support, v ∉ S') → (∀ v ∈ Q_suf.support, v ∉ S') →
      ∃ Q' : G.Walk a b, Q'.IsPath ∧ Q'.length = 2 * ℓ - 1 ∧ ∀ z ∈ Q'.support, z ∉ S₄ := by
    intro S' hS' hd'4 hpre' hsuf'
    obtain ⟨u₀', u_end', p', hp', hlen', _, hxp', hyp', hxu₀', huy', rfl⟩ := hS'
    let W' : G.Walk x y := extendedSuspendedWalk p' hxu₀' huy'
    have hW' : W'.IsPath := isPath_extendedSuspendedWalk p' hp' hxy hxp' hyp' hxu₀' huy'
    have hW'len : W'.length = 2 * ℓ - 3 := by
      rw [length_extendedSuspendedWalk, hlen']
      omega
    have hW'_tl : W'.support.tail = p'.support ++ [y] := by
      rw [support_extendedSuspendedWalk]
      rfl
    have hW'_tl_nodup : (p'.support ++ [y]).Nodup := by
      have h := hW'.support_nodup
      rw [support_extendedSuspendedWalk, List.nodup_cons] at h
      exact h.2
    let Q' : G.Walk a b := Q_pre.append (W'.append Q_suf)
    refine ⟨Q', ?_, ?_, ?_⟩
    · refine Walk.IsPath.mk' ?_
      rw [Walk.support_append, Walk.tail_support_append, hW'_tl]
      refine List.nodup_append.mpr
        ⟨hnodup_pre, List.nodup_append.mpr ⟨hW'_tl_nodup, hnodup_suf_tl, ?_⟩, ?_⟩
      · intro u hu v hv heq
        subst heq
        have hu_suf : u ∈ Q_suf.support := List.tail_sublist _ |>.subset hv
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with hup' | rfl
        · exact hsuf' u hu_suf (List.mem_toFinset.mpr hup')
        · exact hy_not_suf_tl hv
      · intro u hu v hv heq
        subst heq
        rcases List.mem_append.mp hv with hvW | hvsuf
        · rw [List.mem_append, List.mem_singleton] at hvW
          rcases hvW with hvp' | rfl
          · exact hpre' u hu (List.mem_toFinset.mpr hvp')
          · exact hy_not_pre hu
        · exact hdisj_pre_rest u hu u (List.mem_append_right _ hvsuf) rfl
    · rw [Walk.length_append, Walk.length_append, hW'len]
      omega
    · intro z hz
      rw [Walk.mem_support_append_iff] at hz
      rcases hz with hz_pre | hz_rest
      · exact hpre_avoid_S₄ z hz_pre
      · rw [Walk.mem_support_append_iff] at hz_rest
        rcases hz_rest with hzW' | hzsuf
        · rw [support_extendedSuspendedWalk, List.mem_cons, List.mem_append,
            List.mem_singleton] at hzW'
          rcases hzW' with rfl | hzp' | rfl
          · exact hxS₄
          · exact Finset.disjoint_left.mp hd'4 (List.mem_toFinset.mpr hzp')
          · exact hyS₄
        · exact hsuf_avoid_S₄ z hzsuf
  rcases hchoice with ⟨hp1, hs1⟩ | ⟨hp2, hs2⟩ | ⟨hp3, hs3⟩
  · exact hbuild hS₁ hd14 hp1 hs1
  · exact hbuild hS₂ hd24 hp2 hs2
  · exact hbuild hS₃ hd34 hp3 hs3

private lemma isPath_induce {V : Type*} {G : SimpleGraph V} {U : Set V} {a b : V}
    (Q : G.Walk a b) (hQ : Q.IsPath) (hU : ∀ z ∈ Q.support, z ∈ U) :
    (Q.induce U hU).IsPath := by
  refine Walk.IsPath.mk' ?_
  have hmap := congrArg Walk.support (Q.map_induce (s := U) hU)
  rw [Walk.support_map] at hmap
  exact List.Nodup.of_map _ (hmap.symm ▸ hQ.support_nodup)

private lemma length_induce {V : Type*} {G : SimpleGraph V} {U : Set V} {a b : V}
    (Q : G.Walk a b) (hU : ∀ z ∈ Q.support, z ∈ U) :
    (Q.induce U hU).length = Q.length := by
  have hmap := congrArg Walk.length (Q.map_induce (s := U) hU)
  rwa [Walk.length_map] at hmap

/-- In a finite `C_{2ℓ}`-saturated graph (`4 ≤ ℓ`), if `S₁, S₂, S₃, S₄` are four pairwise disjoint
suspended degree-two `(2ℓ - 5)`-paths between `x` and `y`, then deleting `S₄` produces a
`C_{2ℓ}`-saturated induced subgraph `G.induce {v : V | v ∉ S₄}`. -/
theorem isSaturated_induce_compl_of_four_suspended_paths {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {x y : V} {S₁ S₂ S₃ S₄ : Finset V}
    (hS₁ : IsSuspendedDegTwoPath ℓ G x y S₁)
    (hS₂ : IsSuspendedDegTwoPath ℓ G x y S₂)
    (hS₃ : IsSuspendedDegTwoPath ℓ G x y S₃)
    (hS₄ : IsSuspendedDegTwoPath ℓ G x y S₄)
    (hd12 : Disjoint S₁ S₂) (hd13 : Disjoint S₁ S₃) (hd14 : Disjoint S₁ S₄)
    (hd23 : Disjoint S₂ S₃) (hd24 : Disjoint S₂ S₄) (hd34 : Disjoint S₃ S₄) :
    IsSaturated (cycleGraph (2 * ℓ)) (G.induce {v : V | v ∉ S₄}) := by
  let U : Set V := {v : V | v ∉ S₄}
  have hsat := (isSaturated_cycleGraph_iff (by omega : 3 ≤ 2 * ℓ)).mp hG
  refine (isSaturated_cycleGraph_iff (by omega : 3 ≤ 2 * ℓ)).mpr ⟨?_, ?_⟩
  · rintro ⟨f⟩
    exact hsat.1 ⟨(SimpleGraph.Embedding.induce U).toCopy.comp f⟩
  · intro a' b' hab' hnadj'
    have hab : a'.1 ≠ b'.1 := fun heq ↦ hab' (Subtype.ext heq)
    have hnadj : ¬G.Adj a'.1 b'.1 := hnadj'
    obtain ⟨Q, hQ, hQlen⟩ := hsat.2 hab hnadj
    by_cases hhit : ∃ z ∈ Q.support, z ∈ S₄
    · have hxy : x ≠ y := hS₄.ne_endpoints hℓ hG
      have hxS₄ : x ∉ S₄ := hS₄.notMem_left
      have hyS₄ : y ∉ S₄ := hS₄.notMem_right
      obtain ⟨u₀, u_end, p₄, hp₄, hlen₄, hdeg₄, hxp₄, hyp₄, hxu₀₄, huy₄, hS₄_eq⟩ := hS₄
      have hp₄nil : ¬p₄.Nil := fun h ↦ by have := h.length_eq_zero; omega
      let W₄ : G.Walk x y := extendedSuspendedWalk p₄ hxu₀₄ huy₄
      have hW₄len : W₄.length = 2 * ℓ - 3 := by
        rw [length_extendedSuspendedWalk, hlen₄]
        omega
      have hS₄_sub : ∀ z ∈ S₄, z ∈ W₄.support.tail := by
        intro z hz
        rw [hS₄_eq, List.mem_toFinset] at hz
        rw [support_extendedSuspendedWalk]
        exact List.mem_append_left _ hz
      have hy_in_W₄_tl : y ∈ W₄.support.tail := by
        rw [support_extendedSuspendedWalk]
        exact List.mem_append_right _ (List.mem_singleton_self y)
      have ha_not : a'.1 ∉ p₄.support := fun hm ↦
        a'.2 ((Finset.ext_iff.mp hS₄_eq a'.1).mpr (List.mem_toFinset.mpr hm))
      have hb_not : b'.1 ∉ p₄.support := fun hm ↦
        b'.2 ((Finset.ext_iff.mp hS₄_eq b'.1).mpr (List.mem_toFinset.mpr hm))
      have hhit' : ∃ z ∈ Q.support, z ∈ p₄.support.toFinset := by
        obtain ⟨z, hzQ, hzS⟩ := hhit
        exact ⟨z, hzQ, by rw [← hS₄_eq]; exact hzS⟩
      rcases forced_decomposition_of_meets_suspended_walk p₄ hp₄ hp₄nil hdeg₄ hxp₄ hyp₄
          hxu₀₄ huy₄ ha_not hb_not Q hQ hhit' with
          ⟨Q_pre, Q_suf, hQ_decomp⟩ | ⟨Q_pre, Q_suf, hQ_decomp⟩
      · obtain ⟨Q', hQ', hQ'len, hQ'avoid⟩ := reroute_forward_suspended_path hℓ hxy W₄ hW₄len
          hS₄_sub hy_in_W₄_tl hxS₄ hyS₄ hS₁ hS₂ hS₃ hd12 hd13 hd23 hd14 hd24 hd34 Q_pre Q_suf
          (hQ_decomp ▸ hQ) (hQ_decomp ▸ hQlen)
        exact ⟨Q'.induce U hQ'avoid, isPath_induce Q' hQ' hQ'avoid,
          (length_induce Q' hQ'avoid).trans hQ'len⟩
      · have hQ_rev_eq : Q.reverse = Q_suf.reverse.append (W₄.append Q_pre.reverse) := by
          rw [hQ_decomp, Walk.reverse_append, Walk.reverse_append, Walk.reverse_reverse,
            Walk.append_assoc]
        obtain ⟨R', hR', hR'len, hR'avoid⟩ := reroute_forward_suspended_path hℓ hxy W₄ hW₄len
          hS₄_sub hy_in_W₄_tl hxS₄ hyS₄ hS₁ hS₂ hS₃ hd12 hd13 hd23 hd14 hd24 hd34
          Q_suf.reverse Q_pre.reverse (hQ_rev_eq ▸ hQ.reverse)
          (by rw [← hQ_rev_eq, Walk.length_reverse, hQlen])
        let Q' : G.Walk a'.1 b'.1 := R'.reverse
        have hQ'avoid : ∀ z ∈ Q'.support, z ∈ U := fun z hz ↦ hR'avoid z (by simpa [Q'] using hz)
        exact ⟨Q'.induce U hQ'avoid, isPath_induce Q' hR'.reverse hQ'avoid,
          by rw [length_induce, Walk.length_reverse, hR'len]⟩
    · push Not at hhit
      exact ⟨Q.induce U hhit, isPath_induce Q hQ hhit, (length_induce Q hhit).trans hQlen⟩

/-- A finite simple graph `G` has bounded twin `(2ℓ - 5)`-paths when for every pair of vertices
`x, y` and every pairwise vertex-disjoint family `ℱ` of suspended degree-two `(2ℓ - 5)`-paths
between `x` and `y`, `ℱ.card ≤ 3`. -/
def HasBoundedTwinPaths (ℓ : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (x y : V) (ℱ : Finset (Finset V)),
    (ℱ : Set (Finset V)).PairwiseDisjoint id →
    (∀ S ∈ ℱ, IsSuspendedDegTwoPath ℓ G x y S) →
    ℱ.card ≤ 3

theorem hasBoundedTwinPaths_def (ℓ : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasBoundedTwinPaths ℓ G =
      (∀ (x y : V) (ℱ : Finset (Finset V)),
        (ℱ : Set (Finset V)).PairwiseDisjoint id →
        (∀ S ∈ ℱ, IsSuspendedDegTwoPath ℓ G x y S) →
        ℱ.card ≤ 3) := by rfl

@[simp, grind =]
theorem hasBoundedTwinPaths_iff {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    HasBoundedTwinPaths ℓ G ↔
      ∀ (x y : V) (ℱ : Finset (Finset V)),
        (ℱ : Set (Finset V)).PairwiseDisjoint id →
        (∀ S ∈ ℱ, IsSuspendedDegTwoPath ℓ G x y S) →
        ℱ.card ≤ 3 := by rfl

private lemma isSuspendedDegTwoPath_map_iso {ℓ : ℕ}
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) {x y : V₁} {S : Finset V₁}
    (hS : IsSuspendedDegTwoPath ℓ G₁ x y S) :
    IsSuspendedDegTwoPath ℓ G₂ (φ x) (φ y) (S.map φ.toEquiv.toEmbedding) := by
  obtain ⟨u₀, u_end, p, hp, hlen, hdeg, hxp, hyp, hxu₀, huy, rfl⟩ := hS
  let p' : G₂.Walk (φ u₀) (φ u_end) := p.map φ.toHom
  have hp' : p'.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_map]
    exact hp.support_nodup.map φ.injective
  refine ⟨φ u₀, φ u_end, p', hp', by simpa [p'] using hlen, ?_, ?_, ?_,
    φ.map_rel_iff.mpr hxu₀, φ.map_rel_iff.mpr huy, ?_⟩
  · intro z' hz'
    rw [Walk.support_map, List.mem_map] at hz'
    obtain ⟨z, hz, rfl⟩ := hz'
    change G₂.degree (φ z) = 2
    have hdeg_eq : G₂.degree (φ z) = G₁.degree z := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      exact (Fintype.card_congr (φ.mapNeighborSet z)).symm
    rw [hdeg_eq]
    exact hdeg z hz
  · rw [Walk.support_map, List.mem_map]
    rintro ⟨z, hz, hzx⟩
    exact hxp (φ.injective hzx ▸ hz)
  · rw [Walk.support_map, List.mem_map]
    rintro ⟨z, hz, hzy⟩
    exact hyp (φ.injective hzy ▸ hz)
  · ext w
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, p', Walk.support_map,
      List.mem_map]
    rfl

private lemma hasBoundedTwinPaths_of_iso {ℓ : ℕ}
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) (h₂ : HasBoundedTwinPaths ℓ G₂) :
    HasBoundedTwinPaths ℓ G₁ := by
  intro x y ℱ hdisj hpath
  let emb : Finset V₁ ↪ Finset V₂ :=
    ⟨fun S ↦ S.map φ.toEquiv.toEmbedding, Finset.map_injective _⟩
  let ℱ' : Finset (Finset V₂) := ℱ.map emb
  have hdisj' : (ℱ' : Set (Finset V₂)).PairwiseDisjoint id := by
    intro A hA B hB hne
    simp only [ℱ', Finset.coe_map, Set.mem_image] at hA hB
    obtain ⟨S_A, hSA, rfl⟩ := hA
    obtain ⟨S_B, hSB, rfl⟩ := hB
    have hneS : S_A ≠ S_B := fun h ↦ hne (congrArg emb h)
    refine Finset.disjoint_left.mpr fun w hwA hwB ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hwA
    obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hwB
    exact Finset.disjoint_left.mp (hdisj hSA hSB hneS) ha (φ.injective hab ▸ hb)
  have hpath' : ∀ S' ∈ ℱ', IsSuspendedDegTwoPath ℓ G₂ (φ x) (φ y) S' := by
    intro S' hS'
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hS'
    exact isSuspendedDegTwoPath_map_iso φ (hpath S hS)
  simpa [ℱ'] using h₂ (φ x) (φ y) ℱ' hdisj' hpath'

private lemma exists_fin_copy_of_hasBoundedTwinPaths {ℓ N : ℕ}
    {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (e : W ≃ Fin N) (hH : IsSaturated (cycleGraph (2 * ℓ)) H)
    (hbound : HasBoundedTwinPaths ℓ H) :
    ∃ (G' : SimpleGraph (Fin N)) (_ : DecidableRel G'.Adj),
      IsSaturated (cycleGraph (2 * ℓ)) G' ∧
      HasBoundedTwinPaths ℓ G' ∧
      G'.edgeFinset.card = H.edgeFinset.card := by
  classical
  let G' : SimpleGraph (Fin N) := H.comap e.symm
  let φ : G' ≃g H := SimpleGraph.Iso.comap e.symm H
  have hG'sat : IsSaturated (cycleGraph (2 * ℓ)) G' :=
    (SimpleGraph.Iso.isSaturated_iff' SimpleGraph.Iso.refl φ).mpr hH
  have hG'bound : HasBoundedTwinPaths ℓ G' := hasBoundedTwinPaths_of_iso φ hbound
  have hedge : G'.edgeFinset.card = H.edgeFinset.card := φ.card_edgeFinset_eq
  exact ⟨G', inferInstance, hG'sat, hG'bound, hedge⟩

private lemma exists_reduced_saturated_graph_aux {ℓ : ℕ} (hℓ : 14 ≤ ℓ) :
    ∀ (N : ℕ) {W : Type*} [Fintype W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = N → IsSaturated (cycleGraph (2 * ℓ)) H →
      ∃ (n' : ℕ) (G' : SimpleGraph (Fin n')) (_ : DecidableRel G'.Adj),
        n' ≤ N ∧
        IsSaturated (cycleGraph (2 * ℓ)) G' ∧
        HasBoundedTwinPaths ℓ G' ∧
        (G'.edgeFinset.card : ℝ) - (1 + alphaVal ℓ) * (n' : ℝ) =
          (H.edgeFinset.card : ℝ) - (1 + alphaVal ℓ) * (N : ℝ) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro W _ H _ hcardW hH
    by_cases hbound : HasBoundedTwinPaths ℓ H
    · have hc : Fintype.card W = Fintype.card (Fin N) := by rw [hcardW, Fintype.card_fin]
      obtain ⟨G', instG', hG'sat, hG'bound, hedge⟩ :=
        exists_fin_copy_of_hasBoundedTwinPaths H (Fintype.equivOfCardEq hc) hH hbound
      exact ⟨N, G', instG', le_rfl, hG'sat, hG'bound, by rw [hedge]⟩
    · rw [hasBoundedTwinPaths_iff] at hbound
      push Not at hbound
      obtain ⟨x, y, ℱ, hdisj, hpath, hgt⟩ := hbound
      obtain ⟨ℱ₄, hsub₄, hcard₄⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ ℱ.card)
      obtain ⟨S₄, T₃, hS₄_not, rfl, hcard₃⟩ := Finset.card_eq_succ.mp hcard₄
      obtain ⟨S₃, T₂, hS₃_not, rfl, hcard₂⟩ := Finset.card_eq_succ.mp hcard₃
      obtain ⟨S₂, T₁, hS₂_not, rfl, hcard₁⟩ := Finset.card_eq_succ.mp hcard₂
      obtain ⟨S₁, rfl⟩ := Finset.card_eq_one.mp hcard₁
      have hm1 : S₁ ∈ ℱ := hsub₄ (by simp)
      have hm2 : S₂ ∈ ℱ := hsub₄ (by simp)
      have hm3 : S₃ ∈ ℱ := hsub₄ (by simp)
      have hm4 : S₄ ∈ ℱ := hsub₄ (by simp)
      have hne12 : S₁ ≠ S₂ := fun h ↦ hS₂_not (by simp [h])
      have hne13 : S₁ ≠ S₃ := fun h ↦ hS₃_not (by simp [h])
      have hne14 : S₁ ≠ S₄ := fun h ↦ hS₄_not (by simp [h])
      have hne23 : S₂ ≠ S₃ := fun h ↦ hS₃_not (by simp [h])
      have hne24 : S₂ ≠ S₄ := fun h ↦ hS₄_not (by simp [h])
      have hne34 : S₃ ≠ S₄ := fun h ↦ hS₄_not (by simp [h])
      let H₁ := H.induce {v : W | v ∉ S₄}
      have hH₁sat : IsSaturated (cycleGraph (2 * ℓ)) H₁ :=
        isSaturated_induce_compl_of_four_suspended_paths (by omega : 4 ≤ ℓ) hH
          (hpath S₁ hm1) (hpath S₂ hm2) (hpath S₃ hm3) (hpath S₄ hm4)
          (hdisj hm1 hm2 hne12) (hdisj hm1 hm3 hne13) (hdisj hm1 hm4 hne14)
          (hdisj hm2 hm3 hne23) (hdisj hm2 hm4 hne24) (hdisj hm3 hm4 hne34)
      have hcardH₁ := card_compl_of_isSuspendedDegTwoPath (by omega : 3 ≤ ℓ) (hpath S₄ hm4)
      have hexcessH₁ := edge_excess_induce_compl_of_isSuspendedDegTwoPath (by omega : 4 ≤ ℓ)
        hH (hpath S₄ hm4)
      have hlt : Fintype.card {v : W // v ∉ S₄} < N := by omega
      obtain ⟨n', G', instG', hn', hG'sat, hG'bound, hexcess'⟩ :=
        ih (Fintype.card {v : W // v ∉ S₄}) hlt H₁ rfl hH₁sat
      refine ⟨n', G', instG', by omega, hG'sat, hG'bound, ?_⟩
      rw [hexcess', hexcessH₁, hcardW]

/-- For `14 ≤ ℓ`, every finite `C_{2ℓ}`-saturated graph `G` on `V` reduces to a `C_{2ℓ}`-saturated
graph `G'` on `Fin n'` (`n' ≤ Fintype.card V`) satisfying `HasBoundedTwinPaths ℓ G'` and
preserving the exact linear excess `|E| - (1 + α) |V|`. -/
theorem exists_reduced_saturated_graph {ℓ : ℕ} (hℓ : 14 ≤ ℓ)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) :
    ∃ (n' : ℕ) (G' : SimpleGraph (Fin n')) (_ : DecidableRel G'.Adj),
      n' ≤ Fintype.card V ∧
      IsSaturated (cycleGraph (2 * ℓ)) G' ∧
      HasBoundedTwinPaths ℓ G' ∧
      (G'.edgeFinset.card : ℝ) - (1 + alphaVal ℓ) * (n' : ℝ) =
        (G.edgeFinset.card : ℝ) - (1 + alphaVal ℓ) * (Fintype.card V : ℝ) := by
  classical
  exact exists_reduced_saturated_graph_aux hℓ (Fintype.card V) G rfl hG

/-- Under `HasBoundedTwinPaths ℓ G`, any family `I` of pairwise vertex-disjoint suspended
degree-two `(2ℓ - 5)`-paths from a common root `x` to anchors `anchor i` satisfies
`I.card ≤ 3 * (I.image anchor).card`. -/
theorem exists_distinct_anchors_of_hasBoundedTwinPaths {ℓ : ℕ}
    {V ι : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbound : HasBoundedTwinPaths ℓ G) {I : Finset ι} {S : ι → Finset V}
    (hdisj : (I : Set ι).PairwiseDisjoint S) (x : V) (anchor : ι → V)
    (hpath : ∀ i ∈ I, IsSuspendedDegTwoPath ℓ G x (anchor i) (S i)) :
    I.card ≤ 3 * (I.image anchor).card := by
  classical
  refine Finset.card_le_mul_card_image I 3 ?_
  intro y _
  let F_y : Finset ι := I.filter fun i ↦ anchor i = y
  let ℱ : Finset (Finset V) := F_y.image S
  have hinj : (F_y : Set ι).InjOn S := by
    intro i hi j hj heq
    by_contra hij
    have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
    have hjI : j ∈ I := (Finset.mem_filter.mp hj).1
    have hdisj_ij : Disjoint (S i) (S j) := hdisj hiI hjI hij
    rw [← heq, disjoint_self] at hdisj_ij
    exact (hpath i hiI).nonempty.ne_empty hdisj_ij
  have hcard_eq : ℱ.card = F_y.card := Finset.card_image_of_injOn hinj
  have hℱ_disj : (ℱ : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    have hij : i ≠ j := fun h ↦ hne (congrArg S h)
    exact hdisj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij
  have hℱ_path : ∀ A ∈ ℱ, IsSuspendedDegTwoPath ℓ G x y A := by
    intro A hA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hiI, rfl⟩ := Finset.mem_filter.mp hi
    exact hpath i hiI
  rw [← hcard_eq]
  exact hbound x y ℱ hℱ_disj hℱ_path

end Papers.arxiv_2506_09767

end
