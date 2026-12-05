module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav De, "A Tight Lower Bound on Cubic
   Vertices and Upper Bounds on Thin and Non-thin edges in Planar Braces", arXiv:2510.25188,
   https://arxiv.org/abs/2510.25188. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Brace
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card

/-!
# He–Lu Forest Structure of Nonthin Non-Cubic Edges and Thin-Edge Lower Bound

This module formalizes the cited structural theorems of He and Lu (2025) used in Koustav De
(`arXiv:2510.25188`, Sections 1 and 6.1) directly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Nonthin non-cubic subgraph**:
  `isAcyclic_nonthinNoncubicGraph` and `isAcyclic_nonthinNoncubicInducedGraph` prove that for
  any finite brace `G`, the graph spanned by the nonthin edges whose both endpoints have degree at
  least `4` is acyclic (a forest), via the combinatorial $S$-cut intersection inequality
  `|(Xᶜ ∩ Yᶜ) ∩ A| ≤ 1`, `(Xᶜ ∩ Yᶜ) ∩ B = ∅` (He–Lu Lemma 8) and the strict shore-growth cycle
  argument (He–Lu Lemma 9).
* **Thin-edge lower bound**:
  `two_mul_ncard_thinEdges_ge` and `ncard_thinEdges_ge_of_cubic_lt` prove that for any finite
  brace `G` on `6 ≤ |V(G)|` vertices with `n_3 = k |V(G)|` cubic vertices (`k < 0.4`), `G` has
  at least `(2 - 5 * k) / 2 * |V(G)| + 1` thin edges.
-/

public section

namespace Papers.arxiv_2510_25188

open SimpleGraph Set Function

section NonthinNoncubicForest

variable {V : Type*}

/-- Nonthin edges of `G` whose both endpoints have at least `4` neighbors. -/
def nonthinNoncubicEdgeSet (G : SimpleGraph V) : Set (Sym2 V) :=
  {e ∈ G.nonthinEdges | ∀ v ∈ e, 4 ≤ (G.neighborSet v).ncard}

/-- Unfolding characterization of `nonthinNoncubicEdgeSet`. -/
theorem nonthinNoncubicEdgeSet_def (G : SimpleGraph V) :
    nonthinNoncubicEdgeSet G = {e ∈ G.nonthinEdges | ∀ v ∈ e, 4 ≤ (G.neighborSet v).ncard} := by
  rfl

/-- Membership characterization for `nonthinNoncubicEdgeSet`. -/
@[simp]
theorem mem_nonthinNoncubicEdgeSet_iff {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ nonthinNoncubicEdgeSet G ↔
      e ∈ G.nonthinEdges ∧ ∀ v ∈ e, 4 ≤ (G.neighborSet v).ncard := by
  rfl

/-- `nonthinNoncubicEdgeSet G` is contained in `G.nonthinEdges`. -/
theorem nonthinNoncubicEdgeSet_subset_nonthinEdges (G : SimpleGraph V) :
    nonthinNoncubicEdgeSet G ⊆ G.nonthinEdges :=
  fun _ he ↦ he.1

/-- The simple graph on `V` spanned by `nonthinNoncubicEdgeSet G`. -/
def nonthinNoncubicGraph (G : SimpleGraph V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (nonthinNoncubicEdgeSet G)

/-- Unfolding characterization of `nonthinNoncubicGraph`. -/
theorem nonthinNoncubicGraph_def (G : SimpleGraph V) :
    nonthinNoncubicGraph G = SimpleGraph.fromEdgeSet (nonthinNoncubicEdgeSet G) := by
  rfl

/-- Adjacency characterization for `nonthinNoncubicGraph`. -/
@[simp]
theorem nonthinNoncubicGraph_adj {G : SimpleGraph V} {u v : V} :
    (nonthinNoncubicGraph G).Adj u v ↔
      s(u, v) ∈ G.nonthinEdges ∧ 4 ≤ (G.neighborSet u).ncard ∧ 4 ≤ (G.neighborSet v).ncard := by
  rw [nonthinNoncubicGraph_def, fromEdgeSet_adj, mem_nonthinNoncubicEdgeSet_iff]
  constructor
  · rintro ⟨⟨hnt, h4⟩, _⟩
    exact ⟨hnt, h4 u (Sym2.mem_mk_left u v), h4 v (Sym2.mem_mk_right u v)⟩
  · rintro ⟨hnt, hu4, hv4⟩
    have huv : u ≠ v := (G.mem_edgeSet.mp (G.nonthinEdges_subset_edgeSet hnt)).ne
    refine ⟨⟨hnt, fun w hw ↦ ?_⟩, huv⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption

/-- `nonthinNoncubicGraph G` is a subgraph of `G`. -/
theorem nonthinNoncubicGraph_le (G : SimpleGraph V) : nonthinNoncubicGraph G ≤ G := by
  intro u v huv
  rw [nonthinNoncubicGraph_adj] at huv
  exact G.mem_edgeSet.mp (G.nonthinEdges_subset_edgeSet huv.1)

/-- The edge set of `nonthinNoncubicGraph G` equals `nonthinNoncubicEdgeSet G`. -/
theorem edgeSet_nonthinNoncubicGraph (G : SimpleGraph V) :
    (nonthinNoncubicGraph G).edgeSet = nonthinNoncubicEdgeSet G := by
  rw [nonthinNoncubicGraph_def, edgeSet_fromEdgeSet, sdiff_eq_left]
  rw [Set.disjoint_left]
  intro e he hdiag
  exact G.not_isDiag_of_mem_edgeSet (G.nonthinEdges_subset_edgeSet he.1) hdiag

/-- Induced subgraph of `nonthinNoncubicGraph G` on the set of vertices of degree at least `4`. -/
def nonthinNoncubicInducedGraph (G : SimpleGraph V) :
    SimpleGraph {v : V // 4 ≤ (G.neighborSet v).ncard} :=
  (nonthinNoncubicGraph G).induce {v : V | 4 ≤ (G.neighborSet v).ncard}

/-- Adjacency characterization for `nonthinNoncubicInducedGraph`. -/
@[simp]
theorem nonthinNoncubicInducedGraph_adj {G : SimpleGraph V}
    {u v : {v : V // 4 ≤ (G.neighborSet v).ncard}} :
    (nonthinNoncubicInducedGraph G).Adj u v ↔
      G.Adj u.1 v.1 ∧ s(u.1, v.1) ∉ G.thinEdges := by
  change (nonthinNoncubicGraph G).Adj u.1 v.1 ↔ _
  rw [nonthinNoncubicGraph_adj, mem_nonthinEdges_iff, mem_edgeSet, mem_thinEdges_iff]
  exact ⟨fun ⟨⟨hadj, hnt⟩, _, _⟩ ↦ ⟨hadj, hnt⟩, fun ⟨hadj, hnt⟩ ↦ ⟨⟨hadj, hnt⟩, u.2, v.2⟩⟩

/-- Cardinality of the edge set of `nonthinNoncubicInducedGraph G` equals
`(nonthinNoncubicEdgeSet G).ncard`. -/
theorem ncard_edgeSet_nonthinNoncubicInducedGraph (G : SimpleGraph V) :
    (nonthinNoncubicInducedGraph G).edgeSet.ncard = (nonthinNoncubicEdgeSet G).ncard := by
  rw [← edgeSet_nonthinNoncubicGraph G, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let f : (nonthinNoncubicInducedGraph G).edgeSet → (nonthinNoncubicGraph G).edgeSet :=
    fun ⟨e, he⟩ ↦ ⟨Sym2.map Subtype.val e, by
      induction e using Sym2.ind with | _ a b =>
      exact he⟩
  have hinj : Injective f := by
    rintro ⟨e₁, _⟩ ⟨e₂, _⟩ heq
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq))
  have hsurj : Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    have hab := (nonthinNoncubicGraph G).mem_edgeSet.mp he
    rw [nonthinNoncubicGraph_adj] at hab
    refine ⟨⟨s(⟨a, hab.2.1⟩, ⟨b, hab.2.2⟩), ?_⟩, rfl⟩
    change (nonthinNoncubicGraph G).Adj a b
    exact nonthinNoncubicGraph_adj.mpr hab
  exact Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)

private lemma ncard_inter_add_compl' [Finite V] (X S : Set V) :
    (X ∩ S).ncard + (Xᶜ ∩ S).ncard = S.ncard := by
  have hd : Disjoint (X ∩ S) (Xᶜ ∩ S) :=
    disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
  rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    ← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]

private lemma ncard_inter_union_add_inter_inter' [Finite V] (X Y S : Set V) :
    (X ∩ S).ncard + (Y ∩ S).ncard = ((X ∪ Y) ∩ S).ncard + ((X ∩ Y) ∩ S).ncard := by
  have hU : (X ∩ S) ∪ (Y ∩ S) = (X ∪ Y) ∩ S := (Set.union_inter_distrib_right X Y S).symm
  have hI : (X ∩ S) ∩ (Y ∩ S) = (X ∩ Y) ∩ S := by
    ext z; simp only [Set.mem_inter_iff]; tauto
  rw [← hU, ← hI]
  exact (Set.ncard_union_add_ncard_inter (X ∩ S) (Y ∩ S) (Set.toFinite _) (Set.toFinite _)).symm

private lemma isSCut_compl_inter_compl_of_four_le [Finite V] {G : SimpleGraph V}
    {A B X Y : Set V} {u v₁ v₂ : V} (hG : G.IsBrace) (hbip : G.IsBipartiteWith A B)
    (huA : u ∈ A) (hv_ne : v₁ ≠ v₂) (hdeg : 4 ≤ (G.neighborSet u).ncard)
    (hX : G.IsSCut s(u, v₁) X) (hY : G.IsSCut s(u, v₂) Y) (huX : u ∈ X) (huY : u ∈ Y) :
    (Xᶜ ∩ Yᶜ) ∩ B = ∅ ∧ ((Xᶜ ∩ Yᶜ) ∩ A).ncard ≤ 1 := by
  have hv₁B : v₁ ∈ Xᶜ ∩ B := hX.mem_compl_inter_right hG hbip ⟨huX, huA⟩
  have hv₂B : v₂ ∈ Yᶜ ∩ B := hY.mem_compl_inter_right hG hbip ⟨huY, huA⟩
  have hXeq := hX.card_inter_and_cross_eq hG hbip ⟨huX, huA⟩
  have hYeq := hY.card_inter_and_cross_eq hG hbip ⟨huY, huA⟩
  have hv₁Y : v₁ ∈ Y ∩ B := by
    refine ⟨?_, hv₁B.2⟩
    by_contra hv₁Yc
    have hadj := (hY.adj_iff_eq_of_mem_inter hG hbip ⟨huY, huA⟩ ⟨huY, huA⟩
      ⟨hv₁Yc, hv₁B.2⟩).mp (G.mem_edgeSet.mp hX.edge_mem)
    exact hv_ne hadj.2
  have hv₂X : v₂ ∈ X ∩ B := by
    refine ⟨?_, hv₂B.2⟩
    by_contra hv₂Xc
    have hadj := (hX.adj_iff_eq_of_mem_inter hG hbip ⟨huX, huA⟩ ⟨huX, huA⟩
      ⟨hv₂Xc, hv₂B.2⟩).mp (G.mem_edgeSet.mp hY.edge_mem)
    exact hv_ne hadj.2.symm
  have hAB : A.ncard = B.ncard := hG.isMatchingCovered.ncard_left_eq_ncard_right hbip
  have hN_sub_compl : G.setNeighborSet ((Xᶜ ∩ Yᶜ) ∩ B) ⊆ (Xᶜ ∩ Yᶜ) ∩ A := by
    intro a ha
    obtain ⟨b, hb, hadj⟩ := (G.mem_setNeighborSet _ a).mp ha
    have haA : a ∈ A := hbip.symm.mem_of_mem_adj hb.2 hadj
    refine ⟨⟨fun haX ↦ ?_, fun haY ↦ ?_⟩, haA⟩
    · have hb_eq := (hX.adj_iff_eq_of_mem_inter hG hbip ⟨huX, huA⟩ ⟨haX, haA⟩
        ⟨hb.1.1, hb.2⟩).mp hadj.symm
      exact hb.1.2 (hb_eq.2 ▸ hv₁Y.1)
    · have hb_eq := (hY.adj_iff_eq_of_mem_inter hG hbip ⟨huY, huA⟩ ⟨haY, haA⟩
        ⟨hb.1.2, hb.2⟩).mp hadj.symm
      exact hb.1.1 (hb_eq.2 ▸ hv₂X.1)
  have hcompl_B_le : ((Xᶜ ∩ Yᶜ) ∩ B).ncard + 2 ≤ B.ncard := by
    have hpair_sub : ({v₁, v₂} : Set V) ⊆ (X ∪ Y) ∩ B := by
      intro z hz
      rcases hz with rfl | rfl
      · exact ⟨Or.inr hv₁Y.1, hv₁Y.2⟩
      · exact ⟨Or.inl hv₂X.1, hv₂X.2⟩
    have h2_le : 2 ≤ ((X ∪ Y) ∩ B).ncard := by
      simpa [Set.ncard_pair hv_ne] using Set.ncard_le_ncard hpair_sub
    have hcompl_eq : Xᶜ ∩ Yᶜ = (X ∪ Y)ᶜ := (Set.compl_union X Y).symm
    have hsumB := ncard_inter_add_compl' (X ∪ Y) B
    rw [← hcompl_eq] at hsumB
    omega
  have hX_A_le : (X ∩ A).ncard + 3 ≤ A.ncard := by
    have hsumA := ncard_inter_add_compl' X A
    have hsumB := ncard_inter_add_compl' X B
    have hdisj : Disjoint (Xᶜ ∩ A) (Xᶜ ∩ B) :=
      hbip.disjoint.mono Set.inter_subset_right Set.inter_subset_right
    have huniv : A ∪ B = Set.univ := hG.isMatchingCovered.bipartite_union_eq_univ hbip
    have hXc_eq : Xᶜ = (Xᶜ ∩ A) ∪ (Xᶜ ∩ B) := by
      rw [← Set.inter_union_distrib_left, huniv, Set.inter_univ]
    have hXc_ncard : Xᶜ.ncard = (Xᶜ ∩ A).ncard + (Xᶜ ∩ B).ncard :=
      (congrArg Set.ncard hXc_eq).trans (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _))
    have h4 := hX.four_le_ncard_compl
    have hX1 := hXeq.1
    omega
  have hXY_A_le : ((X ∩ Y) ∩ A).ncard + 2 ≤ A.ncard := by
    have hle := Set.ncard_le_ncard (s := (X ∩ Y) ∩ A) (t := X ∩ A)
      (Set.inter_subset_inter_left A Set.inter_subset_left)
    omega
  have hN_XY_sub : G.setNeighborSet ((X ∩ Y) ∩ A) ⊆ ((X ∩ Y) ∩ B) ∪ {v₁, v₂} := by
    intro b hb
    obtain ⟨a, ha, hadj⟩ := (G.mem_setNeighborSet _ b).mp hb
    have hbB : b ∈ B := hbip.mem_of_mem_adj ha.2 hadj
    by_cases hbX : b ∈ X
    · by_cases hbY : b ∈ Y
      · exact Or.inl ⟨⟨hbX, hbY⟩, hbB⟩
      · have h_eq := (hY.adj_iff_eq_of_mem_inter hG hbip ⟨huY, huA⟩ ⟨ha.1.2, ha.2⟩
          ⟨hbY, hbB⟩).mp hadj
        exact Or.inr (Or.inr h_eq.2)
    · have h_eq := (hX.adj_iff_eq_of_mem_inter hG hbip ⟨huX, huA⟩ ⟨ha.1.1, ha.2⟩
        ⟨hbX, hbB⟩).mp hadj
      exact Or.inr (Or.inl h_eq.2)
  have hXY_surplus : ((X ∩ Y) ∩ A).ncard + 1 ≤ ((X ∩ Y) ∩ B).ncard := by
    by_cases h1 : ((X ∩ Y) ∩ A).ncard = 1
    · have hu_mem : u ∈ (X ∩ Y) ∩ A := ⟨⟨huX, huY⟩, huA⟩
      have heq_sing : (X ∩ Y) ∩ A = {u} :=
        (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hu_mem)
          (by rw [Set.ncard_singleton, h1]) (Set.toFinite _)).symm
      rw [heq_sing, G.setNeighborSet_singleton u] at hN_XY_sub
      have hN_le : (G.neighborSet u).ncard ≤ (((X ∩ Y) ∩ B) ∪ {v₁, v₂}).ncard :=
        Set.ncard_le_ncard hN_XY_sub
      have hunion_le : (((X ∩ Y) ∩ B) ∪ {v₁, v₂}).ncard ≤
          ((X ∩ Y) ∩ B).ncard + ({v₁, v₂} : Set V).ncard := Set.ncard_union_le _ _
      rw [Set.ncard_pair hv_ne] at hunion_le
      omega
    · have hu_pos : 0 < ((X ∩ Y) ∩ A).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, ⟨huX, huY⟩, huA⟩
      have hge2 : 2 ≤ ((X ∩ Y) ∩ A).ncard := by omega
      let W' : Set V := ((X ∩ Y) ∩ A) \ {u}
      have hW'_ncard : W'.ncard = ((X ∩ Y) ∩ A).ncard - 1 := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (show u ∈ (X ∩ Y) ∩ A from
          ⟨⟨huX, huY⟩, huA⟩)), Set.ncard_singleton]
      have hN_W'_sub : G.setNeighborSet W' ⊆ (X ∩ Y) ∩ B := by
        intro b hb
        obtain ⟨a, ⟨ha, hane⟩, hadj⟩ := (G.mem_setNeighborSet W' b).mp hb
        have hbB : b ∈ B := hbip.mem_of_mem_adj ha.2 hadj
        refine ⟨⟨?_, ?_⟩, hbB⟩
        · by_contra hbX
          exact hane ((hX.adj_iff_eq_of_mem_inter hG hbip ⟨huX, huA⟩ ⟨ha.1.1, ha.2⟩
            ⟨hbX, hbB⟩).mp hadj).1
        · by_contra hbY
          exact hane ((hY.adj_iff_eq_of_mem_inter hG hbip ⟨huY, huA⟩ ⟨ha.1.2, ha.2⟩
            ⟨hbY, hbB⟩).mp hadj).1
      have hW'_subA : W' ⊆ A := Set.sdiff_subset.trans Set.inter_subset_right
      have hadd2 := hG.add_two_le_setNeighborSet_ncard hbip hW'_subA (by omega) (by omega)
      have hle_N := Set.ncard_le_ncard hN_W'_sub
      omega
  have hieA := ncard_inter_union_add_inter_inter' X Y A
  have hieB := ncard_inter_union_add_inter_inter' X Y B
  have hsumA := ncard_inter_add_compl' (X ∪ Y) A
  have hsumB := ncard_inter_add_compl' (X ∪ Y) B
  have hcompl_eq : Xᶜ ∩ Yᶜ = (X ∪ Y)ᶜ := (Set.compl_union X Y).symm
  rw [← hcompl_eq] at hsumA hsumB
  have hcompl_ineq : ((Xᶜ ∩ Yᶜ) ∩ A).ncard ≤ ((Xᶜ ∩ Yᶜ) ∩ B).ncard + 1 := by
    have hX1 := hXeq.1
    have hY1 := hYeq.1
    omega
  have hB0 : (Xᶜ ∩ Yᶜ) ∩ B = ∅ :=
    hG.inter_right_eq_empty_of_setNeighborSet_subset hbip hcompl_B_le hN_sub_compl hcompl_ineq
  refine ⟨hB0, ?_⟩
  rw [hB0, Set.ncard_empty, zero_add] at hcompl_ineq
  exact hcompl_ineq

private lemma scut_ncard_add_two_le_of_step [Finite V] {G : SimpleGraph V}
    {A B U W : Set V} {u v w : V} (hG : G.IsBrace) (hbip : G.IsBipartiteWith A B)
    (huA : u ∈ A) (hvB : v ∈ B) (huw : u ≠ w) (hdegv : 4 ≤ (G.neighborSet v).ncard)
    (hU : G.IsSCut s(u, v) U) (huU : u ∈ U) (hW : G.IsSCut s(v, w) W) (hvW : v ∈ W) :
    U.ncard + 2 ≤ W.ncard := by
  have hvUcB : v ∈ Uᶜ ∩ B := hU.mem_compl_inter_right hG hbip ⟨huU, huA⟩
  have hUeq := hU.card_inter_and_cross_eq hG hbip ⟨huU, huA⟩
  have hWeq := hW.card_inter_and_cross_eq hG hbip.symm ⟨hvW, hvB⟩
  have hU_compl_cut : G.IsSCut s(v, u) Uᶜ := by rw [Sym2.eq_swap]; exact hU.compl
  obtain ⟨_, hcard_le⟩ := isSCut_compl_inter_compl_of_four_le hG hbip.symm hvB huw hdegv
    hU_compl_cut hW hvUcB.1 hvW
  rw [compl_compl] at hcard_le
  have hpartU : (U ∩ B).ncard = ((U ∩ W) ∩ B).ncard + ((U ∩ Wᶜ) ∩ B).ncard := by
    have hd : Disjoint ((U ∩ W) ∩ B) ((U ∩ Wᶜ) ∩ B) :=
      disjoint_compl_right.mono (Set.inter_subset_left.trans Set.inter_subset_right)
        (Set.inter_subset_left.trans Set.inter_subset_right)
    have hunion : ((U ∩ W) ∩ B) ∪ ((U ∩ Wᶜ) ∩ B) = U ∩ B := by
      ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    rw [← hunion, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
  have hpartW : (W ∩ B).ncard = ((U ∩ W) ∩ B).ncard + ((W ∩ Uᶜ) ∩ B).ncard := by
    have hd : Disjoint ((U ∩ W) ∩ B) ((W ∩ Uᶜ) ∩ B) :=
      disjoint_compl_right.mono (Set.inter_subset_left.trans Set.inter_subset_left)
        (Set.inter_subset_left.trans Set.inter_subset_right)
    have hunion : ((U ∩ W) ∩ B) ∪ ((W ∩ Uᶜ) ∩ B) = W ∩ B := by
      ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    rw [← hunion, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
  have hv_mem : v ∈ (W ∩ Uᶜ) ∩ B := ⟨⟨hvW, hvUcB.1⟩, hvB⟩
  have hpos_WU : 1 ≤ ((W ∩ Uᶜ) ∩ B).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv_mem⟩
  have huniv := hG.isMatchingCovered.bipartite_union_eq_univ hbip
  have hsplit : ∀ S : Set V, S.ncard = (S ∩ A).ncard + (S ∩ B).ncard := fun S ↦ by
    have hd : Disjoint (S ∩ A) (S ∩ B) :=
      hbip.disjoint.mono Set.inter_subset_right Set.inter_subset_right
    have heq : S = (S ∩ A) ∪ (S ∩ B) := by
      rw [← Set.inter_union_distrib_left, huniv, Set.inter_univ]
    exact (congrArg Set.ncard heq).trans (Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _))
  have hU_tot := hsplit U
  have hW_tot := hsplit W
  have hU1 := hUeq.1
  have hW1 := hWeq.1
  omega

private lemma exists_scut_step [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hG : G.IsBrace) (hbip : G.IsBipartiteWith A B) {x y z : V}
    (hxy : (nonthinNoncubicGraph G).Adj x y) (hyz : (nonthinNoncubicGraph G).Adj y z)
    (hxz : x ≠ z) {U : Set V} (hU : G.IsSCut s(x, y) U) (hxU : x ∈ U) :
    ∃ W : Set V, G.IsSCut s(y, z) W ∧ y ∈ W ∧ U.ncard + 2 ≤ W.ncard := by
  have hyz_nt : s(y, z) ∈ G.nonthinEdges := (nonthinNoncubicGraph_adj.mp hyz).1
  have hdeg_y : 4 ≤ (G.neighborSet y).ncard := (nonthinNoncubicGraph_adj.mp hyz).2.1
  obtain ⟨W₀, hW₀⟩ := exists_isSCut_of_mem_nonthinEdges hyz_nt
  have hexW : ∃ W : Set V, G.IsSCut s(y, z) W ∧ y ∈ W := by
    by_cases hyW₀ : y ∈ W₀
    · exact ⟨W₀, hW₀, hyW₀⟩
    · exact ⟨W₀ᶜ, hW₀.compl, hyW₀⟩
  obtain ⟨W, hW, hyW⟩ := hexW
  have hxy_G : G.Adj x y := nonthinNoncubicGraph_le G hxy
  rcases hbip.mem_of_adj hxy_G with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
  · exact ⟨W, hW, hyW,
      scut_ncard_add_two_le_of_step hG hbip hxA hyB hxz hdeg_y hU hxU hW hyW⟩
  · exact ⟨W, hW, hyW,
      scut_ncard_add_two_le_of_step hG hbip.symm hxB hyA hxz hdeg_y hU hxU hW hyW⟩

private lemma list_isChain_ne_of_nodup {α : Type*} :
    ∀ {l : List α}, l.Nodup → List.IsChain (· ≠ ·) l
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | x :: y :: ys, hnodup => by
    rw [List.nodup_cons] at hnodup
    exact List.isChain_cons_cons.mpr
      ⟨fun hxy ↦ hnodup.1 (hxy ▸ List.mem_cons_self), list_isChain_ne_of_nodup hnodup.2⟩

private lemma exists_scut_walk [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hG : G.IsBrace) (hbip : G.IsBipartiteWith A B) :
    ∀ {a b : V} (q : (nonthinNoncubicGraph G).Walk a b) (hne : q.edges ≠ [])
      (prev : V), (nonthinNoncubicGraph G).Adj prev a →
      List.IsChain (· ≠ ·) (s(prev, a) :: q.edges) →
      ∀ {U : Set V}, G.IsSCut s(prev, a) U → prev ∈ U →
      ∃ pen : V, (nonthinNoncubicGraph G).Adj pen b ∧
        ∃ W : Set V, G.IsSCut s(pen, b) W ∧ pen ∈ W ∧ U.ncard + 2 ≤ W.ncard ∧
          s(pen, b) = q.edges.getLast hne
  | _, _, .nil, hne, _, _hp, _hchain, _, _, _ => (hne rfl).elim
  | a, b, .cons (v := c) hac q', _, prev, hp, hchain, U, hU, hprev => by
    have hne_edges : s(prev, a) ≠ s(a, c) := (List.isChain_cons_cons.mp hchain).1
    have hpc : prev ≠ c := fun h ↦ hne_edges (by subst h; rw [Sym2.eq_swap])
    obtain ⟨W₁, hW₁, haW₁, hle₁⟩ := exists_scut_step hG hbip hp hac hpc hU hprev
    cases q' with
    | nil =>
      refine ⟨a, hac, W₁, hW₁, haW₁, hle₁, rfl⟩
    | @cons _ d _ hcd q'' =>
      have hchain' : List.IsChain (· ≠ ·) (s(a, c) :: (Walk.cons hcd q'').edges) :=
        (List.isChain_cons.mp hchain).2
      obtain ⟨pen, hpen, W₂, hW₂, hpenW₂, hle₂, hlast⟩ :=
        exists_scut_walk hG hbip (Walk.cons hcd q'') (List.cons_ne_nil _ _)
          a hac hchain' hW₁ haW₁
      refine ⟨pen, hpen, W₂, hW₂, hpenW₂, by omega, ?_⟩
      simpa using hlast

private lemma no_scut_of_cycle_aux [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hG : G.IsBrace) (hbip : G.IsBipartiteWith A B) {v₀ v₁ : V}
    {h₀ : (nonthinNoncubicGraph G).Adj v₀ v₁} {q : (nonthinNoncubicGraph G).Walk v₁ v₀}
    (hc : (Walk.cons h₀ q).IsCycle) :
    ∀ k : ℕ, ∀ {U : Set V}, G.IsSCut s(v₀, v₁) U →
      v₀ ∈ U → Nat.card V - U.ncard ≤ k → False
  | k, U, hU, hv₀U, hk => by
    have hq_ne : q.edges ≠ [] := by
      cases q with
      | nil => exact (h₀.ne rfl).elim
      | cons _ _ => exact List.cons_ne_nil _ _
    have hnodup : (s(v₀, v₁) :: q.edges).Nodup := hc.isTrail.edges_nodup
    have hchain : List.IsChain (· ≠ ·) (s(v₀, v₁) :: q.edges) :=
      list_isChain_ne_of_nodup hnodup
    obtain ⟨pen, hpen, W, hW, hpenW, hle, hlast⟩ :=
      exists_scut_walk hG hbip q hq_ne v₀ h₀ hchain hU hv₀U
    have h_head_ne_last : s(pen, v₀) ≠ s(v₀, v₁) := by
      intro heq
      rw [hlast] at heq
      exact (List.nodup_cons.mp hnodup).1 (heq ▸ List.getLast_mem _)
    have hpen_ne_v₁ : pen ≠ v₁ := fun h ↦ h_head_ne_last (by subst h; rw [Sym2.eq_swap])
    obtain ⟨U', hU', hv₀U', hle'⟩ := exists_scut_step hG hbip hpen h₀ hpen_ne_v₁ hW hpenW
    have hU'_le : U'.ncard ≤ Nat.card V :=
      (Set.ncard_le_ncard (Set.subset_univ U')).trans_eq (Set.ncard_univ V)
    have hk_pos : 0 < k := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    exact no_scut_of_cycle_aux hG hbip hc m hU' hv₀U' (by omega)

/-- **He–Lu Nonthin Non-Cubic Forest Theorem**: for any finite brace `G`, the graph spanned by
the nonthin edges with both endpoints of degree at least `4` is acyclic (a forest). -/
theorem isAcyclic_nonthinNoncubicGraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsBrace) : (nonthinNoncubicGraph G).IsAcyclic := by
  rw [isAcyclic_iff_forall_not_isCycle]
  intro v₀ c hc
  obtain ⟨A, B, hbip⟩ := hG.isBipartite.exists_isBipartiteWith
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ v₁ _ h₀ q =>
    have h0_nt : s(v₀, v₁) ∈ G.nonthinEdges := (nonthinNoncubicGraph_adj.mp h₀).1
    obtain ⟨U₀, hU₀⟩ := exists_isSCut_of_mem_nonthinEdges h0_nt
    have hexU : ∃ U : Set V, G.IsSCut s(v₀, v₁) U ∧ v₀ ∈ U := by
      by_cases hvU : v₀ ∈ U₀
      · exact ⟨U₀, hU₀, hvU⟩
      · exact ⟨U₀ᶜ, hU₀.compl, hvU⟩
    obtain ⟨U, hU, hv₀U⟩ := hexU
    exact no_scut_of_cycle_aux hG hbip hc (Nat.card V) hU hv₀U (Nat.sub_le _ _)

/-- Induced-subgraph version of `isAcyclic_nonthinNoncubicGraph` on the vertex set
`{v : V | 4 ≤ (G.neighborSet v).ncard}`. -/
theorem isAcyclic_nonthinNoncubicInducedGraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsBrace) : (nonthinNoncubicInducedGraph G).IsAcyclic :=
  (isAcyclic_nonthinNoncubicGraph hG).induce _

end NonthinNoncubicForest

section HeLuThinEdgeBound

variable {V : Type*}

private lemma ncard_nonthin_incident_cubic_le [Finite V] {G : SimpleGraph V} :
    {e ∈ G.nonthinEdges | ∃ v ∈ e, v ∈ G.cubicVertices}.ncard ≤
      3 * G.cubicVertices.ncard := by
  classical
  let _ := Fintype.ofFinite V
  let E₃ : Finset (Sym2 V) :=
    (G.cubicVertices.toFinset).biUnion fun v ↦ (G.neighborFinset v).image fun w ↦ s(v, w)
  have hsub : {e ∈ G.nonthinEdges | ∃ v ∈ e, v ∈ G.cubicVertices} ⊆ (E₃ : Set (Sym2 V)) := by
    intro e ⟨he_nt, v, hve, hv3⟩
    have heG : e ∈ G.edgeSet := G.nonthinEdges_subset_edgeSet he_nt
    induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := G.mem_edgeSet.mp heG
    rw [Finset.mem_coe, Finset.mem_biUnion]
    rcases Sym2.mem_iff.mp hve with hva | hvb
    · subst hva
      exact ⟨v, Set.mem_toFinset.mpr hv3,
        Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset v b).mpr hadj, rfl⟩⟩
    · subst hvb
      exact ⟨v, Set.mem_toFinset.mpr hv3,
        Finset.mem_image.mpr ⟨a, (G.mem_neighborFinset v a).mpr hadj.symm, Sym2.eq_swap⟩⟩
  have hle_E₃ : {e ∈ G.nonthinEdges | ∃ v ∈ e, v ∈ G.cubicVertices}.ncard ≤ E₃.card :=
    (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_coe_finset E₃)
  have hE₃_le : E₃.card ≤ 3 * G.cubicVertices.ncard := by
    calc E₃.card
        ≤ ∑ v ∈ G.cubicVertices.toFinset, ((G.neighborFinset v).image fun w ↦ s(v, w)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ v ∈ G.cubicVertices.toFinset, (G.neighborFinset v).card :=
          Finset.sum_le_sum fun v _ ↦ Finset.card_image_le
      _ = ∑ _ ∈ G.cubicVertices.toFinset, 3 := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [G.card_neighborFinset_eq_degree]
          exact mem_cubicVertices_iff_degree.mp (Set.mem_toFinset.mp hv)
      _ = 3 * G.cubicVertices.toFinset.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 3 * G.cubicVertices.ncard := by rw [Set.ncard_eq_toFinset_card']
  omega

private lemma degree_sum_brace_ge [Finite V] {G : SimpleGraph V} (hG : G.IsBrace)
    (h6 : 6 ≤ Nat.card V) :
    4 * Nat.card V ≤ 2 * G.edgeSet.ncard + G.cubicVertices.ncard := by
  classical
  let _ := Fintype.ofFinite V
  have h2m : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hE_eq : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, G.coe_edgeFinset]
  have hdisj : Disjoint G.cubicVertices.toFinset G.nonCubicVertices.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Set.disjoint_left.mp G.disjoint_cubicVertices_nonCubicVertices)
      (Set.mem_toFinset.mp hv1) (Set.mem_toFinset.mp hv2)
  have huniv : G.cubicVertices.toFinset ∪ G.nonCubicVertices.toFinset = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
    have hmem : v ∈ G.cubicVertices ∪ G.nonCubicVertices := by
      rw [G.cubicVertices_union_nonCubicVertices]; trivial
    exact hmem
  have hsplit : ∑ v : V, G.degree v =
      (∑ v ∈ G.cubicVertices.toFinset, G.degree v) +
        (∑ v ∈ G.nonCubicVertices.toFinset, G.degree v) := by
    rw [← Finset.sum_union hdisj, huniv]
  have h3_sum : ∑ v ∈ G.cubicVertices.toFinset, G.degree v = 3 * G.cubicVertices.ncard := by
    have hcon : ∑ v ∈ G.cubicVertices.toFinset, G.degree v =
        ∑ _ ∈ G.cubicVertices.toFinset, 3 :=
      Finset.sum_congr rfl fun v hv ↦ mem_cubicVertices_iff_degree.mp (Set.mem_toFinset.mp hv)
    rw [hcon, Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
  have h4_sum : 4 * G.nonCubicVertices.ncard ≤ ∑ v ∈ G.nonCubicVertices.toFinset, G.degree v := by
    calc 4 * G.nonCubicVertices.ncard
        = ∑ _ ∈ G.nonCubicVertices.toFinset, 4 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
      _ ≤ ∑ v ∈ G.nonCubicVertices.toFinset, G.degree v :=
          Finset.sum_le_sum fun v hv ↦
            (hG.mem_nonCubicVertices_iff_four_le_degree h6).mp (Set.mem_toFinset.mp hv)
  have hV_part := G.ncard_cubicVertices_add_ncard_nonCubicVertices
  omega

/-- Integer/natural form of the He–Lu thin-edge lower bound for finite braces on `6 ≤ |V|`
vertices with at least one non-cubic vertex:
`2 * |V| + 2 ≤ 2 * |E_T(G)| + 5 * n_3`. -/
theorem two_mul_ncard_thinEdges_ge [Finite V] {G : SimpleGraph V} (hG : G.IsBrace)
    (h6 : 6 ≤ Nat.card V) (hS1 : G.nonCubicVertices.Nonempty) :
    2 * Nat.card V + 2 ≤ 2 * G.thinEdges.ncard + 5 * G.cubicVertices.ncard := by
  have hS1_sub : {v : V | 4 ≤ (G.neighborSet v).ncard} = G.nonCubicVertices := by
    ext v
    exact (hG.mem_nonCubicVertices_iff_four_le h6).symm
  have hne_sub : Nonempty {v : V // 4 ≤ (G.neighborSet v).ncard} := by
    obtain ⟨v, hv⟩ := hS1
    exact ⟨⟨v, (hG.mem_nonCubicVertices_iff_four_le h6).mp hv⟩⟩
  have hcard_sub : Nat.card {v : V // 4 ≤ (G.neighborSet v).ncard} = G.nonCubicVertices.ncard := by
    change Nat.card ↥{v : V | 4 ≤ (G.neighborSet v).ncard} = G.nonCubicVertices.ncard
    rw [Nat.card_coe_set_eq, hS1_sub]
  have hforest := (isAcyclic_nonthinNoncubicInducedGraph hG).ncard_edgeSet_add_one_le_card
  rw [ncard_edgeSet_nonthinNoncubicInducedGraph, hcard_sub] at hforest
  have hcov : G.nonthinEdges ⊆
      nonthinNoncubicEdgeSet G ∪ {e ∈ G.nonthinEdges | ∃ v ∈ e, v ∈ G.cubicVertices} := by
    intro e he
    by_cases h4 : ∀ v ∈ e, 4 ≤ (G.neighborSet v).ncard
    · exact Or.inl ⟨he, h4⟩
    · push Not at h4
      obtain ⟨v, hve, hv_lt⟩ := h4
      have hv3 : v ∈ G.cubicVertices := by
        have h3 := hG.three_le_ncard_neighborSet h6 v
        rw [mem_cubicVertices_iff]
        omega
      exact Or.inr ⟨he, v, hve, hv3⟩
  have hnt_le : G.nonthinEdges.ncard ≤
      (nonthinNoncubicEdgeSet G).ncard +
        {e ∈ G.nonthinEdges | ∃ v ∈ e, v ∈ G.cubicVertices}.ncard :=
    (Set.ncard_le_ncard hcov).trans (Set.ncard_union_le _ _)
  have hnt3 := ncard_nonthin_incident_cubic_le (G := G)
  have hdeg := degree_sum_brace_ge hG h6
  have hE_part := G.ncard_thinEdges_add_ncard_nonthinEdges
  have hV_part := G.ncard_cubicVertices_add_ncard_nonCubicVertices
  omega

/-- **He–Lu Thin-Edge Lower Bound**: let `G` be a finite brace on at least six vertices with
`n_3 = k * |V(G)|` cubic vertices and `k < 0.4`. Then `G` contains at least
`((2 - 5 * k) / 2) * |V(G)| + 1` thin edges. -/
theorem ncard_thinEdges_ge_of_cubic_lt [Finite V] {G : SimpleGraph V} (hG : G.IsBrace)
    (h6 : 6 ≤ Nat.card V) {k : ℝ}
    (hk_eq : (G.cubicVertices.ncard : ℝ) = k * (Nat.card V : ℝ)) (hk_lt : k < 0.4) :
    (2 - 5 * k) / 2 * (Nat.card V : ℝ) + 1 ≤ (G.thinEdges.ncard : ℝ) := by
  have hV_pos : (0 : ℝ) < (Nat.card V : ℝ) := by positivity
  have hn3_lt : G.cubicVertices.ncard < Nat.card V := by
    have hreal : (G.cubicVertices.ncard : ℝ) < (Nat.card V : ℝ) := by nlinarith
    exact_mod_cast hreal
  have hV_part := G.ncard_cubicVertices_add_ncard_nonCubicVertices
  have hS1 : G.nonCubicVertices.Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  have hnat := two_mul_ncard_thinEdges_ge hG h6 hS1
  have hreal : 2 * (Nat.card V : ℝ) + 2 ≤
      2 * (G.thinEdges.ncard : ℝ) + 5 * (G.cubicVertices.ncard : ℝ) := by
    exact_mod_cast hnat
  rw [hk_eq] at hreal
  linarith

end HeLuThinEdgeBound

end Papers.arxiv_2510_25188
