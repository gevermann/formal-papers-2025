module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ma, Junqing Cai, "Fan's condition for
   completely independent spanning trees", arXiv:2502.11522v1, https://arxiv.org/abs/2502.11522v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11522.ArakiEquivalence
public import Papers.arxiv_2502_11522.Section3Setup

/-!
# Case 2 (`|M| ≥ 3`): Vertex-Cut Structure, Empty `D`, and Empty `Y`

This module formalizes the first half of Section 3, Case 2 ($|M| \ge 3$) of Ma and Cai's proof of
Fan's distance-two degree-sum condition for two completely independent spanning trees under
standard Lean axioms. Given an extremal distance-two pair $(x, y)$ with common neighborhood
$M = N(x) \cap N(y)$, we prove that $G$ is $|M|$-vertex-connected, that any $|M|$-vertex cut
containing both $x$ and $y$ yields a $2$-CIST-partition and hence two CISTs, and that $G$ admits a
$2$-CIST-partition (and two CISTs) whenever $D = \varnothing$ or $Y = \varnothing$.

## Main declarations

* `Papers.arxiv_2502_11522.isVertexConnected_card_partM`: for an extremal distance-two pair
  $(x, y)$ in a connected graph $G$, $G$ is $|M|$-vertex-connected.
* `Papers.arxiv_2502_11522.hasCISTPartition_two_of_cut_card_partM`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_eq_card_partM_cut`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_cut_card_partM`: any vertex cut $U$ of cardinality
  $|M|$ (or at most $|M|$) containing both $x$ and $y$ yields a $2$-CIST-partition and two CISTs.
* `Papers.arxiv_2502_11522.hasCISTPartition_two_of_partD_eq_empty`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_partD_eq_empty`: when $|M| \ge 3$ and
  $D = \varnothing$, $G$ admits a $2$-CIST-partition and two CISTs.
* `Papers.arxiv_2502_11522.hasCISTPartition_two_of_partY_eq_empty`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_partY_eq_empty`: when $D \ne \varnothing$ and
  $Y = \varnothing$ under $\mu_2(G) \ge |V(G)| \ge 7$, $G$ admits a $2$-CIST-partition and two
  CISTs.

## Source correspondence

* Claim 3.5(i): `Papers.arxiv_2502_11522.isVertexConnected_card_partM`.
* Claim 3.5(ii):
  `Papers.arxiv_2502_11522.hasCISTPartition_two_of_cut_card_partM`,
  `Papers.arxiv_2502_11522.hasCISTPartition_two_of_cut_le_card_partM`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_eq_card_partM_cut`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_cut_card_partM`.
* Section 3, Case 2, branch $D = \varnothing$:
  `Papers.arxiv_2502_11522.hasCISTPartition_two_of_partD_eq_empty`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_partD_eq_empty`.
* Section 3, Case 2, Subcase 2.1 ($D \ne \varnothing$ and $Y = \varnothing$):
  `Papers.arxiv_2502_11522.hasCISTPartition_two_of_partY_eq_empty`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_partY_eq_empty`.
* Source: Jie Ma and Junqing Cai, *Fan's condition for completely independent spanning trees*,
  `arXiv:2502.11522v1`.

## Formalization Notes

None.
-/

public section

open Finset Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Shared induced-reachability and bipartite-cut helpers -/

private lemma card_partM_add_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hne : x ≠ y) :
    (partM G x y).card + 2 ≤ Fintype.card V := by
  have hle := Finset.card_le_card (Finset.subset_univ ({x, y} ∪ partM G x y))
  rw [Finset.card_union_of_disjoint (disjoint_pair_partM G x y), Finset.card_pair hne,
    Finset.card_univ] at hle; omega

private lemma preconnected_induce_compl_empty {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) : (G.induce ((∅ : Finset V) : Set V)ᶜ).Preconnected :=
  fun ⟨a, _⟩ ⟨b, _⟩ => let ⟨p⟩ := hconn.preconnected a b; ⟨p.induce _ fun _ _ => by simp⟩

private lemma induce_finset_connected_of_star {V : Type*} {G : SimpleGraph V}
    (S : Set V) {c : V} (hc : c ∈ S) (hadj : ∀ z ∈ S, z ≠ c → G.Adj c z) :
    (G.induce S).Connected :=
  (connected_iff_exists_forall_reachable _).mpr ⟨⟨c, hc⟩, fun ⟨z, hz⟩ => by
    rcases eq_or_ne z c with rfl | hzc
    exacts [Reachable.rfl, Adj.reachable (by simpa using hadj z hz hzc)]⟩

/-- Transports reachability in `G.induce S` along equality of underlying vertices. -/
theorem reachable_induce_of_val_eq {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u z : ↥S} {w : V} (hw : z.1 = w) (hw_mem : w ∈ S)
    (hr : (G.induce S).Reachable u ⟨w, hw_mem⟩) :
    (G.induce S).Reachable u z :=
  ((Subtype.ext hw : z = ⟨w, hw_mem⟩)).symm ▸ hr

private lemma bip_reach_of_val {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {u z : ↥(A ∪ B)} {w : V} (hw : z.1 = w) (hw_mem : w ∈ A ∪ B)
    (hr : (bipartiteCutGraph G A B).Reachable u ⟨w, hw_mem⟩) :
    (bipartiteCutGraph G A B).Reachable u z :=
  ((Subtype.ext hw : z = ⟨w, hw_mem⟩)).symm ▸ hr

/-- An edge of `G` from `u ∈ A` to `v ∈ B` gives an edge in `bipartiteCutGraph G A B`. -/
theorem bipartiteCutGraph_adj_left {V : Type*} {G : SimpleGraph V} {A B : Set V} {u v : V}
    (hu : u ∈ A) (hv : v ∈ B) (h : G.Adj u v) :
    (bipartiteCutGraph G A B).Adj ⟨u, Set.mem_union_left B hu⟩ ⟨v, Set.mem_union_right A hv⟩ :=
  (bipartiteCutGraph_adj _ _).mpr ⟨h, .inl ⟨hu, hv⟩⟩

/-- An edge of `G` from `u ∈ B` to `v ∈ A` gives an edge in `bipartiteCutGraph G A B`. -/
theorem bipartiteCutGraph_adj_right {V : Type*} {G : SimpleGraph V} {A B : Set V} {u v : V}
    (hu : u ∈ B) (hv : v ∈ A) (h : G.Adj u v) :
    (bipartiteCutGraph G A B).Adj ⟨u, Set.mem_union_right A hu⟩ ⟨v, Set.mem_union_left B hv⟩ :=
  (bipartiteCutGraph_adj _ _).mpr ⟨h, .inr ⟨hu, hv⟩⟩

private lemma bip_connected_and_fourCycle_of_pair {V : Type*} {G : SimpleGraph V}
    {a b : V} (hab : a ≠ b) {B : Set V} (hdisj : Disjoint ({a, b} : Set V) B)
    (hadj : ∀ z ∈ B, G.Adj a z ∧ G.Adj b z) {c d : V} (hc : c ∈ B) (hd : d ∈ B) (hcd : c ≠ d) :
    (bipartiteCutGraph G {a, b} B).Connected ∧
      ∃ z : ↥({a, b} ∪ B : Set V), ∃ p : (bipartiteCutGraph G {a, b} B).Walk z z, p.IsCycle := by
  let BG := bipartiteCutGraph G {a, b} B
  have ha : a ∈ ({a, b} : Set V) := Or.inl rfl
  have hb : b ∈ ({a, b} : Set V) := Or.inr rfl
  let aB : ↥({a, b} ∪ B : Set V) := ⟨a, Set.mem_union_left B ha⟩
  have rac : BG.Reachable aB ⟨c, Set.mem_union_right {a, b} hc⟩ :=
    (bipartiteCutGraph_adj_left ha hc (hadj c hc).1).reachable
  obtain ⟨p, hp⟩ := exists_fourCycle_bipartiteCutGraph hdisj ha hb hab hc hd hcd
    (hadj c hc).1 (hadj c hc).2.symm (hadj d hd).2 (hadj d hd).1.symm
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨aB, fun ⟨z, hz⟩ => ?_⟩, ⟨aB, p, hp⟩⟩
  have hz' := hz
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
  rcases hz' with (hza | hzb) | hzB
  · exact bip_reach_of_val hza (Set.mem_union_left B ha) Reachable.rfl
  · exact bip_reach_of_val hzb (Set.mem_union_left B hb)
      (rac.trans (bipartiteCutGraph_adj_right hc hb (hadj c hc).2.symm).reachable)
  · exact (bipartiteCutGraph_adj_left ha hzB (hadj z hzB).1).reachable

/-- If `x` and `y` lie in `V₁` and belong to the same component `C` of `bipartiteCutGraph G V₁ V₂`,
then every vertex `z ∈ V₂` belonging to `partX G x y`, `partM G x y`, or `partY G x y` also belongs
to `C`. -/
theorem mem_supp_bipartiteCutGraph_of_mem_part {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {V₁ V₂ : Set V}
    (hxV₁ : x ∈ V₁) (hyV₁ : y ∈ V₁) {C : (bipartiteCutGraph G V₁ V₂).ConnectedComponent}
    (hxC : (⟨x, Set.mem_union_left V₂ hxV₁⟩ : ↥(V₁ ∪ V₂)) ∈ C.supp)
    (hyC : (⟨y, Set.mem_union_left V₂ hyV₁⟩ : ↥(V₁ ∪ V₂)) ∈ C.supp) {z : V} (hzV₂ : z ∈ V₂)
    (hpart : z ∈ partX G x y ∨ z ∈ partM G x y ∨ z ∈ partY G x y) :
    (⟨z, Set.mem_union_right V₁ hzV₂⟩ : ↥(V₁ ∪ V₂)) ∈ C.supp := by
  rcases hpart with hzX | hzM | hzY
  · exact C.mem_supp_of_adj_mem_supp hxC
      (bipartiteCutGraph_adj_left hxV₁ hzV₂ (mem_partX.mp hzX).1)
  · exact C.mem_supp_of_adj_mem_supp hxC
      (bipartiteCutGraph_adj_left hxV₁ hzV₂ (mem_partM.mp hzM).1)
  · exact C.mem_supp_of_adj_mem_supp hyC
      (bipartiteCutGraph_adj_left hyV₁ hzV₂ (mem_partY.mp hzY).1)

/-- If `V₁` and `V₂` are disjoint, `x, y ∈ V₁` lie in the same component `C` of
`bipartiteCutGraph G V₁ V₂`, and `z ∈ V₂` does not lie in `C`, then `z ∈ partD G x y`. -/
theorem mem_partD_of_not_mem_supp_bipartiteCutGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂)
    (hxV₁ : x ∈ V₁) (hyV₁ : y ∈ V₁) {C : (bipartiteCutGraph G V₁ V₂).ConnectedComponent}
    (hxC : (⟨x, Set.mem_union_left V₂ hxV₁⟩ : ↥(V₁ ∪ V₂)) ∈ C.supp)
    (hyC : (⟨y, Set.mem_union_left V₂ hyV₁⟩ : ↥(V₁ ∪ V₂)) ∈ C.supp) {z : V} (hzV₂ : z ∈ V₂)
    (hz_nC : (⟨z, Set.mem_union_right V₁ hzV₂⟩ : ↥(V₁ ∪ V₂)) ∉ C.supp) :
    z ∈ partD G x y := by
  rcases eq_or_mem_part G x y z with rfl | rfl | hzM | hzX | hzY | hzD
  · exact ((Set.disjoint_left.mp hdisj) hxV₁ hzV₂).elim
  · exact ((Set.disjoint_left.mp hdisj) hyV₁ hzV₂).elim
  · exact (hz_nC (mem_supp_bipartiteCutGraph_of_mem_part
      hxV₁ hyV₁ hxC hyC hzV₂ (.inr (.inl hzM)))).elim
  · exact (hz_nC (mem_supp_bipartiteCutGraph_of_mem_part
      hxV₁ hyV₁ hxC hyC hzV₂ (.inl hzX))).elim
  · exact (hz_nC (mem_supp_bipartiteCutGraph_of_mem_part
      hxV₁ hyV₁ hxC hyC hzV₂ (.inr (.inr hzY)))).elim
  · exact hzD

private lemma exists_pair_sdiff_of_four_le {V : Type*} [DecidableEq V] {A : Finset V}
    (hA : 4 ≤ A.card) {u₁ u₂ : V} :
    ∃ u₃ ∈ A, u₃ ∉ ({u₁, u₂} : Finset V) ∧ ∃ u₄ ∈ A, u₄ ∉ ({u₁, u₂} : Finset V) ∧ u₃ ≠ u₄ := by
  have hs := Finset.card_sdiff_add_card_inter A ({u₁, u₂} : Finset V)
  have hinter : (A ∩ ({u₁, u₂} : Finset V)).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
  obtain ⟨u₃, hu₃, u₄, hu₄, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (A \ {u₁, u₂}).card)
  rw [Finset.mem_sdiff] at hu₃ hu₄
  exact ⟨u₃, hu₃.1, hu₃.2, u₄, hu₄.1, hu₄.2, hne⟩

/-! ### `|M|`-vertex-connectivity and `|M|`-cuts containing `x` and `y` -/

/-- For an extremal distance-two pair `(x, y)` in a finite connected graph `G`, `G` is
`|(partM G x y)|`-vertex-connected. -/
theorem isVertexConnected_card_partM {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {x y : V}
    (hxy : IsExtremalDistTwoPair G x y) :
    G.IsVertexConnected (partM G x y).card := by
  classical
  have hm_lt : (partM G x y).card + 1 ≤ Fintype.card V := by
    have := card_partM_add_two_le (G := G) hxy.ne; omega
  refine isVertexConnected_iff.mpr
    ⟨by rw [ENat.card_eq_coe_fintype_card, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le]
        exact hm_lt, fun s hs => ?_⟩
  by_contra hcut
  lift s to Finset V using Set.encard_lt_top_iff.mp (hs.trans (ENat.natCast_lt_top _))
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs
  let cuts : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter fun U => ¬ (G.induce (U : Set V)ᶜ).Preconnected
  have hs_mem : s ∈ cuts :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hcut⟩
  obtain ⟨U₀, hU₀mem, hU₀min⟩ := Finset.exists_min_image cuts Finset.card ⟨s, hs_mem⟩
  obtain ⟨_, hU₀cut⟩ := Finset.mem_filter.mp hU₀mem
  have hU₀_lt_m : U₀.card < (partM G x y).card := (hU₀min s hs_mem).trans_lt hs
  have hU₀_conn : G.IsVertexConnected U₀.card := isVertexConnected_iff.mpr
    ⟨by rw [ENat.card_eq_coe_fintype_card, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le]; omega,
     fun s' hs' => by
       by_contra hcut'
       lift s' to Finset V using Set.encard_lt_top_iff.mp (hs'.trans (ENat.natCast_lt_top _))
       rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs'
       exact (hU₀min s' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
         hcut'⟩)).not_gt hs'⟩
  have hU₀_ne : U₀.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    exact hU₀cut (preconnected_induce_compl_empty hconn)
  obtain ⟨u, hu⟩ := hU₀_ne
  obtain ⟨C₁, C₂, hne⟩ := exists_distinct_components_of_not_preconnected (by omega) hU₀cut
  obtain ⟨z₁, hz₁, z₂, hz₂, _, _, hd⟩ :=
    exists_edist_eq_two_mem_supp_of_isVertexConnected hU₀_conn hne hu
  have hsub : G.neighborFinset z₁.1 ∩ G.neighborFinset z₂.1 ⊆ U₀ := fun w hw => by
    simp only [Finset.mem_inter, mem_neighborFinset] at hw; by_contra hwU
    let w' : ↥(U₀ : Set V)ᶜ := ⟨w, hwU⟩
    have hw₁ : (G.induce (U₀ : Set V)ᶜ).Adj z₁ w' := hw.1
    have hw₂ : (G.induce (U₀ : Set V)ᶜ).Adj z₂ w' := hw.2
    exact hne (ConnectedComponent.eq_of_common_vertex
      (C₁.mem_supp_of_adj_mem_supp hz₁ hw₁) (C₂.mem_supp_of_adj_mem_supp hz₂ hw₂))
  have hle := (hxy.card_partM_le hd).trans (Finset.card_le_card hsub); omega

private lemma adj_all_of_cut_card_partM_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {x y : V}
    (hxy : IsExtremalDistTwoPair G x y) {U : Finset V} (hU : U.card = (partM G x y).card)
    (hxU : x ∈ U) (hyU : y ∈ U) (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected) :
    ∀ v : V, (hv : v ∉ (U : Set V)) → (∃ u ∈ U, G.Adj u v) →
      (∀ w ∈ U, G.Adj v w) ∧ v ∈ partM G x y := by
  classical
  have hm_conn : G.IsVertexConnected U.card := hU ▸ isVertexConnected_card_partM hconn hxy
  have hU_lt : U.card < Fintype.card V := by
    have := card_partM_add_two_le (G := G) hxy.ne; omega
  obtain ⟨K₁, K₂, hKne⟩ := exists_distinct_components_of_not_preconnected hU_lt hcut
  intro v hv ⟨u, hu, huv⟩
  let Cv := (G.induce (U : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩
  obtain ⟨C', hC'ne⟩ : ∃ C' : (G.induce (U : Set V)ᶜ).ConnectedComponent, C' ≠ Cv :=
    if h1 : K₁ = Cv then ⟨K₂, fun h2 => hKne (h1.trans h2.symm)⟩ else ⟨K₁, h1⟩
  obtain ⟨z', hz', huz'⟩ := exists_neighbor_in_component_of_isVertexConnected hm_conn hcut C' hu
  have hd : G.edist v z'.1 = 2 := edist_eq_two_of_mem_supp_ne_of_adj hC'ne.symm rfl hz' huv huz'
  have hsub : G.neighborFinset v ∩ G.neighborFinset z'.1 ⊆ U := fun w hw => by
    simp only [Finset.mem_inter, mem_neighborFinset] at hw; by_contra hwU
    let w' : ↥(U : Set V)ᶜ := ⟨w, hwU⟩
    have hw₁ : (G.induce (U : Set V)ᶜ).Adj ⟨v, hv⟩ w' := hw.1
    have hw₂ : (G.induce (U : Set V)ᶜ).Adj z' w' := hw.2
    exact hC'ne.symm (ConnectedComponent.eq_of_common_vertex
      (Cv.mem_supp_of_adj_mem_supp rfl hw₁) (C'.mem_supp_of_adj_mem_supp hz' hw₂))
  have heq := Finset.eq_of_subset_of_card_le hsub (hU.symm ▸ hxy.card_partM_le hd)
  have hall : ∀ w ∈ U, G.Adj v w := fun w hw =>
    (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp (heq.symm ▸ hw)).1
  exact ⟨hall, mem_partM.mpr ⟨(hall x hxU).symm, (hall y hyU).symm⟩⟩

private lemma compl_subset_partM_of_cut_card_partM {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {x y : V}
    (hxy : IsExtremalDistTwoPair G x y) {U : Finset V} (hU : U.card = (partM G x y).card)
    (hxU : x ∈ U) (hyU : y ∈ U) (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected) :
    Finset.univ \ U ⊆ partM G x y ∧ ∀ v ∉ U, ∀ w ∈ U, G.Adj v w := by
  classical
  have hm_conn : G.IsVertexConnected U.card := hU ▸ isVertexConnected_card_partM hconn hxy
  have hadj_all := adj_all_of_cut_card_partM_of_adj hconn hxy hU hxU hyU hcut
  have hsub_M : ∀ v ∉ U, v ∈ partM G x y := fun v hv => by
    by_contra hvM
    let Cv := (G.induce (U : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩
    obtain ⟨b, hb⟩ : ∃ b : ↥(U : Set V)ᶜ, b ∉ Cv.supp := by
      by_contra! hall
      exact hcut fun a c => Cv.reachable_of_mem_supp (hall a) (hall c)
    let Cb := (G.induce (U : Set V)ᶜ).connectedComponentMk b
    have hCb_ne : Cb ≠ Cv := fun h => hb (h ▸ (rfl : b ∈ Cb.supp))
    obtain ⟨z', hz', hxz'⟩ := exists_neighbor_in_component_of_isVertexConnected hm_conn hcut Cb hxU
    have hz'_M := (hadj_all z'.1 z'.2 ⟨x, hxU, hxz'⟩).2
    let SC := (partM G x y).filter fun z =>
      ∃ h : z ∉ (U : Set V), (⟨z, h⟩ : ↥(U : Set V)ᶜ) ∈ Cv.supp
    have hz'_nSC : z'.1 ∉ SC := fun hz => by
      obtain ⟨_, _, hzsupp⟩ := Finset.mem_filter.mp hz
      exact hCb_ne (ConnectedComponent.eq_of_common_vertex hz' (by simpa using hzsupp))
    have hSC_lt : (SC : Set V).encard < ((partM G x y).card : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq => hz'_nSC (heq ▸ hz'_M)⟩)
    obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp
      ((isVertexConnected_card_partM hconn hxy).isVertexReachable v z'.1)
      hSC_lt (fun h => hvM (Finset.mem_filter.mp h).1) hz'_nSC
    have hstep : ∀ {a₀ b₀ : V} (q : G.Walk a₀ b₀), b₀ = z'.1 →
        (∀ y ∈ q.support, y ∉ (SC : Set V)) →
        (∃ a : ↥(U : Set V)ᶜ, a ∈ Cv.supp ∧ a.1 = a₀) → False := by
      intro a₀ b₀ q hb₀ hq ha₀
      induction q with
      | nil =>
        obtain ⟨a, ha, hab⟩ := ha₀
        exact hCb_ne (ConnectedComponent.eq_of_common_vertex hz'
          ((Subtype.ext (hab.trans hb₀)) ▸ ha))
      | @cons a₀ y₀ _ hadj q' ih =>
        obtain ⟨a, ha, rfl⟩ := ha₀
        by_cases hyU : y₀ ∈ (U : Set V)
        · exact hq a.1 (Walk.start_mem_support (Walk.cons hadj q'))
            (Finset.mem_filter.mpr ⟨(hadj_all a.1 a.2 ⟨y₀, hyU, hadj.symm⟩).2, a.2, ha⟩)
        · let y' : ↥(U : Set V)ᶜ := ⟨y₀, hyU⟩
          have hadj' : (G.induce (U : Set V)ᶜ).Adj a y' := hadj
          exact ih hb₀ (fun z hz => hq z (List.mem_cons_of_mem a.1 hz))
            ⟨y', Cv.mem_supp_of_adj_mem_supp ha hadj', rfl⟩
    exact hstep p rfl hp ⟨⟨v, hv⟩, rfl, rfl⟩
  exact ⟨fun v hv => hsub_M v (Finset.mem_sdiff.mp hv).2,
    fun v hv w hw => (hadj_all v hv ⟨x, hxU, (mem_partM.mp (hsub_M v hv)).1⟩).1 w hw⟩

/-- If `G` is a connected graph of order at least `7`, `(x, y)` is an extremal distance-two pair,
and `U` is a vertex cut of `G` of cardinality `|(partM G x y)|` containing both `x` and `y`, then
`G` admits a `2`-CIST-partition. -/
theorem hasCISTPartition_two_of_cut_card_partM {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V) (hconn : G.Connected)
    {x y : V} (hxy : IsExtremalDistTwoPair G x y) {U : Finset V}
    (hU : U.card = (partM G x y).card) (hxU : x ∈ U) (hyU : y ∈ U)
    (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected) :
    HasCISTPartition G 2 := by
  classical
  obtain ⟨hcompl_M, hadj_compl_U⟩ :=
    compl_subset_partM_of_cut_card_partM hconn hxy hU hxU hyU hcut
  have hm_ge4 : 4 ≤ (partM G x y).card := by
    have hcompl_card := Finset.card_le_card hcompl_M
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hcompl_card
    omega
  have hU_lt : U.card < Fintype.card V := by
    have := card_partM_add_two_le (G := G) hxy.ne; omega
  obtain ⟨C₁, C₂, hKne⟩ := exists_distinct_components_of_not_preconnected hU_lt hcut
  have hz₁₂ : (C₁.out : ↥(U : Set V)ᶜ).1 ≠ (C₂.out : ↥(U : Set V)ᶜ).1 := fun heq =>
    hKne (ConnectedComponent.eq_of_common_vertex C₁.out_eq ((Subtype.ext heq) ▸ C₂.out_eq))
  have hcompl_ge2 : 2 ≤ (Finset.univ \ U).card := by
    have hpair : ({C₁.out.1, C₂.out.1} : Finset V) ⊆ Finset.univ \ U := by
      rintro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, C₁.out.2⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, C₂.out.2⟩
    simpa [Finset.card_pair hz₁₂] using Finset.card_le_card hpair
  have hxy_nM : x ∉ partM G x y ∧ y ∉ partM G x y :=
    ⟨fun h => G.loopless.irrefl x (mem_partM.mp h).1,
     fun h => G.loopless.irrefl y (mem_partM.mp h).2⟩
  by_cases hUM : (U ∩ partM G x y).Nonempty
  · obtain ⟨u₃, hu₃⟩ := hUM
    obtain ⟨hu₃U, hu₃M⟩ := Finset.mem_inter.mp hu₃
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ U).card)
    have hu₁U : u₁ ∉ U := (Finset.mem_sdiff.mp hu₁).2
    have hu₂U : u₂ ∉ U := (Finset.mem_sdiff.mp hu₂).2
    have hu₁M : u₁ ∈ partM G x y := hcompl_M hu₁
    have hu₂M : u₂ ∈ partM G x y := hcompl_M hu₂
    have hremM : (partM G x y \ {u₁, u₂, u₃}).Nonempty := by
      rw [← Finset.card_pos]
      have hsub := Finset.card_sdiff_add_card_inter (partM G x y) ({u₁, u₂, u₃} : Finset V)
      have h3 : (partM G x y ∩ {u₁, u₂, u₃}).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_three
      omega
    obtain ⟨u₄, hu₄⟩ := hremM
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
      not_or] at hu₄
    obtain ⟨hu₄M, hu₄₁, hu₄₂, hu₄₃⟩ := hu₄
    let W₁F : Finset V := {x, u₁, u₃}; let W₁ : Set V := (W₁F : Set V); let W₂ : Set V := W₁ᶜ
    have hdisj : Disjoint W₁ W₂ := disjoint_compl_right
    have huniv : W₁ ∪ W₂ = Set.univ := Set.union_compl_self W₁
    have hxW₁ : x ∈ W₁ := by simp [W₁, W₁F]
    have hu₁W₁ : u₁ ∈ W₁ := by simp [W₁, W₁F]
    have hu₃W₁ : u₃ ∈ W₁ := by simp [W₁, W₁F]
    have hW₂_iff : ∀ z, z ∈ W₂ ↔ z ≠ x ∧ z ≠ u₁ ∧ z ≠ u₃ := fun z => by simp [W₂, W₁, W₁F, not_or]
    have hxu₁ : x ≠ u₁ := fun h => hxy_nM.1 (h ▸ hu₁M)
    have hxu₃ : x ≠ u₃ := fun h => hxy_nM.1 (h ▸ hu₃M)
    have hu₁u₃ : u₁ ≠ u₃ := fun h => hu₁U (h ▸ hu₃U)
    have hyW₂ : y ∈ W₂ := (hW₂_iff y).mpr
      ⟨hxy.ne.symm, fun h => hxy_nM.2 (h ▸ hu₁M), fun h => hxy_nM.2 (h ▸ hu₃M)⟩
    have hu₂W₂ : u₂ ∈ W₂ := (hW₂_iff u₂).mpr
      ⟨fun h => hu₂U (h ▸ hxU), hu₁₂.symm, fun h => hu₂U (h ▸ hu₃U)⟩
    have hu₄W₂ : u₄ ∈ W₂ := (hW₂_iff u₄).mpr ⟨fun h => hxy_nM.1 (h ▸ hu₄M), hu₄₁, hu₄₃⟩
    have hconn₁ : (G.induce W₁).Connected :=
      induce_finset_connected_of_star W₁ hxW₁ fun z hz hne => by
        simp only [W₁, Finset.mem_coe, W₁F, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzx | rfl | rfl
        exacts [(hne hzx).elim, (mem_partM.mp hu₁M).1, (mem_partM.mp hu₃M).1]
    have hconn₂ : (G.induce W₂).Connected :=
      (connected_iff_exists_forall_reachable _).mpr ⟨⟨y, hyW₂⟩, fun ⟨z, hz⟩ => by
        by_cases hzU : z ∈ U
        · let e₁ : (G.induce W₂).Adj ⟨y, hyW₂⟩ ⟨u₂, hu₂W₂⟩ := (mem_partM.mp hu₂M).2
          let e₂ : (G.induce W₂).Adj ⟨u₂, hu₂W₂⟩ ⟨z, hz⟩ := hadj_compl_U u₂ hu₂U z hzU
          exact e₁.reachable.trans e₂.reachable
        · exact Adj.reachable (by simpa using (mem_partM.mp (hcompl_M
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzU⟩))).2)⟩
    let B := bipartiteCutGraph G W₁ W₂
    let xB : ↥(W₁ ∪ W₂) := ⟨x, Set.mem_union_left W₂ hxW₁⟩
    let u₁B : ↥(W₁ ∪ W₂) := ⟨u₁, Set.mem_union_left W₂ hu₁W₁⟩
    let u₃B : ↥(W₁ ∪ W₂) := ⟨u₃, Set.mem_union_left W₂ hu₃W₁⟩
    let yB : ↥(W₁ ∪ W₂) := ⟨y, Set.mem_union_right W₁ hyW₂⟩
    let u₂B : ↥(W₁ ∪ W₂) := ⟨u₂, Set.mem_union_right W₁ hu₂W₂⟩
    have r_u₂ : B.Reachable xB u₂B :=
      (bipartiteCutGraph_adj_left hxW₁ hu₂W₂ (mem_partM.mp hu₂M).1).reachable
    have r_u₃ : B.Reachable xB u₃B :=
      r_u₂.trans (bipartiteCutGraph_adj_right hu₂W₂ hu₃W₁ (hadj_compl_U u₂ hu₂U u₃ hu₃U)).reachable
    have r_y : B.Reachable xB yB :=
      r_u₃.trans (bipartiteCutGraph_adj_left hu₃W₁ hyW₂ (mem_partM.mp hu₃M).2.symm).reachable
    have r_u₁ : B.Reachable xB u₁B :=
      r_y.trans (bipartiteCutGraph_adj_right hyW₂ hu₁W₁ (mem_partM.mp hu₁M).2).reachable
    have hconnB : B.Connected :=
      (connected_iff_exists_forall_reachable _).mpr ⟨xB, fun ⟨z, hz⟩ => by
        by_cases hz₁ : z ∈ W₁
        · have hz₁' := hz₁
          simp only [W₁, Finset.mem_coe, W₁F, Finset.mem_insert, Finset.mem_singleton] at hz₁'
          rcases hz₁' with hzx | hzu₁ | hzu₃
          · exact bip_reach_of_val hzx (Set.mem_union_left W₂ hxW₁) Reachable.rfl
          · exact bip_reach_of_val hzu₁ (Set.mem_union_left W₂ hu₁W₁) r_u₁
          · exact bip_reach_of_val hzu₃ (Set.mem_union_left W₂ hu₃W₁) r_u₃
        · have hz₂ : z ∈ W₂ := by simpa [W₂] using hz₁
          by_cases hzU : z ∈ U
          · exact r_u₁.trans
              (bipartiteCutGraph_adj_left hu₁W₁ hz₂ (hadj_compl_U u₁ hu₁U z hzU)).reachable
          · exact (bipartiteCutGraph_adj_left hxW₁ hz₂ (mem_partM.mp (hcompl_M
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzU⟩))).1).reachable⟩
    by_cases hu₄U : u₄ ∈ U
    · obtain ⟨c, hc⟩ := exists_sixCycle_bipartiteCutGraph hdisj hxW₁ hu₃W₁ hu₁W₁
        hxu₃ hxu₁ hu₁u₃.symm hu₂W₂ hyW₂ hu₄W₂ (fun h => hu₂U (h ▸ hyU)) (Ne.symm hu₄₂)
        (fun h => hxy_nM.2 (h ▸ hu₄M)) (mem_partM.mp hu₂M).1 (hadj_compl_U u₂ hu₂U u₃ hu₃U)
        (mem_partM.mp hu₃M).2.symm (mem_partM.mp hu₁M).2 (hadj_compl_U u₁ hu₁U u₄ hu₄U)
        (mem_partM.mp hu₄M).1.symm
      exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB
        ⟨xB, c, hc⟩
    · obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph hdisj hxW₁ hu₃W₁ hxu₃ hu₂W₂ hu₄W₂
        (Ne.symm hu₄₂) (mem_partM.mp hu₂M).1 (hadj_compl_U u₂ hu₂U u₃ hu₃U)
        (hadj_compl_U u₄ hu₄U u₃ hu₃U).symm (mem_partM.mp hu₄M).1.symm
      exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB
        ⟨xB, c, hc⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hUM
    have hM_eq : partM G x y = Finset.univ \ U := Finset.eq_of_subset_of_card_le
      (fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzU =>
        Finset.notMem_empty z (hUM ▸ Finset.mem_inter.mpr ⟨hzU, hz⟩)⟩)
      (Finset.card_le_card hcompl_M)
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (partM G x y).card)
    obtain ⟨u₃, hu₃, hu₃_n, u₄, hu₄, hu₄_n, hu₃₄⟩ :=
      exists_pair_sdiff_of_four_le (A := partM G x y) hm_ge4 (u₁ := u₁) (u₂ := u₂)
    have hUa_card : 2 ≤ (U \ {x, y}).card := by
      have hs := Finset.card_sdiff_of_subset
        (by simp [Finset.insert_subset_iff, hxU, hyU] : ({x, y} : Finset V) ⊆ U)
      rw [Finset.card_pair hxy.ne] at hs; omega
    obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (U \ {x, y}).card)
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ha₁ ha₂
    let W₁F : Finset V := {x, y, u₁, u₂}; let W₁ : Set V := (W₁F : Set V); let W₂ : Set V := W₁ᶜ
    have hdisj : Disjoint W₁ W₂ := disjoint_compl_right
    have huniv : W₁ ∪ W₂ = Set.univ := Set.union_compl_self W₁
    have hxW₁ : x ∈ W₁ := by simp [W₁, W₁F]
    have hyW₁ : y ∈ W₁ := by simp [W₁, W₁F]
    have hu₁W₁ : u₁ ∈ W₁ := by simp [W₁, W₁F]
    have hu₂W₁ : u₂ ∈ W₁ := by simp [W₁, W₁F]
    have hW₂_iff : ∀ z, z ∈ W₂ ↔ z ≠ x ∧ z ≠ y ∧ z ≠ u₁ ∧ z ≠ u₂ := fun z => by
      simp [W₂, W₁, W₁F, not_or]
    have hu₁U : u₁ ∉ U := (Finset.mem_sdiff.mp (hM_eq ▸ hu₁)).2
    have hu₂U : u₂ ∉ U := (Finset.mem_sdiff.mp (hM_eq ▸ hu₂)).2
    have hu₃U : u₃ ∉ U := (Finset.mem_sdiff.mp (hM_eq ▸ hu₃)).2
    have hconn₁ : (G.induce W₁).Connected :=
      (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, hxW₁⟩, fun ⟨z, hz⟩ => by
        simp only [W₁, Finset.mem_coe, W₁F, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzx | hzy | hzu₁ | hzu₂
        · exact reachable_induce_of_val_eq hzx hxW₁ Reachable.rfl
        · let e₁ : (G.induce W₁).Adj ⟨x, hxW₁⟩ ⟨u₁, hu₁W₁⟩ := (mem_partM.mp hu₁).1
          let e₂ : (G.induce W₁).Adj ⟨u₁, hu₁W₁⟩ ⟨y, hyW₁⟩ := (mem_partM.mp hu₁).2.symm
          exact reachable_induce_of_val_eq hzy hyW₁ (e₁.reachable.trans e₂.reachable)
        · exact reachable_induce_of_val_eq hzu₁ hu₁W₁ (Adj.reachable (mem_partM.mp hu₁).1)
        · exact reachable_induce_of_val_eq hzu₂ hu₂W₁ (Adj.reachable (mem_partM.mp hu₂).1)⟩
    have hconn₂ : (G.induce W₂).Connected := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu₃_n
      have hu₃W₂ : u₃ ∈ W₂ := (hW₂_iff u₃).mpr
        ⟨fun h => hu₃U (h ▸ hxU), fun h => hu₃U (h ▸ hyU), hu₃_n.1, hu₃_n.2⟩
      have ha₁W₂ : a₁ ∈ W₂ := (hW₂_iff a₁).mpr
        ⟨ha₁.2.1, ha₁.2.2, fun h => hu₁U (h ▸ ha₁.1), fun h => hu₂U (h ▸ ha₁.1)⟩
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u₃, hu₃W₂⟩, fun ⟨z, hz⟩ => ?_⟩
      by_cases hzU : z ∈ U
      · exact Adj.reachable (by simpa using hadj_compl_U u₃ hu₃U z hzU)
      · let e₁ : (G.induce W₂).Adj ⟨u₃, hu₃W₂⟩ ⟨a₁, ha₁W₂⟩ := hadj_compl_U u₃ hu₃U a₁ ha₁.1
        let e₂ : (G.induce W₂).Adj ⟨a₁, ha₁W₂⟩ ⟨z, hz⟩ := (hadj_compl_U z hzU a₁ ha₁.1).symm
        exact e₁.reachable.trans e₂.reachable
    let A₁ : Set V := {x, y}; let B₁ : Set V := (partM G x y \ {u₁, u₂} : Finset V)
    let A₂ : Set V := {u₁, u₂}; let B₂ : Set V := (U \ {x, y} : Finset V)
    have hA₁ : A₁ ⊆ W₁ := by rintro z (rfl | rfl); exacts [hxW₁, hyW₁]
    have hB₁ : B₁ ⊆ W₂ := fun z hz => by
      simp only [B₁, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hz
      exact (hW₂_iff z).mpr ⟨fun h => hxy_nM.1 (h ▸ hz.1), fun h => hxy_nM.2 (h ▸ hz.1),
        hz.2.1, hz.2.2⟩
    have hA₂ : A₂ ⊆ W₁ := by rintro z (rfl | rfl); exacts [hu₁W₁, hu₂W₁]
    have hB₂ : B₂ ⊆ W₂ := fun z hz => by
      simp only [B₂, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hz
      exact (hW₂_iff z).mpr ⟨hz.2.1, hz.2.2, fun h => hu₁U (h ▸ hz.1), fun h => hu₂U (h ▸ hz.1)⟩
    have hcover : W₁ ∪ W₂ ⊆ (A₁ ∪ B₁) ∪ (A₂ ∪ B₂) := fun z _ => by
      by_cases hzU : z ∈ U
      · by_cases hzx : z = x; · exact Or.inl (Or.inl (Or.inl hzx))
        by_cases hzy : z = y; · exact Or.inl (Or.inl (Or.inr hzy))
        exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hzU, by simp [hzx, hzy]⟩))
      · have hzM := hcompl_M (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzU⟩)
        by_cases hzu₁ : z = u₁; · exact Or.inr (Or.inl (Or.inl hzu₁))
        by_cases hzu₂ : z = u₂; · exact Or.inr (Or.inl (Or.inr hzu₂))
        exact Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨hzM, by simp [hzu₁, hzu₂]⟩))
    have hdisj₁ : Disjoint A₁ B₁ := Set.disjoint_left.mpr fun z hz1 hz2 => by
      rcases hz1 with rfl | rfl
      exacts [hxy_nM.1 (Finset.mem_sdiff.mp hz2).1, hxy_nM.2 (Finset.mem_sdiff.mp hz2).1]
    have hdisj₂ : Disjoint A₂ B₂ := Set.disjoint_left.mpr fun z hz1 hz2 => by
      rcases hz1 with rfl | rfl
      exacts [hu₁U (Finset.mem_sdiff.mp hz2).1, hu₂U (Finset.mem_sdiff.mp hz2).1]
    obtain ⟨hconnB₁, hc₁⟩ := bip_connected_and_fourCycle_of_pair hxy.ne hdisj₁
      (fun z hz => by
        have hzM := (Finset.mem_sdiff.mp hz).1
        exact ⟨(mem_partM.mp hzM).1, (mem_partM.mp hzM).2⟩)
      (Finset.mem_sdiff.mpr ⟨hu₃, hu₃_n⟩) (Finset.mem_sdiff.mpr ⟨hu₄, hu₄_n⟩) hu₃₄
    obtain ⟨hconnB₂, hc₂⟩ := bip_connected_and_fourCycle_of_pair hu₁₂ hdisj₂
      (fun z hz => by
        have hzU := (Finset.mem_sdiff.mp hz).1
        exact ⟨hadj_compl_U u₁ hu₁U z hzU, hadj_compl_U u₂ hu₂U z hzU⟩)
      (Finset.mem_sdiff.mpr ⟨ha₁.1, by simp [ha₁.2]⟩)
      (Finset.mem_sdiff.mpr ⟨ha₂.1, by simp [ha₂.2]⟩) ha₁₂
    exact hasCISTPartition_two_of_two_blocks hdisj huniv hconn₁ hconn₂ hA₁ hB₁ hA₂ hB₂ hcover
      hconnB₁ hc₁ hconnB₂ hc₂

/-- If `G` is a connected graph of order at least `7`, `(x, y)` is an extremal distance-two pair,
and `U` is a vertex cut of `G` of cardinality at most `|(partM G x y)|` containing both `x` and
`y`, then `|M|`-connectivity forces `U.card = |(partM G x y)|` and `G` admits a
`2`-CIST-partition. -/
theorem hasCISTPartition_two_of_cut_le_card_partM {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V) (hconn : G.Connected)
    {x y : V} (hxy : IsExtremalDistTwoPair G x y) {U : Finset V}
    (hU : U.card ≤ (partM G x y).card) (hxU : x ∈ U) (hyU : y ∈ U)
    (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected) :
    HasCISTPartition G 2 := by
  have hm_le : (partM G x y).card ≤ U.card := by
    by_contra! hlt
    exact hcut ((isVertexConnected_iff.mp (isVertexConnected_card_partM hconn hxy)).2
      (by rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]; exact hlt))
  exact hasCISTPartition_two_of_cut_card_partM hn hconn hxy (le_antisymm hU hm_le) hxU hyU hcut

/-- If `G` is a connected graph of order at least `7`, `(x, y)` is an extremal distance-two pair,
and `U` is a vertex cut of `G` of cardinality `|(partM G x y)|` containing both `x` and `y`, then
`G` has two completely independent spanning trees. -/
theorem hasCISTs_two_of_eq_card_partM_cut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V) (hconn : G.Connected)
    {x y : V} (hxy : IsExtremalDistTwoPair G x y) {U : Finset V}
    (hU : U.card = (partM G x y).card) (hxU : x ∈ U) (hyU : y ∈ U)
    (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected) :
    HasCISTs G 2 :=
  hasCISTs_of_hasCISTPartition hconn (by decide)
    (hasCISTPartition_two_of_cut_card_partM hn hconn hxy hU hxU hyU hcut)

/-- If `G` is a connected graph of order at least `7`, `(x, y)` is an extremal distance-two pair,
and `U` is a vertex cut of `G` of cardinality at most `|(partM G x y)|` containing both `x` and
`y`, then `G` has two completely independent spanning trees. -/
theorem hasCISTs_two_of_cut_card_partM {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V) (hconn : G.Connected)
    {x y : V} (hxy : IsExtremalDistTwoPair G x y) {U : Finset V}
    (hU : U.card ≤ (partM G x y).card) (hxU : x ∈ U) (hyU : y ∈ U)
    (hcut : ¬ (G.induce (U : Set V)ᶜ).Preconnected) :
    HasCISTs G 2 :=
  hasCISTs_of_hasCISTPartition hconn (by decide)
    (hasCISTPartition_two_of_cut_le_card_partM hn hconn hxy hU hxU hyU hcut)

/-! ### Empty exterior set `D = ∅` and empty private neighborhood `Y = ∅` -/

/-- If `G` is a connected graph of order at least `7` and `(x, y)` is an extremal distance-two pair
with `3 ≤ |(partM G x y)|` and `partD G x y = ∅`, then `G` admits a `2`-CIST-partition. -/
theorem hasCISTPartition_two_of_partD_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hconn : G.Connected) {x y : V} (hxy : IsExtremalDistTwoPair G x y)
    (hM : 3 ≤ (partM G x y).card) (hD : partD G x y = ∅) :
    HasCISTPartition G 2 := by
  classical
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (partM G x y).card)
  let M' : Finset V := partM G x y \ {u₁, u₂}
  have hM'_card : M'.card = (partM G x y).card - 2 := by
    rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hu₁, hu₂]),
      Finset.card_pair hu₁₂]
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < M'.card)
  let V₁F : Finset V := insert x (insert y M')
  let V₁ : Set V := (V₁F : Set V); let V₂ : Set V := V₁ᶜ
  have hxM' : x ∉ M' := fun h => G.loopless.irrefl x (mem_partM.mp (Finset.mem_sdiff.mp h).1).1
  have hyM' : y ∉ M' := fun h => G.loopless.irrefl y (mem_partM.mp (Finset.mem_sdiff.mp h).1).2
  have hV₁_card : V₁F.card = (partM G x y).card := by
    rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hxM']), Finset.card_insert_of_notMem hyM']
    omega
  have hxV₁ : x ∈ V₁ := by simp [V₁, V₁F]
  have hyV₁ : y ∈ V₁ := by simp [V₁, V₁F]
  by_cases hcut : ¬ (G.induce (V₁F : Set V)ᶜ).Preconnected
  · exact hasCISTPartition_two_of_cut_card_partM hn hconn hxy hV₁_card hxV₁ hyV₁ hcut
  · push Not at hcut
    have hdisj : Disjoint V₁ V₂ := disjoint_compl_right
    have huniv : V₁ ∪ V₂ = Set.univ := Set.union_compl_self V₁
    have hV₂_M : ∀ u ∈ partM G x y, u ∈ ({u₁, u₂} : Finset V) → u ∈ V₂ := fun u hu hmem => by
      simp only [V₂, V₁, Set.mem_compl_iff, Finset.mem_coe, V₁F, Finset.mem_insert, not_or]
      exact ⟨fun h => G.loopless.irrefl x (h ▸ (mem_partM.mp hu).1),
        fun h => G.loopless.irrefl y (h ▸ (mem_partM.mp hu).2),
        fun h => (Finset.mem_sdiff.mp h).2 hmem⟩
    have hu₁V₂ : u₁ ∈ V₂ := hV₂_M u₁ hu₁ (Finset.mem_insert_self _ _)
    have hu₂V₂ : u₂ ∈ V₂ := hV₂_M u₂ hu₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hconn₁ : (G.induce V₁).Connected :=
      (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, hxV₁⟩, fun ⟨z, hz⟩ => by
        simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert] at hz
        rcases hz with hzx | hzy | hzM'
        · exact reachable_induce_of_val_eq hzx hxV₁ Reachable.rfl
        · have hu₀V₁ : u₀ ∈ V₁ := by simp [V₁, V₁F, hu₀]
          have hu₀M := (Finset.mem_sdiff.mp hu₀).1
          let e₁ : (G.induce V₁).Adj ⟨x, hxV₁⟩ ⟨u₀, hu₀V₁⟩ := (mem_partM.mp hu₀M).1
          let e₂ : (G.induce V₁).Adj ⟨u₀, hu₀V₁⟩ ⟨y, hyV₁⟩ := (mem_partM.mp hu₀M).2.symm
          exact reachable_induce_of_val_eq hzy hyV₁ (e₁.reachable.trans e₂.reachable)
        · exact Adj.reachable (by simpa using (mem_partM.mp (Finset.mem_sdiff.mp hzM').1).1)⟩
    have hconn₂ : (G.induce V₂).Connected := { preconnected := hcut, nonempty := ⟨⟨u₁, hu₁V₂⟩⟩ }
    let B := bipartiteCutGraph G V₁ V₂
    let xB : ↥(V₁ ∪ V₂) := ⟨x, Set.mem_union_left V₂ hxV₁⟩
    let yB : ↥(V₁ ∪ V₂) := ⟨y, Set.mem_union_left V₂ hyV₁⟩
    let C₁ := B.connectedComponentMk xB
    have hxC₁ : xB ∈ C₁.supp := rfl
    have hyC₁ : yB ∈ C₁.supp := C₁.mem_supp_of_adj_mem_supp
      (C₁.mem_supp_of_adj_mem_supp hxC₁
        (bipartiteCutGraph_adj_left hxV₁ hu₁V₂ (mem_partM.mp hu₁).1))
      (bipartiteCutGraph_adj_right hu₁V₂ hyV₁ (mem_partM.mp hu₁).2.symm)
    have hreach_V2 : ∀ {w} (hw : w ∈ V₂), B.Reachable xB ⟨w, Set.mem_union_right V₁ hw⟩ :=
      fun {w} hw => C₁.reachable_of_mem_supp hxC₁ (by
        rcases eq_or_mem_part G x y w with rfl | rfl | hwM | hwX | hwY | hwD
        exacts [(hw hxV₁).elim, (hw hyV₁).elim,
          mem_supp_bipartiteCutGraph_of_mem_part hxV₁ hyV₁ hxC₁ hyC₁ hw (.inr (.inl hwM)),
          mem_supp_bipartiteCutGraph_of_mem_part hxV₁ hyV₁ hxC₁ hyC₁ hw (.inl hwX),
          mem_supp_bipartiteCutGraph_of_mem_part hxV₁ hyV₁ hxC₁ hyC₁ hw (.inr (.inr hwY)),
          (Finset.notMem_empty w (hD ▸ hwD)).elim])
    have hconnB : B.Connected :=
      (connected_iff_exists_forall_reachable _).mpr ⟨xB, fun ⟨z, hz⟩ => by
        by_cases hz₁ : z ∈ V₁
        · have hz₁' := hz₁; simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert] at hz₁'
          rcases hz₁' with hzx | hzy | hzM'
          · exact bip_reach_of_val hzx (Set.mem_union_left V₂ hxV₁) Reachable.rfl
          · exact bip_reach_of_val hzy (Set.mem_union_left V₂ hyV₁)
              (C₁.reachable_of_mem_supp hxC₁ hyC₁)
          · have hdeg := le_degree_of_isVertexConnected (isVertexConnected_card_partM hconn hxy) z
            have hsub_ne : (G.neighborFinset z \ V₁F).Nonempty := by
              rw [← Finset.card_pos]
              have hle : (G.neighborFinset z ∩ V₁F).card ≤ (V₁F.erase z).card :=
                Finset.card_le_card fun w hw => Finset.mem_erase.mpr
                  ⟨((G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw).1).ne.symm,
                   (Finset.mem_inter.mp hw).2⟩
              have her := Finset.card_erase_of_mem (by simp [V₁F, hzM'] : z ∈ V₁F)
              have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset z) V₁F
              rw [card_neighborFinset_eq_degree] at hs; omega
            obtain ⟨w, hw⟩ := hsub_ne; rw [Finset.mem_sdiff, G.mem_neighborFinset] at hw
            have hwV₂ : w ∈ V₂ := by simpa [V₂, V₁] using hw.2
            exact (hreach_V2 hwV₂).trans
              (bipartiteCutGraph_adj_right hwV₂ hz₁ hw.1.symm).reachable
        · exact hreach_V2 (by simpa [V₂] using hz₁)⟩
    obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph hdisj hxV₁ hyV₁ hxy.ne hu₁V₂ hu₂V₂ hu₁₂
      (mem_partM.mp hu₁).1 (mem_partM.mp hu₁).2.symm (mem_partM.mp hu₂).2 (mem_partM.mp hu₂).1.symm
    exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB
      ⟨xB, c, hc⟩

/-- If `G` is a connected graph of order at least `7` and `(x, y)` is an extremal distance-two pair
with `3 ≤ |(partM G x y)|` and `partD G x y = ∅`, then `G` has two completely independent spanning
trees. -/
theorem hasCISTs_two_of_partD_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hconn : G.Connected) {x y : V} (hxy : IsExtremalDistTwoPair G x y)
    (hM : 3 ≤ (partM G x y).card) (hD : partD G x y = ∅) :
    HasCISTs G 2 :=
  hasCISTs_of_hasCISTPartition hconn (by decide)
    (hasCISTPartition_two_of_partD_eq_empty hn hconn hxy hM hD)

/-- If `G` is a connected graph of order at least `7` with `muTwo G ≥ |V|` and `(x, y)` is an
extremal distance-two pair with `(partD G x y).Nonempty` and `partY G x y = ∅`, then `G` admits a
`2`-CIST-partition. -/
theorem hasCISTPartition_two_of_partY_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) (hconn : G.Connected) {x y : V}
    (hxy : IsExtremalDistTwoPair G x y) (hDne : (partD G x y).Nonempty)
    (hY : partY G x y = ∅) :
    HasCISTPartition G 2 := by
  classical
  have hX : partX G x y = ∅ := by
    have hXY := card_partX_le_card_partY hxy.degree_le; rw [hY, Finset.card_empty] at hXY
    exact Finset.card_eq_zero.mp (by omega)
  have hm_ge4 : 4 ≤ (partM G x y).card := by
    have hsum := le_muTwo_iff.mp hmu hxy.edist_eq_two
    have hx := degree_eq_card_partX_add_partM G x y
    have hy := degree_eq_card_partY_add_partM G x y
    rw [hX, Finset.card_empty, zero_add] at hx; rw [hY, Finset.card_empty, zero_add] at hy; omega
  have hadj_D_M : ∀ v ∈ partD G x y, ∀ u ∈ partM G x y, G.Adj v u := fun v hv u hu => by
    have hdv := edist_x_eq_two_of_mem_partD_of_partY_eq_empty hconn hmu hxy hY hv
    have hsub : G.neighborFinset x ∩ G.neighborFinset v ⊆ partM G x y := fun w hw => by
      have hw' := (G.mem_neighborFinset x w).mpr
        (G.mem_neighborFinset x w |>.mp (Finset.mem_inter.mp hw).1)
      rwa [← partX_union_partM, hX, Finset.empty_union] at hw'
    have heq := Finset.eq_of_subset_of_card_le hsub (hxy.card_partM_le hdv)
    exact (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp (heq.symm ▸ hu)).2
  have hx_nM : x ∉ partM G x y := fun h => G.loopless.irrefl x (mem_partM.mp h).1
  have hy_nM : y ∉ partM G x y := fun h => G.loopless.irrefl y (mem_partM.mp h).2
  by_cases hD2 : 2 ≤ (partD G x y).card
  · obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (partM G x y).card)
    obtain ⟨u₃, hu₃, hu₃_n, u₄, hu₄, hu₄_n, hu₃₄⟩ :=
      exists_pair_sdiff_of_four_le hm_ge4 (u₁ := u₁) (u₂ := u₂)
    obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (partD G x y).card)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu₃_n hu₄_n
    let V₁F : Finset V := {x, u₁, u₂, v₁}; let V₁ : Set V := (V₁F : Set V); let V₂ : Set V := V₁ᶜ
    have hdisj : Disjoint V₁ V₂ := disjoint_compl_right
    have huniv : V₁ ∪ V₂ = Set.univ := Set.union_compl_self V₁
    have hV₂_iff : ∀ z, z ∈ V₂ ↔ z ≠ x ∧ z ≠ u₁ ∧ z ≠ u₂ ∧ z ≠ v₁ := fun z => by
      simp [V₂, V₁, V₁F, not_or]
    have hxv₁ : x ≠ v₁ := (mem_partD.mp hv₁).1.symm
    have hyv₁ : y ≠ v₁ := (mem_partD.mp hv₁).2.1.symm
    have hyv₂ : y ≠ v₂ := (mem_partD.mp hv₂).2.1.symm
    have hyu₁ : y ≠ u₁ := fun h => hy_nM (h ▸ hu₁)
    have hyu₂ : y ≠ u₂ := fun h => hy_nM (h ▸ hu₂)
    have hxV₁ : x ∈ V₁ := by simp [V₁, V₁F]
    have hu₁V₁ : u₁ ∈ V₁ := by simp [V₁, V₁F]
    have hu₂V₁ : u₂ ∈ V₁ := by simp [V₁, V₁F]
    have hv₁V₁ : v₁ ∈ V₁ := by simp [V₁, V₁F]
    have hyV₂ : y ∈ V₂ := (hV₂_iff y).mpr ⟨hxy.ne.symm, hyu₁, hyu₂, hyv₁⟩
    have hu₃V₂ : u₃ ∈ V₂ := (hV₂_iff u₃).mpr ⟨fun h => hx_nM (h ▸ hu₃), hu₃_n.1, hu₃_n.2,
      fun h => (mem_partD.mp hv₁).2.2.1 (h ▸ (mem_partM.mp hu₃).1)⟩
    have hconn₁ : (G.induce V₁).Connected :=
      (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, hxV₁⟩, fun ⟨z, hz⟩ => by
        simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzx | hzu₁ | hzu₂ | hzv₁
        exacts [reachable_induce_of_val_eq hzx hxV₁ Reachable.rfl,
          reachable_induce_of_val_eq hzu₁ hu₁V₁ (Adj.reachable (mem_partM.mp hu₁).1),
          reachable_induce_of_val_eq hzu₂ hu₂V₁ (Adj.reachable (mem_partM.mp hu₂).1),
          reachable_induce_of_val_eq hzv₁ hv₁V₁
            ((Adj.reachable (G := G.induce V₁) (u := ⟨x, hxV₁⟩) (v := ⟨u₁, hu₁V₁⟩)
              (mem_partM.mp hu₁).1).trans
              (Adj.reachable (G := G.induce V₁) (u := ⟨u₁, hu₁V₁⟩) (v := ⟨v₁, hv₁V₁⟩)
                (hadj_D_M v₁ hv₁ u₁ hu₁).symm))]⟩
    have hconn₂ : (G.induce V₂).Connected :=
      (connected_iff_exists_forall_reachable _).mpr ⟨⟨y, hyV₂⟩, fun ⟨z, hz⟩ => by
        have hzV₁ : z ∉ V₁F := by simpa [V₂, V₁] using hz
        rcases eq_or_mem_part G x y z with rfl | rfl | hzM | hzX | hzY | hzD
        exacts [(hzV₁ (by simp [V₁F])).elim, Reachable.rfl,
          Adj.reachable (by simpa using (mem_partM.mp hzM).2),
          (Finset.notMem_empty z (hX ▸ hzX)).elim, (Finset.notMem_empty z (hY ▸ hzY)).elim,
          (Adj.reachable (G := G.induce V₂) (u := ⟨y, hyV₂⟩) (v := ⟨u₃, hu₃V₂⟩)
            (mem_partM.mp hu₃).2).trans
            (Adj.reachable (G := G.induce V₂) (u := ⟨u₃, hu₃V₂⟩) (v := ⟨z, hz⟩)
              (hadj_D_M z hzD u₃ hu₃).symm)]⟩
    let A₁ : Set V := {x, v₁}; let B₁ : Set V := (partM G x y \ {u₁, u₂} : Finset V)
    let A₂ : Set V := {u₁, u₂}; let B₂ : Set V := (insert y (partD G x y \ {v₁}) : Finset V)
    have hA₁ : A₁ ⊆ V₁ := by rintro z (rfl | rfl); exacts [hxV₁, hv₁V₁]
    have hB₁ : B₁ ⊆ V₂ := fun z hz => by
      simp only [B₁, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hz
      exact (hV₂_iff z).mpr ⟨fun h => hx_nM (h ▸ hz.1), hz.2.1, hz.2.2,
        fun h => (mem_partD.mp hv₁).2.2.1 (h ▸ (mem_partM.mp hz.1).1)⟩
    have hA₂ : A₂ ⊆ V₁ := by rintro z (rfl | rfl); exacts [hu₁V₁, hu₂V₁]
    have hB₂ : B₂ ⊆ V₂ := fun z hz => by
      simp only [B₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_sdiff,
        Finset.mem_singleton] at hz
      rcases hz with rfl | ⟨hzD, hzv₁⟩
      exacts [hyV₂, (hV₂_iff z).mpr ⟨(mem_partD.mp hzD).1,
        fun h => (mem_partD.mp hzD).2.2.1 (h ▸ (mem_partM.mp hu₁).1),
        fun h => (mem_partD.mp hzD).2.2.1 (h ▸ (mem_partM.mp hu₂).1), hzv₁⟩]
    have hcover : V₁ ∪ V₂ ⊆ (A₁ ∪ B₁) ∪ (A₂ ∪ B₂) := fun z _ => by
      rcases eq_or_mem_part G x y z with rfl | rfl | hzM | hzX | hzY | hzD
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      · by_cases hzu₁ : z = u₁; · exact Or.inr (Or.inl (Or.inl hzu₁))
        by_cases hzu₂ : z = u₂; · exact Or.inr (Or.inl (Or.inr hzu₂))
        exact Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨hzM, by simp [hzu₁, hzu₂]⟩))
      · exact (Finset.notMem_empty z (hX ▸ hzX)).elim
      · exact (Finset.notMem_empty z (hY ▸ hzY)).elim
      · by_cases hzv₁ : z = v₁; · exact Or.inl (Or.inl (Or.inr hzv₁))
        exact Or.inr (Or.inr (Finset.mem_insert_of_mem
          (Finset.mem_sdiff.mpr ⟨hzD, Finset.mem_singleton.not.mpr hzv₁⟩)))
    have hdisj₁ : Disjoint A₁ B₁ := Set.disjoint_left.mpr fun z hz1 hz2 => by
      rcases hz1 with rfl | rfl
      exacts [hx_nM (Finset.mem_sdiff.mp hz2).1,
        (mem_partD.mp hv₁).2.2.1 (mem_partM.mp (Finset.mem_sdiff.mp hz2).1).1]
    have hdisj₂ : Disjoint A₂ B₂ := Set.disjoint_left.mpr fun z hz1 hz2 => by
      simp only [B₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_sdiff,
        Finset.mem_singleton] at hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with hzy | ⟨hzD, _⟩
      exacts [hyu₁ hzy.symm, (mem_partD.mp hzD).2.2.1 (mem_partM.mp hu₁).1,
        hyu₂ hzy.symm, (mem_partD.mp hzD).2.2.1 (mem_partM.mp hu₂).1]
    obtain ⟨hconnB₁, hc₁⟩ := bip_connected_and_fourCycle_of_pair hxv₁ hdisj₁
      (fun z hz => let hzM := (Finset.mem_sdiff.mp hz).1
        ⟨(mem_partM.mp hzM).1, hadj_D_M v₁ hv₁ z hzM⟩)
      (Finset.mem_sdiff.mpr ⟨hu₃, by simp [hu₃_n]⟩)
      (Finset.mem_sdiff.mpr ⟨hu₄, by simp [hu₄_n]⟩) hu₃₄
    obtain ⟨hconnB₂, hc₂⟩ := bip_connected_and_fourCycle_of_pair hu₁₂ hdisj₂
      (fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        exacts [⟨(mem_partM.mp hu₁).2.symm, (mem_partM.mp hu₂).2.symm⟩,
          let hzD := (Finset.mem_sdiff.mp hz').1
          ⟨(hadj_D_M z hzD u₁ hu₁).symm, (hadj_D_M z hzD u₂ hu₂).symm⟩])
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
        (Finset.mem_sdiff.mpr ⟨hv₂, Finset.mem_singleton.not.mpr hv₁₂.symm⟩)) hyv₂
    exact hasCISTPartition_two_of_two_blocks hdisj huniv hconn₁ hconn₂ hA₁ hB₁ hA₂ hB₂ hcover
      hconnB₁ hc₁ hconnB₂ hc₂
  · have hD1 : (partD G x y).card = 1 := by have hpos := Finset.card_pos.mpr hDne; omega
    obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hD1
    have hv₁ : v₁ ∈ partD G x y := by rw [hv₁_eq]; exact Finset.mem_singleton_self v₁
    have hM_adj : ∃ u₁ ∈ partM G x y, ∃ u₂ ∈ partM G x y, G.Adj u₁ u₂ := by
      by_contra! hind
      obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (partM G x y).card)
      have hsum := le_muTwo_iff.mp hmu
        (edist_eq_two_iff_exists_common_neighbor.mpr ⟨ha₁₂, hind a₁ ha₁ a₂ ha₂, x,
          (mem_partM.mp ha₁).1.symm, (mem_partM.mp ha₂).1⟩)
      have hsub_deg : ∀ a ∈ partM G x y, G.neighborFinset a ⊆ ({x, y, v₁} : Finset V) :=
        fun a ha w hw => by
          rw [G.mem_neighborFinset] at hw
          rcases eq_or_mem_part G x y w with rfl | rfl | hwM | hwX | hwY | hwD
          exacts [by simp, by simp, (hind a ha w hwM hw).elim,
            (Finset.notMem_empty w (hX ▸ hwX)).elim, (Finset.notMem_empty w (hY ▸ hwY)).elim,
            by simp [Finset.mem_singleton.mp (hv₁_eq ▸ hwD)]]
      have hd : ∀ a ∈ partM G x y, G.degree a ≤ 3 := fun a ha =>
        (card_neighborFinset_eq_degree G a).symm ▸
          (Finset.card_le_card (hsub_deg a ha)).trans Finset.card_le_three
      have := hd a₁ ha₁; have := hd a₂ ha₂; omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂_adj⟩ := hM_adj; have hu₁₂ : u₁ ≠ u₂ := hu₁₂_adj.ne
    obtain ⟨u₃, hu₃, hu₃_n, -, -, -, -⟩ :=
      exists_pair_sdiff_of_four_le hm_ge4 (u₁ := u₁) (u₂ := u₂)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu₃_n
    let V₁F : Finset V := {x, u₁, v₁}; let V₁ : Set V := (V₁F : Set V); let V₂ : Set V := V₁ᶜ
    have hdisj : Disjoint V₁ V₂ := disjoint_compl_right
    have huniv : V₁ ∪ V₂ = Set.univ := Set.union_compl_self V₁
    have hxv₁ : x ≠ v₁ := (mem_partD.mp hv₁).1.symm
    have hyv₁ : y ≠ v₁ := (mem_partD.mp hv₁).2.1.symm
    have hyu₁ : y ≠ u₁ := fun h => hy_nM (h ▸ hu₁)
    have hxV₁ : x ∈ V₁ := by simp [V₁, V₁F]
    have hu₁V₁ : u₁ ∈ V₁ := by simp [V₁, V₁F]
    have hv₁V₁ : v₁ ∈ V₁ := by simp [V₁, V₁F]
    have hV₂_iff : ∀ z, z ∈ V₂ ↔ z ≠ x ∧ z ≠ u₁ ∧ z ≠ v₁ := fun z => by simp [V₂, V₁, V₁F, not_or]
    have hyV₂ : y ∈ V₂ := (hV₂_iff y).mpr ⟨hxy.ne.symm, hyu₁, hyv₁⟩
    have hM_V₂ : ∀ u ∈ partM G x y, u ≠ u₁ → u ∈ V₂ := fun u hu hu_ne => (hV₂_iff u).mpr
      ⟨fun h => hx_nM (h ▸ hu), hu_ne,
        fun h => (mem_partD.mp hv₁).2.2.1 (h ▸ (mem_partM.mp hu).1)⟩
    have hu₂V₂ : u₂ ∈ V₂ := hM_V₂ u₂ hu₂ hu₁₂.symm; have hu₃V₂ : u₃ ∈ V₂ := hM_V₂ u₃ hu₃ hu₃_n.1
    have hconn₁ : (G.induce V₁).Connected :=
      induce_finset_connected_of_star V₁ hu₁V₁ fun z hz hne => by
        simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzx | hzu₁ | hzv₁
        exacts [hzx ▸ (mem_partM.mp hu₁).1.symm, (hne hzu₁).elim,
          hzv₁ ▸ (hadj_D_M v₁ hv₁ u₁ hu₁).symm]
    have hconn₂ : (G.induce V₂).Connected :=
      (connected_iff_exists_forall_reachable _).mpr ⟨⟨y, hyV₂⟩, fun ⟨z, hz⟩ => by
        have hzV₁ : z ∉ V₁F := by simpa [V₂, V₁] using hz
        rcases eq_or_mem_part G x y z with rfl | rfl | hzM | hzX | hzY | hzD
        · exact (hzV₁ (by simp [V₁F])).elim
        · exact Reachable.rfl
        · exact Adj.reachable (by simpa using (mem_partM.mp hzM).2)
        · rw [hX] at hzX; exact (Finset.notMem_empty z hzX).elim
        · rw [hY] at hzY; exact (Finset.notMem_empty z hzY).elim
        · rw [hv₁_eq] at hzD; exact (hzV₁ (by simp [V₁F, Finset.mem_singleton.mp hzD])).elim⟩
    let B := bipartiteCutGraph G V₁ V₂
    let xB : ↥(V₁ ∪ V₂) := ⟨x, Set.mem_union_left V₂ hxV₁⟩
    let u₁B : ↥(V₁ ∪ V₂) := ⟨u₁, Set.mem_union_left V₂ hu₁V₁⟩
    let v₁B : ↥(V₁ ∪ V₂) := ⟨v₁, Set.mem_union_left V₂ hv₁V₁⟩
    let u₂B : ↥(V₁ ∪ V₂) := ⟨u₂, Set.mem_union_right V₁ hu₂V₂⟩
    have r_u₂ : B.Reachable xB u₂B :=
      (bipartiteCutGraph_adj_left hxV₁ hu₂V₂ (mem_partM.mp hu₂).1).reachable
    have r_u₁ : B.Reachable xB u₁B :=
      r_u₂.trans (bipartiteCutGraph_adj_right hu₂V₂ hu₁V₁ hu₁₂_adj.symm).reachable
    have r_v₁ : B.Reachable xB v₁B :=
      r_u₂.trans (bipartiteCutGraph_adj_right hu₂V₂ hv₁V₁ (hadj_D_M v₁ hv₁ u₂ hu₂).symm).reachable
    have hconnB : B.Connected :=
      (connected_iff_exists_forall_reachable _).mpr ⟨xB, fun ⟨z, hz⟩ => by
        by_cases hz₁ : z ∈ V₁
        · have hz₁' := hz₁
          simp only [V₁, Finset.mem_coe, V₁F, Finset.mem_insert, Finset.mem_singleton] at hz₁'
          rcases hz₁' with hzx | hzu₁ | hzv₁
          · exact bip_reach_of_val hzx (Set.mem_union_left V₂ hxV₁) Reachable.rfl
          · exact bip_reach_of_val hzu₁ (Set.mem_union_left V₂ hu₁V₁) r_u₁
          · exact bip_reach_of_val hzv₁ (Set.mem_union_left V₂ hv₁V₁) r_v₁
        · have hzV₂ : z ∈ V₂ := by simpa [V₂] using hz₁
          rcases eq_or_mem_part G x y z with hzx | hzy | hzM | hzX | hzY | hzD
          · exact (hz₁ (hzx ▸ hxV₁)).elim
          · exact bip_reach_of_val hzy (Set.mem_union_right V₁ hyV₂)
              (r_u₁.trans
                (bipartiteCutGraph_adj_left hu₁V₁ hyV₂ (mem_partM.mp hu₁).2.symm).reachable)
          · exact (bipartiteCutGraph_adj_left hxV₁ hzV₂ (mem_partM.mp hzM).1).reachable
          · rw [hX] at hzX; exact (Finset.notMem_empty z hzX).elim
          · rw [hY] at hzY; exact (Finset.notMem_empty z hzY).elim
          · rw [hv₁_eq] at hzD
            exact (hz₁ (by rw [Finset.mem_singleton.mp hzD]; exact hv₁V₁)).elim⟩
    obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph hdisj hxV₁ hv₁V₁ hxv₁ hu₂V₂ hu₃V₂
      (Ne.symm hu₃_n.2) (mem_partM.mp hu₂).1 (hadj_D_M v₁ hv₁ u₂ hu₂).symm
      (hadj_D_M v₁ hv₁ u₃ hu₃) (mem_partM.mp hu₃).1.symm
    exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB
      ⟨xB, c, hc⟩

/-- If `G` is a connected graph of order at least `7` with `muTwo G ≥ |V|` and `(x, y)` is an
extremal distance-two pair with `(partD G x y).Nonempty` and `partY G x y = ∅`, then `G` has two
completely independent spanning trees. -/
theorem hasCISTs_two_of_partY_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) (hconn : G.Connected) {x y : V}
    (hxy : IsExtremalDistTwoPair G x y) (hDne : (partD G x y).Nonempty)
    (hY : partY G x y = ∅) :
    HasCISTs G 2 :=
  hasCISTs_of_hasCISTPartition hconn (by decide)
    (hasCISTPartition_two_of_partY_eq_empty hn hmu hconn hxy hDne hY)

end Papers.arxiv_2502_11522
