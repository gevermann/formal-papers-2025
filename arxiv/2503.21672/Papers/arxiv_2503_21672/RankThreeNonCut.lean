module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Galliot, Valentin Gledel, Aline
   Parreau, "The Avoider-Enforcer game on hypergraphs of rank 3", arXiv:2503.21672,
   https://arxiv.org/abs/2503.21672. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21672.RankThreeChains

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Non-Cut Vertices, Cycle/Prism Structure, and Rank-3 Deletion Lemmas

Structural hypergraph results for Section 4 of `arXiv:2503.21672v1`: neighborhood cardinality and
deletion-component degree bounds, Claims `\ref{claim_NonCut3}` and `\ref{claim_NonCut4}`,
Lemmas `\ref{lem:NonCut2}`, `\ref{lem:NonCut1}`, and `\ref{lem:cycleprism}`, and edge-pairing /
update properties of hypergraph cycles and prisms.

## Main declarations

- `Papers.arxiv_2503_21672.degree_pos_of_isConnected_not_isIsolatedVertex`
- `Papers.arxiv_2503_21672.ncard_neighborSet_eq_two_mul_degree`
- `Papers.arxiv_2503_21672.claim_NonCut3`, `Papers.arxiv_2503_21672.claim_NonCut4`
- `Papers.arxiv_2503_21672.lem_NonCut2`, `Papers.arxiv_2503_21672.lem_NonCut1`
- `Papers.arxiv_2503_21672.lem_cycleprism`
- `Papers.arxiv_2503_21672.IsHypergraphCycle.exists_pairing_sets`
- `Papers.arxiv_2503_21672.IsPrism.exists_neighbor`,
  `Papers.arxiv_2503_21672.IsPrism.contractVertex_deleteVertex_props`

## Source correspondence

- `main.tex` (`arXiv:2503.21672v1`, lines 700–702, 742–822,
  852–870): pairing of a cycle, prism neighborhood update, Claim `\ref{claim_NonCut3}`, Claim
  `\ref{claim_NonCut4}`, Lemma `\ref{lem:NonCut2}`, Lemma `\ref{lem:NonCut1}`, and Lemma
  `\ref{lem:cycleprism}`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2503_21672

private lemma ncard_le_one_of_subsingleton {V : Type*} {s : Set V} (hs : s.Subsingleton) :
    s.ncard ≤ 1 := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨_, rfl⟩ <;> simp

private lemma subsingleton_of_ncard_le_one {V : Type*} {s : Set V} (hs : s.Finite)
    (hle : s.ncard ≤ 1) : s.Subsingleton := by
  by_contra hns; obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hns
  have := (Set.ncard_pair hab).symm.trans_le
    (Set.ncard_le_ncard (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)) hs); omega

private lemma eq_of_degree_one {V : Type*} {H : Hypergraph V} {v : V} {e₁ e₂ : Set V}
    (hd : H.degree v = 1) (h1 : e₁ ∈ E(H)) (hv1 : v ∈ e₁) (h2 : e₂ ∈ E(H)) (hv2 : v ∈ e₂) :
    e₁ = e₂ := by
  obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp (Hypergraph.degree_def H v ▸ hd)
  exact (Set.mem_singleton_iff.mp (hk ▸ Hypergraph.mem_incEdges_iff.mpr ⟨h1, hv1⟩)).trans
    (Set.mem_singleton_iff.mp (hk ▸ Hypergraph.mem_incEdges_iff.mpr ⟨h2, hv2⟩)).symm

private lemma incEdges_eq_singleton_of_degree_one {V : Type*} {H : Hypergraph V} {v : V}
    {e : Set V} (hd : H.degree v = 1) (he : e ∈ E(H)) (hve : v ∈ e) :
    H.incEdges v = {e} := by
  obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp (Hypergraph.degree_def H v ▸ hd)
  exact (Set.mem_singleton_iff.mp (hk ▸ Hypergraph.mem_incEdges_iff.mpr ⟨he, hve⟩)) ▸ hk

private lemma eq_triple_of_mem {V : Type*} {a b c : V} {s : Set V} (hs : s.Finite)
    (hle : s.ncard ≤ 3) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : s = {a, b, c} := by
  have h3 : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) ((Set.finite_singleton c).insert b),
      Set.ncard_pair hbc]
  exact (Set.eq_of_subset_of_ncard_le (Set.insert_subset ha (Set.insert_subset hb
    (Set.singleton_subset_iff.mpr hc))) (h3 ▸ hle) hs).symm

private lemma walk_inter_eq {V : Type*} {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) {k : ℕ} (hk : k + 1 < es.length) {u v : V}
    (hu1 : u ∈ es[k]) (hu2 : u ∈ es[k + 1]) (hv1 : v ∈ es[k]) (hv2 : v ∈ es[k + 1]) :
    u = v := by
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hw.inter_ncard_eq_one k hk)
  exact (Set.mem_singleton_iff.mp (hx ▸ Set.mem_inter hu1 hu2)).trans
    (Set.mem_singleton_iff.mp (hx ▸ Set.mem_inter hv1 hv2)).symm

section DegreesAndNeighbors

variable {V : Type*}

/-- In a connected `3`-uniform hypergraph that is not an isolated vertex, every vertex has a
distinct vertex in `V(H)`. -/
theorem exists_ne_mem_vertexSet_of_not_isIsolatedVertex {H : Hypergraph V}
    (hu : H.IsUniform 3) (hni : ¬ IsIsolatedVertex H) {x : V} (hx : x ∈ V(H)) :
    ∃ w ∈ V(H), w ≠ x := by
  by_contra hnone; push Not at hnone
  have hVx : V(H) = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, hnone⟩
  have hE : E(H) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    have hle := (Set.ncard_le_ncard (hVx ▸ H.subset_vertexSet_of_mem_edgeSet he)
      (Set.finite_singleton x)).trans_eq (Set.ncard_singleton x)
    have h3 := hu.ncard_eq he; omega
  exact hni ((isIsolatedVertex_def H).mpr ⟨x, hVx, hE⟩)

/-- Every vertex of a finite connected `3`-uniform hypergraph that is not an isolated vertex has
positive degree. -/
theorem degree_pos_of_isConnected_not_isIsolatedVertex {H : Hypergraph V} (hV : V(H).Finite)
    (hc : H.IsConnected) (hu : H.IsUniform 3) (hni : ¬ IsIsolatedVertex H)
    {v : V} (hv : v ∈ V(H)) : 1 ≤ H.degree v := by
  obtain ⟨w, hw, hwx⟩ := exists_ne_mem_vertexSet_of_not_isIsolatedVertex hu hni hv
  by_contra h0
  have hinc0 : H.incEdges v = ∅ :=
    (Set.ncard_eq_zero (H.finite_incEdges hV v)).mp (Hypergraph.degree_def H v ▸ by omega)
  have hnotv : ∀ e ∈ E(H), v ∉ e := fun e he hve ↦
    Set.notMem_empty e (hinc0 ▸ Hypergraph.mem_incEdges_iff.mpr ⟨he, hve⟩)
  have hfix : ∀ z : V, Relation.ReflTransGen H.Adj v z → z = v := fun z hrel ↦ by
    induction hrel using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head _ _ hab _ _ => rcases hab with ⟨e, he, hva, _⟩; exact False.elim (hnotv e he hva)
  exact hwx (hfix w (hc.2 hv hw).2.2)

/-- In a finite linear `3`-uniform hypergraph `H`, `|(H.neighborSet y)| = 2 * H.degree y`. -/
theorem ncard_neighborSet_eq_two_mul_degree {H : Hypergraph V} (hV : V(H).Finite)
    (hlin : H.IsLinear) (hu : H.IsUniform 3) (y : V) :
    (H.neighborSet y).ncard = 2 * H.degree y := by
  classical
  have hNfin : (H.neighborSet y).Finite := hV.subset (H.neighborSet_subset_vertexSet y)
  have hEfin : (H.incEdges y).Finite := H.finite_incEdges hV y
  let Ny := hNfin.toFinset; let Ey := hEfin.toFinset
  have hNy_eq : Ny = Ey.biUnion fun e ↦ Ny.filter (· ∈ e) := by
    ext w; simp only [Ny, Ey, Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_filter,
      Hypergraph.mem_neighborSet_iff, Hypergraph.mem_incEdges_iff]
    exact ⟨fun ⟨hwy, e, he, hy, hw⟩ ↦ ⟨e, ⟨he, hy⟩, ⟨hwy, e, he, hy, hw⟩, hw⟩,
      fun ⟨_, _, hN, _⟩ ↦ hN⟩
  have hdisj : (Ey : Set (Set V)).PairwiseDisjoint fun e ↦ Ny.filter (· ∈ e) :=
    fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
    simp only [Ny, Ey, Finset.mem_coe, Set.Finite.mem_toFinset, Finset.mem_filter,
      Hypergraph.mem_neighborSet_iff, Hypergraph.mem_incEdges_iff] at he₁ he₂ hw₁ hw₂
    exact hw₁.1.1 (hlin.inter_subsingleton he₁.1 he₂.1 hne ⟨hw₁.2, hw₂.2⟩ ⟨he₁.2, he₂.2⟩)
  have hcard_e : ∀ e ∈ Ey, (Ny.filter (· ∈ e)).card = 2 := fun e he ↦ by
    have he' : e ∈ E(H) ∧ y ∈ e := by simpa [Ey, Hypergraph.mem_incEdges_iff] using he
    have hset : ((Ny.filter (· ∈ e) : Finset V) : Set V) = e \ {y} := by
      ext w; simp only [Ny, Finset.coe_filter, Set.mem_ofPred_eq, Set.Finite.mem_toFinset,
        Hypergraph.mem_neighborSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hwy, hwe⟩ ↦ ⟨hwe, hwy.1⟩, fun ⟨hwe, hwy⟩ ↦ ⟨⟨hwy, e, he'.1, he'.2, hwe⟩, hwe⟩⟩
    rw [← Set.ncard_coe_finset, hset,
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr he'.2) (Set.finite_singleton y),
      hu.ncard_eq he'.1, Set.ncard_singleton]
  rw [Set.ncard_eq_toFinset_card _ hNfin]; change Ny.card = 2 * H.degree y
  rw [hNy_eq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_e, Finset.sum_const,
    smul_eq_mul, mul_comm, Hypergraph.degree_def, Set.ncard_eq_toFinset_card _ hEfin]

/-- For `e ∈ E(H)` with `y ∈ e` in a finite linear `3`-uniform hypergraph, removing `e` leaves
`2 * H.degree y - 2` neighbors of `y`. -/
theorem ncard_neighborSet_sdiff_edge {H : Hypergraph V} (hV : V(H).Finite)
    (hlin : H.IsLinear) (hu : H.IsUniform 3) {y : V} {e : Set V}
    (he : e ∈ E(H)) (hye : y ∈ e) :
    (H.neighborSet y \ e).ncard = 2 * H.degree y - 2 := by
  have hNfin : (H.neighborSet y).Finite := hV.subset (H.neighborSet_subset_vertexSet y)
  have hint : e ∩ H.neighborSet y = e \ {y} := by
    ext w; simp only [Set.mem_inter_iff, Hypergraph.mem_neighborSet_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hwe, hwy⟩ ↦ ⟨hwe, hwy.1⟩, fun ⟨hwe, hwy⟩ ↦ ⟨hwe, hwy, e, he, hye, hwe⟩⟩
  have hsdiff : H.neighborSet y \ e = H.neighborSet y \ (e ∩ H.neighborSet y) := by ext; simp
  have h2 : (e ∩ H.neighborSet y).ncard = 2 := by
    rw [hint, Set.ncard_sdiff (Set.singleton_subset_iff.mpr hye) (Set.finite_singleton y),
      hu.ncard_eq he, Set.ncard_singleton]
  rw [hsdiff, Set.ncard_sdiff Set.inter_subset_right (hNfin.subset Set.inter_subset_right),
    h2, ncard_neighborSet_eq_two_mul_degree hV hlin hu y]

/-- Existence of a vertex `u ∈ V(H)` maximizing `H.dist x u` and, among maximizers, minimizing
`H.degree u`. -/
theorem exists_dist_max_degree_min {H : Hypergraph V} (hV : V(H).Finite)
    (hne : V(H).Nonempty) (x : V) :
    ∃ u ∈ V(H), (∀ v ∈ V(H), H.dist x v ≤ H.dist x u) ∧
      (∀ v ∈ V(H), H.dist x v = H.dist x u → H.degree u ≤ H.degree v) := by
  classical
  have hne_fin : hV.toFinset.Nonempty := ⟨hne.choose, hV.mem_toFinset.mpr hne.choose_spec⟩
  obtain ⟨w₀, hw₀, hw₀_max⟩ := hV.toFinset.exists_max_image (fun v ↦ H.dist x v) hne_fin
  let S := hV.toFinset.filter (fun v ↦ H.dist x v = H.dist x w₀)
  obtain ⟨u, huS, hu_min⟩ := S.exists_min_image H.degree ⟨w₀, Finset.mem_filter.mpr ⟨hw₀, rfl⟩⟩
  obtain ⟨hu_mem, hud⟩ := Finset.mem_filter.mp huS
  refine ⟨u, hV.mem_toFinset.mp hu_mem, fun v hv ↦ hud ▸ hw₀_max v (hV.mem_toFinset.mpr hv),
    fun v hv hdv ↦ hu_min v (Finset.mem_filter.mpr ⟨hV.mem_toFinset.mpr hv, hdv.trans hud⟩)⟩

/-- In a component `C ∈ (deleteVertex H y).components`, the incident edges at `v ∈ C` in
`(deleteVertex H y).induce C` are precisely the edges of `H` incident to `v` that avoid `y`. -/
theorem incEdges_induce_component_deleteVertex {H : Hypergraph V} (y : V)
    {C : Set V} (hC : C ∈ (deleteVertex H y).components) {v : V} (hv : v ∈ C) :
    ((deleteVertex H y).induce C).incEdges v = {e ∈ H.incEdges v | y ∉ e} := by
  ext e; simp only [Hypergraph.mem_incEdges_iff, Hypergraph.mem_induce_edgeSet_iff,
    mem_deleteVertex_edgeSet_iff]
  refine ⟨fun ⟨⟨⟨he, hye⟩, _⟩, hve⟩ ↦ ⟨⟨he, hve⟩, hye⟩,
    fun ⟨⟨he, hve⟩, hye⟩ ↦ ⟨⟨⟨he, hye⟩, ?_⟩, hve⟩⟩
  exact (deleteVertex H y).componentOf_eq_of_mem_components hC hv ▸
    (deleteVertex H y).subset_componentOf_of_mem_edgeSet
      (mem_deleteVertex_edgeSet_iff.mpr ⟨he, hye⟩) hve

/-- Degree relation between `H` and `(deleteVertex H y).induce C` at any vertex `v ∈ C` when `H`
is linear and finite. -/
theorem degree_induce_component_deleteVertex {H : Hypergraph V} (hV : V(H).Finite)
    (hlin : H.IsLinear) (y : V) {C : Set V} (hC : C ∈ (deleteVertex H y).components)
    {v : V} (hv : v ∈ C) :
    (((deleteVertex H y).induce C).degree v ≤ H.degree v ∧
      H.degree v ≤ ((deleteVertex H y).induce C).degree v + 1) ∧
      (H.degree v = ((deleteVertex H y).induce C).degree v + 1 ↔ v ∈ H.neighborSet y) := by
  set H' := (deleteVertex H y).induce C
  have hvy : v ≠ y :=
    (deleteVertex_vertexSet H y ▸ (deleteVertex H y).subset_vertexSet_of_mem_components hC hv).2
  have hinc_eq := incEdges_induce_component_deleteVertex y hC hv
  have hfin_H : (H.incEdges v).Finite := H.finite_incEdges hV v
  have hsub : H'.incEdges v ⊆ H.incEdges v := fun e he ↦ (hinc_eq ▸ he).1
  have hle : H'.degree v ≤ H.degree v := by
    rw [Hypergraph.degree_def, Hypergraph.degree_def]; exact Set.ncard_le_ncard hsub hfin_H
  have hdiff_sub : (H.incEdges v \ H'.incEdges v).Subsingleton := by
    intro e₁ he₁ e₂ he₂; by_contra hne
    have hy₁ : y ∈ e₁ := by by_contra h; exact he₁.2 (hinc_eq ▸ ⟨he₁.1, h⟩)
    have hy₂ : y ∈ e₂ := by by_contra h; exact he₂.2 (hinc_eq ▸ ⟨he₂.1, h⟩)
    exact hvy (hlin.inter_subsingleton he₁.1.1 he₂.1.1 hne ⟨he₁.1.2, he₂.1.2⟩ ⟨hy₁, hy₂⟩)
  have hdiff_le := ncard_le_one_of_subsingleton hdiff_sub
  have hadd : (H.incEdges v \ H'.incEdges v).ncard + H'.degree v = H.degree v := by
    rw [Hypergraph.degree_def, Hypergraph.degree_def]
    exact Set.ncard_sdiff_add_ncard_of_subset hsub hfin_H
  refine ⟨⟨hle, by omega⟩, ?_⟩; rw [Hypergraph.mem_neighborSet_iff]; constructor
  · intro heq; have hpos : 0 < (H.incEdges v \ H'.incEdges v).ncard := by omega
    obtain ⟨e, he⟩ := (Set.ncard_pos hfin_H.sdiff).mp hpos
    exact ⟨hvy, e, he.1.1, Classical.byContradiction fun h ↦ he.2 (hinc_eq ▸ ⟨he.1, h⟩), he.1.2⟩
  · rintro ⟨_, e, he, hye, hve⟩
    have := (Set.ncard_pos hfin_H.sdiff).mpr ⟨e, Hypergraph.mem_incEdges_iff.mpr ⟨he, hve⟩,
      fun (h : e ∈ H'.incEdges v) ↦ (hinc_eq ▸ h).2 hye⟩; omega

/-- If a connected component `C` of `H^{-y}` contains `H.neighborSet y` and `H` is connected, then
`C = V(H^{-y})` (i.e. `H^{-y}` is connected). -/
theorem component_eq_vertexSet_deleteVertex_of_neighborSet_subset {H : Hypergraph V}
    (hc : H.IsConnected) (y : V) {C : Set V} (hC : C ∈ (deleteVertex H y).components)
    (hsub : H.neighborSet y ⊆ C) : C = V(deleteVertex H y) := by
  refine Set.Subset.antisymm ((deleteVertex H y).subset_vertexSet_of_mem_components hC) ?_
  intro u hu; obtain ⟨huH, huy⟩ := deleteVertex_vertexSet H y ▸ hu
  by_cases hy : y ∈ V(H)
  · obtain ⟨p⟩ := (Hypergraph.isConnected_iff_exists_walk.mp hc).2 huH hy
    have hreach : ∀ {a b : V} (w : H.Walk a b), b = y → a ≠ y →
        ∃ z ∈ H.neighborSet y, (deleteVertex H y).VertReachable a z := by
      intro a b w; induction w with
      | nil _ => intro hby hay; exact False.elim (hay hby)
      | @cons a v b e he ha hv _ _ ih =>
        intro hby hay; by_cases hye : y ∈ e
        · exact ⟨a, Hypergraph.mem_neighborSet_iff.mpr ⟨hay, e, he, hye, ha⟩,
            Hypergraph.VertReachable.refl (by simp [H.mem_vertexSet_of_mem_edgeSet he ha, hay])⟩
        · obtain ⟨z, hzN, hvr⟩ := ih hby (fun h ↦ hye (h ▸ hv))
          exact ⟨z, hzN, (Hypergraph.VertReachable.of_mem_edgeSet
            (mem_deleteVertex_edgeSet_iff.mpr ⟨he, hye⟩) ha hv).trans hvr⟩
    obtain ⟨z, hzN, huz⟩ := hreach p rfl huy
    exact (deleteVertex H y).componentOf_eq_of_mem_components hC (hsub hzN) ▸
      Hypergraph.mem_componentOf_iff.mpr huz.symm
  · obtain ⟨z, hzC⟩ := (deleteVertex H y).nonempty_of_mem_components hC
    have hzH : z ∈ V(H) := (deleteVertex_vertexSet H y ▸
      (deleteVertex H y).subset_vertexSet_of_mem_components hC hzC).1
    have hdel_eq : deleteVertex H y = H := by
      ext v
      · simp only [deleteVertex_vertexSet, Set.mem_sdiff, Set.mem_singleton_iff,
          and_iff_left_iff_imp]; rintro hv rfl; exact hy hv
      · simp only [mem_deleteVertex_edgeSet_iff, and_iff_left_iff_imp]
        intro he hye; exact hy (H.mem_vertexSet_of_mem_edgeSet he hye)
    exact (deleteVertex H y).componentOf_eq_of_mem_components hC hzC ▸
      Hypergraph.mem_componentOf_iff.mpr (by rw [hdel_eq]; exact hc.2 hzH huH)

end DegreesAndNeighbors

section NonCutVertices

variable {V : Type*}

private lemma abChain_prefix_of_mem_idx {P : Hypergraph V} {a b c : V} {es : List (Set V)}
    (hac : a ≠ c) (hrep : RepresentsABChain P a b es)
    {i : ℕ} (hi : i < es.length) (hci : c ∈ es[i]) :
    ∃ (Q : Hypergraph V) (qs : List (Set V)),
      Q.IsSubhypergraph P ∧ RepresentsABChain Q a c qs ∧ qs.length ≤ i + 1 := by
  classical
  rw [representsABChain_def] at hrep; rcases hrep with ⟨_, _, hw, h3, ha0, ha_only, -⟩
  have hex : ∃ k, ∃ _ : k < es.length, c ∈ es[k] := ⟨i, hi, hci⟩
  let k := Nat.find hex; have ⟨hk, hck⟩ := Nat.find_spec hex
  have hkle : k ≤ i := Nat.find_min' hex ⟨hi, hci⟩
  let qs := es.take (k + 1)
  have hqs_len : qs.length = k + 1 := List.length_take_of_le (by omega)
  have hQsub : (walkHypergraph qs).IsSubhypergraph P :=
    ⟨fun _ h ↦ hw.vertexSet_eq ▸ Set.sUnion_mono (fun _ h' ↦
        List.mem_of_mem_take h') (walkHypergraph_vertexSet qs ▸ h),
      fun _ h ↦ hw.edgeSet_eq ▸ List.mem_of_mem_take (walkHypergraph_edgeSet qs ▸ h)⟩
  refine ⟨walkHypergraph qs, qs, hQsub, (representsABChain_def _ _ _ _).mpr
    ⟨hqs_len ▸ Nat.succ_pos k, hac, formsLinearSimpleWalk_take hw (by omega) (by omega),
      fun e he ↦ h3 e (List.mem_of_mem_take he), ?_, fun r hr har ↦ ?_, ?_, fun r hr hcr ↦ ?_⟩,
    by omega⟩
  · exact (List.getElem_take : qs[0]'(hqs_len ▸ Nat.succ_pos k) = es[0]) ▸ ha0
  · rw [(List.getElem_take : qs[r] = es[r])] at har; exact ha_only r (by omega) har
  · exact (by rw [List.getElem_take]; congr 1; omega :
      qs[qs.length - 1]'(hqs_len ▸ Nat.sub_lt (Nat.succ_pos k) Nat.one_pos) = es[k]) ▸ hck
  · have := Nat.find_min' hex ⟨by omega, (List.getElem_take : qs[r] = es[r]) ▸ hcr⟩; omega

private lemma dist_max_ne_of_not_isIsolatedVertex {V : Type*} {H : Hypergraph V}
    (hc : H.IsConnected) (hu : H.IsUniform 3) (hni : ¬ IsIsolatedVertex H) {x u : V}
    (hx : x ∈ V(H)) (hmax : ∀ v ∈ V(H), H.dist x v ≤ H.dist x u) : u ≠ x := by
  obtain ⟨w, hw, hwx⟩ := exists_ne_mem_vertexSet_of_not_isIsolatedVertex hu hni hx
  have hdw := Nat.pos_of_ne_zero fun h0 ↦ hwx ((hc.dist_eq_zero_iff hx hw).mp h0).symm
  exact fun h ↦ by subst h; have := lt_of_lt_of_le hdw (hmax w hw); simp at this

/-- Claim `\ref{claim_NonCut3}`: if `u` maximizes `H.dist x ·` and `y ∈ V(H^{-u})` is not in
the same connected component of `H^{-u}` as `x`, then `H.dist x y = H.dist x u` and there exists
an edge `e_y ∈ E(H)` containing `{u, y}` that is the unique edge containing `u` in every shortest
`xy`-chain in `H`. -/
theorem claim_NonCut3 {H : Hypergraph V} (hc : H.IsConnected) (hlin : H.IsLinear)
    (hu : H.IsUniform 3) (hni : ¬ IsIsolatedVertex H) {x u y : V} (hx : x ∈ V(H))
    (hmax : ∀ v ∈ V(H), H.dist x v ≤ H.dist x u)
    (hyV : y ∈ V(deleteVertex H u)) (hny : ¬ (deleteVertex H u).VertReachable x y) :
    H.dist x y = H.dist x u ∧
      ∃ e_y ∈ E(H), u ∈ e_y ∧ y ∈ e_y ∧
        ∀ (P : Hypergraph V) (es : List (Set V)),
          P.IsSubhypergraph H → RepresentsABChain P x y es → es.length = H.dist x y →
          e_y ∈ E(P) ∧ (∀ e ∈ E(P), u ∈ e → e = e_y) ∧
          es.getLast? = some e_y ∧ ∀ i (hi : i + 1 < es.length), u ∉ es[i] := by
  have hux : u ≠ x := dist_max_ne_of_not_isIsolatedVertex hc hu hni hx hmax
  obtain ⟨hyH, hyu⟩ := deleteVertex_vertexSet H u ▸ hyV
  have hxy : x ≠ y := fun h ↦
    hny (h ▸ Hypergraph.VertReachable.refl (deleteVertex_vertexSet H u ▸ ⟨hx, hux.symm⟩))
  have hchain : ∀ {P : Hypergraph V} {es : List (Set V)}, P.IsSubhypergraph H →
      RepresentsABChain P x y es → es.length = H.dist x y →
      H.dist x y = H.dist x u ∧
        (∃ hpos : 0 < es.length, u ∈ es[es.length - 1]'(Nat.sub_lt hpos Nat.one_pos)) ∧
        ∀ i (hi : i + 1 < es.length), u ∉ es[i] := by
    intro P es hPsub hrep hlen
    rcases (representsABChain_def P x y es).mp hrep with ⟨hpos, _, hwalk, _, hx0, _, hyl, _⟩
    have huP : u ∈ V(P) := by_contra fun huP ↦ hny ((hwalk.isConnected.2
      (P.mem_vertexSet_of_mem_edgeSet (by rw [hwalk.edgeSet_eq]; exact List.getElem_mem hpos) hx0)
      (P.mem_vertexSet_of_mem_edgeSet
        (by rw [hwalk.edgeSet_eq]; exact List.getElem_mem (by omega)) hyl)).of_isSubhypergraph
      ⟨fun v hv ↦ deleteVertex_vertexSet H u ▸ ⟨hPsub.1 hv, fun h ↦ huP (h ▸ hv)⟩,
        fun e he ↦ mem_deleteVertex_edgeSet_iff.mpr
          ⟨hPsub.2 he, fun h ↦ huP (P.mem_vertexSet_of_mem_edgeSet he h)⟩⟩)
    obtain ⟨i, hi, hui⟩ : ∃ i, ∃ _ : i < es.length, u ∈ es[i] := by
      obtain ⟨e, he, hue⟩ := Set.mem_sUnion.mp (hwalk.vertexSet_eq ▸ huP)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (show e ∈ es from he); exact ⟨i, hi, hue⟩
    have hge_y : ∀ k (hk : k < es.length), u ∈ es[k] → H.dist x u ≤ k + 1 := fun k hk huk ↦ by
      obtain ⟨Q, qs, hQP, hQrep, hqlen⟩ := abChain_prefix_of_mem_idx hux.symm hrep hk huk
      exact (dist_le_representsABChain_length (hQP.trans hPsub) hQrep).trans hqlen
    have hdu_k := hge_y i hi hui; have hdy_le := hmax y hyH
    have hieq : i = es.length - 1 := by omega
    refine ⟨by omega, ⟨hpos, hieq ▸ hui⟩, fun j hj huj ↦ ?_⟩
    have := hge_y j (by omega) huj; omega
  obtain ⟨P₀, es₀, hP₀sub, hrep₀, hlen₀⟩ := exists_shortest_abChain hc hlin hu hx hyH hxy
  obtain ⟨hdist_eq, ⟨hpos₀, hu_last₀⟩, -⟩ := hchain hP₀sub hrep₀ hlen₀
  rcases (representsABChain_def P₀ x y es₀).mp hrep₀ with ⟨_, _, hwalk₀, _, _, _, hy_last₀, _⟩
  let e_y := es₀[es₀.length - 1]'(Nat.sub_lt hpos₀ Nat.one_pos)
  have he_yH : e_y ∈ E(H) := hP₀sub.2 (hwalk₀.edgeSet_eq ▸ List.getElem_mem _)
  refine ⟨hdist_eq, e_y, he_yH, hu_last₀, hy_last₀, fun P es hPsub hrep hlen ↦ ?_⟩
  obtain ⟨_, ⟨hpos, hu_last⟩, hnot_early⟩ := hchain hPsub hrep hlen
  rcases (representsABChain_def P x y es).mp hrep with ⟨_, _, hwalk, _, _, _, hy_last, _⟩
  have he_lastH : es[es.length - 1]'(Nat.sub_lt hpos Nat.one_pos) ∈ E(H) :=
    hPsub.2 (hwalk.edgeSet_eq ▸ List.getElem_mem _)
  have heq : es[es.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = e_y := by
    by_contra hne; exact hyu (hlin.inter_subsingleton he_lastH he_yH hne
      ⟨hy_last, hy_last₀⟩ ⟨hu_last, hu_last₀⟩)
  refine ⟨heq ▸ (hwalk.edgeSet_eq ▸ List.getElem_mem (Nat.sub_lt hpos Nat.one_pos)),
    fun e he hue ↦ ?_, ?_, hnot_early⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (by rw [hwalk.edgeSet_eq] at he; exact he)
    have hjeq : j = es.length - 1 := by_contra fun h ↦ hnot_early j (by omega) hue
    subst hjeq; exact heq
  · rw [List.getLast?_eq_some_getLast hwalk.ne_nil, List.getLast_eq_getElem, heq]

private lemma mem_neighborSet_sdiff_not_vertReachable {H : Hypergraph V} (hlin : H.IsLinear)
    {x u y : V} (hyV : y ∈ V(deleteVertex H u)) (hny : ¬ (deleteVertex H u).VertReachable x y)
    {e_y : Set V} (he_y : e_y ∈ E(H)) (hue : u ∈ e_y) (hye : y ∈ e_y)
    {z : V} (hz : z ∈ H.neighborSet y \ e_y) :
    z ∈ V(deleteVertex H u) ∧ ¬ (deleteVertex H u).VertReachable x z := by
  have hyu : y ≠ u := (deleteVertex_vertexSet H u ▸ hyV).2
  have hz_del : z ∈ V(deleteVertex H u) :=
    deleteVertex_vertexSet H u ▸ ⟨H.neighborSet_subset_vertexSet y hz.1, fun h ↦ hz.2 (h ▸ hue)⟩
  obtain ⟨_, f, hf, hyf, hzf⟩ := Hypergraph.mem_neighborSet_iff.mp hz.1
  have huf : u ∉ f := fun huf ↦
    hyu (hlin.inter_subsingleton hf he_y (fun h ↦ hz.2 (h ▸ hzf)) ⟨hyf, hye⟩ ⟨huf, hue⟩)
  exact ⟨hz_del, fun hxz ↦ hny (hxz.trans (Hypergraph.VertReachable.of_mem_edgeSet
    (mem_deleteVertex_edgeSet_iff.mpr ⟨hf, huf⟩) hyf hzf).symm)⟩

/-- Claim `\ref{claim_NonCut4}`: in the setting of Claim `\ref{claim_NonCut3}`, no edge of `H`
has the form `{u, z₁, z₂}` with `z₁, z₂ ∈ H.neighborSet y \ e_y`. -/
theorem claim_NonCut4 {H : Hypergraph V} (hc : H.IsConnected) (hlin : H.IsLinear)
    (hu : H.IsUniform 3) (hni : ¬ IsIsolatedVertex H) {x u y : V} (hx : x ∈ V(H))
    (hmax : ∀ v ∈ V(H), H.dist x v ≤ H.dist x u)
    (hyV : y ∈ V(deleteVertex H u)) (hny : ¬ (deleteVertex H u).VertReachable x y)
    {e_y : Set V} (he_y : e_y ∈ E(H)) (hue : u ∈ e_y) (hye : y ∈ e_y) :
    ∀ z₁ ∈ H.neighborSet y \ e_y, ∀ z₂ ∈ H.neighborSet y \ e_y,
      ({u, z₁, z₂} : Set V) ∉ E(H) := by
  intro z₁ hz₁ z₂ hz₂ he
  obtain ⟨hz₁V, hnz₁⟩ := mem_neighborSet_sdiff_not_vertReachable hlin hyV hny he_y hue hye hz₁
  obtain ⟨hz₂V, hnz₂⟩ := mem_neighborSet_sdiff_not_vertReachable hlin hyV hny he_y hue hye hz₂
  obtain ⟨hd₁, e₁, he₁, hu₁, hz₁e, hfor₁⟩ := claim_NonCut3 hc hlin hu hni hx hmax hz₁V hnz₁
  obtain ⟨hd₂, -⟩ := claim_NonCut3 hc hlin hu hni hx hmax hz₂V hnz₂
  have hux : u ≠ x := dist_max_ne_of_not_isIsolatedVertex hc hu hni hx hmax
  have hx_del : x ∈ V(deleteVertex H u) := deleteVertex_vertexSet H u ▸ ⟨hx, hux.symm⟩
  have hxz₁ : x ≠ z₁ := fun h ↦ hnz₁ (h ▸ Hypergraph.VertReachable.refl hx_del)
  have hxz₂ : x ≠ z₂ := fun h ↦ hnz₂ (h ▸ Hypergraph.VertReachable.refl hx_del)
  obtain ⟨P, es, hPsub, hrep, hlen⟩ :=
    exists_shortest_abChain hc hlin hu hx (deleteVertex_vertexSet H u ▸ hz₁V).1 hxz₁
  rcases (representsABChain_def P x z₁ es).mp hrep with ⟨hpos, _, hwalk, _, hx₀, _, -, hz₁_only⟩
  obtain ⟨_, _, hgetLast, hnot_early⟩ := hfor₁ P es hPsub hrep hlen
  have he₁_eq : e₁ = ({u, z₁, z₂} : Set V) := by
    by_contra hne; exact (deleteVertex_vertexSet H u ▸ hz₁V).2
      (hlin.inter_subsingleton he₁ he hne ⟨hz₁e, by simp⟩ ⟨hu₁, by simp⟩)
  have hlast_eq : es[es.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = ({u, z₁, z₂} : Set V) := by
    rw [List.getLast?_eq_some_getLast hwalk.ne_nil, Option.some.injEq,
      List.getLast_eq_getElem] at hgetLast; exact hgetLast.trans he₁_eq
  have hlen2 : 2 ≤ es.length := by
    by_contra hlt1
    have h0_eq : es[0]'hpos = es[es.length - 1]'(Nat.sub_lt hpos Nat.one_pos) := by congr 1; omega
    have hx_in : x ∈ ({u, z₁, z₂} : Set V) := hlast_eq ▸ h0_eq ▸ hx₀
    exact hx_in.elim hux.symm fun h ↦ h.elim hxz₁ fun h' ↦ hxz₂ (Set.mem_singleton_iff.mp h')
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp (hwalk.inter_ncard_eq_one (es.length - 2) (by omega))
  have hvm := (Set.mem_inter_iff _ _ _).mp (hv ▸ Set.mem_singleton v)
  have hv_last : v ∈ ({u, z₁, z₂} : Set V) := hlast_eq ▸ (by congr 1; omega :
    es[es.length - 2 + 1]'(by omega) = es[es.length - 1]'(Nat.sub_lt hpos Nat.one_pos)) ▸ hvm.2
  have hv_eq_z₂ : v = z₂ := hv_last.elim
    (fun h ↦ False.elim (hnot_early (es.length - 2) (by omega) (h ▸ hvm.1)))
    fun h ↦ h.elim (fun h ↦ by have := hz₁_only (es.length - 2) (by omega) (h ▸ hvm.1); omega)
      Set.mem_singleton_iff.mp
  obtain ⟨Q, qs, hQP, hQrep, hqlen⟩ :=
    abChain_prefix_of_mem_idx hxz₂ hrep (by omega : es.length - 2 < es.length) (hv_eq_z₂ ▸ hvm.1)
  have hdz₂_le := dist_le_representsABChain_length (hQP.trans hPsub) hQrep; omega

/-- Lemma `\ref{lem:NonCut2}`: in a finite connected reduced linear `3`-uniform hypergraph `H`
that is not an isolated vertex, if `u ∈ V(H)` maximizes `H.dist x ·` and minimizes `H.degree`
among maximizers, then `u` is a non-cut vertex of `H`. -/
theorem lem_NonCut2 {H : Hypergraph V} (hV : V(H).Finite) (hc : H.IsConnected)
    (hred : IsReduced H) (hlin : H.IsLinear) (hu_unif : H.IsUniform 3)
    (hni : ¬ IsIsolatedVertex H) {x u : V} (hx : x ∈ V(H)) (hu : u ∈ V(H))
    (hmax : ∀ v ∈ V(H), H.dist x v ≤ H.dist x u)
    (hmin : ∀ v ∈ V(H), H.dist x v = H.dist x u → H.degree u ≤ H.degree v) :
    IsNonCutVertex H u := by
  classical
  rw [isNonCutVertex_def]; refine ⟨hc, hu, ?_⟩
  have hux : u ≠ x := dist_max_ne_of_not_isIsolatedVertex hc hu_unif hni hx hmax
  have hx_del : x ∈ V(deleteVertex H u) := deleteVertex_vertexSet H u ▸ ⟨hx, hux.symm⟩
  by_contra hdisc; rw [Hypergraph.isConnected_def] at hdisc
  have hex_y : ∃ y ∈ V(deleteVertex H u), ¬ (deleteVertex H u).VertReachable x y := by
    by_contra hnone; push Not at hnone
    exact hdisc ⟨⟨x, hx_del⟩, fun a ha b hb ↦ (hnone a ha).symm.trans (hnone b hb)⟩
  obtain ⟨y, hyV, hny⟩ := hex_y
  obtain ⟨hyH, hyu⟩ := deleteVertex_vertexSet H u ▸ hyV
  obtain ⟨hdy_eq, e_y, he_y, hue, hye, -⟩ := claim_NonCut3 hc hlin hu_unif hni hx hmax hyV hny
  have hdu_le_y : H.degree u ≤ H.degree y := hmin y hyH hdy_eq
  have hdy_pos := degree_pos_of_isConnected_not_isIsolatedVertex hV hc hu_unif hni hyH
  have hclaim4 := claim_NonCut4 hc hlin hu_unif hni hx hmax hyV hny he_y hue hye
  let S := H.neighborSet y \ e_y
  have hex_edge : ∀ z : V, z ∈ S → ∃ e ∈ E(H), u ∈ e ∧ z ∈ e := fun z hz ↦ by
    obtain ⟨hzV, hnz⟩ := mem_neighborSet_sdiff_not_vertReachable hlin hyV hny he_y hue hye hz
    obtain ⟨_, e_z, he_z, hu_z, hz_z, -⟩ := claim_NonCut3 hc hlin hu_unif hni hx hmax hzV hnz
    exact ⟨e_z, he_z, hu_z, hz_z⟩
  let f : V → Set V := fun z ↦ if hz : z ∈ S then (hex_edge z hz).choose else ∅
  have hf_mem : ∀ z ∈ S, f z ∈ H.incEdges u ∧ z ∈ f z := fun z hz ↦ by
    dsimp only [f]; split_ifs; have hs := (hex_edge z hz).choose_spec
    exact ⟨Hypergraph.mem_incEdges_iff.mpr ⟨hs.1, hs.2.1⟩, hs.2.2⟩
  have hf_ne : e_y ∉ f '' S := fun ⟨z, hz, hfe⟩ ↦ hz.2 (hfe ▸ (hf_mem z hz).2)
  have hf_inj : Set.InjOn f S := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    by_contra hne; have h1 := hf_mem z₁ hz₁; have h2 := hf_mem z₂ hz₂
    have heE : f z₁ ∈ E(H) := (Hypergraph.mem_incEdges_iff.mp h1.1).1
    have huz₁ : u ≠ z₁ := fun h ↦ hz₁.2 (h ▸ hue); have huz₂ : u ≠ z₂ := fun h ↦ hz₂.2 (h ▸ hue)
    have he_eq := (eq_triple_of_mem (hu_unif.finite_of_mem heE) (hu_unif.ncard_eq heE).le
      (Hypergraph.mem_incEdges_iff.mp h1.1).2 h1.2 (heq ▸ h2.2) huz₁ huz₂ hne).symm
    exact hclaim4 z₁ hz₁ z₂ hz₂ (he_eq ▸ heE)
  have hS_fin : S.Finite := (hV.subset (H.neighborSet_subset_vertexSet y)).sdiff
  have hsub_inc : insert e_y (f '' S) ⊆ H.incEdges u := Set.insert_subset
    (Hypergraph.mem_incEdges_iff.mpr ⟨he_y, hue⟩) (fun _ ⟨z, hz, hfe⟩ ↦ hfe ▸ (hf_mem z hz).1)
  have hdu_ge : 1 + S.ncard ≤ H.degree u := by
    have hcard_le := Set.ncard_le_ncard hsub_inc (H.finite_incEdges hV u)
    rw [Set.ncard_insert_of_notMem hf_ne (hS_fin.image f), hf_inj.ncard_image,
      ← Hypergraph.degree_def] at hcard_le; omega
  have hS_card : S.ncard = 2 * H.degree y - 2 :=
    ncard_neighborSet_sdiff_edge hV hlin hu_unif he_y hye
  have hdu1 : H.degree u = 1 := by omega
  have hdy1 : H.degree y = 1 := by omega
  have hsub_leaf : {v ∈ e_y | 1 < H.degree v} ⊆ e_y \ {u, y} := fun v ⟨hve, hdv⟩ ↦
    ⟨hve, fun h ↦ h.elim (fun hvu ↦ by rw [hvu, hdu1] at hdv; omega)
      (fun hvy ↦ by rw [Set.mem_singleton_iff.mp hvy, hdy1] at hdv; omega)⟩
  have hdiff1 : (e_y \ {u, y}).ncard = 1 := by
    rw [Set.ncard_sdiff (Set.insert_subset hue (Set.singleton_subset_iff.mpr hye))
      ((Set.finite_singleton y).insert u), hu_unif.ncard_eq he_y,
      Set.ncard_pair fun h ↦ hyu h.symm]
  exact isReduced_iff.mp hred e_y ((isLeafEdge_iff).mpr ⟨he_y,
    (subsingleton_of_ncard_le_one (hu_unif.finite_of_mem he_y).sdiff hdiff1.le).anti hsub_leaf⟩)
    (hu_unif.ncard_eq he_y)

/-- Lemma `\ref{lem:NonCut1}`: any finite connected reduced linear `3`-uniform hypergraph that is
not an isolated vertex has at least two distinct non-cut vertices. -/
theorem lem_NonCut1 {H : Hypergraph V} (hV : V(H).Finite) (hc : H.IsConnected)
    (hred : IsReduced H) (hlin : H.IsLinear) (hu : H.IsUniform 3)
    (hni : ¬ IsIsolatedVertex H) :
    ∃ u v : V, u ≠ v ∧ IsNonCutVertex H u ∧ IsNonCutVertex H v := by
  obtain ⟨x, hx⟩ := hc.1
  obtain ⟨u, huV, hmax₁, hmin₁⟩ := exists_dist_max_degree_min hV hc.1 x
  obtain ⟨v, hvV, hmax₂, hmin₂⟩ := exists_dist_max_degree_min hV ⟨u, huV⟩ u
  exact ⟨u, v, (dist_max_ne_of_not_isIsolatedVertex hc hu hni huV hmax₂).symm,
    lem_NonCut2 hV hc hred hlin hu hni hx huV hmax₁ hmin₁,
    lem_NonCut2 hV hc hred hlin hu hni huV hvV hmax₂ hmin₂⟩

end NonCutVertices

section CycleAndPrismCharacterization

variable {V : Type*}

private lemma induce_component_props {H : Hypergraph V} (hV : V(H).Finite) (hu : H.IsUniform 3)
    (y : V) {C : Set V} (hC : C ∈ (deleteVertex H y).components) :
    C ⊆ V(H) ∧ y ∉ C ∧ V((deleteVertex H y).induce C) = C ∧
      V((deleteVertex H y).induce C).Finite ∧ ((deleteVertex H y).induce C).IsUniform 3 := by
  have hC_del := (deleteVertex H y).subset_vertexSet_of_mem_components hC
  have hC_sub : C ⊆ V(H) := fun v hv ↦ (deleteVertex_vertexSet H y ▸ hC_del hv).1
  have hyC : y ∉ C := fun hyc ↦ (deleteVertex_vertexSet H y ▸ hC_del hyc).2 rfl
  have hVC : V((deleteVertex H y).induce C) = C := by
    rw [Hypergraph.induce_vertexSet, Set.inter_eq_right.mpr hC_del]
  refine ⟨hC_sub, hyC, hVC, by rw [hVC]; exact hV.subset hC_sub, fun g hg ↦
    hu g (mem_deleteVertex_edgeSet_iff.mp (Hypergraph.mem_induce_edgeSet_iff.mp hg).1).1⟩

private lemma degree_induce_bounds {H : Hypergraph V} (H' : Hypergraph V) (hV : V(H).Finite)
    (hlin : H.IsLinear) (y : V) {C : Set V} (hC : C ∈ (deleteVertex H y).components)
    (hH' : H' = (deleteVertex H y).induce C) {v : V} (hv : v ∈ C) :
    H'.degree v ≤ H.degree v ∧ H.degree v ≤ H'.degree v + 1 ∧
      (H.degree v = H'.degree v + 1 ↔ v ∈ H.neighborSet y) := by
  subst hH'; have h := degree_induce_component_deleteVertex hV hlin y hC hv
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma isolated_of_no_leafEdges {H' : Hypergraph V} (hT : IsLinearTree H')
    (hL0 : ({f | IsLeafEdge H' f} : Set (Set V)).ncard = 0)
    (hL_fin : ({f | IsLeafEdge H' f} : Set (Set V)).Finite) :
    ∃ t : V, V(H') = {t} ∧ H'.degree t = 0 := by
  obtain ⟨t, hVt, hEt⟩ := (isIsolatedVertex_def H').mp (prop_leafedge_zero hT fun f hf ↦
    Set.notMem_empty f ((Set.ncard_eq_zero hL_fin).mp hL0 ▸ (hf : f ∈ {f | IsLeafEdge H' f})))
  exact ⟨t, hVt, by rw [Hypergraph.degree_def, Hypergraph.incEdges_def, hEt]; simp⟩

private lemma single_edge_of_one_leafEdge {H' : Hypergraph V} (hV' : V(H').Finite)
    (hT : IsLinearTree H') (hL1 : ({f | IsLeafEdge H' f} : Set (Set V)).ncard = 1) :
    ∃ f, IsLeafEdge H' f ∧ E(H') = {f} ∧ ∀ v ∈ f, H'.degree v = 1 := by
  obtain ⟨f, hf_eq⟩ := Set.ncard_eq_one.mp hL1
  have hfL : IsLeafEdge H' f := show f ∈ {f | IsLeafEdge H' f} from hf_eq ▸ Set.mem_singleton f
  have hEf : E(H') = {f} := (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hfL.mem)
    (by rw [Set.ncard_singleton, ← Hypergraph.size_def, prop_leafedge_one hT hf_eq])
    (H'.finite_edgeSet_of_finite_vertexSet hV')).symm
  refine ⟨f, hfL, hEf, fun v hvf ↦ ?_⟩
  rw [Hypergraph.degree_def, (Set.ext fun g ↦ Hypergraph.mem_incEdges_iff.trans
    (by rw [hEf, Set.mem_singleton_iff]; exact ⟨And.left, fun hg ↦ ⟨hg, hg ▸ hvf⟩⟩) :
    H'.incEdges v = {f}), Set.ncard_singleton]

private lemma walk_of_two_leafEdges {H' : Hypergraph V} (hT : IsLinearTree H')
    {f₁ f₂ : Set V} (hfne : f₁ ≠ f₂) (hfL_eq : ({f | IsLeafEdge H' f} : Set (Set V)) = {f₁, f₂}) :
    ∃ es : List (Set V), FormsLinearSimpleWalk H' es ∧ 2 ≤ es.length ∧
      (∀ (h : 0 < es.length), es[0] = f₁) ∧
      (∀ (h : 0 < es.length), es[es.length - 1]'(Nat.sub_lt h Nat.one_pos) = f₂) := by
  obtain ⟨es, hwalk, hhead, hlast⟩ := prop_leafedge_two hT hfne hfL_eq
  have hpos := List.length_pos_iff.mpr hwalk.ne_nil
  have hlen2 : 2 ≤ es.length := by
    by_contra hlt; have h1 : es.length = 1 := by omega
    rcases List.length_eq_one_iff.mp h1 with ⟨g₀, rfl⟩
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    exact hfne (hhead.symm.trans hlast)
  refine ⟨es, hwalk, hlen2,
    fun _ ↦ by rwa [List.head?_eq_some_head hwalk.ne_nil, Option.some.injEq,
      List.head_eq_getElem] at hhead,
    fun _ ↦ by rwa [List.getLast?_eq_some_getLast hwalk.ne_nil, Option.some.injEq,
      List.getLast_eq_getElem] at hlast⟩

private lemma cycle_of_deg_one_component_isLinearTree {H : Hypergraph V} (hV : V(H).Finite)
    (hc : H.IsConnected) (hred : IsReduced H) (hlin : H.IsLinear) (hu : H.IsUniform 3)
    (hni : ¬ IsIsolatedVertex H) {y : V} (hy : y ∈ V(H)) (hdy1 : H.degree y = 1)
    {C : Set V} (hC : C ∈ (deleteVertex H y).components)
    (hT : IsLinearTree ((deleteVertex H y).induce C)) : IsHypergraphCycle H := by
  classical
  set H' := (deleteVertex H y).induce C
  obtain ⟨hC_sub, hyC, hVC, hV', hu'⟩ := induce_component_props hV hu y hC
  obtain ⟨e, he_inc⟩ := Set.ncard_eq_one.mp (Hypergraph.degree_def H y ▸ hdy1)
  have ⟨heE, hye⟩ := Hypergraph.mem_incEdges_iff.mp (he_inc ▸ Set.mem_singleton e)
  have hN_eq : H.neighborSet y = e \ {y} := by
    ext w; simp only [Hypergraph.mem_neighborSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hwy, f, hf, hyf, hwf⟩ ↦ ⟨?_, hwy⟩, fun ⟨hwe, hwy⟩ ↦ ⟨hwy, e, heE, hye, hwe⟩⟩
    exact (Set.mem_singleton_iff.mp (he_inc ▸ Hypergraph.mem_incEdges_iff.mpr ⟨hf, hyf⟩)) ▸ hwf
  let L : Set (Set V) := {f | IsLeafEdge H' f}
  have hL_fin : L.Finite := (H'.finite_edgeSet_of_finite_vertexSet hV').subset fun _ hf ↦ hf.mem
  by_cases hL0 : L.ncard = 0
  · obtain ⟨t, hVt, hdt'⟩ := isolated_of_no_leafEdges hT hL0 hL_fin
    have htC : t ∈ C := hVC ▸ (hVt ▸ Set.mem_singleton t)
    have hdt_pos := degree_pos_of_isConnected_not_isIsolatedVertex hV hc hu hni (hC_sub htC)
    obtain ⟨_, h2, hiff⟩ := degree_induce_bounds H' hV hlin y hC rfl htC
    have hdt1 : H.degree t = 1 := by omega
    have htN : t ∈ e \ {y} := hN_eq ▸ hiff.mp (by omega)
    have hsub_leaf : {v ∈ e | 1 < H.degree v} ⊆ e \ {y, t} := fun v ⟨hve, hdv⟩ ↦
      ⟨hve, fun h ↦ h.elim (fun hvy ↦ by rw [hvy, hdy1] at hdv; omega)
        fun hvt ↦ by rw [Set.mem_singleton_iff.mp hvt, hdt1] at hdv; omega⟩
    have hdiff1 : (e \ {y, t}).ncard = 1 := by
      rw [Set.ncard_sdiff (Set.insert_subset hye (Set.singleton_subset_iff.mpr htN.1))
        ((Set.finite_singleton t).insert y), hu.ncard_eq heE, Set.ncard_pair fun h ↦ htN.2 h.symm]
    exact (isReduced_iff.mp hred e (isLeafEdge_iff.mpr ⟨heE, (subsingleton_of_ncard_le_one
      (hu.finite_of_mem heE).sdiff hdiff1.le).anti hsub_leaf⟩) (hu.ncard_eq heE)).elim
  by_cases hL1 : L.ncard = 1
  · obtain ⟨f, hfL, _, hdeg_f⟩ := single_edge_of_one_leafEdge hV' hT hL1
    have hf_del := Hypergraph.mem_induce_edgeSet_iff.mp hfL.mem
    have ⟨hfE, hyf⟩ := mem_deleteVertex_edgeSet_iff.mp hf_del.1
    have hsub_leaf : {v ∈ f | 1 < H.degree v} ⊆ f ∩ e := fun v ⟨hvf, hdv⟩ ↦ by
      obtain ⟨_, h2, hiff⟩ := degree_induce_bounds H' hV hlin y hC rfl (hf_del.2 hvf)
      have hdv' : H'.degree v = 1 := hdeg_f v hvf; exact ⟨hvf, (hN_eq ▸ hiff.mp (by omega)).1⟩
    exact False.elim (isReduced_iff.mp hred f (isLeafEdge_iff.mpr ⟨hfE,
      (hlin.inter_subsingleton hfE heE fun h ↦ hyf (h ▸ hye)).anti hsub_leaf⟩) (hu.ncard_eq hfE))
  have hL2 : 2 ≤ L.ncard := by omega
  have hex_w : ∀ f : Set V, f ∈ L → ∃ w ∈ f, H'.degree w = 1 ∧ w ∈ e \ {y} := fun f hfL ↦ by
    have hf_del := Hypergraph.mem_induce_edgeSet_iff.mp hfL.mem
    have hfE : f ∈ E(H) := (mem_deleteVertex_edgeSet_iff.mp hf_del.1).1
    have hns : ¬ {v ∈ f | 1 < H.degree v}.Subsingleton := fun hs ↦
      isReduced_iff.mp hred f (isLeafEdge_iff.mpr ⟨hfE, hs⟩) (hu.ncard_eq hfE)
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Set.not_subsingleton_iff.mp hns
    obtain ⟨w, hwf, hdw_le, hdw_gt⟩ : ∃ w ∈ f, ¬ (1 < H'.degree w) ∧ 1 < H.degree w :=
      if h1 : 1 < H'.degree u₁ then ⟨u₂, hu₂.1, fun h2 ↦ hu12 (hfL.sub ⟨hu₁.1, h1⟩ ⟨hu₂.1, h2⟩),
        hu₂.2⟩ else ⟨u₁, hu₁.1, h1, hu₁.2⟩
    have hdw_pos : 1 ≤ H'.degree w := (Set.ncard_pos (H'.finite_incEdges hV' w)).mpr
      ⟨f, Hypergraph.mem_incEdges_iff.mpr ⟨hfL.mem, hwf⟩⟩
    obtain ⟨_, h2, hiff⟩ := degree_induce_bounds H' hV hlin y hC rfl (hf_del.2 hwf)
    exact ⟨w, hwf, by omega, hN_eq ▸ hiff.mp (by omega)⟩
  let g : Set V → V := fun f ↦ if hf : f ∈ L then (hex_w f hf).choose else y
  have hg_props : ∀ f ∈ L, g f ∈ f ∧ H'.degree (g f) = 1 ∧ g f ∈ e \ {y} := fun f hf ↦ by
    dsimp only [g]; split_ifs; exact (hex_w f hf).choose_spec
  have hg_inj : Set.InjOn g L := fun f₁ hf₁ f₂ hf₂ heq ↦ by
    have hp₁ := hg_props f₁ hf₁; have hp₂ := hg_props f₂ hf₂
    exact eq_of_degree_one hp₁.2.1 hf₁.mem hp₁.1 hf₂.mem (heq ▸ hp₂.1)
  have hL_le2 : L.ncard ≤ 2 := by
    rw [← hg_inj.ncard_image]
    exact (Set.ncard_le_ncard (by rintro _ ⟨f, hf, rfl⟩; exact (hg_props f hf).2.2)
      (hu.finite_of_mem heE).sdiff).trans_eq (by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hye) (Set.finite_singleton y),
        hu.ncard_eq heE, Set.ncard_singleton])
  obtain ⟨f₁, f₂, hfne, hfL_eq⟩ := Set.ncard_eq_two.mp (le_antisymm hL_le2 hL2)
  have hf₁L : f₁ ∈ L := hfL_eq ▸ Or.inl rfl; have hf₂L : f₂ ∈ L := hfL_eq ▸ Or.inr rfl
  let a := g f₁; let b := g f₂; have hab : a ≠ b := fun h ↦ hfne (hg_inj hf₁L hf₂L h)
  have ha_p := hg_props f₁ hf₁L; have hb_p := hg_props f₂ hf₂L
  have hN_sub : H.neighborSet y ⊆ C := by
    have heq_s : ({a, b} : Set V) = e \ {y} := Set.eq_of_subset_of_ncard_le
      (Set.insert_subset ha_p.2.2 (Set.singleton_subset_iff.mpr hb_p.2.2))
      (by rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hye) (Set.finite_singleton y),
        hu.ncard_eq heE, Set.ncard_singleton, Set.ncard_pair hab]) (hu.finite_of_mem heE).sdiff
    rw [hN_eq, ← heq_s]
    exact Set.insert_subset ((Hypergraph.mem_induce_edgeSet_iff.mp hf₁L.mem).2 ha_p.1)
      (Set.singleton_subset_iff.mpr ((Hypergraph.mem_induce_edgeSet_iff.mp hf₂L.mem).2 hb_p.1))
  have hC_eq := component_eq_vertexSet_deleteVertex_of_neighborSet_subset hc y hC hN_sub
  obtain ⟨es, hwalk, hlen2, h0, hl⟩ := walk_of_two_leafEdges hT hfne hfL_eq
  have hpos : 0 < es.length := List.length_pos_iff.mpr hwalk.ne_nil
  have hrep : RepresentsABChain H' a b es := by
    rw [representsABChain_def]
    have ha_inc := incEdges_eq_singleton_of_degree_one ha_p.2.1 hf₁L.mem ha_p.1
    have hb_inc := incEdges_eq_singleton_of_degree_one hb_p.2.1 hf₂L.mem hb_p.1
    refine ⟨hpos, hab, hwalk, fun f hf ↦ hu'.ncard_eq (hwalk.edgeSet_eq ▸ hf),
      (h0 hpos) ▸ ha_p.1, fun i hi hai ↦ ?_, (hl hpos) ▸ hb_p.1, fun i hi hbi ↦ ?_⟩
    · exact (List.Nodup.getElem_inj_iff hwalk.nodup).mp ((Set.mem_singleton_iff.mp (ha_inc ▸
        Hypergraph.mem_incEdges_iff.mpr
          ⟨by rw [hwalk.edgeSet_eq]; exact List.getElem_mem hi, hai⟩)).trans (h0 hpos).symm)
    · exact (List.Nodup.getElem_inj_iff hwalk.nodup).mp ((Set.mem_singleton_iff.mp (hb_inc ▸
        Hypergraph.mem_incEdges_iff.mpr
          ⟨by rw [hwalk.edgeSet_eq]; exact List.getElem_mem hi, hbi⟩)).trans (hl hpos).symm)
  have he_eq : e = {a, b, y} := eq_triple_of_mem (hu.finite_of_mem heE) (hu.ncard_eq heE).le
    ha_p.2.2.1 hb_p.2.2.1 hye hab ha_p.2.2.2 hb_p.2.2.2
  have hVH : V(H) = insert y V(H') := by
    rw [hVC, hC_eq, deleteVertex_vertexSet, Set.insert_sdiff_self_of_mem hy]
  have hEH' : E(H') = E(deleteVertex H y) := by
    ext f; simp only [H', Hypergraph.mem_induce_edgeSet_iff, hC_eq, and_iff_left_iff_imp]
    exact (deleteVertex H y).subset_vertexSet_of_mem_edgeSet
  have hEH : E(H) = insert {a, b, y} E(H') := by
    rw [← he_eq, hEH']; ext f; simp only [Set.mem_insert_iff, mem_deleteVertex_edgeSet_iff]
    refine ⟨fun hf ↦ ?_, fun h ↦ h.elim (fun hfe ↦ hfe ▸ heE) And.left⟩
    by_cases hyf : y ∈ f
    · exact Or.inl (Set.mem_singleton_iff.mp (he_inc ▸ Hypergraph.mem_incEdges_iff.mpr ⟨hf, hyf⟩))
    · exact Or.inr ⟨hf, hyf⟩
  exact (isHypergraphCycle_def H).mpr ⟨H', a, b, y, es, hlen2, hrep, hVC ▸ hyC, hVH, hEH⟩

private lemma prism_of_deg_ge_two_component_isLinearTree {H : Hypergraph V} (hV : V(H).Finite)
    (hc : H.IsConnected) (hlin : H.IsLinear) (hu : H.IsUniform 3)
    {y : V} (hy : y ∈ V(H)) (hmin : ∀ v ∈ V(H), H.degree y ≤ H.degree v)
    (hdy2 : 2 ≤ H.degree y) {C : Set V} (hC : C ∈ (deleteVertex H y).components)
    (hT : IsLinearTree ((deleteVertex H y).induce C)) : IsPrism H := by
  classical
  set H' := (deleteVertex H y).induce C
  obtain ⟨hC_sub, hyC, hVC, hV', hu'⟩ := induce_component_props hV hu y hC
  have hdeg'_pos : ∀ v ∈ C, 1 ≤ H'.degree v := fun v hv ↦ by
    have := hmin v (hC_sub hv); have := (degree_induce_bounds H' hV hlin y hC rfl hv).2.1; omega
  let L : Set (Set V) := {f | IsLeafEdge H' f}
  have hL_fin : L.Finite := (H'.finite_edgeSet_of_finite_vertexSet hV').subset fun _ hf ↦ hf.mem
  have hL_ne : L.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨t, hVt, hdt'⟩ := isolated_of_no_leafEdges hT
      (by change L.ncard = 0; rw [hemp, Set.ncard_empty]) hL_fin
    have := hdeg'_pos t (hVC ▸ hVt ▸ Set.mem_singleton t); omega
  have hdy_eq2 : H.degree y = 2 := by
    obtain ⟨f₀, hf₀L⟩ := hL_ne
    have hle1 := ncard_le_one_of_subsingleton hf₀L.sub
    have hadd := Set.ncard_sdiff_add_ncard_of_subset (s := {v ∈ f₀ | 1 < H'.degree v}) (t := f₀)
      (fun _ h ↦ h.1) (hu'.finite_of_mem hf₀L.mem); rw [hu'.ncard_eq hf₀L.mem] at hadd
    obtain ⟨v₀, hv₀⟩ := (Set.ncard_pos (hu'.finite_of_mem hf₀L.mem).sdiff).mp
      (by omega : 0 < (f₀ \ {v ∈ f₀ | 1 < H'.degree v}).ncard)
    have hv₀C : v₀ ∈ C := (Hypergraph.mem_induce_edgeSet_iff.mp hf₀L.mem).2 hv₀.1
    have hdv' : H'.degree v₀ = 1 := by
      have := hdeg'_pos v₀ hv₀C; have : ¬ 1 < H'.degree v₀ := fun h ↦ hv₀.2 ⟨hv₀.1, h⟩; omega
    have := (degree_induce_bounds H' hV hlin y hC rfl hv₀C).2.1
    have := hmin v₀ (hC_sub hv₀C); omega
  obtain ⟨e₁, e₂, he12, hinc_y⟩ := Set.ncard_eq_two.mp (Hypergraph.degree_def H y ▸ hdy_eq2)
  have ⟨he₁E, hye₁⟩ := Hypergraph.mem_incEdges_iff.mp (hinc_y ▸ Set.mem_insert e₁ {e₂})
  have ⟨he₂E, hye₂⟩ := Hypergraph.mem_incEdges_iff.mp (hinc_y ▸ Set.mem_insert_of_mem e₁ rfl)
  have hdisj_e : ∀ {v : V}, v ≠ y → ¬ (v ∈ e₁ ∧ v ∈ e₂) := fun hvy ⟨h1, h2⟩ ↦
    hvy (hlin.inter_subsingleton he₁E he₂E he12 ⟨h1, h2⟩ ⟨hye₁, hye₂⟩)
  have hNy_eq : H.neighborSet y = (e₁ \ {y}) ∪ (e₂ \ {y}) := by
    ext w; simp only [Hypergraph.mem_neighborSet_iff, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hwy, e, heE, hye, hwe⟩ ↦ ?_, fun h ↦ h.elim
      (fun ⟨hw1, hwy⟩ ↦ ⟨hwy, e₁, he₁E, hye₁, hw1⟩) (fun ⟨hw2, hwy⟩ ↦ ⟨hwy, e₂, he₂E, hye₂, hw2⟩)⟩
    exact (hinc_y ▸ Hypergraph.mem_incEdges_iff.mpr ⟨heE, hye⟩).elim
      (fun h ↦ Or.inl ⟨h ▸ hwe, hwy⟩) (fun h ↦ Or.inr ⟨(Set.mem_singleton_iff.mp h) ▸ hwe, hwy⟩)
  let D₁ : Set V → Set V := fun f ↦ {v ∈ f | H'.degree v = 1}
  have hD₁_props : ∀ f ∈ L, D₁ f ⊆ H.neighborSet y ∧ (D₁ f).ncard = 2 ∧
      (f ∩ e₁).ncard = 1 ∧ (f ∩ e₂).ncard = 1 ∧ D₁ f = (f ∩ e₁) ∪ (f ∩ e₂) := by
    intro f hfL
    have hf_del := Hypergraph.mem_induce_edgeSet_iff.mp hfL.mem
    have ⟨hfE, hyf⟩ := mem_deleteVertex_edgeSet_iff.mp hf_del.1
    have hD₁_eq : D₁ f = f \ {v ∈ f | 1 < H'.degree v} := by
      ext v; simp only [D₁, Set.mem_ofPred_eq, Set.mem_sdiff, not_and, not_lt]
      exact ⟨fun ⟨hvf, hdv⟩ ↦ ⟨hvf, fun _ ↦ hdv.le⟩, fun ⟨hvf, hle⟩ ↦
        ⟨hvf, le_antisymm (hle hvf) (hdeg'_pos v (hf_del.2 hvf))⟩⟩
    have hle1 := ncard_le_one_of_subsingleton hfL.sub
    have hadd := Set.ncard_sdiff_add_ncard_of_subset (s := {v ∈ f | 1 < H'.degree v}) (t := f)
      (fun _ h ↦ h.1) (hu'.finite_of_mem hfL.mem); rw [← hD₁_eq, hu'.ncard_eq hfL.mem] at hadd
    have hD_subN : D₁ f ⊆ H.neighborSet y := fun v ⟨hvf, hdv⟩ ↦ by
      have h2 := (degree_induce_bounds H' hV hlin y hC rfl (hf_del.2 hvf)).2
      have := hmin v (hC_sub (hf_del.2 hvf)); exact h2.2.mp (by omega)
    have hD_subU : D₁ f ⊆ (f ∩ e₁) ∪ (f ∩ e₂) := fun v hv ↦
      (hNy_eq ▸ hD_subN hv).elim (fun h1 ↦ Or.inl ⟨hv.1, h1.1⟩) (fun h2 ↦ Or.inr ⟨hv.1, h2.1⟩)
    have hfe₁_le := ncard_le_one_of_subsingleton
      (hlin.inter_subsingleton hfE he₁E fun h ↦ hyf (h ▸ hye₁))
    have hfe₂_le := ncard_le_one_of_subsingleton
      (hlin.inter_subsingleton hfE he₂E fun h ↦ hyf (h ▸ hye₂))
    have hU_fin : ((f ∩ e₁) ∪ (f ∩ e₂)).Finite :=
      ((hu.finite_of_mem hfE).inter_of_left e₁).union ((hu.finite_of_mem hfE).inter_of_left e₂)
    have hU_le := Set.ncard_union_le (f ∩ e₁) (f ∩ e₂)
    have hD_le := Set.ncard_le_ncard hD_subU hU_fin
    exact ⟨hD_subN, by omega, by omega, by omega,
      Set.eq_of_subset_of_ncard_le hD_subU (by omega) hU_fin⟩
  have hL_ne1 : L.ncard ≠ 1 := fun h1 ↦ by
    obtain ⟨f, hfL, _, hdeg_f⟩ := single_edge_of_one_leafEdge hV' hT h1
    have hDf : D₁ f = f := Set.ext fun v ↦ ⟨And.left, fun hv ↦ ⟨hv, hdeg_f v hv⟩⟩
    have h2 := (hD₁_props f hfL).2.1; rw [hDf, hu'.ncard_eq hfL.mem] at h2; omega
  have hL_ge2 : 2 ≤ L.ncard := by have := (Set.ncard_pos hL_fin).mpr hL_ne; omega
  have hD_disj : L.PairwiseDisjoint D₁ := fun f₁ hf₁ f₂ hf₂ hne ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro v hv₁ hv₂
    exact hne (eq_of_degree_one hv₁.2 hf₁.mem hv₁.1 hf₂.mem hv₂.1)
  have hN_fin : (H.neighborSet y).Finite := hV.subset (H.neighborSet_subset_vertexSet y)
  have hN_card4 : (H.neighborSet y).ncard = 4 := by
    rw [ncard_neighborSet_eq_two_mul_degree hV hlin hu y, hdy_eq2]
  have hL_le2 : L.ncard ≤ 2 := by
    have hex_g : ∀ f ∈ L, ∃ w, w ∈ D₁ f ∧ w ∈ e₁ \ {y} := fun f hf ↦ by
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (hD₁_props f hf).2.2.1
      have hm : w ∈ f ∩ e₁ := hw ▸ Set.mem_singleton w
      exact ⟨w, (hD₁_props f hf).2.2.2.2 ▸ Or.inl hm, hm.2, fun h ↦
        (mem_deleteVertex_edgeSet_iff.mp (Hypergraph.mem_induce_edgeSet_iff.mp hf.mem).1).2
          (h ▸ hm.1)⟩
    let g : Set V → V := fun f ↦ if hf : f ∈ L then (hex_g f hf).choose else y
    have hg_mem : ∀ f ∈ L, g f ∈ D₁ f ∧ g f ∈ e₁ \ {y} := fun f hf ↦ by
      dsimp only [g]; split_ifs; exact (hex_g f hf).choose_spec
    have hg_inj : Set.InjOn g L := fun f₁ hf₁ f₂ hf₂ heq ↦ by_contra fun hne ↦
      Set.disjoint_left.mp (hD_disj hf₁ hf₂ hne) (hg_mem f₁ hf₁).1 (heq ▸ (hg_mem f₂ hf₂).1)
    rw [← hg_inj.ncard_image]
    exact (Set.ncard_le_ncard (by rintro _ ⟨f, hf, rfl⟩; exact (hg_mem f hf).2)
      (hu.finite_of_mem he₁E).sdiff).trans_eq (by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hye₁) (Set.finite_singleton y),
        hu.ncard_eq he₁E, Set.ncard_singleton])
  obtain ⟨f₁, f₂, hfne, hfL_eq⟩ := Set.ncard_eq_two.mp (le_antisymm hL_le2 hL_ge2)
  have hf₁L : f₁ ∈ L := hfL_eq ▸ Or.inl rfl; have hf₂L : f₂ ∈ L := hfL_eq ▸ Or.inr rfl
  have hU_eqN : D₁ f₁ ∪ D₁ f₂ = H.neighborSet y := Set.eq_of_subset_of_ncard_le
    (Set.union_subset (hD₁_props f₁ hf₁L).1 (hD₁_props f₂ hf₂L).1)
    (by rw [Set.ncard_union_eq (hD_disj hf₁L hf₂L hfne) (hN_fin.subset (hD₁_props f₁ hf₁L).1)
      (hN_fin.subset (hD₁_props f₂ hf₂L).1), (hD₁_props f₁ hf₁L).2.1, (hD₁_props f₂ hf₂L).2.1,
      hN_card4]) hN_fin
  obtain ⟨es, hwalk, hlen_ge2, h0_fn, hl_fn⟩ := walk_of_two_leafEdges hT hfne hfL_eq
  have hpos : 0 < es.length := List.length_pos_iff.mpr hwalk.ne_nil
  have h0 := h0_fn hpos; have hl := hl_fn hpos
  have hlen2 : es.length = 2 := by
    by_contra hne2; have h3 : 3 ≤ es.length := by omega
    obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp (hwalk.inter_ncard_eq_one 0 (by omega))
    obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp (hwalk.inter_ncard_eq_one 1 (by omega))
    have hpm : p ∈ es[0] ∩ es[1] := hp ▸ Set.mem_singleton p
    have hqm : q ∈ es[1] ∩ es[2] := hq ▸ Set.mem_singleton q
    have he1E : es[1] ∈ E(H') := hwalk.edgeSet_eq ▸ List.getElem_mem (by omega)
    have hadd := Set.ncard_sdiff_add_ncard_of_subset
      (Set.insert_subset hpm.2 (Set.singleton_subset_iff.mpr hqm.1)) (hu'.finite_of_mem he1E)
    have hpq_le : ({p, q} : Set V).ncard ≤ 2 := (Set.ncard_insert_le p {q}).trans (by simp)
    rw [hu'.ncard_eq he1E] at hadd
    obtain ⟨r, hr1, hrpq⟩ := (Set.ncard_pos (hu'.finite_of_mem he1E).sdiff).mp
      (by omega : 0 < (es[1] \ {p, q}).ncard)
    have hrp : r ≠ p := fun h ↦ hrpq (Or.inl h); have hrq : r ≠ q := fun h ↦ hrpq (Or.inr h)
    have hinc_r : H'.incEdges r = {es[1]} := by
      ext g; simp only [Hypergraph.mem_incEdges_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hgE, hrg⟩ ↦ ?_, fun h ↦ ⟨h ▸ he1E, h ▸ hr1⟩⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (by rw [hwalk.edgeSet_eq] at hgE; exact hgE)
      rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
      · exact (hrp (Set.mem_singleton_iff.mp (hp ▸ ⟨Nat.lt_one_iff.mp hk0 ▸ hrg, hr1⟩))).elim
      · rfl
      · by_cases hk2 : k = 2
        · subst hk2; exact False.elim (hrq (Set.mem_singleton_iff.mp (hq ▸ ⟨hr1, hrg⟩)))
        · exact False.elim (Set.disjoint_left.mp
            (hwalk.disjoint_of_add_two_le 1 k (by omega) hk (by omega)) hr1 hrg)
    have hdr' : H'.degree r = 1 := by rw [Hypergraph.degree_def, hinc_r, Set.ncard_singleton]
    have hrC : r ∈ C := hVC ▸ H'.mem_vertexSet_of_mem_edgeSet he1E hr1
    obtain ⟨_, h2, hiff⟩ := degree_induce_bounds H' hV hlin y hC rfl hrC
    have := hmin r (hC_sub hrC)
    rcases hU_eqN ▸ hiff.mp (by omega) with hrf1 | hrf2
    · exact hrp (Set.mem_singleton_iff.mp (hp ▸ ⟨h0.symm ▸ hrf1.1, hr1⟩))
    · have hrl : r ∈ es[es.length - 1] := hl.symm ▸ hrf2.1
      by_cases hl2 : es.length - 1 = 2
      · exact hrq (Set.mem_singleton_iff.mp (hq ▸ ⟨hr1, (by congr 1; omega :
          es[2] = es[es.length - 1]'(Nat.sub_lt hpos Nat.one_pos)) ▸ hrl⟩))
      · exact Set.disjoint_left.mp (hwalk.disjoint_of_add_two_le 1 (es.length - 1) (by omega)
          (by omega) (by omega)) hr1 hrl
  obtain ⟨g₀, g₁, rfl⟩ := List.length_eq_two.mp hlen2
  simp only [List.length_cons, List.length_nil] at h0 hl
  have hg0 : g₀ = f₁ := h0; have hg1 : g₁ = f₂ := hl; subst g₀ g₁
  have hN_sub : H.neighborSet y ⊆ C := by
    rw [← hU_eqN, ← hVC, hwalk.vertexSet_eq]
    exact Set.union_subset (fun _ hv ↦ Set.mem_sUnion_of_mem hv.1 (by simp))
      (fun _ hv ↦ Set.mem_sUnion_of_mem hv.1 (by simp))
  have hC_eq := component_eq_vertexSet_deleteVertex_of_neighborSet_subset hc y hC hN_sub
  have hEH' : E(H') = {f₁, f₂} := by rw [hwalk.edgeSet_eq]; ext g; simp
  have hEH_del : E(H') = E(deleteVertex H y) := by
    ext g; simp only [H', Hypergraph.mem_induce_edgeSet_iff, hC_eq, and_iff_left_iff_imp]
    exact (deleteVertex H y).subset_vertexSet_of_mem_edgeSet
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (hwalk.inter_ncard_eq_one 0 (by omega))
  have hzm : z ∈ f₁ ∧ z ∈ f₂ := (Set.mem_inter_iff _ _ _).mp (hz ▸ Set.mem_singleton z)
  have hdz' : 2 ≤ H'.degree z := by
    have hsub : ({f₁, f₂} : Set (Set V)) ⊆ H'.incEdges z := fun g hg ↦
      Hypergraph.mem_incEdges_iff.mpr ⟨hEH' ▸ hg, hg.elim (fun h ↦ h ▸ hzm.1) fun h ↦ h ▸ hzm.2⟩
    have hle := Set.ncard_le_ncard hsub (H'.finite_incEdges hV' z)
    rwa [Set.ncard_pair hfne, ← Hypergraph.degree_def] at hle
  have hzD₁ : z ∉ D₁ f₁ := fun h ↦ by have := h.2; omega
  have hzD₂ : z ∉ D₁ f₂ := fun h ↦ by have := h.2; omega
  have hf₁E' : f₁ ∈ E(H') := hEH' ▸ Or.inl rfl; have hf₂E' : f₂ ∈ E(H') := hEH' ▸ Or.inr rfl
  have ⟨hf₁E, hyf₁⟩ := mem_deleteVertex_edgeSet_iff.mp (hEH_del ▸ hf₁E')
  have ⟨hf₂E, hyf₂⟩ := mem_deleteVertex_edgeSet_iff.mp (hEH_del ▸ hf₂E')
  obtain ⟨v₁, hv₁⟩ := Set.ncard_eq_one.mp (hD₁_props f₁ hf₁L).2.2.1
  obtain ⟨w₁, hw₁⟩ := Set.ncard_eq_one.mp (hD₁_props f₁ hf₁L).2.2.2.1
  obtain ⟨v₂, hv₂⟩ := Set.ncard_eq_one.mp (hD₁_props f₂ hf₂L).2.2.1
  obtain ⟨w₂, hw₂⟩ := Set.ncard_eq_one.mp (hD₁_props f₂ hf₂L).2.2.2.1
  have hv₁m : v₁ ∈ f₁ ∩ e₁ := hv₁ ▸ rfl; have hw₁m : w₁ ∈ f₁ ∩ e₂ := hw₁ ▸ rfl
  have hv₂m : v₂ ∈ f₂ ∩ e₁ := hv₂ ▸ rfl; have hw₂m : w₂ ∈ f₂ ∩ e₂ := hw₂ ▸ rfl
  have hv₁D : v₁ ∈ D₁ f₁ := (hD₁_props f₁ hf₁L).2.2.2.2 ▸ Or.inl hv₁m
  have hw₁D : w₁ ∈ D₁ f₁ := (hD₁_props f₁ hf₁L).2.2.2.2 ▸ Or.inr hw₁m
  have hv₂D : v₂ ∈ D₁ f₂ := (hD₁_props f₂ hf₂L).2.2.2.2 ▸ Or.inl hv₂m
  have hw₂D : w₂ ∈ D₁ f₂ := (hD₁_props f₂ hf₂L).2.2.2.2 ▸ Or.inr hw₂m
  have hv₁y (h : v₁ = y) := hyf₁ (h ▸ hv₁m.1); have hw₁y (h : w₁ = y) := hyf₁ (h ▸ hw₁m.1)
  have hv₂y (h : v₂ = y) := hyf₂ (h ▸ hv₂m.1); have hw₂y (h : w₂ = y) := hyf₂ (h ▸ hw₂m.1)
  have hv₁w₁ (h : v₁ = w₁) := hdisj_e hv₁y ⟨hv₁m.2, h ▸ hw₁m.2⟩
  have hv₂w₂ (h : v₂ = w₂) := hdisj_e hv₂y ⟨hv₂m.2, h ▸ hw₂m.2⟩
  have hv₁₂ (h : v₁ = v₂) := Set.disjoint_left.mp (hD_disj hf₁L hf₂L hfne) hv₁D (h ▸ hv₂D)
  have hw₁₂ (h : w₁ = w₂) := Set.disjoint_left.mp (hD_disj hf₁L hf₂L hfne) hw₁D (h ▸ hw₂D)
  have hv₁z (h : v₁ = z) := hzD₁ (h ▸ hv₁D); have hw₁z (h : w₁ = z) := hzD₁ (h ▸ hw₁D)
  have hv₂z (h : v₂ = z) := hzD₂ (h ▸ hv₂D); have hw₂z (h : w₂ = z) := hzD₂ (h ▸ hw₂D)
  have hf₁_eq : f₁ = {v₁, w₁, z} := eq_triple_of_mem (hu'.finite_of_mem hf₁E')
    (hu'.ncard_eq hf₁E').le hv₁m.1 hw₁m.1 hzm.1 hv₁w₁ hv₁z hw₁z
  have hf₂_eq : f₂ = {v₂, w₂, z} := eq_triple_of_mem (hu'.finite_of_mem hf₂E')
    (hu'.ncard_eq hf₂E').le hv₂m.1 hw₂m.1 hzm.2 hv₂w₂ hv₂z hw₂z
  have he₁_eq : e₁ = {y, v₁, v₂} := eq_triple_of_mem (hu.finite_of_mem he₁E)
    (hu.ncard_eq he₁E).le hye₁ hv₁m.2 hv₂m.2 (Ne.symm hv₁y) (Ne.symm hv₂y) hv₁₂
  have he₂_eq : e₂ = {y, w₁, w₂} := eq_triple_of_mem (hu.finite_of_mem he₂E)
    (hu.ncard_eq he₂E).le hye₂ hw₁m.2 hw₂m.2 (Ne.symm hw₁y) (Ne.symm hw₂y) hw₁₂
  have hzy : z ≠ y := fun h ↦ hyf₁ (h ▸ hzm.1)
  have hze₁ : z ∉ e₁ := fun h ↦
    (hU_eqN ▸ Hypergraph.mem_neighborSet_iff.mpr ⟨hzy, e₁, he₁E, hye₁, h⟩).elim hzD₁ hzD₂
  have hze₂ : z ∉ e₂ := fun h ↦
    (hU_eqN ▸ Hypergraph.mem_neighborSet_iff.mpr ⟨hzy, e₂, he₂E, hye₂, h⟩).elim hzD₁ hzD₂
  have hv₂f₁ : v₂ ∉ f₁ := fun h ↦ (hf₁_eq ▸ h).elim (fun h ↦ hv₁₂ h.symm) fun h ↦
    h.elim (fun h ↦ hdisj_e hv₂y ⟨hv₂m.2, h ▸ hw₁m.2⟩) fun h ↦ hv₂z (Set.mem_singleton_iff.mp h)
  have hw₂f₁ : w₂ ∉ f₁ := fun h ↦ (hf₁_eq ▸ h).elim (fun h ↦ hdisj_e hw₂y ⟨h ▸ hv₁m.2, hw₂m.2⟩)
    fun h ↦ h.elim (fun h ↦ hw₁₂ h.symm) fun h ↦ hw₂z (Set.mem_singleton_iff.mp h)
  let P₀ := walkHypergraph [e₁, e₂]
  have hP₀_walk : FormsLinearSimpleWalk P₀ [e₁, e₂] := formsLinearSimpleWalk_mk (by simp)
    (by simp [he12]) (fun e he ↦ (List.mem_cons.mp he).elim
      (fun h ↦ h ▸ ⟨hu.finite_of_mem he₁E, y, hye₁⟩)
      fun h ↦ (List.mem_singleton.mp h) ▸ ⟨hu.finite_of_mem he₂E, y, hye₂⟩)
    (walkHypergraph_vertexSet _) (walkHypergraph_edgeSet _) (fun i hi ↦ by
      obtain rfl : i = 0 := by simp at hi; omega
      have hint : e₁ ∩ e₂ = {y} := Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨hye₁, hye₂⟩, fun x hx ↦ hlin.inter_subsingleton he₁E he₂E he12 hx ⟨hye₁, hye₂⟩⟩
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, hint, Set.ncard_singleton])
    (fun i j hi hj hij ↦ by simp at hi hj; omega)
  have hrep₀ : RepresentsABChain P₀ v₁ w₁ [e₁, e₂] := by
    rw [representsABChain_def]
    refine ⟨by simp, hv₁w₁, hP₀_walk, fun e he ↦ (List.mem_cons.mp he).elim
      (fun h ↦ h ▸ hu.ncard_eq he₁E) (fun h ↦ (List.mem_singleton.mp h) ▸ hu.ncard_eq he₂E),
      hv₁m.2, fun i hi hvi ↦ ?_, hw₁m.2, fun i hi hwi ↦ ?_⟩
    · exact (by simp at hi; omega : i = 0 ∨ i = 1).elim id fun h ↦ by
        subst h; exact False.elim (hdisj_e hv₁y ⟨hv₁m.2, hvi⟩)
    · exact (by simp at hi; omega : i = 0 ∨ i = 1).elim
        (fun h ↦ by subst h; exact False.elim (hdisj_e hw₁y ⟨hwi, hw₁m.2⟩)) id
  have hzP₀ : z ∉ V(P₀) := by
    rw [walkHypergraph_vertexSet, Set.mem_sUnion]; rintro ⟨e, he, hze⟩
    exact (List.mem_cons.mp he).elim (fun h ↦ hze₁ (h ▸ hze))
      fun h ↦ hze₂ ((List.mem_singleton.mp h) ▸ hze)
  let K : Hypergraph V := ⟨V(H), {e₁, e₂, f₁}, fun e he ↦ he.elim (fun h ↦ h ▸
    H.subset_vertexSet_of_mem_edgeSet he₁E) fun h ↦ h.elim (fun h ↦ h ▸
    H.subset_vertexSet_of_mem_edgeSet he₂E) fun h ↦ h ▸ H.subset_vertexSet_of_mem_edgeSet hf₁E⟩
  have hVK_eq : V(K) = insert z V(P₀) := by
    have hVC_u : C = f₁ ∪ f₂ := by rw [← hVC, hwalk.vertexSet_eq]; ext; simp
    have hVP₀ : V(P₀) = e₁ ∪ e₂ := by rw [walkHypergraph_vertexSet]; ext; simp
    change V(H) = insert z V(P₀)
    rw [← Set.insert_sdiff_self_of_mem hy, ← deleteVertex_vertexSet, ← hC_eq, hVC_u, hVP₀,
      hf₁_eq, hf₂_eq, he₁_eq, he₂_eq]
    ext x; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff, or_assoc]
    constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  have hEK_eq : E(K) = insert {v₁, w₁, z} E(P₀) := by
    rw [← hf₁_eq, walkHypergraph_edgeSet]; ext g
    simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil,
      or_false]; constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hK_cyc : IsHypergraphCycle K := (isHypergraphCycle_def K).mpr
    ⟨P₀, v₁, w₁, z, [e₁, e₂], by simp, hrep₀, hzP₀, hVK_eq, hEK_eq⟩
  have hef1 : e₁ ≠ f₁ := fun h ↦ hyf₁ (h ▸ hye₁); have hef2 : e₂ ≠ f₁ := fun h ↦ hyf₁ (h ▸ hye₂)
  have hK_size : K.size = 3 := (Hypergraph.size_def K).trans <| by
    change ({e₁, e₂, f₁} : Set (Set V)).ncard = 3
    rw [Set.ncard_insert_of_notMem (by simp [he12, hef1]) ((Set.finite_singleton f₁).insert e₂),
      Set.ncard_pair hef2]
  have hK_deg1 : {v ∈ V(K) | K.degree v = 1} = f₂ := by
    have hdeg2_K : ∀ {a b : Set V} {v : V}, a ∈ E(K) → b ∈ E(K) → a ≠ b → v ∈ a → v ∈ b →
        K.degree v ≠ 1 := fun {a b v} ha hb hab hva hvb h1 ↦ by
      have h2 := Set.ncard_le_ncard (Set.insert_subset (Hypergraph.mem_incEdges_iff.mpr ⟨ha, hva⟩)
        (Set.singleton_subset_iff.mpr (Hypergraph.mem_incEdges_iff.mpr ⟨hb, hvb⟩)))
        (K.finite_incEdges hV v)
      rw [Set.ncard_pair hab, ← Hypergraph.degree_def, h1] at h2; omega
    have hinc_K1 : ∀ {a : Set V} {v : V}, a ∈ E(K) → v ∈ a →
        (∀ b ∈ E(K), v ∈ b → b = a) → K.degree v = 1 := fun {a v} ha hva huniq ↦ by
      have hinc : K.incEdges v = {a} := Set.ext fun b ↦ Hypergraph.mem_incEdges_iff.trans
        ⟨fun ⟨hb, hvb⟩ ↦ huniq b hb hvb, fun h ↦ ⟨h ▸ ha, h ▸ hva⟩⟩
      rw [Hypergraph.degree_def, hinc, Set.ncard_singleton]
    have he₁K : e₁ ∈ E(K) := Or.inl rfl; have he₂K : e₂ ∈ E(K) := Or.inr (Or.inl rfl)
    have hf₁K : f₁ ∈ E(K) := Or.inr (Or.inr rfl)
    have hv_iff : ∀ v, v ∈ V(K) ↔ v = y ∨ v = v₁ ∨ v = w₁ ∨ v = v₂ ∨ v = w₂ ∨ v = z := fun v ↦ by
      rw [hVK_eq, walkHypergraph_vertexSet, he₁_eq, he₂_eq]
      simp only [Set.mem_insert_iff, Set.mem_sUnion, Set.mem_ofPred_eq, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Set.mem_singleton_iff,
        or_assoc]
      exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
        fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp⟩
    ext v; rw [Set.mem_ofPred_eq, hv_iff, hf₂_eq]; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff]; constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hd1⟩ <;> try simp
      · exact False.elim (hdeg2_K he₁K he₂K he12 hye₁ hye₂ hd1)
      · exact False.elim (hdeg2_K he₁K hf₁K hef1 hv₁m.2 hv₁m.1 hd1)
      · exact False.elim (hdeg2_K he₂K hf₁K hef2 hw₁m.2 hw₁m.1 hd1)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hinc_K1 he₁K hv₂m.2 fun b hb hvb ↦
          hb.elim id fun hb ↦ hb.elim (fun h ↦ absurd ⟨hv₂m.2, h ▸ hvb⟩ (hdisj_e hv₂y))
            fun h ↦ absurd (h ▸ hvb) hv₂f₁⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hinc_K1 he₂K hw₂m.2 fun b hb hwb ↦
          hb.elim (fun h ↦ absurd ⟨h ▸ hwb, hw₂m.2⟩ (hdisj_e hw₂y)) fun hb ↦ hb.elim id
            fun h ↦ absurd (h ▸ hwb) hw₂f₁⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hinc_K1 hf₁K hzm.1 fun b hb hzb ↦
          hb.elim (fun h ↦ absurd (h ▸ hzb) hze₁) fun hb ↦ hb.elim (fun h ↦ absurd (h ▸ hzb) hze₂)
            id⟩
  have hEH : E(H) = insert {v ∈ V(K) | K.degree v = 1} E(K) := by
    rw [hK_deg1]; ext g; simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hg ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hf₂E) fun h ↦ h.elim (fun h ↦ h ▸ he₁E)
      fun h ↦ h.elim (fun h ↦ h ▸ he₂E) fun h ↦ h ▸ hf₁E⟩
    · by_cases hyg : y ∈ g
      · exact (hinc_y ▸ Hypergraph.mem_incEdges_iff.mpr ⟨hg, hyg⟩).elim
          (fun h ↦ Or.inr (Or.inl h))
          fun h ↦ Or.inr (Or.inr (Or.inl (Set.mem_singleton_iff.mp h)))
      · exact (hEH' ▸ hEH_del ▸ mem_deleteVertex_edgeSet_iff.mpr ⟨hg, hyg⟩).elim
          (fun h ↦ Or.inr (Or.inr (Or.inr h))) fun h ↦ Or.inl (Set.mem_singleton_iff.mp h)
  exact (isPrism_def H).mpr ⟨K, hK_cyc, hK_size, rfl, hEH⟩

/-- Lemma `\ref{lem:cycleprism}`: any finite connected reduced linear `3`-uniform hypergraph that
is not an isolated vertex, a cycle, or a prism has a vertex `y` such that no connected component
of `H^{-y}` is a linear tree. -/
theorem lem_cycleprism {H : Hypergraph V} (hV : V(H).Finite) (hc : H.IsConnected)
    (hred : IsReduced H) (hlin : H.IsLinear) (hu : H.IsUniform 3)
    (hni : ¬ IsIsolatedVertex H) (hnc : ¬ IsHypergraphCycle H) (hnp : ¬ IsPrism H) :
    ∃ y ∈ V(H), ∀ C ∈ (deleteVertex H y).components,
      ¬ IsLinearTree ((deleteVertex H y).induce C) := by
  classical
  have hne_fin : hV.toFinset.Nonempty := ⟨hc.1.choose, hV.mem_toFinset.mpr hc.1.choose_spec⟩
  obtain ⟨y, hy_fin, hy_min⟩ := hV.toFinset.exists_min_image H.degree hne_fin
  have hy : y ∈ V(H) := hV.mem_toFinset.mp hy_fin
  have hmin : ∀ v ∈ V(H), H.degree y ≤ H.degree v := fun v hv ↦ hy_min v (hV.mem_toFinset.mpr hv)
  have hdy_pos := degree_pos_of_isConnected_not_isIsolatedVertex hV hc hu hni hy
  refine ⟨y, hy, fun C hC hT ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hdy_pos with h1 | h2
  · exact hnc (cycle_of_deg_one_component_isLinearTree hV hc hred hlin hu hni hy h1.symm hC hT)
  · exact hnp (prism_of_deg_ge_two_component_isLinearTree hV hc hlin hu hy hmin h2 hC hT)

/-- A hypergraph cycle admits a family of pairwise disjoint `2`-element vertex subsets with one
contained in every edge. -/
theorem IsHypergraphCycle.exists_pairing_sets {C : Hypergraph V} (hC : IsHypergraphCycle C) :
    ∃ P : Set (Set V), (∀ π ∈ P, π ⊆ V(C) ∧ π.ncard = 2) ∧ P.PairwiseDisjoint id ∧
      ∀ e ∈ E(C), ∃ π ∈ P, π ⊆ e := by
  classical
  rcases (isHypergraphCycle_def C).mp hC with ⟨Q, a, b, c, es, h2, hrep, hcQ, hVC, hEC⟩
  rcases (representsABChain_def Q a b es).mp hrep with
    ⟨hpos, hab, hw, h3, ha0, ha_only, hbl, hb_only⟩
  have heV : ∀ i (hi : i < es.length), es[i] ⊆ V(C) := fun i hi ↦
    C.subset_vertexSet_of_mem_edgeSet
      (hEC ▸ Set.mem_insert_of_mem _ (hw.edgeSet_eq ▸ List.getElem_mem hi))
  have hp_ex : ∀ k (hk : k ≤ es.length), ∃ x : V,
      (k = 0 → x = a) ∧ (k = es.length → x = b) ∧
      (∀ (hk' : k < es.length), x ∈ es[k]) ∧ (∀ j (hj : j + 1 = k), x ∈ es[j]'(by omega)) := by
    intro k hk; by_cases hk0 : k = 0
    · subst hk0; exact ⟨a, fun _ ↦ rfl, by omega, fun _ ↦ ha0, by omega⟩
    · by_cases hkl : k = es.length
      · subst hkl; exact ⟨b, by omega, fun _ ↦ rfl, by omega,
          fun j hj ↦ by convert hbl using 2; omega⟩
      · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hw.inter_ncard_eq_one (k - 1) (by omega))
        have hxm := (Set.mem_inter_iff _ _ _).mp (hx ▸ Set.mem_singleton x)
        exact ⟨x, fun h ↦ absurd h hk0, fun h ↦ absurd h hkl,
          fun _ ↦ (by congr 1; omega : es[k - 1 + 1] = es[k]) ▸ hxm.2,
          fun j hj ↦ by convert hxm.1 using 2; omega⟩
  let p : Fin (es.length + 1) → V := fun k ↦ (hp_ex k.1 (Nat.lt_succ_iff.mp k.2)).choose
  have hp_spec : ∀ k : Fin (es.length + 1), (k.1 = 0 → p k = a) ∧ (k.1 = es.length → p k = b) ∧
      (∀ (hk : k.1 < es.length), p k ∈ es[k.1]) ∧
      (∀ j (hj : j + 1 = k.1), p k ∈ es[j]'(by have := k.2; omega)) :=
    fun k ↦ (hp_ex k.1 (Nat.lt_succ_iff.mp k.2)).choose_spec
  have hp_lt : ∀ {i j : Fin (es.length + 1)}, i.1 < j.1 → p i ≠ p j := fun {i j} hij heq ↦ by
    by_cases hi0 : i.1 = 0
    · have hia := (hp_spec i).1 hi0; by_cases hjl : j.1 = es.length
      · exact hab (hia.symm.trans (heq.trans ((hp_spec j).2.1 hjl)))
      · have := ha_only j.1 (by have := j.2; omega)
          (hia ▸ heq ▸ (hp_spec j).2.2.1 (by have := j.2; omega)); omega
    · have him := (hp_spec i).2.2.2 (i.1 - 1) (by omega)
      by_cases hjl : j.1 = es.length
      · have := hb_only (i.1 - 1) (by have := i.2; omega)
          (((hp_spec j).2.1 hjl) ▸ heq.symm ▸ him); omega
      · exact Set.disjoint_left.mp (hw.disjoint_of_add_two_le (i.1 - 1) j.1
          (by have := i.2; omega) (by have := j.2; omega) (by omega))
          him (heq ▸ (hp_spec j).2.2.1 (by have := j.2; omega))
  have hp_inj : Function.Injective p := fun i j heq ↦ by_contra fun hij ↦
    (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim
      (fun h ↦ hp_lt h heq) (fun h ↦ hp_lt h heq.symm)
  let pL : Fin es.length → Fin (es.length + 1) := fun i ↦ ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let pR : Fin es.length → Fin (es.length + 1) := fun i ↦ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  have hpLR_ne : ∀ i : Fin es.length, p (pL i) ≠ p (pR i) := fun i ↦ hp_lt (by simp [pL, pR])
  have hw1_ex : ∀ i : Fin es.length, ∃ w ∈ es[i.1], w ≠ p (pL i) ∧ w ≠ p (pR i) := fun i ↦ by
    have hfin := (hw.finite_nonempty es[i.1] (List.getElem_mem i.2)).1
    have hadd := Set.ncard_sdiff_add_ncard_of_subset (t := es[i.1])
      (Set.insert_subset ((hp_spec (pL i)).2.2.1 i.2)
        (Set.singleton_subset_iff.mpr ((hp_spec (pR i)).2.2.2 i.1 rfl))) hfin
    rw [h3 _ (List.getElem_mem i.2), Set.ncard_pair (hpLR_ne i)] at hadd
    obtain ⟨w, hw1, hwn⟩ := (Set.ncard_pos hfin.sdiff).mp
      (by omega : 0 < (es[i.1] \ {p (pL i), p (pR i)}).ncard)
    exact ⟨w, hw1, fun h ↦ hwn (Or.inl h), fun h ↦ hwn (Or.inr h)⟩
  let w1 : Fin es.length → V := fun i ↦ (hw1_ex i).choose
  have hw1_spec : ∀ i : Fin es.length, w1 i ∈ es[i.1] ∧ w1 i ≠ p (pL i) ∧ w1 i ≠ p (pR i) :=
    fun i ↦ (hw1_ex i).choose_spec
  have hw1_only : ∀ (i : Fin es.length) {j : ℕ} (hj : j < es.length), w1 i ∈ es[j] → j = i.1 := by
    intro i j hj hwj; rcases Nat.lt_trichotomy j i.1 with hlt | rfl | hgt
    · by_cases hj1 : j + 1 = i.1
      · have heq : es[i.1] = es[j + 1] := by congr 1; omega
        exact False.elim ((hw1_spec i).2.1 (walk_inter_eq hw (by omega) hwj (heq ▸ (hw1_spec i).1)
          ((hp_spec (pL i)).2.2.2 j hj1) (heq ▸ (hp_spec (pL i)).2.2.1 i.2)))
      · exact False.elim (Set.disjoint_left.mp
          (hw.disjoint_of_add_two_le j i.1 hj i.2 (by omega)) hwj (hw1_spec i).1)
    · rfl
    · by_cases hj1 : i.1 + 1 = j
      · have heq : es[j] = es[i.1 + 1] := by congr 1; omega
        exact False.elim ((hw1_spec i).2.2 (walk_inter_eq hw (by omega) (hw1_spec i).1
          (heq ▸ hwj) ((hp_spec (pR i)).2.2.2 i.1 rfl)
          ((hp_spec (pR i)).2.2.1 (by simp [pR]; omega))))
      · exact False.elim (Set.disjoint_left.mp
          (hw.disjoint_of_add_two_le i.1 j i.2 hj (by omega)) (hw1_spec i).1 hwj)
  have hw1_ne_p : ∀ (i : Fin es.length) (k : Fin (es.length + 1)), w1 i ≠ p k := fun i k h ↦ by
    by_cases hk0 : k.1 = 0
    · by_cases hi0 : i.1 = 0
      · exact (hw1_spec i).2.1 (h.trans (congrArg p (Fin.ext (hk0.trans hi0.symm))))
      · exact hi0 (ha_only i.1 i.2 (((hp_spec k).1 hk0) ▸ h ▸ (hw1_spec i).1))
    · by_cases hkl : k.1 = es.length
      · by_cases hil : i.1 = es.length - 1
        · exact (hw1_spec i).2.2 (h.trans (congrArg p (Fin.ext (by simp [pR]; omega))))
        · exact hil (hb_only i.1 i.2 (((hp_spec k).2.1 hkl) ▸ h ▸ (hw1_spec i).1))
      · have hk1 := hw1_only i (by have := k.2; omega)
          (h ▸ (hp_spec k).2.2.2 (k.1 - 1) (by omega))
        have hk2 := hw1_only i (by have := k.2; omega)
          (h ▸ (hp_spec k).2.2.1 (by have := k.2; omega)); omega
  have hw1_ne_c : ∀ i : Fin es.length, w1 i ≠ c := fun i h ↦ hcQ
    (Q.mem_vertexSet_of_mem_edgeSet (hw.edgeSet_eq ▸ List.getElem_mem i.2) (h ▸ (hw1_spec i).1))
  have hp_ne_c : ∀ k : Fin (es.length + 1), p k ≠ c := fun k h ↦ by
    by_cases hkl : k.1 = es.length
    · have hpb : p k = b := (hp_spec k).2.1 hkl; rw [hpb] at h
      exact hcQ (Q.mem_vertexSet_of_mem_edgeSet
        (by rw [hw.edgeSet_eq]; exact List.getElem_mem (Nat.sub_lt hpos Nat.one_pos)) (h ▸ hbl))
    · have hlt : k.1 < es.length := by have := k.2; omega
      exact hcQ (Q.mem_vertexSet_of_mem_edgeSet
        (by rw [hw.edgeSet_eq]; exact List.getElem_mem hlt) (h ▸ (hp_spec k).2.2.1 hlt))
  let π : Fin es.length → Set V := fun i ↦ {w1 i, p (pR i)}
  let P : Set (Set V) := insert {c, a} (Set.range π)
  have hp0 : p ⟨0, Nat.succ_pos _⟩ = a := (hp_spec ⟨0, Nat.succ_pos _⟩).1 rfl
  have hdisj_ca : ∀ j : Fin es.length, Disjoint ({c, a} : Set V) (π j) := fun j ↦ by
    rw [Set.disjoint_left]; rintro z (rfl | hza) hz₂
    · exact hz₂.elim (fun h ↦ hw1_ne_c j h.symm)
        fun h ↦ hp_ne_c (pR j) (Set.mem_singleton_iff.mp h).symm
    · rw [Set.mem_singleton_iff.mp hza, ← hp0] at hz₂
      exact hz₂.elim (fun h ↦ hw1_ne_p j ⟨0, Nat.succ_pos _⟩ h.symm) fun h ↦ by
        have := congrArg Fin.val (hp_inj (Set.mem_singleton_iff.mp h).symm); simp [pR] at this
  refine ⟨P, ?_, ?_, ?_⟩
  · intro s hs; rcases hs with rfl | ⟨i, rfl⟩
    · exact ⟨Set.insert_subset (hVC ▸ Set.mem_insert c V(Q))
        (Set.singleton_subset_iff.mpr (heV 0 hpos ha0)),
        Set.ncard_pair fun h ↦ (hp_ne_c ⟨0, Nat.succ_pos _⟩) (hp0.trans h.symm)⟩
    · exact ⟨Set.insert_subset (heV i.1 i.2 (hw1_spec i).1)
        (Set.singleton_subset_iff.mpr (heV i.1 i.2 ((hp_spec (pR i)).2.2.2 i.1 rfl))),
        Set.ncard_pair (hw1_spec i).2.2⟩
  · intro s₁ hs₁ s₂ hs₂ hne; dsimp only [Function.onFun]
    rcases hs₁ with rfl | ⟨i, rfl⟩ <;> rcases hs₂ with rfl | ⟨j, rfl⟩
    · exact False.elim (hne rfl)
    · exact hdisj_ca j
    · exact (hdisj_ca i).symm
    · rw [Set.disjoint_left]; intro z hz₁ hz₂; have hij : i ≠ j := fun h ↦ hne (congrArg π h)
      rcases hz₁ with rfl | hzu <;> rcases hz₂ with hzw | hzu'
      · exact hij (Fin.ext (hw1_only j i.2 (hzw ▸ (hw1_spec i).1)))
      · exact hw1_ne_p i (pR j) (Set.mem_singleton_iff.mp hzu')
      · exact hw1_ne_p j (pR i) (hzw.symm.trans (Set.mem_singleton_iff.mp hzu))
      · exact hij (Fin.ext (by simpa [pR] using congrArg Fin.val (hp_inj
          ((Set.mem_singleton_iff.mp hzu).symm.trans (Set.mem_singleton_iff.mp hzu')))))
  · intro e he; rcases hEC ▸ he with rfl | heQ
    · exact ⟨{c, a}, Set.mem_insert _ _, fun x hx ↦
        hx.elim (fun h ↦ h ▸ by simp) fun h ↦ h ▸ by simp⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (by rw [hw.edgeSet_eq] at heQ; exact heQ)
      exact ⟨π ⟨i, hi⟩, Set.mem_insert_of_mem _ ⟨⟨i, hi⟩, rfl⟩, Set.insert_subset
        (hw1_spec ⟨i, hi⟩).1 (Set.singleton_subset_iff.mpr ((hp_spec (pR ⟨i, hi⟩)).2.2.2 i rfl))⟩

/-- Every vertex of a prism has a neighbor. -/
theorem IsPrism.exists_neighbor {H : Hypergraph V} (hP : IsPrism H) {y : V} (hy : y ∈ V(H)) :
    ∃ x, x ∈ H.neighborSet y := by
  have hV := ((isEven_def H).mp hP.isEven).1
  obtain ⟨e, he⟩ := (Set.ncard_pos (H.finite_incEdges hV y)).mp
    (by rw [← Hypergraph.degree_def, hP.degree_eq_two y hy]; omega : 0 < (H.incEdges y).ncard)
  obtain ⟨heE, hye⟩ := Hypergraph.mem_incEdges_iff.mp he
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hye)
    (hP.isUniform_three.finite_of_mem heE)
  rw [hP.isUniform_three.ncard_eq heE, Set.ncard_singleton] at hdiff
  obtain ⟨x, hxe, hxy⟩ := (Set.ncard_pos (hP.isUniform_three.finite_of_mem heE).sdiff).mp
    (by omega : 0 < (e \ {y}).ncard)
  exact ⟨x, Hypergraph.mem_neighborSet_iff.mpr ⟨hxy, e, heE, hye, hxe⟩⟩

/-- Deleting `y` and contracting a neighbor `x ∈ H.neighborSet y` in a prism yields a hypergraph
of order `4` with a unique `2`-edge and all remaining edges of size `3`. -/
theorem IsPrism.contractVertex_deleteVertex_props {H : Hypergraph V} (hP : IsPrism H)
    {y x : V} (hy : y ∈ V(H)) (hxN : x ∈ H.neighborSet y) :
    let K := contractVertex (deleteVertex H y) x
    V(K).Finite ∧ K.order = 4 ∧
      ∃ e₀ ∈ E(K), e₀.ncard = 2 ∧ ∀ f ∈ E(K), f ≠ e₀ → f.ncard = 3 := by
  have hV := ((isEven_def H).mp hP.isEven).1
  have hxH : x ∈ V(H) := H.neighborSet_subset_vertexSet y hxN
  have hxy : x ≠ y := (Hypergraph.mem_neighborSet_iff.mp hxN).1
  have hx_del : x ∈ V(deleteVertex H y) := deleteVertex_vertexSet H y ▸ ⟨hxH, hxy⟩
  have hKV := finite_vertexSet_contractVertex (finite_vertexSet_deleteVertex hV y) x
  have hord1 := order_deleteVertex_of_mem hV hy; have hord6 := hP.order_eq_six
  have hord2 := order_contractVertex_of_mem (finite_vertexSet_deleteVertex hV y) hx_del
  have hordK : (contractVertex (deleteVertex H y) x).order = 4 := by omega
  obtain ⟨_, e₁, he₁E, hye₁, hxe₁⟩ := Hypergraph.mem_neighborSet_iff.mp hxN
  have he₁_inc : e₁ ∈ H.incEdges x := Hypergraph.mem_incEdges_iff.mpr ⟨he₁E, hxe₁⟩
  obtain ⟨e₂, he₂_eq⟩ := Set.ncard_eq_one.mp (by rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr
    he₁_inc) (Set.finite_singleton e₁), ← Hypergraph.degree_def, hP.degree_eq_two x hxH,
    Set.ncard_singleton] : (H.incEdges x \ {e₁}).ncard = 1)
  have he₂_mem : e₂ ∈ H.incEdges x \ {e₁} := he₂_eq ▸ Set.mem_singleton e₂
  have ⟨he₂E, hxe₂⟩ := Hypergraph.mem_incEdges_iff.mp he₂_mem.1
  have hinc_eq : H.incEdges x = {e₁, e₂} := (Set.eq_of_subset_of_ncard_le
    (Set.insert_subset he₁_inc (Set.singleton_subset_iff.mpr he₂_mem.1))
    (by rw [Set.ncard_pair (Ne.symm he₂_mem.2), ← Hypergraph.degree_def, hP.degree_eq_two x hxH])
    (H.finite_incEdges hV x)).symm
  have hye₂ : y ∉ e₂ := fun h ↦
    hxy (hP.isLinear.inter_subsingleton he₂E he₁E he₂_mem.2 ⟨hxe₂, hxe₁⟩ ⟨h, hye₁⟩)
  refine ⟨hKV, hordK, e₂ \ {x}, mem_contractVertex_edgeSet_iff.mpr
    ⟨e₂, mem_deleteVertex_edgeSet_iff.mpr ⟨he₂E, hye₂⟩, rfl⟩, ?_, ?_⟩
  · have hdiff := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hxe₂)
      (hP.isUniform_three.finite_of_mem he₂E)
    rw [hP.isUniform_three.ncard_eq he₂E, Set.ncard_singleton] at hdiff; omega
  · intro f hf hne
    obtain ⟨g, hg_del, rfl⟩ := mem_contractVertex_edgeSet_iff.mp hf
    obtain ⟨hgE, hyg⟩ := mem_deleteVertex_edgeSet_iff.mp hg_del
    by_cases hxg : x ∈ g
    · exact False.elim (hne (by rw [((hinc_eq ▸ Hypergraph.mem_incEdges_iff.mpr ⟨hgE, hxg⟩ :
        g ∈ ({e₁, e₂} : Set (Set V))).elim (fun h ↦ False.elim (hyg (h ▸ hye₁)))
        Set.mem_singleton_iff.mp)]))
    · rw [Set.sdiff_singleton_eq_self hxg]; exact hP.isUniform_three.ncard_eq hgE

end CycleAndPrismCharacterization

end Papers.arxiv_2503_21672
