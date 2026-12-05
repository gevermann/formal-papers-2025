module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Simona Boyadzhiyska, Matías
   Pavez-Signé, "Ramsey numbers for 1-degenerate 3-graphs", arXiv:2507.23623,
   https://arxiv.org/abs/2507.23623. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23623.Basic

import Mathlib.Tactic.FinCases

/-!
# Generalised Hedgehog Decomposition of 1-Degenerate 3-Uniform Hypergraphs

This module formalizes the generalised hedgehog decomposition lemma from Section 3 of Allen,
Boyadzhiyska, and Pavez-Signé (`arXiv:2507.23623`) under standard Lean axioms:

1. **Vertex-subset restriction**: `restrictEdgesToSubtype` restricts a `3`-uniform hypergraph `H`
   on `V` to the subtype `{v : V // v ∈ U}` of a vertex finset `U` containing all endpoints of
   `H.edges`, together with isomorphism transport of `IsGeneralisedHedgehog`
   (`Iso.isGeneralisedHedgehog`).
2. **Generalised hedgehog decomposition (`exists_generalisedHedgehog_decomposition`)**: every
   `1`-degenerate `3`-uniform hypergraph `H` with no isolated vertices decomposes into finitely
   many edge-disjoint subhypergraphs `H_1, ..., H_t` whose active vertex restrictions are
   `3`-uniform generalised hedgehogs with no isolated vertices, proved by iteratively peeling a
   maximal non-co-edge set of degree-`1` vertices.
3. **Concrete multi-piece witness**: `threeEdgeNonHedgehog` is a `5`-vertex, `3`-edge
   `1`-degenerate `3`-uniform hypergraph with no isolated vertices that is not a single
   generalised hedgehog, showing `t ≥ 2` in its decomposition
   (`exists_oneDegenerate_noIsolated_decomposition_nontrivial`).

## Main declarations

- `Papers.arxiv_2507_23623.restrictEdgesToSubtype`: restriction of a `3`-uniform hypergraph to a
  containing vertex subtype `{v : V // v ∈ U}`.
- `Papers.arxiv_2507_23623.exists_generalisedHedgehog_decomposition`: decomposition of any
  `1`-degenerate `3`-uniform hypergraph with no isolated vertices into edge-disjoint generalised
  hedgehogs.
- `Papers.arxiv_2507_23623.threeEdgeNonHedgehog`,
  `Papers.arxiv_2507_23623.isDegenerate_one_threeEdgeNonHedgehog`,
  `Papers.arxiv_2507_23623.not_isGeneralisedHedgehog_threeEdgeNonHedgehog`,
  `Papers.arxiv_2507_23623.exists_oneDegenerate_noIsolated_decomposition_nontrivial`: concrete
  non-vacuity and multi-component separation witness.

## Source correspondence

- `main.tex`, Section 3, lines 411–414:
  `restrictEdgesToSubtype`, `exists_generalisedHedgehog_decomposition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_23623

open Finset TauCeti

/-! ### 1. Vertex-subset restriction and isomorphism invariance -/

section Restriction

/-- Restriction of a `3`-uniform hypergraph `H` on `V` to the subtype `{v : V // v ∈ U}` of a
vertex subset `U : Finset V` containing all endpoints of `H.edges`. -/
def restrictEdgesToSubtype {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (U : Finset V) (hU : ∀ e ∈ H.edges, e ⊆ U) :
    UniformHypergraph 3 {v : V // v ∈ U} where
  edges := H.edges.attach.image fun ⟨e, he⟩ ↦ e.attach.map
    ⟨fun ⟨x, hx⟩ ↦ ⟨x, hU e he hx⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  edge_card f hf := by
    rcases Finset.mem_image.mp hf with ⟨⟨e, he⟩, _, rfl⟩
    simpa using H.edge_card e he

/-- Definitional unfolding of `restrictEdgesToSubtype`. -/
lemma restrictEdgesToSubtype_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (U : Finset V) (hU : ∀ e ∈ H.edges, e ⊆ U) :
    restrictEdgesToSubtype H U hU =
      ⟨H.edges.attach.image fun ⟨e, he⟩ ↦ e.attach.map
        ⟨fun ⟨x, hx⟩ ↦ ⟨x, hU e he hx⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩,
        fun f hf ↦ by
          rcases Finset.mem_image.mp hf with ⟨⟨e, he⟩, _, rfl⟩
          simpa using H.edge_card e he⟩ := rfl

/-- Membership in the edge set of `restrictEdgesToSubtype H U hU`. -/
@[simp, grind =]
lemma mem_restrictEdgesToSubtype_edges_iff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {U : Finset V} {hU : ∀ e ∈ H.edges, e ⊆ U}
    {f : Finset {v : V // v ∈ U}} :
    f ∈ (restrictEdgesToSubtype H U hU).edges ↔
      f.map (Function.Embedding.subtype (· ∈ U)) ∈ H.edges := by
  rw [restrictEdgesToSubtype_def, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨e, he⟩, _, rfl⟩
    have hmap :
        (e.attach.map ⟨fun ⟨x, hx⟩ ↦ ⟨x, hU e he hx⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩).map
          (Function.Embedding.subtype (· ∈ U)) = e := by
      ext x
      simp only [Finset.mem_map, Finset.mem_attach, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, ⟨a, ha, h1⟩, h2⟩ ↦ ((congrArg Subtype.val h1).trans h2) ▸ ha,
        fun hx ↦ ⟨x, hU e he hx, ⟨x, hx, rfl⟩, rfl⟩⟩
    rwa [hmap]
  · intro he
    let e := f.map (Function.Embedding.subtype (· ∈ U))
    refine ⟨⟨e, he⟩, Finset.mem_attach _ _, ?_⟩
    ext y
    simp only [Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists, e, Function.Embedding.coe_subtype]
    refine ⟨?_, fun hyf ↦ ⟨y.1, ⟨y.1, y.2, hyf, rfl⟩, Subtype.ext rfl⟩⟩
    rintro ⟨a, ⟨b, hbU, hbf, rfl⟩, hEq⟩
    have hby : (⟨b, hbU⟩ : {v : V // v ∈ U}) = y := Subtype.ext (congrArg Subtype.val hEq)
    rwa [← hby]

/-- Hypergraph isomorphisms preserve the property of being a `3`-uniform generalised hedgehog. -/
theorem Iso.isGeneralisedHedgehog {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 U} {H : UniformHypergraph 3 V}
    (φ : G.Iso H) (hG : IsGeneralisedHedgehog G) :
    IsGeneralisedHedgehog H := by
  rcases hG with ⟨B, S, hdisj, hunion, hspike, hedges⟩
  let eqv : U ≃ V := φ.toEquiv
  let emb : U ↪ V := eqv.toEmbedding
  let embSymm : V ↪ U := eqv.symm.toEmbedding
  refine ⟨B.map emb, S.map emb, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxB hxS
    rcases Finset.mem_map.mp hxB with ⟨b, hbB, rfl⟩
    rcases Finset.mem_map.mp hxS with ⟨s, hsS, hsEq⟩
    have hbs : s = b := emb.injective hsEq
    exact Finset.disjoint_left.mp hdisj hbB (hbs ▸ hsS)
  · ext v
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, iff_true]
    have hu : eqv.symm v ∈ B ∪ S := hunion ▸ Finset.mem_univ (eqv.symm v)
    rcases Finset.mem_union.mp hu with hb | hs
    · exact Or.inl ⟨eqv.symm v, hb, eqv.apply_symm_apply v⟩
    · exact Or.inr ⟨eqv.symm v, hs, eqv.apply_symm_apply v⟩
  · intro s' hs'
    rcases Finset.mem_map.mp hs' with ⟨s, hsS, rfl⟩
    obtain ⟨p, ⟨hpB, hpE⟩, hpUniq⟩ := hspike s hsS
    refine ⟨p.map emb, ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_powersetCard] at hpB ⊢
      exact ⟨Finset.map_subset_map.mpr hpB.1, by simp [hpB.2]⟩
    · have himg : insert (emb s) (p.map emb) = (insert s p).map emb := by
        ext y
        simp
      rw [himg]
      exact φ.map_mem_edges_iff.mpr hpE
    · intro p' ⟨hp'B, hp'E⟩
      rw [Finset.mem_powersetCard] at hp'B
      let q : Finset U := p'.map embSymm
      have hq_map : q.map emb = p' := by
        ext y
        simp [q, emb, embSymm]
      have hqB : q ∈ B.powersetCard 2 := by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, by simp [q, hp'B.2]⟩
        intro u hu
        rcases Finset.mem_map.mp hu with ⟨y, hy, rfl⟩
        rcases Finset.mem_map.mp (hp'B.1 hy) with ⟨b, hb, hbEq⟩
        have hbu : b = eqv.symm y := by
          apply eqv.injective
          simpa [emb] using hbEq
        change eqv.symm y ∈ B
        rwa [← hbu]
      have hqE : insert s q ∈ G.edges := by
        have himg : (insert s q).map emb = insert (emb s) p' := by
          rw [← hq_map]
          ext y
          simp
        rw [← φ.map_mem_edges_iff, himg]
        exact hp'E
      have hqp : q = p := hpUniq q ⟨hqB, hqE⟩
      rw [← hq_map, hqp]
  · intro e' he'
    let e : Finset U := e'.map embSymm
    have he_map : e.map emb = e' := by
      ext y
      simp [e, emb, embSymm]
    have heG : e ∈ G.edges := by
      rw [← φ.map_mem_edges_iff, he_map]
      exact he'
    obtain ⟨s, hsS, p, hpB, heEq⟩ := hedges e heG
    refine ⟨emb s, Finset.mem_map_of_mem emb hsS, p.map emb, ?_, ?_⟩
    · rw [Finset.mem_powersetCard] at hpB ⊢
      exact ⟨Finset.map_subset_map.mpr hpB.1, by simp [hpB.2]⟩
    · rw [← he_map, heEq]
      ext y
      simp

end Restriction

/-! ### 2. Peeling degree-one vertices and generalised hedgehog decomposition -/

section Decomposition

private lemma activeVertices_subset {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) :
    ∀ e ∈ H.edges, e ⊆ H.edges.biUnion id :=
  fun _ he ↦ Finset.subset_biUnion_of_mem id he

private lemma isGeneralisedHedgehog_restrictEdgesToSubtype_of_spikes {V : Type*} [DecidableEq V]
    (H₁ : UniformHypergraph 3 V) (S₁ : Finset V)
    (hdeg1 : ∀ s ∈ S₁, H₁.degree s = 1)
    (huniq_spike : ∀ e ∈ H₁.edges, ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₁, s₁ ∈ e → s₂ ∈ e → s₁ = s₂)
    (hcover : ∀ e ∈ H₁.edges, ∃ s ∈ S₁, s ∈ e) :
    IsGeneralisedHedgehog
      (restrictEdgesToSubtype H₁ (H₁.edges.biUnion id) (activeVertices_subset H₁)) := by
  let V₁ : Finset V := H₁.edges.biUnion id
  let Hsub := restrictEdgesToSubtype H₁ V₁ (activeVertices_subset H₁)
  let B' : Finset {v : V // v ∈ V₁} := Finset.univ.filter (fun x ↦ x.1 ∉ S₁)
  let S' : Finset {v : V // v ∈ V₁} := Finset.univ.filter (fun x ↦ x.1 ∈ S₁)
  refine ⟨B', S', ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxB hxS
    exact (Finset.mem_filter.mp hxB).2 (Finset.mem_filter.mp hxS).2
  · ext x
    simp only [B', S', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em' (x.1 ∈ S₁)
  · intro s hs'
    have hs1 : s.1 ∈ S₁ := (Finset.mem_filter.mp hs').2
    have hcard1 : #(H₁.incEdges s.1) = 1 := by
      rw [← UniformHypergraph.degree_def]
      exact hdeg1 s.1 hs1
    obtain ⟨e, heInc⟩ := Finset.card_eq_one.mp hcard1
    have heMem : e ∈ H₁.incEdges s.1 := heInc ▸ Finset.mem_singleton_self e
    obtain ⟨heH₁, hs1e⟩ := UniformHypergraph.mem_incEdges_iff.mp heMem
    let f : Finset {v : V // v ∈ V₁} :=
      e.attach.map ⟨fun ⟨x, hx⟩ ↦ ⟨x, activeVertices_subset H₁ e heH₁ hx⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hf_map : f.map (Function.Embedding.subtype (· ∈ V₁)) = e := by
      ext x
      simp only [f, Finset.mem_map, Finset.mem_attach, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, ⟨a, ha, h1⟩, h2⟩ ↦ ((congrArg Subtype.val h1).trans h2) ▸ ha,
        fun hx ↦ ⟨x, activeVertices_subset H₁ e heH₁ hx, ⟨x, hx, rfl⟩, rfl⟩⟩
    have hfHsub : f ∈ Hsub.edges :=
      mem_restrictEdgesToSubtype_edges_iff.mpr (hf_map ▸ heH₁)
    have hsf : s ∈ f := by
      rw [← Finset.mem_map' (Function.Embedding.subtype (· ∈ V₁)), hf_map]
      exact hs1e
    let p := f.erase s
    refine ⟨p, ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hxp
        have hxne : x ≠ s := (Finset.mem_erase.mp hxp).1
        have hxf : x ∈ f := (Finset.mem_erase.mp hxp).2
        have hxe : x.1 ∈ e := by
          rw [← hf_map]
          exact Finset.mem_map_of_mem _ hxf
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ x, fun hxS₁ ↦ ?_⟩
        exact hxne (Subtype.ext (huniq_spike e heH₁ x.1 hxS₁ s.1 hs1 hxe hs1e))
      · rw [Finset.card_erase_of_mem hsf, Hsub.edge_card f hfHsub]
    · rwa [Finset.insert_erase hsf]
    · intro p₁ ⟨hp₁B, hp₁E⟩
      rw [Finset.mem_powersetCard] at hp₁B
      have hsp₁ : s ∉ p₁ := fun hsp ↦
        (Finset.mem_filter.mp (hp₁B.1 hsp)).2 hs1
      let f₁ := insert s p₁
      have hf₁_map : f₁.map (Function.Embedding.subtype (· ∈ V₁)) ∈ H₁.edges :=
        mem_restrictEdgesToSubtype_edges_iff.mp hp₁E
      have hs₁_in : s.1 ∈ f₁.map (Function.Embedding.subtype (· ∈ V₁)) :=
        Finset.mem_map.mpr ⟨s, Finset.mem_insert_self s p₁, rfl⟩
      have hf₁_inc : f₁.map (Function.Embedding.subtype (· ∈ V₁)) ∈ H₁.incEdges s.1 :=
        UniformHypergraph.mem_incEdges_iff.mpr ⟨hf₁_map, hs₁_in⟩
      rw [heInc, Finset.mem_singleton, ← hf_map] at hf₁_inc
      have hf₁_eq : f₁ = f :=
        Finset.map_injective (Function.Embedding.subtype (· ∈ V₁)) hf₁_inc
      calc p₁ = f₁.erase s := (Finset.erase_insert hsp₁).symm
        _ = p := by rw [hf₁_eq]
  · intro f hfHsub
    have hf_map : f.map (Function.Embedding.subtype (· ∈ V₁)) ∈ H₁.edges :=
      mem_restrictEdgesToSubtype_edges_iff.mp hfHsub
    obtain ⟨s₀, hs₀S₁, hs₀e⟩ := hcover _ hf_map
    have hs₀V₁ : s₀ ∈ V₁ := activeVertices_subset H₁ _ hf_map hs₀e
    let s : {v : V // v ∈ V₁} := ⟨s₀, hs₀V₁⟩
    have hsf : s ∈ f := by
      rcases Finset.mem_map.mp hs₀e with ⟨x, hxf, hxEq⟩
      have hxs : x = s := Subtype.ext hxEq
      rwa [← hxs]
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs₀S₁⟩, f.erase s, ?_,
      (Finset.insert_erase hsf).symm⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hxp
      have hxne : x ≠ s := (Finset.mem_erase.mp hxp).1
      have hxf : x ∈ f := (Finset.mem_erase.mp hxp).2
      have hxe : x.1 ∈ f.map (Function.Embedding.subtype (· ∈ V₁)) :=
        Finset.mem_map.mpr ⟨x, hxf, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, fun hxS₁ ↦ ?_⟩
      exact hxne (Subtype.ext (huniq_spike _ hf_map x.1 hxS₁ s₀ hs₀S₁ hxe hs₀e))
    · rw [Finset.card_erase_of_mem hsf, Hsub.edge_card f hfHsub]

private def greedyDegreeOneStep {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (S : Finset V) (v : V) : Finset V :=
  by
    classical
    exact if ∀ e ∈ H.edges, ∀ s ∈ S, ¬ (v ∈ e ∧ s ∈ e) then insert v S else S

private lemma greedyDegreeOneList_spec {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) :
    ∀ (L : List V), (∀ v ∈ L, ∃ e ∈ H.edges, v ∈ e) →
      let S := L.foldl (greedyDegreeOneStep H) ∅
      S ⊆ L.toFinset ∧
        (∀ e ∈ H.edges, ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ∈ e → s₂ ∈ e → s₁ = s₂) ∧
        (∀ v ∈ L.toFinset, ∃ e ∈ H.edges, ∃ s ∈ S, v ∈ e ∧ s ∈ e) := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _
    simp
  | append_singleton L' v ih =>
    intro hL
    have hL' : ∀ u ∈ L', ∃ e ∈ H.edges, u ∈ e :=
      fun u hu ↦ hL u (List.mem_append_left _ hu)
    obtain ⟨hsub', huniq', hcov'⟩ := ih hL'
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set S' := L'.foldl (greedyDegreeOneStep H) ∅
    dsimp only [greedyDegreeOneStep]
    split_ifs with hguard
    · refine ⟨?_, ?_, ?_⟩
      · intro u hu
        rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact Finset.mem_union_left _ (hsub' hu')
      · intro e he s₁ hs₁ s₂ hs₂ hs₁e hs₂e
        rcases Finset.mem_insert.mp hs₁ with rfl | hs₁' <;>
          rcases Finset.mem_insert.mp hs₂ with rfl | hs₂'
        · rfl
        · exact absurd ⟨hs₁e, hs₂e⟩ (hguard e he s₂ hs₂')
        · exact absurd ⟨hs₂e, hs₁e⟩ (hguard e he s₁ hs₁')
        · exact huniq' e he s₁ hs₁' s₂ hs₂' hs₁e hs₂e
      · intro u hu
        rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_union, Finset.mem_singleton] at hu
        rcases hu with hu' | rfl
        · obtain ⟨e, he, s, hsS', hue, hse⟩ := hcov' u hu'
          exact ⟨e, he, s, Finset.mem_insert_of_mem hsS', hue, hse⟩
        · obtain ⟨e, he, hve⟩ := hL u (List.mem_append_right _ List.mem_cons_self)
          exact ⟨e, he, u, Finset.mem_insert_self u S', hve, hve⟩
    · push Not at hguard
      obtain ⟨ev, hev, sv, hsvS', hvev, hsvev⟩ := hguard
      refine ⟨?_, huniq', ?_⟩
      · intro u hu
        rw [List.toFinset_append, Finset.mem_union]
        exact Or.inl (hsub' hu)
      · intro u hu
        rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_union, Finset.mem_singleton] at hu
        rcases hu with hu' | rfl
        · exact hcov' u hu'
        · exact ⟨ev, hev, sv, hsvS', hvev, hsvev⟩

private lemma exists_degree_one_vertex_of_nonempty {V : Type*} [Finite V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hdeg : H.IsDegenerate 1) (hne : H.edges.Nonempty) :
    ∃ v : V, H.degree v = 1 := by
  let W : Finset V := H.edges.biUnion id
  have hW : W.Nonempty := by
    obtain ⟨e, he⟩ := hne
    have hecard : 0 < #e := by rw [H.edge_card e he]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hecard
    exact ⟨v, Finset.mem_biUnion.mpr ⟨e, he, hv⟩⟩
  have hsubdeg := UniformHypergraph.isDegenerate_iff_isSubhypergraphDegenerate.mp hdeg
  obtain ⟨v, hvW, hdegv⟩ := UniformHypergraph.isSubhypergraphDegenerate_iff.mp hsubdeg W hW
  have hind : H.induce W = H := by
    ext e
    simp only [UniformHypergraph.mem_induce_edges_iff, and_iff_left_iff_imp]
    exact activeVertices_subset H e
  rw [hind] at hdegv
  obtain ⟨e, heH, hve⟩ := Finset.mem_biUnion.mp hvW
  have hge1 : 1 ≤ H.degree v := by
    rw [UniformHypergraph.degree_def]
    exact Finset.card_pos.mpr ⟨e, UniformHypergraph.mem_incEdges_iff.mpr ⟨heH, hve⟩⟩
  exact ⟨v, le_antisymm hdegv hge1⟩

private lemma exists_peel_generalisedHedgehog {V : Type*} [Finite V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hdeg : H.IsDegenerate 1) (hne : H.edges.Nonempty) :
    ∃ (V₁ : Finset V) (H₁ : UniformHypergraph 3 V)
      (hV₁ : ∀ e ∈ H₁.edges, e ⊆ V₁),
      H₁.edges ⊆ H.edges ∧
      H₁.edges.Nonempty ∧
      IsGeneralisedHedgehog (restrictEdgesToSubtype H₁ V₁ hV₁) ∧
      (∀ v ∈ V₁, ∃ e ∈ H₁.edges, v ∈ e) := by
  have : Fintype V := Fintype.ofFinite V
  let D₁ : Finset V := Finset.univ.filter (fun v : V ↦ H.degree v = 1)
  have hD₁_inc : ∀ v ∈ D₁, ∃ e ∈ H.edges, v ∈ e := by
    intro v hv
    have hd : #(H.incEdges v) = 1 := by
      rw [← UniformHypergraph.degree_def]
      exact (Finset.mem_filter.mp hv).2
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #(H.incEdges v))
    exact ⟨e, (UniformHypergraph.mem_incEdges_iff.mp he).1,
      (UniformHypergraph.mem_incEdges_iff.mp he).2⟩
  let S₁ : Finset V := D₁.toList.foldl (greedyDegreeOneStep H) ∅
  obtain ⟨hS₁_sub, hS₁_uniq, hS₁_cov⟩ :=
    greedyDegreeOneList_spec H D₁.toList (fun v hv ↦ hD₁_inc v (Finset.mem_toList.mp hv))
  have hS₁_sub_D₁ : S₁ ⊆ D₁ := fun v hv ↦
    Finset.mem_toList.mp (List.mem_toFinset.mp (hS₁_sub hv))
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨w, hw⟩ := exists_degree_one_vertex_of_nonempty hdeg hne
    have hwD₁ : w ∈ D₁.toList.toFinset :=
      List.mem_toFinset.mpr
        (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩))
    obtain ⟨_, _, s, hsS₁, _, _⟩ := hS₁_cov w hwD₁
    exact ⟨s, hsS₁⟩
  let H₁ : UniformHypergraph 3 V :=
    { edges := H.edges.filter (fun e ↦ ∃ s ∈ S₁, s ∈ e)
      edge_card := fun e he ↦ H.edge_card e (Finset.mem_filter.mp he).1 }
  have hH₁_sub : H₁.edges ⊆ H.edges := Finset.filter_subset _ _
  have hH₁_ne : H₁.edges.Nonempty := by
    obtain ⟨s, hsS₁⟩ := hS₁_ne
    obtain ⟨e, heH, hse⟩ := hD₁_inc s (hS₁_sub_D₁ hsS₁)
    exact ⟨e, Finset.mem_filter.mpr ⟨heH, s, hsS₁, hse⟩⟩
  have hH₁_deg1 : ∀ s ∈ S₁, H₁.degree s = 1 := by
    intro s hsS₁
    have hHdeg : H.degree s = 1 := (Finset.mem_filter.mp (hS₁_sub_D₁ hsS₁)).2
    have hle : H₁.degree s ≤ 1 :=
      (UniformHypergraph.degree_mono_edges hH₁_sub s).trans_eq hHdeg
    obtain ⟨e, heH, hse⟩ := hD₁_inc s (hS₁_sub_D₁ hsS₁)
    have heH₁ : e ∈ H₁.edges := Finset.mem_filter.mpr ⟨heH, s, hsS₁, hse⟩
    have hge : 1 ≤ H₁.degree s := by
      rw [UniformHypergraph.degree_def]
      exact Finset.card_pos.mpr ⟨e, UniformHypergraph.mem_incEdges_iff.mpr ⟨heH₁, hse⟩⟩
    exact le_antisymm hle hge
  have hH₁_uniq : ∀ e ∈ H₁.edges, ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₁, s₁ ∈ e → s₂ ∈ e → s₁ = s₂ :=
    fun e he ↦ hS₁_uniq e (hH₁_sub he)
  have hH₁_cov : ∀ e ∈ H₁.edges, ∃ s ∈ S₁, s ∈ e :=
    fun _ he ↦ (Finset.mem_filter.mp he).2
  refine ⟨H₁.edges.biUnion id, H₁, activeVertices_subset H₁, hH₁_sub, hH₁_ne,
    isGeneralisedHedgehog_restrictEdgesToSubtype_of_spikes H₁ S₁ hH₁_deg1 hH₁_uniq hH₁_cov,
    fun v hv ↦ ?_⟩
  obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
  exact ⟨e, he, hve⟩

private theorem exists_generalisedHedgehog_decomposition_aux {V : Type*} [Finite V]
    [DecidableEq V] :
    ∀ (m : ℕ) (H : UniformHypergraph 3 V), #H.edges ≤ m → H.IsDegenerate 1 →
      ∃ (t : ℕ) (V_sub : Fin t → Finset V) (H_sub : Fin t → UniformHypergraph 3 V)
        (hV_sub : ∀ i e, e ∈ (H_sub i).edges → e ⊆ V_sub i),
        (∀ i, IsGeneralisedHedgehog (restrictEdgesToSubtype (H_sub i) (V_sub i) (hV_sub i))) ∧
        (∀ i v, v ∈ V_sub i → ∃ e ∈ (H_sub i).edges, v ∈ e) ∧
        Pairwise (fun i j ↦ Disjoint (H_sub i).edges (H_sub j).edges) ∧
        H.edges = Finset.univ.biUnion (fun i ↦ (H_sub i).edges)
  | 0, H, hm, _ => by
    have hempty : H.edges = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    simp [hempty]
  | m + 1, H, hm, hdeg => by
    by_cases hempty : H.edges = ∅
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      simp [hempty]
    · have hne : H.edges.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨V₁, H₁, hV₁, hH₁_sub, hH₁_ne, hH₁_hedg, hV₁_noiso⟩ :=
        exists_peel_generalisedHedgehog hdeg hne
      let H' := H.sdiff H₁
      have hH'_sub : H'.edges ⊆ H.edges := H.edges_sdiff_subset H₁
      have hH'_deg : H'.IsDegenerate 1 := hdeg.of_edges_subset hH'_sub
      have hH'_lt : #H'.edges < #H.edges := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hH'_sub, fun heq ↦ ?_⟩
        obtain ⟨e, he₁⟩ := hH₁_ne
        have he' : e ∈ H'.edges := heq ▸ hH₁_sub he₁
        rw [UniformHypergraph.mem_sdiff_edges_iff] at he'
        exact he'.2 he₁
      obtain ⟨t', V_sub', H_sub', hV_sub', hIH_hedg, hIH_noiso, hIH_pw, hIH_union⟩ :=
        exists_generalisedHedgehog_decomposition_aux m H' (by omega) hH'_deg
      refine ⟨t' + 1, Fin.cases V₁ V_sub', Fin.cases H₁ H_sub', Fin.cases hV₁ hV_sub',
        ?_, ?_, ?_, ?_⟩
      · refine Fin.cases hH₁_hedg hIH_hedg
      · refine Fin.cases hV₁_noiso hIH_noiso
      · intro i j hij
        revert hij
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · intro hij
          exact absurd rfl hij
        · intro j' _
          dsimp only
          rw [Fin.cases_zero, Fin.cases_succ, Finset.disjoint_left]
          intro e he₁ hej'
          have heH' : e ∈ H'.edges := by
            rw [hIH_union]
            exact Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', hej'⟩
          rw [UniformHypergraph.mem_sdiff_edges_iff] at heH'
          exact heH'.2 he₁
        · intro i' _
          dsimp only
          rw [Fin.cases_succ, Fin.cases_zero, Finset.disjoint_left]
          intro e hei' he₁
          have heH' : e ∈ H'.edges := by
            rw [hIH_union]
            exact Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ i', hei'⟩
          rw [UniformHypergraph.mem_sdiff_edges_iff] at heH'
          exact heH'.2 he₁
        · intro i' j' hij
          dsimp only
          rw [Fin.cases_succ, Fin.cases_succ]
          exact hIH_pw (fun h ↦ hij (congrArg Fin.succ h))
      · rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.biUnion_insert]
        dsimp only
        rw [Fin.cases_zero]
        have htail :
            (Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩).biUnion
              (fun i ↦
                ((Fin.cases H₁ H_sub' : Fin (t' + 1) → UniformHypergraph 3 V) i).edges) =
              H'.edges := by
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_univ,
            Function.Embedding.coeFn_mk, true_and, exists_exists_eq_and, Fin.cases_succ,
            hIH_union]
        rw [htail, ← UniformHypergraph.edges_union,
          UniformHypergraph.union_sdiff_of_edges_subset hH₁_sub]

/-- **Generalised hedgehog decomposition**: every `1`-degenerate `3`-uniform hypergraph `H` with
no isolated vertices decomposes into finitely many edge-disjoint `3`-uniform generalised
hedgehogs `H_1, ..., H_t`. -/
theorem exists_generalisedHedgehog_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (hdeg : H.IsDegenerate 1)
    (hnoiso : ∀ v : V, ∃ e ∈ H.edges, v ∈ e) :
    ∃ (t : ℕ) (V_sub : Fin t → Finset V) (H_sub : Fin t → UniformHypergraph 3 V)
      (hV_sub : ∀ i e, e ∈ (H_sub i).edges → e ⊆ V_sub i),
      (∀ i, IsGeneralisedHedgehog (restrictEdgesToSubtype (H_sub i) (V_sub i) (hV_sub i))) ∧
      (∀ i v, v ∈ V_sub i → ∃ e ∈ (H_sub i).edges, v ∈ e) ∧
      Pairwise (fun i j ↦ Disjoint (H_sub i).edges (H_sub j).edges) ∧
      H.edges = Finset.univ.biUnion (fun i ↦ (H_sub i).edges) ∧
      (Finset.univ : Finset V) = Finset.univ.biUnion V_sub := by
  obtain ⟨t, V_sub, H_sub, hV_sub, hhedg, hsubnoiso, hpw, hunion⟩ :=
    exists_generalisedHedgehog_decomposition_aux (#H.edges) H le_rfl hdeg
  refine ⟨t, V_sub, H_sub, hV_sub, hhedg, hsubnoiso, hpw, hunion, ?_⟩
  ext v
  simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
  obtain ⟨e, heH, hve⟩ := hnoiso v
  rw [hunion, Finset.mem_biUnion] at heH
  obtain ⟨i, _, hei⟩ := heH
  exact ⟨i, trivial, hV_sub i e hei hve⟩

end Decomposition

/-! ### 3. Concrete non-vacuity and multi-component witness -/

section Witnesses

/-- The `5`-vertex, `3`-edge `3`-uniform hypergraph on `Fin 5` with hyperedges `{0, 1, 2}`,
`{0, 1, 3}`, and `{2, 3, 4}`. -/
def threeEdgeNonHedgehog : UniformHypergraph 3 (Fin 5) where
  edges := { {0, 1, 2}, {0, 1, 3}, {2, 3, 4} }
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide

/-- `threeEdgeNonHedgehog` is `1`-degenerate (via the elimination order `4, 2, 3, 1, 0`). -/
theorem isDegenerate_one_threeEdgeNonHedgehog :
    threeEdgeNonHedgehog.IsDegenerate 1 := by
  rw [UniformHypergraph.isDegenerate_iff_exists_equiv_fin]
  let fwd : Fin 5 → Fin 5
    | 0 => 4
    | 1 => 2
    | 2 => 3
    | 3 => 1
    | 4 => 0
  let inv : Fin 5 → Fin 5
    | 0 => 4
    | 1 => 3
    | 2 => 1
    | 3 => 2
    | 4 => 0
  let ord : Fin 5 ≃ Fin 5 :=
    { toFun := fwd
      invFun := inv
      left_inv := by decide
      right_inv := by decide }
  refine ⟨5, ord, ?_⟩
  rw [UniformHypergraph.isDegeneracyOrdering_iff]
  intro i
  rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def,
    UniformHypergraph.edges_induce, UniformHypergraph.suffixVerts_def]
  dsimp only [threeEdgeNonHedgehog]
  fin_cases i <;> decide

/-- `threeEdgeNonHedgehog` has no isolated vertices. -/
theorem noIsolated_threeEdgeNonHedgehog :
    ∀ v : Fin 5, ∃ e ∈ threeEdgeNonHedgehog.edges, v ∈ e := by
  intro v
  fin_cases v
  · exact ⟨{0, 1, 2}, by decide, by decide⟩
  · exact ⟨{0, 1, 2}, by decide, by decide⟩
  · exact ⟨{0, 1, 2}, by decide, by decide⟩
  · exact ⟨{0, 1, 3}, by decide, by decide⟩
  · exact ⟨{2, 3, 4}, by decide, by decide⟩

/-- `threeEdgeNonHedgehog` is not a single `3`-uniform generalised hedgehog, because vertices `0`,
`1`, and `2` each have degree `2` and thus none of them can be a spike in `{0, 1, 2}`. -/
theorem not_isGeneralisedHedgehog_threeEdgeNonHedgehog :
    ¬ IsGeneralisedHedgehog threeEdgeNonHedgehog := by
  rintro ⟨B, S, hBS⟩
  have hnotS : ∀ v ∈ ({0, 1, 2} : Finset (Fin 5)), v ∉ S := by
    intro v hv hvS
    have hdeg := hBS.degree_spike_eq_one hvS
    rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def] at hdeg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact absurd hdeg (by decide)
  obtain ⟨s, hsS, p, _, heq⟩ := hBS.2.2.2 {0, 1, 2} (by decide)
  have hs_mem : s ∈ ({0, 1, 2} : Finset (Fin 5)) := heq ▸ Finset.mem_insert_self s p
  exact hnotS s hs_mem hsS

/-- `threeEdgeNonHedgehog` witnesses that a `1`-degenerate `3`-uniform hypergraph with no
isolated vertices can fail to be a single generalised hedgehog, so every decomposition given by
`exists_generalisedHedgehog_decomposition` requires `t ≥ 2` components. -/
theorem exists_oneDegenerate_noIsolated_decomposition_nontrivial :
    ∃ (H : UniformHypergraph 3 (Fin 5)),
      H.IsDegenerate 1 ∧
      (∀ v : Fin 5, ∃ e ∈ H.edges, v ∈ e) ∧
      ¬ IsGeneralisedHedgehog H ∧
      ∀ (t : ℕ) (V_sub : Fin t → Finset (Fin 5)) (H_sub : Fin t → UniformHypergraph 3 (Fin 5))
        (hV_sub : ∀ i e, e ∈ (H_sub i).edges → e ⊆ V_sub i),
        (∀ i, IsGeneralisedHedgehog (restrictEdgesToSubtype (H_sub i) (V_sub i) (hV_sub i))) →
        H.edges = Finset.univ.biUnion (fun i ↦ (H_sub i).edges) →
        (Finset.univ : Finset (Fin 5)) = Finset.univ.biUnion V_sub →
        2 ≤ t := by
  refine ⟨threeEdgeNonHedgehog, isDegenerate_one_threeEdgeNonHedgehog,
    noIsolated_threeEdgeNonHedgehog, not_isGeneralisedHedgehog_threeEdgeNonHedgehog, ?_⟩
  intro t V_sub H_sub hV_sub hhedg hunion hVunion
  match t with
  | 0 =>
    exfalso
    simp [threeEdgeNonHedgehog] at hunion
  | 1 =>
    have hV0 : V_sub 0 = Finset.univ := by
      simpa using hVunion.symm
    have hH0 : (H_sub 0).edges = threeEdgeNonHedgehog.edges := by
      simpa using hunion.symm
    let eUniv : {v : Fin 5 // v ∈ V_sub 0} ≃ Fin 5 :=
      Equiv.subtypeUnivEquiv (fun v ↦ hV0 ▸ Finset.mem_univ v)
    let φ : (restrictEdgesToSubtype (H_sub 0) (V_sub 0) (hV_sub 0)).Iso threeEdgeNonHedgehog :=
      { toEquiv := eUniv
        mem_edges_iff := fun f _ ↦ by
          rw [mem_restrictEdgesToSubtype_edges_iff, ← hH0]
          have hmap :
              f.map eUniv.toEmbedding = f.map (Function.Embedding.subtype (· ∈ V_sub 0)) := by
            ext x
            simp only [Finset.mem_map, eUniv, Equiv.coe_toEmbedding,
              Equiv.subtypeUnivEquiv_apply, Function.Embedding.coe_subtype, Subtype.exists]
          rw [hmap] }
    exact absurd (Iso.isGeneralisedHedgehog φ (hhedg 0))
      not_isGeneralisedHedgehog_threeEdgeNonHedgehog
  | _ + 2 => omega

end Witnesses

end Papers.arxiv_2507_23623
