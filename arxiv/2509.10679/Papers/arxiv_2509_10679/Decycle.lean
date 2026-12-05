module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, Peleg Michaeli, "A
   generalised Ramsey--Turán problem for matchings", arXiv:2509.10679 (v1),
   https://arxiv.org/abs/2509.10679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10679.SingleColor
public import Papers.arxiv_2509_10679.Hyperforest

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Partial Multi-Colourings, GE-Surplus Hypergraphs, and Decycling

Formalizes Subsection 3.1 (`sec:decycle`, excluding hyperforest and $\sigma$-maximality
prerequisites in `Hyperforest.lean`) from Peter Keevash and Peleg Michaeli, *"A generalised
Ramsey–Turán problem for matchings"* (`arXiv:2509.10679v1`, `monomatch.tex:1651-1903`), under
standard Lean axioms:
- Partial multi-colourings (`PartialMultiColoring`), `ofColoring`, `underlyingGraph`,
  `matchingNumSum`, `PartialMultiColoring.copyCount`, `starGraph`, `eraseStarGraph`, and
  `PartialMultiColoring.uncolor` (`monomatch.tex:1651-1675`),
- GE-surplus hypergraphs `cliqueHypergraph` ($\mathcal{K}(\mathcal{G})$), `aHypergraph`
  ($\mathcal{A}(\mathcal{G})$), and `geSurplus` ($\sigma_{\mathcal{G}}$)
  (`monomatch.tex:1678-1693`),
- Properness (`IsProper`), $AD$/$D$/$\Theta$-completeness (`IsADCompleteMC`, `IsDCompleteMC`,
  `IsThetaComplete`), $D$-acyclicity (`IsDAcyclic`), and Lemma 3.4 (`lem:acyclic:stable`,
  `lem_acyclic_stable`) (`monomatch.tex:1695-1800`),
- Algorithm 6 (`alg:decycle`, `decycleSet`, `decycle`) and Lemma 3.5 (`lem:decycle`,
  `lem_decycle`) (`monomatch.tex:1711-1903`).
-/

public section

namespace Papers.arxiv_2509_10679

open SimpleGraph Finset
open scoped BigOperators

/-! ### 0. Internal Graph-Isomorphism and Induced-Subgraph Transport Helpers -/

private lemma iso_reachable_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {u v : V₁} : G₂.Reachable (e u) (e v) ↔ G₁.Reachable u v :=
  ⟨fun ⟨p⟩ ↦ ⟨by simpa using p.map e.symm.toHom⟩, fun ⟨p⟩ ↦ ⟨p.map e.toHom⟩⟩

private lemma maxMatchedOn_univ_le_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.maxMatchedOn univ ≤ G₂.maxMatchedOn univ := by
  classical
  obtain ⟨m, hm, hmax⟩ := G₁.exists_isMatchOn_maxMatchedOn univ
  let m' : V₂ → Option V₂ := fun y ↦ (m (e.symm y)).map e
  have hm' : G₂.IsMatchOn univ m' := by
    refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · simp only [m', Option.map_eq_some_iff] at huv
      obtain ⟨w, hw, rfl⟩ := huv
      have hadj := (hm.1 (e.symm u) w hw).2.2
      exact ⟨mem_univ _, mem_univ _, by simpa using e.map_rel_iff.mpr hadj⟩
    · simp only [m', Option.map_eq_some_iff] at huv ⊢
      obtain ⟨w, hw, rfl⟩ := huv
      exact ⟨e.symm u, by simpa using hm.2 (e.symm u) w hw, by simp⟩
  have hcard : matchedOn univ m' = matchedOn univ m := by
    rw [matchedOn_def, matchedOn_def]
    refine card_bij (fun y _ ↦ e.symm y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
      fun x hx ↦ ⟨e x, mem_filter.mpr ⟨mem_univ _, by simpa [m'] using (mem_filter.mp hx).2⟩,
        by simp⟩
    simpa [m'] using (mem_filter.mp hy).2
  exact hmax ▸ hcard ▸ matchedOn_le_maxMatchedOn hm'

private lemma maxMatchingSize_eq_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.maxMatchingSize = G₂.maxMatchingSize := by
  have h1 := maxMatchedOn_univ_le_of_iso e
  have h2 := maxMatchedOn_univ_le_of_iso e.symm
  rw [maxMatchedOn_univ_eq_two_mul_maxMatchingSize,
    maxMatchedOn_univ_eq_two_mul_maxMatchingSize] at h1 h2
  omega

private lemma iso_isDComplete_mp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (hD₁ : IsDComplete G₁) :
    IsDComplete G₂ := by
  classical
  rw [isDComplete_iff_disjoint_odd_cliques] at hD₁ ⊢
  rintro K ⟨u, huK⟩
  let K' : Finset V₁ := univ.filter fun a ↦ e a ∈ K
  have hK' : ∀ v : V₁, v ∈ K' ↔ G₁.Reachable (e.symm u) v := fun v ↦ by
    simp only [K', mem_filter, mem_univ, true_and, huK]
    simpa using iso_reachable_iff e (u := e.symm u) (v := v)
  obtain ⟨hcliq, hodd⟩ := hD₁ K' ⟨e.symm u, hK'⟩
  have hmap : K'.map e.toEquiv.toEmbedding = K := by
    ext y
    simp only [mem_map, K', mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨a, ha, hfa⟩ ↦ hfa ▸ ha, fun hy ↦ ⟨e.symm y, by simpa using hy, by simp⟩⟩
  rw [← hmap, card_map]
  refine ⟨fun x hx y hy hne ↦ ?_, hodd⟩
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
  exact e.map_rel_iff.mpr (hcliq ha hb fun h ↦ hne (congrArg e h))

private lemma iso_isDComplete {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    IsDComplete G₁ ↔ IsDComplete G₂ :=
  ⟨iso_isDComplete_mp e, iso_isDComplete_mp e.symm⟩

private lemma iso_isADComplete_mp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (hAD₁ : IsADComplete G₁) :
    IsADComplete G₂ := by
  classical
  have hst := isADComplete_iff.mp hAD₁
  have hprops := geComps_props G₁
  let m : Finset V₁ → Finset V₂ := Finset.map e.toEquiv.toEmbedding
  have hm_inj : Function.Injective m := Finset.map_injective _
  refine (isADComplete_of_partition (G := G₂) (A := m (geA G₁)) (D := m (geD G₁))
    (comps := (geComps G₁).image m)
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp h1
      obtain ⟨d, hd, he⟩ := mem_map.mp h2
      exact Finset.disjoint_left.mp (disjoint_geD_geA G₁) hd (e.injective he ▸ ha))
    (ext fun b ↦ ⟨fun _ ↦ mem_univ _, fun _ ↦ by
      have h0 := geC_union_geA_union_geD G₁
      rw [hst.1, empty_union] at h0
      rcases mem_union.mp (h0.symm ▸ mem_univ (e.symm b)) with ha | hd
      · exact mem_union_left _ (mem_map.mpr ⟨e.symm b, ha, by simp⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨e.symm b, hd, by simp⟩)⟩)
    (fun _ hb v hne ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
      simpa using e.map_rel_iff.mpr (hst.2.1 a ha (e.symm v) fun h ↦ hne (by simp [h])))
    (fun _ hC ↦ by
      obtain ⟨K, hK, rfl⟩ := mem_image.mp hC
      obtain ⟨u, hu⟩ := (hprops.1 K hK).1
      exact ⟨⟨e u, mem_map.mpr ⟨u, hu, rfl⟩⟩, (card_map _).symm ▸ (hst.2.2.1 K hK).2,
        fun _ ha _ hb hne ↦ by
          obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
          obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
          exact e.map_rel_iff.mpr ((hst.2.2.1 K hK).1 hx hy fun h ↦ hne (congrArg e h))⟩)
    (fun _ h1 _ h2 hne ↦ Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by
      obtain ⟨K₁, hK₁, rfl⟩ := mem_image.mp h1
      obtain ⟨K₂, hK₂, rfl⟩ := mem_image.mp h2
      obtain ⟨x₁, hx₁, rfl⟩ := mem_map.mp hx1
      obtain ⟨x₂, hx₂, he⟩ := mem_map.mp hx2
      exact Finset.disjoint_left.mp (hprops.2.2.1 hK₁ hK₂ fun h ↦ hne (congrArg m h))
        hx₁ (e.injective he ▸ hx₂))
    (ext fun b ↦ ⟨fun hb ↦ by
        obtain ⟨_, hC, hbc⟩ := mem_biUnion.mp hb
        obtain ⟨K, hK, rfl⟩ := mem_image.mp hC
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hbc
        exact mem_map.mpr ⟨x, (hprops.1 K hK).2.1 hx, rfl⟩,
      fun hb ↦ by
        obtain ⟨x, hxD, rfl⟩ := mem_map.mp hb
        obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp (hprops.2.2.2 ▸ hxD)
        exact mem_biUnion.mpr ⟨m K, mem_image_of_mem _ hK, mem_map.mpr ⟨x, hxK, rfl⟩⟩⟩)
    (fun _ hC _ hu _ hv hadj ↦ by
      obtain ⟨K, hK, rfl⟩ := mem_image.mp hC
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
      exact mem_map.mpr ⟨y, hprops.2.1 K hK x hx y hy (e.map_rel_iff.mp hadj), rfl⟩)
    (fun ⟨_, hb⟩ ↦ by
      obtain ⟨a, _, _⟩ := mem_map.mp hb
      rw [card_map, card_image_of_injective _ hm_inj]
      exact hst.2.2.2 ⟨a⟩)).1

private lemma iso_isADComplete {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    IsADComplete G₁ ↔ IsADComplete G₂ :=
  ⟨iso_isADComplete_mp e, iso_isADComplete_mp e.symm⟩

private lemma mem_geComps_of_isDComplete {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hD : IsDComplete G) {K : Finset V} :
    K ∈ geComps G ↔ ∃ u : V, ∀ v : V, v ∈ K ↔ G.Reachable u v := by
  have hD_eq := (isDComplete_iff.mp hD).2.2.1
  rw [mem_geComps]
  refine ⟨fun ⟨u, huD, huK⟩ ↦ ⟨u, fun v ↦ (huK v).trans ?_⟩, fun ⟨u, huK⟩ ↦ ?_⟩
  · exact ⟨fun ⟨_, _, ⟨p⟩⟩ ↦ ⟨p.map (Embedding.induce _).toHom⟩,
      fun ⟨p⟩ ↦ ⟨huD, hD_eq ▸ mem_univ v, ⟨p.induce _ fun _ _ ↦ hD_eq ▸ mem_univ _⟩⟩⟩
  · have huD : u ∈ geD G := hD_eq ▸ mem_univ u
    refine ⟨u, huD, fun v ↦ (huK v).trans ?_⟩
    exact ⟨fun ⟨p⟩ ↦ ⟨huD, hD_eq ▸ mem_univ v, ⟨p.induce _ fun _ _ ↦ hD_eq ▸ mem_univ _⟩⟩,
      fun ⟨_, _, ⟨p⟩⟩ ↦ ⟨p.map (Embedding.induce _).toHom⟩⟩

private lemma geComps_iso_of_isDComplete {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hD : IsDComplete G₁) (e : G₁ ≃g G₂) :
    geComps G₂ = (geComps G₁).image (Finset.map e.toEquiv.toEmbedding) := by
  classical
  have hD₂ : IsDComplete G₂ := (iso_isDComplete e).mp hD
  ext K₂
  rw [mem_geComps_of_isDComplete hD₂, mem_image]
  constructor
  · rintro ⟨u₂, hu₂⟩
    let K₁ : Finset V₁ := univ.filter fun a ↦ e a ∈ K₂
    have hK₁ : K₁ ∈ geComps G₁ := (mem_geComps_of_isDComplete hD).mpr ⟨e.symm u₂, fun v ↦ by
      simp only [K₁, mem_filter, mem_univ, true_and, hu₂]
      simpa using iso_reachable_iff e (u := e.symm u₂) (v := v)⟩
    refine ⟨K₁, hK₁, ext fun y ↦ ?_⟩
    simp only [mem_map, K₁, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨a, ha, hfa⟩ ↦ hfa ▸ ha, fun hy ↦ ⟨e.symm y, by simpa using hy, by simp⟩⟩
  · rintro ⟨K₁, hK₁, rfl⟩
    obtain ⟨u₁, hu₁⟩ := (mem_geComps_of_isDComplete hD).mp hK₁
    refine ⟨e u₁, fun y ↦ ?_⟩
    simp only [mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ (iso_reachable_iff e).mpr ((hu₁ a).mp ha),
      fun hy ↦ ⟨e.symm y, (hu₁ _).mpr ((iso_reachable_iff e).mp (by simpa using hy)), by simp⟩⟩

private lemma isDComplete_of_induce_of_adj_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hiso : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S)
    (hD : IsDComplete (G.induce (S : Set V))) : IsDComplete G := by
  classical
  have hDon : IsDCompleteOn G S := isDCompleteOn_iff_induce.mpr hD
  obtain ⟨hADon, hAon⟩ := (isDCompleteOn_def G S).mp hDon
  have hAD := isADCompleteOn_iff.mp hADon
  have hDs : G.gallaiEdmondsD S = S := by
    rw [← map_geD_induce G S, (isDComplete_iff.mp hD).2.2.1]
    ext x
    simp
  rw [isDComplete_iff]
  refine ⟨by rw [geC_eq_of_adj_mem hiso, hAD.1], by rw [geA_eq_of_adj_mem hiso, hAon],
    by rw [geD_eq_of_adj_mem hiso, hDs, union_sdiff_of_subset (subset_univ S)], fun K hK ↦ ?_⟩
  rw [geComps_eq_of_adj_mem hiso, mem_union, mem_image] at hK
  rcases hK with hKS | ⟨v, _, rfl⟩
  · exact hAD.2.2.1 K hKS
  · exact ⟨by simp [IsClique], by simp⟩

private lemma isADComplete_sdiff_geA {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hAD : IsADComplete G) :
    let G' := G.induce ((univ \ geA G : Finset V) : Set V)
    IsDComplete G' ∧ (geComps G').image (Finset.map (Function.Embedding.subtype _)) = geComps G ∧
      G'.maxMatchingSize + (geA G).card = G.maxMatchingSize := by
  intro G'
  have hst := isADComplete_iff.mp hAD
  have hs := gallaiEdmonds_sdiff_gallaiEdmondsA G univ
  simp only [← geD_def, ← geA_def, ← geC_def, ← geComps_def] at hs
  have hD_S : G.gallaiEdmondsD (univ \ geA G) = univ \ geA G := by
    rw [hs.1]
    have hun := geC_union_geA_union_geD G
    rw [hst.1, empty_union] at hun
    ext x
    simp only [mem_sdiff, mem_univ, true_and]
    exact ⟨fun hxD hxA ↦ disjoint_left.mp (disjoint_geD_geA G) hxD hxA,
      fun hxA ↦ (mem_union.mp (hun.symm ▸ mem_univ x)).resolve_left hxA⟩
  let emb : ↥((univ \ geA G : Finset V) : Set V) ↪ V := Function.Embedding.subtype _
  have hC' : geC G' = ∅ := by
    rw [← map_eq_empty (f := emb), map_geC_induce, hs.2.2.1, hst.1]
  have hA' : geA G' = ∅ := by
    rw [← map_eq_empty (f := emb), map_geA_induce, hs.2.1]
  have hD' : geD G' = univ := by
    apply Finset.map_injective emb
    rw [map_geD_induce, hD_S]
    ext x
    simp [emb]
  have hComps' : (geComps G').image (Finset.map emb) = geComps G := by
    rw [image_map_geComps_induce, hs.2.2.2.1]
  have hD'_complete : IsDComplete G' := by
    rw [isDComplete_iff]
    refine ⟨hC', hA', hD', fun K' hK' ↦ ?_⟩
    have hK := hComps' ▸ mem_image_of_mem (Finset.map emb) hK'
    obtain ⟨hcliq, hodd⟩ := hst.2.2.1 _ hK
    refine ⟨fun a ha b hb hne ↦ ?_, ?_⟩
    · dsimp only [G']
      rw [induce_adj]
      exact hcliq (mem_map.mpr ⟨a, ha, rfl⟩) (mem_map.mpr ⟨b, hb, rfl⟩)
        (fun h ↦ hne (Subtype.ext h))
    · rwa [← card_map emb]
  have hm1 := hs.2.2.2.2
  rw [maxMatchedOn_eq_two_mul_maxMatchingSize_induce,
    maxMatchedOn_univ_eq_two_mul_maxMatchingSize] at hm1
  change 2 * G'.maxMatchingSize + 2 * (geA G).card = 2 * G.maxMatchingSize at hm1
  exact ⟨hD'_complete, hComps', by omega⟩

/-! ### 1. Partial Multi-Colourings & Uncolouring (`monomatch.tex:1651-1675`) -/

/-- A partial $q$-multi-colouring $\mathcal{G} = (G_0, G_1, \dots, G_q)$ with uncoloured graph
`uncolored`, colour graphs `color : Fin q → SimpleGraph V`, and designated vertex set
`theta = \Theta(\mathcal{G})` (`monomatch.tex:1651-1662, 1701-1703`). -/
@[ext]
structure PartialMultiColoring (V : Type*) (q : ℕ) where
  /-- The uncoloured graph $G_0$. -/
  uncolored : SimpleGraph V
  /-- The $q$ coloured graphs $G_1, \dots, G_q$. -/
  color : Fin q → SimpleGraph V
  /-- The designated vertex set $\Theta(\mathcal{G})$. -/
  theta : Finset V

/-- Embeds a $q$-multi-colouring `c` as a partial multi-colouring with `uncolored := ⊥` and
`theta := ∅` (`monomatch.tex:1655-1656`). -/
def ofColoring {V : Type*} {q : ℕ} (c : Fin q → SimpleGraph V) : PartialMultiColoring V q where
  uncolored := ⊥
  color := c
  theta := ∅

theorem ofColoring_def {V : Type*} {q : ℕ} (c : Fin q → SimpleGraph V) :
    ofColoring c = ⟨⊥, c, ∅⟩ := by rw [ofColoring]

@[simp, grind =] theorem ofColoring_uncolored {V : Type*} {q : ℕ}
    (c : Fin q → SimpleGraph V) : (ofColoring c).uncolored = ⊥ := by rw [ofColoring_def]
@[simp, grind =] theorem ofColoring_color {V : Type*} {q : ℕ}
    (c : Fin q → SimpleGraph V) : (ofColoring c).color = c := by rw [ofColoring_def]
@[simp, grind =] theorem ofColoring_theta {V : Type*} {q : ℕ}
    (c : Fin q → SimpleGraph V) : (ofColoring c).theta = ∅ := by rw [ofColoring_def]

/-- The underlying graph $G_0 \cup \bigcup_{j=1}^q G_j$ of a partial multi-colouring
(`monomatch.tex:1660-1661`). -/
def underlyingGraph {V : Type*} {q : ℕ} (G : PartialMultiColoring V q) : SimpleGraph V :=
  G.uncolored ⊔ (⨆ j : Fin q, G.color j)

theorem underlyingGraph_def {V : Type*} {q : ℕ} (G : PartialMultiColoring V q) :
    underlyingGraph G = G.uncolored ⊔ (⨆ j : Fin q, G.color j) := by rw [underlyingGraph]

@[simp, grind =] theorem underlyingGraph_adj {V : Type*} {q : ℕ}
    {G : PartialMultiColoring V q} {u v : V} :
    (underlyingGraph G).Adj u v ↔ G.uncolored.Adj u v ∨ ∃ j : Fin q, (G.color j).Adj u v := by
  rw [underlyingGraph_def, sup_adj]; simp

theorem uncolored_le_underlyingGraph {V : Type*} {q : ℕ} (G : PartialMultiColoring V q) :
    G.uncolored ≤ underlyingGraph G := by
  rw [underlyingGraph_def]; exact le_sup_left

theorem color_le_underlyingGraph {V : Type*} {q : ℕ} (G : PartialMultiColoring V q) (j : Fin q) :
    G.color j ≤ underlyingGraph G := by
  rw [underlyingGraph_def]; exact (le_iSup G.color j).trans le_sup_right

theorem underlyingGraph_ofColoring {V : Type*} {q : ℕ} (c : Fin q → SimpleGraph V) :
    underlyingGraph (ofColoring c) = ⨆ j : Fin q, c j := by
  rw [underlyingGraph_def, ofColoring_uncolored, ofColoring_color, bot_sup_eq]

/-- The matching-number sum $\nu_\Sigma(\mathcal{G}) = \sum_{j=1}^q \nu(G_j)$
(`monomatch.tex:1658-1659`). -/
noncomputable def matchingNumSum {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) : ℕ :=
  ∑ j : Fin q, (G.color j).maxMatchingSize

theorem matchingNumSum_def {V : Type*} [Fintype V] {q : ℕ} (G : PartialMultiColoring V q) :
    matchingNumSum G = ∑ j : Fin q, (G.color j).maxMatchingSize := by rw [matchingNumSum]

@[simp, grind =] theorem matchingNumSum_ofColoring {V : Type*} [Fintype V] {q : ℕ}
    (c : Fin q → SimpleGraph V) :
    matchingNumSum (ofColoring c) = ∑ j : Fin q, (c j).maxMatchingSize := by
  rw [matchingNumSum_def, ofColoring_color]

/-- The unlabelled copy count $m_\ell(\mathcal{G})$ of $K_\ell$ in the underlying graph of
`G` (`monomatch.tex:1806`). -/
noncomputable def PartialMultiColoring.copyCount {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) (ℓ : ℕ) : ℕ :=
  (underlyingGraph G).copyCount (⊤ : SimpleGraph (Fin ℓ))

theorem PartialMultiColoring.copyCount_def {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) (ℓ : ℕ) :
    G.copyCount ℓ = (underlyingGraph G).copyCount (⊤ : SimpleGraph (Fin ℓ)) := by
  rw [PartialMultiColoring.copyCount]

theorem copyCount_mono_of_underlyingGraph_le {V : Type*} [Fintype V] {q : ℕ}
    {G₁ G₂ : PartialMultiColoring V q} (hle : underlyingGraph G₁ ≤ underlyingGraph G₂) (ℓ : ℕ) :
    G₁.copyCount ℓ ≤ G₂.copyCount ℓ := by
  rw [PartialMultiColoring.copyCount_def, PartialMultiColoring.copyCount_def]
  exact copyCount_top_mono hle ℓ

theorem copyCount_ofColoring_eq {V : Type*} [Fintype V] {q : ℕ} {H : SimpleGraph V}
    {c : Fin q → SimpleGraph V} (hc : IsMultiColoring H c) (ℓ : ℕ) :
    (ofColoring c).copyCount ℓ = H.copyCount (⊤ : SimpleGraph (Fin ℓ)) := by
  rw [PartialMultiColoring.copyCount_def, underlyingGraph_ofColoring, isMultiColoring_iff.mp hc]

/-- The star neighbourhood graph $\nabla_T$ consisting of all distinct pairs intersecting `T`
(`monomatch.tex:1664-1666`). -/
def starGraph {V : Type*} (T : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (u ∈ T ∨ v ∈ T)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem starGraph_def {V : Type*} (T : Finset V) :
    (starGraph T).Adj = fun u v ↦ u ≠ v ∧ (u ∈ T ∨ v ∈ T) := by ext u v; rw [starGraph]

@[simp, grind =] theorem starGraph_adj {V : Type*} {T : Finset V} {u v : V} :
    (starGraph T).Adj u v ↔ u ≠ v ∧ (u ∈ T ∨ v ∈ T) := by rw [starGraph]

@[simp, grind =] theorem starGraph_empty {V : Type*} : starGraph (∅ : Finset V) = ⊥ := by
  ext u v; simp

theorem starGraph_union {V : Type*} [DecidableEq V] (S T : Finset V) :
    starGraph (S ∪ T) = starGraph S ⊔ starGraph T := by
  ext u v; simp only [starGraph_adj, sup_adj, mem_union]; tauto

theorem starGraph_isVertexCover {V : Type*} (T : Finset V) :
    (starGraph T).IsVertexCover (T : Set V) :=
  fun _ _ h ↦ (starGraph_adj.mp h).2

theorem starGraph_eq_top_iff {V : Type*} [Fintype V] {T : Finset V} :
    starGraph T = ⊤ ↔ Fintype.card V - 1 ≤ T.card := by
  classical
  constructor
  · intro heq
    by_contra hlt
    have hge : 2 ≤ (univ \ T).card := by
      have := card_sdiff_add_card_eq_card (subset_univ T)
      rw [card_univ] at this; omega
    obtain ⟨u, v, hu, hv, huv⟩ := one_lt_card_iff.mp hge
    have hadj : (starGraph T).Adj u v := heq ▸ (top_adj u v).mpr huv
    exact (starGraph_adj.mp hadj).2.elim (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2
  · intro hle
    ext u v
    simp only [starGraph_adj, top_adj]
    refine ⟨And.left, fun huv ↦ ⟨huv, ?_⟩⟩
    by_contra hnot
    push Not at hnot
    have hge : 2 ≤ (univ \ T).card := one_lt_card_iff.mpr
      ⟨u, v, mem_sdiff.mpr ⟨mem_univ u, hnot.1⟩, mem_sdiff.mpr ⟨mem_univ v, hnot.2⟩, huv⟩
    have := card_sdiff_add_card_eq_card (subset_univ T)
    rw [card_univ] at this; omega

/-- Removes all edges incident to `T` from `H`: $E(H) \setminus \nabla_T$
(`monomatch.tex:1671`). -/
def eraseStarGraph {V : Type*} (H : SimpleGraph V) (T : Finset V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ u ∉ T ∧ v ∉ T
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ ↦ ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ H.loopless.irrefl _ h⟩

theorem eraseStarGraph_def {V : Type*} (H : SimpleGraph V) (T : Finset V) :
    (eraseStarGraph H T).Adj = fun u v ↦ H.Adj u v ∧ u ∉ T ∧ v ∉ T := by
  ext u v; rw [eraseStarGraph]

@[simp, grind =] theorem eraseStarGraph_adj {V : Type*} {H : SimpleGraph V} {T : Finset V}
    {u v : V} : (eraseStarGraph H T).Adj u v ↔ H.Adj u v ∧ u ∉ T ∧ v ∉ T := by rw [eraseStarGraph]

theorem eraseStarGraph_le {V : Type*} (H : SimpleGraph V) (T : Finset V) :
    eraseStarGraph H T ≤ H := fun _ _ h ↦ (eraseStarGraph_adj.mp h).1

@[simp, grind =] theorem eraseStarGraph_empty {V : Type*} (H : SimpleGraph V) :
    eraseStarGraph H ∅ = H := by ext u v; simp

theorem maxMatchingSize_eraseStarGraph_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (T : Finset V) :
    (eraseStarGraph H T).maxMatchingSize = (H.induce ((T : Set V)ᶜ)).maxMatchingSize := by
  have hiso : ∀ ⦃u v : V⦄, (eraseStarGraph H T).Adj u v → u ∈ univ \ T ∧ v ∈ univ \ T := by
    intro u v h
    obtain ⟨_, hu, hv⟩ := eraseStarGraph_adj.mp h
    exact ⟨mem_sdiff.mpr ⟨mem_univ u, hu⟩, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩
  rw [maxMatchingSize_eq_induce_of_adj_mem hiso]
  let e : (eraseStarGraph H T).induce ((univ \ T : Finset V) : Set V) ≃g
      H.induce ((T : Set V)ᶜ) :=
    { toFun := fun x ↦ ⟨x.1, (mem_sdiff.mp x.2).2⟩
      invFun := fun y ↦ ⟨y.1, mem_sdiff.mpr ⟨mem_univ y.1, y.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := @fun x y ↦ by
        simp [eraseStarGraph_adj, (mem_sdiff.mp x.2).2, (mem_sdiff.mp y.2).2] }
  exact maxMatchingSize_eq_of_iso e

/-- Uncolouring operation $\mathrm{uncolour}(\mathcal{G}; T)$ (`monomatch.tex:1668-1674`):
connects all vertices in `T` to all other vertices via uncoloured edges, deletes all coloured
edges incident to `T`, and extends `theta` by `T`. -/
noncomputable def PartialMultiColoring.uncolor {V : Type*} {q : ℕ}
    (G : PartialMultiColoring V q) (T : Finset V) : PartialMultiColoring V q := by
  classical
  exact
    { uncolored := G.uncolored ⊔ starGraph T
      color := fun j ↦ eraseStarGraph (G.color j) T
      theta := G.theta ∪ T }

theorem PartialMultiColoring.uncolor_def {V : Type*} [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (T : Finset V) :
    G.uncolor T = ⟨G.uncolored ⊔ starGraph T, fun j ↦ eraseStarGraph (G.color j) T,
      G.theta ∪ T⟩ := by
  rw [PartialMultiColoring.uncolor]; ext <;> simp

@[simp, grind =] theorem uncolor_uncolored {V : Type*} {q : ℕ}
    (G : PartialMultiColoring V q) (T : Finset V) :
    (G.uncolor T).uncolored = G.uncolored ⊔ starGraph T := by
  classical rw [PartialMultiColoring.uncolor]

@[simp, grind =] theorem uncolor_color {V : Type*} {q : ℕ}
    (G : PartialMultiColoring V q) (T : Finset V) (j : Fin q) :
    (G.uncolor T).color j = eraseStarGraph (G.color j) T := by
  classical rw [PartialMultiColoring.uncolor]

@[simp, grind =] theorem mem_uncolor_theta {V : Type*} {q : ℕ}
    {G : PartialMultiColoring V q} {T : Finset V} {v : V} :
    v ∈ (G.uncolor T).theta ↔ v ∈ G.theta ∨ v ∈ T := by
  classical rw [PartialMultiColoring.uncolor]; simp

theorem uncolor_theta {V : Type*} [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (T : Finset V) :
    (G.uncolor T).theta = G.theta ∪ T := by
  ext v; simp

@[simp, grind =] theorem uncolor_empty {V : Type*} {q : ℕ}
    (G : PartialMultiColoring V q) : G.uncolor ∅ = G := by
  ext
  · simp
  · simp
  · simp

theorem underlyingGraph_le_uncolor {V : Type*} {q : ℕ}
    (G : PartialMultiColoring V q) (T : Finset V) :
    underlyingGraph G ≤ underlyingGraph (G.uncolor T) := by
  intro u v huv
  rw [underlyingGraph_adj] at huv ⊢
  rcases huv with h0 | ⟨j, hj⟩
  · rw [uncolor_uncolored, sup_adj]; exact Or.inl (Or.inl h0)
  · by_cases hT : u ∈ T ∨ v ∈ T
    · exact Or.inl (by simp [starGraph_adj, hj.ne, hT])
    · push Not at hT
      exact Or.inr ⟨j, by simpa [eraseStarGraph_adj, hT.1, hT.2] using hj⟩

theorem copyCount_le_uncolor {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) (T : Finset V) (ℓ : ℕ) :
    G.copyCount ℓ ≤ (G.uncolor T).copyCount ℓ :=
  copyCount_mono_of_underlyingGraph_le (underlyingGraph_le_uncolor G T) ℓ

/-! ### 2. GE-Surplus Hypergraphs (`monomatch.tex:1678-1693`) -/

/-- All nontrivial component pairs `(j, K)` with `K ∈ geComps (G.color j)` and `2 ≤ K.card`
(`monomatch.tex:1686-1688`). -/
noncomputable def nontrivialComps {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) : Finset (Fin q × Finset V) := by
  classical
  exact (Finset.univ : Finset (Fin q)).biUnion fun j ↦
    ((geComps (G.color j)).filter (2 ≤ ·.card)).image (j, ·)

theorem nontrivialComps_def {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) :
    nontrivialComps G = (Finset.univ : Finset (Fin q)).biUnion fun j ↦
      ((geComps (G.color j)).filter (2 ≤ ·.card)).image (j, ·) := by
  ext p
  classical
  simp only [nontrivialComps, mem_biUnion, mem_univ, true_and, mem_image, mem_filter]

@[simp, grind =] theorem mem_nontrivialComps {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} {p : Fin q × Finset V} :
    p ∈ nontrivialComps G ↔ p.2 ∈ geComps (G.color p.1) ∧ 2 ≤ p.2.card := by
  classical
  simp only [nontrivialComps, mem_biUnion, mem_univ, true_and, mem_image, mem_filter,
    Prod.ext_iff]
  exact ⟨fun ⟨_, _, ⟨hK, h2⟩, hj, hKeq⟩ ↦ by rw [← hj, ← hKeq]; exact ⟨hK, h2⟩,
    fun ⟨hK, h2⟩ ↦ ⟨p.1, p.2, ⟨hK, h2⟩, rfl, rfl⟩⟩

/-- The clique multi-hypergraph $\mathcal{K}(\mathcal{G})$ (`monomatch.tex:1688-1690`), indexed
by `Option (Fin q × Finset V)` so distinct colours sharing a clique vertex set remain distinct
hyperedges, with singleton fallback `none` when `nontrivialComps G = ∅` and `V` is nonempty. -/
noncomputable def cliqueHypergraph {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) : MultiHypergraph V (Option (Fin q × Finset V)) := by
  classical
  exact
    { verts := univ
      edges := if (nontrivialComps G).Nonempty then (nontrivialComps G).image some
        else if (univ : Finset V).Nonempty then {none} else ∅
      inc := fun e ↦ match e with
        | some p => if p ∈ nontrivialComps G then p.2 else ∅
        | none => if ¬ (nontrivialComps G).Nonempty then
            if hV : (univ : Finset V).Nonempty then {hV.choose} else ∅
          else ∅
      inc_subset_verts := fun _ _ ↦ subset_univ _
      inc_eq_empty_of_notMem := fun e he ↦ by
        cases e with
        | some p =>
          dsimp only at he ⊢
          by_cases hp : p ∈ nontrivialComps G
          · have hne : (nontrivialComps G).Nonempty := ⟨p, hp⟩
            exfalso
            exact he (by simp only [hne, ↓reduceIte, mem_image]; exact ⟨p, hp, rfl⟩)
          · simp only [hp, ↓reduceIte]
        | none =>
          dsimp only at he ⊢
          by_cases hne : (nontrivialComps G).Nonempty
          · simp [hne]
          · by_cases hV : (univ : Finset V).Nonempty
            · simp [hne, hV] at he
            · simp [hne, hV] }

@[simp, grind =] theorem cliqueHypergraph_verts {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) : (cliqueHypergraph G).verts = univ := by
  classical rw [cliqueHypergraph]

@[simp, grind =] theorem mem_cliqueHypergraph_edges_some {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} {p : Fin q × Finset V} :
    some p ∈ (cliqueHypergraph G).edges ↔ p ∈ nontrivialComps G := by
  classical
  rw [cliqueHypergraph]; dsimp only
  by_cases hne : (nontrivialComps G).Nonempty
  · simp [hne]
  · by_cases hV : (univ : Finset V).Nonempty
    · simp only [hne, ↓reduceIte, hV, mem_singleton, reduceCtorEq, false_iff]
      exact fun hp ↦ hne ⟨p, hp⟩
    · simp only [hne, ↓reduceIte, hV, notMem_empty, false_iff]
      exact fun hp ↦ hne ⟨p, hp⟩

@[simp, grind =] theorem mem_cliqueHypergraph_edges_none {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} :
    none ∈ (cliqueHypergraph G).edges ↔
      ¬ (nontrivialComps G).Nonempty ∧ (univ : Finset V).Nonempty := by
  classical
  rw [cliqueHypergraph]; dsimp only
  by_cases hne : (nontrivialComps G).Nonempty
  · simp [hne]
  · by_cases hV : (univ : Finset V).Nonempty <;> simp [hne, hV]

theorem cliqueHypergraph_inc_some_of_mem {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} {p : Fin q × Finset V} (hp : p ∈ nontrivialComps G) :
    (cliqueHypergraph G).inc (some p) = p.2 := by
  classical rw [cliqueHypergraph]; simp [hp]

theorem cliqueHypergraph_inc_some_of_notMem {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} {p : Fin q × Finset V} (hp : p ∉ nontrivialComps G) :
    (cliqueHypergraph G).inc (some p) = ∅ := by
  classical rw [cliqueHypergraph]; simp [hp]

theorem card_cliqueHypergraph_inc_none_le_one {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) : ((cliqueHypergraph G).inc none).card ≤ 1 := by
  classical
  rw [cliqueHypergraph]; dsimp only
  split_ifs <;> simp

theorem card_cliqueHypergraph_edges_ge_two_iff {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) :
    2 ≤ (cliqueHypergraph G).edges.card ↔ 2 ≤ (nontrivialComps G).card := by
  classical
  rw [cliqueHypergraph]; dsimp only
  split_ifs with hne hV
  · rw [card_image_of_injective _ (Option.some_injective _)]
  · rw [card_singleton]
    have h0 : (nontrivialComps G).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
    omega
  · rw [card_empty]
    have h0 : (nontrivialComps G).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
    omega

theorem cliqueHypergraph_edge_is_some_of_two_le {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (h2 : 2 ≤ (cliqueHypergraph G).edges.card)
    {e : Option (Fin q × Finset V)} (he : e ∈ (cliqueHypergraph G).edges) :
    ∃ j : Fin q, ∃ K : Finset V, e = some (j, K) ∧ K ∈ geComps (G.color j) ∧
      2 ≤ K.card ∧ (cliqueHypergraph G).inc e = K := by
  cases e with
  | none =>
    have hne := (mem_cliqueHypergraph_edges_none.mp he).1
    have hcard := (card_cliqueHypergraph_edges_ge_two_iff G).mp h2
    exact absurd (card_pos.mp (by omega)) hne
  | some p =>
    have hp := mem_cliqueHypergraph_edges_some.mp he
    have hp' := mem_nontrivialComps.mp hp
    exact ⟨p.1, p.2, rfl, hp'.1, hp'.2, cliqueHypergraph_inc_some_of_mem hp⟩

/-- The $A$-hypergraph $\mathcal{A}(\mathcal{G}) = (V, \{A_1, \dots, A_q\})$
(`monomatch.tex:1691`). -/
noncomputable def aHypergraph {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) : MultiHypergraph V (Fin q) where
  verts := univ
  edges := univ
  inc j := geA (G.color j)
  inc_subset_verts _ _ := subset_univ _
  inc_eq_empty_of_notMem j hj := False.elim (hj (mem_univ j))

theorem aHypergraph_def {V : Type*} [Fintype V] {q : ℕ} (G : PartialMultiColoring V q) :
    aHypergraph G = ⟨univ, univ, fun j ↦ geA (G.color j), fun _ _ ↦ subset_univ _,
      fun j hj ↦ False.elim (hj (mem_univ j))⟩ := by rw [aHypergraph]

@[simp, grind =] theorem aHypergraph_verts {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) : (aHypergraph G).verts = univ := by rw [aHypergraph_def]
@[simp, grind =] theorem aHypergraph_edges {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) : (aHypergraph G).edges = univ := by rw [aHypergraph_def]
@[simp, grind =] theorem aHypergraph_inc {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) :
    (aHypergraph G).inc j = geA (G.color j) := by rw [aHypergraph_def]

/-- The GE-surplus function $\sigma_{\mathcal{G}}(T) = \sigma_{\mathcal{K}(\mathcal{G}),
\mathcal{A}(\mathcal{G})}(T)$ (`monomatch.tex:1692`). -/
noncomputable def geSurplus {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) (T : Finset V) : ℤ :=
  hypergraphSurplus (cliqueHypergraph G) (aHypergraph G) T

theorem geSurplus_def {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) (T : Finset V) :
    geSurplus G T = hypergraphSurplus (cliqueHypergraph G) (aHypergraph G) T := by rw [geSurplus]

@[simp, grind =] theorem geSurplus_empty {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) : geSurplus G ∅ = 0 := by
  rw [geSurplus_def, hypergraphSurplus_empty]

theorem geSurplus_eq_sum {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (T : Finset V) :
    geSurplus G T =
      (∑ p ∈ nontrivialComps G, (((T ∩ p.2).card / 2 : ℕ) : ℤ)) +
        (∑ j : Fin q, ((T ∩ geA (G.color j)).card : ℤ)) - (T.card : ℤ) := by
  rw [geSurplus_def, hypergraphSurplus_apply, aHypergraph_edges]
  simp only [aHypergraph_inc]
  congr 2
  by_cases hne : (nontrivialComps G).Nonempty
  · have hedges : (cliqueHypergraph G).edges = (nontrivialComps G).image some := by
      classical
      ext e
      cases e with
      | none => simp [hne]
      | some p => simp [mem_image]
    rw [hedges, sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [cliqueHypergraph_inc_some_of_mem hp]
  · have hnt : nontrivialComps G = ∅ := not_nonempty_iff_eq_empty.mp hne
    rw [hnt, sum_empty]
    by_cases hV : (univ : Finset V).Nonempty
    · have hedges : (cliqueHypergraph G).edges = {none} := by
        classical
        ext e
        cases e with
        | none => simp [hne, hV]
        | some p => simp [hnt]
      rw [hedges, sum_singleton]
      have hcard : (T ∩ (cliqueHypergraph G).inc none).card ≤ 1 :=
        (card_le_card inter_subset_right).trans (card_cliqueHypergraph_inc_none_le_one G)
      have hdiv : (T ∩ (cliqueHypergraph G).inc none).card / 2 = 0 := by omega
      simp [hdiv]
    · have hedges : (cliqueHypergraph G).edges = ∅ := by
        classical
        ext e
        cases e with
        | none => simp [hne, hV]
        | some p => simp [hnt]
      rw [hedges, sum_empty]

/-! ### 3. Properness, Completeness, Acyclicity, and Lemma 3.4 (`monomatch.tex:1695-1800`) -/

/-- Properness of a partial multi-colouring (`monomatch.tex:1701-1705`). -/
def IsProper {V : Type*} [Fintype V] {q : ℕ} (G : PartialMultiColoring V q) : Prop :=
  (∀ v ∈ G.theta, ∀ w, v ≠ w → G.uncolored.Adj v w) ∧
  (G.uncolored ≠ ⊤ → ∀ v, (∀ w, v ≠ w → G.uncolored.Adj v w) → v ∈ G.theta) ∧
  (G.uncolored = ⊤ → Fintype.card V - 1 ≤ G.theta.card) ∧
  G.uncolored.IsVertexCover (G.theta : Set V) ∧
  ∀ j : Fin q, ∀ u v : V, ¬ (G.uncolored.Adj u v ∧ (G.color j).Adj u v)

theorem isProper_def {V : Type*} [Fintype V] {q : ℕ} (G : PartialMultiColoring V q) :
    IsProper G = ((∀ v ∈ G.theta, ∀ w, v ≠ w → G.uncolored.Adj v w) ∧
      (G.uncolored ≠ ⊤ → ∀ v, (∀ w, v ≠ w → G.uncolored.Adj v w) → v ∈ G.theta) ∧
      (G.uncolored = ⊤ → Fintype.card V - 1 ≤ G.theta.card) ∧
      G.uncolored.IsVertexCover (G.theta : Set V) ∧
      ∀ j : Fin q, ∀ u v : V, ¬ (G.uncolored.Adj u v ∧ (G.color j).Adj u v)) := by
  rw [IsProper]

theorem IsProper.uncolored_eq_starGraph {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) :
    G.uncolored = starGraph G.theta := by
  ext u v
  rw [starGraph_adj]
  refine ⟨fun hadj ↦ ⟨hadj.ne, hprop.2.2.2.1 hadj⟩, fun ⟨hne, h⟩ ↦ ?_⟩
  rcases h with hu | hv
  · exact hprop.1 u hu v hne
  · exact (hprop.1 v hv u hne.symm).symm

theorem isProper_iff_uncolored_eq_starGraph {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} :
    IsProper G ↔ G.uncolored = starGraph G.theta ∧
      ∀ j : Fin q, ∀ u v : V, ¬ (G.uncolored.Adj u v ∧ (G.color j).Adj u v) := by
  refine ⟨fun h ↦ ⟨h.uncolored_eq_starGraph, h.2.2.2.2⟩, fun ⟨heq, hdisj⟩ ↦ ?_⟩
  refine ⟨fun v hv w hne ↦ heq ▸ starGraph_adj.mpr ⟨hne, Or.inl hv⟩, fun hntop v hall ↦ ?_,
    fun htop ↦ starGraph_eq_top_iff.mp (heq ▸ htop), heq ▸ starGraph_isVertexCover G.theta, hdisj⟩
  classical
  have hlt : G.theta.card < Fintype.card V - 1 := by
    by_contra hle; exact hntop (heq.trans (starGraph_eq_top_iff.mpr (by omega)))
  have h2 : 2 ≤ (univ \ G.theta).card := by
    have := card_sdiff_add_card_eq_card (subset_univ G.theta)
    rw [card_univ] at this; omega
  by_contra hv
  have h1 : 1 ≤ ((univ \ G.theta).erase v).card := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ v, hv⟩)]; omega
  obtain ⟨w, hw⟩ := card_pos.mp h1
  obtain ⟨hwv, hws⟩ := mem_erase.mp hw
  have hadj := heq ▸ hall w hwv.symm
  exact (starGraph_adj.mp hadj).2.elim hv (mem_sdiff.mp hws).2

theorem IsProper.adj_color_notMem_theta {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) {j : Fin q} {u v : V}
    (hadj : (G.color j).Adj u v) : u ∉ G.theta ∧ v ∉ G.theta := by
  refine ⟨fun hu ↦ hprop.2.2.2.2 j u v ⟨hprop.1 u hu v hadj.ne, hadj⟩,
    fun hv ↦ hprop.2.2.2.2 j v u ⟨hprop.1 v hv u hadj.ne.symm, hadj.symm⟩⟩

theorem isProper_ofColoring {V : Type*} [Fintype V] {q : ℕ} (c : Fin q → SimpleGraph V) :
    IsProper (ofColoring c) :=
  isProper_iff_uncolored_eq_starGraph.mpr ⟨by simp, fun _ _ _ ⟨h, _⟩ ↦ h⟩

theorem IsProper.uncolor {V : Type*} [Fintype V] {q : ℕ} {G : PartialMultiColoring V q}
    (hprop : IsProper G) (T : Finset V) : IsProper (G.uncolor T) := by
  classical
  rw [isProper_iff_uncolored_eq_starGraph]
  refine ⟨?_, fun j u v ⟨h0, hj⟩ ↦ ?_⟩
  · rw [uncolor_uncolored, hprop.uncolored_eq_starGraph, ← starGraph_union, uncolor_theta]
  · rw [uncolor_uncolored, sup_adj, starGraph_adj] at h0
    rw [uncolor_color, eraseStarGraph_adj] at hj
    rcases h0 with h0 | ⟨_, hT⟩
    · exact hprop.2.2.2.2 j u v ⟨h0, hj.1⟩
    · exact hT.elim hj.2.1 hj.2.2

/-- $AD$-completeness of all colours of `G` (`monomatch.tex:1698`). -/
def IsADCompleteMC {V : Type*} [Fintype V] {q : ℕ} (G : PartialMultiColoring V q) : Prop :=
  ∀ j : Fin q, IsADComplete (G.color j)

theorem isADCompleteMC_def {V : Type*} [Fintype V] {q : ℕ} (G : PartialMultiColoring V q) :
    IsADCompleteMC G = ∀ j : Fin q, IsADComplete (G.color j) := by rw [IsADCompleteMC]

@[simp, grind =] theorem isADCompleteMC_iff {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} :
    IsADCompleteMC G ↔ ∀ j : Fin q, IsADComplete (G.color j) := by rw [IsADCompleteMC]

/-- $D$-completeness of all colours of `G` (`monomatch.tex:1699`). -/
def IsDCompleteMC {V : Type*} [Fintype V] {q : ℕ} (G : PartialMultiColoring V q) : Prop :=
  ∀ j : Fin q, IsDComplete (G.color j)

theorem isDCompleteMC_def {V : Type*} [Fintype V] {q : ℕ} (G : PartialMultiColoring V q) :
    IsDCompleteMC G = ∀ j : Fin q, IsDComplete (G.color j) := by rw [IsDCompleteMC]

@[simp, grind =] theorem isDCompleteMC_iff {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} :
    IsDCompleteMC G ↔ ∀ j : Fin q, IsDComplete (G.color j) := by rw [IsDCompleteMC]

/-- $\Theta$-completeness: each $G_j$ is $AD$-complete on $V \setminus \Theta(\mathcal{G})$
(`monomatch.tex:1706`). -/
def IsThetaComplete {V : Type*} [Fintype V] {q : ℕ} (G : PartialMultiColoring V q) : Prop := by
  classical exact ∀ j : Fin q, IsADCompleteOn (G.color j) (univ \ G.theta)

theorem isThetaComplete_def {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) :
    IsThetaComplete G ↔ ∀ j : Fin q, IsADCompleteOn (G.color j) (univ \ G.theta) := by
  classical rw [IsThetaComplete]; congr!

theorem isThetaComplete_iff_induce {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} :
    IsThetaComplete G ↔ ∀ j : Fin q, IsADComplete ((G.color j).induce ((G.theta : Set V)ᶜ)) := by
  rw [isThetaComplete_def]
  refine forall_congr' fun j ↦ (isADCompleteOn_iff_induce).trans ?_
  let e : (G.color j).induce ((univ \ G.theta : Finset V) : Set V) ≃g
      (G.color j).induce ((G.theta : Set V)ᶜ) :=
    { toFun := fun x ↦ ⟨x.1, (mem_sdiff.mp x.2).2⟩
      invFun := fun y ↦ ⟨y.1, mem_sdiff.mpr ⟨mem_univ y.1, y.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact iso_isADComplete e

/-- $D$-acyclicity: all colours are $D$-complete and `cliqueHypergraph G` is a hyperforest
(`monomatch.tex:1700`). -/
def IsDAcyclic {V : Type*} [Fintype V] {q : ℕ} (G : PartialMultiColoring V q) : Prop :=
  IsDCompleteMC G ∧ IsHyperforest (cliqueHypergraph G)

theorem isDAcyclic_def {V : Type*} [Fintype V] {q : ℕ} (G : PartialMultiColoring V q) :
    IsDAcyclic G = (IsDCompleteMC G ∧ IsHyperforest (cliqueHypergraph G)) := by rw [IsDAcyclic]

@[simp, grind =] theorem isDAcyclic_iff {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} :
    IsDAcyclic G ↔ IsDCompleteMC G ∧ IsHyperforest (cliqueHypergraph G) := by rw [IsDAcyclic]

theorem IsDAcyclic.isThetaComplete {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G) :
    IsThetaComplete G := by
  classical
  rw [isThetaComplete_def]
  intro j
  set H := G.color j
  set S : Finset V := univ \ G.theta
  have hiso : ∀ ⦃u v : V⦄, H.Adj u v → u ∈ S ∧ v ∈ S := fun u v huv ↦
    let ⟨hu, hv⟩ := hprop.adj_color_notMem_theta huv
    ⟨mem_sdiff.mpr ⟨mem_univ u, hu⟩, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩
  obtain ⟨hHad, hHa⟩ := (isDComplete_def H).mp ((isDCompleteMC_iff.mp hacyc.1) j)
  have hAD := isADComplete_iff.mp hHad
  rw [isADCompleteOn_def, isCADCompleteOn_iff_cliques]
  have hC : gallaiEdmondsC H S = ∅ := by rw [← geC_eq_of_adj_mem hiso, hAD.1]
  have hA : H.gallaiEdmondsA S = ∅ := by rw [← geA_eq_of_adj_mem hiso, hHa]
  refine ⟨⟨by simp [hC], fun a ha ↦ by simp [hA] at ha, fun K hK ↦ ?_⟩, hC⟩
  have hK' : K ∈ geComps H := by rw [geComps_eq_of_adj_mem hiso]; exact mem_union_left _ hK
  exact (hAD.2.2.1 K hK').1

/-- **Lemma 3.4 (`\label{lem:acyclic:stable}`, `monomatch.tex:1763-1800`)**: for a $D$-acyclic
partial multi-colouring, $\varnothing$ is $\sigma_{\mathcal{G}}$-maximal. -/
theorem lem_acyclic_stable {V : Type*} [Fintype V] {q : ℕ} {G : PartialMultiColoring V q}
    (h : IsDAcyclic G) :
    IsSurplusMaximal (cliqueHypergraph G) (aHypergraph G) ∅ :=
  isSurplusMaximal_empty_of_isHyperforest (isDAcyclic_iff.mp h).2
    fun j _ ↦ ((isDComplete_def _).mp ((isDCompleteMC_iff.mp (isDAcyclic_iff.mp h).1) j)).2

/-- Consequence of Lemma 3.4: for a $D$-acyclic partial multi-colouring, $\varnothing$ is the
unique $\sigma_{\mathcal{G}}$-maximal subset. -/
theorem eq_empty_of_isSurplusMaximal_geSurplus {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (h : IsDAcyclic G) {T : Finset V}
    (hT : IsSurplusMaximal (cliqueHypergraph G) (aHypergraph G) T) : T = ∅ :=
  eq_empty_of_isSurplusMaximal_empty (lem_acyclic_stable h) hT

/-! ### 4. Algorithm 6 (`alg:decycle`) and Lemma 3.5 (`lem:decycle`, `monomatch.tex:1711-1903`) -/

/-- A chosen $\sigma_{\mathcal{G}}$-maximal subset $T \subseteq V$ used in Algorithm 6
(`alg:decycle`, `monomatch.tex:1716`). -/
noncomputable def decycleSet {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) : Finset V :=
  (exists_isSurplusMaximal (cliqueHypergraph G) (aHypergraph G)).choose

theorem decycleSet_def {V : Type*} [Fintype V] {q : ℕ} (G : PartialMultiColoring V q) :
    decycleSet G = (exists_isSurplusMaximal (cliqueHypergraph G) (aHypergraph G)).choose := by
  rw [decycleSet]

theorem decycleSet_isSurplusMaximal {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) :
    IsSurplusMaximal (cliqueHypergraph G) (aHypergraph G) (decycleSet G) :=
  (exists_isSurplusMaximal (cliqueHypergraph G) (aHypergraph G)).choose_spec

/-- **Algorithm 6 (`\label{alg:decycle}`, `monomatch.tex:1711-1720`)**: returns
$(\mathrm{uncolour}(\mathcal{G}; T), T)$ where $T = \mathrm{decycleSet}\,\mathcal{G}$. -/
noncomputable def decycle {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) : PartialMultiColoring V q × Finset V :=
  (G.uncolor (decycleSet G), decycleSet G)

theorem decycle_def {V : Type*} [Fintype V] {q : ℕ} (G : PartialMultiColoring V q) :
    decycle G = (G.uncolor (decycleSet G), decycleSet G) := by rw [decycle]

@[simp, grind =] theorem decycle_fst {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) : (decycle G).1 = G.uncolor (decycleSet G) := by
  rw [decycle_def]

@[simp, grind =] theorem decycle_snd {V : Type*} [Fintype V] {q : ℕ}
    (G : PartialMultiColoring V q) : (decycle G).2 = decycleSet G := by
  rw [decycle_def]

theorem disjoint_theta_of_isSurplusMaximal {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) {T : Finset V}
    (hmax : IsSurplusMaximal (cliqueHypergraph G) (aHypergraph G) T) : Disjoint G.theta T := by
  classical
  rw [Finset.disjoint_left]
  intro v hvTheta hvT
  set S : Finset V := univ \ G.theta
  have hiso (j : Fin q) : ∀ ⦃x y : V⦄, (G.color j).Adj x y → x ∈ S ∧ y ∈ S := fun x y hxy ↦
    let ⟨hx, hy⟩ := hprop.adj_color_notMem_theta hxy
    ⟨mem_sdiff.mpr ⟨mem_univ x, hx⟩, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩
  have hvA : ∀ j : Fin q, v ∉ geA (G.color j) := fun j hvA ↦ by
    rw [geA_eq_of_adj_mem (hiso j)] at hvA
    exact (mem_sdiff.mp ((G.color j).gallaiEdmondsA_subset S hvA)).2 hvTheta
  have hvK : ∀ p ∈ nontrivialComps G, v ∉ p.2 := fun p hp hvK ↦ by
    obtain ⟨hK, h2⟩ := mem_nontrivialComps.mp hp
    have hK' : p.2 ∈ (geComps (G.color p.1)).filter (2 ≤ ·.card) := mem_filter.mpr ⟨hK, h2⟩
    rw [filter_card_ge_two_geComps_eq_of_adj_mem (hiso p.1), mem_filter] at hK'
    have hsub := (((G.color p.1).gallaiEdmondsComps_props S).1 p.2 hK'.1).2.1.trans
      ((G.color p.1).gallaiEdmondsD_subset S)
    exact (mem_sdiff.mp (hsub hvK)).2 hvTheta
  have hsum_eq : geSurplus G (T.erase v) = geSurplus G T + 1 := by
    rw [geSurplus_eq_sum, geSurplus_eq_sum]
    have h1 : ∀ p ∈ nontrivialComps G, (T.erase v ∩ p.2).card = (T ∩ p.2).card := fun p hp ↦ by
      congr 1; ext x; simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨⟨_, hxT⟩, hxp⟩ ↦ ⟨hxT, hxp⟩,
        fun ⟨hxT, hxp⟩ ↦ ⟨⟨fun hxv ↦ hvK p hp (hxv ▸ hxp), hxT⟩, hxp⟩⟩
    have h2 : ∀ j : Fin q, (T.erase v ∩ geA (G.color j)).card = (T ∩ geA (G.color j)).card :=
      fun j ↦ by
        congr 1; ext x; simp only [mem_inter, mem_erase]
        exact ⟨fun ⟨⟨_, hxT⟩, hxA⟩ ↦ ⟨hxT, hxA⟩,
          fun ⟨hxT, hxA⟩ ↦ ⟨⟨fun hxv ↦ hvA j (hxv ▸ hxA), hxT⟩, hxA⟩⟩
    have hs1 : ∑ p ∈ nontrivialComps G, (((T.erase v ∩ p.2).card / 2 : ℕ) : ℤ) =
        ∑ p ∈ nontrivialComps G, (((T ∩ p.2).card / 2 : ℕ) : ℤ) :=
      sum_congr rfl fun p hp ↦ by rw [h1 p hp]
    have hs2 : ∑ j : Fin q, ((T.erase v ∩ geA (G.color j)).card : ℤ) =
        ∑ j : Fin q, ((T ∩ geA (G.color j)).card : ℤ) :=
      sum_congr rfl fun j _ ↦ by rw [h2 j]
    rw [hs1, hs2]
    have := card_erase_add_one hvT
    omega
  have hle : geSurplus G (T.erase v) ≤ geSurplus G T := by
    rw [geSurplus_def, geSurplus_def]; exact hmax.le (T.erase v)
  omega

theorem maxMatchingSize_uncolor_color_eq_of_isSurplusMaximal {V : Type*} [Fintype V]
    [DecidableEq V] {q : ℕ} {G : PartialMultiColoring V q} (hprop : IsProper G)
    (htheta : IsThetaComplete G) {T : Finset V}
    (hmax : IsSurplusMaximal (cliqueHypergraph G) (aHypergraph G) T) (j : Fin q) :
    IsDComplete ((G.uncolor T).color j) ∧
      ((G.uncolor T).color j).maxMatchingSize + (T ∩ geA (G.color j)).card +
        ∑ K ∈ (geComps (G.color j)).filter (2 ≤ ·.card), (T ∩ K).card / 2 =
        (G.color j).maxMatchingSize ∧
      ∀ K' ∈ geComps ((G.uncolor T).color j), 2 ≤ K'.card →
        ∃ K ∈ geComps (G.color j), 2 ≤ K.card ∧ K' = K \ T := by
  set H := G.color j
  set H' := (G.uncolor T).color j
  set S : Finset V := univ \ G.theta
  have hiso : ∀ ⦃u v : V⦄, H.Adj u v → u ∈ S ∧ v ∈ S := fun u v huv ↦
    let ⟨hu, hv⟩ := hprop.adj_color_notMem_theta huv
    ⟨mem_sdiff.mpr ⟨mem_univ u, hu⟩, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩
  have hdisj : Disjoint G.theta T := disjoint_theta_of_isSurplusMaximal hprop hmax
  have hT_sub_S : T ⊆ S := fun v hvT ↦
    mem_sdiff.mpr ⟨mem_univ v, Finset.disjoint_right.mp hdisj hvT⟩
  have hA_sub_T : geA H ⊆ T := (lem_sigma_maximal hmax).1 j (mem_univ j)
  have hA_eq_S : geA H = H.gallaiEdmondsA S := geA_eq_of_adj_mem hiso
  have hHS_AD : IsADComplete (H.induce (S : Set V)) := by
    rw [← isADCompleteOn_iff_induce]
    exact (isThetaComplete_def G).mp htheta j
  set HS := H.induce (S : Set V)
  let embS : ↥(S : Set V) ↪ V := Function.Embedding.subtype _
  have hA_map : (geA HS).map embS = geA H := (map_geA_induce H S).trans hA_eq_S.symm
  have hA_card : (geA HS).card = (geA H).card := by rw [← card_map embS, hA_map]
  have hComps_map : (geComps HS).image (Finset.map embS) = H.gallaiEdmondsComps S :=
    image_map_geComps_induce H S
  have hHS_max : HS.maxMatchingSize = H.maxMatchingSize :=
    (maxMatchingSize_eq_induce_of_adj_mem hiso).symm
  obtain ⟨hHstar_D, hHstar_comps, hHstar_max⟩ := isADComplete_sdiff_geA hHS_AD
  set S_A : Finset ↥(S : Set V) := univ \ geA HS
  set Hstar := HS.induce (S_A : Set ↥(S : Set V))
  let embA : ↥(S_A : Set ↥(S : Set V)) ↪ ↥(S : Set V) := Function.Embedding.subtype _
  let φ : Finset ↥(S_A : Set ↥(S : Set V)) → Finset V := fun K'' ↦ (K''.map embA).map embS
  have hφ_inj : Function.Injective φ :=
    (Finset.map_injective embS).comp (Finset.map_injective embA)
  have hφ_img : (geComps Hstar).image φ = H.gallaiEdmondsComps S := by
    rw [show φ = (Finset.map embS) ∘ (Finset.map embA) from rfl, ← image_image,
      hHstar_comps, hComps_map]
  let T_D : Finset ↥(S_A : Set ↥(S : Set V)) := univ.filter fun x ↦ x.1.1 ∈ T
  have hT_D_inter (K'' : Finset ↥(S_A : Set ↥(S : Set V))) :
      (T_D ∩ K'').card = (T ∩ φ K'').card := by
    refine card_bij (fun x _ ↦ x.1.1) (fun x hx ↦ ?_) (fun a _ b _ h ↦ ?_) fun y hy ↦ ?_
    · obtain ⟨hxT, hxK⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp hxT).2,
        mem_map.mpr ⟨x.1, mem_map.mpr ⟨x, hxK, rfl⟩, rfl⟩⟩
    · exact Subtype.ext (Subtype.ext h)
    · obtain ⟨hyT, hyφ⟩ := mem_inter.mp hy
      obtain ⟨y₁, hy₁, hy₁eq⟩ := mem_map.mp hyφ
      obtain ⟨x, hxK, hx₁⟩ := mem_map.mp hy₁
      have hxy : x.1.1 = y := (congrArg Subtype.val hx₁).trans hy₁eq
      exact ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxy ▸ hyT⟩, hxK⟩, hxy⟩
  have hT_D_sub (K'' : Finset ↥(S_A : Set ↥(S : Set V))) : K'' ⊆ T_D ↔ φ K'' ⊆ T := by
    constructor
    · intro hsub y hy
      obtain ⟨y₁, hy₁, rfl⟩ := mem_map.mp hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy₁
      exact (mem_filter.mp (hsub hx)).2
    · intro hsub x hx
      refine mem_filter.mpr ⟨mem_univ _, hsub (mem_map.mpr ⟨x.1, mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)⟩
  have hT_D_prop : ∀ K'' ∈ geComps Hstar, K'' ⊆ T_D ∨ Even (T_D ∩ K'').card := by
    intro K'' hK''
    have hKS : φ K'' ∈ H.gallaiEdmondsComps S := hφ_img ▸ mem_image_of_mem φ hK''
    have hK : φ K'' ∈ geComps H := by rw [geComps_eq_of_adj_mem hiso]; exact mem_union_left _ hKS
    rw [hT_D_sub, hT_D_inter]
    by_cases h2 : 2 ≤ (φ K'').card
    · have hp : (j, φ K'') ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hK, h2⟩
      simpa [cliqueHypergraph_inc_some_of_mem hp] using
        (lem_sigma_maximal hmax).2.1 (some (j, φ K'')) (mem_cliqueHypergraph_edges_some.mpr hp)
    · have hne := ((H.gallaiEdmondsComps_props S).1 (φ K'') hKS).1
      obtain ⟨u, hu⟩ := card_eq_one.mp (by have := card_pos.mpr hne; omega : (φ K'').card = 1)
      by_cases huT : u ∈ T
      · exact Or.inl (by simp [hu, huT])
      · exact Or.inr (by simp [hu, huT])
  obtain ⟨hHcirc_D, _, _, _, hHcirc_comps, hHcirc_max⟩ :=
    lem_dComplete_induce_sdiff hHstar_D hT_D_prop
  set Hcirc := Hstar.induce ((T_D : Set _)ᶜ)
  have hiso' : ∀ ⦃u v : V⦄, H'.Adj u v → u ∈ univ \ (G.theta ∪ T) ∧ v ∈ univ \ (G.theta ∪ T) := by
    intro u v huv
    change ((G.uncolor T).color j).Adj u v at huv
    rw [uncolor_color, eraseStarGraph_adj] at huv
    obtain ⟨huθ, hvθ⟩ := hprop.adj_color_notMem_theta huv.1
    exact ⟨mem_sdiff.mpr ⟨mem_univ u, by simp [huθ, huv.2.1]⟩,
      mem_sdiff.mpr ⟨mem_univ v, by simp [hvθ, huv.2.2]⟩⟩
  have hnotA : ∀ ⦃u : V⦄, u ∈ univ \ (G.theta ∪ T) →
      ∃ (huS : u ∈ S), ⟨u, huS⟩ ∈ S_A := fun u hu ↦ by
    obtain ⟨huθ, huT⟩ := not_or.mp (mem_union.not.mp (mem_sdiff.mp hu).2)
    have huS : u ∈ S := mem_sdiff.mpr ⟨mem_univ u, huθ⟩
    refine ⟨huS, mem_sdiff.mpr ⟨mem_univ _, fun hmem ↦ huT (hA_sub_T ?_)⟩⟩
    exact hA_map ▸ mem_map.mpr ⟨⟨u, huS⟩, hmem, rfl⟩
  let e : Hcirc ≃g H'.induce ((univ \ (G.theta ∪ T) : Finset V) : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1.1, mem_sdiff.mpr ⟨mem_univ _, mem_union.not.mpr
        (not_or.mpr ⟨(mem_sdiff.mp x.1.1.2).2,
          fun hT ↦ x.2 (mem_filter.mpr ⟨mem_univ _, hT⟩)⟩)⟩⟩
      invFun := fun y ↦ ⟨⟨⟨y.1, (hnotA y.2).1⟩, (hnotA y.2).2⟩,
        fun hTD ↦ (not_or.mp (mem_union.not.mp (mem_sdiff.mp y.2).2)).2
          (mem_filter.mp hTD).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := @fun x y ↦ by
        have hxT : x.1.1.1 ∉ T := fun hT ↦ x.2 (mem_filter.mpr ⟨mem_univ _, hT⟩)
        have hyT : y.1.1.1 ∉ T := fun hT ↦ y.2 (mem_filter.mpr ⟨mem_univ _, hT⟩)
        dsimp only [H', Hcirc, Hstar, HS, H]
        simp [uncolor_color, eraseStarGraph_adj, hxT, hyT] }
  have hH'ind_D : IsDComplete (H'.induce ((univ \ (G.theta ∪ T) : Finset V) : Set V)) :=
    (iso_isDComplete e).mp hHcirc_D
  have hH'_D : IsDComplete H' := isDComplete_of_induce_of_adj_mem hiso' hH'ind_D
  have hH'_max : H'.maxMatchingSize = Hcirc.maxMatchingSize :=
    (maxMatchingSize_eq_induce_of_adj_mem hiso').trans (maxMatchingSize_eq_of_iso e).symm
  have hsum_comps : ∑ K'' ∈ geComps Hstar, (T_D ∩ K'').card / 2 =
      ∑ K ∈ (geComps H).filter (2 ≤ ·.card), (T ∩ K).card / 2 := by
    have h1 : ∑ K'' ∈ geComps Hstar, (T_D ∩ K'').card / 2 =
        ∑ K ∈ H.gallaiEdmondsComps S, (T ∩ K).card / 2 := by
      rw [← hφ_img, sum_image fun a _ b _ h ↦ hφ_inj h]
      exact sum_congr rfl fun K'' _ ↦ by rw [hT_D_inter]
    have h2 : ∑ K ∈ geComps H, (T ∩ K).card / 2 =
        ∑ K ∈ H.gallaiEdmondsComps S, (T ∩ K).card / 2 := by
      rw [geComps_eq_of_adj_mem hiso, sum_union]
      · have hz : ∑ K ∈ (univ \ S).image (fun v ↦ ({v} : Finset V)), (T ∩ K).card / 2 = 0 := by
          rw [sum_image fun _ _ _ _ h ↦ singleton_injective h]
          exact sum_eq_zero fun v hv ↦ by
            have hvT : v ∉ T := fun h ↦ (mem_sdiff.mp hv).2 (hT_sub_S h)
            simp [hvT]
        rw [hz, add_zero]
      · refine Finset.disjoint_left.mpr fun K hK1 hK2 ↦ ?_
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hK2
        have hsub := ((H.gallaiEdmondsComps_props S).1 {v} hK1).2.1.trans
          (H.gallaiEdmondsD_subset S)
        exact (mem_sdiff.mp hv).2 (hsub (mem_singleton_self v))
    have h3 : ∑ K ∈ geComps H, (T ∩ K).card / 2 =
        ∑ K ∈ (geComps H).filter (2 ≤ ·.card), (T ∩ K).card / 2 := by
      rw [← sum_filter_add_sum_filter_not (geComps H) (2 ≤ ·.card)]
      have hz : ∑ K ∈ (geComps H).filter (fun K ↦ ¬ 2 ≤ K.card), (T ∩ K).card / 2 = 0 :=
        sum_eq_zero fun K hK ↦ by
          have hlt := (mem_filter.mp hK).2
          have := card_le_card (inter_subset_right (s₁ := T) (s₂ := K))
          omega
      omega
    exact h1.trans (h2.symm.trans h3)
  have hA_inter : (T ∩ geA H).card = (geA H).card := by rw [inter_eq_right.mpr hA_sub_T]
  refine ⟨hH'_D, by omega, fun K' hK' hK'2 ↦ ?_⟩
  have hK'filt : K' ∈ (geComps H').filter (2 ≤ ·.card) := mem_filter.mpr ⟨hK', hK'2⟩
  rw [filter_card_ge_two_geComps_eq_of_adj_mem hiso', mem_filter, ← image_map_geComps_induce]
    at hK'filt
  obtain ⟨K_ind, hK_ind, rfl⟩ := mem_image.mp hK'filt.1
  rw [geComps_iso_of_isDComplete hHcirc_D e, mem_image] at hK_ind
  obtain ⟨K_circ, hK_circ, rfl⟩ := hK_ind
  have hK_circ_img := hHcirc_comps ▸ mem_image_of_mem (Finset.map (Function.Embedding.subtype _))
    hK_circ
  obtain ⟨K'', hK'', hK''_eq⟩ := mem_image.mp hK_circ_img
  have hKS : φ K'' ∈ H.gallaiEdmondsComps S := hφ_img ▸ mem_image_of_mem φ (mem_filter.mp hK'').1
  have hK : φ K'' ∈ geComps H := by rw [geComps_eq_of_adj_mem hiso]; exact mem_union_left _ hKS
  have hKeq : ((K_circ.map e.toEquiv.toEmbedding).map (Function.Embedding.subtype _)) =
      φ K'' \ T := by
    ext v
    simp only [mem_map, mem_sdiff, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx' : x.1 ∈ K'' \ T_D := hK''_eq ▸ mem_map.mpr ⟨x, hx, rfl⟩
      obtain ⟨hxK'', hxTD⟩ := mem_sdiff.mp hx'
      exact ⟨mem_map.mpr ⟨x.1.1, mem_map.mpr ⟨x.1, hxK'', rfl⟩, rfl⟩,
        fun hvT ↦ hxTD (mem_filter.mpr ⟨mem_univ _, hvT⟩)⟩
    · rintro ⟨hvφ, hvT⟩
      obtain ⟨y₁, hy₁, rfl⟩ := mem_map.mp hvφ
      obtain ⟨x, hxK'', rfl⟩ := mem_map.mp hy₁
      have hxTD : x ∉ T_D := fun h ↦ hvT (mem_filter.mp h).2
      have hx_mem : x ∈ K_circ.map (Function.Embedding.subtype _) :=
        hK''_eq.symm ▸ mem_sdiff.mpr ⟨hxK'', hxTD⟩
      obtain ⟨x', hx', hx'eq⟩ := mem_map.mp hx_mem
      refine ⟨e x', ⟨x', hx', rfl⟩, ?_⟩
      have hval : x'.1 = x := hx'eq
      exact congrArg (fun a : ↥(S_A : Set ↥(S : Set V)) ↦ a.1.1) hval
  refine ⟨φ K'', hK, ?_, hKeq⟩
  have hle : ((K_circ.map e.toEquiv.toEmbedding).map
      (Function.Embedding.subtype _)).card ≤ (φ K'').card := by
    rw [hKeq]; exact card_le_card sdiff_subset
  omega

/-- **Lemma 3.5 (`\label{lem:decycle}`, `monomatch.tex:1813-1902`)**: properties of
$\mathrm{Decycle}(\mathcal{G})$ on a proper $\Theta$-complete partial multi-colouring. -/
theorem lem_decycle {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (htheta : IsThetaComplete G) :
    let G' := (decycle G).1
    let T := (decycle G).2
    (∀ ℓ : ℕ, G.copyCount ℓ ≤ G'.copyCount ℓ) ∧
      (∀ j : Fin q, (G'.color j).maxMatchingSize ≤ (G.color j).maxMatchingSize) ∧
      matchingNumSum G' + T.card ≤ matchingNumSum G ∧
      Disjoint G.theta T ∧
      G'.theta = G.theta ∪ T ∧
      IsProper G' ∧ IsDAcyclic G' := by
  intro G' T
  have hmax : IsSurplusMaximal (cliqueHypergraph G) (aHypergraph G) T :=
    decycleSet_isSurplusMaximal G
  have hG'eq : G' = G.uncolor T := by simp [G', T]
  have hdisj : Disjoint G.theta T := disjoint_theta_of_isSurplusMaximal hprop hmax
  have hper : ∀ j : Fin q, IsDComplete (G'.color j) ∧
      (G'.color j).maxMatchingSize + (T ∩ geA (G.color j)).card +
        ∑ K ∈ (geComps (G.color j)).filter (2 ≤ ·.card), (T ∩ K).card / 2 =
        (G.color j).maxMatchingSize ∧
      ∀ K' ∈ geComps (G'.color j), 2 ≤ K'.card →
        ∃ K ∈ geComps (G.color j), 2 ≤ K.card ∧ K' = K \ T := fun j ↦
    hG'eq ▸ maxMatchingSize_uncolor_color_eq_of_isSurplusMaximal hprop htheta hmax j
  have hsum_eq : matchingNumSum G' + (∑ j : Fin q, (T ∩ geA (G.color j)).card) +
      (∑ p ∈ nontrivialComps G, (T ∩ p.2).card / 2) = matchingNumSum G := by
    rw [matchingNumSum_def, matchingNumSum_def]
    have hnt_sum : ∑ p ∈ nontrivialComps G, (T ∩ p.2).card / 2 =
        ∑ j : Fin q, ∑ K ∈ (geComps (G.color j)).filter (2 ≤ ·.card), (T ∩ K).card / 2 := by
      rw [nontrivialComps_def, sum_biUnion]
      · refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_image (fun a _ b _ h ↦ (Prod.ext_iff.mp h).2)]
      · intro j₁ _ j₂ _ hjne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := mem_image.mp hp1
        obtain ⟨_, _, h⟩ := mem_image.mp hp2
        exact hjne (Prod.ext_iff.mp h).1.symm
    have htot := sum_congr rfl fun j (_ : j ∈ univ) ↦ (hper j).2.1
    simp only [sum_add_distrib] at htot
    omega
  have hT_le : T.card ≤ (∑ j : Fin q, (T ∩ geA (G.color j)).card) +
      (∑ p ∈ nontrivialComps G, (T ∩ p.2).card / 2) := by
    have hsig : (0 : ℤ) ≤ geSurplus G T := by simpa [geSurplus_def] using hmax.nonneg
    rw [geSurplus_eq_sum] at hsig
    have hZ : (T.card : ℤ) ≤ (∑ j : Fin q, ((T ∩ geA (G.color j)).card : ℤ)) +
        ∑ p ∈ nontrivialComps G, (((T ∩ p.2).card / 2 : ℕ) : ℤ) := by linarith
    exact_mod_cast hZ
  have hacyc : IsDAcyclic G' := by
    refine isDAcyclic_iff.mpr ⟨isDCompleteMC_iff.mpr fun j ↦ (hper j).1, ?_⟩
    rcases lt_or_ge (cliqueHypergraph G').edges.card 2 with hlt | hge2
    · exact isHyperforest_of_card_edges_le_one (by omega)
    · have hhf : IsHyperforest (restrictVerts (cliqueHypergraph G) (univ \ T)) :=
        (lem_sigma_maximal hmax).2.2
      have hex : ∀ e ∈ (cliqueHypergraph G').edges, ∃ p : Fin q × Finset V,
          e = some p ∧ ∃ K ∈ geComps (G.color p.1), 2 ≤ K.card ∧ p.2 = K \ T := by
        intro e he
        obtain ⟨j, K', rfl, hK', h2, _⟩ := cliqueHypergraph_edge_is_some_of_two_le hge2 he
        obtain ⟨K, hK, hK2, hKeq⟩ := (hper j).2.2 K' hK' h2
        exact ⟨(j, K'), rfl, K, hK, hK2, hKeq⟩
      let pick : (cliqueHypergraph G').edges → (cliqueHypergraph G).edges := fun e ↦
        let p := (hex e.1 e.2).choose
        let K := (hex e.1 e.2).choose_spec.2.choose
        let hK := (hex e.1 e.2).choose_spec.2.choose_spec
        ⟨some (p.1, K), mem_cliqueHypergraph_edges_some.mpr
          (mem_nontrivialComps.mpr ⟨hK.1, hK.2.1⟩)⟩
      refine isHyperforest_of_injective_sub_restrictVerts hhf pick ?_ ?_
      · intro e₁ e₂ heq
        have hpeq := Option.some.inj (Subtype.mk.inj heq)
        have hj : (hex e₁.1 e₁.2).choose.1 = (hex e₂.1 e₂.2).choose.1 :=
          (Prod.ext_iff.mp hpeq).1
        have hK : (hex e₁.1 e₁.2).choose_spec.2.choose =
            (hex e₂.1 e₂.2).choose_spec.2.choose := (Prod.ext_iff.mp hpeq).2
        have hK₂ : (hex e₁.1 e₁.2).choose.2 = (hex e₂.1 e₂.2).choose.2 :=
          (hex e₁.1 e₁.2).choose_spec.2.choose_spec.2.2.trans
            (hK ▸ (hex e₂.1 e₂.2).choose_spec.2.choose_spec.2.2.symm)
        exact Subtype.ext ((hex e₁.1 e₁.2).choose_spec.1.trans
          (by rw [Prod.ext hj hK₂]; exact (hex e₂.1 e₂.2).choose_spec.1.symm))
      · intro e v hv
        have hp_spec := (hex e.1 e.2).choose_spec
        have hp_mem : (hex e.1 e.2).choose ∈ nontrivialComps G' :=
          mem_cliqueHypergraph_edges_some.mp (hp_spec.1 ▸ e.2)
        have hvK' : v ∈ (hex e.1 e.2).choose.2 := by
          rw [← cliqueHypergraph_inc_some_of_mem hp_mem, ← hp_spec.1]; exact hv
        have hvK : v ∈ hp_spec.2.choose \ T := hp_spec.2.choose_spec.2.2 ▸ hvK'
        have hpG : ((hex e.1 e.2).choose.1, hp_spec.2.choose) ∈ nontrivialComps G :=
          mem_nontrivialComps.mpr ⟨hp_spec.2.choose_spec.1, hp_spec.2.choose_spec.2.1⟩
        dsimp only [pick]
        rw [cliqueHypergraph_inc_some_of_mem hpG]
        exact mem_inter.mpr
          ⟨(mem_sdiff.mp hvK).1, mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hvK).2⟩⟩
  refine ⟨fun ℓ ↦ hG'eq ▸ copyCount_le_uncolor G T ℓ, fun j ↦ by have := (hper j).2.1; omega,
    by omega, hdisj, hG'eq ▸ uncolor_theta G T, hG'eq ▸ hprop.uncolor T, hacyc⟩

end Papers.arxiv_2509_10679
