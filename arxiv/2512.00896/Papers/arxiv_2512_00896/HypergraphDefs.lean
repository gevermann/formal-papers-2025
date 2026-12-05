module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, Changjiang Bu, "Spectral
   characterizations of local structures of graphs and hypergraphs", arXiv:2512.00896 (v1),
   https://arxiv.org/abs/2512.00896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.LinearSpectral
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Hypergraph Spectral Ratio, Link Hypergraph, Cone, and `spex` (`arXiv:2512.00896v1`)

Hypergraph and `spex` definitions and foundational API lemmas for Jiang Zhou and Changjiang Bu,
*Spectral characterizations of local structures of graphs and hypergraphs* (`arXiv:2512.00896v1`):

- **Hypergraph spectral ratio and local link hypergraphs**: `spectralRadiusRatio` ($\beta(H)$),
  `linkHypergraph` ($H(u)$), `coneHypergraph` ($K_1 \ast F$), `addIsolatedVertex`, `spexFamily`
  ($\mathrm{spex}_{\mathcal{H}}(n, F)$), and `spex` ($\mathrm{spex}(n, F)$).

## Main declarations

- `Papers.arxiv_2512_00896.spectralRadiusRatio`, `linkHypergraph`, `coneHypergraph`,
  `addIsolatedVertex`, `IsClosedUnderIsolatedVertex`, `spexFamily`, `spex`
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2512_00896

/-! ### Hypergraph spectral ratio, link hypergraph, cone, and `spex` -/

section HypergraphDefs

/-- The **spectral radius ratio** $\beta(H) = \rho(H) / \rho(H^{(2)})$ of an `r`-uniform
hypergraph `H` on a finite vertex type `V` (totalized to `0` when $\rho(H^{(2)}) = 0$). -/
noncomputable def spectralRadiusRatio {r : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph r V) : ℝ :=
  H.toHypergraph.spectralRadius r /
    @SimpleGraph.adjSpectralRadius V _ H.primalGraph (Classical.decRel H.primalGraph.Adj)

lemma spectralRadiusRatio_def {r : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph r V) :
    spectralRadiusRatio H =
      H.toHypergraph.spectralRadius r /
        @SimpleGraph.adjSpectralRadius V _ H.primalGraph (Classical.decRel H.primalGraph.Adj) := by
  rfl

theorem spectralRadiusRatio_eq_div {r : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph r V) [DecidableRel H.primalGraph.Adj] :
    spectralRadiusRatio H = H.toHypergraph.spectralRadius r / H.primalGraph.adjSpectralRadius := by
  rw [spectralRadiusRatio_def,
    SimpleGraph.adjSpectralRadius_congr (Classical.decRel H.primalGraph.Adj)]

theorem spectralRadiusRatio_nonneg {r : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph r V) : 0 ≤ spectralRadiusRatio H := by
  rw [spectralRadiusRatio_def]
  let _ : DecidableRel H.primalGraph.Adj := Classical.decRel H.primalGraph.Adj
  exact div_nonneg (H.toHypergraph.spectralRadius_nonneg r) H.primalGraph.adjSpectralRadius_nonneg

theorem spectralRadiusRatio_eq_zero_of_edges_empty {r : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph r V) (hr : 1 ≤ r) (hE : H.edges = ∅) :
    spectralRadiusRatio H = 0 := by
  rw [spectralRadiusRatio_def, H.spectralRadius_eq_zero_of_edges_empty hr hE, zero_div]

theorem primalGraph_adjSpectralRadius_pos_of_edges_nonempty {r : ℕ} {V : Type*} [Fintype V]
    {H : TauCeti.UniformHypergraph r V} [DecidableRel H.primalGraph.Adj]
    (hr : 2 ≤ r) (hne : H.edges.Nonempty) :
    0 < H.primalGraph.adjSpectralRadius := by
  rcases hne with ⟨e, he⟩
  have hcard : #e = r := H.edge_card e he
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ e, ∃ v ∈ e, u ≠ v := by
    have h1 : 1 < #e := by omega
    exact Finset.one_lt_card.mp h1
  have hadj : H.primalGraph.Adj u v :=
    TauCeti.UniformHypergraph.primalGraph_adj.mpr ⟨huv, e, he, hu, hv⟩
  have hE : 0 < #H.primalGraph.edgeFinset := Finset.card_pos.mpr
    ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩
  exact lt_of_lt_of_le zero_lt_one (SimpleGraph.one_le_adjSpectralRadius_of_card_edgeFinset_pos hE)

/-- The **link hypergraph** $H(u)$ of an `r`-uniform hypergraph `H` at vertex `u`: the
`(r - 1)`-uniform hypergraph on `N(u) = H.primalGraph.neighborFinset u` with hyperedges
`{e \ {u} | e ∈ H.edges, u ∈ e}`. -/
def linkHypergraph {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (u : V) :
    TauCeti.UniformHypergraph (r - 1) ↥(H.primalGraph.neighborFinset u) where
  edges := (H.incEdges u).image fun e ↦
    (e.erase u).subtype (· ∈ H.primalGraph.neighborFinset u)
  edge_card f hf := by
    rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
    rw [TauCeti.UniformHypergraph.mem_incEdges_iff] at he
    have hcard : #(e.erase u) = r - 1 := by
      rw [Finset.card_erase_of_mem he.2, H.edge_card e he.1]
    rw [← hcard]
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ Finset.mem_subtype.mp hx)
      (fun _ _ _ _ hxy ↦ Subtype.ext hxy) (fun v hv ↦ ?_)
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hve : v ∈ e := (Finset.mem_erase.mp hv).2
    have hadj : H.primalGraph.Adj u v :=
      TauCeti.UniformHypergraph.primalGraph_adj.mpr ⟨hvu.symm, e, he.1, he.2, hve⟩
    have hvN : v ∈ H.primalGraph.neighborFinset u :=
      (SimpleGraph.mem_neighborFinset H.primalGraph u v).mpr hadj
    exact ⟨⟨v, hvN⟩, Finset.mem_subtype.mpr hv, rfl⟩

lemma linkHypergraph_edges_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (u : V) :
    (linkHypergraph H u).edges = (H.incEdges u).image fun e ↦
      (e.erase u).subtype (· ∈ H.primalGraph.neighborFinset u) := by
  rfl

@[simp]
theorem mem_linkHypergraph_edges_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {u : V}
    {f : Finset ↥(H.primalGraph.neighborFinset u)} :
    f ∈ (linkHypergraph H u).edges ↔
      ∃ e ∈ H.edges, u ∈ e ∧ f.map ⟨Subtype.val, Subtype.val_injective⟩ = e.erase u := by
  rw [linkHypergraph_edges_def, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [TauCeti.UniformHypergraph.mem_incEdges_iff] at he
    refine ⟨e, he.1, he.2, ?_⟩
    ext v
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    refine ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨?_, hv⟩⟩
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hve : v ∈ e := (Finset.mem_erase.mp hv).2
    exact (SimpleGraph.mem_neighborFinset H.primalGraph u v).mpr
      (TauCeti.UniformHypergraph.primalGraph_adj.mpr ⟨hvu.symm, e, he.1, he.2, hve⟩)
  · rintro ⟨e, he, hue, hf⟩
    refine ⟨e, TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨he, hue⟩, ?_⟩
    ext ⟨v, hv⟩
    simp only [Finset.mem_subtype]
    have hmem : v ∈ e.erase u ↔ v ∈ f.map ⟨Subtype.val, Subtype.val_injective⟩ := by rw [hf]
    rw [hmem, Finset.mem_map]
    simp only [Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨a, ha, hae⟩ ↦ by
      have haeq : a = ⟨v, hv⟩ := Subtype.ext hae
      exact haeq ▸ ha, fun h ↦ ⟨⟨v, hv⟩, h, rfl⟩⟩

theorem card_edges_linkHypergraph {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (u : V) :
    #(linkHypergraph H u).edges = #(H.incEdges u) := by
  rw [linkHypergraph_edges_def]
  refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ ?_
  rw [Finset.mem_coe, TauCeti.UniformHypergraph.mem_incEdges_iff] at he₁ he₂
  have hsub : e₁.erase u = e₂.erase u := by
    ext v
    by_cases hv : v ∈ H.primalGraph.neighborFinset u
    · have hmem := congrArg (fun s ↦ (⟨v, hv⟩ : ↥(H.primalGraph.neighborFinset u)) ∈ s) heq
      simpa [Finset.mem_subtype] using hmem
    · constructor <;> intro hve
      · exfalso; apply hv
        have hvu : v ≠ u := (Finset.mem_erase.mp hve).1
        exact (SimpleGraph.mem_neighborFinset H.primalGraph u v).mpr
          (TauCeti.UniformHypergraph.primalGraph_adj.mpr
            ⟨hvu.symm, e₁, he₁.1, he₁.2, (Finset.mem_erase.mp hve).2⟩)
      · exfalso; apply hv
        have hvu : v ≠ u := (Finset.mem_erase.mp hve).1
        exact (SimpleGraph.mem_neighborFinset H.primalGraph u v).mpr
          (TauCeti.UniformHypergraph.primalGraph_adj.mpr
            ⟨hvu.symm, e₂, he₂.1, he₂.2, (Finset.mem_erase.mp hve).2⟩)
  rw [← Finset.insert_erase he₁.2, ← Finset.insert_erase he₂.2, hsub]

theorem isLinear_linkHypergraph_of_inter_le_two {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V}
    (hH : ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 2) (u : V) :
    (linkHypergraph H u).IsLinear := by
  rw [TauCeti.UniformHypergraph.isLinear_iff_card_inter_le_one]
  intro f₁ hf₁ f₂ hf₂ hfne
  rcases mem_linkHypergraph_edges_iff.mp hf₁ with ⟨e₁, he₁, hu₁, hmap₁⟩
  rcases mem_linkHypergraph_edges_iff.mp hf₂ with ⟨e₂, he₂, hu₂, hmap₂⟩
  have hene : e₁ ≠ e₂ := by
    intro heq
    apply hfne
    have hmap : f₁.map ⟨Subtype.val, Subtype.val_injective⟩ =
        f₂.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      rw [hmap₁, hmap₂, heq]
    exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hmap
  have hinter : #(e₁ ∩ e₂) ≤ 2 := hH e₁ he₁ e₂ he₂ hene
  have hmap_inter : ((f₁ ∩ f₂).map ⟨Subtype.val, Subtype.val_injective⟩) ⊆
      (e₁ ∩ e₂).erase u := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨⟨v', hv'⟩, hvf, rfl⟩
    rcases Finset.mem_inter.mp hvf with ⟨hv₁, hv₂⟩
    have hm₁ : v' ∈ e₁.erase u := by
      rw [← hmap₁]; exact Finset.mem_map.mpr ⟨⟨v', hv'⟩, hv₁, rfl⟩
    have hm₂ : v' ∈ e₂.erase u := by
      rw [← hmap₂]; exact Finset.mem_map.mpr ⟨⟨v', hv'⟩, hv₂, rfl⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm₁).1,
      Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hm₁).2, (Finset.mem_erase.mp hm₂).2⟩⟩
  have hu12 : u ∈ e₁ ∩ e₂ := Finset.mem_inter.mpr ⟨hu₁, hu₂⟩
  calc #(f₁ ∩ f₂) = #((f₁ ∩ f₂).map ⟨Subtype.val, Subtype.val_injective⟩) :=
        (Finset.card_map _).symm
    _ ≤ #((e₁ ∩ e₂).erase u) := Finset.card_le_card hmap_inter
    _ = #(e₁ ∩ e₂) - 1 := Finset.card_erase_of_mem hu12
    _ ≤ 1 := by omega

private def coneEdgeEmbedding {W : Type*} [DecidableEq W] :
    Finset W ↪ Finset (Option W) where
  toFun e := insert none (e.map Function.Embedding.some)
  inj' e₁ e₂ heq := by
    have hsub : e₁.map Function.Embedding.some = e₂.map Function.Embedding.some := by
      have h := congrArg (fun s ↦ Finset.erase s none) heq
      have h1 : none ∉ e₁.map Function.Embedding.some := by
        intro hm; rcases Finset.mem_map.mp hm with ⟨_, _, h'⟩
        rw [Function.Embedding.some_apply] at h'; exact Option.some_ne_none _ h'
      have h2 : none ∉ e₂.map Function.Embedding.some := by
        intro hm; rcases Finset.mem_map.mp hm with ⟨_, _, h'⟩
        rw [Function.Embedding.some_apply] at h'; exact Option.some_ne_none _ h'
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h
    exact Finset.map_injective (f := Function.Embedding.some) hsub

/-- The **cone hypergraph** $K_1 \ast F$ of an `r`-uniform hypergraph `F`, obtained by adjoining
a new vertex `none` (`Option W`) to every edge of `F`. -/
def coneHypergraph {r : ℕ} {W : Type*} [DecidableEq W]
    (F : TauCeti.UniformHypergraph r W) :
    TauCeti.UniformHypergraph (r + 1) (Option W) where
  edges := F.edges.map coneEdgeEmbedding
  edge_card e he := by
    rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩
    change #(insert none (f.map Function.Embedding.some)) = r + 1
    have hnone : none ∉ f.map Function.Embedding.some := by
      intro hm; rcases Finset.mem_map.mp hm with ⟨_, _, h'⟩
      rw [Function.Embedding.some_apply] at h'; exact Option.some_ne_none _ h'
    rw [Finset.card_insert_of_notMem hnone, Finset.card_map, F.edge_card f hf]

@[simp]
theorem mem_coneHypergraph_edges_iff {r : ℕ} {W : Type*} [DecidableEq W]
    {F : TauCeti.UniformHypergraph r W} {e : Finset (Option W)} :
    e ∈ (coneHypergraph F).edges ↔
      ∃ f ∈ F.edges, e = insert none (f.map Function.Embedding.some) := by
  change e ∈ F.edges.map coneEdgeEmbedding ↔ _
  rw [Finset.mem_map]
  exact ⟨fun ⟨f, hf, hfe⟩ ↦ ⟨f, hf, hfe.symm⟩, fun ⟨f, hf, hfe⟩ ↦ ⟨f, hf, hfe.symm⟩⟩

theorem coneHypergraph_edges_eq_image {r : ℕ} {W : Type*} [DecidableEq W]
    (F : TauCeti.UniformHypergraph r W) :
    (coneHypergraph F).edges =
      F.edges.image fun e ↦ insert none (e.map Function.Embedding.some) := by
  ext e
  simp only [mem_coneHypergraph_edges_iff, Finset.mem_image]
  exact ⟨fun ⟨f, hf, hfe⟩ ↦ ⟨f, hf, hfe.symm⟩, fun ⟨f, hf, hfe⟩ ↦ ⟨f, hf, hfe.symm⟩⟩

theorem coneHypergraph_embeds_of_embeds_linkHypergraph {r : ℕ} {W V : Type*}
    [DecidableEq W] [Fintype V] [DecidableEq V] {F : TauCeti.UniformHypergraph r W}
    {H : TauCeti.UniformHypergraph (r + 1) V} {u : V}
    (h : F.Embeds (linkHypergraph H u)) :
    (coneHypergraph F).Embeds H := by
  rcases TauCeti.UniformHypergraph.embeds_iff.mp h with ⟨f, hf⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  let g : Option W → V
    | none => u
    | some w => (f w).1
  have hginj : Function.Injective g := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some w =>
        have hmem : (f w).1 ∈ H.primalGraph.neighborFinset u := (f w).2
        have hne : u ≠ (f w).1 :=
          H.primalGraph.ne_of_adj ((SimpleGraph.mem_neighborFinset H.primalGraph u _).mp hmem)
        exact absurd hab hne
    | some w₁ =>
      cases b with
      | none =>
        have hmem : (f w₁).1 ∈ H.primalGraph.neighborFinset u := (f w₁).2
        have hne : (f w₁).1 ≠ u :=
          (H.primalGraph.ne_of_adj
            ((SimpleGraph.mem_neighborFinset H.primalGraph u _).mp hmem)).symm
        exact absurd hab hne
      | some w₂ =>
        exact congrArg some (hinj (Subtype.ext hab))
  refine TauCeti.UniformHypergraph.embeds_iff.mpr
    ⟨g, TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hginj, ?_⟩⟩
  rw [TauCeti.UniformHypergraph.isHom_iff]
  intro e he
  rcases mem_coneHypergraph_edges_iff.mp he with ⟨e₀, he₀, rfl⟩
  have he₀' : e₀.image f ∈ (linkHypergraph H u).edges :=
    (TauCeti.UniformHypergraph.isHom_iff.mp hhom) e₀ he₀
  rcases mem_linkHypergraph_edges_iff.mp he₀' with ⟨e', he', hu', hmap⟩
  have himg : (insert none (e₀.map Function.Embedding.some)).image g =
      insert u ((e₀.image f).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.some_apply, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, rfl | ⟨w, hw, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨f w, ⟨w, hw, rfl⟩, rfl⟩
    · rintro (rfl | ⟨y, ⟨w, hw, rfl⟩, rfl⟩)
      · exact ⟨none, Or.inl rfl, rfl⟩
      · exact ⟨some w, Or.inr ⟨w, hw, rfl⟩, rfl⟩
  rw [himg, hmap, Finset.insert_erase hu']
  exact he'

/-- Adjoin a single isolated vertex `none` to an `r`-uniform hypergraph `H`. -/
def addIsolatedVertex {r : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph r V) :
    TauCeti.UniformHypergraph r (Option V) where
  edges := H.edges.map (Finset.mapEmbedding Function.Embedding.some).toEmbedding
  edge_card e he := by
    rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩
    exact (Finset.card_map _).trans (H.edge_card f hf)

lemma addIsolatedVertex_edges_def {r : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph r V) :
    (addIsolatedVertex H).edges =
      H.edges.map (Finset.mapEmbedding Function.Embedding.some).toEmbedding := by
  rfl

@[simp]
theorem mem_addIsolatedVertex_edges_iff {r : ℕ} {V : Type*} {H : TauCeti.UniformHypergraph r V}
    {e : Finset (Option V)} :
    e ∈ (addIsolatedVertex H).edges ↔
      ∃ f ∈ H.edges, f.map Function.Embedding.some = e := by
  rw [addIsolatedVertex_edges_def, Finset.mem_map]
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]

theorem addIsolatedVertex_spectralRadius_eq {r : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) :
    (addIsolatedVertex H).toHypergraph.spectralRadius r = H.toHypergraph.spectralRadius r := by
  classical
  have hembed1 : H.Embeds (addIsolatedVertex H) := by
    refine TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨some, TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨Option.some_injective V, ?_⟩⟩
    rw [TauCeti.UniformHypergraph.isHom_iff]
    intro e he
    rw [show e.image (some : V → Option V) = e.map Function.Embedding.some by ext x; simp]
    exact mem_addIsolatedVertex_edges_iff.mpr ⟨e, he, rfl⟩
  refine le_antisymm ?_ (H.spectralRadius_le_of_embeds hr hembed1)
  rcases H.edges.eq_empty_or_nonempty with hemp | hne
  · have hemp' : (addIsolatedVertex H).edges = ∅ := by
      rw [addIsolatedVertex_edges_def, hemp, Finset.map_empty]
    rw [(addIsolatedVertex H).spectralRadius_eq_zero_of_edges_empty (by omega) hemp']
    exact H.toHypergraph.spectralRadius_nonneg r
  · rcases eq_or_lt_of_le ((addIsolatedVertex H).toHypergraph.spectralRadius_nonneg r) with
      hzero | hpos
    · rw [← hzero]; exact H.toHypergraph.spectralRadius_nonneg r
    · rcases hne with ⟨e₀, he₀⟩
      have he₀_pos : 0 < #e₀ := by rw [H.edge_card e₀ he₀]; omega
      obtain ⟨v₀, _⟩ := Finset.card_pos.mp he₀_pos
      have : Nonempty V := ⟨v₀⟩
      let H' := addIsolatedVertex H
      let x := Hypermatrix.principalEigenvector hr (H'.toHypergraph.adjTensor r)
      have hx_sph : x ∈ Hypermatrix.unitSphereNonneg r (Option V) :=
        Hypermatrix.principalEigenvector_mem_unitSphereNonneg hr (H'.toHypergraph.adjTensor r)
      have heig : (H'.toHypergraph.adjTensor r).IsEigenvector
          (H'.toHypergraph.spectralRadius r) x := by
        rw [H'.toHypergraph.spectralRadius_def]
        exact Hypermatrix.isEigenvector_principalEigenvector hr
          (H'.toHypergraph.isSymmetric_adjTensor r) (H'.toHypergraph.isNonneg_adjTensor r)
      have hnone_not_inc : H'.toHypergraph.incEdgeFinset none = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [Hypergraph.mem_incEdgeFinset, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet]
          at he
        rcases mem_addIsolatedVertex_edges_iff.mp he.1 with ⟨f, _, rfl⟩
        simp at he
      have hcontr0 : Hypermatrix.contract (H'.toHypergraph.adjTensor r) x none = 0 := by
        rw [H'.toHypergraph.contract_adjTensor_apply (by omega) H'.isUniform_toHypergraph x none,
          hnone_not_inc, Finset.sum_empty]
      have hx0 : x none = 0 := by
        have heq := congrFun heig.2 none
        simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at heq
        rw [hcontr0] at heq
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq.symm).resolve_left hpos.ne')
      let y : V → ℝ := fun v ↦ x (some v)
      have hy_sph : y ∈ Hypermatrix.unitSphereNonneg r V := by
        refine ⟨fun v ↦ hx_sph.1 (some v), ?_⟩
        have hsum : (∑ v : Option V, x v ^ r) = x none ^ r + ∑ v : V, x (some v) ^ r :=
          Fintype.sum_option fun v ↦ x v ^ r
        rw [hx0, zero_pow (by omega : r ≠ 0), zero_add] at hsum
        exact hsum.symm.trans hx_sph.2
      have heval_eq : Hypermatrix.eval (H.toHypergraph.adjTensor r) y =
          Hypermatrix.eval (H'.toHypergraph.adjTensor r) x := by
        rw [H.toHypergraph.eval_adjTensor (by omega) H.isUniform_toHypergraph y,
          H'.toHypergraph.eval_adjTensor (by omega) H'.isUniform_toHypergraph x]
        congr 1
        refine Finset.sum_bij (fun e _ ↦ e.map Function.Embedding.some) ?_ ?_ ?_ ?_
        · intro e he
          rw [Hypergraph.mem_edgeFinset, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet]
            at he ⊢
          exact mem_addIsolatedVertex_edges_iff.mpr ⟨e, he, rfl⟩
        · intro _ _ _ _ heq
          exact Finset.map_injective Function.Embedding.some heq
        · intro e he
          rw [Hypergraph.mem_edgeFinset, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet]
            at he
          rcases mem_addIsolatedVertex_edges_iff.mp he with ⟨f, hf, rfl⟩
          refine ⟨f, ?_, rfl⟩
          rw [Hypergraph.mem_edgeFinset, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet]
          exact hf
        · intro e _
          rw [Finset.prod_map]
          rfl
      rw [H'.toHypergraph.spectralRadius_def,
        Hypermatrix.spectralRadius_eq_eval_principalEigenvector hr
          (H'.toHypergraph.isSymmetric_adjTensor r) (H'.toHypergraph.isNonneg_adjTensor r),
        ← heval_eq, H.toHypergraph.spectralRadius_def]
      exact Hypermatrix.eval_le_spectralRadius hr (H.toHypergraph.isSymmetric_adjTensor r)
        (H.toHypergraph.isNonneg_adjTensor r) hy_sph

theorem not_embeds_addIsolatedVertex_of_no_isolated {r : ℕ} {W V : Type*} [DecidableEq V]
    {F : TauCeti.UniformHypergraph r W} (hF : ∀ w : W, ∃ e ∈ F.edges, w ∈ e)
    {H : TauCeti.UniformHypergraph r V} (hfree : ¬ F.Embeds H) :
    ¬ F.Embeds (addIsolatedVertex H) := by
  classical
  intro hemb
  rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  have hsome : ∀ w : W, ∃ v : V, f w = some v := fun w ↦ by
    rcases hF w with ⟨e, he, hwe⟩
    have himg : e.image f ∈ (addIsolatedVertex H).edges :=
      (TauCeti.UniformHypergraph.isHom_iff.mp hhom) e he
    rcases mem_addIsolatedVertex_edges_iff.mp himg with ⟨e', _, he'⟩
    have hmem : f w ∈ e'.map Function.Embedding.some := by
      rw [he']; exact Finset.mem_image_of_mem f hwe
    rcases Finset.mem_map.mp hmem with ⟨v, _, hv⟩
    exact ⟨v, hv.symm⟩
  choose g hg using hsome
  have hginj : Function.Injective g := fun w₁ w₂ h ↦
    hinj (by rw [hg w₁, hg w₂, h])
  refine hfree (TauCeti.UniformHypergraph.embeds_iff.mpr
    ⟨g, TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hginj, ?_⟩⟩)
  rw [TauCeti.UniformHypergraph.isHom_iff]
  intro e he
  have himg : e.image f ∈ (addIsolatedVertex H).edges :=
    (TauCeti.UniformHypergraph.isHom_iff.mp hhom) e he
  rcases mem_addIsolatedVertex_edges_iff.mp himg with ⟨e', he', heq⟩
  have he_eq : e.image g = e' := by
    ext v
    have hmem : some v ∈ e.image f ↔ some v ∈ e'.map Function.Embedding.some := by
      rw [heq]
    simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.some_apply] at hmem ⊢
    constructor
    · rintro ⟨w, hwe, rfl⟩
      obtain ⟨v', hv', hv'eq⟩ := hmem.mp ⟨w, hwe, hg w⟩
      exact Option.some.inj hv'eq ▸ hv'
    · intro hv
      obtain ⟨w, hwe, hfw⟩ := hmem.mpr ⟨v, hv, rfl⟩
      rw [hg w] at hfw
      exact ⟨w, hwe, Option.some.inj hfw⟩
  rw [he_eq]
  exact he'

/-- Canonical equivalence `Option (Fin m) ≃ Fin (m + 1)`. -/
noncomputable def optionFinEquiv (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Closure of a family $\mathcal{H}$ of `Fin m`-indexed `r`-uniform hypergraphs under
isomorphism and adding an isolated vertex. -/
def IsClosedUnderIsolatedVertex (r : ℕ)
    (ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))) : Prop :=
  (∀ {m : ℕ} {G₁ G₂ : TauCeti.UniformHypergraph r (Fin m)},
    G₁.IsIso G₂ → ⟨m, G₁⟩ ∈ ℋ → ⟨m, G₂⟩ ∈ ℋ) ∧
  ∀ {m : ℕ} {G : TauCeti.UniformHypergraph r (Fin m)}, ⟨m, G⟩ ∈ ℋ →
    ⟨m + 1, (addIsolatedVertex G).mapEquiv (optionFinEquiv m)⟩ ∈ ℋ

lemma isClosedUnderIsolatedVertex_def (r : ℕ)
    (ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))) :
    IsClosedUnderIsolatedVertex r ℋ =
      ((∀ {m : ℕ} {G₁ G₂ : TauCeti.UniformHypergraph r (Fin m)},
        G₁.IsIso G₂ → ⟨m, G₁⟩ ∈ ℋ → ⟨m, G₂⟩ ∈ ℋ) ∧
      ∀ {m : ℕ} {G : TauCeti.UniformHypergraph r (Fin m)}, ⟨m, G⟩ ∈ ℋ →
        ⟨m + 1, (addIsolatedVertex G).mapEquiv (optionFinEquiv m)⟩ ∈ ℋ) := by
  rfl

@[simp]
lemma isClosedUnderIsolatedVertex_iff {r : ℕ}
    {ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))} :
    IsClosedUnderIsolatedVertex r ℋ ↔
      (∀ {m : ℕ} {G₁ G₂ : TauCeti.UniformHypergraph r (Fin m)},
        G₁.IsIso G₂ → ⟨m, G₁⟩ ∈ ℋ → ⟨m, G₂⟩ ∈ ℋ) ∧
      ∀ {m : ℕ} {G : TauCeti.UniformHypergraph r (Fin m)}, ⟨m, G⟩ ∈ ℋ →
        ⟨m + 1, (addIsolatedVertex G).mapEquiv (optionFinEquiv m)⟩ ∈ ℋ :=
  Iff.rfl

/-- The **family spectral Turán number** $\mathrm{spex}_{\mathcal{H}}(n, F)$: the supremum of
$\rho(G)$ over all `n`-vertex `F`-free `r`-uniform hypergraphs $G \in \mathcal{H}$. -/
noncomputable def spexFamily (r : ℕ)
    (ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))) (n : ℕ)
    {W : Type*} (F : TauCeti.UniformHypergraph r W) : ℝ :=
  sSup { t : ℝ | ∃ G : TauCeti.UniformHypergraph r (Fin n),
    ⟨n, G⟩ ∈ ℋ ∧ ¬ F.Embeds G ∧ t = G.toHypergraph.spectralRadius r }

lemma spexFamily_def (r : ℕ)
    (ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))) (n : ℕ)
    {W : Type*} (F : TauCeti.UniformHypergraph r W) :
    spexFamily r ℋ n F =
      sSup { t : ℝ | ∃ G : TauCeti.UniformHypergraph r (Fin n),
        ⟨n, G⟩ ∈ ℋ ∧ ¬ F.Embeds G ∧ t = G.toHypergraph.spectralRadius r } := by
  rfl

private lemma finite_spexFamily_set (r : ℕ)
    (ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))) (n : ℕ)
    {W : Type*} (F : TauCeti.UniformHypergraph r W) :
    { t : ℝ | ∃ G : TauCeti.UniformHypergraph r (Fin n),
      ⟨n, G⟩ ∈ ℋ ∧ ¬ F.Embeds G ∧ t = G.toHypergraph.spectralRadius r }.Finite := by
  have _ : Finite (TauCeti.UniformHypergraph r (Fin n)) :=
    Finite.of_injective (fun G : TauCeti.UniformHypergraph r (Fin n) ↦ G.edges)
      fun _ _ h ↦ TauCeti.UniformHypergraph.ext h
  refine (Set.finite_range (fun G : TauCeti.UniformHypergraph r (Fin n) ↦
    G.toHypergraph.spectralRadius r)).subset ?_
  rintro t ⟨G, _, _, rfl⟩
  exact ⟨G, rfl⟩

theorem spectralRadius_le_spexFamily {r : ℕ}
    {ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))}
    {W V : Type*} [Fintype V] [DecidableEq V]
    {F : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (hr : 2 ≤ r) (hGmem : ⟨Fintype.card V, G.mapEquiv (Fintype.equivFin V)⟩ ∈ ℋ)
    (hfree : ¬ F.Embeds G) :
    G.toHypergraph.spectralRadius r ≤ spexFamily r ℋ (Fintype.card V) F := by
  classical
  let φ := Fintype.equivFin V
  let G' := G.mapEquiv φ
  have hfree' : ¬ F.Embeds G' := fun hemb ↦ by
    rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
    exact hfree ((G.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.comp hf).embeds
  rw [← G.spectralRadius_mapEquiv hr φ, spexFamily_def]
  exact le_csSup (finite_spexFamily_set r ℋ (Fintype.card V) F).bddAbove
    ⟨G', hGmem, hfree', rfl⟩

theorem embeds_of_spexFamily_lt {r : ℕ}
    {ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))}
    {W V : Type*} [Fintype V] [DecidableEq V]
    {F : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (hr : 2 ≤ r) (hGmem : ⟨Fintype.card V, G.mapEquiv (Fintype.equivFin V)⟩ ∈ ℋ)
    (hlt : spexFamily r ℋ (Fintype.card V) F < G.toHypergraph.spectralRadius r) :
    F.Embeds G := by
  by_contra hfree
  exact (spectralRadius_le_spexFamily hr hGmem hfree).not_gt hlt

theorem spexFamily_nonneg (r : ℕ)
    (ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))) (n : ℕ)
    {W : Type*} (F : TauCeti.UniformHypergraph r W) :
    0 ≤ spexFamily r ℋ n F := by
  rw [spexFamily_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨G, _, _, rfl⟩
  exact G.toHypergraph.spectralRadius_nonneg r

theorem spexFamily_mono_of_isClosedUnderIsolatedVertex {r : ℕ} (hr : 2 ≤ r)
    {ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))}
    (hclosed : IsClosedUnderIsolatedVertex r ℋ) {W : Type*}
    {F : TauCeti.UniformHypergraph r W} (hF : ∀ w : W, ∃ e ∈ F.edges, w ∈ e)
    {m n : ℕ} (hmn : m ≤ n) :
    spexFamily r ℋ m F ≤ spexFamily r ℋ n F := by
  classical
  have hstep : ∀ k : ℕ, spexFamily r ℋ k F ≤ spexFamily r ℋ (k + 1) F := fun k ↦ by
    rcases Set.eq_empty_or_nonempty
        { t : ℝ | ∃ G : TauCeti.UniformHypergraph r (Fin k),
          ⟨k, G⟩ ∈ ℋ ∧ ¬ F.Embeds G ∧ t = G.toHypergraph.spectralRadius r } with
      hemp | hne
    · rw [spexFamily_def, hemp, Real.sSup_empty]
      exact spexFamily_nonneg r ℋ (k + 1) F
    · rw [spexFamily_def, spexFamily_def]
      refine csSup_le_csSup (finite_spexFamily_set r ℋ (k + 1) F).bddAbove hne ?_
      rintro _ ⟨G, hGmem, hGfree, rfl⟩
      let G' := (addIsolatedVertex G).mapEquiv (optionFinEquiv k)
      have hG'mem : ⟨k + 1, G'⟩ ∈ ℋ := hclosed.2 hGmem
      have hG'free : ¬ F.Embeds G' := fun hemb ↦ by
        rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
        have hcomp :=
          ((addIsolatedVertex G).isoMapEquiv (optionFinEquiv k)).symm.isInducedEmbed.isEmbed.comp
            hf
        exact not_embeds_addIsolatedVertex_of_no_isolated hF hGfree hcomp.embeds
      have hrad : G'.toHypergraph.spectralRadius r = G.toHypergraph.spectralRadius r := by
        rw [TauCeti.UniformHypergraph.spectralRadius_mapEquiv _ hr (optionFinEquiv k),
          addIsolatedVertex_spectralRadius_eq G hr]
      exact ⟨G', hG'mem, hG'free, hrad.symm⟩
  exact Nat.le_induction le_rfl (fun k _ ih ↦ ih.trans (hstep k)) n hmn

/-- The **graph spectral Turán number** $\mathrm{spex}(n, F)$: the maximum adjacency spectral radius
of an `n`-vertex `F`-free simple graph. -/
noncomputable def spex (n : ℕ) {W : Type*} (F : SimpleGraph W) : ℝ :=
  sSup { t : ℝ | ∃ G : SimpleGraph (Fin n), F.Free G ∧
    t = @SimpleGraph.adjSpectralRadius (Fin n) _ G (Classical.decRel G.Adj) }

lemma spex_def (n : ℕ) {W : Type*} (F : SimpleGraph W) :
    spex n F = sSup { t : ℝ | ∃ G : SimpleGraph (Fin n), F.Free G ∧
      t = @SimpleGraph.adjSpectralRadius (Fin n) _ G (Classical.decRel G.Adj) } := by
  rfl

private lemma finite_spex_set (n : ℕ) {W : Type*} (F : SimpleGraph W) :
    { t : ℝ | ∃ G : SimpleGraph (Fin n), F.Free G ∧
      t = @SimpleGraph.adjSpectralRadius (Fin n) _ G (Classical.decRel G.Adj) }.Finite := by
  refine (Set.finite_range fun G : SimpleGraph (Fin n) ↦
    @SimpleGraph.adjSpectralRadius (Fin n) _ G (Classical.decRel G.Adj)).subset ?_
  rintro t ⟨G, _, rfl⟩
  exact ⟨G, rfl⟩

theorem adjSpectralRadius_le_spex {V W : Type*} [Fintype V]
    {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : F.Free G) :
    G.adjSpectralRadius ≤ spex (Fintype.card V) F := by
  let φ := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map φ
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have hiso : G ≃g G' := SimpleGraph.Iso.map φ G
  have hfree' : F.Free G' := (SimpleGraph.free_congr_right hiso).mp hfree
  rw [hiso.adjSpectralRadius_eq, spex_def]
  exact le_csSup (finite_spex_set (Fintype.card V) F).bddAbove ⟨G', hfree', rfl⟩

theorem not_free_of_spex_lt {V W : Type*} [Fintype V]
    {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hlt : spex (Fintype.card V) F < G.adjSpectralRadius) :
    ¬ F.Free G := fun hfree ↦ (adjSpectralRadius_le_spex hfree).not_gt hlt

theorem spex_nonneg (n : ℕ) {W : Type*} (F : SimpleGraph W) : 0 ≤ spex n F := by
  rw [spex_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨G, _, rfl⟩
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  exact G.adjSpectralRadius_nonneg

theorem spex_mono_of_no_isolated {W : Type*} {F : SimpleGraph W}
    (hF : ∀ w : W, ∃ w' : W, F.Adj w w') {m n : ℕ} (hmn : m ≤ n) :
    spex m F ≤ spex n F := by
  have hstep : ∀ k : ℕ, spex k F ≤ spex (k + 1) F := fun k ↦ by
    rcases Set.eq_empty_or_nonempty
        { t : ℝ | ∃ G : SimpleGraph (Fin k), F.Free G ∧
          t = @SimpleGraph.adjSpectralRadius (Fin k) _ G (Classical.decRel G.Adj) } with
      hemp | hne
    · rw [spex_def, hemp, Real.sSup_empty]
      exact spex_nonneg (k + 1) F
    · rw [spex_def, spex_def]
      refine csSup_le_csSup (finite_spex_set (k + 1) F).bddAbove hne ?_
      rintro _ ⟨G, hfree, rfl⟩
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      let G' : SimpleGraph (Fin (k + 1)) := G.map (Fin.castSuccEmb : Fin k ↪ Fin (k + 1))
      let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
      have hfree' : F.Free G' := by
        intro ⟨f⟩
        have hpre : ∀ w : W, ∃ a : Fin k, a.castSucc = f w := fun w ↦ by
          obtain ⟨w', hww'⟩ := hF w
          have hadj : G'.Adj (f w) (f w') := f.toHom.map_adj hww'
          rw [SimpleGraph.map_adj] at hadj
          rcases hadj with ⟨a, _, _, ha, _⟩
          exact ⟨a, ha⟩
        choose g hg using hpre
        refine hfree ⟨⟨⟨g, fun {u v} huv ↦ ?_⟩,
          fun w₁ w₂ h ↦ f.injective ?_⟩⟩
        · have hadj : G'.Adj (f u) (f v) := f.toHom.map_adj huv
          rw [← hg u, ← hg v, SimpleGraph.map_adj] at hadj
          rcases hadj with ⟨a, b, hab, ha, hb⟩
          exact Fin.castSucc_injective k ha ▸ Fin.castSucc_injective k hb ▸ hab
        · change f w₁ = f w₂
          rw [← hg w₁, ← hg w₂]
          exact congrArg Fin.castSucc h
      have hrad : G'.adjSpectralRadius = G.adjSpectralRadius := by
        refine le_antisymm ?_ ?_
        · obtain ⟨u, _, hu1, heig⟩ := G'.exists_unit_nonneg_eigenvector_adjSpectralRadius
          let y : Fin k → ℝ := fun a ↦ u a.castSucc
          have hy_dot : y ⬝ᵥ y ≤ 1 := by
            have hsum := Fin.sum_univ_castSucc (fun x : Fin (k + 1) ↦ u x * u x)
            have hy_eq : y ⬝ᵥ y = ∑ a : Fin k, u a.castSucc * u a.castSucc := rfl
            have hu_eq : u ⬝ᵥ u = ∑ x : Fin (k + 1), u x * u x := rfl
            have hnonneg : 0 ≤ u (Fin.last k) * u (Fin.last k) := mul_self_nonneg _
            linarith [hu1, hsum, hy_eq, hu_eq]
          have hquad : G'.adjSpectralRadius = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
            have h1 : G'.adjSpectralRadius = u ⬝ᵥ (G'.adjMatrix ℝ *ᵥ u) := by
              rw [heig, dotProduct_smul, smul_eq_mul, hu1, mul_one]
            rw [h1, dotProduct, dotProduct]
            simp only [SimpleGraph.adjMatrix_mulVec_apply]
            have hsum1 : ∑ i : Fin (k + 1), u i * ∑ j ∈ G'.neighborFinset i, u j =
                ∑ a : Fin k, u a.castSucc * ∑ j ∈ G'.neighborFinset a.castSucc, u j := by
              rw [Fin.sum_univ_castSucc]
              have hlast : G'.neighborFinset (Fin.last k) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro x hx
                rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj] at hx
                rcases hx with ⟨_, _, _, ha, _⟩
                exact (Fin.castSucc_lt_last _).ne ha
              simp [hlast]
            rw [hsum1]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            congr 1
            refine (Finset.sum_bij (fun (b : Fin k) _ ↦ b.castSucc) ?_ ?_ ?_ ?_).symm
            · intro b hb
              rw [SimpleGraph.mem_neighborFinset] at hb
              rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj]
              exact ⟨a, b, hb, rfl, rfl⟩
            · intro b₁ _ b₂ _ h
              exact Fin.castSucc_injective k h
            · intro x hx
              rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj] at hx
              rcases hx with ⟨a', b', hab', ha', hb'⟩
              obtain rfl : a' = a := Fin.castSucc_injective k ha'
              exact ⟨b', (SimpleGraph.mem_neighborFinset _ _ _).mpr hab', hb'⟩
            · intro b _; rfl
          have hle := G.adjSpectralRadius_dotProduct_mulVec_le y
          calc G'.adjSpectralRadius = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := hquad
            _ ≤ G.adjSpectralRadius * (y ⬝ᵥ y) := hle
            _ ≤ G.adjSpectralRadius * 1 :=
              mul_le_mul_of_nonneg_left hy_dot G.adjSpectralRadius_nonneg
            _ = G.adjSpectralRadius := mul_one _
        · rcases Nat.eq_zero_or_pos k with rfl | hk
          · rw [SimpleGraph.adjSpectralRadius_isEmpty]
            exact G'.adjSpectralRadius_nonneg
          · have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
            obtain ⟨v, _, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
            let w : Fin (k + 1) → ℝ := Fin.lastCases 0 v
            have hw_ne : w ≠ 0 := fun h0 ↦ by
              have hv0 : v = 0 := funext fun a ↦ by
                have := congrFun h0 a.castSucc
                simpa [w] using this
              simp [hv0] at hv1
            have hw_dot : w ⬝ᵥ w = 1 := by
              rw [dotProduct, Fin.sum_univ_castSucc]
              have hcast : ∀ a : Fin k, w a.castSucc = v a :=
                fun a ↦ by simp [w]
              simpa [w, hcast, dotProduct] using hv1
            have hquad : w ⬝ᵥ (G'.adjMatrix ℝ *ᵥ w) = G.adjSpectralRadius * (w ⬝ᵥ w) := by
              rw [hw_dot, mul_one, dotProduct]
              simp only [SimpleGraph.adjMatrix_mulVec_apply]
              rw [Fin.sum_univ_castSucc]
              have hlast : w (Fin.last k) = 0 := by simp [w]
              rw [hlast, zero_mul, add_zero]
              have hcast : ∀ a : Fin k, w a.castSucc = v a :=
                fun a ↦ by simp [w]
              have heq_sum : ∑ i : Fin k, w i.castSucc * ∑ j ∈ G'.neighborFinset i.castSucc, w j =
                  ∑ i : Fin k, v i * ∑ j ∈ G.neighborFinset i, v j := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [hcast a]
                congr 1
                refine (Finset.sum_bij (fun (b : Fin k) _ ↦ b.castSucc) ?_ ?_ ?_ ?_).symm
                · intro b hb
                  rw [SimpleGraph.mem_neighborFinset] at hb
                  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj]
                  exact ⟨a, b, hb, rfl, rfl⟩
                · intro b₁ _ b₂ _ h
                  exact Fin.castSucc_injective k h
                · intro x hx
                  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj] at hx
                  rcases hx with ⟨a', b', hab', ha', hb'⟩
                  obtain rfl : a' = a := Fin.castSucc_injective k ha'
                  exact ⟨b', (SimpleGraph.mem_neighborFinset _ _ _).mpr hab', hb'⟩
                · intro b _
                  exact (hcast b).symm
              rw [heq_sum]
              have hval : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = G.adjSpectralRadius := by
                rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
              simpa only [dotProduct, SimpleGraph.adjMatrix_mulVec_apply] using hval
            exact SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec hw_ne hquad.ge
      exact ⟨G', hfree', hrad.symm⟩
  exact Nat.le_induction le_rfl (fun k _ ih ↦ ih.trans (hstep k)) n hmn

end HypergraphDefs

end Papers.arxiv_2512_00896
