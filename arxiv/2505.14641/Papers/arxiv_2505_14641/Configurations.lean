module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Housholder, Layna
   Mangiapanello, Steven Senger, "VC-dimension of subsets of Hamming graphs", arXiv:2505.14641,
   https://arxiv.org/abs/2505.14641v1, DOI: https://doi.org/10.1007/s00373-026-03046-4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MinDegreeThreshold.NeighborhoodVC
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Point Configurations, Rectilinear Slices, and Induced VC-Dimension in Hamming Graphs

This module develops the induced-subgraph neighborhood VC-dimension interface, universal upper
bound `vcDim ≤ 3`, rectilinear line/row/column/rectangle geometry, and generalized distance-`t`
Hamming graph slice reductions underlying *VC-dimension of subsets of Hamming graphs*
(`arXiv:2505.14641v1`) by Christopher Housholder, Layna Mangiapanello, and Steven Senger:

1. **Induced neighborhood set systems and shattering witnesses**: `induceNeighborFamily`
   realizes the restricted neighborhood family `(U, n(U))` on `Finset V`, bridged to
   `(G.induce (U : Set V)).vcDim` via `vcDim_induce_eq_induceNeighborFamily_vcDim`,
   monotonicity under vertex inclusion and graph embeddings (`vcDim_induce_mono`,
   `vcDim_induce_le_vcDim`, `vcDim_le_of_embedding`, `vcDim_induce_map_of_embedding`),
   edgelessness characterization (`vcDim_induce_eq_zero_iff`), and `1`-, `2`-, and `3`-element
   shattering witness criteria (`one_le_vcDim_induce_of_adj`, `two_le_vcDim_induce_of_witnesses`,
   `three_le_vcDim_induce_of_witnesses`).
2. **Universal VC-dimension upper bound on $H(d, q)$**: every uniform $q$-ary Hamming graph
   `SimpleGraph.uniformHammingGraph d q` and every induced subgraph thereof has VC-dimension at
   most `3` (`vcDim_uniformHammingGraph_le_three`, `vcDim_induce_uniformHammingGraph_le_three`).
3. **Rectilinear lines, 2D rows and columns, and rectangles**: `hammingLine`, `hammingRow`,
   `hammingCol`, fiber-counting identities, line pigeonhole (`exists_hammingLine_card_inter_ge`),
   and `IsHammingRectangle` with cardinality and concrete `Fin 4 → Fin 9` positive and negative
   benchmarks.
4. **Generalized distance-`t` Hamming graphs $H(d, q, t)$ and 2-plane slice pigeonhole**:
   `uniformHammingDistGraph`, `hammingDistNeighborFamily`, `2`-plane isometric graph embeddings
   `hammingPlaneEmb`, and the strict and non-strict slice pigeonhole reductions
   (`exists_hammingPlaneSlice_card_gt`, `exists_hammingPlaneSlice_card_ge`).

## Main declarations

* `Papers.arxiv_2505_14641.induceNeighborFamily`,
  `Papers.arxiv_2505_14641.vcDim_induce_eq_induceNeighborFamily_vcDim`,
  `Papers.arxiv_2505_14641.shatters_induceNeighborFamily_iff`,
  `Papers.arxiv_2505_14641.shatters_induceNeighborFamily_iff_inter_neighborFinset`.
* `Papers.arxiv_2505_14641.vcDim_le_of_embedding`, `Papers.arxiv_2505_14641.vcDim_induce_mono`,
  `Papers.arxiv_2505_14641.vcDim_induce_le_vcDim`,
  `Papers.arxiv_2505_14641.vcDim_induce_map_of_embedding`,
  `Papers.arxiv_2505_14641.vcDim_induce_eq_zero_iff`,
  `Papers.arxiv_2505_14641.one_le_vcDim_induce_of_adj`,
  `Papers.arxiv_2505_14641.two_le_vcDim_induce_of_witnesses`,
  `Papers.arxiv_2505_14641.three_le_vcDim_induce_of_witnesses`.
* `Papers.arxiv_2505_14641.vcDim_uniformHammingGraph_le_three`,
  `Papers.arxiv_2505_14641.vcDim_induce_uniformHammingGraph_le_three`.
* `Papers.arxiv_2505_14641.hammingLine`,
  `Papers.arxiv_2505_14641.exists_hammingLine_card_inter_ge`,
  `Papers.arxiv_2505_14641.hammingRow`, `Papers.arxiv_2505_14641.hammingCol`,
  `Papers.arxiv_2505_14641.IsHammingRectangle`,
  `Papers.arxiv_2505_14641.IsHammingRectangle.card_eq_four`,
  `Papers.arxiv_2505_14641.isHammingRectangle_paperExample`,
  `Papers.arxiv_2505_14641.not_isHammingRectangle_collinearExample`.
* `Papers.arxiv_2505_14641.uniformHammingDistGraph`,
  `Papers.arxiv_2505_14641.hammingDistNeighborFamily`,
  `Papers.arxiv_2505_14641.vcDim_hammingDistNeighborFamily_eq_induce_of_ne_zero`,
  `Papers.arxiv_2505_14641.hammingPlaneEmb`,
  `Papers.arxiv_2505_14641.exists_hammingPlaneSlice_card_gt`,
  `Papers.arxiv_2505_14641.exists_hammingPlaneSlice_card_ge`.

## Source correspondence

Corresponds to `hammingVC.tex` (`arXiv:2505.14641v1`):
* Section 1 (Introduction — $(U, n(U))$, $H(d, q)$, $H(d, q, t)$, $\mathrm{VC}(H(d, q)) \le 3$,
  and 2-plane slice pigeonhole): `induceNeighborFamily`,
  `vcDim_induce_eq_induceNeighborFamily_vcDim`, `vcDim_uniformHammingGraph_le_three`,
  `uniformHammingDistGraph`, `hammingDistNeighborFamily`, `hammingPlaneEmb`,
  `exists_hammingPlaneSlice_card_gt`, `exists_hammingPlaneSlice_card_ge`.
* Sections 2–3 (Rectilinear lines, rows, columns, and shattering witness configurations):
  `hammingLine`, `exists_hammingLine_card_inter_ge`, `hammingRow`, `hammingCol`,
  `two_le_vcDim_induce_of_witnesses`, `three_le_vcDim_induce_of_witnesses`.
* Section 4.3.1 (Rectangles in $H(d, q)$ and the $H(4, 9)$ example):
  `IsHammingRectangle`, `IsHammingRectangle.card_eq_four`, `isHammingRectangle_paperExample`.
* Section 5 (Distance-`t` Hamming graphs $H(d, q, t)$ and $H(2, q, 2) = H(2, q)^c$):
  `uniformHammingDistGraph_one`, `uniformHammingDistGraph_two_two_eq_compl`,
  `vcDim_hammingDistNeighborFamily_eq_induce_of_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_14641

open SimpleGraph

/-! ### 1. Induced Subgraph Neighborhood VC-Dimension API -/

section InduceVC

/-- The induced neighborhood set system `{U.filter (G.Adj u) | u ∈ U}` of `U : Finset V` in `G`. -/
def induceNeighborFamily {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : Finset (Finset V) :=
  U.image fun u ↦ U.filter fun v ↦ G.Adj u v

/-- Definitional expansion of `induceNeighborFamily`. -/
theorem induceNeighborFamily_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    induceNeighborFamily G U = U.image fun u ↦ U.filter fun v ↦ G.Adj u v := rfl

@[simp, grind =]
theorem mem_induceNeighborFamily {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U S : Finset V} :
    S ∈ induceNeighborFamily G U ↔ ∃ u ∈ U, U.filter (G.Adj u) = S := Finset.mem_image

@[simp]
theorem induceNeighborFamily_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : induceNeighborFamily G ∅ = ∅ := by simp [induceNeighborFamily_def]

@[simp]
theorem induceNeighborFamily_nonempty_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} :
    (induceNeighborFamily G U).Nonempty ↔ U.Nonempty := Finset.image_nonempty

/-- Every set shattered by `induceNeighborFamily G U` is contained in `U`. -/
theorem subset_of_shatters_induceNeighborFamily {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U W : Finset V} (h : (induceNeighborFamily G U).Shatters W) :
    W ⊆ U := by
  obtain ⟨A, hA, hWA⟩ := h.exists_superset
  obtain ⟨_, _, rfl⟩ := mem_induceNeighborFamily.mp hA
  exact hWA.trans (Finset.filter_subset _ U)

private lemma filter_preimage_map {α β : Type*} [DecidableEq β] (f : α ↪ β)
    {A : Finset α} {T : Finset β} (hTA : T ⊆ A.map f) :
    (A.filter fun x ↦ f x ∈ T).map f = T := by
  ext y
  simp only [Finset.mem_map, Finset.mem_filter]
  refine ⟨?_, fun hyT ↦ ?_⟩
  · rintro ⟨x, ⟨-, hxT⟩, rfl⟩; exact hxT
  · obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp (hTA hyT)
    exact ⟨x, ⟨hxA, hyT⟩, rfl⟩

private lemma vcDim_image_map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (𝒜 : Finset (Finset α)) : (𝒜.image fun A ↦ A.map f).vcDim = 𝒜.vcDim := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | hne
  · simp
  · apply le_antisymm
    · obtain ⟨T, hTcard, hT⟩ :=
        Finset.exists_shatters_card_eq_vcDim (hne.image fun A ↦ A.map f)
      obtain ⟨B, hB, hTB⟩ := hT.exists_superset
      obtain ⟨A₀, -, rfl⟩ := Finset.mem_image.mp hB
      let S : Finset α := A₀.filter fun x ↦ f x ∈ T
      have hSmap : S.map f = T := filter_preimage_map f hTB
      have hSshat : 𝒜.Shatters S := fun S' hS' ↦ by
        obtain ⟨B', hB', hint⟩ := hT (hSmap ▸ Finset.map_subset_map.mpr hS')
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB'
        rw [← hSmap, ← Finset.map_inter, Finset.map_inj] at hint
        exact ⟨A, hA, hint⟩
      rw [← hTcard, ← hSmap, Finset.card_map]
      exact hSshat.card_le_vcDim
    · obtain ⟨S, hScard, hS⟩ := Finset.exists_shatters_card_eq_vcDim hne
      have hshat : (𝒜.image fun A ↦ A.map f).Shatters (S.map f) := fun T hT ↦ by
        let T₀ : Finset α := S.filter fun x ↦ f x ∈ T
        have hT₀sub : T₀ ⊆ S := Finset.filter_subset _ S
        obtain ⟨A, hA, hSA⟩ := hS hT₀sub
        refine ⟨A.map f, Finset.mem_image.mpr ⟨A, hA, rfl⟩, ?_⟩
        rw [← Finset.map_inter, hSA, filter_preimage_map f hT]
      rw [← hScard, ← Finset.card_map f]
      exact hshat.card_le_vcDim

/-- The graph VC-dimension of the induced subgraph `G.induce (U : Set V)` equals the set-family
VC-dimension of `induceNeighborFamily G U`. -/
theorem vcDim_induce_eq_induceNeighborFamily_vcDim {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (G.induce (U : Set V)).vcDim = (induceNeighborFamily G U).vcDim := by
  let ι : ↥(U : Set V) ↪ V := Function.Embedding.subtype _
  have hnbhd : ∀ (u : V) (hu : u ∈ (U : Set V)),
      ((G.induce (U : Set V)).neighborFinset ⟨u, hu⟩).map ι = U.filter (G.Adj u) := fun u hu ↦ by
    ext v
    simp only [ι, Finset.mem_map, mem_neighborFinset, induce_adj, Function.Embedding.coe_subtype,
      Finset.mem_filter]
    exact ⟨by rintro ⟨⟨w, hw⟩, hadj, rfl⟩; exact ⟨Finset.mem_coe.mp hw, hadj⟩,
      fun ⟨hv, hadj⟩ ↦ ⟨⟨v, Finset.mem_coe.mpr hv⟩, hadj, rfl⟩⟩
  have hfam : ((G.induce (U : Set V)).neighborFamily.image fun A ↦ A.map ι) =
      induceNeighborFamily G U := by
    ext S
    simp only [Finset.mem_image, mem_neighborFamily, exists_exists_eq_and, mem_induceNeighborFamily]
    exact ⟨fun ⟨⟨u, hu⟩, hS⟩ ↦ ⟨u, Finset.mem_coe.mp hu, (hnbhd u hu).symm.trans hS⟩,
      fun ⟨u, hu, hS⟩ ↦ ⟨⟨u, Finset.mem_coe.mpr hu⟩, (hnbhd u (Finset.mem_coe.mpr hu)).trans hS⟩⟩
  rw [vcDim_eq_neighborFamily_vcDim, ← hfam, vcDim_image_map]

/-- Characterization of shattering for `induceNeighborFamily G U` on a subset `W ⊆ U` in terms of
filtering `W` by adjacency to vertices in `U`. -/
theorem shatters_induceNeighborFamily_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U W : Finset V} (hWU : W ⊆ U) :
    (induceNeighborFamily G U).Shatters W ↔ ∀ T ⊆ W, ∃ u ∈ U, W.filter (G.Adj u) = T := by
  have hinter : ∀ u : V, W ∩ U.filter (G.Adj u) = W.filter (G.Adj u) := fun u ↦ by
    ext v; simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨hvW, _, hadj⟩ ↦ ⟨hvW, hadj⟩, fun ⟨hvW, hadj⟩ ↦ ⟨hvW, hWU hvW, hadj⟩⟩
  refine ⟨fun h T hTW ↦ ?_, fun h T hTW ↦ ?_⟩
  · obtain ⟨A, hA, hWA⟩ := h hTW
    obtain ⟨u, hu, rfl⟩ := mem_induceNeighborFamily.mp hA
    exact ⟨u, hu, (hinter u).symm.trans hWA⟩
  · obtain ⟨u, hu, hWT⟩ := h T hTW
    exact ⟨U.filter (G.Adj u), mem_induceNeighborFamily.mpr ⟨u, hu, rfl⟩, (hinter u).trans hWT⟩

/-- On a finite vertex type, `induceNeighborFamily G U` shatters `W ⊆ U` if and only if every
subset `T ⊆ W` is realized as `W ∩ G.neighborFinset u` for some witness `u ∈ U`. -/
theorem shatters_induceNeighborFamily_iff_inter_neighborFinset {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V} (hWU : W ⊆ U) :
    (induceNeighborFamily G U).Shatters W ↔
      ∀ T ⊆ W, ∃ u ∈ U, W ∩ G.neighborFinset u = T := by
  rw [shatters_induceNeighborFamily_iff hWU]
  refine forall₂_congr fun T _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [show W.filter (G.Adj u) = W ∩ G.neighborFinset u by ext v; simp [mem_neighborFinset]]

/-- Graph embeddings between finite simple graphs are monotone with respect to `vcDim`. -/
theorem vcDim_le_of_embedding {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (f : G₁ ↪g G₂) : G₁.vcDim ≤ G₂.vcDim := by
  classical
  rw [vcDim_le_iff G₁, vcDim_eq_neighborFamily_vcDim G₂]
  intro S hS
  have hshat : G₂.neighborFamily.Shatters (S.map f.toEmbedding) := fun T hT ↦ by
    let T₀ : Finset V₁ := S.filter fun x ↦ f.toEmbedding x ∈ T
    have hT₀sub : T₀ ⊆ S := Finset.filter_subset _ S
    have hT₀map : T₀.map f.toEmbedding = T := filter_preimage_map f.toEmbedding hT
    obtain ⟨A, hA, hSA⟩ := hS hT₀sub
    obtain ⟨u, rfl⟩ := mem_neighborFamily.mp hA
    refine ⟨G₂.neighborFinset (f u), mem_neighborFamily.mpr ⟨f u, rfl⟩, ?_⟩
    rw [← hT₀map, ← hSA]
    ext y
    simp only [Finset.mem_inter, Finset.mem_map, mem_neighborFinset, RelEmbedding.coe_toEmbedding]
    exact ⟨by rintro ⟨⟨x, hxS, rfl⟩, hadj⟩; exact ⟨x, ⟨hxS, f.map_adj_iff.mp hadj⟩, rfl⟩,
      by rintro ⟨x, ⟨hxS, hadj⟩, rfl⟩; exact ⟨⟨x, hxS, rfl⟩, f.map_adj_iff.mpr hadj⟩⟩
  simpa using hshat.card_le_vcDim

/-- Monotonicity of induced-subgraph VC-dimension with respect to finite vertex subset inclusion. -/
theorem vcDim_induce_mono {V : Type*} (G : SimpleGraph V) {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    (G.induce (U₁ : Set V)).vcDim ≤ (G.induce (U₂ : Set V)).vcDim :=
  vcDim_le_of_embedding (G.induceHomOfLE (Finset.coe_subset.mpr h))

/-- Every induced subgraph of a finite graph `G` has VC-dimension at most `G.vcDim`. -/
theorem vcDim_induce_le_vcDim {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    (G.induce (U : Set V)).vcDim ≤ G.vcDim :=
  vcDim_le_of_embedding (Embedding.induce (U : Set V))

/-- A graph embedding `f : G₁ ↪g G₂` preserves the VC-dimension of every finite induced subgraph. -/
theorem vcDim_induce_map_of_embedding {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ↪g G₂) (U : Finset V₁) :
    (G₁.induce (U : Set V₁)).vcDim =
      (G₂.induce ((U.map f.toEmbedding : Finset V₂) : Set V₂)).vcDim := by
  let g : ↥(U : Set V₁) → ↥((U.map f.toEmbedding : Finset V₂) : Set V₂) :=
    fun x ↦ ⟨f x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩)⟩
  have hbij : Function.Bijective g :=
    ⟨fun x y h ↦ Subtype.ext (f.injective (Subtype.mk.inj h)), fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hxU, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact ⟨⟨x, Finset.mem_coe.mpr hxU⟩, rfl⟩⟩
  exact vcDim_eq_of_iso
    { toEquiv := Equiv.ofBijective g hbij
      map_rel_iff' := fun {x y} ↦ by
        change G₂.Adj (g x).1 (g y).1 ↔ G₁.Adj x.1 y.1; exact f.map_adj_iff }

/-- If `u, v ∈ U` are adjacent in `G`, then `1 ≤ (G.induce (U : Set V)).vcDim`. -/
theorem one_le_vcDim_induce_of_adj {V : Type*} {G : SimpleGraph V} {U : Finset V} {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) (hadj : G.Adj u v) :
    1 ≤ (G.induce (U : Set V)).vcDim := by
  classical
  rw [vcDim_induce_eq_induceNeighborFamily_vcDim]
  have hshat : (induceNeighborFamily G U).Shatters {v} := by
    rw [shatters_induceNeighborFamily_iff (Finset.singleton_subset_iff.mpr hv)]
    intro T hT
    rcases Finset.subset_singleton_iff.mp hT with rfl | rfl
    · exact ⟨v, hv, by simp⟩
    · exact ⟨u, hu, by simp [hadj]⟩
  simpa using hshat.card_le_vcDim

/-- The induced subgraph on `U` has VC-dimension `0` if and only if `U` is independent in `G`. -/
theorem vcDim_induce_eq_zero_iff {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    (G.induce (U : Set V)).vcDim = 0 ↔ ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v := by
  refine ⟨fun h0 u hu v hv hadj ↦ ?_, fun hindep ↦ ?_⟩
  · have h1 := one_le_vcDim_induce_of_adj hu hv hadj; omega
  · have hbot : G.induce (U : Set V) = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩; simp [hindep u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv)]
    rw [hbot, vcDim_bot]

private lemma filter_subset_eq {V : Type*} {W T : Finset V} (hTW : T ⊆ W)
    (P : V → Prop) [DecidablePred P] (hiff : ∀ w ∈ W, P w ↔ w ∈ T) : W.filter P = T := by
  ext w; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hwW, hPw⟩ ↦ (hiff w hwW).mp hPw, fun hwT ↦ ⟨hTW hwT, (hiff w (hTW hwT)).mpr hwT⟩⟩

/-- Four-witness criterion for `2 ≤ (G.induce (U : Set V)).vcDim`: if `x ≠ y` in `U` admit four
witnesses `u₀, ux, uy, uxy ∈ U` realizing all four adjacency patterns on `{x, y}`, then `{x, y}` is
shattered by `induceNeighborFamily G U`. -/
theorem two_le_vcDim_induce_of_witnesses {V : Type*} {G : SimpleGraph V} {U : Finset V}
    {x y u₀ ux uy uxy : V} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (hu₀ : u₀ ∈ U) (hux : ux ∈ U) (huy : uy ∈ U) (huxy : uxy ∈ U)
    (hu₀x : ¬ G.Adj u₀ x) (hu₀y : ¬ G.Adj u₀ y)
    (huxx : G.Adj ux x) (huxy_not : ¬ G.Adj ux y)
    (huyx : ¬ G.Adj uy x) (huyy : G.Adj uy y)
    (huxyx : G.Adj uxy x) (huxyy : G.Adj uxy y) :
    2 ≤ (G.induce (U : Set V)).vcDim := by
  classical
  rw [vcDim_induce_eq_induceNeighborFamily_vcDim]
  let W : Finset V := {x, y}
  have hWU : W ⊆ U := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have hmemW : ∀ w ∈ W, w = x ∨ w = y := fun w hw ↦ by simpa [W] using hw
  have hshat : (induceNeighborFamily G U).Shatters W :=
    (shatters_induceNeighborFamily_iff hWU).mpr fun T hTW ↦ by
      by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T
      · exact ⟨uxy, huxy, filter_subset_eq hTW _ fun w hw ↦ by
          rcases hmemW w hw with rfl | rfl <;> simp [*]⟩
      · exact ⟨ux, hux, filter_subset_eq hTW _ fun w hw ↦ by
          rcases hmemW w hw with rfl | rfl <;> simp [*]⟩
      · exact ⟨uy, huy, filter_subset_eq hTW _ fun w hw ↦ by
          rcases hmemW w hw with rfl | rfl <;> simp [*]⟩
      · exact ⟨u₀, hu₀, filter_subset_eq hTW _ fun w hw ↦ by
          rcases hmemW w hw with rfl | rfl <;> simp [*]⟩
  exact (Finset.card_pair hxy) ▸ hshat.card_le_vcDim

/-- Eight-witness criterion for `3 ≤ (G.induce (U : Set V)).vcDim`: if pairwise distinct
`x, y, z ∈ U` admit eight witnesses `u₀, ux, uy, uz, uxy, uxz, uyz, u₃ ∈ U` realizing all eight
adjacency patterns on `{x, y, z}`, then `{x, y, z}` is shattered by `induceNeighborFamily G U`. -/
theorem three_le_vcDim_induce_of_witnesses {V : Type*} {G : SimpleGraph V} {U : Finset V}
    {x y z u₀ ux uy uz uxy uxz uyz u₃ : V}
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hu₀ : u₀ ∈ U) (hux : ux ∈ U) (huy : uy ∈ U) (huz : uz ∈ U)
    (huxy : uxy ∈ U) (huxz : uxz ∈ U) (huyz : uyz ∈ U) (hu₃ : u₃ ∈ U)
    (hu₀x : ¬ G.Adj u₀ x) (hu₀y : ¬ G.Adj u₀ y) (hu₀z : ¬ G.Adj u₀ z)
    (huxx : G.Adj ux x) (huxy_not : ¬ G.Adj ux y) (huxz_not : ¬ G.Adj ux z)
    (huyx : ¬ G.Adj uy x) (huyy : G.Adj uy y) (huyz_not : ¬ G.Adj uy z)
    (huzx : ¬ G.Adj uz x) (huzy : ¬ G.Adj uz y) (huzz : G.Adj uz z)
    (huxyx : G.Adj uxy x) (huxyy : G.Adj uxy y) (huxyz : ¬ G.Adj uxy z)
    (huxzx : G.Adj uxz x) (huxzy : ¬ G.Adj uxz y) (huxzz : G.Adj uxz z)
    (huyzx : ¬ G.Adj uyz x) (huyzy : G.Adj uyz y) (huyzz : G.Adj uyz z)
    (hu₃x : G.Adj u₃ x) (hu₃y : G.Adj u₃ y) (hu₃z : G.Adj u₃ z) :
    3 ≤ (G.induce (U : Set V)).vcDim := by
  classical
  rw [vcDim_induce_eq_induceNeighborFamily_vcDim]
  let W : Finset V := {x, y, z}
  have hWU : W ⊆ U :=
    Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz))
  have hmemW : ∀ w ∈ W, w = x ∨ w = y ∨ w = z := fun w hw ↦ by simpa [W] using hw
  have hshat : (induceNeighborFamily G U).Shatters W :=
    (shatters_induceNeighborFamily_iff hWU).mpr fun T hTW ↦ by
      by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T <;> by_cases hzT : z ∈ T
      · exact ⟨u₃, hu₃, filter_subset_eq hTW _ fun w hw ↦ by
          rcases hmemW w hw with rfl | rfl | rfl <;> simp [*]⟩
      · exact ⟨uxy, huxy, filter_subset_eq hTW _ fun w hw ↦ by
          rcases hmemW w hw with rfl | rfl | rfl <;> simp [*]⟩
      · exact ⟨uxz, huxz, filter_subset_eq hTW _ fun w hw ↦ by
          rcases hmemW w hw with rfl | rfl | rfl <;> simp [*]⟩
      · exact ⟨ux, hux, filter_subset_eq hTW _ fun w hw ↦ by
          rcases hmemW w hw with rfl | rfl | rfl <;> simp [*]⟩
      · exact ⟨uyz, huyz, filter_subset_eq hTW _ fun w hw ↦ by
          rcases hmemW w hw with rfl | rfl | rfl <;> simp [*]⟩
      · exact ⟨uy, huy, filter_subset_eq hTW _ fun w hw ↦ by
          rcases hmemW w hw with rfl | rfl | rfl <;> simp [*]⟩
      · exact ⟨uz, huz, filter_subset_eq hTW _ fun w hw ↦ by
          rcases hmemW w hw with rfl | rfl | rfl <;> simp [*]⟩
      · exact ⟨u₀, hu₀, filter_subset_eq hTW _ fun w hw ↦ by
          rcases hmemW w hw with rfl | rfl | rfl <;> simp [*]⟩
  have hcard : #W = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  exact hcard ▸ hshat.card_le_vcDim

end InduceVC

/-! ### 2. Universal Upper Bound `vcDim ≤ 3` on Hamming Graphs $H(d, q)$ -/

section UpperBound

private lemma common_neighbor_same_coord {d q : ℕ} {u₀ v : Fin d → Fin q} {i : Fin d}
    {a₁ a₂ : Fin q} (ha12 : a₁ ≠ a₂)
    (hv1 : (uniformHammingGraph d q).Adj v (Function.update u₀ i a₁))
    (hv2 : (uniformHammingGraph d q).Adj v (Function.update u₀ i a₂)) :
    ∀ k : Fin d, k ≠ i → v k = u₀ k := by
  intro k hki; by_contra hvk
  have hw1k : v k ≠ Function.update u₀ i a₁ k := by simpa [hki] using hvk
  have hw2k : v k ≠ Function.update u₀ i a₂ k := by simpa [hki] using hvk
  obtain ⟨j₁, -, hj₁⟩ := uniformHammingGraph_adj.mp hv1
  obtain ⟨j₂, -, hj₂⟩ := uniformHammingGraph_adj.mp hv2
  have hk1 : k = j₁ := by_contra fun hne ↦ hw1k (hj₁ k hne)
  have hk2 : k = j₂ := by_contra fun hne ↦ hw2k (hj₂ k hne)
  have hvi1 : v i = a₁ := by simpa using hj₁ i (hk1 ▸ hki.symm)
  have hvi2 : v i = a₂ := by simpa using hj₂ i (hk2 ▸ hki.symm)
  exact ha12 (hvi1.symm.trans hvi2)

private lemma eq_of_common_neighbor_two_same_one_diff {d q : ℕ} {u₀ v : Fin d → Fin q}
    {i j : Fin d} {a₁ a₂ a₃ : Fin q} (ha12 : a₁ ≠ a₂) (hji : j ≠ i) (ha3 : a₃ ≠ u₀ j)
    (hv1 : (uniformHammingGraph d q).Adj v (Function.update u₀ i a₁))
    (hv2 : (uniformHammingGraph d q).Adj v (Function.update u₀ i a₂))
    (hv3 : (uniformHammingGraph d q).Adj v (Function.update u₀ j a₃)) : v = u₀ := by
  have hoff := common_neighbor_same_coord ha12 hv1 hv2
  have hvj : v j ≠ Function.update u₀ j a₃ j := by simpa [hoff j hji] using ha3.symm
  obtain ⟨m, -, hm⟩ := uniformHammingGraph_adj.mp hv3
  have hjm : j = m := by_contra fun hne ↦ hvj (hm j hne)
  have hvi : v i = u₀ i := by simpa [hji.symm] using hm i (hjm ▸ hji.symm)
  exact funext fun k ↦ if hki : k = i then hki ▸ hvi else hoff k hki

private lemma eq_of_common_neighbor_three_diff_coords {d q : ℕ} {u₀ v : Fin d → Fin q}
    {i₁ i₂ i₃ : Fin d} {a₁ a₂ a₃ : Fin q} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (ha1 : a₁ ≠ u₀ i₁) (ha2 : a₂ ≠ u₀ i₂) (ha3 : a₃ ≠ u₀ i₃)
    (hv1 : (uniformHammingGraph d q).Adj v (Function.update u₀ i₁ a₁))
    (hv2 : (uniformHammingGraph d q).Adj v (Function.update u₀ i₂ a₂))
    (hv3 : (uniformHammingGraph d q).Adj v (Function.update u₀ i₃ a₃)) : v = u₀ := by
  have hvi1 : v i₁ = u₀ i₁ := by
    by_contra hne1
    have hw2 : v i₁ ≠ Function.update u₀ i₂ a₂ i₁ := by simpa [h12] using hne1
    obtain ⟨m₂, -, hm₂⟩ := uniformHammingGraph_adj.mp hv2
    have hm2_eq : i₁ = m₂ := by_contra fun hne ↦ hw2 (hm₂ i₁ hne)
    have hvi2 : v i₂ = a₂ := by simpa using hm₂ i₂ (hm2_eq ▸ h12.symm)
    have hw3 : v i₁ ≠ Function.update u₀ i₃ a₃ i₁ := by simpa [h13] using hne1
    obtain ⟨m₃, -, hm₃⟩ := uniformHammingGraph_adj.mp hv3
    have hm3_eq : i₁ = m₃ := by_contra fun hne ↦ hw3 (hm₃ i₁ hne)
    have hvi3 : v i₃ = a₃ := by simpa using hm₃ i₃ (hm3_eq ▸ h13.symm)
    obtain ⟨m₁, -, hm₁⟩ := uniformHammingGraph_adj_iff_existsUnique.mp hv1
    have hd2 : v i₂ ≠ Function.update u₀ i₁ a₁ i₂ := by simpa [h12.symm, hvi2] using ha2
    have hd3 : v i₃ ≠ Function.update u₀ i₁ a₁ i₃ := by simpa [h13.symm, hvi3] using ha3
    exact h23 ((hm₁ i₂ hd2).trans (hm₁ i₃ hd3).symm)
  refine funext fun k ↦ ?_
  by_cases hk1 : k = i₁
  · exact hk1 ▸ hvi1
  · by_contra hvk
    have hw1 : v k ≠ Function.update u₀ i₁ a₁ k := by simpa [hk1] using hvk
    obtain ⟨m, -, hm⟩ := uniformHammingGraph_adj.mp hv1
    have hkm : k = m := by_contra fun hne ↦ hw1 (hm k hne)
    have hvi1' : v i₁ = a₁ := by simpa using hm i₁ (hkm ▸ Ne.symm hk1)
    exact ha1 (hvi1'.symm.trans hvi1)

private lemma not_shatters_of_unique_common_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} (hW : G.neighborFamily.Shatters W)
    {x y z w u₀ : V} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (hw : w ∈ W)
    (hwn : w ∉ ({x, y, z} : Finset V)) (hu₀w : G.Adj u₀ w)
    (huniq : ∀ v : V, G.Adj v x → G.Adj v y → G.Adj v z → v = u₀) : False := by
  obtain ⟨A, hA, hWA⟩ :=
    hW (Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz)))
  obtain ⟨v, rfl⟩ := mem_neighborFamily.mp hA
  have hmem : ∀ p ∈ ({x, y, z} : Finset V), G.Adj v p := fun p hp ↦
    (G.mem_neighborFinset v p).mp (Finset.mem_inter.mp (hWA ▸ hp)).2
  have hv : v = u₀ := huniq v (hmem x (by simp)) (hmem y (by simp)) (hmem z (by simp))
  rw [hv] at hWA
  exact hwn (hWA ▸ Finset.mem_inter.mpr ⟨hw, (G.mem_neighborFinset u₀ w).mpr hu₀w⟩)

/-- Every uniform $q$-ary Hamming graph $H(d, q)$ (`SimpleGraph.uniformHammingGraph d q`) has
VC-dimension at most `3`. -/
theorem vcDim_uniformHammingGraph_le_three (d q : ℕ) :
    (uniformHammingGraph d q).vcDim ≤ 3 := by
  rw [vcDim_le_iff]
  intro S hS; by_contra hgt; push Not at hgt
  obtain ⟨W, hWS, hW4⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  have hW : (uniformHammingGraph d q).neighborFamily.Shatters W := hS.mono_right hWS
  obtain ⟨w₁, W₁, hw1_not, rfl, hW1⟩ := Finset.card_eq_succ.mp hW4
  obtain ⟨w₂, W₂, hw2_not, rfl, hW2⟩ := Finset.card_eq_succ.mp hW1
  obtain ⟨w₃, W₃, hw3_not, rfl, hW3⟩ := Finset.card_eq_succ.mp hW2
  obtain ⟨w₄, rfl⟩ := Finset.card_eq_one.mp hW3
  have h12 : w₁ ≠ w₂ := fun h ↦ hw1_not (by simp [h])
  have h13 : w₁ ≠ w₃ := fun h ↦ hw1_not (by simp [h])
  have h14 : w₁ ≠ w₄ := fun h ↦ hw1_not (by simp [h])
  have h23 : w₂ ≠ w₃ := fun h ↦ hw2_not (by simp [h])
  have h24 : w₂ ≠ w₄ := fun h ↦ hw2_not (by simp [h])
  have h34 : w₃ ≠ w₄ := fun h ↦ hw3_not (by simp [h])
  obtain ⟨A, hA, hWA⟩ := hW.exists_superset
  obtain ⟨u₀, rfl⟩ := mem_neighborFamily.mp hA
  have hadj_u₀ : ∀ w ∈ ({w₁, w₂, w₃, w₄} : Finset (Fin d → Fin q)),
      (uniformHammingGraph d q).Adj u₀ w := fun w hw ↦ (mem_neighborFinset _ u₀ w).mp (hWA hw)
  have hupd : ∀ w, (uniformHammingGraph d q).Adj u₀ w →
      ∃ (i : Fin d) (a : Fin q), a ≠ u₀ i ∧ w = Function.update u₀ i a := fun _ hadj ↦ by
    rwa [uniformHammingGraph_eq_hammingGraph, hammingGraph_eq_piHammingGraph,
      piHammingGraph_adj_iff_exists_update] at hadj
  obtain ⟨i₁, a₁, ha1, hw1_eq⟩ := hupd w₁ (hadj_u₀ w₁ (by simp))
  obtain ⟨i₂, a₂, ha2, hw2_eq⟩ := hupd w₂ (hadj_u₀ w₂ (by simp))
  obtain ⟨i₃, a₃, ha3, hw3_eq⟩ := hupd w₃ (hadj_u₀ w₃ (by simp))
  obtain ⟨i₄, a₄, ha4, hw4_eq⟩ := hupd w₄ (hadj_u₀ w₄ (by simp))
  by_cases hi12 : i₁ = i₂
  · have ha12 : a₁ ≠ a₂ := fun h ↦ h12 (by rw [hw1_eq, hw2_eq, hi12, h])
    by_cases hi13 : i₁ = i₃
    · by_cases hi14 : i₁ = i₄
      · have hsub12 : ({w₁, w₂} : Finset (Fin d → Fin q)) ⊆ {w₁, w₂, w₃, w₄} := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        obtain ⟨B, hB, hWB⟩ := hW hsub12
        obtain ⟨v, rfl⟩ := mem_neighborFamily.mp hB
        have hw_iff := Finset.ext_iff.mp hWB
        have hv1 : (uniformHammingGraph d q).Adj v w₁ :=
          (mem_neighborFinset _ v w₁).mp (Finset.mem_inter.mp ((hw_iff w₁).mpr (by simp))).2
        have hv2 : (uniformHammingGraph d q).Adj v w₂ :=
          (mem_neighborFinset _ v w₂).mp (Finset.mem_inter.mp ((hw_iff w₂).mpr (by simp))).2
        have hnv3 : ¬ (uniformHammingGraph d q).Adj v w₃ := fun hadj ↦ by
          have hmem := (hw_iff w₃).mp
            (Finset.mem_inter.mpr ⟨by simp, (mem_neighborFinset _ v w₃).mpr hadj⟩)
          simp [h13.symm, h23.symm] at hmem
        have hnv4 : ¬ (uniformHammingGraph d q).Adj v w₄ := fun hadj ↦ by
          have hmem := (hw_iff w₄).mp
            (Finset.mem_inter.mpr ⟨by simp, (mem_neighborFinset _ v w₄).mpr hadj⟩)
          simp [h14.symm, h24.symm] at hmem
        have hoff := common_neighbor_same_coord ha12 (hw1_eq ▸ hv1) (hi12 ▸ hw2_eq ▸ hv2)
        have hvi3 : v i₁ = a₃ := by_contra fun hne ↦ hnv3 (uniformHammingGraph_adj.mpr
          ⟨i₁, by simpa [hw3_eq, ← hi13] using hne, fun k hk ↦ by
            simp [hw3_eq, ← hi13, hk, hoff k hk]⟩)
        have hvi4 : v i₁ = a₄ := by_contra fun hne ↦ hnv4 (uniformHammingGraph_adj.mpr
          ⟨i₁, by simpa [hw4_eq, ← hi14] using hne, fun k hk ↦ by
            simp [hw4_eq, ← hi14, hk, hoff k hk]⟩)
        exact h34 (by rw [hw3_eq, hw4_eq, ← hi13, ← hi14, ← hvi3, hvi4])
      · exact not_shatters_of_unique_common_neighbor hW (x := w₁) (y := w₂) (z := w₄) (w := w₃)
          (by simp) (by simp) (by simp) (by simp) (by simp [h13.symm, h23.symm, h34])
          (hadj_u₀ w₃ (by simp)) fun v hv1 hv2 hv4 ↦
            eq_of_common_neighbor_two_same_one_diff ha12 (Ne.symm hi14) ha4
              (hw1_eq ▸ hv1) (hi12 ▸ hw2_eq ▸ hv2) (hw4_eq ▸ hv4)
    · exact not_shatters_of_unique_common_neighbor hW (x := w₁) (y := w₂) (z := w₃) (w := w₄)
        (by simp) (by simp) (by simp) (by simp) (by simp [h14.symm, h24.symm, h34.symm])
        (hadj_u₀ w₄ (by simp)) fun v hv1 hv2 hv3 ↦
          eq_of_common_neighbor_two_same_one_diff ha12 (Ne.symm hi13) ha3
            (hw1_eq ▸ hv1) (hi12 ▸ hw2_eq ▸ hv2) (hw3_eq ▸ hv3)
  · by_cases hi13 : i₁ = i₃
    · have ha13 : a₁ ≠ a₃ := fun h ↦ h13 (by rw [hw1_eq, hw3_eq, hi13, h])
      exact not_shatters_of_unique_common_neighbor hW (x := w₁) (y := w₃) (z := w₂) (w := w₄)
        (by simp) (by simp) (by simp) (by simp) (by simp [h14.symm, h34.symm, h24.symm])
        (hadj_u₀ w₄ (by simp)) fun v hv1 hv3 hv2 ↦
          eq_of_common_neighbor_two_same_one_diff ha13 (Ne.symm hi12) ha2
            (hw1_eq ▸ hv1) (hi13 ▸ hw3_eq ▸ hv3) (hw2_eq ▸ hv2)
    · by_cases hi23 : i₂ = i₃
      · have ha23 : a₂ ≠ a₃ := fun h ↦ h23 (by rw [hw2_eq, hw3_eq, hi23, h])
        exact not_shatters_of_unique_common_neighbor hW (x := w₂) (y := w₃) (z := w₁) (w := w₄)
          (by simp) (by simp) (by simp) (by simp) (by simp [h24.symm, h34.symm, h14.symm])
          (hadj_u₀ w₄ (by simp)) fun v hv2 hv3 hv1 ↦
            eq_of_common_neighbor_two_same_one_diff ha23 hi12 ha1
              (hw2_eq ▸ hv2) (hi23 ▸ hw3_eq ▸ hv3) (hw1_eq ▸ hv1)
      · exact not_shatters_of_unique_common_neighbor hW (x := w₁) (y := w₂) (z := w₃) (w := w₄)
          (by simp) (by simp) (by simp) (by simp) (by simp [h14.symm, h24.symm, h34.symm])
          (hadj_u₀ w₄ (by simp)) fun v hv1 hv2 hv3 ↦
            eq_of_common_neighbor_three_diff_coords hi12 hi13 hi23 ha1 ha2 ha3
              (hw1_eq ▸ hv1) (hw2_eq ▸ hv2) (hw3_eq ▸ hv3)

/-- Every induced subgraph of `SimpleGraph.uniformHammingGraph d q` has VC-dimension at most `3`. -/
theorem vcDim_induce_uniformHammingGraph_le_three (d q : ℕ) (U : Finset (Fin d → Fin q)) :
    ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim ≤ 3 :=
  (vcDim_induce_le_vcDim (uniformHammingGraph d q) U).trans (vcDim_uniformHammingGraph_le_three d q)

end UpperBound

/-! ### 3. Rectilinear Lines, 2D Rows and Columns, and Rectangles -/

section LinesAndRectangles

/-- The rectilinear coordinate line through `base : Fin d → Fin q` along coordinate `i : Fin d`. -/
def hammingLine {d q : ℕ} (i : Fin d) (base : Fin d → Fin q) : Finset (Fin d → Fin q) :=
  Finset.univ.image fun a : Fin q ↦ Function.update base i a

/-- Definitional expansion of `hammingLine`. -/
theorem hammingLine_def {d q : ℕ} (i : Fin d) (base : Fin d → Fin q) :
    hammingLine i base = Finset.univ.image fun a : Fin q ↦ Function.update base i a := rfl

@[simp, grind =]
theorem mem_hammingLine {d q : ℕ} {i : Fin d} {base y : Fin d → Fin q} :
    y ∈ hammingLine i base ↔ ∀ j, j ≠ i → y j = base j := by
  rw [hammingLine_def, Finset.mem_image]
  refine ⟨fun ⟨a, _, hya⟩ j hj ↦ by rw [← hya, Function.update_of_ne hj],
    fun h ↦ ⟨y i, Finset.mem_univ _, funext fun j ↦ ?_⟩⟩
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, h j hji]

@[simp]
theorem card_hammingLine {d q : ℕ} (i : Fin d) (base : Fin d → Fin q) :
    #(hammingLine i base) = q := by
  rw [hammingLine_def, Finset.card_image_of_injective _ (Function.update_injective base i),
    Finset.card_univ, Fintype.card_fin]

/-- Distinct vertices on the same rectilinear line are adjacent in `uniformHammingGraph d q`. -/
theorem adj_of_mem_hammingLine {d q : ℕ} {i : Fin d} {base x y : Fin d → Fin q}
    (hx : x ∈ hammingLine i base) (hy : y ∈ hammingLine i base) (hne : x ≠ y) :
    (uniformHammingGraph d q).Adj x y := by
  rw [mem_hammingLine] at hx hy
  have hxi : x i ≠ y i := fun hEq ↦ hne (funext fun j ↦
    if hji : j = i then hji ▸ hEq else (hx j hji).trans (hy j hji).symm)
  exact uniformHammingGraph_adj.mpr ⟨i, hxi, fun j hj ↦ (hx j hj).trans (hy j hj).symm⟩

/-- Replacing `base` by any member `x ∈ hammingLine i base` yields the same rectilinear line. -/
theorem hammingLine_eq_of_mem {d q : ℕ} {i : Fin d} {base x : Fin d → Fin q}
    (hx : x ∈ hammingLine i base) : hammingLine i x = hammingLine i base := by
  rw [mem_hammingLine] at hx
  ext y; simp only [mem_hammingLine]
  exact forall₂_congr fun j hj ↦ by rw [hx j hj]

/-- If `z` is adjacent in $H(d, q)$ to two distinct points `x, y` on `hammingLine i base`, then
`z` also lies on `hammingLine i base`. -/
theorem mem_hammingLine_of_adj_pair {d q : ℕ} {i : Fin d} {base x y z : Fin d → Fin q}
    (hx : x ∈ hammingLine i base) (hy : y ∈ hammingLine i base) (hne : x ≠ y)
    (hzx : (uniformHammingGraph d q).Adj z x) (hzy : (uniformHammingGraph d q).Adj z y) :
    z ∈ hammingLine i base := by
  have hx_upd : x = Function.update base i (x i) := funext fun j ↦ by
    by_cases hji : j = i <;> simp [hji, mem_hammingLine.mp hx j]
  have hy_upd : y = Function.update base i (y i) := funext fun j ↦ by
    by_cases hji : j = i <;> simp [hji, mem_hammingLine.mp hy j]
  have hxy_i : x i ≠ y i := fun hEq ↦ hne (by rw [hx_upd, hy_upd, hEq])
  exact mem_hammingLine.mpr (common_neighbor_same_coord hxy_i (hx_upd ▸ hzx) (hy_upd ▸ hzy))

/-- Two rectilinear lines along distinct coordinate directions intersect in at most one vertex. -/
theorem card_hammingLine_inter_le_one_of_ne {d q : ℕ} {i j : Fin d} (hij : i ≠ j)
    (base₁ base₂ : Fin d → Fin q) : #(hammingLine i base₁ ∩ hammingLine j base₂) ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy ↦ funext fun k ↦ ?_
  rw [Finset.mem_inter, mem_hammingLine, mem_hammingLine] at hx hy
  exact if hki : k = i then (hx.2 k (hki ▸ hij)).trans (hy.2 k (hki ▸ hij)).symm
    else (hx.1 k hki).trans (hy.1 k hki).symm

/-- **Line pigeonhole principle on $H(d, q)$**: for `k * q ^ (d - 1) + 1 ≤ #U`, every coordinate
direction `i : Fin d` admits a rectilinear line containing at least `k + 1` points of `U`. -/
theorem exists_hammingLine_card_inter_ge {d q k : ℕ}
    {U : Finset (Fin d → Fin q)} (hU : k * q ^ (d - 1) + 1 ≤ #U) (i : Fin d) :
    ∃ base : Fin d → Fin q, k + 1 ≤ #(U ∩ hammingLine i base) := by
  let proj : (Fin d → Fin q) → ({j : Fin d // j ≠ i} → Fin q) := fun x j ↦ x j.1
  have hcard_compl : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    simp [Fintype.card_subtype_compl]
  have hcard_proj : Fintype.card ({j : Fin d // j ≠ i} → Fin q) = q ^ (d - 1) := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard_compl]
  have hex : ∃ p : {j : Fin d // j ≠ i} → Fin q, k + 1 ≤ #(U.filter fun x ↦ proj x = p) := by
    by_contra hall; push Not at hall
    have hsum : #U = ∑ p ∈ (Finset.univ : Finset ({j : Fin d // j ≠ i} → Fin q)),
        #(U.filter fun x ↦ proj x = p) :=
      Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_univ (proj x)
    have hle : #U ≤ k * q ^ (d - 1) := calc
      #U = ∑ p ∈ Finset.univ, #(U.filter fun x ↦ proj x = p) := hsum
      _ ≤ ∑ _p ∈ (Finset.univ : Finset ({j : Fin d // j ≠ i} → Fin q)), k :=
        Finset.sum_le_sum fun p _ ↦ Nat.lt_succ_iff.mp (hall p)
      _ = k * q ^ (d - 1) := by simp [hcard_proj, mul_comm]
    omega
  obtain ⟨p, hp⟩ := hex
  obtain ⟨base, hbase⟩ := Finset.card_pos.mp (by omega : 0 < #(U.filter fun x ↦ proj x = p))
  have hp_eq : proj base = p := (Finset.mem_filter.mp hbase).2
  refine ⟨base, ?_⟩
  have hEq : (U.filter fun x ↦ proj x = p) = U ∩ hammingLine i base := by
    ext x; simp only [Finset.mem_filter, Finset.mem_inter, mem_hammingLine, ← hp_eq]
    exact and_congr_right fun _ ↦ ⟨fun h j hj ↦ congrFun h ⟨j, hj⟩,
      fun h ↦ funext fun ⟨j, hj⟩ ↦ h j hj⟩
  rwa [← hEq]

/-- Row `r : Fin q` in the 2D grid `Fin 2 → Fin q`, consisting of all `x` with `x 0 = r`. -/
def hammingRow {q : ℕ} (r : Fin q) : Finset (Fin 2 → Fin q) :=
  Finset.univ.filter fun x ↦ x 0 = r

/-- Column `c : Fin q` in the 2D grid `Fin 2 → Fin q`, consisting of all `x` with `x 1 = c`. -/
def hammingCol {q : ℕ} (c : Fin q) : Finset (Fin 2 → Fin q) :=
  Finset.univ.filter fun x ↦ x 1 = c

/-- Definitional expansion of `hammingRow`. -/
theorem hammingRow_def {q : ℕ} (r : Fin q) : hammingRow r = Finset.univ.filter fun x ↦ x 0 = r :=
  rfl

/-- Definitional expansion of `hammingCol`. -/
theorem hammingCol_def {q : ℕ} (c : Fin q) : hammingCol c = Finset.univ.filter fun x ↦ x 1 = c :=
  rfl

@[simp, grind =]
theorem mem_hammingRow {q : ℕ} {r : Fin q} {x : Fin 2 → Fin q} : x ∈ hammingRow r ↔ x 0 = r := by
  simp [hammingRow_def]

@[simp, grind =]
theorem mem_hammingCol {q : ℕ} {c : Fin q} {x : Fin 2 → Fin q} : x ∈ hammingCol c ↔ x 1 = c := by
  simp [hammingCol_def]

/-- Varying coordinate `0` in `Fin 2 → Fin q` yields the column `hammingCol (base 1)`. -/
theorem hammingLine_zero_eq_hammingCol {q : ℕ} (base : Fin 2 → Fin q) :
    hammingLine 0 base = hammingCol (base 1) := by
  ext x; simp only [mem_hammingLine, mem_hammingCol]
  exact ⟨fun h ↦ h 1 (by decide), fun h j hj ↦ by fin_cases j <;> simp_all⟩

/-- Varying coordinate `1` in `Fin 2 → Fin q` yields the row `hammingRow (base 0)`. -/
theorem hammingLine_one_eq_hammingRow {q : ℕ} (base : Fin 2 → Fin q) :
    hammingLine 1 base = hammingRow (base 0) := by
  ext x; simp only [mem_hammingLine, mem_hammingRow]
  exact ⟨fun h ↦ h 0 (by decide), fun h j hj ↦ by fin_cases j <;> simp_all⟩

@[simp]
theorem card_hammingRow {q : ℕ} (r : Fin q) : #(hammingRow r) = q := by
  rw [← hammingLine_one_eq_hammingRow (fun _ ↦ r), card_hammingLine]

@[simp]
theorem card_hammingCol {q : ℕ} (c : Fin q) : #(hammingCol c) = q := by
  rw [← hammingLine_zero_eq_hammingCol (fun _ ↦ c), card_hammingLine]

@[simp]
theorem hammingRow_inter_hammingCol {q : ℕ} (r c : Fin q) :
    hammingRow r ∩ hammingCol c = {![r, c]} := by
  ext x; simp only [Finset.mem_inter, mem_hammingRow, mem_hammingCol, Finset.mem_singleton]
  exact ⟨fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption, fun h ↦ by subst h; simp⟩

/-- Partitioning a subset `U : Finset (Fin 2 → Fin q)` across all `q` rows sums to `#U`. -/
theorem sum_card_inter_hammingRow {q : ℕ} (U : Finset (Fin 2 → Fin q)) :
    ∑ r : Fin q, #(U ∩ hammingRow r) = #U := by
  simp_rw [show ∀ r : Fin q, U ∩ hammingRow r = U.filter fun x ↦ x 0 = r from fun r ↦ by ext; simp]
  exact (Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_univ (x 0)).symm

/-- Partitioning a subset `U : Finset (Fin 2 → Fin q)` across all `q` columns sums to `#U`. -/
theorem sum_card_inter_hammingCol {q : ℕ} (U : Finset (Fin 2 → Fin q)) :
    ∑ c : Fin q, #(U ∩ hammingCol c) = #U := by
  simp_rw [show ∀ c : Fin q, U ∩ hammingCol c = U.filter fun x ↦ x 1 = c from fun c ↦ by ext; simp]
  exact (Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_univ (x 1)).symm

/-- A finite subset `R : Finset (Fin d → Fin q)` is a *Hamming rectangle* if there exist two
distinct coordinates `i ≠ j`, a base word `base`, and pairs of distinct values `a₁ ≠ a₂` and
`b₁ ≠ b₂` such that `R` consists of the four corners updating `i` to `{a₁, a₂}` and `j` to
`{b₁, b₂}`. -/
def IsHammingRectangle {d q : ℕ} (R : Finset (Fin d → Fin q)) : Prop :=
  ∃ (i j : Fin d) (base : Fin d → Fin q) (a₁ a₂ b₁ b₂ : Fin q),
    i ≠ j ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
      R = {Function.update (Function.update base i a₁) j b₁,
           Function.update (Function.update base i a₁) j b₂,
           Function.update (Function.update base i a₂) j b₁,
           Function.update (Function.update base i a₂) j b₂}

/-- Definitional expansion of `IsHammingRectangle`. -/
theorem isHammingRectangle_def {d q : ℕ} (R : Finset (Fin d → Fin q)) :
    IsHammingRectangle R =
      ∃ (i j : Fin d) (base : Fin d → Fin q) (a₁ a₂ b₁ b₂ : Fin q),
        i ≠ j ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
          R = {Function.update (Function.update base i a₁) j b₁,
               Function.update (Function.update base i a₁) j b₂,
               Function.update (Function.update base i a₂) j b₁,
               Function.update (Function.update base i a₂) j b₂} := rfl

@[simp, grind =]
theorem isHammingRectangle_iff {d q : ℕ} {R : Finset (Fin d → Fin q)} :
    IsHammingRectangle R ↔
      ∃ (i j : Fin d) (base : Fin d → Fin q) (a₁ a₂ b₁ b₂ : Fin q),
        i ≠ j ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
          R = {Function.update (Function.update base i a₁) j b₁,
               Function.update (Function.update base i a₁) j b₂,
               Function.update (Function.update base i a₂) j b₁,
               Function.update (Function.update base i a₂) j b₂} := Iff.rfl

/-- Every Hamming rectangle has cardinality `4`. -/
theorem IsHammingRectangle.card_eq_four {d q : ℕ} {R : Finset (Fin d → Fin q)}
    (hR : IsHammingRectangle R) : #R = 4 := by
  obtain ⟨i, j, base, a₁, a₂, b₁, b₂, hij, ha, hb, rfl⟩ := hR
  let p₁₁ := Function.update (Function.update base i a₁) j b₁
  let p₁₂ := Function.update (Function.update base i a₁) j b₂
  let p₂₁ := Function.update (Function.update base i a₂) j b₁
  let p₂₂ := Function.update (Function.update base i a₂) j b₂
  have hp11_12 : p₁₁ ≠ p₁₂ := fun h ↦ hb (by simpa [p₁₁, p₁₂] using congrFun h j)
  have hp11_21 : p₁₁ ≠ p₂₁ := fun h ↦ ha (by simpa [p₁₁, p₂₁, hij] using congrFun h i)
  have hp11_22 : p₁₁ ≠ p₂₂ := fun h ↦ ha (by simpa [p₁₁, p₂₂, hij] using congrFun h i)
  have hp12_21 : p₁₂ ≠ p₂₁ := fun h ↦ ha (by simpa [p₁₂, p₂₁, hij] using congrFun h i)
  have hp12_22 : p₁₂ ≠ p₂₂ := fun h ↦ ha (by simpa [p₁₂, p₂₂, hij] using congrFun h i)
  have hp21_22 : p₂₁ ≠ p₂₂ := fun h ↦ hb (by simpa [p₂₁, p₂₂] using congrFun h j)
  change #({p₁₁, p₁₂, p₂₁, p₂₂} : Finset (Fin d → Fin q)) = 4
  rw [Finset.card_insert_of_notMem (by simp [hp11_12, hp11_21, hp11_22]),
    Finset.card_insert_of_notMem (by simp [hp12_21, hp12_22]), Finset.card_pair hp21_22]

/-- Positive benchmark check: `{(1, 1, 3, 8), (1, 4, 3, 8), (1, 1, 6, 8), (1, 4, 6, 8)}` in
`Fin 4 → Fin 9` forms a Hamming rectangle. -/
theorem isHammingRectangle_paperExample :
    IsHammingRectangle
      ({![1, 1, 3, 8], ![1, 4, 3, 8], ![1, 1, 6, 8], ![1, 4, 6, 8]} : Finset (Fin 4 → Fin 9)) := by
  refine ⟨2, 1, ![1, 1, 3, 8], 3, 6, 1, 4, by decide, by decide, by decide, ?_⟩
  have h1 : Function.update (Function.update (![1, 1, 3, 8] : Fin 4 → Fin 9) 2 3) 1 1 =
      ![1, 1, 3, 8] := by ext k; fin_cases k <;> rfl
  have h2 : Function.update (Function.update (![1, 1, 3, 8] : Fin 4 → Fin 9) 2 3) 1 4 =
      ![1, 4, 3, 8] := by ext k; fin_cases k <;> rfl
  have h3 : Function.update (Function.update (![1, 1, 3, 8] : Fin 4 → Fin 9) 2 6) 1 1 =
      ![1, 1, 6, 8] := by ext k; fin_cases k <;> rfl
  have h4 : Function.update (Function.update (![1, 1, 3, 8] : Fin 4 → Fin 9) 2 6) 1 4 =
      ![1, 4, 6, 8] := by ext k; fin_cases k <;> rfl
  rw [h1, h2, h3, h4]

/-- Negative benchmark check: four collinear points in `Fin 4 → Fin 9` do not form a rectangle. -/
theorem not_isHammingRectangle_collinearExample :
    ¬ IsHammingRectangle
      ({![1, 1, 3, 8], ![1, 2, 3, 8], ![1, 4, 3, 8], ![1, 5, 3, 8]} : Finset (Fin 4 → Fin 9)) := by
  rintro ⟨i, j, base, a₁, a₂, b₁, b₂, hij, ha, hb, hEq⟩
  let S : Finset (Fin 4 → Fin 9) := {![1, 1, 3, 8], ![1, 2, 3, 8], ![1, 4, 3, 8], ![1, 5, 3, 8]}
  let p₁₁ := Function.update (Function.update base i a₁) j b₁
  let p₂₂ := Function.update (Function.update base i a₂) j b₂
  have hp11 : p₁₁ ∈ S := by dsimp only [S]; rw [hEq]; simp [p₁₁]
  have hp22 : p₂₂ ∈ S := by dsimp only [S]; rw [hEq]; simp [p₂₂]
  have hoff1 : ∀ x ∈ S, ∀ k : Fin 4, k ≠ 1 → x k = (![1, 1, 3, 8] : Fin 4 → Fin 9) k := by
    intro x hx k hk; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> fin_cases k <;> simp_all
  have hne_i : p₁₁ i ≠ p₂₂ i := by simpa [p₁₁, p₂₂, hij] using ha
  have hne_j : p₁₁ j ≠ p₂₂ j := by simpa [p₁₁, p₂₂] using hb
  have hi1 : i = 1 :=
    by_contra fun hi ↦ hne_i ((hoff1 p₁₁ hp11 i hi).trans (hoff1 p₂₂ hp22 i hi).symm)
  have hj1 : j = 1 :=
    by_contra fun hj ↦ hne_j ((hoff1 p₁₁ hp11 j hj).trans (hoff1 p₂₂ hp22 j hj).symm)
  exact hij (hi1.trans hj1.symm)

end LinesAndRectangles

/-! ### 4. Generalized Distance-`t` Hamming Graph $H(d, q, t)$ and 2-Plane Slice Pigeonhole -/

section DistGraphAndPlaneSlices

/-- The generalized uniform $q$-ary distance-`t` Hamming graph $H(d, q, t)$ on `Fin d → Fin q`,
in which two distinct words are adjacent if and only if they differ in `t` coordinates. -/
def uniformHammingDistGraph (d q t : ℕ) : SimpleGraph (Fin d → Fin q) where
  Adj x y := x ≠ y ∧ hammingDist x y = t
  symm := ⟨fun _ _ ⟨hne, hd⟩ ↦ ⟨hne.symm, by rwa [hammingDist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidable adjacency instance for `uniformHammingDistGraph d q t`. -/
instance instDecidableRelUniformHammingDistGraphAdj (d q t : ℕ) :
    DecidableRel (uniformHammingDistGraph d q t).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ hammingDist x y = t))

/-- Definitional expansion of `uniformHammingDistGraph`. -/
theorem uniformHammingDistGraph_def (d q t : ℕ) :
    uniformHammingDistGraph d q t =
      { Adj := fun x y ↦ x ≠ y ∧ hammingDist x y = t
        symm := ⟨fun _ _ ⟨hne, hd⟩ ↦ ⟨hne.symm, by rwa [hammingDist_comm]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
theorem uniformHammingDistGraph_adj {d q t : ℕ} {x y : Fin d → Fin q} :
    (uniformHammingDistGraph d q t).Adj x y ↔ x ≠ y ∧ hammingDist x y = t := Iff.rfl

/-- When `t ≠ 0`, adjacency in `uniformHammingDistGraph d q t` is `hammingDist x y = t`. -/
theorem uniformHammingDistGraph_adj_of_ne_zero {d q t : ℕ} (ht : t ≠ 0) {x y : Fin d → Fin q} :
    (uniformHammingDistGraph d q t).Adj x y ↔ hammingDist x y = t := by
  simp only [uniformHammingDistGraph_adj, and_iff_right_iff_imp]
  rintro hdist rfl; rw [hammingDist_self] at hdist; exact (ht hdist.symm).elim

@[simp]
theorem uniformHammingDistGraph_zero (d q : ℕ) : uniformHammingDistGraph d q 0 = ⊥ := by
  ext x y; simp [hammingDist_eq_zero]

/-- When `d < t`, `uniformHammingDistGraph d q t` has no edges. -/
theorem uniformHammingDistGraph_eq_bot_of_gt {d q t : ℕ} (ht : d < t) :
    uniformHammingDistGraph d q t = ⊥ := by
  ext x y; simp only [uniformHammingDistGraph_adj, bot_adj, iff_false, not_and]
  intro _ hdist
  have hle := (hammingDist_le_card_fintype (x := x) (y := y)).trans_eq (Fintype.card_fin d)
  omega

@[simp]
theorem uniformHammingDistGraph_one (d q : ℕ) :
    uniformHammingDistGraph d q 1 = uniformHammingGraph d q := by
  ext x y
  rw [uniformHammingDistGraph_adj_of_ne_zero one_ne_zero,
    uniformHammingGraph_adj_iff_hammingDist_eq_one]

/-- In dimension `2`, $H(2, q, 2)$ equals the graph complement of $H(2, q)$. -/
theorem uniformHammingDistGraph_two_two_eq_compl (q : ℕ) :
    uniformHammingDistGraph 2 q 2 = (uniformHammingGraph 2 q)ᶜ := by
  ext x y
  rw [uniformHammingDistGraph_adj, compl_adj, uniformHammingGraph_adj_iff_hammingDist_eq_one]
  refine and_congr_right fun hne ↦ ?_
  have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hne
  have hle := (hammingDist_le_card_fintype (x := x) (y := y)).trans_eq (Fintype.card_fin 2)
  omega

/-- The raw distance-`t` neighborhood family `{U.filter (fun v ↦ hammingDist u v = t) | u ∈ U}` on
`U : Finset (Fin d → Fin q)`, capturing the `t = 0` self-loop convention alongside `t ≠ 0`. -/
def hammingDistNeighborFamily (d q t : ℕ) (U : Finset (Fin d → Fin q)) :
    Finset (Finset (Fin d → Fin q)) :=
  U.image fun u ↦ U.filter fun v ↦ hammingDist u v = t

/-- Definitional expansion of `hammingDistNeighborFamily`. -/
theorem hammingDistNeighborFamily_def (d q t : ℕ) (U : Finset (Fin d → Fin q)) :
    hammingDistNeighborFamily d q t U = U.image fun u ↦ U.filter fun v ↦ hammingDist u v = t := rfl

@[simp, grind =]
theorem mem_hammingDistNeighborFamily {d q t : ℕ} {U S : Finset (Fin d → Fin q)} :
    S ∈ hammingDistNeighborFamily d q t U ↔
      ∃ u ∈ U, (U.filter fun v ↦ hammingDist u v = t) = S := Finset.mem_image

/-- For `t ≠ 0`, `hammingDistNeighborFamily d q t U` equals
`induceNeighborFamily (uniformHammingDistGraph d q t) U`. -/
theorem hammingDistNeighborFamily_eq_induceNeighborFamily_of_ne_zero {d q t : ℕ} (ht : t ≠ 0)
    (U : Finset (Fin d → Fin q)) :
    hammingDistNeighborFamily d q t U =
      induceNeighborFamily (uniformHammingDistGraph d q t) U := by
  rw [hammingDistNeighborFamily_def, induceNeighborFamily_def]
  exact Finset.image_congr fun u _ ↦ Finset.filter_congr fun v _ ↦ by
    rw [uniformHammingDistGraph_adj_of_ne_zero ht]

/-- For `t ≠ 0`, the VC-dimension of `hammingDistNeighborFamily d q t U` equals the
induced-subgraph VC-dimension of `uniformHammingDistGraph d q t` on `U`. -/
theorem vcDim_hammingDistNeighborFamily_eq_induce_of_ne_zero {d q t : ℕ} (ht : t ≠ 0)
    (U : Finset (Fin d → Fin q)) :
    (hammingDistNeighborFamily d q t U).vcDim =
      ((uniformHammingDistGraph d q t).induce (U : Set (Fin d → Fin q))).vcDim := by
  rw [hammingDistNeighborFamily_eq_induceNeighborFamily_of_ne_zero ht,
    vcDim_induce_eq_induceNeighborFamily_vcDim]

/-- Graph embedding of $H(2, q, t)$ into $H(d, q, t)$ for `2 ≤ d`, obtained by varying the first
two coordinates and fixing the remaining `d - 2` coordinates to `tail : Fin (d - 2) → Fin q`. -/
def hammingPlaneEmb {d q : ℕ} (t : ℕ) (hd : 2 ≤ d) (tail : Fin (d - 2) → Fin q) :
    uniformHammingDistGraph 2 q t ↪g uniformHammingDistGraph d q t where
  toEmbedding :=
    ⟨fun x i ↦ if hi : i.val < 2 then x ⟨i.val, hi⟩ else tail ⟨i.val - 2, by omega⟩,
      fun x y hxy ↦ funext fun k ↦ by
        simpa only [k.isLt, ↓reduceDIte] using congrFun hxy ⟨k.val, by omega⟩⟩
  map_rel_iff' {x y} := by
    let f : (Fin 2 → Fin q) → (Fin d → Fin q) := fun w i ↦
      if hi : i.val < 2 then w ⟨i.val, hi⟩ else tail ⟨i.val - 2, by omega⟩
    have hinj : Function.Injective f := fun u v huv ↦ funext fun k ↦ by
      simpa only [f, k.isLt, ↓reduceDIte] using congrFun huv ⟨k.val, by omega⟩
    let embIdx : Fin 2 ↪ Fin d := ⟨fun k ↦ ⟨k.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hfilter : (Finset.univ.filter fun i : Fin d ↦ f x i ≠ f y i) =
        (Finset.univ.filter fun k : Fin 2 ↦ x k ≠ y k).map embIdx := by
      ext i; simp only [embIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      by_cases hi : i.val < 2
      · exact ⟨fun h ↦ ⟨⟨i.val, hi⟩, by simpa only [f, hi, ↓reduceDIte] using h, rfl⟩,
          by rintro ⟨k, hk, rfl⟩; change f x ⟨k.val, _⟩ ≠ f y ⟨k.val, _⟩
             simpa only [f, k.isLt, ↓reduceDIte] using hk⟩
      · exact ⟨fun h ↦ by simp only [f, hi, ↓reduceDIte, ne_eq, not_true_eq_false] at h,
          by rintro ⟨k, -, rfl⟩; exact (hi k.isLt).elim⟩
    have hdist : hammingDist (f x) (f y) = hammingDist x y := by
      rw [hammingDist, hfilter, Finset.card_map, hammingDist]
    change (uniformHammingDistGraph d q t).Adj (f x) (f y) ↔ (uniformHammingDistGraph 2 q t).Adj x y
    rw [uniformHammingDistGraph_adj, uniformHammingDistGraph_adj, hinj.ne_iff, hdist]

/-- Definitional evaluation of `hammingPlaneEmb` at coordinate `i : Fin d`. -/
theorem hammingPlaneEmb_apply {d q : ℕ} (t : ℕ) (hd : 2 ≤ d) (tail : Fin (d - 2) → Fin q)
    (x : Fin 2 → Fin q) (i : Fin d) :
    hammingPlaneEmb t hd tail x i =
      if hi : i.val < 2 then x ⟨i.val, hi⟩ else tail ⟨i.val - 2, by omega⟩ := rfl

@[simp]
theorem hammingDist_hammingPlaneEmb {d q : ℕ} (t : ℕ) (hd : 2 ≤ d) (tail : Fin (d - 2) → Fin q)
    (x y : Fin 2 → Fin q) :
    hammingDist (hammingPlaneEmb t hd tail x) (hammingPlaneEmb t hd tail y) = hammingDist x y := by
  let embIdx : Fin 2 ↪ Fin d := ⟨fun k ↦ ⟨k.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hfilter : (Finset.univ.filter fun i : Fin d ↦
        hammingPlaneEmb t hd tail x i ≠ hammingPlaneEmb t hd tail y i) =
      (Finset.univ.filter fun k : Fin 2 ↦ x k ≠ y k).map embIdx := by
    ext i; simp only [embIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    by_cases hi : i.val < 2
    · exact ⟨fun h ↦ ⟨⟨i.val, hi⟩, by simpa only [hammingPlaneEmb_apply, hi, ↓reduceDIte] using h,
        rfl⟩, by
        rintro ⟨k, hk, rfl⟩
        change hammingPlaneEmb t hd tail x ⟨k.val, _⟩ ≠ hammingPlaneEmb t hd tail y ⟨k.val, _⟩
        simpa only [hammingPlaneEmb_apply, k.isLt, ↓reduceDIte] using hk⟩
    · exact ⟨fun h ↦ by simp only [hammingPlaneEmb_apply, hi, ↓reduceDIte, ne_eq,
        not_true_eq_false] at h, by rintro ⟨k, -, rfl⟩; exact (hi k.isLt).elim⟩
  rw [hammingDist, hfilter, Finset.card_map, hammingDist]

/-- **Strict 2-plane slice pigeonhole lemma**: if `2 ≤ d` and `m * q ^ (d - 2) + 1 ≤ #U` for
`U : Finset (Fin d → Fin q)`, then some `2`-dimensional rectilinear plane slice `U₂` of `U` has
`m + 1 ≤ #U₂` and induced distance-`t` VC-dimension at most that of `U`. -/
theorem exists_hammingPlaneSlice_card_gt {d q t m : ℕ} (hd : 2 ≤ d)
    {U : Finset (Fin d → Fin q)} (hU : m * q ^ (d - 2) + 1 ≤ #U) :
    ∃ U₂ : Finset (Fin 2 → Fin q), m + 1 ≤ #U₂ ∧
      ((uniformHammingDistGraph 2 q t).induce (U₂ : Set (Fin 2 → Fin q))).vcDim ≤
        ((uniformHammingDistGraph d q t).induce (U : Set (Fin d → Fin q))).vcDim := by
  let dropTail : (Fin d → Fin q) → (Fin (d - 2) → Fin q) := fun z j ↦ z ⟨j.val + 2, by omega⟩
  have hcard_tail : Fintype.card (Fin (d - 2) → Fin q) = q ^ (d - 2) := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hex : ∃ tail : Fin (d - 2) → Fin q, m + 1 ≤ #(U.filter fun z ↦ dropTail z = tail) := by
    by_contra hall; push Not at hall
    have hsum : #U = ∑ tail ∈ (Finset.univ : Finset (Fin (d - 2) → Fin q)),
        #(U.filter fun z ↦ dropTail z = tail) :=
      Finset.card_eq_sum_card_fiberwise fun z _ ↦ Finset.mem_univ (dropTail z)
    have hle : #U ≤ m * q ^ (d - 2) := calc
      #U = ∑ tail ∈ Finset.univ, #(U.filter fun z ↦ dropTail z = tail) := hsum
      _ ≤ ∑ _tail ∈ (Finset.univ : Finset (Fin (d - 2) → Fin q)), m :=
        Finset.sum_le_sum fun tail _ ↦ Nat.lt_succ_iff.mp (hall tail)
      _ = m * q ^ (d - 2) := by simp [hcard_tail, mul_comm]
    omega
  obtain ⟨tail, htail⟩ := hex
  let emb := hammingPlaneEmb t hd tail
  let U₂ : Finset (Fin 2 → Fin q) := Finset.univ.filter fun x ↦ emb x ∈ U
  have hmap : U₂.map emb.toEmbedding = U.filter fun z ↦ dropTail z = tail := by
    ext z
    simp only [U₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hxU, rfl⟩
      exact ⟨hxU, funext fun j ↦ by simp [emb, hammingPlaneEmb_apply, dropTail]⟩
    · rintro ⟨hzU, rfl⟩
      have hz_eq : emb (fun k ↦ z ⟨k.val, by omega⟩) = z := funext fun i ↦ by
        by_cases hi : i.val < 2
        · simp only [emb, hammingPlaneEmb_apply, hi, ↓reduceDIte]
        · simp only [emb, hammingPlaneEmb_apply, hi, ↓reduceDIte, dropTail]
          exact congrArg z (Fin.ext (show i.val - 2 + 2 = i.val by omega))
      exact ⟨fun k ↦ z ⟨k.val, by omega⟩, hz_eq.symm ▸ hzU, hz_eq⟩
  refine ⟨U₂, by rw [← Finset.card_map emb.toEmbedding, hmap]; exact htail, ?_⟩
  rw [vcDim_induce_map_of_embedding emb U₂]
  exact vcDim_induce_mono _ (hmap ▸ Finset.filter_subset _ U)

/-- **Non-strict 2-plane slice pigeonhole lemma**: if `2 ≤ d`, `1 ≤ q`, `1 ≤ m`, and
`m * q ^ (d - 2) ≤ #U` for `U : Finset (Fin d → Fin q)`, then some `2`-dimensional rectilinear
plane slice `U₂` of `U` has `m ≤ #U₂` and induced distance-`t` VC-dimension at most that of `U`. -/
theorem exists_hammingPlaneSlice_card_ge {d q t m : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) (hm : 1 ≤ m)
    {U : Finset (Fin d → Fin q)} (hU : m * q ^ (d - 2) ≤ #U) :
    ∃ U₂ : Finset (Fin 2 → Fin q), m ≤ #U₂ ∧
      ((uniformHammingDistGraph 2 q t).induce (U₂ : Set (Fin 2 → Fin q))).vcDim ≤
        ((uniformHammingDistGraph d q t).induce (U : Set (Fin d → Fin q))).vcDim := by
  have hpow : 1 ≤ q ^ (d - 2) := Nat.one_le_pow (d - 2) q hq
  have hmul : m * q ^ (d - 2) = (m - 1) * q ^ (d - 2) + q ^ (d - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Nat.add_mul, Nat.one_mul]
  obtain ⟨U₂, hcard, hvc⟩ :=
    exists_hammingPlaneSlice_card_gt (t := t) (m := m - 1) hd (U := U) (by omega)
  exact ⟨U₂, by omega, hvc⟩

end DistGraphAndPlaneSlices

end Papers.arxiv_2505_14641
