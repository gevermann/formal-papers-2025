module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Reiher and Bjarne Schülke, "Minimum degree in simplicial complexes",
arXiv:2501.01294 (v1), https://arxiv.org/abs/2501.01294. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Pairing

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Finite Simplicial Complexes, Minimum Degree, Links, and Mountains

Foundational definitions and combinatorial APIs for finite abstract simplicial complexes, minimum
degree, the extremal threshold function `alpha`, vertex weights, vertex links, and `2`-bounded
downward-closed hypergraphs (`Mountain`), following Section 1 (and the auxiliary mountain setting of
Sections 5–6) of Reiher and Schülke (*Minimum degree in simplicial complexes*,
`arXiv:2501.01294v1`).

## Main declarations

- `Papers.arxiv_2501_01294.FinSimplicialComplex`: non-empty downward-closed finite families of
  finite sets, with `SetLike` membership, `trivial`, `vertices`, `IsTrivial`, `degree`, `minDegree`,
  injective image `map`, `union` (`∪`), `disjointCopies`, `weight`, `link`, and the bundled
  equivalence `equivFinitePreAbstractSimplicialComplex` with finite Mathlib
  `PreAbstractSimplicialComplex`es.
- `Papers.arxiv_2501_01294.admissibleSet`: the set of real ratios `a` forcing `𝒮.minDegree ≤ d`
  whenever `#𝒮.edges ≤ a * #𝒮.vertices` (with type-polymorphic characterization
  `Papers.arxiv_2501_01294.mem_admissibleSet_iff_forall_type`).
- `Papers.arxiv_2501_01294.alpha`: the extremal threshold `sSup (admissibleSet d)`.
- `Papers.arxiv_2501_01294.Mountain`: downward-closed finite families of sets of size at least
  `2`, with `SetLike` membership, `empty`, `degree`, `weight`, `eraseMaximal`, `link`, and the
  conversion `FinSimplicialComplex.toMountain`.

## Source correspondence

- `main.tex`, Section 1 (`\label{sec:intro}`, lines 514–534):
  `FinSimplicialComplex`, `FinSimplicialComplex.vertices`, `FinSimplicialComplex.IsTrivial`,
  `FinSimplicialComplex.degree`, `FinSimplicialComplex.minDegree`, `admissibleSet`, `alpha`.
- Section 3, Section 5,
  and Section 6: `FinSimplicialComplex.weight`,
  `FinSimplicialComplex.card_edges_eq_one_add_sum_weight`, `FinSimplicialComplex.link`,
  `Mountain`, `FinSimplicialComplex.toMountain`, `Mountain.link`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2501_01294

universe u

private lemma injOn_erase {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (x : α) :
    Set.InjOn (fun F : Finset α ↦ F.erase x) ↑(E.filter (x ∈ ·)) := by
  intro F₁ hF₁ F₂ hF₂ hEq
  rw [Finset.mem_coe, Finset.mem_filter] at hF₁ hF₂
  dsimp only at hEq
  rw [← Finset.insert_erase hF₁.2, hEq, Finset.insert_erase hF₂.2]

private lemma image_eq_image_of_injOn {α β : Type*} [DecidableEq β]
    {f : α → β} {V S₁ S₂ : Finset α} (hf : Set.InjOn f V)
    (h1 : S₁ ⊆ V) (h2 : S₂ ⊆ V) (heq : S₁.image f = S₂.image f) : S₁ = S₂ := by
  ext x
  constructor
  · intro hx
    have hmem : f x ∈ S₂.image f := heq ▸ Finset.mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
    rwa [← hf (h2 hy) (h1 hx) hyx]
  · intro hx
    have hmem : f x ∈ S₁.image f := heq.symm ▸ Finset.mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
    rwa [← hf (h1 hy) (h2 hx) hyx]

section SimplicialComplex

/-- A finite abstract simplicial complex on vertex type `α`: a non-empty finite collection of finite
sets (`edges`) that is closed under taking subsets (hence contains `∅`). -/
@[ext]
structure FinSimplicialComplex (α : Type*) where
  /-- The finite set of edges (faces) of the simplicial complex. -/
  edges : Finset (Finset α)
  /-- A simplicial complex is non-empty. -/
  nonempty : edges.Nonempty
  /-- Any subset of an edge is an edge. -/
  down_closed : ∀ ⦃S S' : Finset α⦄, S ∈ edges → S' ⊆ S → S' ∈ edges

namespace FinSimplicialComplex

variable {α β : Type*}

/-- `SetLike` membership of edges in a finite simplicial complex. -/
instance : SetLike (FinSimplicialComplex α) (Finset α) where
  coe 𝒮 := 𝒮.edges
  coe_injective _ _ h := by
    rwa [FinSimplicialComplex.ext_iff, ← Finset.coe_inj]

/-- Membership in `𝒮.edges` coincides with `SetLike` membership in `𝒮`. -/
@[simp, grind =]
theorem mem_edges_iff {𝒮 : FinSimplicialComplex α} {S : Finset α} :
    S ∈ 𝒮.edges ↔ S ∈ 𝒮 :=
  Iff.rfl

/-- Membership in `FinSimplicialComplex.mk`. -/
@[simp]
theorem mem_mk {edges : Finset (Finset α)} {hne : edges.Nonempty}
    {hdown : ∀ ⦃S S' : Finset α⦄, S ∈ edges → S' ⊆ S → S' ∈ edges} {S : Finset α} :
    S ∈ mk edges hne hdown ↔ S ∈ edges :=
  Iff.rfl

/-- Downward closure in terms of `SetLike` membership. -/
theorem mem_of_subset {𝒮 : FinSimplicialComplex α} {S S' : Finset α}
    (hS : S ∈ 𝒮) (hsub : S' ⊆ S) : S' ∈ 𝒮 :=
  𝒮.down_closed hS hsub

/-- Every simplicial complex contains the empty set `∅`. -/
theorem empty_mem (𝒮 : FinSimplicialComplex α) : ∅ ∈ 𝒮.edges := by
  obtain ⟨S, hS⟩ := 𝒮.nonempty
  exact 𝒮.down_closed hS (Finset.empty_subset S)

/-- Every simplicial complex contains the empty set `∅` (in `SetLike` form). -/
@[simp]
theorem empty_mem_self (𝒮 : FinSimplicialComplex α) : (∅ : Finset α) ∈ 𝒮 :=
  𝒮.empty_mem

/-- Every element of an edge forms a singleton edge. -/
theorem singleton_mem_of_mem {𝒮 : FinSimplicialComplex α} {F : Finset α} {x : α}
    (hF : F ∈ 𝒮.edges) (hx : x ∈ F) : {x} ∈ 𝒮.edges :=
  𝒮.down_closed hF (Finset.singleton_subset_iff.mpr hx)

/-- Every simplicial complex has at least one edge. -/
theorem one_le_card_edges (𝒮 : FinSimplicialComplex α) : 1 ≤ #𝒮.edges :=
  Finset.card_pos.mpr 𝒮.nonempty

/-- The trivial simplicial complex `{∅}`. -/
def trivial : FinSimplicialComplex α where
  edges := {∅}
  nonempty := Finset.singleton_nonempty ∅
  down_closed _ _ hS hsub := by
    rw [Finset.mem_singleton] at hS ⊢
    subst hS
    exact Finset.subset_empty.mp hsub

/-- Edges of the trivial complex. -/
@[simp]
theorem edges_trivial : (trivial : FinSimplicialComplex α).edges = {∅} :=
  rfl

/-- Membership characterization for the trivial complex. -/
@[simp]
theorem mem_trivial_iff {S : Finset α} :
    S ∈ (trivial : FinSimplicialComplex α) ↔ S = ∅ :=
  Finset.mem_singleton

/-- The vertex set `V(𝒮) = ⋃_{S ∈ 𝒮} S` of a simplicial complex `𝒮`. -/
def vertices [DecidableEq α] (𝒮 : FinSimplicialComplex α) : Finset α :=
  𝒮.edges.biUnion id

/-- Definitional unfolding of `FinSimplicialComplex.vertices`. -/
theorem vertices_def [DecidableEq α] (𝒮 : FinSimplicialComplex α) :
    𝒮.vertices = 𝒮.edges.biUnion id :=
  rfl

/-- A point belongs to `𝒮.vertices` iff it lies in some edge of `𝒮`. -/
@[simp, grind =]
theorem mem_vertices_iff [DecidableEq α] {𝒮 : FinSimplicialComplex α} {x : α} :
    x ∈ 𝒮.vertices ↔ ∃ F ∈ 𝒮, x ∈ F := by
  simp [vertices_def]

/-- A singleton `{x}` is an edge of `𝒮` iff `x ∈ 𝒮.vertices`. -/
theorem singleton_mem_iff_mem_vertices [DecidableEq α] {𝒮 : FinSimplicialComplex α} {x : α} :
    {x} ∈ 𝒮.edges ↔ x ∈ 𝒮.vertices := by
  rw [mem_edges_iff, mem_vertices_iff]
  constructor
  · intro hx
    exact ⟨{x}, hx, Finset.mem_singleton_self x⟩
  · rintro ⟨F, hF, hx⟩
    exact 𝒮.singleton_mem_of_mem hF hx

/-- Every edge of `𝒮` is a subset of `𝒮.vertices`. -/
theorem subset_vertices_of_mem [DecidableEq α] {𝒮 : FinSimplicialComplex α} {F : Finset α}
    (hF : F ∈ 𝒮.edges) : F ⊆ 𝒮.vertices := by
  intro x hx
  exact mem_vertices_iff.mpr ⟨F, hF, hx⟩

/-- A simplicial complex has at least `#𝒮.vertices + 1` edges (the empty set and all vertex
singletons). -/
theorem card_vertices_add_one_le_card_edges [DecidableEq α] (𝒮 : FinSimplicialComplex α) :
    #𝒮.vertices + 1 ≤ #𝒮.edges := by
  have hsub : insert ∅ (𝒮.vertices.image (fun x ↦ ({x} : Finset α))) ⊆ 𝒮.edges := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact 𝒮.empty_mem
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
      exact singleton_mem_iff_mem_vertices.mpr hx
  have hnot : (∅ : Finset α) ∉ 𝒮.vertices.image (fun x ↦ ({x} : Finset α)) := by
    simp
  have hcard : #(insert ∅ (𝒮.vertices.image (fun x ↦ ({x} : Finset α)))) = #𝒮.vertices + 1 := by
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ Finset.singleton_injective]
  exact hcard ▸ Finset.card_le_card hsub

@[simp]
theorem vertices_trivial [DecidableEq α] :
    (trivial : FinSimplicialComplex α).vertices = ∅ := by
  ext x
  simp

/-- A simplicial complex is trivial if its only edge is `∅`. -/
def IsTrivial (𝒮 : FinSimplicialComplex α) : Prop :=
  𝒮.edges = {∅}

/-- Definitional unfolding of `FinSimplicialComplex.IsTrivial`. -/
theorem isTrivial_def (𝒮 : FinSimplicialComplex α) :
    𝒮.IsTrivial ↔ 𝒮.edges = {∅} :=
  Iff.rfl

/-- The complex `FinSimplicialComplex.trivial` is trivial. -/
theorem isTrivial_trivial : (trivial : FinSimplicialComplex α).IsTrivial :=
  rfl

/-- A simplicial complex is trivial iff its vertex set is empty. -/
theorem isTrivial_iff_vertices_eq_empty [DecidableEq α] {𝒮 : FinSimplicialComplex α} :
    𝒮.IsTrivial ↔ 𝒮.vertices = ∅ := by
  rw [isTrivial_def]
  constructor
  · intro h
    rw [vertices_def, h]
    simp
  · intro h
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨𝒮.empty_mem, fun F hF ↦ ?_⟩
    have hsub := 𝒮.subset_vertices_of_mem hF
    rw [h] at hsub
    exact Finset.subset_empty.mp hsub

/-- A simplicial complex is non-trivial iff its vertex set is non-empty. -/
theorem not_isTrivial_iff_vertices_nonempty [DecidableEq α] {𝒮 : FinSimplicialComplex α} :
    ¬𝒮.IsTrivial ↔ 𝒮.vertices.Nonempty := by
  rw [isTrivial_iff_vertices_eq_empty, Finset.nonempty_iff_ne_empty]

/-- A simplicial complex is non-trivial iff it has more than one edge. -/
theorem one_lt_card_edges_iff_not_isTrivial (𝒮 : FinSimplicialComplex α) :
    1 < #𝒮.edges ↔ ¬𝒮.IsTrivial := by
  rw [isTrivial_def]
  constructor
  · intro hlt heq
    rw [heq, Finset.card_singleton] at hlt
    omega
  · intro hne
    have h1 := 𝒮.one_le_card_edges
    rcases lt_or_eq_of_le h1 with hlt | h1eq
    · exact hlt
    · exfalso
      apply hne
      obtain ⟨S, hS⟩ := Finset.card_eq_one.mp h1eq.symm
      have hmem : ∅ ∈ 𝒮.edges := 𝒮.empty_mem
      rw [hS, Finset.mem_singleton] at hmem
      rwa [← hmem] at hS

/-- The degree `d(x)` of a vertex `x` in `𝒮`, namely the number of edges of `𝒮` containing `x`. -/
def degree [DecidableEq α] (𝒮 : FinSimplicialComplex α) (x : α) : ℕ :=
  (𝒮.edges.filter (x ∈ ·)).card

/-- Definitional unfolding of `FinSimplicialComplex.degree`. -/
theorem degree_def [DecidableEq α] (𝒮 : FinSimplicialComplex α) (x : α) :
    𝒮.degree x = (𝒮.edges.filter (x ∈ ·)).card :=
  rfl

/-- Every vertex of `𝒮` has positive degree. -/
theorem degree_pos_of_mem_vertices [DecidableEq α] {𝒮 : FinSimplicialComplex α} {x : α}
    (hx : x ∈ 𝒮.vertices) : 0 < 𝒮.degree x := by
  rw [degree_def]
  exact Finset.card_pos.mpr ⟨{x}, Finset.mem_filter.mpr
    ⟨singleton_mem_iff_mem_vertices.mpr hx, Finset.mem_singleton_self x⟩⟩

/-- Any point outside `𝒮.vertices` has degree `0`. -/
theorem degree_eq_zero_of_notMem_vertices [DecidableEq α] {𝒮 : FinSimplicialComplex α} {x : α}
    (hx : x ∉ 𝒮.vertices) : 𝒮.degree x = 0 := by
  rw [degree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F hF hmem
  exact hx (𝒮.subset_vertices_of_mem hF hmem)

/-- A point has positive degree in `𝒮` iff it belongs to `𝒮.vertices`. -/
theorem degree_pos_iff_mem_vertices [DecidableEq α] {𝒮 : FinSimplicialComplex α} {x : α} :
    0 < 𝒮.degree x ↔ x ∈ 𝒮.vertices := by
  constructor
  · intro hpos
    by_contra hx
    rw [degree_eq_zero_of_notMem_vertices hx] at hpos
    omega
  · exact degree_pos_of_mem_vertices

/-- The minimum degree `δ(𝒮) = min {d(x) : x ∈ V(𝒮)}` in `ℕ∞` (evaluating to `⊤` on the trivial
complex `V(𝒮) = ∅`). -/
noncomputable def minDegree [DecidableEq α] (𝒮 : FinSimplicialComplex α) : ℕ∞ :=
  ⨅ x ∈ 𝒮.vertices, (𝒮.degree x : ℕ∞)

/-- Definitional unfolding of `FinSimplicialComplex.minDegree`. -/
theorem minDegree_def [DecidableEq α] (𝒮 : FinSimplicialComplex α) :
    𝒮.minDegree = ⨅ x ∈ 𝒮.vertices, (𝒮.degree x : ℕ∞) :=
  rfl

@[simp]
theorem minDegree_trivial [DecidableEq α] :
    (trivial : FinSimplicialComplex α).minDegree = ⊤ := by
  simp [minDegree_def]

/-- The minimum degree of `𝒮` is `⊤` iff `𝒮.vertices = ∅`. -/
theorem minDegree_eq_top_iff [DecidableEq α] {𝒮 : FinSimplicialComplex α} :
    𝒮.minDegree = ⊤ ↔ 𝒮.vertices = ∅ := by
  rw [minDegree_def]
  constructor
  · intro h
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hle : (⨅ y ∈ 𝒮.vertices, (𝒮.degree y : ℕ∞)) ≤ (𝒮.degree x : ℕ∞) :=
      iInf₂_le x hx
    rw [h, top_le_iff] at hle
    exact ENat.natCast_ne_top _ hle
  · intro h
    rw [h]
    simp

/-- The minimum degree of `𝒮` is finite (`≠ ⊤`) iff `𝒮.vertices` is non-empty. -/
theorem minDegree_ne_top_iff [DecidableEq α] {𝒮 : FinSimplicialComplex α} :
    𝒮.minDegree ≠ ⊤ ↔ 𝒮.vertices.Nonempty := by
  rw [ne_eq, minDegree_eq_top_iff, Finset.nonempty_iff_ne_empty]

/-- Characterization of `(d : ℕ∞) ≤ 𝒮.minDegree`. -/
theorem le_minDegree_iff [DecidableEq α] {𝒮 : FinSimplicialComplex α} {d : ℕ} :
    (d : ℕ∞) ≤ 𝒮.minDegree ↔ ∀ x ∈ 𝒮.vertices, d ≤ 𝒮.degree x := by
  rw [minDegree_def, le_iInf₂_iff]
  simp only [Nat.cast_le]

/-- Characterization of `(d : ℕ∞) < 𝒮.minDegree`. -/
theorem lt_minDegree_iff [DecidableEq α] {𝒮 : FinSimplicialComplex α} {d : ℕ} :
    (d : ℕ∞) < 𝒮.minDegree ↔ ∀ x ∈ 𝒮.vertices, d < 𝒮.degree x := by
  rw [← ENat.natCast_add_one_le_iff, ← Nat.cast_one, ← Nat.cast_add, le_minDegree_iff]
  simp only [Nat.add_one_le_iff]

/-- Characterization of `𝒮.minDegree ≤ (d : ℕ∞)`. -/
theorem minDegree_le_iff [DecidableEq α] {𝒮 : FinSimplicialComplex α} {d : ℕ} :
    𝒮.minDegree ≤ (d : ℕ∞) ↔ ∃ x ∈ 𝒮.vertices, 𝒮.degree x ≤ d := by
  rw [← not_lt, lt_minDegree_iff]
  push Not
  rfl

/-- The minimum degree of `𝒮` is at most the degree of any vertex of `𝒮`. -/
theorem minDegree_le_degree [DecidableEq α] {𝒮 : FinSimplicialComplex α} {x : α}
    (hx : x ∈ 𝒮.vertices) : 𝒮.minDegree ≤ (𝒮.degree x : ℕ∞) := by
  rw [minDegree_def]
  exact iInf₂_le x hx

/-- Transport a simplicial complex along an injective map `f : α → β`. -/
def map (𝒮 : FinSimplicialComplex α) (f : α → β) (hf : Function.Injective f) :
    FinSimplicialComplex β where
  edges := 𝒮.edges.map (Finset.mapEmbedding ⟨f, hf⟩).toEmbedding
  nonempty := 𝒮.nonempty.map
  down_closed T T' hT hsub := by
    classical
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hT
    have hS' : S.filter (fun x ↦ f x ∈ T') ∈ 𝒮.edges :=
      𝒮.down_closed hS (Finset.filter_subset _ S)
    refine Finset.mem_map.mpr ⟨S.filter (fun x ↦ f x ∈ T'), hS', ?_⟩
    ext y
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_map,
      Finset.mem_filter, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, ⟨_, hx'⟩, rfl⟩
      exact hx'
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (hsub hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩

/-- Explicit edge set of `𝒮.map f hf`. -/
theorem edges_map (𝒮 : FinSimplicialComplex α) (f : α → β) (hf : Function.Injective f) :
    (𝒮.map f hf).edges = 𝒮.edges.map (Finset.mapEmbedding ⟨f, hf⟩).toEmbedding :=
  rfl

@[simp]
theorem mem_map_iff {𝒮 : FinSimplicialComplex α} {f : α → β} {hf : Function.Injective f}
    {T : Finset β} :
    T ∈ 𝒮.map f hf ↔ ∃ S ∈ 𝒮, S.map ⟨f, hf⟩ = T := by
  rw [← mem_edges_iff, edges_map, Finset.mem_map]
  rfl

/-- Image of a simplex under an injective map lies in `𝒮.map f hf` iff the simplex lies in `𝒮`. -/
theorem map_mem_map_iff {𝒮 : FinSimplicialComplex α} {f : α → β} {hf : Function.Injective f}
    {S : Finset α} :
    S.map ⟨f, hf⟩ ∈ 𝒮.map f hf ↔ S ∈ 𝒮 := by
  rw [mem_map_iff]
  constructor
  · rintro ⟨S', hS', hEq⟩
    have := Finset.map_injective ⟨f, hf⟩ hEq
    rwa [← this]
  · intro hS
    exact ⟨S, hS, rfl⟩

/-- `FinSimplicialComplex.map` preserves the number of edges. -/
@[simp]
theorem card_edges_map (𝒮 : FinSimplicialComplex α) (f : α → β) (hf : Function.Injective f) :
    #(𝒮.map f hf).edges = #𝒮.edges :=
  Finset.card_map _

/-- The vertex set of `𝒮.map f hf` is the image of `𝒮.vertices` under `f`. -/
theorem vertices_map [DecidableEq α] [DecidableEq β] (𝒮 : FinSimplicialComplex α)
    (f : α → β) (hf : Function.Injective f) :
    (𝒮.map f hf).vertices = 𝒮.vertices.map ⟨f, hf⟩ := by
  ext y
  rw [mem_vertices_iff, Finset.mem_map]
  constructor
  · rintro ⟨T, hT, hy⟩
    obtain ⟨S, hS, rfl⟩ := mem_map_iff.mp hT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact ⟨x, mem_vertices_iff.mpr ⟨S, hS, hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨S, hS, hxS⟩ := mem_vertices_iff.mp hx
    exact ⟨S.map ⟨f, hf⟩, map_mem_map_iff.mpr hS, Finset.mem_map.mpr ⟨x, hxS, rfl⟩⟩

/-- `FinSimplicialComplex.map` preserves the number of vertices. -/
@[simp]
theorem card_vertices_map [DecidableEq α] [DecidableEq β] (𝒮 : FinSimplicialComplex α)
    (f : α → β) (hf : Function.Injective f) :
    #(𝒮.map f hf).vertices = #𝒮.vertices := by
  rw [vertices_map, Finset.card_map]

/-- `FinSimplicialComplex.map` preserves vertex degrees at points in the image of `f`. -/
theorem degree_map_apply [DecidableEq α] [DecidableEq β] (𝒮 : FinSimplicialComplex α)
    (f : α → β) (hf : Function.Injective f) (x : α) :
    (𝒮.map f hf).degree (f x) = 𝒮.degree x := by
  rw [degree_def, degree_def, edges_map, Finset.filter_map, Finset.card_map]
  congr 1
  ext S
  simp

/-- Any point outside the range of `f` has degree `0` in `𝒮.map f hf`. -/
theorem degree_map_of_notMem_range [DecidableEq β] (𝒮 : FinSimplicialComplex α)
    (f : α → β) (hf : Function.Injective f) {y : β} (hy : y ∉ Set.range f) :
    (𝒮.map f hf).degree y = 0 := by
  rw [degree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T hT hyT
  rw [edges_map, Finset.mem_map] at hT
  obtain ⟨S, _, rfl⟩ := hT
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_map,
    Function.Embedding.coeFn_mk] at hyT
  obtain ⟨x, _, rfl⟩ := hyT
  exact hy ⟨x, rfl⟩

/-- `FinSimplicialComplex.map` preserves the minimum degree. -/
@[simp]
theorem minDegree_map [DecidableEq α] [DecidableEq β] (𝒮 : FinSimplicialComplex α)
    (f : α → β) (hf : Function.Injective f) :
    (𝒮.map f hf).minDegree = 𝒮.minDegree := by
  rw [minDegree_def, minDegree_def, vertices_map]
  apply le_antisymm
  · rw [le_iInf₂_iff]
    intro x hx
    rw [← degree_map_apply 𝒮 f hf x]
    exact iInf₂_le (f x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
  · rw [le_iInf₂_iff]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    simp only [Function.Embedding.coeFn_mk]
    rw [degree_map_apply]
    exact iInf₂_le x hx

/-- Every simplicial complex on a type `α` with `[DecidableEq α]` is isomorphic (preserving
`#edges`, `#vertices`, and `minDegree`) to a simplicial complex on `ℕ`. -/
theorem exists_nat_iso [DecidableEq α] (𝒮 : FinSimplicialComplex α) :
    ∃ 𝒮' : FinSimplicialComplex ℕ,
      #𝒮'.edges = #𝒮.edges ∧ #𝒮'.vertices = #𝒮.vertices ∧ 𝒮'.minDegree = 𝒮.minDegree := by
  classical
  let e : ↥𝒮.vertices ≃ Fin #𝒮.vertices := Fintype.equivFinOfCardEq (Fintype.card_coe 𝒮.vertices)
  let f : α → ℕ := fun x ↦ if hx : x ∈ 𝒮.vertices then (e ⟨x, hx⟩).val else 0
  have hfinj : Set.InjOn f 𝒮.vertices := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    dsimp only [f] at hxy
    simp only [hx, hy, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (e.injective (Fin.ext hxy))
  let 𝒮' : FinSimplicialComplex ℕ :=
    { edges := 𝒮.edges.image (Finset.image f)
      nonempty := 𝒮.nonempty.image _
      down_closed := fun T T' hT hsub ↦ by
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
        refine Finset.mem_image.mpr
          ⟨S.filter (fun x ↦ f x ∈ T'), 𝒮.down_closed hS (Finset.filter_subset _ S), ?_⟩
        ext n
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hfx⟩, rfl⟩
          exact hfx
        · intro hn
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hsub hn)
          exact ⟨x, ⟨hx, hn⟩, rfl⟩ }
  have hverts : 𝒮'.vertices = 𝒮.vertices.image f := by
    ext n
    simp only [vertices_def, Finset.mem_biUnion, id_eq, Finset.mem_image, 𝒮']
    constructor
    · rintro ⟨T, ⟨S, hS, rfl⟩, hn⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      exact ⟨x, ⟨S, hS, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨S, hS, hxS⟩ := hx
      exact ⟨S.image f, ⟨S, hS, rfl⟩, Finset.mem_image.mpr ⟨x, hxS, rfl⟩⟩
  refine ⟨𝒮', ?_, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro S₁ hS₁ S₂ hS₂ hEq
    exact image_eq_image_of_injOn hfinj
      (𝒮.subset_vertices_of_mem hS₁) (𝒮.subset_vertices_of_mem hS₂) hEq
  · rw [hverts, Finset.card_image_of_injOn hfinj]
  · have hdeg : ∀ x ∈ 𝒮.vertices, 𝒮'.degree (f x) = 𝒮.degree x := by
      intro x hx
      rw [degree_def, degree_def]
      have himg : (𝒮'.edges.filter (f x ∈ ·)) =
          (𝒮.edges.filter (x ∈ ·)).image (Finset.image f) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_image, 𝒮']
        constructor
        · rintro ⟨⟨S, hS, rfl⟩, hfx⟩
          obtain ⟨y, hyS, hfy⟩ := Finset.mem_image.mp hfx
          have hyx : y = x := hfinj (𝒮.subset_vertices_of_mem hS hyS) hx hfy
          exact ⟨S, ⟨hS, hyx ▸ hyS⟩, rfl⟩
        · rintro ⟨S, ⟨hS, hxS⟩, rfl⟩
          exact ⟨⟨S, hS, rfl⟩, Finset.mem_image.mpr ⟨x, hxS, rfl⟩⟩
      rw [himg]
      apply Finset.card_image_of_injOn
      intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
      exact image_eq_image_of_injOn hfinj
        (𝒮.subset_vertices_of_mem hS₁.1) (𝒮.subset_vertices_of_mem hS₂.1) hEq
    rw [minDegree_def, minDegree_def, hverts]
    apply le_antisymm
    · rw [le_iInf₂_iff]
      intro x hx
      rw [← hdeg x hx]
      exact iInf₂_le (f x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    · rw [le_iInf₂_iff]
      intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      rw [hdeg x hx]
      exact iInf₂_le x hx

/-- The union `𝒮₁ ∪ 𝒮₂` of two simplicial complexes on `α`. -/
def union [DecidableEq α] (𝒮₁ 𝒮₂ : FinSimplicialComplex α) : FinSimplicialComplex α where
  edges := 𝒮₁.edges ∪ 𝒮₂.edges
  nonempty := 𝒮₁.nonempty.mono Finset.subset_union_left
  down_closed _ _ hS hsub := by
    rcases Finset.mem_union.mp hS with h1 | h2
    · exact Finset.mem_union.mpr (Or.inl (𝒮₁.down_closed h1 hsub))
    · exact Finset.mem_union.mpr (Or.inr (𝒮₂.down_closed h2 hsub))

/-- Union of two simplicial complexes on the same vertex type. -/
instance [DecidableEq α] : Union (FinSimplicialComplex α) where
  union := union

/-- Definitional unfolding of `𝒮₁ ∪ 𝒮₂`. -/
theorem union_def [DecidableEq α] (𝒮₁ 𝒮₂ : FinSimplicialComplex α) :
    𝒮₁ ∪ 𝒮₂ = union 𝒮₁ 𝒮₂ :=
  rfl

/-- Edge set of `𝒮₁ ∪ 𝒮₂`. -/
@[simp]
theorem edges_union [DecidableEq α] (𝒮₁ 𝒮₂ : FinSimplicialComplex α) :
    (𝒮₁ ∪ 𝒮₂).edges = 𝒮₁.edges ∪ 𝒮₂.edges :=
  rfl

@[simp, grind =]
theorem mem_union_iff [DecidableEq α] {𝒮₁ 𝒮₂ : FinSimplicialComplex α} {S : Finset α} :
    S ∈ 𝒮₁ ∪ 𝒮₂ ↔ S ∈ 𝒮₁ ∨ S ∈ 𝒮₂ := by
  rw [← mem_edges_iff, edges_union, Finset.mem_union, mem_edges_iff, mem_edges_iff]

/-- The vertex set of `𝒮₁ ∪ 𝒮₂` is `𝒮₁.vertices ∪ 𝒮₂.vertices`. -/
@[simp]
theorem vertices_union [DecidableEq α] (𝒮₁ 𝒮₂ : FinSimplicialComplex α) :
    (𝒮₁ ∪ 𝒮₂).vertices = 𝒮₁.vertices ∪ 𝒮₂.vertices := by
  ext x
  simp only [mem_vertices_iff, mem_union_iff, Finset.mem_union]
  constructor
  · rintro ⟨F, h1 | h2, hx⟩
    · exact Or.inl ⟨F, h1, hx⟩
    · exact Or.inr ⟨F, h2, hx⟩
  · rintro (⟨F, h1, hx⟩ | ⟨F, h2, hx⟩)
    · exact ⟨F, Or.inl h1, hx⟩
    · exact ⟨F, Or.inr h2, hx⟩

/-- Vertex-disjoint simplicial complexes share only the empty edge `∅`. -/
theorem edges_inter_of_disjoint [DecidableEq α] {𝒮₁ 𝒮₂ : FinSimplicialComplex α}
    (hdisj : Disjoint 𝒮₁.vertices 𝒮₂.vertices) :
    𝒮₁.edges ∩ 𝒮₂.edges = {∅} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨Finset.mem_inter.mpr ⟨𝒮₁.empty_mem, 𝒮₂.empty_mem⟩, fun F hF ↦ ?_⟩
  rw [Finset.mem_inter] at hF
  have h1 := 𝒮₁.subset_vertices_of_mem hF.1
  have h2 := 𝒮₂.subset_vertices_of_mem hF.2
  have hinter := Finset.subset_inter h1 h2
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj] at hinter
  exact Finset.subset_empty.mp hinter

/-- Number of edges in the union of two vertex-disjoint simplicial complexes. -/
theorem card_edges_union_of_disjoint [DecidableEq α] {𝒮₁ 𝒮₂ : FinSimplicialComplex α}
    (hdisj : Disjoint 𝒮₁.vertices 𝒮₂.vertices) :
    #(𝒮₁ ∪ 𝒮₂).edges = #𝒮₁.edges + #𝒮₂.edges - 1 := by
  have hcard := Finset.card_union_add_card_inter 𝒮₁.edges 𝒮₂.edges
  rw [edges_inter_of_disjoint hdisj, Finset.card_singleton] at hcard
  rw [edges_union]
  omega

/-- Number of vertices in the union of two vertex-disjoint simplicial complexes. -/
theorem card_vertices_union_of_disjoint [DecidableEq α] {𝒮₁ 𝒮₂ : FinSimplicialComplex α}
    (hdisj : Disjoint 𝒮₁.vertices 𝒮₂.vertices) :
    #(𝒮₁ ∪ 𝒮₂).vertices = #𝒮₁.vertices + #𝒮₂.vertices := by
  rw [vertices_union, Finset.card_union_of_disjoint hdisj]

/-- Degree of a vertex of `𝒮₁` in a vertex-disjoint union `𝒮₁ ∪ 𝒮₂`. -/
theorem degree_union_left_of_disjoint [DecidableEq α] {𝒮₁ 𝒮₂ : FinSimplicialComplex α}
    (hdisj : Disjoint 𝒮₁.vertices 𝒮₂.vertices) {x : α} (hx : x ∈ 𝒮₁.vertices) :
    (𝒮₁ ∪ 𝒮₂).degree x = 𝒮₁.degree x := by
  rw [degree_def, degree_def, edges_union]
  congr 1
  ext F
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h2, hxF⟩
    · exact ⟨h1, hxF⟩
    · exfalso
      exact Finset.disjoint_left.mp hdisj hx (𝒮₂.subset_vertices_of_mem h2 hxF)
  · rintro ⟨h1, hxF⟩
    exact ⟨Or.inl h1, hxF⟩

/-- Degree of a vertex of `𝒮₂` in a vertex-disjoint union `𝒮₁ ∪ 𝒮₂`. -/
theorem degree_union_right_of_disjoint [DecidableEq α] {𝒮₁ 𝒮₂ : FinSimplicialComplex α}
    (hdisj : Disjoint 𝒮₁.vertices 𝒮₂.vertices) {x : α} (hx : x ∈ 𝒮₂.vertices) :
    (𝒮₁ ∪ 𝒮₂).degree x = 𝒮₂.degree x := by
  rw [degree_def, degree_def, edges_union]
  congr 1
  ext F
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h2, hxF⟩
    · exfalso
      exact Finset.disjoint_right.mp hdisj hx (𝒮₁.subset_vertices_of_mem h1 hxF)
    · exact ⟨h2, hxF⟩
  · rintro ⟨h2, hxF⟩
    exact ⟨Or.inr h2, hxF⟩

/-- Minimum degree of the union of two vertex-disjoint simplicial complexes. -/
theorem minDegree_union_of_disjoint [DecidableEq α] {𝒮₁ 𝒮₂ : FinSimplicialComplex α}
    (hdisj : Disjoint 𝒮₁.vertices 𝒮₂.vertices) :
    (𝒮₁ ∪ 𝒮₂).minDegree = min 𝒮₁.minDegree 𝒮₂.minDegree := by
  rw [minDegree_def, minDegree_def, minDegree_def, vertices_union]
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · rw [le_iInf₂_iff]
      intro x hx
      rw [← degree_union_left_of_disjoint hdisj hx]
      exact iInf₂_le x (Finset.mem_union_left _ hx)
    · rw [le_iInf₂_iff]
      intro x hx
      rw [← degree_union_right_of_disjoint hdisj hx]
      exact iInf₂_le x (Finset.mem_union_right _ hx)
  · rw [le_iInf₂_iff]
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rw [degree_union_left_of_disjoint hdisj h1]
      exact min_le_of_left_le (iInf₂_le x h1)
    · rw [degree_union_right_of_disjoint hdisj h2]
      exact min_le_of_right_le (iInf₂_le x h2)

/-- Union of `n` pairwise vertex-disjoint copies of `𝒮 : FinSimplicialComplex ℕ` (evaluating to
the trivial complex `{∅}` for `n = 0`). -/
def disjointCopies (𝒮 : FinSimplicialComplex ℕ) : ℕ → FinSimplicialComplex ℕ
  | 0 => trivial
  | n + 1 =>
    disjointCopies 𝒮 n ∪ 𝒮.map (Nat.pair n) (fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2)

/-- Zero disjoint copies give the trivial complex. -/
@[simp]
theorem disjointCopies_zero (𝒮 : FinSimplicialComplex ℕ) :
    disjointCopies 𝒮 0 = trivial :=
  rfl

/-- Successor recurrence for `disjointCopies`. -/
theorem disjointCopies_succ (𝒮 : FinSimplicialComplex ℕ) (n : ℕ) :
    disjointCopies 𝒮 (n + 1) =
      disjointCopies 𝒮 n ∪ 𝒮.map (Nat.pair n) (fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2) :=
  rfl

private theorem mem_vertices_disjointCopies_lt (𝒮 : FinSimplicialComplex ℕ) (n : ℕ) :
    ∀ y ∈ (disjointCopies 𝒮 n).vertices, (Nat.unpair y).1 < n := by
  induction n with
  | zero =>
    intro y hy
    simp at hy
  | succ n ih =>
    intro y hy
    have hinj : Function.Injective (Nat.pair n) := fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2
    rw [disjointCopies_succ, vertices_union, Finset.mem_union] at hy
    rcases hy with hy | hy
    · exact Nat.lt_succ_of_lt (ih y hy)
    · rw [vertices_map 𝒮 (Nat.pair n) hinj, Finset.mem_map] at hy
      obtain ⟨x, _, rfl⟩ := hy
      simp only [Function.Embedding.coeFn_mk, Nat.unpair_pair]
      exact Nat.lt_succ_self n

private theorem disjoint_vertices_disjointCopies (𝒮 : FinSimplicialComplex ℕ) (n : ℕ) :
    Disjoint (disjointCopies 𝒮 n).vertices
      (𝒮.map (Nat.pair n) (fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2)).vertices := by
  have hinj : Function.Injective (Nat.pair n) := fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [vertices_map 𝒮 (Nat.pair n) hinj, Finset.mem_map] at hy₂
  obtain ⟨x, _, rfl⟩ := hy₂
  have hlt := mem_vertices_disjointCopies_lt 𝒮 n (Nat.pair n x) hy₁
  simp only [Nat.unpair_pair] at hlt
  exact Nat.lt_irrefl n hlt

/-- Number of vertices in `disjointCopies 𝒮 n`. -/
theorem card_vertices_disjointCopies (𝒮 : FinSimplicialComplex ℕ) (n : ℕ) :
    #(disjointCopies 𝒮 n).vertices = n * #𝒮.vertices := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hinj : Function.Injective (Nat.pair n) := fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2
    rw [disjointCopies_succ, card_vertices_union_of_disjoint (disjoint_vertices_disjointCopies 𝒮 n),
      card_vertices_map 𝒮 (Nat.pair n) hinj, ih, Nat.succ_mul]

/-- Number of edges in `disjointCopies 𝒮 n`. -/
theorem card_edges_disjointCopies (𝒮 : FinSimplicialComplex ℕ) (n : ℕ) :
    #(disjointCopies 𝒮 n).edges = n * (#𝒮.edges - 1) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hinj : Function.Injective (Nat.pair n) := fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2
    have h1 := 𝒮.one_le_card_edges
    rw [disjointCopies_succ, card_edges_union_of_disjoint (disjoint_vertices_disjointCopies 𝒮 n),
      card_edges_map 𝒮 (Nat.pair n) hinj, ih, Nat.succ_mul]
    omega

/-- Minimum degree of `disjointCopies 𝒮 n` for `1 ≤ n`. -/
theorem minDegree_disjointCopies (𝒮 : FinSimplicialComplex ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (disjointCopies 𝒮 n).minDegree = 𝒮.minDegree := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hinj : Function.Injective (Nat.pair n) := fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2
    rw [disjointCopies_succ, minDegree_union_of_disjoint (disjoint_vertices_disjointCopies 𝒮 n),
      minDegree_map 𝒮 (Nat.pair n) hinj]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · rw [ih hn0, min_self]

/-- Vertex weight `w(x) = ∑_{x ∈ F ∈ 𝒮} 1 / |F|` in a simplicial complex `𝒮`. -/
noncomputable def weight [DecidableEq α] (𝒮 : FinSimplicialComplex α) (x : α) : ℝ :=
  ∑ F ∈ 𝒮.edges.filter (x ∈ ·), (1 : ℝ) / (#F : ℝ)

/-- Definitional unfolding of `FinSimplicialComplex.weight`. -/
theorem weight_def [DecidableEq α] (𝒮 : FinSimplicialComplex α) (x : α) :
    𝒮.weight x = ∑ F ∈ 𝒮.edges.filter (x ∈ ·), (1 : ℝ) / (#F : ℝ) :=
  rfl

/-- Double counting of vertex weights: `|𝒮| = 1 + ∑_{x ∈ V(𝒮)} w(x)`. -/
theorem card_edges_eq_one_add_sum_weight [DecidableEq α] (𝒮 : FinSimplicialComplex α) :
    (#𝒮.edges : ℝ) = 1 + ∑ x ∈ 𝒮.vertices, 𝒮.weight x := by
  have hsum : ∑ x ∈ 𝒮.vertices, 𝒮.weight x =
      ∑ F ∈ 𝒮.edges, ∑ x ∈ 𝒮.vertices, if x ∈ F then (1 : ℝ) / (#F : ℝ) else 0 := by
    simp only [weight_def, Finset.sum_filter]
    exact Finset.sum_comm
  have hinner : ∀ F ∈ 𝒮.edges,
      (∑ x ∈ 𝒮.vertices, if x ∈ F then (1 : ℝ) / (#F : ℝ) else 0) =
        if F = ∅ then 0 else (1 : ℝ) := by
    intro F hF
    rw [← Finset.sum_filter]
    have hsub : 𝒮.vertices.filter (· ∈ F) = F := by
      ext x
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hx ↦ 𝒮.subset_vertices_of_mem hF hx
    rw [hsub, Finset.sum_const, nsmul_eq_mul]
    by_cases hFe : F = ∅
    · simp [hFe]
    · have hpos : 0 < #F := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hFe)
      have hne : (#F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      simp [hFe, hne]
  rw [hsum, Finset.sum_congr rfl hinner, ← Finset.add_sum_erase _ _ 𝒮.empty_mem]
  simp only [↓reduceIte, zero_add]
  have hrest : ∑ F ∈ 𝒮.edges.erase ∅, (if F = ∅ then (0 : ℝ) else 1) =
      ((#(𝒮.edges.erase ∅) : ℕ) : ℝ) := by
    have hcongr : ∑ F ∈ 𝒮.edges.erase ∅, (if F = ∅ then (0 : ℝ) else 1) =
        ∑ _F ∈ 𝒮.edges.erase ∅, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      simp only [(Finset.mem_erase.mp hF).1, ↓reduceIte]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hrest, Finset.card_erase_of_mem 𝒮.empty_mem, Nat.cast_sub 𝒮.one_le_card_edges]
  ring

/-- The link of a vertex `x` in `𝒮`, with edges `{∅} ∪ {F \ {x} : x ∈ F ∈ 𝒮}`. -/
def link [DecidableEq α] (𝒮 : FinSimplicialComplex α) (x : α) : FinSimplicialComplex α where
  edges := insert ∅ ((𝒮.edges.filter (x ∈ ·)).image (·.erase x))
  nonempty := ⟨∅, Finset.mem_insert_self _ _⟩
  down_closed S S' hS hsub := by
    rcases Finset.mem_insert.mp hS with rfl | hS
    · rw [Finset.subset_empty.mp hsub]
      exact Finset.mem_insert_self _ _
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hS
      rw [Finset.mem_filter] at hF
      have hxS' : x ∉ S' := fun hx ↦ (Finset.notMem_erase x F) (hsub hx)
      have hsubF : insert x S' ⊆ F :=
        Finset.insert_subset hF.2 (hsub.trans (Finset.erase_subset x F))
      have hins : insert x S' ∈ 𝒮.edges := 𝒮.down_closed hF.1 hsubF
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      refine ⟨insert x S', Finset.mem_filter.mpr ⟨hins, Finset.mem_insert_self x S'⟩, ?_⟩
      exact Finset.erase_insert hxS'

/-- Explicit edge set of `𝒮.link x`. -/
theorem edges_link [DecidableEq α] (𝒮 : FinSimplicialComplex α) (x : α) :
    (𝒮.link x).edges = insert ∅ ((𝒮.edges.filter (x ∈ ·)).image (·.erase x)) :=
  rfl

/-- When `x ∈ 𝒮.vertices`, `{x} ∈ 𝒮.edges`, so `∅` already belongs to the image defining
`𝒮.link x`. -/
theorem edges_link_of_mem_vertices [DecidableEq α] {𝒮 : FinSimplicialComplex α} {x : α}
    (hx : x ∈ 𝒮.vertices) :
    (𝒮.link x).edges = (𝒮.edges.filter (x ∈ ·)).image (·.erase x) := by
  rw [edges_link]
  apply Finset.insert_eq_of_mem
  refine Finset.mem_image.mpr ⟨{x}, Finset.mem_filter.mpr
    ⟨singleton_mem_iff_mem_vertices.mpr hx, Finset.mem_singleton_self x⟩, Finset.erase_singleton x⟩

/-- For `x ∈ 𝒮.vertices`, the link `𝒮.link x` has `𝒮.degree x` edges. -/
theorem card_edges_link [DecidableEq α] {𝒮 : FinSimplicialComplex α} {x : α}
    (hx : x ∈ 𝒮.vertices) :
    #(𝒮.link x).edges = 𝒮.degree x := by
  rw [edges_link_of_mem_vertices hx, degree_def]
  exact Finset.card_image_of_injOn (injOn_erase 𝒮.edges x)

/-- For `x ∈ 𝒮.vertices`, `∑ F ∈ (𝒮.link x).edges, 1 / (#F + 1) = 𝒮.weight x`. -/
theorem sum_link_eq_weight [DecidableEq α] {𝒮 : FinSimplicialComplex α} {x : α}
    (hx : x ∈ 𝒮.vertices) :
    ∑ F ∈ (𝒮.link x).edges, (1 : ℝ) / ((#F : ℝ) + 1) = 𝒮.weight x := by
  rw [edges_link_of_mem_vertices hx, weight_def, Finset.sum_image (injOn_erase 𝒮.edges x)]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  rw [Finset.mem_filter] at hF
  have hcard : #(F.erase x) + 1 = #F := Finset.card_erase_add_one hF.2
  rw [← hcard, Nat.cast_add, Nat.cast_one]

end FinSimplicialComplex

end SimplicialComplex

section Alpha

/-- The admissible set for minimum degree threshold `d`: real numbers `a` such that every
simplicial complex `𝒮` on `ℕ` with `|𝒮| ≤ a * |V(𝒮)|` satisfies `δ(𝒮) ≤ d`. -/
def admissibleSet (d : ℕ) : Set ℝ :=
  {a : ℝ | ∀ 𝒮 : FinSimplicialComplex ℕ,
    (#𝒮.edges : ℝ) ≤ a * (#𝒮.vertices : ℝ) → 𝒮.minDegree ≤ (d : ℕ∞)}

/-- Definitional unfolding of `admissibleSet`. -/
theorem admissibleSet_def (d : ℕ) :
    admissibleSet d = {a : ℝ | ∀ 𝒮 : FinSimplicialComplex ℕ,
      (#𝒮.edges : ℝ) ≤ a * (#𝒮.vertices : ℝ) → 𝒮.minDegree ≤ (d : ℕ∞)} :=
  rfl

/-- Membership characterization for `admissibleSet d`. -/
theorem mem_admissibleSet_iff {d : ℕ} {a : ℝ} :
    a ∈ admissibleSet d ↔
      ∀ 𝒮 : FinSimplicialComplex ℕ,
        (#𝒮.edges : ℝ) ≤ a * (#𝒮.vertices : ℝ) → 𝒮.minDegree ≤ (d : ℕ∞) :=
  Iff.rfl

/-- Membership in `admissibleSet d` is invariant across all vertex types `α : Type u` with
`[DecidableEq α]`. -/
theorem mem_admissibleSet_iff_forall_type {d : ℕ} {a : ℝ} :
    a ∈ admissibleSet d ↔
      ∀ {α : Type u} [DecidableEq α] (𝒮 : FinSimplicialComplex α),
        (#𝒮.edges : ℝ) ≤ a * (#𝒮.vertices : ℝ) → 𝒮.minDegree ≤ (d : ℕ∞) := by
  constructor
  · intro ha α _ 𝒮 hle
    obtain ⟨𝒮', he, hv, hdeg⟩ := 𝒮.exists_nat_iso
    rw [← hdeg]
    apply ha 𝒮'
    rwa [he, hv]
  · intro h 𝒮 hle
    let 𝒮' := 𝒮.map (ULift.up : ℕ → ULift.{u} ℕ) ULift.up_injective
    have hdeg := h 𝒮' (by simpa [𝒮'] using hle)
    simpa [𝒮'] using hdeg

/-- The extremal threshold `α(d) = sup (admissibleSet d)`. -/
noncomputable def alpha (d : ℕ) : ℝ :=
  sSup (admissibleSet d)

/-- Definitional unfolding of `alpha`. -/
theorem alpha_def (d : ℕ) : alpha d = sSup (admissibleSet d) :=
  rfl

end Alpha

section MountainSection

/-- A mountain (an `ℕ_{≥ 2}`-complex): a finite collection of sets of cardinality at least `2` that
is closed under taking subsets of cardinality at least `2`. The empty collection is allowed. -/
@[ext]
structure Mountain (α : Type*) where
  /-- The finite set of edges (each of size at least `2`) of the mountain. -/
  edges : Finset (Finset α)
  /-- Every edge in a mountain has cardinality at least `2`. -/
  two_le_card : ∀ ⦃F : Finset α⦄, F ∈ edges → 2 ≤ #F
  /-- Any subset of cardinality at least `2` of an edge is an edge. -/
  down_closed : ∀ ⦃F F' : Finset α⦄, F ∈ edges → F' ⊆ F → 2 ≤ #F' → F' ∈ edges

namespace Mountain

variable {α : Type*}

/-- `SetLike` membership of edges in a mountain. -/
instance : SetLike (Mountain α) (Finset α) where
  coe 𝔅 := 𝔅.edges
  coe_injective _ _ h := by
    rwa [Mountain.ext_iff, ← Finset.coe_inj]

/-- Membership in `𝔅.edges` coincides with `SetLike` membership in `𝔅`. -/
@[simp, grind =]
theorem mem_edges_iff {𝔅 : Mountain α} {F : Finset α} :
    F ∈ 𝔅.edges ↔ F ∈ 𝔅 :=
  Iff.rfl

/-- Membership in `Mountain.mk`. -/
@[simp]
theorem mem_mk {edges : Finset (Finset α)} {h2 : ∀ ⦃F : Finset α⦄, F ∈ edges → 2 ≤ #F}
    {hdown : ∀ ⦃F F' : Finset α⦄, F ∈ edges → F' ⊆ F → 2 ≤ #F' → F' ∈ edges} {F : Finset α} :
    F ∈ mk edges h2 hdown ↔ F ∈ edges :=
  Iff.rfl

/-- The empty mountain `∅`. -/
def empty : Mountain α where
  edges := ∅
  two_le_card _ h := absurd h (Finset.notMem_empty _)
  down_closed _ _ h := absurd h (Finset.notMem_empty _)

@[simp]
theorem edges_empty : (empty : Mountain α).edges = ∅ :=
  rfl

@[simp]
theorem notMem_empty (F : Finset α) : F ∉ (empty : Mountain α) :=
  Finset.notMem_empty F

/-- The degree `d_𝔅(x)` of a vertex `x` in a mountain `𝔅`. -/
def degree [DecidableEq α] (𝔅 : Mountain α) (x : α) : ℕ :=
  (𝔅.edges.filter (x ∈ ·)).card

/-- Definitional unfolding of `Mountain.degree`. -/
theorem degree_def [DecidableEq α] (𝔅 : Mountain α) (x : α) :
    𝔅.degree x = (𝔅.edges.filter (x ∈ ·)).card :=
  rfl

/-- The vertex weight `∑_{x ∈ F ∈ 𝔅} 1 / |F|` in a mountain `𝔅`. -/
noncomputable def weight [DecidableEq α] (𝔅 : Mountain α) (x : α) : ℝ :=
  ∑ F ∈ 𝔅.edges.filter (x ∈ ·), (1 : ℝ) / (#F : ℝ)

/-- Definitional unfolding of `Mountain.weight`. -/
theorem weight_def [DecidableEq α] (𝔅 : Mountain α) (x : α) :
    𝔅.weight x = ∑ F ∈ 𝔅.edges.filter (x ∈ ·), (1 : ℝ) / (#F : ℝ) :=
  rfl

/-- Double counting of vertex weights in a mountain `𝔅` supported on a vertex set `V`. -/
theorem sum_weight_eq_card_edges [DecidableEq α] (𝔅 : Mountain α) {V : Finset α}
    (hV : ∀ F ∈ 𝔅.edges, F ⊆ V) :
    ∑ x ∈ V, 𝔅.weight x = (#𝔅.edges : ℝ) := by
  have hsum : ∑ x ∈ V, 𝔅.weight x =
      ∑ F ∈ 𝔅.edges, ∑ x ∈ V, if x ∈ F then (1 : ℝ) / (#F : ℝ) else 0 := by
    simp only [weight_def, Finset.sum_filter]
    exact Finset.sum_comm
  have hinner : ∀ F ∈ 𝔅.edges,
      (∑ x ∈ V, if x ∈ F then (1 : ℝ) / (#F : ℝ) else 0) = (1 : ℝ) := by
    intro F hF
    rw [← Finset.sum_filter]
    have hsub : V.filter (· ∈ F) = F := by
      ext x
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hx ↦ hV F hF hx
    rw [hsub, Finset.sum_const, nsmul_eq_mul]
    have h2 : 2 ≤ #F := 𝔅.two_le_card hF
    have hne : (#F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hne]
  rw [hsum, Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Deleting an inclusion-maximal element `M` of a mountain `𝔅` yields a mountain. -/
def eraseMaximal [DecidableEq α] (𝔅 : Mountain α) (M : Finset α)
    (hmax : ∀ ⦃F : Finset α⦄, F ∈ 𝔅.edges → M ⊆ F → F = M) : Mountain α where
  edges := 𝔅.edges.erase M
  two_le_card _ h := 𝔅.two_le_card (Finset.erase_subset _ _ h)
  down_closed F F' hF hsub h2 := by
    rw [Finset.mem_erase] at hF ⊢
    refine ⟨?_, 𝔅.down_closed hF.2 hsub h2⟩
    intro hEq
    subst hEq
    exact hF.1 (hmax hF.2 hsub)

@[simp]
theorem edges_eraseMaximal [DecidableEq α] (𝔅 : Mountain α) (M : Finset α)
    (hmax : ∀ ⦃F : Finset α⦄, F ∈ 𝔅.edges → M ⊆ F → F = M) :
    (𝔅.eraseMaximal M hmax).edges = 𝔅.edges.erase M :=
  rfl

/-- Deleting an inclusion-maximal element `M` reduces the edge count by `1`. -/
theorem card_edges_eraseMaximal [DecidableEq α] (𝔅 : Mountain α) {M : Finset α}
    (hM : M ∈ 𝔅.edges) (hmax : ∀ ⦃F : Finset α⦄, F ∈ 𝔅.edges → M ⊆ F → F = M) :
    #(𝔅.eraseMaximal M hmax).edges = #𝔅.edges - 1 := by
  rw [edges_eraseMaximal, Finset.card_erase_of_mem hM]

/-- The link of a vertex `x` in a mountain `𝔅`, with edges `{∅} ∪ {F \ {x} : x ∈ F ∈ 𝔅}`. -/
def link [DecidableEq α] (𝔅 : Mountain α) (x : α) : FinSimplicialComplex α where
  edges := insert ∅ ((𝔅.edges.filter (x ∈ ·)).image (·.erase x))
  nonempty := ⟨∅, Finset.mem_insert_self _ _⟩
  down_closed S S' hS hsub := by
    rcases Finset.mem_insert.mp hS with rfl | hS
    · rw [Finset.subset_empty.mp hsub]
      exact Finset.mem_insert_self _ _
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hS
      rw [Finset.mem_filter] at hF
      by_cases hS' : S' = ∅
      · rw [hS']
        exact Finset.mem_insert_self _ _
      · have hxS' : x ∉ S' := fun hx ↦ (Finset.notMem_erase x F) (hsub hx)
        have hpos : 1 ≤ #S' := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS')
        have h2 : 2 ≤ #(insert x S') := by
          rw [Finset.card_insert_of_notMem hxS']
          omega
        have hsubF : insert x S' ⊆ F :=
          Finset.insert_subset hF.2 (hsub.trans (Finset.erase_subset x F))
        have hins : insert x S' ∈ 𝔅.edges := 𝔅.down_closed hF.1 hsubF h2
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
        refine ⟨insert x S', Finset.mem_filter.mpr ⟨hins, Finset.mem_insert_self x S'⟩, ?_⟩
        exact Finset.erase_insert hxS'

/-- Explicit edge set of `𝔅.link x`. -/
theorem edges_link [DecidableEq α] (𝔅 : Mountain α) (x : α) :
    (𝔅.link x).edges = insert ∅ ((𝔅.edges.filter (x ∈ ·)).image (·.erase x)) :=
  rfl

private theorem empty_notMem_image_erase [DecidableEq α] (𝔅 : Mountain α) (x : α) :
    ∅ ∉ (𝔅.edges.filter (x ∈ ·)).image (·.erase x) := by
  intro hemp
  obtain ⟨F, hF, hEq⟩ := Finset.mem_image.mp hemp
  rw [Finset.mem_filter] at hF
  have h2 := 𝔅.two_le_card hF.1
  have hcard : #(F.erase x) + 1 = #F := Finset.card_erase_add_one hF.2
  rw [hEq, Finset.card_empty] at hcard
  omega

/-- The link of `x` in a mountain `𝔅` has `1 + 𝔅.degree x` edges. -/
theorem card_edges_link [DecidableEq α] (𝔅 : Mountain α) (x : α) :
    #(𝔅.link x).edges = 1 + 𝔅.degree x := by
  rw [edges_link, degree_def, Finset.card_insert_of_notMem (empty_notMem_image_erase 𝔅 x)]
  rw [Finset.card_image_of_injOn (injOn_erase 𝔅.edges x)]
  exact Nat.add_comm _ 1

/-- In a mountain `𝔅`, `∑ F ∈ (𝔅.link x).edges, 1 / (#F + 1) = 1 + 𝔅.weight x`. -/
theorem sum_link_eq_weight [DecidableEq α] (𝔅 : Mountain α) (x : α) :
    ∑ F ∈ (𝔅.link x).edges, (1 : ℝ) / ((#F : ℝ) + 1) = 1 + 𝔅.weight x := by
  rw [edges_link, weight_def, Finset.sum_insert (empty_notMem_image_erase 𝔅 x),
    Finset.sum_image (injOn_erase 𝔅.edges x)]
  norm_num
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  rw [Finset.mem_filter] at hF
  have hcard : #(F.erase x) + 1 = #F := Finset.card_erase_add_one hF.2
  rw [← hcard, Nat.cast_add, Nat.cast_one]

end Mountain

namespace FinSimplicialComplex

variable {α : Type*}

/-- The mountain `{F ∈ 𝒮 : 2 ≤ |F|}` associated with a simplicial complex `𝒮`. -/
def toMountain (𝒮 : FinSimplicialComplex α) : Mountain α where
  edges := 𝒮.edges.filter (2 ≤ #·)
  two_le_card _ h := (Finset.mem_filter.mp h).2
  down_closed _ _ hF hsub h2 :=
    Finset.mem_filter.mpr ⟨𝒮.down_closed (Finset.mem_filter.mp hF).1 hsub, h2⟩

@[simp]
theorem edges_toMountain (𝒮 : FinSimplicialComplex α) :
    𝒮.toMountain.edges = 𝒮.edges.filter (2 ≤ #·) :=
  rfl

@[simp, grind =]
theorem mem_toMountain_iff {𝒮 : FinSimplicialComplex α} {F : Finset α} :
    F ∈ 𝒮.toMountain ↔ F ∈ 𝒮 ∧ 2 ≤ #F := by
  rw [← Mountain.mem_edges_iff, edges_toMountain, Finset.mem_filter, mem_edges_iff]

private lemma filter_mem_eq_insert_singleton [DecidableEq α] {𝒮 : FinSimplicialComplex α} {x : α}
    (hx : x ∈ 𝒮.vertices) :
    𝒮.edges.filter (x ∈ ·) = insert {x} ((𝒮.edges.filter (2 ≤ #·)).filter (x ∈ ·)) := by
  ext F
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hF, hxF⟩
    have h1 : 1 ≤ #F := Finset.card_pos.mpr ⟨x, hxF⟩
    by_cases h2 : 2 ≤ #F
    · right; exact ⟨⟨hF, h2⟩, hxF⟩
    · left
      have hcard : #F = 1 := by omega
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.mem_singleton] at hxF
      rw [hxF]
  · rintro (rfl | ⟨⟨hF, _⟩, hxF⟩)
    · exact ⟨singleton_mem_iff_mem_vertices.mpr hx, Finset.mem_singleton_self x⟩
    · exact ⟨hF, hxF⟩

/-- Decomposition of the edge count of `𝒮`: `#𝒮.edges = #𝒮.toMountain.edges + #𝒮.vertices + 1`. -/
theorem card_edges_eq_card_toMountain_add_card_vertices_add_one [DecidableEq α]
    (𝒮 : FinSimplicialComplex α) :
    #𝒮.edges = #𝒮.toMountain.edges + #𝒮.vertices + 1 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := 𝒮.edges) (p := (2 ≤ #·))
  have hlt2 : 𝒮.edges.filter (fun F ↦ ¬2 ≤ #F) =
      insert ∅ (𝒮.vertices.image (fun x ↦ ({x} : Finset α))) := by
    ext F
    simp only [Finset.mem_filter, not_le, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hF, hlt⟩
      have hcases : #F = 0 ∨ #F = 1 := by omega
      rcases hcases with h0 | h1
      · left
        exact Finset.card_eq_zero.mp h0
      · right
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        refine ⟨x, 𝒮.subset_vertices_of_mem hF (hx ▸ Finset.mem_singleton_self x), hx.symm⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨𝒮.empty_mem, by simp⟩
      · exact ⟨singleton_mem_iff_mem_vertices.mpr hx, by simp⟩
  have hnot : (∅ : Finset α) ∉ 𝒮.vertices.image (fun x ↦ ({x} : Finset α)) := by
    simp
  have hcard : #(𝒮.edges.filter (fun F ↦ ¬2 ≤ #F)) = #𝒮.vertices + 1 := by
    rw [hlt2, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ Finset.singleton_injective]
  rw [edges_toMountain]
  omega

/-- For `x ∈ 𝒮.vertices`, `𝒮.degree x = 𝒮.toMountain.degree x + 1`. -/
theorem degree_eq_toMountain_degree_add_one [DecidableEq α] {𝒮 : FinSimplicialComplex α} {x : α}
    (hx : x ∈ 𝒮.vertices) :
    𝒮.degree x = 𝒮.toMountain.degree x + 1 := by
  rw [degree_def, Mountain.degree_def, edges_toMountain, filter_mem_eq_insert_singleton hx]
  have hnot : ({x} : Finset α) ∉ (𝒮.edges.filter (2 ≤ #·)).filter (x ∈ ·) := by simp
  rw [Finset.card_insert_of_notMem hnot]

/-- For `x ∈ 𝒮.vertices`, `𝒮.weight x = 𝒮.toMountain.weight x + 1`. -/
theorem weight_eq_toMountain_weight_add_one [DecidableEq α] {𝒮 : FinSimplicialComplex α} {x : α}
    (hx : x ∈ 𝒮.vertices) :
    𝒮.weight x = 𝒮.toMountain.weight x + 1 := by
  rw [weight_def, Mountain.weight_def, edges_toMountain, filter_mem_eq_insert_singleton hx]
  have hnot : ({x} : Finset α) ∉ (𝒮.edges.filter (2 ≤ #·)).filter (x ∈ ·) := by simp
  rw [Finset.sum_insert hnot]
  norm_num
  ring

/-- Convert a `FinSimplicialComplex α` to Mathlib's `PreAbstractSimplicialComplex α` by restricting
to non-empty faces. -/
def toPreAbstractSimplicialComplex (𝒮 : FinSimplicialComplex α) :
    PreAbstractSimplicialComplex α where
  faces := {S ∈ (𝒮.edges : Set (Finset α)) | S.Nonempty}
  isRelLowerSet_faces := fun {_} ⟨hS, hne⟩ ↦
    ⟨hne, fun _ hsub htne ↦ ⟨𝒮.down_closed hS hsub, htne⟩⟩

@[simp]
theorem mem_toPreAbstractSimplicialComplex_iff {𝒮 : FinSimplicialComplex α} {S : Finset α} :
    S ∈ 𝒮.toPreAbstractSimplicialComplex ↔ S ∈ 𝒮 ∧ S.Nonempty :=
  Iff.rfl

/-- The face set of `𝒮.toPreAbstractSimplicialComplex` is finite. -/
theorem finite_faces_toPreAbstractSimplicialComplex (𝒮 : FinSimplicialComplex α) :
    𝒮.toPreAbstractSimplicialComplex.faces.Finite :=
  𝒮.edges.finite_toSet.subset fun _ h ↦ h.1

/-- Construct a `FinSimplicialComplex α` from a finite `PreAbstractSimplicialComplex α` by adjoining
the empty face `∅`. -/
noncomputable def ofPreAbstractSimplicialComplex (K : PreAbstractSimplicialComplex α)
    (hK : K.faces.Finite) : FinSimplicialComplex α := by
  classical
  exact
    { edges := insert ∅ hK.toFinset
      nonempty := Finset.insert_nonempty _ _
      down_closed := fun S S' hS hsub ↦ by
        rcases Finset.mem_insert.mp hS with rfl | hS
        · rw [Finset.subset_empty.mp hsub]
          exact Finset.mem_insert_self _ _
        · rcases Finset.eq_empty_or_nonempty S' with rfl | hne
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (hK.mem_toFinset.mpr ((K.isRelLowerSet_faces (hK.mem_toFinset.mp hS)).2 hsub hne)) }

@[simp]
theorem mem_ofPreAbstractSimplicialComplex_iff {K : PreAbstractSimplicialComplex α}
    {hK : K.faces.Finite} {S : Finset α} :
    S ∈ ofPreAbstractSimplicialComplex K hK ↔ S = ∅ ∨ S ∈ K := by
  classical
  change S ∈ insert ∅ hK.toFinset ↔ S = ∅ ∨ S ∈ K.faces
  rw [Finset.mem_insert, Set.Finite.mem_toFinset]

/-- Canonical equivalence between `FinSimplicialComplex α` and finite
`PreAbstractSimplicialComplex α`s. -/
noncomputable def equivFinitePreAbstractSimplicialComplex :
    FinSimplicialComplex α ≃ {K : PreAbstractSimplicialComplex α // K.faces.Finite} where
  toFun 𝒮 := ⟨𝒮.toPreAbstractSimplicialComplex, 𝒮.finite_faces_toPreAbstractSimplicialComplex⟩
  invFun K := ofPreAbstractSimplicialComplex K.1 K.2
  left_inv 𝒮 := by
    ext S
    dsimp only
    rw [mem_edges_iff, mem_edges_iff, mem_ofPreAbstractSimplicialComplex_iff,
      mem_toPreAbstractSimplicialComplex_iff]
    rcases Finset.eq_empty_or_nonempty S with rfl | hne
    · simp
    · simp [hne, hne.ne_empty]
  right_inv K := by
    apply Subtype.ext
    ext S
    dsimp only
    change S ∈ ofPreAbstractSimplicialComplex K.1 K.2 ∧ S.Nonempty ↔ S ∈ K.1
    rw [mem_ofPreAbstractSimplicialComplex_iff]
    constructor
    · rintro ⟨rfl | hS, hne⟩
      · exact absurd rfl hne.ne_empty
      · exact hS
    · intro hS
      exact ⟨Or.inr hS, (K.1.isRelLowerSet_faces hS).1⟩

@[simp]
theorem equivFinitePreAbstractSimplicialComplex_apply (𝒮 : FinSimplicialComplex α) :
    (equivFinitePreAbstractSimplicialComplex 𝒮).1 = 𝒮.toPreAbstractSimplicialComplex :=
  rfl

@[simp]
theorem equivFinitePreAbstractSimplicialComplex_symm_apply
    (K : {K : PreAbstractSimplicialComplex α // K.faces.Finite}) :
    equivFinitePreAbstractSimplicialComplex.symm K = ofPreAbstractSimplicialComplex K.1 K.2 :=
  rfl

end FinSimplicialComplex

end MountainSection

end Papers.arxiv_2501_01294
