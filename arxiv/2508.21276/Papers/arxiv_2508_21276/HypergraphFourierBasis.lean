module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Van Raamsdonk, "Finite entropy sums in
   quantum field theory", arXiv:2508.21276 (v1), https://arxiv.org/abs/2508.21276v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Hypergraph.Basic
public import Papers.arxiv_2508_21276.HypergraphIntersections
public import Papers.arxiv_2508_21276.GraphFourierBasis

/-!
# Orthogonal Fourier Basis and Simple-Graph Specialization for Hypergraph Safe Sums

Formalization of Theorem 4.3 and Remark 4.4 (`main.tex:621–623`) in
Section 4.1 of Mark Van Raamsdonk, *Finite entropy sums in quantum field theory*
(`arXiv:2508.21276v1`): the even intersection-subset family `I_E`, orthogonal Fourier basis and
dimension `2^{|V|} - |I_E| + 1` of `𝒯_H`, and specialization to
`(G.toUniformHypergraph).toHypergraph`.

## Main declarations

* `Papers.arxiv_2508_21276.evenIntersectionSubsets` and
  `Papers.arxiv_2508_21276.mem_hypergraphSafeSubspace_iff_fourierCoeff`: the family `I_E` and
  characterization `T ∈ 𝒯_H ↔ ∀ τ ∈ I_E, T̂(τ) = T̂(∅)`.
* `Papers.arxiv_2508_21276.hypergraphFourierZeroVector`,
  `Papers.arxiv_2508_21276.hypergraphSafeFourierBasis`, and
  `Papers.arxiv_2508_21276.finrank_hypergraphSafeSubspace`: zero-mode `χ₀ = ∑_{σ ∈ I_E} χ_σ`,
  orthogonal Fourier basis of `𝒯_H`, and dimension formula `dim 𝒯_H = 2^{|V|} - |I_E| + 1`.
* `Papers.arxiv_2508_21276.hypergraphSafeSubspace_toUniformHypergraph` and
  `Papers.arxiv_2508_21276.hypergraphFourierZeroVector_toUniformHypergraph`: specialization to
  simple graphs via `TauCeti.UniformHypergraph`.

## Source correspondence

* Theorem (`\label{thm:Fourier2}`, `main.tex:561–567`): `evenIntersectionSubsets`,
  `mem_hypergraphSafeSubspace_iff_fourierCoeff`, `hypergraphFourierZeroVector`,
  `hypergraphSafeFourierBasis`, `finrank_hypergraphSafeSubspace`.
* Remark (`main.tex:621–623`): `hypergraphIntersections_toUniformHypergraph`,
  `evenIntersectionSubsets_toUniformHypergraph`, `hypergraphSafeSubspace_toUniformHypergraph`,
  `hypergraphFourierZeroVector_toUniformHypergraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21276

open Module
open scoped symmDiff

section HypergraphSafeFourierBasis

/-- The combined zero-mode Fourier basis vector `χ₀ = ∑_{σ ∈ I_E} χ_σ` for a hypergraph `H`. -/
noncomputable def hypergraphFourierZeroVector {V : Type*} [Fintype V]
    (H : Hypergraph V) : EuclideanSpace ℝ (Finset V) :=
  ∑ σ ∈ evenIntersectionSubsets H, fourierBasis σ

/-- Definitional expansion of `hypergraphFourierZeroVector`. -/
theorem hypergraphFourierZeroVector_def {V : Type*} [Fintype V] (H : Hypergraph V) :
    hypergraphFourierZeroVector H = ∑ σ ∈ evenIntersectionSubsets H, fourierBasis σ := by
  rfl

@[simp]
theorem fourierCoeff_hypergraphFourierZeroVector {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (τ : Finset V) :
    fourierCoeff (hypergraphFourierZeroVector H) τ =
      if τ ∈ evenIntersectionSubsets H then 1 else 0 := by
  rw [hypergraphFourierZeroVector_def, fourierCoeff_sum]
  simp only [fourierCoeff_fourierBasis, Finset.sum_ite_eq']

/-- The combined zero-mode vector `χ₀` belongs to `hypergraphSafeSubspace H`. -/
theorem hypergraphFourierZeroVector_mem_hypergraphSafeSubspace {V : Type*} [Fintype V]
    (H : Hypergraph V) : hypergraphFourierZeroVector H ∈ hypergraphSafeSubspace H := by
  classical
  rw [mem_hypergraphSafeSubspace_iff_fourierCoeff]; intro τ hτ
  simp [hτ, empty_mem_evenIntersectionSubsets H]

/-- For every subset `σ ∉ evenIntersectionSubsets H`, `χ_σ` belongs to
`hypergraphSafeSubspace H`. -/
theorem fourierBasis_mem_hypergraphSafeSubspace {V : Type*} [Fintype V]
    (H : Hypergraph V) {σ : Finset V} (hσ : σ ∉ evenIntersectionSubsets H) :
    fourierBasis σ ∈ hypergraphSafeSubspace H := by
  classical
  rw [mem_hypergraphSafeSubspace_iff_fourierCoeff]; intro τ hτ
  simp [show σ ≠ τ from fun h ↦ hσ (h ▸ hτ),
    show σ ≠ ∅ from fun h ↦ hσ (h ▸ empty_mem_evenIntersectionSubsets H)]

/-- Cardinality lower bound `1 ≤ |I_E|`, witnessed by `∅ ∈ evenIntersectionSubsets H`. -/
theorem one_le_card_evenIntersectionSubsets {V : Type*} [Fintype V] (H : Hypergraph V) :
    1 ≤ (evenIntersectionSubsets H).card := by
  exact Finset.card_pos.mpr ⟨∅, empty_mem_evenIntersectionSubsets H⟩

/-- Cardinality upper bound `|I_E| ≤ 2^{|V|}`. -/
theorem card_evenIntersectionSubsets_le {V : Type*} [Fintype V] (H : Hypergraph V) :
    (evenIntersectionSubsets H).card ≤ 2 ^ Fintype.card V := by
  simpa [Fintype.card_finset] using Finset.card_le_univ (evenIntersectionSubsets H)

/-- The finset of vertex subsets not belonging to `evenIntersectionSubsets H`. -/
noncomputable def nonEvenIntersectionSubsets {V : Type*} [Fintype V]
    (H : Hypergraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun σ ↦ σ ∉ evenIntersectionSubsets H

/-- Definitional expansion of `nonEvenIntersectionSubsets`. -/
theorem nonEvenIntersectionSubsets_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) :
    nonEvenIntersectionSubsets H = Finset.univ.filter fun σ ↦ σ ∉ evenIntersectionSubsets H := by
  unfold nonEvenIntersectionSubsets; ext σ; simp

@[simp]
theorem mem_nonEvenIntersectionSubsets_iff {V : Type*} [Fintype V]
    (H : Hypergraph V) (σ : Finset V) :
    σ ∈ nonEvenIntersectionSubsets H ↔ σ ∉ evenIntersectionSubsets H := by
  classical rw [nonEvenIntersectionSubsets_def]; simp

universe u

/-- Index type for the orthogonal Fourier basis of `hypergraphSafeSubspace H`: `none` indexes
`χ₀`, and `some ⟨σ, hσ⟩` indexes `χ_σ` for `σ ∈ nonEvenIntersectionSubsets H`. -/
abbrev HypergraphSafeFourierIdx {V : Type u} [Fintype V] (H : Hypergraph V) : Type u :=
  Option (nonEvenIntersectionSubsets H)

/-- The orthogonal Fourier basis family for `hypergraphSafeSubspace H`. -/
noncomputable def hypergraphSafeFourierVec {V : Type*} [Fintype V] (H : Hypergraph V) :
    HypergraphSafeFourierIdx H → hypergraphSafeSubspace H
  | none =>
    ⟨hypergraphFourierZeroVector H, hypergraphFourierZeroVector_mem_hypergraphSafeSubspace H⟩
  | some ⟨σ, hσ⟩ =>
    ⟨fourierBasis σ, fourierBasis_mem_hypergraphSafeSubspace H
      ((mem_nonEvenIntersectionSubsets_iff H σ).mp hσ)⟩

/-- Pairwise orthogonality and norm-squared formula for `hypergraphSafeFourierVec H`. -/
theorem inner_hypergraphSafeFourierVec {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (i j : HypergraphSafeFourierIdx H) :
    inner ℝ (hypergraphSafeFourierVec H i : EuclideanSpace ℝ (Finset V))
      (hypergraphSafeFourierVec H j : EuclideanSpace ℝ (Finset V)) =
      if i = j then
        match i with
        | none => ((evenIntersectionSubsets H).card : ℝ) * (2 : ℝ) ^ Fintype.card V
        | some _ => (2 : ℝ) ^ Fintype.card V
      else 0 := by
  rcases i with _ | ⟨σ₁, h₁⟩ <;> rcases j with _ | ⟨σ₂, h₂⟩
  · simp only [↓reduceIte, hypergraphSafeFourierVec]
    rw [hypergraphFourierZeroVector_def, sum_inner]
    have hterm : ∀ σ ∈ evenIntersectionSubsets H,
        inner ℝ (fourierBasis σ) (∑ τ ∈ evenIntersectionSubsets H, fourierBasis τ) =
          (2 : ℝ) ^ Fintype.card V := fun σ hσ ↦ by
      rw [inner_sum]; simp_rw [inner_fourierBasis, Finset.sum_ite_eq, hσ]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  · have h₂' : σ₂ ∉ evenIntersectionSubsets H := (mem_nonEvenIntersectionSubsets_iff H σ₂).mp h₂
    have hne : (none : HypergraphSafeFourierIdx H) ≠ some ⟨σ₂, h₂⟩ := by simp
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    simp only [hypergraphSafeFourierVec, hypergraphFourierZeroVector_def, sum_inner]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [inner_fourierBasis, ite_eq_right_iff]
    exact fun heq ↦ False.elim (h₂' (heq ▸ hσ))
  · have h₁' : σ₁ ∉ evenIntersectionSubsets H := (mem_nonEvenIntersectionSubsets_iff H σ₁).mp h₁
    have hne : (some ⟨σ₁, h₁⟩ : HypergraphSafeFourierIdx H) ≠ none := by simp
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    simp only [hypergraphSafeFourierVec, hypergraphFourierZeroVector_def, inner_sum]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    rw [inner_fourierBasis, ite_eq_right_iff]
    exact fun heq ↦ False.elim (h₁' (heq.symm ▸ hτ))
  · simp only [hypergraphSafeFourierVec, inner_fourierBasis]
    by_cases h12 : σ₁ = σ₂
    · subst h12; simp
    · have hne : (some ⟨σ₁, h₁⟩ : HypergraphSafeFourierIdx H) ≠ some ⟨σ₂, h₂⟩ :=
        fun h ↦ h12 (congrArg Subtype.val (Option.some.inj h))
      simp [h12, hne]

/-- Linear independence of `hypergraphSafeFourierVec H`. -/
theorem linearIndependent_hypergraphSafeFourierVec {V : Type*} [Fintype V] (H : Hypergraph V) :
    LinearIndependent ℝ (hypergraphSafeFourierVec H) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : inner ℝ (hypergraphSafeFourierVec H i : EuclideanSpace ℝ (Finset V))
      ((∑ j : HypergraphSafeFourierIdx H, c j • hypergraphSafeFourierVec H j :
        hypergraphSafeSubspace H) : EuclideanSpace ℝ (Finset V)) = 0 := by rw [hc]; simp
  rw [Submodule.coe_sum] at h0
  simp_rw [Submodule.coe_smul_of_tower] at h0
  rw [inner_sum] at h0
  simp_rw [inner_smul_right, inner_hypergraphSafeFourierVec, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ] at h0
  simp only [↓reduceIte] at h0
  refine (mul_eq_zero.mp h0).resolve_right ?_
  cases i with
  | none =>
    have h1 : (1 : ℝ) ≤ ((evenIntersectionSubsets H).card : ℝ) := by
      exact_mod_cast one_le_card_evenIntersectionSubsets H
    positivity
  | some _ => positivity

/-- Explicit expansion of every `T ∈ hypergraphSafeSubspace H` in `hypergraphSafeFourierVec H`. -/
theorem eq_sum_hypergraphSafeFourierVec {V : Type*} [Fintype V] (H : Hypergraph V)
    {T : EuclideanSpace ℝ (Finset V)} (hT : T ∈ hypergraphSafeSubspace H) :
    (⟨T, hT⟩ : hypergraphSafeSubspace H) =
      fourierCoeff T ∅ • hypergraphSafeFourierVec H none +
        ∑ σ : nonEvenIntersectionSubsets H,
          fourierCoeff T σ.1 • hypergraphSafeFourierVec H (some σ) := by
  classical
  apply Subtype.ext
  let S₀ : Finset (Finset V) := evenIntersectionSubsets H
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset V))
    (fun σ ↦ σ ∈ S₀) (fun σ ↦ fourierCoeff T σ • fourierBasis σ)).symm
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← eq_sum_fourierCoeff_mul_fourierBasis T] at hsplit
  have hpart₁ : ∑ σ ∈ S₀, fourierCoeff T σ • fourierBasis σ =
      fourierCoeff T ∅ • hypergraphFourierZeroVector H := by
    rw [hypergraphFourierZeroVector_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ hσ ↦ by
      rw [(mem_hypergraphSafeSubspace_iff_fourierCoeff H T).mp hT σ hσ]
  have hpart₂ : (∑ σ ∈ Finset.univ.filter (fun σ ↦ σ ∉ S₀), fourierCoeff T σ • fourierBasis σ) =
      ∑ σ : nonEvenIntersectionSubsets H, fourierCoeff T σ.1 • fourierBasis σ.1 := by
    rw [← nonEvenIntersectionSubsets_def H]
    exact (Finset.sum_coe_sort (nonEvenIntersectionSubsets H)
      (fun σ ↦ fourierCoeff T σ • fourierBasis σ)).symm
  rw [hpart₁, hpart₂] at hsplit
  simpa [hypergraphSafeFourierVec] using hsplit

/-- Bundled orthogonal Fourier basis of `hypergraphSafeSubspace H`. -/
noncomputable def hypergraphSafeFourierBasis {V : Type*} [Fintype V] (H : Hypergraph V) :
    Basis (HypergraphSafeFourierIdx H) ℝ (hypergraphSafeSubspace H) :=
  Basis.mk (linearIndependent_hypergraphSafeFourierVec H) fun ⟨T, hT⟩ _ ↦ by
    rw [eq_sum_hypergraphSafeFourierVec H hT]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)) ?_
    exact Submodule.sum_smul_mem _ _ fun σ _ ↦ Submodule.subset_span ⟨some σ, rfl⟩

/-- Dimension formula for the hypergraph safe subspace:
`dim(hypergraphSafeSubspace H) = 2^{|V|} - |I_E| + 1`. -/
theorem finrank_hypergraphSafeSubspace {V : Type*} [Fintype V] (H : Hypergraph V) :
    Module.finrank ℝ (hypergraphSafeSubspace H) =
      2 ^ Fintype.card V - (evenIntersectionSubsets H).card + 1 := by
  classical
  rw [Module.finrank_eq_card_basis (hypergraphSafeFourierBasis H)]
  have hcard_sub : Fintype.card (nonEvenIntersectionSubsets H) =
      ((Finset.univ : Finset (Finset V)) \ evenIntersectionSubsets H).card := by
    rw [Fintype.card_coe]; congr 1; ext σ; simp
  have hsdiff : ((Finset.univ : Finset (Finset V)) \ evenIntersectionSubsets H).card =
      2 ^ Fintype.card V - (evenIntersectionSubsets H).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_finset]
  rw [Fintype.card_option, hcard_sub, hsdiff]

end HypergraphSafeFourierBasis

section SimpleGraphSpecialization

/-- For a simple graph `G` viewed as a `2`-uniform hypergraph, the intersection family `ℐ_H`
coincides with the edge vertex-pair finset `edgeVertexFinsets G`. -/
theorem hypergraphIntersections_toUniformHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    hypergraphIntersections G.toUniformHypergraph.toHypergraph = edgeVertexFinsets G := by
  ext I
  rw [mem_hypergraphIntersections_iff, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
    SimpleGraph.mem_toUniformHypergraph_edges, mem_edgeVertexFinsets_iff]
  constructor
  · rintro ⟨_, hcliq⟩
    obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hcliq.card_eq
    exact ⟨s(u, v), SimpleGraph.insert_mem_toUniformHypergraph_edges.mp
      (SimpleGraph.mem_toUniformHypergraph_edges.mpr hcliq), edgeVertices_sym2 u v⟩
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [edgeVertices_sym2]
      exact ⟨by rw [Finset.card_pair (G.ne_of_adj he)],
        SimpleGraph.mem_toUniformHypergraph_edges.mp
          (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr he)⟩

/-- For a simple graph `G` viewed as a `2`-uniform hypergraph, the even intersection-subset family
`I_E` equals `insert ∅ (edgeVertexFinsets G)`. -/
theorem evenIntersectionSubsets_toUniformHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    evenIntersectionSubsets G.toUniformHypergraph.toHypergraph =
      insert ∅ (edgeVertexFinsets G) := by
  ext σ
  rw [mem_evenIntersectionSubsets_iff, hypergraphIntersections_toUniformHypergraph,
    Finset.mem_insert]
  constructor
  · rintro (rfl | ⟨hev, I, hI, hσI⟩)
    · exact Or.inl rfl
    · by_cases h0 : σ = ∅
      · exact Or.inl h0
      · obtain ⟨e, he, rfl⟩ := (mem_edgeVertexFinsets_iff G I).mp hI
        have hIcard : (edgeVertices e).card = 2 := by
          induction e using Sym2.ind with
          | _ u v => rw [edgeVertices_sym2]; exact Finset.card_pair (G.ne_of_adj he)
        have hpos : 0 < σ.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        have hle : σ.card ≤ 2 := hIcard ▸ Finset.card_le_card hσI
        rcases hev with ⟨k, hk⟩
        rw [Finset.eq_of_subset_of_card_le hσI (by omega)]
        exact Or.inr hI
  · rintro (rfl | hσ)
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, σ, hσ, Finset.Subset.rfl⟩
      obtain ⟨e, he, rfl⟩ := (mem_edgeVertexFinsets_iff G σ).mp hσ
      induction e using Sym2.ind with
      | _ u v => rw [edgeVertices_sym2, Finset.card_pair (G.ne_of_adj he)]; exact even_two

/-- For a simple graph `G` viewed as a `2`-uniform hypergraph, the hypergraph safe subspace `𝒯_H`
coincides with the graph safe subspace `safeSubspace G`. -/
theorem hypergraphSafeSubspace_toUniformHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    hypergraphSafeSubspace G.toUniformHypergraph.toHypergraph = safeSubspace G := by
  ext T
  rw [mem_hypergraphSafeSubspace_iff_fourierCoeff, evenIntersectionSubsets_toUniformHypergraph,
    mem_safeSubspace_iff_fourierCoeff]
  refine ⟨fun h e ↦ h (edgeVertices e.1)
    (Finset.mem_insert_of_mem ((mem_edgeVertexFinsets_iff G _).mpr ⟨e.1, e.2, rfl⟩)),
    fun h τ hτ ↦ ?_⟩
  rcases Finset.mem_insert.mp hτ with rfl | hτe
  · rfl
  · obtain ⟨e, he, rfl⟩ := (mem_edgeVertexFinsets_iff G τ).mp hτe
    exact h ⟨e, he⟩

/-- For a simple graph `G` viewed as a `2`-uniform hypergraph, the hypergraph zero-mode vector
`χ₀` coincides with `fourierZeroVector G`. -/
theorem hypergraphFourierZeroVector_toUniformHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    hypergraphFourierZeroVector G.toUniformHypergraph.toHypergraph = fourierZeroVector G := by
  rw [hypergraphFourierZeroVector_def, evenIntersectionSubsets_toUniformHypergraph,
    fourierZeroVector_eq_sum_insert]

end SimpleGraphSpecialization

end Papers.arxiv_2508_21276
