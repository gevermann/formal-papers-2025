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

public import Papers.arxiv_2508_21276.BooleanTransforms

/-!
# Graph Fourier Basis for Codimension-One Safe Entropy Sums

Formalization of the graph Fourier results in Section 3.1 of Mark Van Raamsdonk, *Finite entropy
sums in quantum field theory* (`arXiv:2508.21276v1`): action of the boundary operator `ℰ` in the
Boolean Fourier basis, the orthogonal Fourier basis of `𝒯_G`, the basis `{χ̂_e}` of `𝒯_G^⊥` and its
Gram matrix, the `P₃` path-graph example, and a concrete counterexample on `K₂` witnessing the sign
convention discrepancy in the second equality of Lemma 3.4.

## Main declarations

* `Papers.arxiv_2508_21276.cutLinearMap_apply_eq_fourierCoeff` and
  `Papers.arxiv_2508_21276.cutLinearMap_apply_eq_neg_inner_edgeFourierDiff`: for every edge `e`,
  `(ℰ T)_e = 2^{|V|-1} (T̂(∅) - T̂(e)) = - (χ̂_e, T)`.
* `Papers.arxiv_2508_21276.exists_cutLinearMap_ne_inner_edgeFourierDiff`: concrete witness on
  `SimpleGraph.completeGraph (Fin 2)` showing `(ℰ T)_e = 1 ≠ -1 = (χ̂_e, T)`.
* `Papers.arxiv_2508_21276.safeFourierBasis`, `Papers.arxiv_2508_21276.finrank_safeSubspace`,
  and `Papers.arxiv_2508_21276.orthogonalFourierBasis`: the orthogonal basis
  `{χ_σ | σ ≠ ∅, σ ∉ E} ∪ {χ₀}` of `𝒯_G` of dimension `2^{|V|} - |E|` and the basis `{χ̂_e | e ∈ E}`
  of `𝒯_G^⊥`.
* `Papers.arxiv_2508_21276.path3Graph`, `Papers.arxiv_2508_21276.fourierBasis_path3Graph_eq`,
  and `Papers.arxiv_2508_21276.fourierZeroVector_path3Graph_eq`: verification of all six Fourier
  basis vectors for `P₃` (`0 - 1 - 2`).

## Source correspondence

* Lemma (`\label{lem:Eaction}`, `main.tex:331–347`): `charVec_cutMap_eq`, `edgeFourierDiff`,
  `cutLinearMap_apply_eq_fourierCoeff`, `cutLinearMap_apply_eq_neg_inner_edgeFourierDiff`,
  `mem_safeSubspace_iff_fourierCoeff`.
* Theorem (`\label{thm:Fourier}`, `main.tex:320–329`, `main.tex:349–351`): `fourierZeroVector`,
  `inner_safeFourierVec`, `safeFourierBasis`, `finrank_safeSubspace`, `inner_edgeFourierDiff`,
  `span_edgeFourierDiff_eq_orthogonal`, `orthogonalFourierBasis`.
* Example (`main.tex:353–366`): `path3Graph`, `finrank_safeSubspace_path3Graph`,
  `fourierBasis_path3Graph_eq`, `fourierZeroVector_path3Graph_eq`.

## Formalization Notes

* In Lemma 3.4 (`\label{lem:Eaction}`, `main.tex:334`), with
  `χ̂_e = (1/2) (χ_e - χ_∅)` (`main.tex:327`), `(χ̂_e, T) = 2^{n-1} (T̂(e) - T̂(∅)) = - (ℰ T)_e`
  rather than `+(ℰ T)_e` (`exists_cutLinearMap_ne_inner_edgeFourierDiff`). Vanishing and span
  properties in Theorem 3.3 are unaffected. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_21276

open Module

section EdgeFourierAction

/-- The vertex-pair finset attached to an unordered pair `e : Sym2 V`. -/
noncomputable def edgeVertices {V : Type*} (e : Sym2 V) : Finset V := by
  classical
  exact e.toFinset

/-- Definitional expansion of `edgeVertices`. -/
theorem edgeVertices_def {V : Type*} [DecidableEq V] (e : Sym2 V) :
    edgeVertices e = e.toFinset := by
  unfold edgeVertices
  convert rfl

@[simp]
theorem mem_edgeVertices_iff {V : Type*} (e : Sym2 V) (v : V) :
    v ∈ edgeVertices e ↔ v ∈ e := by
  classical
  rw [edgeVertices_def, Sym2.mem_toFinset]

@[simp]
theorem edgeVertices_sym2 {V : Type*} [DecidableEq V] (u v : V) :
    edgeVertices s(u, v) = {u, v} := by
  ext x
  simp

/-- Every edge `e ∈ G.edgeSet` has two distinct endpoints, hence `2 ≤ Fintype.card V` and
`edgeVertices e ≠ ∅`. -/
theorem two_le_card_of_mem_edgeSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    2 ≤ Fintype.card V ∧ edgeVertices e ≠ ∅ := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    have huv : u ≠ v := G.ne_of_adj hadj
    have hcard : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    refine ⟨?_, ?_⟩
    · simpa [hcard] using Finset.card_le_univ ({u, v} : Finset V)
    · rw [edgeVertices_sym2]
      exact Finset.insert_ne_empty u {v}

/-- Injectivity of `edgeVertices` restricted to `G.edgeSet`. -/
theorem edgeVertices_injective_on_edgeSet {V : Type*} (G : SimpleGraph V)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet)
    (heq : edgeVertices e₁ = edgeVertices e₂) : e₁ = e₂ := by
  classical
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have huv₁ : u₁ ≠ v₁ := G.ne_of_adj he₁
      rw [edgeVertices_sym2, edgeVertices_sym2] at heq
      have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ Finset.mem_insert_self u₁ {v₁}
      have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
      rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
      · exact False.elim (huv₁ rfl)
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim (huv₁ rfl)

/-- Cut indicator identity for an edge `e ∈ G.edgeSet`:
`charVec (cutMap G σ) e = (1 - (-1)^{|edgeVertices e ∩ σ|}) / 2`. -/
theorem charVec_cutMap_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) (σ : Finset V) :
    charVec (cutMap G σ) e = (1 - (-1 : ℝ) ^ (edgeVertices e ∩ σ).card) / 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    have huv : u ≠ v := G.ne_of_adj hadj
    rw [edgeVertices_sym2, charVec_apply]
    split_ifs with hmem
    · rw [sym2_mem_cutMap_iff] at hmem
      rcases hmem with ⟨_, hiff⟩
      by_cases hu : u ∈ σ
      · have hv : v ∉ σ := hiff.mp hu
        have hinter : ({u, v} ∩ σ : Finset V) = {u} := by
          ext x
          by_cases hx : x = u <;> simp [hx, hu, hv]
        simp [hinter]
      · have hv : v ∈ σ := by tauto
        have hinter : ({u, v} ∩ σ : Finset V) = {v} := by
          ext x
          by_cases hx : x = v <;> simp [hx, hu, hv]
        simp [hinter]
    · rw [sym2_mem_cutMap_iff] at hmem
      by_cases hu : u ∈ σ
      · have hv : v ∈ σ := by tauto
        have hinter : ({u, v} ∩ σ : Finset V) = {u, v} := by
          ext x
          simp [hu, hv]
        simp [hinter, Finset.card_pair huv]
      · have hv : v ∉ σ := by tauto
        have hinter : ({u, v} ∩ σ : Finset V) = ∅ := by
          ext x
          by_cases hx : x = u <;> simp [hx, hu, hv]
        simp [hinter]

/-- The edge Fourier difference vector `χ̂_e = (1 / 2) • (χ_e - χ_∅)` for `e ∈ G.edgeSet`. -/
noncomputable def edgeFourierDiff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet) : EuclideanSpace ℝ (Finset V) :=
  (1 / 2 : ℝ) • (fourierBasis (edgeVertices e.1) - fourierBasis ∅)

/-- Definitional expansion of `edgeFourierDiff`. -/
theorem edgeFourierDiff_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet) :
    edgeFourierDiff G e = (1 / 2 : ℝ) • (fourierBasis (edgeVertices e.1) - fourierBasis ∅) := by
  rfl

/-- Relating the edge cut indicator `g_e` to `χ̂_e`: `g_e = - χ̂_e`. -/
theorem edgeIndicator_eq_neg_edgeFourierDiff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet) :
    edgeIndicator G e.1 = -edgeFourierDiff G e := by
  classical
  ext σ
  rw [WithLp.ofLp_neg, Pi.neg_apply, edgeFourierDiff_def, WithLp.ofLp_smul, Pi.smul_apply,
    WithLp.ofLp_sub, Pi.sub_apply, smul_eq_mul, fourierBasis_apply, fourierBasis_empty_apply,
    edgeIndicator_apply]
  have hch := charVec_cutMap_eq e.2 σ
  rw [charVec_apply] at hch
  rw [hch]
  ring

/-- Action of the boundary map `ℰ` in terms of Boolean Fourier coefficients:
`(ℰ T)_e = 2^{|V|-1} (T̂(∅) - T̂(e))`. -/
theorem cutLinearMap_apply_eq_fourierCoeff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : EuclideanSpace ℝ (Finset V)) (e : G.edgeSet) :
    cutLinearMap G T e =
      (2 : ℝ) ^ (Fintype.card V - 1) *
        (fourierCoeff T ∅ - fourierCoeff T (edgeVertices e.1)) := by
  classical
  rw [cutLinearMap_apply, inner_edgeIndicator_left]
  have h2le : 2 ≤ Fintype.card V := (two_le_card_of_mem_edgeSet e.2).1
  have h1le : 1 ≤ Fintype.card V := by omega
  have hinv : (2 : ℝ) ^ (Fintype.card V - 1) * (2 : ℝ)⁻¹ ^ Fintype.card V = (2 : ℝ)⁻¹ := by
    have hcard : Fintype.card V = (Fintype.card V - 1) + 1 := (Nat.sub_add_cancel h1le).symm
    conv_lhs => rw [hcard]
    simp only [Nat.add_sub_cancel, pow_succ]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
  rw [fourierCoeff_def, fourierCoeff_def, ← mul_sub]
  calc
    (∑ σ : Finset V, if e.1 ∈ cutMap G σ then T σ else 0)
        = ∑ σ : Finset V, T σ * charVec (cutMap G σ) e.1 := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [charVec_apply]
          split_ifs <;> simp
    _ = ∑ σ : Finset V, T σ * ((1 - (-1 : ℝ) ^ (edgeVertices e.1 ∩ σ).card) / 2) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [charVec_cutMap_eq e.2 σ]
    _ = (2 : ℝ)⁻¹ * ((∑ σ : Finset V, T σ * (-1 : ℝ) ^ ((∅ : Finset V) ∩ σ).card) -
          ∑ σ : Finset V, T σ * (-1 : ℝ) ^ (edgeVertices e.1 ∩ σ).card) := by
          simp only [Finset.empty_inter, Finset.card_empty, pow_zero, mul_one]
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          ring
    _ = (2 : ℝ) ^ (Fintype.card V - 1) * ((2 : ℝ)⁻¹ ^ Fintype.card V *
          ((∑ σ : Finset V, T σ * (-1 : ℝ) ^ ((∅ : Finset V) ∩ σ).card) -
          ∑ σ : Finset V, T σ * (-1 : ℝ) ^ (edgeVertices e.1 ∩ σ).card)) := by
          rw [← mul_assoc, hinv]

/-- Inner-product expression for the boundary operator: `(ℰ T)_e = - (χ̂_e, T)`. -/
theorem cutLinearMap_apply_eq_neg_inner_edgeFourierDiff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : EuclideanSpace ℝ (Finset V)) (e : G.edgeSet) :
    cutLinearMap G T e = -inner ℝ (edgeFourierDiff G e) T := by
  rw [cutLinearMap_apply, edgeIndicator_eq_neg_edgeFourierDiff, inner_neg_left]

/-- Concrete witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`) demonstrating that `(ℰ T)_e = 1` whereas
`(χ̂_e, T) = -1` for `T = [{0}]`, so `(ℰ T)_e ≠ (χ̂_e, T)`. -/
theorem exists_cutLinearMap_ne_inner_edgeFourierDiff :
    ∃ (G : SimpleGraph (Fin 2)) (e : G.edgeSet) (T : EuclideanSpace ℝ (Finset (Fin 2))),
      cutLinearMap G T e = 1 ∧ inner ℝ (edgeFourierDiff G e) T = -1 ∧
        cutLinearMap G T e ≠ inner ℝ (edgeFourierDiff G e) T := by
  have he : s((0 : Fin 2), (1 : Fin 2)) ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet := by decide
  refine ⟨⊤, ⟨s(0, 1), he⟩, indicatorBasis {0}, ?_⟩
  have hcut : cutLinearMap (⊤ : SimpleGraph (Fin 2)) (indicatorBasis {0}) ⟨s(0, 1), he⟩ = 1 := by
    simp
  have hinn : inner ℝ (edgeFourierDiff (⊤ : SimpleGraph (Fin 2)) ⟨s(0, 1), he⟩)
      (indicatorBasis {0}) = -1 := by
    have hneg := cutLinearMap_apply_eq_neg_inner_edgeFourierDiff
      (⊤ : SimpleGraph (Fin 2)) (indicatorBasis {0}) ⟨s(0, 1), he⟩
    linarith
  exact ⟨hcut, hinn, by linarith⟩

/-- Fourier characterization of `safeSubspace G`:
`T ∈ safeSubspace G ↔ ∀ e : G.edgeSet, T̂(e) = T̂(∅)`. -/
theorem mem_safeSubspace_iff_fourierCoeff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : EuclideanSpace ℝ (Finset V)) :
    T ∈ safeSubspace G ↔
      ∀ e : G.edgeSet, fourierCoeff T (edgeVertices e.1) = fourierCoeff T ∅ := by
  rw [safeSubspace_eq_ker_cutLinearMap, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun e ↦ ?_
  rw [Pi.zero_apply, cutLinearMap_apply_eq_fourierCoeff]
  have hne : (2 : ℝ) ^ (Fintype.card V - 1) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hne, sub_eq_zero, eq_comm]

end EdgeFourierAction

section SafeFourierBasis

/-- The finset of 2-element vertex subsets corresponding to edges of `G`. -/
noncomputable def edgeVertexFinsets {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact G.edgeFinset.image edgeVertices

/-- Definitional expansion of `edgeVertexFinsets`. -/
theorem edgeVertexFinsets_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeVertexFinsets G = G.edgeFinset.image edgeVertices := by
  unfold edgeVertexFinsets
  convert rfl

@[simp]
theorem mem_edgeVertexFinsets_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (σ : Finset V) :
    σ ∈ edgeVertexFinsets G ↔ ∃ e ∈ G.edgeSet, edgeVertices e = σ := by
  classical
  rw [edgeVertexFinsets_def, Finset.mem_image]
  simp only [G.mem_edgeFinset]

/-- The empty subset never belongs to `edgeVertexFinsets G`. -/
theorem empty_notMem_edgeVertexFinsets {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∅ : Finset V) ∉ edgeVertexFinsets G := by
  rw [mem_edgeVertexFinsets_iff]
  rintro ⟨e, he, heq⟩
  exact (two_le_card_of_mem_edgeSet he).2 heq

/-- The cardinality of `edgeVertexFinsets G` equals `G.edgeFinset.card`. -/
theorem card_edgeVertexFinsets {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (edgeVertexFinsets G).card = G.edgeFinset.card := by
  classical
  rw [edgeVertexFinsets_def]
  refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ ?_
  exact edgeVertices_injective_on_edgeSet G (G.mem_edgeFinset.mp he₁)
    (G.mem_edgeFinset.mp he₂) heq

/-- For every simple graph `G` on a finite vertex type `V`, `|E| + 1 ≤ 2^{|V|}`. -/
theorem card_edgeFinset_add_one_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card + 1 ≤ 2 ^ Fintype.card V := by
  classical
  have hsub : insert (∅ : Finset V) (edgeVertexFinsets G) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hcard : (insert (∅ : Finset V) (edgeVertexFinsets G)).card ≤ 2 ^ Fintype.card V := by
    simpa [Fintype.card_finset] using Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (empty_notMem_edgeVertexFinsets G),
    card_edgeVertexFinsets] at hcard
  exact hcard

/-- The combined zero-mode Fourier basis vector `χ₀ = χ_∅ + ∑_{e ∈ E} χ_e`. -/
noncomputable def fourierZeroVector {V : Type*} [Fintype V]
    (G : SimpleGraph V) : EuclideanSpace ℝ (Finset V) := by
  classical
  exact fourierBasis ∅ + ∑ e : G.edgeSet, fourierBasis (edgeVertices e.1)

/-- Definitional expansion of `fourierZeroVector`. -/
theorem fourierZeroVector_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    fourierZeroVector G = fourierBasis ∅ + ∑ e : G.edgeSet, fourierBasis (edgeVertices e.1) := by
  unfold fourierZeroVector
  convert rfl

/-- Sum expression `χ₀ = ∑ σ ∈ insert ∅ (edgeVertexFinsets G), χ_σ`. -/
theorem fourierZeroVector_eq_sum_insert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    fourierZeroVector G = ∑ σ ∈ insert (∅ : Finset V) (edgeVertexFinsets G), fourierBasis σ := by
  classical
  rw [fourierZeroVector_def, Finset.sum_insert (empty_notMem_edgeVertexFinsets G)]
  congr 1
  rw [edgeVertexFinsets_def, Finset.sum_image]
  · exact (Finset.sum_subtype G.edgeFinset (fun e ↦ G.mem_edgeFinset)
      (fun e ↦ fourierBasis (edgeVertices e))).symm
  · intro e₁ he₁ e₂ he₂ heq
    exact edgeVertices_injective_on_edgeSet G (G.mem_edgeFinset.mp he₁)
      (G.mem_edgeFinset.mp he₂) heq

@[simp]
theorem fourierCoeff_fourierZeroVector {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (τ : Finset V) :
    fourierCoeff (fourierZeroVector G) τ =
      if τ = ∅ ∨ τ ∈ edgeVertexFinsets G then 1 else 0 := by
  rw [fourierZeroVector_eq_sum_insert G, fourierCoeff_sum]
  simp only [fourierCoeff_fourierBasis, Finset.sum_ite_eq', Finset.mem_insert]

/-- `χ₀` belongs to `safeSubspace G`. -/
theorem fourierZeroVector_mem_safeSubspace {V : Type*} [Fintype V] (G : SimpleGraph V) :
    fourierZeroVector G ∈ safeSubspace G := by
  classical
  rw [mem_safeSubspace_iff_fourierCoeff]
  intro e
  have hemem : edgeVertices e.1 ∈ edgeVertexFinsets G :=
    (mem_edgeVertexFinsets_iff G _).mpr ⟨e.1, e.2, rfl⟩
  simp [hemem]

/-- For `σ ≠ ∅` and `σ ∉ edgeVertexFinsets G`, `χ_σ` belongs to `safeSubspace G`. -/
theorem fourierBasis_mem_safeSubspace {V : Type*} [Fintype V] (G : SimpleGraph V)
    {σ : Finset V} (h0 : σ ≠ ∅) (he : σ ∉ edgeVertexFinsets G) :
    fourierBasis σ ∈ safeSubspace G := by
  classical
  rw [mem_safeSubspace_iff_fourierCoeff]
  intro e
  have hne1 : σ ≠ edgeVertices e.1 :=
    fun h ↦ he ((mem_edgeVertexFinsets_iff G _).mpr ⟨e.1, e.2, h.symm⟩)
  simp [h0, hne1]

/-- The finset of vertex subsets that are neither empty nor edge vertex pairs of `G`. -/
noncomputable def nonEdgeNonEmptyFinsets {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun σ ↦ σ ≠ ∅ ∧ σ ∉ edgeVertexFinsets G

/-- Definitional expansion of `nonEdgeNonEmptyFinsets`. -/
theorem nonEdgeNonEmptyFinsets_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    nonEdgeNonEmptyFinsets G = Finset.univ.filter fun σ ↦ σ ≠ ∅ ∧ σ ∉ edgeVertexFinsets G := by
  unfold nonEdgeNonEmptyFinsets
  convert rfl

@[simp]
theorem mem_nonEdgeNonEmptyFinsets_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (σ : Finset V) :
    σ ∈ nonEdgeNonEmptyFinsets G ↔ σ ≠ ∅ ∧ σ ∉ edgeVertexFinsets G := by
  classical
  rw [nonEdgeNonEmptyFinsets_def, Finset.mem_filter]
  simp

universe u

/-- Index type for the orthogonal Fourier basis of `safeSubspace G`: `none` indexes `χ₀`, and
`some ⟨σ, hσ⟩` indexes `χ_σ` for `σ ∈ nonEdgeNonEmptyFinsets G`. -/
abbrev SafeFourierIdx {V : Type u} [Fintype V] (G : SimpleGraph V) : Type u :=
  Option (nonEdgeNonEmptyFinsets G)

/-- The orthogonal Fourier basis family for `safeSubspace G`. -/
noncomputable def safeFourierVec {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SafeFourierIdx G → safeSubspace G
  | none => ⟨fourierZeroVector G, fourierZeroVector_mem_safeSubspace G⟩
  | some ⟨σ, hσ⟩ =>
    ⟨fourierBasis σ, fourierBasis_mem_safeSubspace G
      ((mem_nonEdgeNonEmptyFinsets_iff G σ).mp hσ).1
      ((mem_nonEdgeNonEmptyFinsets_iff G σ).mp hσ).2⟩

/-- Pairwise orthogonality and norm-squared formula for `safeFourierVec G`. -/
theorem inner_safeFourierVec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (i j : SafeFourierIdx G) :
    inner ℝ (safeFourierVec G i : EuclideanSpace ℝ (Finset V))
      (safeFourierVec G j : EuclideanSpace ℝ (Finset V)) =
      if i = j then
        match i with
        | none => (1 + (edgeVertexFinsets G).card : ℝ) * (2 : ℝ) ^ Fintype.card V
        | some _ => (2 : ℝ) ^ Fintype.card V
      else 0 := by
  rcases i with _ | ⟨σ₁, h₁⟩ <;> rcases j with _ | ⟨σ₂, h₂⟩
  · simp only [↓reduceIte, safeFourierVec]
    rw [fourierZeroVector_eq_sum_insert G, sum_inner]
    have hterm : ∀ σ ∈ insert (∅ : Finset V) (edgeVertexFinsets G),
        inner ℝ (fourierBasis σ)
          (∑ τ ∈ insert (∅ : Finset V) (edgeVertexFinsets G), fourierBasis τ) =
          (2 : ℝ) ^ Fintype.card V := by
      intro σ hσ
      rw [inner_sum]
      simp_rw [inner_fourierBasis, Finset.sum_ite_eq, hσ]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_insert_of_notMem (empty_notMem_edgeVertexFinsets G), nsmul_eq_mul]
    push_cast
    ring
  · have h₂' := (mem_nonEdgeNonEmptyFinsets_iff G σ₂).mp h₂
    have hne : (none : SafeFourierIdx G) ≠ some ⟨σ₂, h₂⟩ := by simp
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    simp only [safeFourierVec]
    rw [fourierZeroVector_eq_sum_insert G, sum_inner]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [inner_fourierBasis, ite_eq_right_iff]
    intro heq
    subst heq
    rcases Finset.mem_insert.mp hσ with h0 | he
    · exact False.elim (h₂'.1 h0)
    · exact False.elim (h₂'.2 he)
  · have h₁' := (mem_nonEdgeNonEmptyFinsets_iff G σ₁).mp h₁
    have hne : (some ⟨σ₁, h₁⟩ : SafeFourierIdx G) ≠ none := by simp
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    simp only [safeFourierVec]
    rw [fourierZeroVector_eq_sum_insert G, inner_sum]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    rw [inner_fourierBasis, ite_eq_right_iff]
    intro heq
    subst heq
    rcases Finset.mem_insert.mp hτ with h0 | he
    · exact False.elim (h₁'.1 h0)
    · exact False.elim (h₁'.2 he)
  · simp only [safeFourierVec, inner_fourierBasis]
    by_cases h12 : σ₁ = σ₂
    · subst h12
      simp
    · have hne : (some ⟨σ₁, h₁⟩ : SafeFourierIdx G) ≠ some ⟨σ₂, h₂⟩ :=
        fun h ↦ h12 (congrArg Subtype.val (Option.some.inj h))
      simp [h12, hne]

/-- Linear independence of `safeFourierVec G`. -/
theorem linearIndependent_safeFourierVec {V : Type*} [Fintype V] (G : SimpleGraph V) :
    LinearIndependent ℝ (safeFourierVec G) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : inner ℝ (safeFourierVec G i : EuclideanSpace ℝ (Finset V))
      ((∑ j : SafeFourierIdx G, c j • safeFourierVec G j : safeSubspace G) :
        EuclideanSpace ℝ (Finset V)) = 0 := by
    rw [hc]
    simp
  rw [Submodule.coe_sum] at h0
  simp_rw [Submodule.coe_smul_of_tower] at h0
  rw [inner_sum] at h0
  simp_rw [inner_smul_right, inner_safeFourierVec, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ] at h0
  simp only [↓reduceIte] at h0
  refine (mul_eq_zero.mp h0).resolve_right ?_
  cases i with
  | none => positivity
  | some _ => positivity

/-- Explicit expansion of every `T ∈ safeSubspace G` in `safeFourierVec G`. -/
theorem eq_sum_safeFourierVec {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T : EuclideanSpace ℝ (Finset V)} (hT : T ∈ safeSubspace G) :
    (⟨T, hT⟩ : safeSubspace G) =
      fourierCoeff T ∅ • safeFourierVec G none +
        ∑ σ : nonEdgeNonEmptyFinsets G,
          fourierCoeff T σ.1 • safeFourierVec G (some σ) := by
  classical
  ext τ
  have hexp := eq_sum_fourierCoeff_mul_fourierBasis T
  let S₀ : Finset (Finset V) := insert ∅ (edgeVertexFinsets G)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset V))
    (fun σ ↦ σ ∈ S₀) (fun σ ↦ fourierCoeff T σ • fourierBasis σ)).symm
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at hsplit
  rw [← hexp] at hsplit
  have hpart1 : ∑ σ ∈ S₀, fourierCoeff T σ • fourierBasis σ =
      fourierCoeff T ∅ • fourierZeroVector G := by
    rw [fourierZeroVector_eq_sum_insert G, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    change σ ∈ insert ∅ (edgeVertexFinsets G) at hσ
    simp only [Finset.mem_insert, mem_edgeVertexFinsets_iff] at hσ
    rcases hσ with rfl | ⟨e, he, rfl⟩
    · rfl
    · rw [(mem_safeSubspace_iff_fourierCoeff G T).mp hT ⟨e, he⟩]
  have hpart2 :
      (∑ σ ∈ Finset.univ.filter (fun σ ↦ σ ∉ S₀), fourierCoeff T σ • fourierBasis σ) =
        ∑ σ : nonEdgeNonEmptyFinsets G,
          fourierCoeff T σ.1 • fourierBasis σ.1 := by
    have hfeq : Finset.univ.filter (fun σ ↦ σ ∉ S₀) = nonEdgeNonEmptyFinsets G := by
      ext σ
      simp [S₀, not_or]
    rw [hfeq]
    exact (Finset.sum_coe_sort (nonEdgeNonEmptyFinsets G)
      (fun σ ↦ fourierCoeff T σ • fourierBasis σ)).symm
  rw [hpart1, hpart2] at hsplit
  have hval := congrArg (fun f : EuclideanSpace ℝ (Finset V) ↦ f τ) hsplit
  simpa [safeFourierVec] using hval

/-- Bundled orthogonal Fourier basis of `safeSubspace G`. -/
noncomputable def safeFourierBasis {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Basis (SafeFourierIdx G) ℝ (safeSubspace G) :=
  Basis.mk (linearIndependent_safeFourierVec G) fun ⟨T, hT⟩ _ ↦ by
    rw [eq_sum_safeFourierVec G hT]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)) ?_
    exact Submodule.sum_smul_mem _ _ fun σ _ ↦ Submodule.subset_span ⟨some σ, rfl⟩

/-- Dimension formula for the codimension-one safe subspace:
`dim(safeSubspace G) = 2^{|V|} - |E|`. -/
theorem finrank_safeSubspace {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Module.finrank ℝ (safeSubspace G) = 2 ^ Fintype.card V - G.edgeFinset.card := by
  classical
  rw [Module.finrank_eq_card_basis (safeFourierBasis G)]
  let S₀ : Finset (Finset V) := insert ∅ (edgeVertexFinsets G)
  have hcard_sub : Fintype.card (nonEdgeNonEmptyFinsets G) =
      ((Finset.univ : Finset (Finset V)) \ S₀).card := by
    rw [Fintype.card_coe]
    congr 1
    ext σ
    simp [S₀, not_or]
  have hsdiff : ((Finset.univ : Finset (Finset V)) \ S₀).card =
      2 ^ Fintype.card V - S₀.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ,
      Fintype.card_finset]
  have hcardS₀ : S₀.card = 1 + G.edgeFinset.card := by
    rw [Finset.card_insert_of_notMem (empty_notMem_edgeVertexFinsets G),
      card_edgeVertexFinsets, add_comm]
  rw [Fintype.card_option, hcard_sub, hsdiff, hcardS₀]
  have hle := card_edgeFinset_add_one_le G
  omega

/-- Gram matrix of `{χ̂_e}`: `(χ̂_{e₁}, χ̂_{e₂}) = 2^{|V|-1}` on the diagonal and `2^{|V|-2}`
off the diagonal. -/
theorem inner_edgeFourierDiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    inner ℝ (edgeFourierDiff G e₁) (edgeFourierDiff G e₂) =
      if e₁ = e₂ then (2 : ℝ) ^ (Fintype.card V - 1)
      else (2 : ℝ) ^ (Fintype.card V - 2) := by
  have h2le : 2 ≤ Fintype.card V := (two_le_card_of_mem_edgeSet e₁.2).1
  have hne1 : edgeVertices e₁.1 ≠ ∅ := (two_le_card_of_mem_edgeSet e₁.2).2
  have hne2 : edgeVertices e₂.1 ≠ ∅ := (two_le_card_of_mem_edgeSet e₂.2).2
  have hpow1 : (2 : ℝ) ^ Fintype.card V = 2 * (2 : ℝ) ^ (Fintype.card V - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpow2 : (2 : ℝ) ^ Fintype.card V = 4 * (2 : ℝ) ^ (Fintype.card V - 2) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, ← pow_add, Nat.add_sub_cancel' h2le]
  rw [edgeFourierDiff_def, edgeFourierDiff_def, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, inner_sub_right]
  by_cases h12 : e₁ = e₂
  · subst h12
    simp only [↓reduceIte, inner_fourierBasis, hne1, Ne.symm hne1, conj_trivial, hpow1]
    ring
  · have hvne : edgeVertices e₁.1 ≠ edgeVertices e₂.1 :=
      fun h ↦ h12 (Subtype.ext (edgeVertices_injective_on_edgeSet G e₁.2 e₂.2 h))
    simp only [h12, ↓reduceIte, inner_fourierBasis, hvne, hne1, Ne.symm hne2, conj_trivial, hpow2]
    ring

/-- Every `χ̂_e` belongs to `(safeSubspace G)ᗮ`. -/
theorem edgeFourierDiff_mem_orthogonal {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet) :
    edgeFourierDiff G e ∈ (safeSubspace G)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro T hT
  have h0 : cutLinearMap G T e = 0 := by
    rw [safeSubspace_eq_ker_cutLinearMap, LinearMap.mem_ker] at hT
    exact congrFun hT e
  rw [cutLinearMap_apply_eq_neg_inner_edgeFourierDiff, neg_eq_zero] at h0
  rw [real_inner_comm]
  exact h0

/-- Linear independence of `{χ̂_e | e ∈ G.edgeSet}`. -/
theorem linearIndependent_edgeFourierDiff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    LinearIndependent ℝ (edgeFourierDiff G) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc e
  have hcoeff := congrArg (fun T ↦ fourierCoeff T (edgeVertices e.1)) hc
  rw [fourierCoeff_zero, fourierCoeff_sum] at hcoeff
  have hne : (∅ : Finset V) ≠ edgeVertices e.1 := (two_le_card_of_mem_edgeSet e.2).2.symm
  have hterm : ∀ x : G.edgeSet,
      fourierCoeff (c x • edgeFourierDiff G x) (edgeVertices e.1) =
        if x = e then (1 / 2 : ℝ) * c x else 0 := by
    intro x
    rw [edgeFourierDiff_def, fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_sub,
      fourierCoeff_fourierBasis, fourierCoeff_fourierBasis,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim, sub_zero]
    by_cases hxe : x = e
    · subst hxe
      simp
      ring
    · have hvne : edgeVertices x.1 ≠ edgeVertices e.1 :=
        fun h ↦ hxe (Subtype.ext (edgeVertices_injective_on_edgeSet G x.2 e.2 h))
      simp [hxe, hvne]
  simp_rw [hterm] at hcoeff
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
  linarith

/-- Spanning property `span {χ̂_e | e ∈ G.edgeSet} = (safeSubspace G)ᗮ`. -/
theorem span_edgeFourierDiff_eq_orthogonal {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Submodule.span ℝ (Set.range (edgeFourierDiff G)) = (safeSubspace G)ᗮ := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    exact edgeFourierDiff_mem_orthogonal G e
  · intro T hT
    have hlin : T ∈ Submodule.span ℝ (Set.range (fun e : G.edgeSet ↦ edgeIndicator G e.1)) := by
      have horth := safeSubspace_eq_orthogonal_span G
      rw [horth, Submodule.orthogonal_orthogonal] at hT
      exact hT
    clear hT
    induction hlin using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨e, rfl⟩
      change edgeIndicator G e.1 ∈ Submodule.span ℝ (Set.range (edgeFourierDiff G))
      rw [edgeIndicator_eq_neg_edgeFourierDiff]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨e, rfl⟩)
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx => exact Submodule.smul_mem _ a hx

/-- Bundled basis `{χ̂_e | e ∈ G.edgeSet}` of `(safeSubspace G)ᗮ`. -/
noncomputable def orthogonalFourierBasis {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Basis G.edgeSet ℝ (safeSubspace G)ᗮ :=
  Basis.mk ((linearIndependent_edgeFourierDiff G).codRestrict (safeSubspace G)ᗮ
    (fun e ↦ edgeFourierDiff_mem_orthogonal G e)) fun ⟨T, hT⟩ _ ↦ by
      have hspan : T ∈ Submodule.span ℝ (Set.range (edgeFourierDiff G)) := by
        rw [span_edgeFourierDiff_eq_orthogonal]
        exact hT
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hspan ⊢
      rcases hspan with ⟨c, hc⟩
      refine ⟨c, Subtype.ext ?_⟩
      rw [Finsupp.sum, Submodule.coe_sum]
      simpa [Finsupp.sum] using hc

end SafeFourierBasis

section Path3Example

/-- The 3-vertex path graph `P₃` (`0 - 1 - 2`) on `Fin 3`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidability of adjacency in `path3Graph`. -/
instance instDecidableRelPath3GraphAdj : DecidableRel path3Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 1)))

/-- The safe subspace of `P₃` has dimension `2³ - 2 = 6`. -/
theorem finrank_safeSubspace_path3Graph :
    Module.finrank ℝ (safeSubspace path3Graph) = 6 := by
  rw [finrank_safeSubspace]
  have hedge : path3Graph.edgeFinset.card = 2 := by decide
  rw [hedge]
  norm_num

private lemma finset_fin3_cases (τ : Finset (Fin 3)) :
    τ = ∅ ∨ τ = {0} ∨ τ = {1} ∨ τ = {2} ∨ τ = {0, 1} ∨ τ = {0, 2} ∨ τ = {1, 2} ∨
      τ = {0, 1, 2} := by
  by_cases h0 : (0 : Fin 3) ∈ τ <;> by_cases h1 : (1 : Fin 3) ∈ τ <;>
    by_cases h2 : (2 : Fin 3) ∈ τ <;>
    simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun x ↦ by
      fin_cases x <;> simp [h0, h1, h2]))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun x ↦ by fin_cases x <;> simp [h0, h1, h2]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun x ↦ by
      fin_cases x <;> simp [h0, h1, h2])))))
  · exact Or.inr (Or.inl fun x ↦ by fin_cases x <;> simp [h0, h1, h2])
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun x ↦ by
      fin_cases x <;> simp [h0, h1, h2]))))))
  · exact Or.inr (Or.inr (Or.inl fun x ↦ by fin_cases x <;> simp [h0, h1, h2]))
  · exact Or.inr (Or.inr (Or.inr (Or.inl fun x ↦ by fin_cases x <;> simp [h0, h1, h2])))
  · exact Or.inl fun x ↦ by fin_cases x <;> simp [h0, h1, h2]

/-- Explicit indicator-basis expansions of the five non-edge Fourier basis elements
`χ_{0}`, `χ_{1}`, `χ_{2}`, `χ_{0, 2}`, and `χ_{0, 1, 2}` on `Fin 3`. -/
theorem fourierBasis_path3Graph_eq :
    fourierBasis ({0} : Finset (Fin 3)) =
      indicatorBasis ∅ - indicatorBasis {0} + indicatorBasis {1} + indicatorBasis {2} -
        indicatorBasis {0, 1} - indicatorBasis {0, 2} + indicatorBasis {1, 2} -
        indicatorBasis {0, 1, 2} ∧
    fourierBasis ({1} : Finset (Fin 3)) =
      indicatorBasis ∅ + indicatorBasis {0} - indicatorBasis {1} + indicatorBasis {2} -
        indicatorBasis {0, 1} + indicatorBasis {0, 2} - indicatorBasis {1, 2} -
        indicatorBasis {0, 1, 2} ∧
    fourierBasis ({2} : Finset (Fin 3)) =
      indicatorBasis ∅ + indicatorBasis {0} + indicatorBasis {1} - indicatorBasis {2} +
        indicatorBasis {0, 1} - indicatorBasis {0, 2} - indicatorBasis {1, 2} -
        indicatorBasis {0, 1, 2} ∧
    fourierBasis ({0, 2} : Finset (Fin 3)) =
      indicatorBasis ∅ - indicatorBasis {0} + indicatorBasis {1} - indicatorBasis {2} -
        indicatorBasis {0, 1} + indicatorBasis {0, 2} - indicatorBasis {1, 2} +
        indicatorBasis {0, 1, 2} ∧
    fourierBasis ({0, 1, 2} : Finset (Fin 3)) =
      indicatorBasis ∅ - indicatorBasis {0} - indicatorBasis {1} - indicatorBasis {2} +
        indicatorBasis {0, 1} + indicatorBasis {0, 2} + indicatorBasis {1, 2} -
        indicatorBasis {0, 1, 2} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext τ;
      rcases finset_fin3_cases τ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [fourierBasis_apply, indicatorBasis_apply, Finset.ext_iff, Fin.forall_fin_succ])

/-- Explicit evaluation of `χ₀ = χ_∅ + χ_{0, 1} + χ_{1, 2}` for `P₃` in the indicator basis. -/
theorem fourierZeroVector_path3Graph_eq :
    fourierZeroVector path3Graph =
      (3 : ℝ) • indicatorBasis ∅ + indicatorBasis {0} - indicatorBasis {1} + indicatorBasis {2} +
        indicatorBasis {0, 1} - indicatorBasis {0, 2} + indicatorBasis {1, 2} +
        (3 : ℝ) • indicatorBasis {0, 1, 2} := by
  rw [fourierZeroVector_eq_sum_insert path3Graph]
  have hins : insert (∅ : Finset (Fin 3)) (edgeVertexFinsets path3Graph) =
      {∅, {0, 1}, {1, 2}} := by
    ext σ
    rw [Finset.mem_insert, mem_edgeVertexFinsets_iff]
    constructor
    · rintro (rfl | ⟨e, he, rfl⟩)
      · simp
      · induction e using Sym2.ind with
        | _ u v =>
          rw [edgeVertices_sym2]
          change path3Graph.Adj u v at he
          revert he
          fin_cases u <;> fin_cases v <;> decide
    · intro hσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨s(0, 1), by simp [path3Graph], edgeVertices_sym2 0 1⟩
      · exact Or.inr ⟨s(1, 2), by simp [path3Graph], edgeVertices_sym2 1 2⟩
  rw [hins]
  have hsum3 : ∀ f : Finset (Fin 3) → EuclideanSpace ℝ (Finset (Fin 3)),
      ∑ x ∈ ({∅, {0, 1}, {1, 2}} : Finset (Finset (Fin 3))), f x =
        f ∅ + f {0, 1} + f {1, 2} := by
    intro f
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      add_assoc]
  rw [hsum3]
  ext τ
  rcases finset_fin3_cases τ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [fourierBasis_apply, Finset.ext_iff, Fin.forall_fin_succ] <;> norm_num

end Path3Example

end Papers.arxiv_2508_21276
