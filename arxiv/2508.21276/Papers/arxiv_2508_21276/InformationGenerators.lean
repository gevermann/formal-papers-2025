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

public import Papers.arxiv_2508_21276.GraphFourierBasis

/-!
# Information-Theoretic Generators and Cut-Kernel Inclusion

Formalization of the tripartite-to-mutual-information identity (Sections 1 and 6) and the first
half of Section 3.2 of Mark Van Raamsdonk, *Finite entropy sums in quantum field theory*
(`arXiv:2508.21276v1`): the four information-theoretic generator classes `T₀`, `T_σ`, `T_{σ, τ}`,
and `T_{σ, τ, υ}`, their span `𝒯_G^*`, and the inclusion `𝒯_G^* ≤ ker ℰ = 𝒯_G`.

## Main declarations

* `Papers.arxiv_2508_21276.emptyInfoVec`, `Papers.arxiv_2508_21276.complDiffVec`,
  `Papers.arxiv_2508_21276.mutualInfoVec`, and `Papers.arxiv_2508_21276.tripartiteInfoVec`:
  the four classes of information-theoretic subset vectors on `EuclideanSpace ℝ (Finset V)`.
* `Papers.arxiv_2508_21276.tripartiteInfoVec_eq_mutualInfoVec`: algebraic decomposition
  `T_{σ, τ, υ} = T_{σ, τ} + T_{σ, υ} - T_{σ, τ ∪ υ}`.
* `Papers.arxiv_2508_21276.infoGeneratorSet` and `Papers.arxiv_2508_21276.infoSubspace`: the
  generator set and spanned subspace `𝒯_G^*`.
* `Papers.arxiv_2508_21276.infoSubspace_le_ker_cutLinearMap` and
  `Papers.arxiv_2508_21276.infoSubspace_le_safeSubspace`: inclusion `𝒯_G^* ≤ ker ℰ = 𝒯_G`.

## Source correspondence

* Section 1 (`main.tex:136–140`) and Section 6 (`main.tex:771`):
  `tripartiteInfoVec_eq_mutualInfoVec`.
* Section 3.2, Definition (`\label{def:T14}`, `main.tex:379–386`): `emptyInfoVec`,
  `complDiffVec`, `mutualInfoVec`, `tripartiteInfoVec`, `infoGeneratorSet`, `infoSubspace`.
* Section 3.2, Lemma (`\label{lem:inkernel}`, `main.tex:393–396, 402–411`):
  `cutLinearMap_emptyInfoVec`, `cutLinearMap_complDiffVec`, `cutLinearMap_mutualInfoVec`,
  `cutLinearMap_tripartiteInfoVec`, `infoSubspace_le_ker_cutLinearMap`,
  `infoSubspace_le_safeSubspace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21276

section InformationGenerators

/-- The empty-set information vector `T₀ = [∅]` assigning `1` to `∅` and `0` to all nonempty
subsets. -/
noncomputable def emptyInfoVec {V : Type*} : EuclideanSpace ℝ (Finset V) :=
  indicatorBasis ∅

/-- Definitional expansion of `emptyInfoVec`. -/
theorem emptyInfoVec_def {V : Type*} :
    emptyInfoVec (V := V) = indicatorBasis ∅ := by
  rfl

@[simp]
theorem emptyInfoVec_apply {V : Type*} [DecidableEq V] (τ : Finset V) :
    emptyInfoVec τ = if τ = ∅ then 1 else 0 := by
  rw [emptyInfoVec_def, indicatorBasis_apply]

/-- The complement-difference information vector `T_σ = [σ] - [σᶜ]` for a vertex subset `σ`. -/
noncomputable def complDiffVec {V : Type*} [Fintype V] (σ : Finset V) :
    EuclideanSpace ℝ (Finset V) := by
  classical
  exact indicatorBasis σ - indicatorBasis σᶜ

/-- Definitional expansion of `complDiffVec`. -/
theorem complDiffVec_def {V : Type*} [Fintype V] [DecidableEq V] (σ : Finset V) :
    complDiffVec σ = indicatorBasis σ - indicatorBasis σᶜ := by
  unfold complDiffVec
  convert rfl

@[simp]
theorem complDiffVec_apply {V : Type*} [Fintype V] [DecidableEq V] (σ τ : Finset V) :
    complDiffVec σ τ = (if τ = σ then 1 else 0) - (if τ = σᶜ then 1 else 0) := by
  rw [complDiffVec_def, WithLp.ofLp_sub, Pi.sub_apply, indicatorBasis_apply, indicatorBasis_apply]

/-- Complement antisymmetry `T_{σᶜ} = -T_σ`. -/
theorem complDiffVec_compl {V : Type*} [Fintype V] [DecidableEq V] (σ : Finset V) :
    complDiffVec σᶜ = -complDiffVec σ := by
  rw [complDiffVec_def, complDiffVec_def, compl_compl, neg_sub]

/-- The mutual-information vector `T_{σ, τ} = [σ] + [τ] - [σ ∪ τ]` for vertex subsets `σ, τ`. -/
noncomputable def mutualInfoVec {V : Type*} (σ τ : Finset V) :
    EuclideanSpace ℝ (Finset V) := by
  classical
  exact indicatorBasis σ + indicatorBasis τ - indicatorBasis (σ ∪ τ)

/-- Definitional expansion of `mutualInfoVec`. -/
theorem mutualInfoVec_def {V : Type*} [DecidableEq V] (σ τ : Finset V) :
    mutualInfoVec σ τ = indicatorBasis σ + indicatorBasis τ - indicatorBasis (σ ∪ τ) := by
  unfold mutualInfoVec
  convert rfl

@[simp]
theorem mutualInfoVec_apply {V : Type*} [DecidableEq V] (σ τ χ : Finset V) :
    mutualInfoVec σ τ χ =
      (if χ = σ then 1 else 0) + (if χ = τ then 1 else 0) - (if χ = σ ∪ τ then 1 else 0) := by
  rw [mutualInfoVec_def]
  simp

/-- Symmetry `T_{σ, τ} = T_{τ, σ}` of the mutual-information vector. -/
theorem mutualInfoVec_comm {V : Type*} (σ τ : Finset V) :
    mutualInfoVec σ τ = mutualInfoVec τ σ := by
  classical
  rw [mutualInfoVec_def, mutualInfoVec_def, Finset.union_comm, add_comm (indicatorBasis σ)]

/-- Degeneration `T_{∅, τ} = T₀` when the first subset is empty. -/
@[simp]
theorem mutualInfoVec_empty_left {V : Type*} (τ : Finset V) :
    mutualInfoVec ∅ τ = emptyInfoVec := by
  classical
  rw [mutualInfoVec_def, emptyInfoVec_def, Finset.empty_union, add_sub_cancel_right]

/-- The tripartite-information vector
`T_{σ, τ, υ} = [σ] + [τ] + [υ] - [σ ∪ τ] - [σ ∪ υ] - [τ ∪ υ] + [σ ∪ τ ∪ υ]`. -/
noncomputable def tripartiteInfoVec {V : Type*} (σ τ υ : Finset V) :
    EuclideanSpace ℝ (Finset V) := by
  classical
  exact indicatorBasis σ + indicatorBasis τ + indicatorBasis υ -
    indicatorBasis (σ ∪ τ) - indicatorBasis (σ ∪ υ) - indicatorBasis (τ ∪ υ) +
    indicatorBasis (σ ∪ τ ∪ υ)

/-- Definitional expansion of `tripartiteInfoVec`. -/
theorem tripartiteInfoVec_def {V : Type*} [DecidableEq V] (σ τ υ : Finset V) :
    tripartiteInfoVec σ τ υ =
      indicatorBasis σ + indicatorBasis τ + indicatorBasis υ -
        indicatorBasis (σ ∪ τ) - indicatorBasis (σ ∪ υ) - indicatorBasis (τ ∪ υ) +
        indicatorBasis (σ ∪ τ ∪ υ) := by
  unfold tripartiteInfoVec
  convert rfl

@[simp]
theorem tripartiteInfoVec_apply {V : Type*} [DecidableEq V] (σ τ υ χ : Finset V) :
    tripartiteInfoVec σ τ υ χ =
      (if χ = σ then 1 else 0) + (if χ = τ then 1 else 0) + (if χ = υ then 1 else 0) -
        (if χ = σ ∪ τ then 1 else 0) - (if χ = σ ∪ υ then 1 else 0) -
        (if χ = τ ∪ υ then 1 else 0) + (if χ = σ ∪ τ ∪ υ then 1 else 0) := by
  rw [tripartiteInfoVec_def]
  simp

/-- Degeneration `T_{∅, τ, υ} = T₀` when the first subset is empty. -/
@[simp]
theorem tripartiteInfoVec_empty_left {V : Type*} (τ υ : Finset V) :
    tripartiteInfoVec ∅ τ υ = emptyInfoVec := by
  classical
  rw [tripartiteInfoVec_def, emptyInfoVec_def, Finset.empty_union, Finset.empty_union]
  abel

/-- Algebraic identity expressing tripartite information in terms of mutual informations:
`T_{σ, τ, υ} = T_{σ, τ} + T_{σ, υ} - T_{σ, τ ∪ υ}`. -/
theorem tripartiteInfoVec_eq_mutualInfoVec {V : Type*} [DecidableEq V] (σ τ υ : Finset V) :
    tripartiteInfoVec σ τ υ =
      mutualInfoVec σ τ + mutualInfoVec σ υ - mutualInfoVec σ (τ ∪ υ) := by
  rw [tripartiteInfoVec_def, mutualInfoVec_def, mutualInfoVec_def, mutualInfoVec_def,
    ← Finset.union_assoc]
  abel

/-- The four-family information generator set of a simple graph `G`: `T₀`, all complement
differences `T_σ`, mutual informations `T_{σ, τ}` of disjoint non-adjacent vertex subsets, and
tripartite informations `T_{σ, τ, υ}` of pairwise disjoint vertex subsets. -/
def infoGeneratorSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Set (EuclideanSpace ℝ (Finset V)) :=
  {T | T = emptyInfoVec ∨
    (∃ σ : Finset V, T = complDiffVec σ) ∨
    (∃ σ τ : Finset V, Disjoint σ τ ∧ (∀ u ∈ σ, ∀ v ∈ τ, ¬G.Adj u v) ∧
      T = mutualInfoVec σ τ) ∨
    (∃ σ τ υ : Finset V, Disjoint σ τ ∧ Disjoint σ υ ∧ Disjoint τ υ ∧
      T = tripartiteInfoVec σ τ υ)}

@[simp]
theorem mem_infoGeneratorSet_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : EuclideanSpace ℝ (Finset V)) :
    T ∈ infoGeneratorSet G ↔
      T = emptyInfoVec ∨
      (∃ σ : Finset V, T = complDiffVec σ) ∨
      (∃ σ τ : Finset V, Disjoint σ τ ∧ (∀ u ∈ σ, ∀ v ∈ τ, ¬G.Adj u v) ∧
        T = mutualInfoVec σ τ) ∨
      (∃ σ τ υ : Finset V, Disjoint σ τ ∧ Disjoint σ υ ∧ Disjoint τ υ ∧
        T = tripartiteInfoVec σ τ υ) := by
  rfl

/-- The information-theoretic subspace `𝒯_G^*` spanned by `infoGeneratorSet G`. -/
noncomputable def infoSubspace {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Submodule ℝ (EuclideanSpace ℝ (Finset V)) :=
  Submodule.span ℝ (infoGeneratorSet G)

/-- Definitional expansion of `infoSubspace`. -/
theorem infoSubspace_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    infoSubspace G = Submodule.span ℝ (infoGeneratorSet G) := by
  rfl

/-- `T₀` belongs to `infoSubspace G`. -/
theorem emptyInfoVec_mem_infoSubspace {V : Type*} [Fintype V] (G : SimpleGraph V) :
    emptyInfoVec ∈ infoSubspace G := by
  exact Submodule.subset_span (Or.inl rfl)

/-- Every complement difference `T_σ` belongs to `infoSubspace G`. -/
theorem complDiffVec_mem_infoSubspace {V : Type*} [Fintype V]
    (G : SimpleGraph V) (σ : Finset V) :
    complDiffVec σ ∈ infoSubspace G := by
  exact Submodule.subset_span (Or.inr (Or.inl ⟨σ, rfl⟩))

/-- Every mutual-information vector `T_{σ, τ}` of disjoint non-adjacent subsets belongs to
`infoSubspace G`. -/
theorem mutualInfoVec_mem_infoSubspace {V : Type*} [Fintype V] (G : SimpleGraph V)
    {σ τ : Finset V} (hdisj : Disjoint σ τ) (hnoadj : ∀ u ∈ σ, ∀ v ∈ τ, ¬G.Adj u v) :
    mutualInfoVec σ τ ∈ infoSubspace G := by
  exact Submodule.subset_span (Or.inr (Or.inr (Or.inl ⟨σ, τ, hdisj, hnoadj, rfl⟩)))

/-- Every tripartite-information vector `T_{σ, τ, υ}` of pairwise disjoint subsets belongs to
`infoSubspace G`. -/
theorem tripartiteInfoVec_mem_infoSubspace {V : Type*} [Fintype V] (G : SimpleGraph V)
    {σ τ υ : Finset V} (hστ : Disjoint σ τ) (hσυ : Disjoint σ υ) (hτυ : Disjoint τ υ) :
    tripartiteInfoVec σ τ υ ∈ infoSubspace G := by
  exact Submodule.subset_span (Or.inr (Or.inr (Or.inr ⟨σ, τ, υ, hστ, hσυ, hτυ, rfl⟩)))

end InformationGenerators

section KernelInclusion

/-- The empty-set vector `T₀` lies in the kernel of `cutLinearMap G` since `cutMap G ∅ = ∅`. -/
@[simp]
theorem cutLinearMap_emptyInfoVec {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cutLinearMap G emptyInfoVec = 0 := by
  classical
  rw [emptyInfoVec_def, cutLinearMap_indicatorBasis]
  ext e
  simp

/-- `T₀` belongs to `safeSubspace G`. -/
theorem emptyInfoVec_mem_safeSubspace {V : Type*} [Fintype V] (G : SimpleGraph V) :
    emptyInfoVec ∈ safeSubspace G := by
  rw [safeSubspace_eq_ker_cutLinearMap, LinearMap.mem_ker, cutLinearMap_emptyInfoVec]

/-- Every complement difference `T_σ` lies in `ker (cutLinearMap G)` because `δ(σᶜ) = δ(σ)`. -/
@[simp]
theorem cutLinearMap_complDiffVec {V : Type*} [Fintype V]
    (G : SimpleGraph V) (σ : Finset V) :
    cutLinearMap G (complDiffVec σ) = 0 := by
  classical
  rw [complDiffVec_def, map_sub, cutLinearMap_indicatorBasis, cutLinearMap_indicatorBasis]
  simp_rw [cutMap_compl]
  exact sub_self _

/-- Every complement difference `T_σ` belongs to `safeSubspace G`. -/
theorem complDiffVec_mem_safeSubspace {V : Type*} [Fintype V]
    (G : SimpleGraph V) (σ : Finset V) :
    complDiffVec σ ∈ safeSubspace G := by
  rw [safeSubspace_eq_ker_cutLinearMap, LinearMap.mem_ker, cutLinearMap_complDiffVec]

/-- For disjoint subsets `σ, τ` with no edges between them, `T_{σ, τ}` lies in
`ker (cutLinearMap G)` because `δ(σ ∪ τ)` is the disjoint union of `δ(σ)` and `δ(τ)`. -/
theorem cutLinearMap_mutualInfoVec {V : Type*} [Fintype V] (G : SimpleGraph V)
    {σ τ : Finset V} (hdisj : Disjoint σ τ) (hnoadj : ∀ u ∈ σ, ∀ v ∈ τ, ¬G.Adj u v) :
    cutLinearMap G (mutualInfoVec σ τ) = 0 := by
  classical
  rw [mutualInfoVec_def, map_sub, map_add, cutLinearMap_indicatorBasis,
    cutLinearMap_indicatorBasis, cutLinearMap_indicatorBasis]
  ext e
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, charVec_apply]
  obtain ⟨hun, hnotboth⟩ := mem_cutMap_union_of_disjoint_not_adj G hdisj hnoadj e.1
  by_cases h1 : e.1 ∈ cutMap G σ <;> by_cases h2 : e.1 ∈ cutMap G τ
  · exact False.elim (hnotboth ⟨h1, h2⟩)
  · have hu : e.1 ∈ cutMap G (σ ∪ τ) := hun.mpr (Or.inl h1)
    simp [h1, h2, hu]
  · have hu : e.1 ∈ cutMap G (σ ∪ τ) := hun.mpr (Or.inr h2)
    simp [h1, h2, hu]
  · have hu : e.1 ∉ cutMap G (σ ∪ τ) := fun h ↦ (hun.mp h).elim h1 h2
    simp [h1, h2, hu]

/-- Every mutual-information vector `T_{σ, τ}` of disjoint non-adjacent subsets belongs to
`safeSubspace G`. -/
theorem mutualInfoVec_mem_safeSubspace {V : Type*} [Fintype V] (G : SimpleGraph V)
    {σ τ : Finset V} (hdisj : Disjoint σ τ) (hnoadj : ∀ u ∈ σ, ∀ v ∈ τ, ¬G.Adj u v) :
    mutualInfoVec σ τ ∈ safeSubspace G := by
  rw [safeSubspace_eq_ker_cutLinearMap, LinearMap.mem_ker,
    cutLinearMap_mutualInfoVec G hdisj hnoadj]

/-- For pairwise disjoint subsets `σ, τ, υ`, `T_{σ, τ, υ}` lies in `ker (cutLinearMap G)` by
counting cut contributions according to whether `0`, `1`, or `2` of `{σ, τ, υ}` contain
endpoints of each edge. -/
theorem cutLinearMap_tripartiteInfoVec {V : Type*} [Fintype V] (G : SimpleGraph V)
    {σ τ υ : Finset V} (hστ : Disjoint σ τ) (hσυ : Disjoint σ υ) (hτυ : Disjoint τ υ) :
    cutLinearMap G (tripartiteInfoVec σ τ υ) = 0 := by
  classical
  rw [tripartiteInfoVec_def]
  simp only [map_add, map_sub, cutLinearMap_indicatorBasis]
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, charVec_apply, sym2_mem_cutMap_iff,
      hadj, true_and, Finset.mem_union]
    have hu1 : u ∈ σ → u ∈ τ → False := fun a b ↦ Finset.disjoint_left.mp hστ a b
    have hu2 : u ∈ σ → u ∈ υ → False := fun a b ↦ Finset.disjoint_left.mp hσυ a b
    have hu3 : u ∈ τ → u ∈ υ → False := fun a b ↦ Finset.disjoint_left.mp hτυ a b
    have hv1 : v ∈ σ → v ∈ τ → False := fun a b ↦ Finset.disjoint_left.mp hστ a b
    have hv2 : v ∈ σ → v ∈ υ → False := fun a b ↦ Finset.disjoint_left.mp hσυ a b
    have hv3 : v ∈ τ → v ∈ υ → False := fun a b ↦ Finset.disjoint_left.mp hτυ a b
    by_cases h1 : u ∈ σ <;> by_cases h2 : u ∈ τ <;> by_cases h3 : u ∈ υ <;>
      by_cases k1 : v ∈ σ <;> by_cases k2 : v ∈ τ <;> by_cases k3 : v ∈ υ
    all_goals try exact False.elim (hu1 h1 h2)
    all_goals try exact False.elim (hu2 h1 h3)
    all_goals try exact False.elim (hu3 h2 h3)
    all_goals try exact False.elim (hv1 k1 k2)
    all_goals try exact False.elim (hv2 k1 k3)
    all_goals try exact False.elim (hv3 k2 k3)
    all_goals simp [h1, h2, h3, k1, k2, k3]

/-- Every tripartite-information vector `T_{σ, τ, υ}` of pairwise disjoint subsets belongs to
`safeSubspace G`. -/
theorem tripartiteInfoVec_mem_safeSubspace {V : Type*} [Fintype V] (G : SimpleGraph V)
    {σ τ υ : Finset V} (hστ : Disjoint σ τ) (hσυ : Disjoint σ υ) (hτυ : Disjoint τ υ) :
    tripartiteInfoVec σ τ υ ∈ safeSubspace G := by
  rw [safeSubspace_eq_ker_cutLinearMap, LinearMap.mem_ker,
    cutLinearMap_tripartiteInfoVec G hστ hσυ hτυ]

/-- Inclusion `𝒯_G^* ≤ ker ℰ` of the information-generator span inside the kernel of the
boundary operator. -/
theorem infoSubspace_le_ker_cutLinearMap {V : Type*} [Fintype V] (G : SimpleGraph V) :
    infoSubspace G ≤ LinearMap.ker (cutLinearMap G) := by
  rw [infoSubspace_def, Submodule.span_le]
  rintro T hT
  rw [mem_infoGeneratorSet_iff] at hT
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  rcases hT with rfl | ⟨σ, rfl⟩ | ⟨σ, τ, hdisj, hnoadj, rfl⟩ | ⟨σ, τ, υ, hστ, hσυ, hτυ, rfl⟩
  · exact cutLinearMap_emptyInfoVec G
  · exact cutLinearMap_complDiffVec G σ
  · exact cutLinearMap_mutualInfoVec G hdisj hnoadj
  · exact cutLinearMap_tripartiteInfoVec G hστ hσυ hτυ

/-- Inclusion `𝒯_G^* ≤ 𝒯_G` of the information-generator span inside `safeSubspace G`. -/
theorem infoSubspace_le_safeSubspace {V : Type*} [Fintype V] (G : SimpleGraph V) :
    infoSubspace G ≤ safeSubspace G := by
  rw [safeSubspace_eq_ker_cutLinearMap]
  exact infoSubspace_le_ker_cutLinearMap G

end KernelInclusion

end Papers.arxiv_2508_21276
