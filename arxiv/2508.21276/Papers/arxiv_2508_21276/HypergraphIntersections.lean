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

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Papers.arxiv_2508_21276.BooleanTransforms

/-!
# Hypergraph Bipartitions and Safe Entropy Subspace

Formalization of Section 4 and the first half of Section 4.1 (Definition 4.1 and Lemma 4.2) of
Mark Van Raamsdonk, *Finite entropy sums in quantum field theory* (`arXiv:2508.21276v1`):
higher-codimension region intersections modeled by a hypergraph `H : Hypergraph V`, bipartition
indicator vectors `g_{a, b}`, the safe subspace `𝒯_H`, and its Boolean Fourier characterization.

## Main declarations

* `Papers.arxiv_2508_21276.hypergraphIntersections`, `Papers.arxiv_2508_21276.IsBipartition`,
  `Papers.arxiv_2508_21276.bipartitionIndicator`, and
  `Papers.arxiv_2508_21276.hypergraphSafeSubspace`: the family `ℐ_H = ⋃_{m ≥ 2} H_m`,
  nontrivial bipartitions `{a, b}` of `I ∈ ℐ_H`, bipartition indicator vectors `g_{a, b}`, and the
  hypergraph safe subspace `𝒯_H` defined by cut-sum cancellation.
* `Papers.arxiv_2508_21276.inner_bipartitionIndicator_fourierBasis` and
  `Papers.arxiv_2508_21276.mem_hypergraphSafeSubspace_iff_fourierCoeff_of_subset`: inner product
  `(g_{a, b}, χ_σ)` and subset-even Fourier characterization of `𝒯_H`.

## Source correspondence

* Section 4 (`main.tex:535`) and Definition (`\label{gencond}`, `main.tex:538–550`):
  `hypergraphIntersections`, `IsBipartition`, `bipartitionIndicator`, `hypergraphSafeSubspace`,
  `mem_hypergraphSafeSubspace_iff_sum_eq_zero`, `mem_hypergraphSafeSubspace_iff`,
  `hypergraphSafeSubspace_eq_orthogonal_span`.
* Lemma (`\label{FourLemma}`, `main.tex:556–559`, proof `main.tex:570–620`):
  `inner_bipartitionIndicator_fourierBasis`,
  `mem_hypergraphSafeSubspace_iff_fourierCoeff_of_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21276

open scoped symmDiff

section HypergraphSafeSubspace

/-- The family `ℐ_H` of higher-codimension intersections of a hypergraph `H`: all vertex subsets
`I : Finset V` of cardinality at least `2` belonging to `H.edgeSet`. -/
noncomputable def hypergraphIntersections {V : Type*} [Fintype V]
    (H : Hypergraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun I : Finset V ↦ 2 ≤ I.card ∧ (I : Set V) ∈ H.edgeSet

/-- Definitional expansion of `hypergraphIntersections`. -/
theorem hypergraphIntersections_def {V : Type*} [Fintype V] (H : Hypergraph V) :
    hypergraphIntersections H = by
      classical exact Finset.univ.filter fun I : Finset V ↦
        2 ≤ I.card ∧ (I : Set V) ∈ H.edgeSet := by
  unfold hypergraphIntersections; rfl

@[simp]
theorem mem_hypergraphIntersections_iff {V : Type*} [Fintype V]
    (H : Hypergraph V) (I : Finset V) :
    I ∈ hypergraphIntersections H ↔ 2 ≤ I.card ∧ (I : Set V) ∈ H.edgeSet := by
  classical rw [hypergraphIntersections_def]; simp

/-- Predicate stating that `{a, b}` is a bipartition of `I`: `a` and `b` are nonempty, disjoint
vertex subsets whose union is `I`. -/
def IsBipartition {V : Type*} (I a b : Finset V) : Prop := by
  classical exact a.Nonempty ∧ b.Nonempty ∧ Disjoint a b ∧ a ∪ b = I

@[simp]
theorem isBipartition_iff {V : Type*} [DecidableEq V] (I a b : Finset V) :
    IsBipartition I a b ↔ a.Nonempty ∧ b.Nonempty ∧ Disjoint a b ∧ a ∪ b = I := by
  unfold IsBipartition
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [Finset.ext_iff, Finset.mem_union]

/-- Symmetry of bipartitions: if `{a, b}` is a bipartition of `I`, then `{b, a}` is a bipartition
of `I`. -/
theorem IsBipartition.symm {V : Type*} {I a b : Finset V} (h : IsBipartition I a b) :
    IsBipartition I b a := by
  classical
  rw [isBipartition_iff] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Finset.union_comm, h.2.2.2]⟩

/-- Bipartition indicator vector `g_{a, b} ∈ EuclideanSpace ℝ (Finset V)` taking value `1` on
subsets `σ` with `(a ∪ b) ∩ σ = a` or `(a ∪ b) ∩ σ = b` and `0` otherwise. -/
noncomputable def bipartitionIndicator {V : Type*}
    (a b : Finset V) : EuclideanSpace ℝ (Finset V) := by
  classical
  exact WithLp.toLp 2 fun σ ↦ if (a ∪ b) ∩ σ = a ∨ (a ∪ b) ∩ σ = b then 1 else 0

/-- Definitional expansion of `bipartitionIndicator`. -/
theorem bipartitionIndicator_def {V : Type*} [DecidableEq V] (a b : Finset V) :
    bipartitionIndicator a b =
      WithLp.toLp 2 fun σ ↦ if (a ∪ b) ∩ σ = a ∨ (a ∪ b) ∩ σ = b then 1 else 0 := by
  unfold bipartitionIndicator; ext σ; simp only
  split_ifs with h₁ h₂ h₂
  · rfl
  · simp only [Finset.ext_iff, Finset.mem_inter, Finset.mem_union] at h₁ h₂; contradiction
  · simp only [Finset.ext_iff, Finset.mem_inter, Finset.mem_union] at h₁ h₂; contradiction
  · rfl

@[simp]
theorem bipartitionIndicator_apply {V : Type*} [DecidableEq V] (a b σ : Finset V) :
    bipartitionIndicator a b σ = if (a ∪ b) ∩ σ = a ∨ (a ∪ b) ∩ σ = b then 1 else 0 := by
  rw [bipartitionIndicator_def]

/-- Symmetry `g_{a, b} = g_{b, a}` of the bipartition indicator vector. -/
theorem bipartitionIndicator_comm {V : Type*} (a b : Finset V) :
    bipartitionIndicator a b = bipartitionIndicator b a := by
  classical ext σ; simp only [bipartitionIndicator_apply, Finset.union_comm a b]
  split_ifs with h₁ h₂ <;> tauto

private lemma union_inter_eq_left_iff {V : Type*} [DecidableEq V]
    {a b : Finset V} (hab : Disjoint a b) (σ : Finset V) :
    (a ∪ b) ∩ σ = a ↔ a ⊆ σ ∧ Disjoint b σ := by
  constructor
  · intro h
    refine ⟨fun x hxa ↦ (Finset.mem_inter.mp (h.symm ▸ hxa)).2,
      Finset.disjoint_left.mpr fun x hxb hxσ ↦ ?_⟩
    exact Finset.disjoint_left.mp hab
      (h ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_right a hxb, hxσ⟩) hxb
  · rintro ⟨haσ, hbσ⟩
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hx, hxσ⟩ ↦ hx.resolve_right fun hxb ↦ Finset.disjoint_left.mp hbσ hxb hxσ,
      fun hxa ↦ ⟨Or.inl hxa, haσ hxa⟩⟩

private lemma union_inter_eq_right_iff {V : Type*} [DecidableEq V]
    {a b : Finset V} (hab : Disjoint a b) (σ : Finset V) :
    (a ∪ b) ∩ σ = b ↔ Disjoint a σ ∧ b ⊆ σ := by
  rw [Finset.union_comm, union_inter_eq_left_iff hab.symm, and_comm]

/-- For disjoint subsets `a` and `b` not both empty, the inner product `(g_{a, b}, T)` equals the
sum of `T(σ)` over `σ` containing `a` and disjoint from `b` plus the sum over `σ` disjoint from
`a` and containing `b`. -/
theorem inner_bipartitionIndicator_left {V : Type*} [Fintype V] [DecidableEq V]
    {a b : Finset V} (hne : a.Nonempty ∨ b.Nonempty) (hab : Disjoint a b)
    (T : EuclideanSpace ℝ (Finset V)) :
    inner ℝ (bipartitionIndicator a b) T =
      (∑ σ ∈ Finset.univ.filter (fun σ ↦ a ⊆ σ ∧ Disjoint b σ), T σ) +
        (∑ σ ∈ Finset.univ.filter (fun σ ↦ Disjoint a σ ∧ b ⊆ σ), T σ) := by
  rw [inner_eq_sum]
  simp_rw [bipartitionIndicator_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  have hfeq : Finset.univ.filter (fun σ ↦ (a ∪ b) ∩ σ = a ∨ (a ∪ b) ∩ σ = b) =
      Finset.univ.filter (fun σ ↦ a ⊆ σ ∧ Disjoint b σ) ∪
        Finset.univ.filter (fun σ ↦ Disjoint a σ ∧ b ⊆ σ) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
      union_inter_eq_left_iff hab, union_inter_eq_right_iff hab]
  have hdisj : Disjoint (Finset.univ.filter fun σ ↦ a ⊆ σ ∧ Disjoint b σ)
      (Finset.univ.filter fun σ ↦ Disjoint a σ ∧ b ⊆ σ) := by
    rw [Finset.disjoint_filter]; intro σ _ ⟨haσ, hbσ⟩ ⟨haσ', hbσ'⟩
    rcases hne with ⟨x, hxa⟩ | ⟨x, hxb⟩
    · exact Finset.disjoint_left.mp haσ' hxa (haσ hxa)
    · exact Finset.disjoint_left.mp hbσ hxb (hbσ' hxb)
  rw [hfeq, Finset.sum_union hdisj]

/-- The hypergraph safe subspace `𝒯_H` of real functions `T` on vertex subsets satisfying the
bipartition cancellation condition across every intersection `I ∈ hypergraphIntersections H` and
every bipartition `{a, b}` of `I`. -/
noncomputable def hypergraphSafeSubspace {V : Type*} [Fintype V] (H : Hypergraph V) :
    Submodule ℝ (EuclideanSpace ℝ (Finset V)) where
  carrier :=
    {T | ∀ I ∈ hypergraphIntersections H, ∀ a b : Finset V, IsBipartition I a b →
      (∑ σ ∈ @Finset.filter (Finset V) (fun σ ↦ a ⊆ σ ∧ Disjoint b σ)
          (Classical.decPred _) Finset.univ, T σ) +
        (∑ σ ∈ @Finset.filter (Finset V) (fun σ ↦ Disjoint a σ ∧ b ⊆ σ)
          (Classical.decPred _) Finset.univ, T σ) = 0}
  add_mem' {T₁ T₂} h₁ h₂ I hI a b hab := by
    simp only [WithLp.ofLp_add, Pi.add_apply, Finset.sum_add_distrib]
    linarith [h₁ I hI a b hab, h₂ I hI a b hab]
  zero_mem' _ _ _ _ _ := by simp
  smul_mem' c {T} h I hI a b hab := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← mul_add,
      h I hI a b hab, mul_zero]

/-- Characterization of `hypergraphSafeSubspace H` directly by the two-sum cancellation equation
over bipartitions `{a, b}` of intersections `I ∈ hypergraphIntersections H`. -/
theorem mem_hypergraphSafeSubspace_iff_sum_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (T : EuclideanSpace ℝ (Finset V)) :
    T ∈ hypergraphSafeSubspace H ↔
      ∀ I ∈ hypergraphIntersections H, ∀ a b : Finset V, IsBipartition I a b →
        (∑ σ ∈ Finset.univ.filter (fun σ ↦ a ⊆ σ ∧ Disjoint b σ), T σ) +
          (∑ σ ∈ Finset.univ.filter (fun σ ↦ Disjoint a σ ∧ b ⊆ σ), T σ) = 0 := by
  change (∀ I ∈ hypergraphIntersections H, ∀ a b : Finset V, IsBipartition I a b → _) ↔ _
  refine forall₄_congr fun I _ a b ↦ imp_congr_right fun _ ↦ ?_
  have hf₁ : @Finset.filter (Finset V) (fun σ ↦ a ⊆ σ ∧ Disjoint b σ)
      (Classical.decPred _) Finset.univ = Finset.univ.filter (fun σ ↦ a ⊆ σ ∧ Disjoint b σ) := by
    ext σ; simp
  have hf₂ : @Finset.filter (Finset V) (fun σ ↦ Disjoint a σ ∧ b ⊆ σ)
      (Classical.decPred _) Finset.univ = Finset.univ.filter (fun σ ↦ Disjoint a σ ∧ b ⊆ σ) := by
    ext σ; simp
  rw [hf₁, hf₂]

@[simp]
theorem mem_hypergraphSafeSubspace_iff {V : Type*} [Fintype V]
    (H : Hypergraph V) (T : EuclideanSpace ℝ (Finset V)) :
    T ∈ hypergraphSafeSubspace H ↔
      ∀ I ∈ hypergraphIntersections H, ∀ a b : Finset V, IsBipartition I a b →
        inner ℝ (bipartitionIndicator a b) T = 0 := by
  classical
  rw [mem_hypergraphSafeSubspace_iff_sum_eq_zero]
  refine forall₄_congr fun I _ a b ↦ imp_congr_right fun hab ↦ ?_
  rw [isBipartition_iff] at hab
  rw [inner_bipartitionIndicator_left (Or.inl hab.1) hab.2.2.1 T]

/-- `hypergraphSafeSubspace H` equals the orthogonal complement of the span of bipartition
indicators `g_{a, b}` ranging over all bipartitions `{a, b}` of intersections `I ∈ ℐ_H`. -/
theorem hypergraphSafeSubspace_eq_orthogonal_span {V : Type*} [Fintype V] (H : Hypergraph V) :
    hypergraphSafeSubspace H =
      (Submodule.span ℝ
        {g : EuclideanSpace ℝ (Finset V) |
          ∃ I ∈ hypergraphIntersections H, ∃ a b : Finset V,
            IsBipartition I a b ∧ bipartitionIndicator a b = g})ᗮ := by
  ext T
  rw [mem_hypergraphSafeSubspace_iff, Submodule.mem_orthogonal]
  refine ⟨fun hT x hx ↦ ?_, fun hT I hI a b hab ↦
    hT (bipartitionIndicator a b) (Submodule.subset_span ⟨I, hI, a, b, hab, rfl⟩)⟩
  induction hx using Submodule.span_induction with
  | mem _ hy => rcases hy with ⟨I, hI, a, b, hab, rfl⟩; exact hT I hI a b hab
  | zero => exact inner_zero_left _
  | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]

/-- The finset `I_E` of even-cardinality vertex subsets (unconditionally including `∅`) that are
contained in at least one intersection `I ∈ hypergraphIntersections H`. -/
noncomputable def evenIntersectionSubsets {V : Type*} [Fintype V]
    (H : Hypergraph V) : Finset (Finset V) := by
  classical
  exact insert ∅
    (Finset.univ.filter fun σ : Finset V ↦ Even σ.card ∧ ∃ I ∈ hypergraphIntersections H, σ ⊆ I)

/-- Definitional expansion of `evenIntersectionSubsets`. -/
theorem evenIntersectionSubsets_def {V : Type*} [Fintype V] [DecidableEq V] (H : Hypergraph V) :
    evenIntersectionSubsets H = insert ∅
      (Finset.univ.filter fun σ : Finset V ↦
        Even σ.card ∧ ∃ I ∈ hypergraphIntersections H, σ ⊆ I) := by
  unfold evenIntersectionSubsets; ext σ; simp

@[simp]
theorem mem_evenIntersectionSubsets_iff {V : Type*} [Fintype V]
    (H : Hypergraph V) (σ : Finset V) :
    σ ∈ evenIntersectionSubsets H ↔
      σ = ∅ ∨ (Even σ.card ∧ ∃ I ∈ hypergraphIntersections H, σ ⊆ I) := by
  classical rw [evenIntersectionSubsets_def]; simp

/-- The empty set always belongs to `evenIntersectionSubsets H`. -/
theorem empty_mem_evenIntersectionSubsets {V : Type*} [Fintype V] (H : Hypergraph V) :
    ∅ ∈ evenIntersectionSubsets H := by simp

/-- Every subset in `evenIntersectionSubsets H` has even cardinality. -/
theorem even_card_of_mem_evenIntersectionSubsets {V : Type*} [Fintype V]
    {H : Hypergraph V} {σ : Finset V} (hσ : σ ∈ evenIntersectionSubsets H) :
    Even σ.card := by
  rcases (mem_evenIntersectionSubsets_iff H σ).mp hσ with rfl | ⟨heven, _⟩
  · simp
  · exact heven

/-- Every nonempty subset in `evenIntersectionSubsets H` is contained in some intersection
`I ∈ hypergraphIntersections H`. -/
theorem subset_intersection_of_mem_evenIntersectionSubsets_of_nonempty {V : Type*} [Fintype V]
    {H : Hypergraph V} {σ : Finset V} (hσ : σ ∈ evenIntersectionSubsets H) (hne : σ.Nonempty) :
    ∃ I ∈ hypergraphIntersections H, σ ⊆ I := by
  rcases (mem_evenIntersectionSubsets_iff H σ).mp hσ with rfl | ⟨_, hI⟩
  · simp at hne
  · exact hI

end HypergraphSafeSubspace

section HypergraphFourierCharacterization

private lemma sum_filter_subset_disjoint_neg_one_pow {V : Type*} [Fintype V] [DecidableEq V]
    {I x y σ : Finset V} (hxy : Disjoint x y) (hu : x ∪ y = I) (hσI : σ ⊆ I) :
    (∑ τ ∈ Finset.univ.filter (fun τ ↦ x ⊆ τ ∧ Disjoint y τ), (-1 : ℝ) ^ (σ ∩ τ).card) =
      (2 : ℝ) ^ (Fintype.card V - I.card) * (-1 : ℝ) ^ (σ ∩ x).card := by
  have hbij :
      (∑ τ ∈ Finset.univ.filter (fun τ ↦ x ⊆ τ ∧ Disjoint y τ), (-1 : ℝ) ^ (σ ∩ τ).card) =
        ∑ φ ∈ Iᶜ.powerset, (-1 : ℝ) ^ (σ ∩ (x ∪ φ)).card := by
    refine (Finset.sum_nbij' (fun φ ↦ x ∪ φ) (fun τ ↦ τ ∩ Iᶜ) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · intro φ hφ
      have hφI : Disjoint I φ :=
        Finset.subset_compl_iff_disjoint_left.mp (Finset.mem_powerset.mp hφ)
      rw [← hu] at hφI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.subset_union_left,
        Finset.disjoint_union_right.mpr ⟨hxy.symm, (Finset.disjoint_union_left.mp hφI).2⟩⟩
    · exact fun _ _ ↦ Finset.mem_powerset.mpr Finset.inter_subset_right
    · intro φ hφ
      have hφc : φ ⊆ Iᶜ := Finset.mem_powerset.mp hφ
      have hxI : x ⊆ I := hu ▸ Finset.subset_union_left
      ext v
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      exact ⟨fun ⟨h, hvI⟩ ↦ h.resolve_left fun hvx ↦ hvI (hxI hvx),
        fun hvφ ↦ ⟨Or.inr hvφ, Finset.mem_compl.mp (hφc hvφ)⟩⟩
    · intro τ hτ
      rcases (Finset.mem_filter.mp hτ).2 with ⟨hxτ, hyτ⟩
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      refine ⟨fun h ↦ h.elim (fun hvx ↦ hxτ hvx) And.left, fun hvτ ↦ ?_⟩
      by_cases hvI : v ∈ I
      · rcases Finset.mem_union.mp (hu ▸ hvI) with hvx | hvy
        · exact Or.inl hvx
        · exact False.elim (Finset.disjoint_left.mp hyτ hvy hvτ)
      · exact Or.inr ⟨hvτ, hvI⟩
  rw [hbij]
  have hconst : ∀ φ ∈ Iᶜ.powerset, (-1 : ℝ) ^ (σ ∩ (x ∪ φ)).card = (-1 : ℝ) ^ (σ ∩ x).card := by
    intro φ hφ
    have hφI : Disjoint I φ :=
      Finset.subset_compl_iff_disjoint_left.mp (Finset.mem_powerset.mp hφ)
    have hσφ : σ ∩ φ = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hσI hφI)
    rw [Finset.inter_union_distrib_left, hσφ, Finset.union_empty]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powerset, Finset.card_compl,
    nsmul_eq_mul]
  push_cast
  rfl

/-- Inner product of a bipartition indicator `g_{a, b}` with a Boolean Fourier basis vector `χ_σ`:
for `{a, b}` a bipartition of `I`, `(g_{a, b}, χ_σ)` equals
`2^{|V| - |I|} ((-1)^{|σ ∩ a|} + (-1)^{|σ ∩ b|})` when `σ ⊆ I` and `0` otherwise. -/
theorem inner_bipartitionIndicator_fourierBasis {V : Type*} [Fintype V] [DecidableEq V]
    {I a b : Finset V} (hab : IsBipartition I a b) (σ : Finset V) :
    inner ℝ (bipartitionIndicator a b) (fourierBasis σ) =
      if σ ⊆ I then
        (2 : ℝ) ^ (Fintype.card V - I.card) *
          ((-1 : ℝ) ^ (σ ∩ a).card + (-1 : ℝ) ^ (σ ∩ b).card)
      else 0 := by
  obtain ⟨ha, _, hd, hu⟩ := (isBipartition_iff I a b).mp hab
  split_ifs with hσI
  · rw [inner_bipartitionIndicator_left (Or.inl ha) hd (fourierBasis σ)]
    simp_rw [fourierBasis_apply]
    have h₁ := sum_filter_subset_disjoint_neg_one_pow hd hu hσI
    have hswap :
        Finset.univ.filter (fun τ ↦ Disjoint a τ ∧ b ⊆ τ) =
          Finset.univ.filter (fun τ ↦ b ⊆ τ ∧ Disjoint a τ) := by
      ext τ; simp [and_comm]
    have h₂ := sum_filter_subset_disjoint_neg_one_pow hd.symm (by rw [Finset.union_comm, hu]) hσI
    rw [hswap, h₁, h₂, mul_add]
  · obtain ⟨i, hiσ, hiI⟩ := Finset.not_subset.mp hσI
    rw [inner_eq_sum]
    refine Finset.sum_involution (fun τ _ ↦ τ ∆ {i}) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ by simp)
    · intro τ _
      have hinter : (a ∪ b) ∩ (τ ∆ {i}) = (a ∪ b) ∩ τ := by
        rw [hu]; ext x
        by_cases hxi : x = i <;> simp [Finset.mem_symmDiff, hxi, hiI]
      rw [bipartitionIndicator_apply, bipartitionIndicator_apply, hinter, fourierBasis_apply,
        fourierBasis_apply, neg_one_pow_card_inter_symmDiff_singleton σ τ i]
      simp [hiσ]
    · intro τ _ _ h
      have h' : τ ∆ (τ ∆ {i}) = τ ∆ τ := symmDiff_comm τ (τ ∆ {i}) ▸ congrArg (· ∆ τ) h
      rw [symmDiff_symmDiff_cancel_left τ {i}, symmDiff_self, Finset.bot_eq_empty] at h'
      exact Finset.singleton_ne_empty i h'

private lemma neg_one_pow_add_neg_one_pow_inter_bipartition {V : Type*} [DecidableEq V]
    {I a b σ : Finset V} (hd : Disjoint a b) (hu : a ∪ b = I) (hσI : σ ⊆ I) :
    (-1 : ℝ) ^ (σ ∩ a).card + (-1 : ℝ) ^ (σ ∩ b).card =
      if Even σ.card then 2 * (-1 : ℝ) ^ (σ ∩ a).card else 0 := by
  have hcard : σ.card = (σ ∩ a).card + (σ ∩ b).card := by
    have hunion : (σ ∩ a) ∪ (σ ∩ b) = σ := by
      rw [← Finset.inter_union_distrib_left, hu, Finset.inter_eq_left.mpr hσI]
    conv_lhs => rw [← hunion]
    exact Finset.card_union_of_disjoint
      (hd.mono Finset.inter_subset_right Finset.inter_subset_right)
  have hsq : (-1 : ℝ) ^ (σ ∩ a).card * (-1 : ℝ) ^ (σ ∩ a).card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hfactor :
      (-1 : ℝ) ^ (σ ∩ a).card + (-1 : ℝ) ^ (σ ∩ b).card =
        (-1 : ℝ) ^ (σ ∩ a).card * (1 + (-1 : ℝ) ^ σ.card) := by
    rw [hcard, pow_add, mul_add, mul_one, ← mul_assoc, hsq, one_mul]
  rw [hfactor]
  split_ifs with heven
  · rw [heven.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.mp heven).neg_one_pow]; ring

/-- For a bipartition `{a, b}` of `I`, `(g_{a, b}, T) = 0` holds if and only if the weighted sum
of even-order Fourier coefficients `∑_{σ ⊆ I, |σ| even} T̂(σ) (-1)^{|σ ∩ a|}` vanishes. -/
theorem inner_bipartitionIndicator_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {I a b : Finset V} (hab : IsBipartition I a b) (T : EuclideanSpace ℝ (Finset V)) :
    inner ℝ (bipartitionIndicator a b) T = 0 ↔
      ∑ σ ∈ I.powerset.filter (fun s ↦ Even s.card),
        fourierCoeff T σ * (-1 : ℝ) ^ (σ ∩ a).card = 0 := by
  obtain ⟨_, _, hd, hu⟩ := (isBipartition_iff I a b).mp hab
  have hexp :
      inner ℝ (bipartitionIndicator a b) T =
        ((2 : ℝ) ^ (Fintype.card V - I.card) * 2) *
          ∑ σ ∈ I.powerset.filter (fun s ↦ Even s.card),
            fourierCoeff T σ * (-1 : ℝ) ^ (σ ∩ a).card := by
    conv_lhs => rw [eq_sum_fourierCoeff_mul_fourierBasis T]
    rw [inner_sum]
    simp_rw [inner_smul_right, inner_bipartitionIndicator_fourierBasis hab, mul_ite, mul_zero,
      ← Finset.sum_filter]
    have hpow : Finset.univ.filter (fun σ : Finset V ↦ σ ⊆ I) = I.powerset := by
      ext σ; simp [Finset.mem_powerset]
    rw [hpow]
    have hterm : ∀ σ ∈ I.powerset,
        fourierCoeff T σ * ((2 : ℝ) ^ (Fintype.card V - I.card) *
          ((-1 : ℝ) ^ (σ ∩ a).card + (-1 : ℝ) ^ (σ ∩ b).card)) =
          if Even σ.card then
            ((2 : ℝ) ^ (Fintype.card V - I.card) * 2) *
              (fourierCoeff T σ * (-1 : ℝ) ^ (σ ∩ a).card)
          else 0 := by
      intro σ hσ
      rw [neg_one_pow_add_neg_one_pow_inter_bipartition hd hu (Finset.mem_powerset.mp hσ)]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  rw [hexp, mul_eq_zero]
  exact or_iff_right (by positivity)

private lemma all_bipartition_inner_eq_zero_iff_even_fourierCoeff {V : Type*} [Fintype V]
    {I : Finset V} (hI2 : 2 ≤ I.card) (T : EuclideanSpace ℝ (Finset V)) :
    (∀ a b : Finset V, IsBipartition I a b → inner ℝ (bipartitionIndicator a b) T = 0) ↔
      ∀ τ ⊆ I, Even τ.card → fourierCoeff T τ = fourierCoeff T ∅ := by
  classical
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  let I' : Finset V := I.erase v₀
  have hv₀I' : v₀ ∉ I' := Finset.notMem_erase v₀ I
  let e : Finset V → Finset V := fun σ ↦ if Even σ.card then σ else insert v₀ σ
  have he_mem : ∀ σ ∈ I'.powerset, e σ ∈ I.powerset.filter (fun s ↦ Even s.card) := by
    intro σ hσ
    have hσI' : σ ⊆ I' := Finset.mem_powerset.mp hσ
    have hσI : σ ⊆ I := hσI'.trans (Finset.erase_subset v₀ I)
    simp only [Finset.mem_filter, Finset.mem_powerset, e]
    split_ifs with hev
    · exact ⟨hσI, hev⟩
    · rw [Finset.card_insert_of_notMem fun h ↦ hv₀I' (hσI' h)]
      exact ⟨Finset.insert_subset_iff.mpr ⟨hv₀, hσI⟩, (Nat.not_even_iff_odd.mp hev).add_one⟩
  have he_inv_left : ∀ σ ∈ I'.powerset, (e σ).erase v₀ = σ := by
    intro σ hσ
    have hv₀σ : v₀ ∉ σ := fun h ↦ hv₀I' (Finset.mem_powerset.mp hσ h)
    simp only [e]; split_ifs
    · exact Finset.erase_eq_of_notMem hv₀σ
    · exact Finset.erase_insert hv₀σ
  have he_inv_right : ∀ τ ∈ I.powerset.filter (fun s ↦ Even s.card), e (τ.erase v₀) = τ := by
    intro τ hτ
    obtain ⟨_, hev⟩ := Finset.mem_filter.mp hτ
    by_cases hv₀τ : v₀ ∈ τ
    · have hnot : ¬Even (τ.erase v₀).card := fun hev' ↦
        (Nat.not_even_iff_odd.mpr (Finset.card_erase_add_one hv₀τ ▸ hev'.add_one)) hev
      simp only [e, hnot, ↓reduceIte, Finset.insert_erase hv₀τ]
    · rw [Finset.erase_eq_of_notMem hv₀τ]; simp [e, hev]
  have he_sum : ∀ c ∈ I'.powerset,
      (∑ τ ∈ I.powerset.filter (fun s ↦ Even s.card),
          fourierCoeff T τ * (-1 : ℝ) ^ (τ ∩ c).card) =
        ∑ σ ∈ I'.powerset, fourierCoeff T (e σ) * (-1 : ℝ) ^ (σ ∩ c).card := by
    intro c hc
    have hv₀c : v₀ ∉ c := fun h ↦ hv₀I' (Finset.mem_powerset.mp hc h)
    refine (Finset.sum_nbij' e (fun τ ↦ τ.erase v₀) he_mem
      (fun τ hτ ↦ Finset.mem_powerset.mpr
        (Finset.erase_subset_erase v₀ (Finset.mem_powerset.mp (Finset.mem_filter.mp hτ).1)))
      he_inv_left he_inv_right fun σ _ ↦ ?_).symm
    have hinter : e σ ∩ c = σ ∩ c := by
      simp only [e]; split_ifs
      · rfl
      · ext x; by_cases hxv : x = v₀ <;> simp [hxv, hv₀c]
    rw [hinter]
  let emb : Finset ↥I' → Finset V := fun S ↦ S.map ⟨Subtype.val, Subtype.val_injective⟩
  let res : Finset V → Finset ↥I' := fun s ↦ Finset.univ.filter fun u : ↥I' ↦ u.1 ∈ s
  have hemb_mem : ∀ S : Finset ↥I', emb S ∈ I'.powerset := fun S ↦
    Finset.mem_powerset.mpr fun _ hx ↦ by rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
  have hres_emb : ∀ S : Finset ↥I', res (emb S) = S := fun S ↦ by ext u; simp [res, emb]
  have hemb_res : ∀ s ∈ I'.powerset, emb (res s) = s := by
    intro s hs; ext x
    simp only [emb, res, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, hus, hux⟩ ↦ hux ▸ hus,
      fun hxs ↦ ⟨⟨x, Finset.mem_powerset.mp hs hxs⟩, hxs, rfl⟩⟩
  let C : EuclideanSpace ℝ (Finset ↥I') :=
    ∑ S : Finset ↥I', fourierCoeff T (e (emb S)) • fourierBasis S
  have hC_apply : ∀ S₀ : Finset ↥I',
      C S₀ = ∑ σ ∈ I'.powerset, fourierCoeff T (e σ) * (-1 : ℝ) ^ (σ ∩ emb S₀).card := by
    intro S₀
    simp only [C, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      fourierBasis_apply]
    refine Finset.sum_nbij' emb res (fun S _ ↦ hemb_mem S) (fun _ _ ↦ Finset.mem_univ _)
      (fun S _ ↦ hres_emb S) hemb_res fun S _ ↦ ?_
    rw [← Finset.map_inter, Finset.card_map]
  have hC_fourier : ∀ S : Finset ↥I', fourierCoeff C S = fourierCoeff T (e (emb S)) := fun S ↦ by
    simp only [C, fourierCoeff_sum, fourierCoeff_smul, fourierCoeff_fourierBasis, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have mkBip : ∀ c ∈ I'.powerset, c.Nonempty → IsBipartition I c (I \ c) := fun c hc hne ↦
    (isBipartition_iff I c (I \ c)).mpr
      ⟨hne, ⟨v₀, Finset.mem_sdiff.mpr ⟨hv₀, fun h ↦ hv₀I' (Finset.mem_powerset.mp hc h)⟩⟩,
        disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset
          ((Finset.mem_powerset.mp hc).trans (Finset.erase_subset v₀ I))⟩
  constructor
  · intro hall τ hτI hτeven
    have hC_zero : ∀ S₀ : Finset ↥I', S₀ ≠ ∅ → C S₀ = 0 := by
      intro S₀ hS₀
      have hab := mkBip (emb S₀) (hemb_mem S₀)
        (Finset.map_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hS₀))
      rw [hC_apply S₀, ← he_sum (emb S₀) (hemb_mem S₀)]
      exact (inner_bipartitionIndicator_eq_zero_iff hab T).mp (hall _ _ hab)
    have hC_eq : C = C ∅ • indicatorBasis (∅ : Finset ↥I') := by
      conv_lhs => rw [eq_sum_indicatorBasis C]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ↥I')),
        Finset.sum_eq_zero fun S₀ hS₀ ↦ by
          rw [hC_zero S₀ (Finset.ne_of_mem_erase hS₀), zero_smul],
        add_zero]
    have hC_const : ∀ S : Finset ↥I', fourierCoeff C S = fourierCoeff C ∅ := fun S ↦ by
      rw [hC_eq, fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_indicatorBasis,
        fourierCoeff_indicatorBasis]
      simp
    have hτ_er : τ.erase v₀ ∈ I'.powerset :=
      Finset.mem_powerset.mpr (Finset.erase_subset_erase v₀ hτI)
    have hkey := hC_const (res (τ.erase v₀))
    rw [hC_fourier, hC_fourier, hemb_res (τ.erase v₀) hτ_er,
      he_inv_right τ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hτI, hτeven⟩)] at hkey
    simpa [emb, e] using hkey
  · intro hconst a b hab
    have hsub_zero : ∀ c ∈ I'.powerset, c.Nonempty →
        inner ℝ (bipartitionIndicator c (I \ c)) T = 0 := by
      intro c hc hne
      rw [inner_bipartitionIndicator_eq_zero_iff (mkBip c hc hne), he_sum c hc]
      have hrc_ne : res c ≠ ∅ := fun h0 ↦ by
        have heq := hemb_res c hc; rw [h0] at heq; simp only [emb, Finset.map_empty] at heq
        exact hne.ne_empty heq.symm
      have hc_eq := hC_apply (res c); rw [hemb_res c hc] at hc_eq; rw [← hc_eq]
      simp only [C, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, fourierBasis_apply]
      have hterm : ∀ S : Finset ↥I',
          fourierCoeff T (e (emb S)) * (-1 : ℝ) ^ (S ∩ res c).card =
            fourierCoeff T ∅ * (-1 : ℝ) ^ (res c ∩ S).card *
              (-1 : ℝ) ^ ((∅ : Finset ↥I') ∩ S).card := by
        intro S
        obtain ⟨hsub, hev⟩ := Finset.mem_filter.mp (he_mem (emb S) (hemb_mem S))
        rw [hconst (e (emb S)) (Finset.mem_powerset.mp hsub) hev, Finset.inter_comm S (res c)]
        simp
      simp_rw [hterm, mul_assoc, ← Finset.mul_sum, sum_neg_one_pow_card_inter_mul (res c) ∅,
        ite_eq_right_iff.mpr fun h ↦ (hrc_ne h).elim, mul_zero]
    obtain ⟨ha, hb, hd, hu⟩ := (isBipartition_iff I a b).mp hab
    by_cases hv₀a : v₀ ∈ a
    · have hbI' : b ∈ I'.powerset := Finset.mem_powerset.mpr fun x hxb ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ Finset.disjoint_left.mp hd hv₀a (h ▸ hxb), hu ▸ Finset.mem_union_right a hxb⟩
      have ha_eq : a = I \ b := by
        ext x; simp only [Finset.mem_sdiff, ← hu, Finset.mem_union]
        exact ⟨fun hxa ↦ ⟨Or.inl hxa, Finset.disjoint_left.mp hd hxa⟩,
          fun ⟨hxab, hxb⟩ ↦ hxab.resolve_right hxb⟩
      rw [bipartitionIndicator_comm, ha_eq]
      exact hsub_zero b hbI' hb
    · have haI' : a ∈ I'.powerset := Finset.mem_powerset.mpr fun x hxa ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ hv₀a (h ▸ hxa), hu ▸ Finset.mem_union_left b hxa⟩
      have hb_eq : b = I \ a := by
        ext x; simp only [Finset.mem_sdiff, ← hu, Finset.mem_union]
        exact ⟨fun hxb ↦ ⟨Or.inr hxb, Finset.disjoint_right.mp hd hxb⟩,
          fun ⟨hxab, hxa⟩ ↦ hxab.resolve_left hxa⟩
      rw [hb_eq]
      exact hsub_zero a haI' ha

/-- Boolean Fourier characterization of `hypergraphSafeSubspace H` in terms of intersections:
`T ∈ 𝒯_H` if and only if for every intersection `I ∈ hypergraphIntersections H` and every
even-cardinality subset `τ ⊆ I`, `T̂(τ) = T̂(∅)`. -/
theorem mem_hypergraphSafeSubspace_iff_fourierCoeff_of_subset {V : Type*} [Fintype V]
    (H : Hypergraph V) (T : EuclideanSpace ℝ (Finset V)) :
    T ∈ hypergraphSafeSubspace H ↔
      ∀ I ∈ hypergraphIntersections H, ∀ τ ⊆ I, Even τ.card →
        fourierCoeff T τ = fourierCoeff T ∅ := by
  classical
  rw [mem_hypergraphSafeSubspace_iff]
  refine forall₂_congr fun I hI ↦ ?_
  exact all_bipartition_inner_eq_zero_iff_even_fourierCoeff
    ((mem_hypergraphIntersections_iff H I).mp hI).1 T

/-- Boolean Fourier characterization of `hypergraphSafeSubspace H` in terms of
`evenIntersectionSubsets H`: `T ∈ 𝒯_H` if and only if `T̂(τ) = T̂(∅)` for every
`τ ∈ evenIntersectionSubsets H`. -/
theorem mem_hypergraphSafeSubspace_iff_fourierCoeff {V : Type*} [Fintype V]
    (H : Hypergraph V) (T : EuclideanSpace ℝ (Finset V)) :
    T ∈ hypergraphSafeSubspace H ↔
      ∀ τ ∈ evenIntersectionSubsets H, fourierCoeff T τ = fourierCoeff T ∅ := by
  rw [mem_hypergraphSafeSubspace_iff_fourierCoeff_of_subset]
  constructor
  · intro h τ hτ
    rw [mem_evenIntersectionSubsets_iff] at hτ
    rcases hτ with rfl | ⟨hev, I, hI, hτI⟩
    · rfl
    · exact h I hI τ hτI hev
  · intro h I hI τ hτI hev
    exact h τ ((mem_evenIntersectionSubsets_iff H τ).mpr (Or.inr ⟨hev, I, hI, hτI⟩))

end HypergraphFourierCharacterization

end Papers.arxiv_2508_21276
