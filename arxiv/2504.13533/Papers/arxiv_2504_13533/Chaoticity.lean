module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, Gustavo Posta, and Imre Péter
   Tóth, "Spectral Gap for the Stochastic Exchange Model", arXiv:2504.13533 (v2),
   https://arxiv.org/abs/2504.13533, DOI: https://doi.org/10.1016/j.spa.2025.104769. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2504_13533.CorrelationOp
public import Papers.arxiv_2504_13533.Simplex
public import Papers.arxiv_2504_13533.Slice

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Additive mean-zero subspace, canonical representations, and chaoticity bounds

This module formalizes the additive subspace `A_N` of `H_N = L²(S_N, σ_N)` consisting of mean-zero
sums of single-particle functions, proves that every `f ∈ A_N` admits a canonical representation
`f = ∑_j ι_j(φ_j)` with `⟪φ_j, 1⟫ = 0` and `∑_j ⟪φ_j, ϕ_1⟫ = 0` (Lemma `\label{CANREP}`), proves
the two-sided chaoticity `L²` norm equivalence
`(1 - 2 / N) ∑_j ‖φ_j‖² ≤ ‖f‖² ≤ (1 + 2 / N) ∑_j ‖φ_j‖²` for all `N ≥ 2`
(Theorem `\label{CHAOS}`), and constructs the bounded linear equivalence `T : B_N ≃L[ℝ] A_N` for
`N ≥ 3`, establishing closedness and orthogonal projection properties of `A_N` and
`A_N ⊔ (ℝ ∙ 1)` (Remark `\label{SUMREM}`).

## Main declarations

* `Papers.«arxiv-2504.13533».DirectMarginalSpace`: the `L²` direct sum `⊕^N K_N`.
* `Papers.«arxiv-2504.13533».IsCanonicalCoeff`: canonical coefficient predicate for `(φ_j)`.
* `Papers.«arxiv-2504.13533».additiveSubspace`: the mean-zero additive subspace `A_N`.
* `Papers.«arxiv-2504.13533».sum_coordEmbed_orthoPoly_one_eq_zero`: `∑_j ι_j(ϕ_1) = 0`.
* `Papers.«arxiv-2504.13533».exists_canonical_rep`: existence of canonical representations
  (Lemma `\label{CANREP}`).
* `Papers.«arxiv-2504.13533».chaoticity_bounds`: two-sided `L²` equivalence for canonical sums
  (Theorem `\label{CHAOS}`).
* `Papers.«arxiv-2504.13533».canonicalCoeffSpace`: the closed subspace `B_N ⊆ ⊕^N K_N`.
* `Papers.«arxiv-2504.13533».sumMap` and `Papers.«arxiv-2504.13533».sumOp`: summation operators
  on `⊕^N K_N` and `B_N →L[ℝ] A_N`.
* `Papers.«arxiv-2504.13533».isClosed_additiveSubspace`,
  `Papers.«arxiv-2504.13533».completeSpace_additiveSubspace`, and
  `Papers.«arxiv-2504.13533».hasOrthogonalProjection_additiveSubspace`: closedness and
  completeness of `A_N` for `3 ≤ N`.
* `Papers.«arxiv-2504.13533».sumOpEquiv`: bounded linear equivalence `B_N ≃L[ℝ] A_N` for `3 ≤ N`
  (Remark `\label{SUMREM}`).
* `Papers.«arxiv-2504.13533».additiveSubspace_sup_constOne` and
  `Papers.«arxiv-2504.13533».orthogonal_additiveSubspace_sup_constOne`: identification of
  `A_N ⊔ (ℝ ∙ 1)` with `span (⋃_k range P_k)` and its orthogonal complement `⋂_k ker P_k`.

## Source correspondence

From `arXiv:2504.13533v2` (`SESGv2.tex`, Section 3):
* Definition `\label{ANDEFN}`, `\label{ANDEF1}` -> `additiveSubspace`, `mem_additiveSubspace_iff`.
* Lemma `\label{CANREP}`, `\label{CANREP1}`, `\label{ANDEF3}` -> `IsCanonicalCoeff`,
  `sum_integral_mul_sub_one_eq_sqrt_mul_sum_inner`, `isCanonicalCoeff_iff_integral`,
  `sum_coordEmbed_orthoPoly_one_eq_zero`, `exists_canonical_rep`.
* Theorem `\label{CHAOS}`, `\label{ANDEF5}` -> `chaoticity_bounds`,
  `sum_norm_sq_le_of_isCanonicalCoeff`.
* Remark `\label{SUMREM}` -> `DirectMarginalSpace`, `canonicalCoeffSpace`, `sumMap`, `sumOp`,
  `isClosed_additiveSubspace`, `sumOpEquiv`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2504_13533

/-! ### Direct sum of marginal spaces and canonical coefficient condition -/

section CanonicalCoeff

/-- The Hilbert-space direct sum `⊕^N K_N` of `N` copies of `MarginalSpace N`
(Remark `\label{SUMREM}`). -/
abbrev DirectMarginalSpace (N : ℕ) := PiLp 2 (fun _ : Fin N ↦ MarginalSpace N)

/-- Squared norm on `DirectMarginalSpace N` equals the sum of component squared norms. -/
theorem norm_sq_directMarginalSpace {N : ℕ} (φ : DirectMarginalSpace N) :
    ‖φ‖ ^ 2 = ∑ j : Fin N, ‖φ j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ real_inner_self_eq_norm_sq (φ j)

/-- Canonical coefficient condition for a tuple `φ : Fin N → MarginalSpace N`
(Lemma `\label{CANREP}` and equation `\label{ANDEF3}`): every coordinate has mean zero and the
linear-mode coefficients sum to zero. -/
def IsCanonicalCoeff (N : ℕ) (hN : 2 ≤ N) (φ : Fin N → MarginalSpace N) : Prop :=
  (∀ j, ⟪φ j, marginalConstOne N⟫_ℝ = 0) ∧ ∑ j, ⟪φ j, orthoPoly N hN 1⟫_ℝ = 0

/-- Characterization lemma for `IsCanonicalCoeff`. -/
@[simp]
theorem isCanonicalCoeff_iff (N : ℕ) (hN : 2 ≤ N) (φ : Fin N → MarginalSpace N) :
    IsCanonicalCoeff N hN φ ↔
      (∀ j, ⟪φ j, marginalConstOne N⟫_ℝ = 0) ∧ ∑ j, ⟪φ j, orthoPoly N hN 1⟫_ℝ = 0 :=
  Iff.rfl

/-- Inner product of an embedded marginal function with `constOne N 1` equals its marginal inner
product with `marginalConstOne N`. -/
@[simp]
theorem inner_coordEmbed_constOne {N : ℕ} (hN : 2 ≤ N) (j : Fin N) (φ : MarginalSpace N) :
    ⟪coordEmbed N hN j φ, constOne N 1⟫_ℝ = ⟪φ, marginalConstOne N⟫_ℝ := by
  rw [← coordEmbed_constOne N hN j, (coordEmbed N hN j).inner_map_map]

private theorem norm_orthoPoly {N : ℕ} (hN : 2 ≤ N) (n : ℕ) : ‖orthoPoly N hN n‖ = 1 := by
  simpa [orthoPolyBasis_apply] using (orthoPolyBasis N hN).orthonormal.1 n

private theorem inner_orthoPoly_self {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    ⟪orthoPoly N hN n, orthoPoly N hN n⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_orthoPoly hN n, one_pow]

private theorem inner_orthoPoly_one_marginalConstOne {N : ℕ} (hN : 2 ≤ N) :
    ⟪orthoPoly N hN 1, marginalConstOne N⟫_ℝ = 0 := by
  rw [← orthoPoly_zero hN]
  simpa [orthoPolyBasis_apply] using (orthoPolyBasis N hN).orthonormal.2 (by decide : (1 : ℕ) ≠ 0)

private theorem le_sqrt_mul_of_sq_le {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 ≤ c * b ^ 2) : a ≤ Real.sqrt c * b := by
  have hsq : a ^ 2 ≤ (Real.sqrt c * b) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]; exact h
  nlinarith [mul_nonneg (Real.sqrt_nonneg c) hb]

/-- Relation between `∫ φ(η)(η - 1) dν_N` and `⟪φ, ϕ_1⟫` (equation `\label{CANREP1}`). -/
theorem integral_mul_sub_one_eq_sqrt_mul_inner {N : ℕ} (hN : 2 ≤ N) (φ : MarginalSpace N) :
    ∫ η, φ η * (η - 1) ∂marginalMeasure N =
      Real.sqrt (((N : ℝ) - 1) / ((N : ℝ) + 1)) * ⟪φ, orthoPoly N hN 1⟫_ℝ := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  have hNp1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hinner : ⟪φ, orthoPoly N hN 1⟫_ℝ =
      Real.sqrt (((N : ℝ) + 1) / ((N : ℝ) - 1)) * ∫ η, φ η * (η - 1) ∂marginalMeasure N := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_orthoPoly_one hN] with η hη
    simp only [Real.inner_apply, hη]; ring
  have hprod : Real.sqrt (((N : ℝ) - 1) / ((N : ℝ) + 1)) *
      Real.sqrt (((N : ℝ) + 1) / ((N : ℝ) - 1)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (((N : ℝ) - 1) / ((N : ℝ) + 1)) * (((N : ℝ) + 1) / ((N : ℝ) - 1)) = 1 := by
      field_simp [hN1.ne', hNp1.ne']
    rw [h1, Real.sqrt_one]
  rw [hinner, ← mul_assoc, hprod, one_mul]

/-- Summed integral form of the linear-mode constraint (equation `\label{CANREP1}`). -/
theorem sum_integral_mul_sub_one_eq_sqrt_mul_sum_inner {N : ℕ} (hN : 2 ≤ N)
    (φ : Fin N → MarginalSpace N) :
    ∑ j : Fin N, ∫ η, φ j η * (η - 1) ∂marginalMeasure N =
      Real.sqrt (((N : ℝ) - 1) / ((N : ℝ) + 1)) * ∑ j : Fin N, ⟪φ j, orthoPoly N hN 1⟫_ℝ := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ integral_mul_sub_one_eq_sqrt_mul_inner hN (φ j)

/-- Equivalence between the summed integral constraint and the `ϕ_1` inner-product constraint
(equation `\label{CANREP1}`). -/
theorem sum_integral_mul_sub_one_eq_zero_iff {N : ℕ} (hN : 2 ≤ N)
    (φ : Fin N → MarginalSpace N) :
    (∑ j : Fin N, ∫ η, φ j η * (η - 1) ∂marginalMeasure N = 0) ↔
      ∑ j : Fin N, ⟪φ j, orthoPoly N hN 1⟫_ℝ = 0 := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  have hsqrt_ne : Real.sqrt (((N : ℝ) - 1) / ((N : ℝ) + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hN1 (by linarith))).ne'
  rw [sum_integral_mul_sub_one_eq_sqrt_mul_sum_inner hN φ, mul_eq_zero, or_iff_right hsqrt_ne]

/-- Integral characterization of `IsCanonicalCoeff`
(Lemma `\label{CANREP}` / `\label{CANREP1}`). -/
theorem isCanonicalCoeff_iff_integral {N : ℕ} (hN : 2 ≤ N) (φ : Fin N → MarginalSpace N) :
    IsCanonicalCoeff N hN φ ↔
      (∀ j, ∫ η, φ j η ∂marginalMeasure N = 0) ∧
        ∑ j : Fin N, ∫ η, φ j η * (η - 1) ∂marginalMeasure N = 0 := by
  rw [isCanonicalCoeff_iff, sum_integral_mul_sub_one_eq_zero_iff hN φ]
  simp only [inner_marginalConstOne_eq_integral]

end CanonicalCoeff

/-! ### Additive subspace `A_N` and canonical representation (Lemma `\label{CANREP}`) -/

section AdditiveSubspace

/-- The additive mean-zero subspace `A_N` of `EnergySpace N 1` (Definition `\label{ANDEFN}`):
functions of the form `∑ j, ι_j (φ j)` with mean zero (`⟪f, 1⟫ = 0`). -/
def additiveSubspace (N : ℕ) (hN : 2 ≤ N) : Submodule ℝ (EnergySpace N 1) where
  carrier := {f | (∃ φ : Fin N → MarginalSpace N, f = ∑ j, coordEmbed N hN j (φ j)) ∧
    ⟪f, constOne N 1⟫_ℝ = 0}
  add_mem' := by
    rintro f g ⟨⟨φ, rfl⟩, hf⟩ ⟨⟨ψ, rfl⟩, hg⟩
    exact ⟨⟨fun j ↦ φ j + ψ j, by simp only [map_add, Finset.sum_add_distrib]⟩,
      by rw [inner_add_left, hf, hg, add_zero]⟩
  zero_mem' := ⟨⟨fun _ ↦ 0, by simp⟩, inner_zero_left _⟩
  smul_mem' := by
    rintro c f ⟨⟨φ, rfl⟩, hf⟩
    exact ⟨⟨fun j ↦ c • φ j, by simp only [map_smul, Finset.smul_sum]⟩,
      by rw [inner_smul_left, RCLike.conj_to_real, hf, mul_zero]⟩

/-- Membership characterization for `additiveSubspace` (Definition `\label{ANDEFN}`). -/
@[simp]
theorem mem_additiveSubspace_iff {N : ℕ} (hN : 2 ≤ N) {f : EnergySpace N 1} :
    f ∈ additiveSubspace N hN ↔
      (∃ φ : Fin N → MarginalSpace N, f = ∑ j, coordEmbed N hN j (φ j)) ∧
        ⟪f, constOne N 1⟫_ℝ = 0 :=
  Iff.rfl

/-- Every function in `additiveSubspace N hN` is orthogonal to `constOne N 1`. -/
theorem inner_constOne_eq_zero_of_mem_additiveSubspace {N : ℕ} (hN : 2 ≤ N)
    {f : EnergySpace N 1} (hf : f ∈ additiveSubspace N hN) :
    ⟪f, constOne N 1⟫_ℝ = 0 :=
  hf.2

/-- A coordinate sum with canonical coefficients lies in `additiveSubspace N hN`. -/
theorem sum_coordEmbed_mem_additiveSubspace_of_isCanonicalCoeff {N : ℕ} (hN : 2 ≤ N)
    {φ : Fin N → MarginalSpace N} (hφ : IsCanonicalCoeff N hN φ) :
    ∑ j : Fin N, coordEmbed N hN j (φ j) ∈ additiveSubspace N hN := by
  refine ⟨⟨φ, rfl⟩, ?_⟩
  rw [sum_inner]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_coordEmbed_constOne, hφ.1 j]

private theorem coeFn_finset_sum_energySpace {N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EnergySpace N 1) :
    ((∑ j ∈ s, g j : EnergySpace N 1) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[uniformSimplexMeasure N 1] fun η ↦ ∑ j ∈ s, g j η := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (uniformSimplexMeasure N 1)] with η h
    rw [h, Pi.zero_apply]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    filter_upwards [Lp.coeFn_add (g a) (∑ j ∈ t, g j), ih] with η hadd hrest
    simp only [Pi.add_apply] at hadd ⊢
    rw [hadd, hrest, Finset.sum_insert hat]

/-- The sum of the coordinate embeddings of the first orthogonal polynomial `ϕ_1` vanishes:
`∑ j, ι_j(ϕ_1) = 0`, reflecting `∑ j, (η_j - 1) = 0` on the energy simplex `S_N`. -/
theorem sum_coordEmbed_orthoPoly_one_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    ∑ j : Fin N, coordEmbed N hN j (orthoPoly N hN 1) = 0 := by
  let μ := uniformSimplexMeasure N 1
  let c := Real.sqrt (((N : ℝ) + 1) / ((N : ℝ) - 1))
  have hae_coord : ∀ᵐ η ∂μ, ∀ j : Fin N,
      (coordEmbed N hN j (orthoPoly N hN 1)) η = c * (η j - 1) := by
    rw [ae_all_iff]
    intro j
    exact (coeFn_coordEmbed N hN j (orthoPoly N hN 1)).trans
      ((measurePreserving_coordProj hN j).quasiMeasurePreserving.ae (coeFn_orthoPoly_one hN))
  ext1
  refine (coeFn_finset_sum_energySpace Finset.univ
    (fun j : Fin N ↦ coordEmbed N hN j (orthoPoly N hN 1))).trans ?_
  have hsimp := ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos
  filter_upwards [hae_coord, hsimp, Lp.coeFn_zero ℝ 2 μ] with η hcoord hη hzero
  rw [hzero, Pi.zero_apply]
  have hsum : ∑ j : Fin N, η j = (N : ℝ) := by
    simpa using sum_of_mem_energySimplex (by omega : 1 ≤ N) hη
  calc ∑ j : Fin N, (coordEmbed N hN j (orthoPoly N hN 1)) η
      = c * ∑ j : Fin N, (η j - 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hcoord j
    _ = 0 := by rw [Finset.sum_sub_distrib]; simp [hsum]

/-- Shifting a canonical representation by a uniform multiple `α • ϕ_1` increases
`∑ j, ‖φ_j‖²` by `N * α ^ 2` (the variational minimization behind Lemma `\label{CANREP}`). -/
theorem sum_norm_sq_sub_smul_orthoPoly_one {N : ℕ} (hN : 2 ≤ N)
    {φ : Fin N → MarginalSpace N} (hφ : IsCanonicalCoeff N hN φ) (α : ℝ) :
    ∑ j : Fin N, ‖φ j - α • orthoPoly N hN 1‖ ^ 2 =
      (∑ j : Fin N, ‖φ j‖ ^ 2) + (N : ℝ) * α ^ 2 := by
  have hexp : ∀ j : Fin N, ‖φ j - α • orthoPoly N hN 1‖ ^ 2 =
      ‖φ j‖ ^ 2 - 2 * α * ⟪φ j, orthoPoly N hN 1⟫_ℝ + α ^ 2 := fun j ↦ by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      norm_orthoPoly hN 1, mul_one, sq_abs]; ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hφ.2,
    mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Lemma `\label{CANREP}`: every function `f ∈ A_N` admits a canonical representation
`f = ∑ j, ι_j(φ_j)` with `⟪φ_j, 1⟫ = 0` for all `j` and `∑ j, ⟪φ_j, ϕ_1⟫ = 0`. -/
theorem exists_canonical_rep {N : ℕ} (hN : 2 ≤ N) {f : EnergySpace N 1}
    (hf : f ∈ additiveSubspace N hN) :
    ∃ φ : Fin N → MarginalSpace N,
      f = ∑ j : Fin N, coordEmbed N hN j (φ j) ∧ IsCanonicalCoeff N hN φ := by
  obtain ⟨⟨ψ, rfl⟩, hmean⟩ := hf
  have hsum_mean : ∑ j : Fin N, ⟪ψ j, marginalConstOne N⟫_ℝ = 0 := by
    rw [sum_inner] at hmean; simpa only [inner_coordEmbed_constOne] using hmean
  let ψ₁ : Fin N → MarginalSpace N := fun j ↦
    ψ j - ⟪ψ j, marginalConstOne N⟫_ℝ • marginalConstOne N
  have hsum_ψ₁ : ∑ j : Fin N, coordEmbed N hN j (ψ₁ j) =
      ∑ j : Fin N, coordEmbed N hN j (ψ j) := by
    simp only [ψ₁, map_sub, map_smul, coordEmbed_constOne, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hsum_mean, zero_smul, sub_zero]
  have hψ₁_mean : ∀ j : Fin N, ⟪ψ₁ j, marginalConstOne N⟫_ℝ = 0 := fun j ↦ by
    simp only [ψ₁, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, norm_marginalConstOne hN, one_pow, mul_one, sub_self]
  let α : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, ⟪ψ₁ j, orthoPoly N hN 1⟫_ℝ
  let φ : Fin N → MarginalSpace N := fun j ↦ ψ₁ j - α • orthoPoly N hN 1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨φ, ?_, ?_, ?_⟩
  · simp only [φ, map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      sum_coordEmbed_orthoPoly_one_eq_zero hN, smul_zero, sub_zero, hsum_ψ₁]
  · intro j
    simp only [φ, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hψ₁_mean j,
      inner_orthoPoly_one_marginalConstOne hN, mul_zero, sub_self]
  · simp only [φ, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      inner_orthoPoly_self hN 1, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, α]
    field_simp [hN0]; ring

/-- Integral formulation of Lemma `\label{CANREP}` (equation `\label{CANREP1}`). -/
theorem exists_canonical_rep_integral {N : ℕ} (hN : 2 ≤ N) {f : EnergySpace N 1}
    (hf : f ∈ additiveSubspace N hN) :
    ∃ φ : Fin N → MarginalSpace N,
      f = ∑ j : Fin N, coordEmbed N hN j (φ j) ∧
        (∀ j, ∫ η, φ j η ∂marginalMeasure N = 0) ∧
        ∑ j : Fin N, ∫ η, φ j η * (η - 1) ∂marginalMeasure N = 0 := by
  obtain ⟨φ, hf_eq, hφ⟩ := exists_canonical_rep hN hf
  exact ⟨φ, hf_eq, (isCanonicalCoeff_iff_integral hN φ).mp hφ⟩

end AdditiveSubspace

/-! ### Chaoticity bounds (Theorem `\label{CHAOS}`) -/

section ChaoticityBounds

private theorem norm_sq_sum_coordEmbed_decomp {N : ℕ} (hN : 2 ≤ N)
    {φ : Fin N → MarginalSpace N} (hφ : IsCanonicalCoeff N hN φ) :
    let α : Fin N → ℝ := fun j ↦ ⟪φ j, orthoPoly N hN 1⟫_ℝ
    let φt : Fin N → MarginalSpace N := fun j ↦ φ j - α j • orthoPoly N hN 1
    ‖∑ j : Fin N, coordEmbed N hN j (φ j)‖ ^ 2 =
      (∑ j : Fin N, ‖φ j‖ ^ 2) + (1 / ((N : ℝ) - 1)) * (∑ j : Fin N, α j ^ 2) +
        ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, ⟪φt j, corrOp N hN (φt k)⟫_ℝ := by
  intro α φt
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  have hφt_ortho1 : ∀ j : Fin N, ⟪φt j, orthoPoly N hN 1⟫_ℝ = 0 := fun j ↦ by
    simp only [φt, α, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      inner_orthoPoly_self hN 1, mul_one, sub_self]
  have hsplit_inner : ∀ j k : Fin N,
      ⟪φ j, corrOp N hN (φ k)⟫_ℝ =
        -(α j * α k) / ((N : ℝ) - 1) + ⟪φt j, corrOp N hN (φt k)⟫_ℝ := by
    intro j k
    have hK1 : corrOp N hN (orthoPoly N hN 1) = (-1 / ((N : ℝ) - 1)) • orthoPoly N hN 1 := by
      rw [corrOp_orthoPoly hN 1, corrEigenval_one hN]
    have hcross1 : ⟪orthoPoly N hN 1, corrOp N hN (φt k)⟫_ℝ = 0 := by
      rw [← corrOp_symm hN, hK1, inner_smul_left, RCLike.conj_to_real, real_inner_comm,
        hφt_ortho1 k, mul_zero]
    conv_lhs =>
      rw [show φ j = α j • orthoPoly N hN 1 + φt j by simp [φt],
        show φ k = α k • orthoPoly N hN 1 + φt k by simp [φt]]
    rw [map_add, map_smul, hK1, smul_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_orthoPoly_self hN 1, hcross1, hφt_ortho1 j]
    ring
  have hsum_α_off :
      ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, (-(α j * α k) / ((N : ℝ) - 1)) =
        (1 / ((N : ℝ) - 1)) * ∑ j : Fin N, α j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have herase : ∑ k ∈ Finset.univ.erase j, α k = -α j := by
      have h := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
      have hzero : ∑ k : Fin N, α k = 0 := hφ.2
      linarith
    calc ∑ k ∈ Finset.univ.erase j, (-(α j * α k) / ((N : ℝ) - 1))
        = (-(α j) / ((N : ℝ) - 1)) * ∑ k ∈ Finset.univ.erase j, α k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (1 / ((N : ℝ) - 1)) * α j ^ 2 := by rw [herase]; field_simp [hN1_ne]
  have hexpand : ‖∑ j : Fin N, coordEmbed N hN j (φ j)‖ ^ 2 =
      (∑ j : Fin N, ‖φ j‖ ^ 2) +
        ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, ⟪φ j, corrOp N hN (φ k)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      (coordEmbed N hN j).inner_map_map, real_inner_self_eq_norm_sq]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦
      inner_coordEmbed_ne hN (Finset.ne_of_mem_erase hk).symm (φ j) (φ k)
  rw [hexpand, add_assoc]
  congr 1
  simp only [hsplit_inner, Finset.sum_add_distrib, hsum_α_off]

/-- Theorem `\label{CHAOS}` (`\label{ANDEF5}`): for all `N ≥ 2` and any canonical tuple `φ` with
`f = ∑_j ι_j(φ_j)`,
`(1 - 2 / N) ∑_j ‖φ_j‖² ≤ ‖f‖² ≤ (1 + 2 / N) ∑_j ‖φ_j‖²`. -/
theorem chaoticity_bounds {N : ℕ} (hN : 2 ≤ N) {φ : Fin N → MarginalSpace N}
    (hφ : IsCanonicalCoeff N hN φ) :
    (1 - 2 / (N : ℝ)) * ∑ j : Fin N, ‖φ j‖ ^ 2 ≤
        ‖∑ j : Fin N, coordEmbed N hN j (φ j)‖ ^ 2 ∧
      ‖∑ j : Fin N, coordEmbed N hN j (φ j)‖ ^ 2 ≤
        (1 + 2 / (N : ℝ)) * ∑ j : Fin N, ‖φ j‖ ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  let α : Fin N → ℝ := fun j ↦ ⟪φ j, orthoPoly N hN 1⟫_ℝ
  let φt : Fin N → MarginalSpace N := fun j ↦ φ j - α j • orthoPoly N hN 1
  have hφt_ortho0 : ∀ j : Fin N, ⟪φt j, orthoPoly N hN 0⟫_ℝ = 0 := fun j ↦ by
    rw [orthoPoly_zero hN]
    simp only [φt, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hφ.1 j,
      inner_orthoPoly_one_marginalConstOne hN, mul_zero, sub_self]
  have hφt_ortho1 : ∀ j : Fin N, ⟪φt j, orthoPoly N hN 1⟫_ℝ = 0 := fun j ↦ by
    simp only [φt, α, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      inner_orthoPoly_self hN 1, mul_one, sub_self]
  set A : ℝ := ∑ j : Fin N, α j ^ 2
  set B : ℝ := ∑ j : Fin N, ‖φt j‖ ^ 2
  set R : ℝ := ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, ⟪φt j, corrOp N hN (φt k)⟫_ℝ
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hAB : ∑ j : Fin N, ‖φ j‖ ^ 2 = A + B := by
    simp only [A, B, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have horth : ⟪α j • orthoPoly N hN 1, φt j⟫_ℝ = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, hφt_ortho1 j, mul_zero]
    conv_lhs => rw [show φ j = α j • orthoPoly N hN 1 + φt j by simp [φt]]
    rw [norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, norm_orthoPoly hN 1, mul_one,
      sq_abs]; ring
  have hdecomp : ‖∑ j : Fin N, coordEmbed N hN j (φ j)‖ ^ 2 =
      A + B + (1 / ((N : ℝ) - 1)) * A + R := by
    rw [← hAB]; exact norm_sq_sum_coordEmbed_decomp hN hφ
  have hterm_bound : ∀ j k : Fin N,
      |⟪φt j, corrOp N hN (φt k)⟫_ℝ| ≤
        (1 / ((N : ℝ) * ((N : ℝ) - 1))) * (‖φt j‖ ^ 2 + ‖φt k‖ ^ 2) := fun j k ↦ by
    have hK := norm_corrOp_le_of_ortho_zero_one hN (hφt_ortho0 k) (hφt_ortho1 k)
    have hκ2 : |corrEigenval N 2| = 2 / ((N : ℝ) * ((N : ℝ) - 1)) := by
      rw [corrEigenval_two hN, abs_of_nonneg (by positivity)]
    calc |⟪φt j, corrOp N hN (φt k)⟫_ℝ|
        ≤ ‖φt j‖ * (|corrEigenval N 2| * ‖φt k‖) :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hK (norm_nonneg _))
      _ = (1 / ((N : ℝ) * ((N : ℝ) - 1))) * (2 * (‖φt j‖ * ‖φt k‖)) := by rw [hκ2]; ring
      _ ≤ (1 / ((N : ℝ) * ((N : ℝ) - 1))) * (‖φt j‖ ^ 2 + ‖φt k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖φt j‖ - ‖φt k‖)]) (by positivity)
  have hcard_erase : ∀ j : Fin N, ((Finset.univ.erase j).card : ℝ) = (N : ℝ) - 1 := fun j ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hsum_left : ∑ j : Fin N, ∑ _k ∈ Finset.univ.erase j, ‖φt j‖ ^ 2 = ((N : ℝ) - 1) * B := by
    simp only [Finset.sum_const, nsmul_eq_mul, hcard_erase, ← Finset.mul_sum, B]
  have hsum_right : ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, ‖φt k‖ ^ 2 = ((N : ℝ) - 1) * B := by
    have hrow : ∀ j : Fin N, ∑ k ∈ Finset.univ.erase j, ‖φt k‖ ^ 2 = B - ‖φt j‖ ^ 2 := fun j ↦ by
      have h := Finset.add_sum_erase Finset.univ (fun k : Fin N ↦ ‖φt k‖ ^ 2) (Finset.mem_univ j)
      linarith
    simp only [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, B]; ring
  have hR_abs : |R| ≤ (2 / (N : ℝ)) * B := by
    calc |R|
        ≤ ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, |⟪φt j, corrOp N hN (φt k)⟫_ℝ| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
            (1 / ((N : ℝ) * ((N : ℝ) - 1))) * (‖φt j‖ ^ 2 + ‖φt k‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm_bound j k
      _ = (1 / ((N : ℝ) * ((N : ℝ) - 1))) * ((((N : ℝ) - 1) * B) + (((N : ℝ) - 1) * B)) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, hsum_left, hsum_right]
      _ = (2 / (N : ℝ)) * B := by field_simp [hNpos.ne', hN1_pos.ne']; ring
  have hR_bounds := abs_le.mp hR_abs
  have hratio : 1 / ((N : ℝ) - 1) ≤ 2 / (N : ℝ) := by
    rw [div_le_div_iff₀ hN1_pos hNpos]
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  have hA_term_le : (1 / ((N : ℝ) - 1)) * A ≤ (2 / (N : ℝ)) * A :=
    mul_le_mul_of_nonneg_right hratio hA_nonneg
  rw [hdecomp, hAB]
  constructor <;>
    nlinarith [hR_bounds.1, hR_bounds.2, hA_term_le,
      show 0 ≤ (1 / ((N : ℝ) - 1)) * A by positivity,
      show 0 ≤ (2 / (N : ℝ)) * A by positivity]

/-- Inverted chaoticity lower bound for `3 ≤ N`:
`∑_j ‖φ_j‖² ≤ (N / (N - 2)) ‖∑_j ι_j(φ_j)‖²`. -/
theorem sum_norm_sq_le_of_isCanonicalCoeff {N : ℕ} (hN : 3 ≤ N)
    {φ : Fin N → MarginalSpace N} (hφ : IsCanonicalCoeff N (by omega) φ) :
    ∑ j : Fin N, ‖φ j‖ ^ 2 ≤
      ((N : ℝ) / ((N : ℝ) - 2)) * ‖∑ j : Fin N, coordEmbed N (by omega) j (φ j)‖ ^ 2 := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hinv : ((N : ℝ) / ((N : ℝ) - 2)) * (1 - 2 / (N : ℝ)) = 1 := by
    field_simp [hNpos.ne', hN2pos.ne']
  calc ∑ j : Fin N, ‖φ j‖ ^ 2
      = ((N : ℝ) / ((N : ℝ) - 2)) * ((1 - 2 / (N : ℝ)) * ∑ j : Fin N, ‖φ j‖ ^ 2) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ((N : ℝ) / ((N : ℝ) - 2)) * ‖∑ j : Fin N, coordEmbed N (by omega) j (φ j)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (chaoticity_bounds (by omega : 2 ≤ N) hφ).1 (by positivity)

/-- Uniform `N`-independent chaoticity lower bound for `3 ≤ N`:
`∑_j ‖φ_j‖² ≤ 3 ‖∑_j ι_j(φ_j)‖²`. -/
theorem sum_norm_sq_le_three_mul_of_isCanonicalCoeff {N : ℕ} (hN : 3 ≤ N)
    {φ : Fin N → MarginalSpace N} (hφ : IsCanonicalCoeff N (by omega) φ) :
    ∑ j : Fin N, ‖φ j‖ ^ 2 ≤
      3 * ‖∑ j : Fin N, coordEmbed N (by omega) j (φ j)‖ ^ 2 := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hratio : (N : ℝ) / ((N : ℝ) - 2) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  exact (sum_norm_sq_le_of_isCanonicalCoeff hN hφ).trans
    (mul_le_mul_of_nonneg_right hratio (sq_nonneg _))

end ChaoticityBounds

/-! ### Canonical coefficient subspace `B_N` and operator `T` (Remark `\label{SUMREM}`) -/

section SumOperator

/-- The subspace `B_N ⊆ ⊕^N K_N` of tuples satisfying the canonical coefficient conditions
(Remark `\label{SUMREM}`). -/
def canonicalCoeffSpace (N : ℕ) (hN : 2 ≤ N) : Submodule ℝ (DirectMarginalSpace N) where
  carrier := {φ | IsCanonicalCoeff N hN (fun j ↦ φ j)}
  add_mem' := by
    rintro φ ψ ⟨hφ0, hφ1⟩ ⟨hψ0, hψ1⟩
    refine ⟨fun j ↦ ?_, ?_⟩
    · dsimp only; rw [PiLp.add_apply, inner_add_left, hφ0 j, hψ0 j, add_zero]
    · simp only [PiLp.add_apply, inner_add_left, Finset.sum_add_distrib, hφ1, hψ1, add_zero]
  zero_mem' := ⟨fun _ ↦ by simp [PiLp.zero_apply], by simp [PiLp.zero_apply]⟩
  smul_mem' := by
    rintro c φ ⟨hφ0, hφ1⟩
    refine ⟨fun j ↦ ?_, ?_⟩
    · dsimp only; rw [PiLp.smul_apply, inner_smul_left, RCLike.conj_to_real, hφ0 j, mul_zero]
    · simp only [PiLp.smul_apply, inner_smul_left, RCLike.conj_to_real, ← Finset.mul_sum,
        hφ1, mul_zero]

/-- Membership characterization for `canonicalCoeffSpace`. -/
theorem mem_canonicalCoeffSpace_iff {N : ℕ} (hN : 2 ≤ N) {φ : DirectMarginalSpace N} :
    φ ∈ canonicalCoeffSpace N hN ↔ IsCanonicalCoeff N hN (fun j ↦ φ j) :=
  Iff.rfl

/-- `canonicalCoeffSpace N hN` is closed in `DirectMarginalSpace N`. -/
theorem isClosed_canonicalCoeffSpace (N : ℕ) (hN : 2 ≤ N) :
    IsClosed (canonicalCoeffSpace N hN : Set (DirectMarginalSpace N)) := by
  have heq : (canonicalCoeffSpace N hN : Set (DirectMarginalSpace N)) =
      (⋂ j : Fin N, {φ : DirectMarginalSpace N | ⟪φ j, marginalConstOne N⟫_ℝ = 0}) ∩
        {φ : DirectMarginalSpace N | ∑ j : Fin N, ⟪φ j, orthoPoly N hN 1⟫_ℝ = 0} := by
    ext φ; simp [Set.mem_iInter, mem_canonicalCoeffSpace_iff, IsCanonicalCoeff]
  rw [heq]
  exact (isClosed_iInter fun j ↦
      isClosed_eq ((PiLp.continuous_apply 2 _ j).inner continuous_const) continuous_const).inter
    (isClosed_eq
      (continuous_finsetSum _ fun j _ ↦ (PiLp.continuous_apply 2 _ j).inner continuous_const)
      continuous_const)

/-- `canonicalCoeffSpace N hN` is a complete Hilbert subspace. -/
theorem completeSpace_canonicalCoeffSpace (N : ℕ) (hN : 2 ≤ N) :
    CompleteSpace (canonicalCoeffSpace N hN) :=
  (isClosed_canonicalCoeffSpace N hN).completeSpace_coe

/-- `canonicalCoeffSpace N hN` admits an orthogonal projection. -/
theorem hasOrthogonalProjection_canonicalCoeffSpace (N : ℕ) (hN : 2 ≤ N) :
    (canonicalCoeffSpace N hN).HasOrthogonalProjection := by
  have _ := completeSpace_canonicalCoeffSpace N hN; infer_instance

/-- Continuous summation operator `⊕^N K_N →L[ℝ] H_N` sending `φ ↦ ∑_j ι_j(φ_j)`. -/
def sumMap (N : ℕ) (hN : 2 ≤ N) : DirectMarginalSpace N →L[ℝ] EnergySpace N 1 :=
  ∑ j : Fin N,
    (coordEmbed N hN j).toContinuousLinearMap.comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ MarginalSpace N) j)

/-- Pointwise evaluation of `sumMap`. -/
@[simp]
theorem sumMap_apply (N : ℕ) (hN : 2 ≤ N) (φ : DirectMarginalSpace N) :
    sumMap N hN φ = ∑ j : Fin N, coordEmbed N hN j (φ j) := by
  simp [sumMap]

/-- The summation operator `T : B_N →L[ℝ] A_N` (Remark `\label{SUMREM}`). -/
def sumOp (N : ℕ) (hN : 2 ≤ N) :
    canonicalCoeffSpace N hN →L[ℝ] additiveSubspace N hN :=
  ((sumMap N hN).comp (canonicalCoeffSpace N hN).subtypeL).codRestrict
    (additiveSubspace N hN)
    fun φ ↦ by
      simpa only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
        sumMap_apply] using sum_coordEmbed_mem_additiveSubspace_of_isCanonicalCoeff hN φ.2

/-- Coercion of `sumOp N hN φ` to `EnergySpace N 1`. -/
@[simp]
theorem coe_sumOp_apply (N : ℕ) (hN : 2 ≤ N) (φ : canonicalCoeffSpace N hN) :
    (sumOp N hN φ : EnergySpace N 1) = ∑ j : Fin N, coordEmbed N hN j (φ.1 j) := by
  simp [sumOp]

/-- Two-sided chaoticity bounds stated directly for `sumOp`. -/
theorem chaoticity_bounds_sumOp {N : ℕ} (hN : 2 ≤ N) (φ : canonicalCoeffSpace N hN) :
    (1 - 2 / (N : ℝ)) * ‖φ‖ ^ 2 ≤ ‖sumOp N hN φ‖ ^ 2 ∧
      ‖sumOp N hN φ‖ ^ 2 ≤ (1 + 2 / (N : ℝ)) * ‖φ‖ ^ 2 := by
  rw [show ‖φ‖ ^ 2 = ∑ j : Fin N, ‖φ.1 j‖ ^ 2 from norm_sq_directMarginalSpace φ.1,
    show ‖sumOp N hN φ‖ ^ 2 = ‖∑ j : Fin N, coordEmbed N hN j (φ.1 j)‖ ^ 2 by
      change ‖(sumOp N hN φ : EnergySpace N 1)‖ ^ 2 = _; rw [coe_sumOp_apply]]
  exact chaoticity_bounds hN φ.2

/-- Operator norm bound `‖sumOp N hN‖ ≤ √(1 + 2 / N)`. -/
theorem norm_sumOp_le {N : ℕ} (hN : 2 ≤ N) :
    ‖sumOp N hN‖ ≤ Real.sqrt (1 + 2 / (N : ℝ)) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun φ ↦
    le_sqrt_mul_of_sq_le (norm_nonneg _) (by positivity)
      (chaoticity_bounds_sumOp hN φ).2

/-- `sumOp N hN` is surjective for all `2 ≤ N` by Lemma `\label{CANREP}`. -/
theorem sumOp_surjective {N : ℕ} (hN : 2 ≤ N) : Function.Surjective (sumOp N hN) := by
  rintro ⟨f, hf⟩
  obtain ⟨φ, hf_eq, hφ⟩ := exists_canonical_rep hN hf
  refine ⟨⟨WithLp.toLp 2 φ, hφ⟩, ?_⟩
  ext1; simpa only [coe_sumOp_apply, PiLp.toLp_apply] using hf_eq.symm

/-- `sumOp N hN` is injective for `3 ≤ N` by Theorem `\label{CHAOS}`. -/
theorem sumOp_injective {N : ℕ} (hN : 3 ≤ N) : Function.Injective (sumOp N (by omega)) := by
  intro φ ψ hEq
  have hlb := (chaoticity_bounds_sumOp (by omega : 2 ≤ N) (φ - ψ)).1
  rw [map_sub, hEq, sub_self, norm_zero, zero_pow two_ne_zero] at hlb
  have hNR : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hpos : (0 : ℝ) < 1 - 2 / (N : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hsq0 : ‖φ - ψ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖φ - ψ‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Uniqueness of canonical representations for `3 ≤ N`. -/
theorem eq_of_sum_coordEmbed_eq {N : ℕ} (hN : 3 ≤ N) {φ ψ : Fin N → MarginalSpace N}
    (hφ : IsCanonicalCoeff N (by omega) φ) (hψ : IsCanonicalCoeff N (by omega) ψ)
    (heq : ∑ j : Fin N, coordEmbed N (by omega) j (φ j) =
      ∑ j : Fin N, coordEmbed N (by omega) j (ψ j)) : φ = ψ := by
  have hsub : sumOp N (by omega) ⟨WithLp.toLp 2 φ, hφ⟩ =
      sumOp N (by omega) ⟨WithLp.toLp 2 ψ, hψ⟩ := by
    ext1; simpa only [coe_sumOp_apply, PiLp.toLp_apply] using heq
  have h := congrArg Subtype.val (sumOp_injective hN hsub)
  funext j
  simpa only [PiLp.toLp_apply] using congrFun (congrArg WithLp.ofLp h) j

/-- For `3 ≤ N`, the additive mean-zero subspace `A_N` is closed in `EnergySpace N 1`
(Remark `\label{SUMREM}`). -/
theorem isClosed_additiveSubspace {N : ℕ} (hN : 3 ≤ N) :
    IsClosed (additiveSubspace N (by omega) : Set (EnergySpace N 1)) := by
  have _ := completeSpace_canonicalCoeffSpace N (by omega)
  let T₀ : canonicalCoeffSpace N (by omega) →L[ℝ] EnergySpace N 1 :=
    (sumMap N (by omega)).comp (canonicalCoeffSpace N (by omega)).subtypeL
  have hrange : Set.range T₀ = (additiveSubspace N (by omega) : Set (EnergySpace N 1)) := by
    ext f
    constructor
    · rintro ⟨φ, rfl⟩
      simpa only [T₀, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, sumMap_apply, SetLike.mem_coe] using
        sum_coordEmbed_mem_additiveSubspace_of_isCanonicalCoeff (by omega : 2 ≤ N) φ.2
    · intro hf
      obtain ⟨φ, hφ⟩ := sumOp_surjective (by omega : 2 ≤ N) ⟨f, hf⟩
      refine ⟨φ, ?_⟩
      simpa only [T₀, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, sumMap_apply, coe_sumOp_apply] using congrArg Subtype.val hφ
  let K : NNReal := ⟨Real.sqrt ((N : ℝ) / ((N : ℝ) - 2)), Real.sqrt_nonneg _⟩
  have hanti : AntilipschitzWith K T₀ := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hNR : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    refine le_sqrt_mul_of_sq_le (norm_nonneg _)
      (div_nonneg (by linarith) (by linarith)) ?_
    rw [show ‖x - y‖ ^ 2 = ∑ j : Fin N, ‖(x - y).1 j‖ ^ 2 from
      norm_sq_directMarginalSpace (x - y).1]
    simpa [T₀] using sum_norm_sq_le_of_isCanonicalCoeff hN (x - y).2
  rw [← hrange]
  exact hanti.isClosed_range T₀.uniformContinuous

/-- For `3 ≤ N`, `additiveSubspace N (by omega)` is a complete Hilbert subspace. -/
theorem completeSpace_additiveSubspace {N : ℕ} (hN : 3 ≤ N) :
    CompleteSpace (additiveSubspace N (by omega)) :=
  (isClosed_additiveSubspace hN).completeSpace_coe

/-- For `3 ≤ N`, `additiveSubspace N (by omega)` admits an orthogonal projection. -/
theorem hasOrthogonalProjection_additiveSubspace {N : ℕ} (hN : 3 ≤ N) :
    (additiveSubspace N (by omega)).HasOrthogonalProjection := by
  have _ := completeSpace_additiveSubspace hN; infer_instance

/-- Remark `\label{SUMREM}`: for `3 ≤ N`, the summation operator `T : B_N ≃L[ℝ] A_N` is a
bounded linear equivalence with bounded inverse. -/
def sumOpEquiv (N : ℕ) (hN : 3 ≤ N) :
    canonicalCoeffSpace N (by omega) ≃L[ℝ] additiveSubspace N (by omega) :=
  let e : canonicalCoeffSpace N (by omega) ≃ₗ[ℝ] additiveSubspace N (by omega) :=
    LinearEquiv.ofBijective (sumOp N (by omega)).toLinearMap
      ⟨sumOp_injective hN, sumOp_surjective (by omega)⟩
  let invCLM : additiveSubspace N (by omega) →L[ℝ] canonicalCoeffSpace N (by omega) :=
    e.symm.toLinearMap.mkContinuous (Real.sqrt ((N : ℝ) / ((N : ℝ) - 2))) fun f ↦ by
      have hNR : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      change ‖e.symm f‖ ≤ _
      refine le_sqrt_mul_of_sq_le (norm_nonneg _)
        (div_nonneg (by linarith) (by linarith)) ?_
      have happly : sumOp N (by omega) (e.symm f) = f := e.apply_symm_apply f
      rw [show ‖e.symm f‖ ^ 2 = ∑ j : Fin N, ‖(e.symm f).1 j‖ ^ 2 from
          norm_sq_directMarginalSpace (e.symm f).1,
        show ‖f‖ ^ 2 = ‖∑ j : Fin N, coordEmbed N (by omega) j ((e.symm f).1 j)‖ ^ 2 by
          conv_lhs => rw [← happly]
          change ‖(sumOp N (by omega) (e.symm f) : EnergySpace N 1)‖ ^ 2 = _
          rw [coe_sumOp_apply]]
      exact sum_norm_sq_le_of_isCanonicalCoeff hN (e.symm f).2
  ContinuousLinearEquiv.equivOfInverse (sumOp N (by omega)) invCLM
    (fun φ ↦ e.symm_apply_apply φ) (fun f ↦ e.apply_symm_apply f)

/-- Applying `sumOpEquiv` agrees with `sumOp`. -/
@[simp]
theorem sumOpEquiv_apply (N : ℕ) (hN : 3 ≤ N) (φ : canonicalCoeffSpace N (by omega)) :
    sumOpEquiv N hN φ = sumOp N (by omega) φ := by
  rw [sumOpEquiv]; rfl

/-- Coercing `sumOpEquiv N hN φ` to `EnergySpace N 1` gives the coordinate sum. -/
theorem coe_sumOpEquiv_apply (N : ℕ) (hN : 3 ≤ N) (φ : canonicalCoeffSpace N (by omega)) :
    (sumOpEquiv N hN φ : EnergySpace N 1) = ∑ j : Fin N, coordEmbed N (by omega) j (φ.1 j) := by
  simp [coe_sumOp_apply]

/-- Reconstructing `f ∈ A_N` from its canonical coefficients `(sumOpEquiv N hN).symm f`. -/
theorem sum_coordEmbed_sumOpEquiv_symm (N : ℕ) (hN : 3 ≤ N)
    (f : additiveSubspace N (by omega)) :
    ∑ j : Fin N, coordEmbed N (by omega) j (((sumOpEquiv N hN).symm f).1 j) = f.1 := by
  have h := congrArg Subtype.val ((sumOpEquiv N hN).apply_symm_apply f)
  simpa only [sumOpEquiv_apply, coe_sumOp_apply] using h

/-- Explicit norm-squared bound for `(sumOpEquiv N hN).symm`. -/
theorem norm_sq_sumOpEquiv_symm_apply_le {N : ℕ} (hN : 3 ≤ N)
    (f : additiveSubspace N (by omega)) :
    ‖(sumOpEquiv N hN).symm f‖ ^ 2 ≤ ((N : ℝ) / ((N : ℝ) - 2)) * ‖f‖ ^ 2 := by
  have h := sum_norm_sq_le_of_isCanonicalCoeff hN ((sumOpEquiv N hN).symm f).2
  rw [← norm_sq_directMarginalSpace ((sumOpEquiv N hN).symm f).1,
    sum_coordEmbed_sumOpEquiv_symm N hN f] at h
  exact h

/-- Explicit operator norm bound `‖(sumOpEquiv N hN).symm‖ ≤ √(N / (N - 2))`. -/
theorem norm_sumOpEquiv_symm_le {N : ℕ} (hN : 3 ≤ N) :
    ‖(sumOpEquiv N hN).symm.toContinuousLinearMap‖ ≤ Real.sqrt ((N : ℝ) / ((N : ℝ) - 2)) := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
  change ‖(sumOpEquiv N hN).symm f‖ ≤ _
  exact le_sqrt_mul_of_sq_le (norm_nonneg _)
    (div_nonneg (by linarith) (by linarith)) (norm_sq_sumOpEquiv_symm_apply_le hN f)

end SumOperator

/-! ### Span of coordinate projection ranges and orthogonal complement -/

section AdditiveSubspaceSpan

/-- `additiveSubspace N hN ⊔ (ℝ ∙ constOne N 1)` equals the span of
`⋃ k, range (coordProjOp N k)`. -/
theorem additiveSubspace_sup_constOne {N : ℕ} (hN : 2 ≤ N) :
    additiveSubspace N hN ⊔ (ℝ ∙ constOne N 1) =
      Submodule.span ℝ (⋃ k : Fin N, Set.range (coordProjOp N k)) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro f ⟨⟨φ, rfl⟩, -⟩
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ?_
      exact Set.mem_iUnion.mpr ⟨k, coordEmbed N hN k (φ k), coordProjOp_coordEmbed N hN k (φ k)⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span
        (Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, constOne N 1, coordProjOp_constOne N ⟨0, by omega⟩⟩)
  · rw [Submodule.span_le]
    rintro _ hmem
    obtain ⟨k, g, rfl⟩ := Set.mem_iUnion.mp hmem
    set h := coordProjOp N k g
    let c := ⟪h, constOne N 1⟫_ℝ
    have hsplit : h = (h - c • constOne N 1) + c • constOne N 1 := by abel
    rw [SetLike.mem_coe, hsplit]
    refine Submodule.add_mem_sup ?_
      (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)))
    have hh_eq : h = coordEmbed N hN k (sliceAvgOp N hN k g) :=
      (DFunLike.congr_fun (coordEmbed_comp_sliceAvgOp N hN k) g).symm
    let ψ : Fin N → MarginalSpace N := fun j ↦
      if j = k then sliceAvgOp N hN k g - c • marginalConstOne N else 0
    refine ⟨⟨ψ, ?_⟩, ?_⟩
    · rw [Finset.sum_eq_single k]
      · simp [ψ, hh_eq, map_sub, map_smul, coordEmbed_constOne]
      · intro j _ hjk; simp [ψ, hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · simp only [c, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, norm_constOne (by omega : 1 ≤ N) 1, one_pow, mul_one,
        sub_self]

/-- Equivalent supremum-of-ranges form of `additiveSubspace_sup_constOne`. -/
theorem additiveSubspace_sup_constOne_eq_iSup_range {N : ℕ} (hN : 2 ≤ N) :
    additiveSubspace N hN ⊔ (ℝ ∙ constOne N 1) =
      ⨆ k : Fin N, LinearMap.range (coordProjOp N k).toLinearMap := by
  rw [additiveSubspace_sup_constOne hN, Submodule.span_iUnion]
  refine iSup_congr fun k ↦ ?_
  have hset : Set.range (coordProjOp N k) =
      ((LinearMap.range (coordProjOp N k).toLinearMap : Submodule ℝ (EnergySpace N 1)) :
        Set (EnergySpace N 1)) := by
    ext x; simp [LinearMap.mem_range]
  rw [hset, Submodule.span_eq]

/-- The orthogonal complement of `additiveSubspace N hN ⊔ (ℝ ∙ constOne N 1)` is
`⋂ k, ker (coordProjOp N k)`. -/
theorem orthogonal_additiveSubspace_sup_constOne {N : ℕ} (hN : 2 ≤ N) :
    (additiveSubspace N hN ⊔ (ℝ ∙ constOne N 1))ᗮ =
      ⨅ k : Fin N, LinearMap.ker (coordProjOp N k).toLinearMap := by
  ext f
  rw [additiveSubspace_sup_constOne hN, Submodule.mem_orthogonal, Submodule.mem_iInf]
  constructor
  · intro hf k
    rw [LinearMap.mem_ker]
    refine ext_inner_left ℝ fun g ↦ ?_
    rw [inner_zero_right, ContinuousLinearMap.coe_coe, ← coordProjOp_symm N k g f]
    exact hf (coordProjOp N k g) (Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, g, rfl⟩))
  · intro hf u hu
    refine Submodule.span_induction ?_ (inner_zero_left f)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]) hu
    rintro _ hmem
    obtain ⟨k, g, rfl⟩ := Set.mem_iUnion.mp hmem
    have hfk : coordProjOp N k f = 0 := by
      simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hf k
    rw [coordProjOp_symm N k g f, hfk, inner_zero_right]

/-- Any function orthogonal to both `additiveSubspace N hN` and `constOne N 1` is annihilated by
every coordinate projection `coordProjOp N k`. -/
theorem coordProjOp_eq_zero_of_mem_orthogonal_additiveSubspace {N : ℕ} (hN : 2 ≤ N)
    {f : EnergySpace N 1} (hfA : f ∈ (additiveSubspace N hN)ᗮ)
    (hf1 : ⟪f, constOne N 1⟫_ℝ = 0) (k : Fin N) :
    coordProjOp N k f = 0 := by
  have hmem : f ∈ (additiveSubspace N hN ⊔ (ℝ ∙ constOne N 1))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    rw [inner_add_left, (Submodule.mem_orthogonal _ _).mp hfA a ha, zero_add]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, hf1, mul_zero]
  rw [orthogonal_additiveSubspace_sup_constOne hN, Submodule.mem_iInf] at hmem
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hmem k

/-- For `3 ≤ N`, `additiveSubspace N (by omega) ⊔ (ℝ ∙ constOne N 1)` is closed in
`EnergySpace N 1`. -/
theorem isClosed_additiveSubspace_sup_constOne {N : ℕ} (hN : 3 ≤ N) :
    IsClosed ((additiveSubspace N (by omega) ⊔ (ℝ ∙ constOne N 1) :
      Submodule ℝ (EnergySpace N 1)) : Set (EnergySpace N 1)) := by
  have _ := hasOrthogonalProjection_additiveSubspace hN
  let A := additiveSubspace N (by omega)
  let P : EnergySpace N 1 →L[ℝ] EnergySpace N 1 :=
    A.starProjection + (innerSL ℝ (constOne N 1)).smulRight (constOne N 1)
  have hfix : ((A ⊔ (ℝ ∙ constOne N 1) : Submodule ℝ (EnergySpace N 1)) :
      Set (EnergySpace N 1)) = {f | P f = f} := by
    ext f
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hf
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
      have h1_orth : constOne N 1 ∈ Aᗮ := (Submodule.mem_orthogonal _ _).mpr
        fun _ hu ↦ inner_constOne_eq_zero_of_mem_additiveSubspace (by omega) hu
      have hPc : A.starProjection (c • constOne N 1) = 0 := by
        rw [map_smul, Submodule.starProjection_apply,
          Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal h1_orth,
          Submodule.coe_zero, smul_zero]
      have hPa : A.starProjection a = a := Submodule.starProjection_eq_self_iff.mpr ha
      have ha1 : ⟪constOne N 1, a⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact inner_constOne_eq_zero_of_mem_additiveSubspace (by omega) ha
      simp [P, hPa, hPc, inner_add_right, inner_smul_right, ha1,
        norm_constOne (by omega : 1 ≤ N) 1]
    · intro hPf
      rw [← hPf]
      exact Submodule.add_mem_sup (Submodule.starProjection_apply_mem A f)
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  rw [hfix]
  exact isClosed_eq P.continuous continuous_id

/-- For `3 ≤ N`, `additiveSubspace N (by omega) ⊔ (ℝ ∙ constOne N 1)` is a complete Hilbert
subspace. -/
theorem completeSpace_additiveSubspace_sup_constOne {N : ℕ} (hN : 3 ≤ N) :
    CompleteSpace ↥(additiveSubspace N (by omega) ⊔ (ℝ ∙ constOne N 1)) :=
  (isClosed_additiveSubspace_sup_constOne hN).completeSpace_coe

/-- For `3 ≤ N`, `additiveSubspace N (by omega) ⊔ (ℝ ∙ constOne N 1)` admits an orthogonal
projection. -/
theorem hasOrthogonalProjection_additiveSubspace_sup_constOne {N : ℕ} (hN : 3 ≤ N) :
    (additiveSubspace N (by omega) ⊔ (ℝ ∙ constOne N 1)).HasOrthogonalProjection := by
  have _ := completeSpace_additiveSubspace_sup_constOne hN; infer_instance

/-- For `3 ≤ N`, the orthogonal complement of `⋂ k, ker (coordProjOp N k)` is
`additiveSubspace N (by omega) ⊔ (ℝ ∙ constOne N 1)`. -/
theorem orthogonal_iInf_ker_coordProjOp {N : ℕ} (hN : 3 ≤ N) :
    (⨅ k : Fin N, LinearMap.ker (coordProjOp N k).toLinearMap)ᗮ =
      additiveSubspace N (by omega) ⊔ (ℝ ∙ constOne N 1) := by
  have _ := hasOrthogonalProjection_additiveSubspace_sup_constOne hN
  rw [← orthogonal_additiveSubspace_sup_constOne (by omega : 2 ≤ N),
    Submodule.orthogonal_orthogonal]

end AdditiveSubspaceSpan

end Papers.arxiv_2504_13533
