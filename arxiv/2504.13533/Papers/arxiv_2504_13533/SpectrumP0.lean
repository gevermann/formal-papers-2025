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

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Papers.arxiv_2504_13533.Chaoticity
public import Papers.arxiv_2504_13533.CorrelationOp
public import Papers.arxiv_2504_13533.ReducedForm
public import Papers.arxiv_2504_13533.Simplex

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Papers.arxiv_2504_13533.Slice

/-!
# Spectrum of `P^{(0)}`, spectral gap bound, and Erratum #2

This module characterizes the full spectrum, point spectrum (eigenvalues), second largest
eigenvalue `μ_N = 1 / N + 2 / N^2`, and quadratic spectral bound on `{1}ᗮ` for the unweighted
coordinate-projection average `P^{(0)} = (1 / N) ∑_k P_k` on `H_N = L²(S_N, σ_N)` for all
`N ≥ 3` (Lemma `\label{MUNLEM}`, equation `\label{mu0val}`), and proves the counterexample to the
claim that the spectrum of `P^{(0)}` consists solely of eigenvalues (Erratum #2: `1 / N` lies in
`spectrum ℝ P^{(0)}` as an accumulation point of eigenvalues without being an eigenvalue). All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.13533».weightedProjOp_zero_coordEmbed`,
  `Papers.«arxiv-2504.13533».weightedProjOp_zero_sum`,
  `Papers.«arxiv-2504.13533».weightedProjOp_zero_mem_additiveSubspace`, and
  `Papers.«arxiv-2504.13533».weightedProjOp_zero_eq_zero_of_ortho`: action of `P^{(0)}` on
  coordinate embeddings, additive sums, `A_N`, and `A_Nᗮ ∩ {1}ᗮ`.
* `Papers.«arxiv-2504.13533».blockCorrOp`, `Papers.«arxiv-2504.13533».sumOp_comp_blockCorrOp`,
  `Papers.«arxiv-2504.13533».symCoeffSubspace`, and
  `Papers.«arxiv-2504.13533».zeroSumCoeffSubspace`: the conjugated block operator
  `M^{(0)} = T⁻¹ P^{(0)} T` on `B_N` and its orthogonal invariant splitting `B_N = B_sym ⊕ B_zero`.
* `Papers.«arxiv-2504.13533».muN`: the second largest eigenvalue `μ_N = 1 / N + 2 / N^2`
  (equation `\label{mu0val}`).
* `Papers.«arxiv-2504.13533».isEigenvalue_weightedProjOp_zero_iff`: complete classification of all
  eigenvalues of `P^{(0)}` for `3 ≤ N`.
* `Papers.«arxiv-2504.13533».spectrum_weightedProjOp_zero_eq`: exact spectrum of `P^{(0)}` for
  `3 ≤ N`.
* `Papers.«arxiv-2504.13533».one_div_mem_spectrum_not_eigenvalue`: Erratum #2 — `1 / N` belongs to
  `spectrum ℝ P^{(0)}` but is not an eigenvalue of `P^{(0)}`.
* `Papers.«arxiv-2504.13533».second_largest_eigenvalue_weightedProjOp_zero` and
  `Papers.«arxiv-2504.13533».inner_weightedProjOp_zero_le`: Lemma `\label{MUNLEM}` — `μ_N` is the
  second largest spectral value of `P^{(0)}` and `⟪f, P^{(0)} f⟫ ≤ μ_N ‖f‖²` for all `f ⊥ 1`.

## Source correspondence

From `arXiv:2504.13533v2` (`SESGv2.tex`, Section 3):
* Lemma `\label{MUNLEM}` (`\label{mu0val}`) -> `weightedProjOp_zero_sum`, `blockCorrOp`,
  `sumOp_comp_blockCorrOp`, `muN`, `isEigenvalue_weightedProjOp_zero_iff`,
  `spectrum_weightedProjOp_zero_eq`, `second_largest_eigenvalue_weightedProjOp_zero`,
  `inner_weightedProjOp_zero_le`.

## Formalization notes

* Erratum #2 (`SESGv2.tex`, Lemma `\label{MUNLEM}`): The paper states that "the spectrum of
  `P^{(0)}` consists entirely of eigenvalues" because `K` is compact. However, the block-diagonal
  entries `(1 / N)(I + (N - 1) K)` and `(1 / N)(I - K)` are compact perturbations of `(1 / N) I`,
  not compact operators themselves; hence `1 / N` is an accumulation point of eigenvalues in the
  essential spectrum without being an eigenvalue (`one_div_mem_spectrum_not_eigenvalue`). The
  value `μ_N = 1 / N + 2 / N^2` of the second largest eigenvalue and the spectral gap bound on
  `{1}ᗮ` remain completely valid (`second_largest_eigenvalue_weightedProjOp_zero`,
  `inner_weightedProjOp_zero_le`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2504_13533

/-! ### Private basis and orthogonal-decomposition helpers -/

section PrivateHelpers

private theorem filter_ne_eq_erase {N : ℕ} (j : Fin N) :
    (Finset.univ.filter fun k : Fin N ↦ k ≠ j) = Finset.univ.erase j := by
  ext k; simp [Finset.mem_erase]

private theorem sum_ne_corrOp_eq {N : ℕ} (hN : 2 ≤ N) (φ : Fin N → MarginalSpace N) (j : Fin N) :
    ∑ k : Fin N with k ≠ j, corrOp N hN (φ k) =
      corrOp N hN (∑ k : Fin N, φ k) - corrOp N hN (φ j) := by
  rw [filter_ne_eq_erase, map_sum,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ corrOp N hN (φ k)) (Finset.mem_univ j)]
  abel

private theorem norm_orthoPoly' {N : ℕ} (hN : 2 ≤ N) (n : ℕ) : ‖orthoPoly N hN n‖ = 1 := by
  simpa only [orthoPolyBasis_apply] using (orthoPolyBasis N hN).orthonormal.1 n

private theorem inner_orthoPoly_ne {N : ℕ} (hN : 2 ≤ N) {m n : ℕ} (hmn : m ≠ n) :
    ⟪orthoPoly N hN m, orthoPoly N hN n⟫_ℝ = 0 := by
  simpa only [orthoPolyBasis_apply] using (orthoPolyBasis N hN).orthonormal.2 hmn

private theorem inner_orthoPoly_corrOp {N : ℕ} (hN : 2 ≤ N) (n : ℕ) (φ : MarginalSpace N) :
    ⟪orthoPoly N hN n, corrOp N hN φ⟫_ℝ = corrEigenval N n * ⟪orthoPoly N hN n, φ⟫_ℝ := by
  rw [← corrOp_symm hN, corrOp_orthoPoly hN n, real_inner_smul_left]

private theorem ext_inner_orthoPoly {N : ℕ} (hN : 2 ≤ N) {φ ψ : MarginalSpace N}
    (h : ∀ n : ℕ, ⟪orthoPoly N hN n, φ⟫_ℝ = ⟪orthoPoly N hN n, ψ⟫_ℝ) : φ = ψ :=
  (orthoPolyBasis N hN).repr.injective (by
    ext n
    simpa only [HilbertBasis.repr_apply_apply, orthoPolyBasis_apply] using h n)

private theorem exists_inner_orthoPoly_ne_zero {N : ℕ} (hN : 2 ≤ N) {φ : MarginalSpace N}
    (hφ : φ ≠ 0) : ∃ n : ℕ, ⟪orthoPoly N hN n, φ⟫_ℝ ≠ 0 := by
  by_contra hall; push Not at hall
  exact hφ (ext_inner_orthoPoly hN fun n ↦ by rw [hall n, inner_zero_right])

private theorem energySpace_decomp {N : ℕ} (hN : 3 ≤ N) (f : EnergySpace N 1) :
    ∃ (p h : EnergySpace N 1),
      f = ⟪f, constOne N 1⟫_ℝ • constOne N 1 + p + h ∧
      p ∈ additiveSubspace N (by omega) ∧
      h ∈ (additiveSubspace N (by omega))ᗮ ∧
      ⟪h, constOne N 1⟫_ℝ = 0 := by
  have _ := hasOrthogonalProjection_additiveSubspace hN
  let A := additiveSubspace N (by omega)
  let c : ℝ := ⟪f, constOne N 1⟫_ℝ
  let p : EnergySpace N 1 := A.starProjection f
  let h : EnergySpace N 1 := f - c • constOne N 1 - p
  have hp : p ∈ A := Submodule.starProjection_apply_mem A f
  have h1_orth : constOne N 1 ∈ Aᗮ := (Submodule.mem_orthogonal _ _).mpr
    fun _ hu ↦ inner_constOne_eq_zero_of_mem_additiveSubspace (by omega) hu
  have hh_orth : h ∈ Aᗮ := by
    rw [show h = (f - p) - c • constOne N 1 by dsimp only [h]; abel]
    exact Submodule.sub_mem _ (Submodule.sub_starProjection_mem_orthogonal f)
      (Submodule.smul_mem _ c h1_orth)
  have hh1 : ⟪h, constOne N 1⟫_ℝ = 0 := by
    simp only [h, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_constOne (by omega : 1 ≤ N) 1, one_pow, mul_one,
      inner_constOne_eq_zero_of_mem_additiveSubspace (by omega) hp, c, sub_self]
  exact ⟨p, h, by dsimp only [h]; abel, hp, hh_orth, hh1⟩

end PrivateHelpers

/-! ### Action of `P^{(0)}` on `A_N` and its orthogonal complement -/

section ActionOfP0

/-- Action of `P^{(0)}` on a single embedded one-coordinate function `ι_j φ`. -/
theorem weightedProjOp_zero_coordEmbed (N : ℕ) (hN : 2 ≤ N) (j : Fin N) (φ : MarginalSpace N) :
    weightedProjOp 0 N hN le_rfl (coordEmbed N hN j φ) =
      (1 / (N : ℝ)) • (coordEmbed N hN j φ +
        ∑ k : Fin N with k ≠ j, coordEmbed N hN k (corrOp N hN φ)) := by
  rw [weightedProjOp_zero_apply]; congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ coordProjOp N k (coordEmbed N hN j φ))
      (Finset.mem_univ j), coordProjOp_coordEmbed, filter_ne_eq_erase]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    coordProjOp_coordEmbed_ne hN (Finset.ne_of_mem_erase hk).symm φ

/-- Action of `P^{(0)}` on an additive function `∑ j, ι_j (φ j)` (proof of Lemma
`\label{MUNLEM}`). -/
theorem weightedProjOp_zero_sum (N : ℕ) (hN : 2 ≤ N) (φ : Fin N → MarginalSpace N) :
    weightedProjOp 0 N hN le_rfl (∑ j : Fin N, coordEmbed N hN j (φ j)) =
      (1 / (N : ℝ)) • ∑ j : Fin N,
        coordEmbed N hN j (φ j + ∑ k : Fin N with k ≠ j, corrOp N hN (φ k)) := by
  rw [weightedProjOp_zero_apply]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, ← Finset.add_sum_erase Finset.univ
      (fun k ↦ coordProjOp N j (coordEmbed N hN k (φ k))) (Finset.mem_univ j),
    coordProjOp_coordEmbed, filter_ne_eq_erase, map_add, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    coordProjOp_coordEmbed_ne hN (Finset.ne_of_mem_erase hk) (φ k)

private theorem isCanonicalCoeff_blockAction {N : ℕ} (hN : 2 ≤ N) {φ : Fin N → MarginalSpace N}
    (hφ : IsCanonicalCoeff N hN φ) :
    IsCanonicalCoeff N hN (fun j ↦
      (1 / (N : ℝ)) • (φ j + ∑ k : Fin N with k ≠ j, corrOp N hN (φ k))) := by
  obtain ⟨hφ0, hφ1⟩ := (isCanonicalCoeff_iff N hN φ).mp hφ
  have hS0 : ⟪∑ k : Fin N, φ k, marginalConstOne N⟫_ℝ = 0 := by
    rw [sum_inner]; exact Finset.sum_eq_zero fun k _ ↦ hφ0 k
  have hS1 : ⟪∑ k : Fin N, φ k, orthoPoly N hN 1⟫_ℝ = 0 := by rw [sum_inner]; exact hφ1
  have hK0 : ∀ ψ : MarginalSpace N, ⟪ψ, marginalConstOne N⟫_ℝ = 0 →
      ⟪corrOp N hN ψ, marginalConstOne N⟫_ℝ = 0 := fun ψ hψ ↦ by
    rw [corrOp_symm hN, corrOp_marginalConstOne hN, hψ]
  have hK1 : ∀ ψ : MarginalSpace N, ⟪ψ, orthoPoly N hN 1⟫_ℝ = 0 →
      ⟪corrOp N hN ψ, orthoPoly N hN 1⟫_ℝ = 0 := fun ψ hψ ↦ by
    rw [corrOp_symm hN, corrOp_orthoPoly hN 1, inner_smul_right, hψ, mul_zero]
  rw [isCanonicalCoeff_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [sum_ne_corrOp_eq hN φ j, real_inner_smul_left, inner_add_left, inner_sub_left, hφ0 j,
      hK0 _ hS0, hK0 _ (hφ0 j), sub_self, add_zero, mul_zero]
  · simp only [sum_ne_corrOp_eq hN φ, real_inner_smul_left, ← Finset.mul_sum]
    have hsum : ∑ j : Fin N, ⟪φ j + (corrOp N hN (∑ k : Fin N, φ k) - corrOp N hN (φ j)),
        orthoPoly N hN 1⟫_ℝ = 0 := by
      simp only [inner_add_left, inner_sub_left, Finset.sum_add_distrib, hφ1, zero_add,
        hK1 _ hS1, zero_sub, Finset.sum_neg_distrib]
      rw [← sum_inner, ← map_sum, hK1 _ hS1, neg_zero]
    rw [hsum, mul_zero]

/-- `P^{(0)}` maps the additive mean-zero subspace `A_N` into itself. -/
theorem weightedProjOp_zero_mem_additiveSubspace {N : ℕ} (hN : 2 ≤ N) {f : EnergySpace N 1}
    (hf : f ∈ additiveSubspace N hN) :
    weightedProjOp 0 N hN le_rfl f ∈ additiveSubspace N hN := by
  obtain ⟨φ, rfl, hφ⟩ := exists_canonical_rep hN hf
  rw [weightedProjOp_zero_sum N hN φ, Finset.smul_sum]
  have hrew : ∑ j : Fin N, (1 / (N : ℝ)) • coordEmbed N hN j
      (φ j + ∑ k : Fin N with k ≠ j, corrOp N hN (φ k)) =
      ∑ j : Fin N, coordEmbed N hN j
        ((1 / (N : ℝ)) • (φ j + ∑ k : Fin N with k ≠ j, corrOp N hN (φ k))) :=
    Finset.sum_congr rfl fun j _ ↦ (map_smul (coordEmbed N hN j) _ _).symm
  rw [hrew]
  exact sum_coordEmbed_mem_additiveSubspace_of_isCanonicalCoeff hN
    (isCanonicalCoeff_blockAction hN hφ)

/-- `P^{(0)}` annihilates every function orthogonal to both `A_N` and `1`. -/
theorem weightedProjOp_zero_eq_zero_of_ortho {N : ℕ} (hN : 2 ≤ N) {f : EnergySpace N 1}
    (hfA : f ∈ (additiveSubspace N hN)ᗮ) (hf1 : ⟪f, constOne N 1⟫_ℝ = 0) :
    weightedProjOp 0 N hN le_rfl f = 0 := by
  rw [weightedProjOp_zero_apply]
  have h0 := coordProjOp_eq_zero_of_mem_orthogonal_additiveSubspace hN hfA hf1
  simp [h0]

end ActionOfP0

/-! ### Block operator `M^{(0)} = T⁻¹ P^{(0)} T` on `B_N` and orthogonal splitting -/

section BlockOperator

private def blockCorrMap (N : ℕ) (hN : 2 ≤ N) :
    DirectMarginalSpace N →L[ℝ] DirectMarginalSpace N :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ MarginalSpace N)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦
      (1 / (N : ℝ)) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ MarginalSpace N) j -
        (corrOp N hN).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ MarginalSpace N) j) +
        (corrOp N hN).comp (∑ k : Fin N,
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ MarginalSpace N) k)))

private theorem blockCorrMap_apply (N : ℕ) (hN : 2 ≤ N) (φ : DirectMarginalSpace N) (j : Fin N) :
    blockCorrMap N hN φ j =
      (1 / (N : ℝ)) • (φ j + ∑ k : Fin N with k ≠ j, corrOp N hN (φ k)) := by
  simp only [blockCorrMap, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.coe_symm_continuousLinearEquiv, ContinuousLinearMap.pi_apply, PiLp.toLp_apply,
    smul_apply, add_apply, sub_apply, sum_apply, PiLp.proj_apply]
  rw [sum_ne_corrOp_eq hN (fun k ↦ φ k) j]; abel_nf

/-- The block operator `M^{(0)} = T⁻¹ P^{(0)} T` on `canonicalCoeffSpace N (by omega)`
(proof of Lemma `\label{MUNLEM}`). -/
def blockCorrOp (N : ℕ) (hN : 3 ≤ N) :
    canonicalCoeffSpace N (by omega) →L[ℝ] canonicalCoeffSpace N (by omega) :=
  ((blockCorrMap N (by omega)).comp (canonicalCoeffSpace N (by omega)).subtypeL).codRestrict
    (canonicalCoeffSpace N (by omega)) fun φ ↦ by
      rw [mem_canonicalCoeffSpace_iff]
      have hfun : (fun j : Fin N ↦
          ((blockCorrMap N (by omega)).comp (canonicalCoeffSpace N (by omega)).subtypeL) φ j) =
          fun j ↦ (1 / (N : ℝ)) •
            (φ.1 j + ∑ k : Fin N with k ≠ j, corrOp N (by omega) (φ.1 k)) :=
        funext fun j ↦ blockCorrMap_apply N (by omega) φ.1 j
      rw [hfun]
      exact isCanonicalCoeff_blockAction (by omega)
        ((mem_canonicalCoeffSpace_iff (by omega)).mp φ.2)

/-- Coordinate formula for `blockCorrOp`. -/
theorem blockCorrOp_apply (N : ℕ) (hN : 3 ≤ N) (φ : canonicalCoeffSpace N (by omega)) (j : Fin N) :
    (blockCorrOp N hN φ).1 j =
      (1 / (N : ℝ)) • (φ.1 j + ∑ k : Fin N with k ≠ j, corrOp N (by omega) (φ.1 k)) :=
  blockCorrMap_apply N (by omega) φ.1 j

/-- Sum-split coordinate formula for `blockCorrOp`:
`(M^{(0)} φ)_j = (1 / N) (φ_j - K φ_j + K (∑_k φ_k))`. -/
theorem blockCorrOp_apply_sum (N : ℕ) (hN : 3 ≤ N) (φ : canonicalCoeffSpace N (by omega))
    (j : Fin N) :
    (blockCorrOp N hN φ).1 j =
      (1 / (N : ℝ)) •
        (φ.1 j - corrOp N (by omega) (φ.1 j) + corrOp N (by omega) (∑ k : Fin N, φ.1 k)) := by
  rw [blockCorrOp_apply, sum_ne_corrOp_eq (by omega) (fun k ↦ φ.1 k) j]; abel_nf

/-- Conjugacy `P^{(0)} (T φ) = T (M^{(0)} φ)` between `P^{(0)}` on `A_N` and `blockCorrOp` on
`B_N` (proof of Lemma `\label{MUNLEM}`). -/
theorem sumOp_comp_blockCorrOp (N : ℕ) (hN : 3 ≤ N) (φ : canonicalCoeffSpace N (by omega)) :
    weightedProjOp 0 N (by omega) le_rfl (sumOp N (by omega) φ : EnergySpace N 1) =
      (sumOp N (by omega) (blockCorrOp N hN φ) : EnergySpace N 1) := by
  rw [coe_sumOp_apply, coe_sumOp_apply, weightedProjOp_zero_sum N (by omega) (fun j ↦ φ.1 j),
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [blockCorrOp_apply, map_smul]

/-- Equivalent conjugacy statement using `sumOpEquiv`. -/
theorem sumOpEquiv_comp_blockCorrOp (N : ℕ) (hN : 3 ≤ N) (φ : canonicalCoeffSpace N (by omega)) :
    weightedProjOp 0 N (by omega) le_rfl (sumOpEquiv N hN φ : EnergySpace N 1) =
      (sumOpEquiv N hN (blockCorrOp N hN φ) : EnergySpace N 1) := by
  simpa only [sumOpEquiv_apply] using sumOp_comp_blockCorrOp N hN φ

/-- The symmetric (constant-coordinate) subspace `B_sym ⊆ B_N`. -/
def symCoeffSubspace (N : ℕ) (hN : 2 ≤ N) : Submodule ℝ (canonicalCoeffSpace N hN) where
  carrier := {φ | ∀ j k : Fin N, φ.1 j = φ.1 k}
  add_mem' := by
    intro φ ψ hφ hψ j k
    change φ.1 j + ψ.1 j = φ.1 k + ψ.1 k
    rw [hφ j k, hψ j k]
  zero_mem' := fun _ _ ↦ rfl
  smul_mem' := by
    intro c φ hφ j k
    change c • φ.1 j = c • φ.1 k
    rw [hφ j k]

/-- Membership characterization for `symCoeffSubspace`. -/
@[simp]
theorem mem_symCoeffSubspace_iff {N : ℕ} (hN : 2 ≤ N) {φ : canonicalCoeffSpace N hN} :
    φ ∈ symCoeffSubspace N hN ↔ ∀ j k : Fin N, φ.1 j = φ.1 k :=
  Iff.rfl

/-- The zero-sum subspace `B_zero ⊆ B_N`. -/
def zeroSumCoeffSubspace (N : ℕ) (hN : 2 ≤ N) : Submodule ℝ (canonicalCoeffSpace N hN) where
  carrier := {φ | ∑ j : Fin N, φ.1 j = 0}
  add_mem' := by
    intro φ ψ hφ hψ
    change ∑ j : Fin N, (φ.1 j + ψ.1 j) = 0
    rw [Finset.sum_add_distrib, hφ, hψ, add_zero]
  zero_mem' := by change ∑ _j : Fin N, (0 : MarginalSpace N) = 0; simp
  smul_mem' := by
    intro c φ hφ
    change ∑ j : Fin N, c • φ.1 j = 0
    rw [← Finset.smul_sum, hφ, smul_zero]

/-- Membership characterization for `zeroSumCoeffSubspace`. -/
@[simp]
theorem mem_zeroSumCoeffSubspace_iff {N : ℕ} (hN : 2 ≤ N) {φ : canonicalCoeffSpace N hN} :
    φ ∈ zeroSumCoeffSubspace N hN ↔ ∑ j : Fin N, φ.1 j = 0 :=
  Iff.rfl

/-- On `B_sym`, `blockCorrOp` acts diagonally as `(1 / N) (I + (N - 1) K)`. -/
theorem blockCorrOp_apply_of_mem_symCoeffSubspace {N : ℕ} (hN : 3 ≤ N)
    {φ : canonicalCoeffSpace N (by omega)} (hφ : φ ∈ symCoeffSubspace N (by omega)) (j : Fin N) :
    (blockCorrOp N hN φ).1 j =
      (1 / (N : ℝ)) • (φ.1 j + ((N : ℝ) - 1) • corrOp N (by omega) (φ.1 j)) := by
  rw [blockCorrOp_apply_sum]
  have hsum : ∑ k : Fin N, φ.1 k = (N : ℝ) • φ.1 j := by
    rw [Finset.sum_congr rfl fun k _ ↦ hφ k j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [hsum, map_smul, sub_smul, one_smul]; congr 1; abel

/-- `blockCorrOp` preserves `symCoeffSubspace`. -/
theorem blockCorrOp_mem_symCoeffSubspace {N : ℕ} (hN : 3 ≤ N)
    {φ : canonicalCoeffSpace N (by omega)} (hφ : φ ∈ symCoeffSubspace N (by omega)) :
    blockCorrOp N hN φ ∈ symCoeffSubspace N (by omega) := fun j k ↦ by
  rw [blockCorrOp_apply_of_mem_symCoeffSubspace hN hφ j,
    blockCorrOp_apply_of_mem_symCoeffSubspace hN hφ k, hφ j k]

/-- On `B_zero`, `blockCorrOp` acts diagonally as `(1 / N) (I - K)`. -/
theorem blockCorrOp_apply_of_mem_zeroSumCoeffSubspace {N : ℕ} (hN : 3 ≤ N)
    {φ : canonicalCoeffSpace N (by omega)} (hφ : φ ∈ zeroSumCoeffSubspace N (by omega))
    (j : Fin N) :
    (blockCorrOp N hN φ).1 j =
      (1 / (N : ℝ)) • (φ.1 j - corrOp N (by omega) (φ.1 j)) := by
  rw [blockCorrOp_apply_sum, hφ, map_zero, add_zero]

/-- `blockCorrOp` preserves `zeroSumCoeffSubspace`. -/
theorem blockCorrOp_mem_zeroSumCoeffSubspace {N : ℕ} (hN : 3 ≤ N)
    {φ : canonicalCoeffSpace N (by omega)} (hφ : φ ∈ zeroSumCoeffSubspace N (by omega)) :
    blockCorrOp N hN φ ∈ zeroSumCoeffSubspace N (by omega) := by
  rw [mem_zeroSumCoeffSubspace_iff]
  calc ∑ j : Fin N, (blockCorrOp N hN φ).1 j
      = ∑ j : Fin N, (1 / (N : ℝ)) • (φ.1 j - corrOp N (by omega) (φ.1 j)) :=
        Finset.sum_congr rfl fun j _ ↦ blockCorrOp_apply_of_mem_zeroSumCoeffSubspace hN hφ j
    _ = (1 / (N : ℝ)) • ((∑ j : Fin N, φ.1 j) - corrOp N (by omega) (∑ j : Fin N, φ.1 j)) := by
        rw [← Finset.smul_sum, Finset.sum_sub_distrib, map_sum]
    _ = 0 := by rw [hφ, map_zero, sub_self, smul_zero]

/-- Every `φ ∈ B_N` decomposes orthogonally as `φ = φ_sym + φ_zero` with
`φ_sym ∈ B_sym`, `φ_zero ∈ B_zero`, and `⟪φ_sym, φ_zero⟫ = 0`. -/
theorem exists_sym_add_zeroSum {N : ℕ} (hN : 2 ≤ N) (φ : canonicalCoeffSpace N hN) :
    ∃ (φ_sym φ_zero : canonicalCoeffSpace N hN),
      φ_sym ∈ symCoeffSubspace N hN ∧
      φ_zero ∈ zeroSumCoeffSubspace N hN ∧
      φ = φ_sym + φ_zero ∧
      ⟪φ_sym, φ_zero⟫_ℝ = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hφ0, hφ1⟩ := (isCanonicalCoeff_iff N hN _).mp ((mem_canonicalCoeffSpace_iff hN).mp φ.2)
  let ψbar : MarginalSpace N := (1 / (N : ℝ)) • ∑ k : Fin N, φ.1 k
  have hψbar_0 : ⟪ψbar, marginalConstOne N⟫_ℝ = 0 := by
    simp only [ψbar, real_inner_smul_left, sum_inner, Finset.sum_eq_zero fun k _ ↦ hφ0 k, mul_zero]
  have hψbar_1 : ⟪ψbar, orthoPoly N hN 1⟫_ℝ = 0 := by
    simp only [ψbar, real_inner_smul_left, sum_inner, hφ1, mul_zero]
  let φ_sym : canonicalCoeffSpace N hN :=
    ⟨WithLp.toLp 2 (fun _ : Fin N ↦ ψbar),
      (mem_canonicalCoeffSpace_iff hN).mpr
        ((isCanonicalCoeff_iff N hN _).mpr ⟨fun _ ↦ hψbar_0, by simp [hψbar_1]⟩)⟩
  let φ_zero : canonicalCoeffSpace N hN := φ - φ_sym
  have hzero_mem : φ_zero ∈ zeroSumCoeffSubspace N hN := by
    rw [mem_zeroSumCoeffSubspace_iff]
    change ∑ j : Fin N, (φ.1 j - ψbar) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ N ψbar]
    simp only [ψbar, smul_smul, mul_one_div_cancel hN0, one_smul, sub_self]
  refine ⟨φ_sym, φ_zero, fun _ _ ↦ rfl, hzero_mem, by dsimp only [φ_zero]; abel, ?_⟩
  change ⟪φ_sym.1, φ_zero.1⟫_ℝ = 0
  rw [PiLp.inner_apply]
  change ∑ j : Fin N, ⟪ψbar, φ_zero.1 j⟫_ℝ = 0
  rw [← inner_sum, hzero_mem, inner_zero_right]

end BlockOperator

/-! ### Eigenvalue arithmetic, explicit eigenvectors, and eigenvalue classification -/

section Eigenvalues

/-- The second largest eigenvalue `μ_N = 1 / N + 2 / N^2` of `P^{(0)}` (equation
`\label{mu0val}`). -/
def muN (N : ℕ) : ℝ := 1 / (N : ℝ) + 2 / ((N : ℝ) ^ 2)

/-- Unfolding lemma for `muN`. -/
theorem muN_def (N : ℕ) : muN N = 1 / (N : ℝ) + 2 / ((N : ℝ) ^ 2) := by rw [muN]

/-- `muN N` is strictly positive for `1 ≤ N`. -/
theorem muN_pos {N : ℕ} (hN : 1 ≤ N) : 0 < muN N := by
  have _ : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [muN_def]; positivity

/-- `muN N < 1` for all `3 ≤ N`. -/
theorem muN_lt_one {N : ℕ} (hN : 3 ≤ N) : muN N < 1 := by
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  rw [muN_def]
  have hdiff : 1 - (1 / (N : ℝ) + 2 / (N : ℝ) ^ 2) =
      (((N : ℝ) - 2) * ((N : ℝ) + 1)) / (N : ℝ) ^ 2 := by
    field_simp [hNpos.ne']; ring
  have hpos : 0 < (((N : ℝ) - 2) * ((N : ℝ) + 1)) / (N : ℝ) ^ 2 :=
    div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos hNpos)
  linarith

/-- `μ_N` equals the `n = 2` symmetric-block eigenvalue `(1 + (N - 1) κ_2) / N`. -/
theorem muN_eq_symEigenval_two {N : ℕ} (hN : 2 ≤ N) :
    (1 + ((N : ℝ) - 1) * corrEigenval N 2) / (N : ℝ) = muN N := by
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  rw [corrEigenval_two hN, muN_def]
  field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) - 1 ≠ 0 by linarith]

private theorem abs_corrEigenval_le_of_le {N : ℕ} (hN : 2 ≤ N) {m n : ℕ} (hmn : m ≤ n) :
    |corrEigenval N n| ≤ |corrEigenval N m| := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (abs_corrEigenval_antitone hN k).trans ih

private theorem symEigenval_bounds {N : ℕ} (hN : 3 ≤ N) {n : ℕ} (hn : 2 ≤ n) :
    0 < 1 + ((N : ℝ) - 1) * corrEigenval N n ∧
      (1 + ((N : ℝ) - 1) * corrEigenval N n) / (N : ℝ) ≤ muN N := by
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hκ := abs_le.mp ((abs_corrEigenval_le_of_le (N := N) (by omega) hn).trans_eq
    (by rw [corrEigenval_two (by omega), abs_of_nonneg (by positivity)]))
  have hmul : ((N : ℝ) - 1) * (2 / ((N : ℝ) * ((N : ℝ) - 1))) = 2 / (N : ℝ) := by
    field_simp [hNpos.ne', hN1pos.ne']
  constructor
  · have hlow : -(2 / (N : ℝ)) ≤ ((N : ℝ) - 1) * corrEigenval N n := by
      have h1 := mul_le_mul_of_nonneg_left hκ.1 hN1pos.le
      rw [mul_neg, hmul] at h1; exact h1
    linarith [(div_lt_one hNpos).mpr (by linarith : (2 : ℝ) < N)]
  · rw [← muN_eq_symEigenval_two (by omega : 2 ≤ N), corrEigenval_two (by omega)]
    exact div_le_div_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left hκ.2 hN1pos.le]) hNpos.le

private theorem antiEigenval_bounds {N : ℕ} (hN : 3 ≤ N) {n : ℕ} (hn : 1 ≤ n) :
    0 < 1 - corrEigenval N n ∧ (1 - corrEigenval N n) / (N : ℝ) ≤ muN N := by
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hκ := abs_le.mp ((abs_corrEigenval_le_of_le (N := N) (by omega) hn).trans_eq
    (by rw [corrEigenval_one (by omega), neg_div, abs_neg, abs_of_nonneg (by positivity)]))
  constructor
  · linarith [(div_lt_one hN1pos).mpr (by linarith : (1 : ℝ) < (N : ℝ) - 1)]
  · rw [muN_def]
    have hstep1 : (1 - corrEigenval N n) / (N : ℝ) ≤
        1 / (N : ℝ) + 1 / ((N : ℝ) * ((N : ℝ) - 1)) := by
      have hdiv := div_le_div_of_nonneg_right (by linarith : 1 - corrEigenval N n ≤
        1 + 1 / ((N : ℝ) - 1)) hNpos.le
      have heq : (1 + 1 / ((N : ℝ) - 1)) / (N : ℝ) =
          1 / (N : ℝ) + 1 / ((N : ℝ) * ((N : ℝ) - 1)) := by
        field_simp [hNpos.ne', hN1pos.ne']
      linarith
    have hstep2 : 1 / ((N : ℝ) * ((N : ℝ) - 1)) ≤ 2 / (N : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

private theorem marginalMeasure_singleton_eq_zero {N : ℕ} (hN : 2 ≤ N) (c : ℝ) :
    marginalMeasure N {c} = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hpre : ((fun x : ℝ ↦ (N : ℝ) * x) ⁻¹' ({c} : Set ℝ)).Finite :=
    (Set.finite_singleton c).preimage (mul_right_injective₀ hNpos.ne').injOn
  rw [marginalMeasure_of_two_le hN,
    Measure.map_apply (continuous_const_mul (N : ℝ)).measurable (measurableSet_singleton c)]
  exact withDensity_absolutelyContinuous _ _ (hpre.measure_zero volume)

private theorem ae_coord_ne_uniformSimplexMeasure {N : ℕ} (hN : 2 ≤ N) {i j : Fin N}
    (hij : i ≠ j) :
    ∀ᵐ η ∂uniformSimplexMeasure N 1, η i ≠ η j := by
  have _ : IsProbabilityMeasure (marginalMeasure N) := isProbabilityMeasure_marginalMeasure hN
  have _ : IsProbabilityMeasure (uniformSimplexMeasure (N - 1) 1) :=
    isProbabilityMeasure_uniformSimplexMeasure (by omega) 1
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  have hmeas_set : MeasurableSet {η : EuclideanSpace ℝ (Fin N) | η i ≠ η j} :=
    (isClosed_eq (PiLp.continuous_apply 2 _ i)
      (PiLp.continuous_apply 2 _ j)).isOpen_compl.measurableSet
  rw [← (measurePreserving_sliceMapAt hN i).map_eq,
    ae_map_iff (measurable_sliceMapAt N hN i).aemeasurable hmeas_set]
  let s : Set (ℝ × EuclideanSpace ℝ (Fin (N - 1))) :=
    {p | sliceMapAt N hN i p.1 p.2 i ≠ sliceMapAt N hN i p.1 p.2 j}
  have hs_meas : MeasurableSet s := (measurable_sliceMapAt N hN i) hmeas_set
  have hswap : ((uniformSimplexMeasure (N - 1) 1).prod (marginalMeasure N)).map Prod.swap =
      (marginalMeasure N).prod (uniformSimplexMeasure (N - 1) 1) := Measure.prod_swap
  have hs_ae : ∀ᵐ p ∂((marginalMeasure N).prod (uniformSimplexMeasure (N - 1) 1)), p ∈ s := by
    rw [← hswap, ae_map_iff (p := (· ∈ s)) measurable_swap.aemeasurable hs_meas,
      Measure.ae_prod_iff_ae_ae (measurable_swap hs_meas)]
    filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N - 1) one_pos]
      with ξ hξ
    let j' : Fin (N - 1) := (insertCoordEquiv (by omega) i).symm ⟨j, hij.symm⟩
    have hden_pos : 0 < (N : ℝ) - 1 + ξ j' := by linarith [(mem_energySimplex_iff.mp hξ).1 j']
    let c : ℝ := (N : ℝ) * ξ j' / ((N : ℝ) - 1 + ξ j')
    filter_upwards [compl_mem_ae_iff.mpr (by simpa using marginalMeasure_singleton_eq_zero hN c)]
      with t ht
    change sliceMapAt N hN i t ξ i ≠ sliceMapAt N hN i t ξ j
    rw [sliceMapAt_apply_self, sliceMapAt_apply_ne hij.symm]
    intro heq; apply ht
    have hmul : t * ((N : ℝ) - 1) = ((N : ℝ) - t) * ξ j' := by
      have h1 := congrArg (· * ((N : ℝ) - 1)) heq
      dsimp only at h1; rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hN1_pos.ne'] at h1
    exact (eq_div_iff hden_pos.ne').mpr (by linarith)
  exact hs_ae

/-- For `3 ≤ N`, `0` is an eigenvalue of `P^{(0)}`, witnessed by the antisymmetric Vandermonde
function `(η 0 - η 1) * (η 1 - η 2) * (η 2 - η 0)`. -/
theorem exists_eigenvec_zero_weightedProjOp_zero {N : ℕ} (hN : 3 ≤ N) :
    ∃ f : EnergySpace N 1, f ≠ 0 ∧ weightedProjOp 0 N (by omega) le_rfl f = (0 : ℝ) • f := by
  have _ : IsProbabilityMeasure (uniformSimplexMeasure N 1) :=
    isProbabilityMeasure_uniformSimplexMeasure (by omega) 1
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have h20 : i2 ≠ i0 := by simp [i2, i0, Fin.ext_iff]
  let gfun : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun η ↦ (η i0 - η i1) * (η i1 - η i2) * (η i2 - η i0)
  have hg_cont : Continuous gfun :=
    (((PiLp.continuous_apply 2 _ i0).sub (PiLp.continuous_apply 2 _ i1)).mul
      ((PiLp.continuous_apply 2 _ i1).sub (PiLp.continuous_apply 2 _ i2))).mul
      ((PiLp.continuous_apply 2 _ i2).sub (PiLp.continuous_apply 2 _ i0))
  have hg_memLp : MemLp gfun 2 (uniformSimplexMeasure N 1) := by
    refine MemLp.of_bound hg_cont.aestronglyMeasurable ((N : ℝ) ^ 3) ?_
    filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
      with η hη
    have hbd : ∀ a b : Fin N, |η a - η b| ≤ (N : ℝ) := fun a b ↦ by
      have haN : η a ≤ N := by simpa using coord_le_of_mem_energySimplex hη a
      have hbN : η b ≤ N := by simpa using coord_le_of_mem_energySimplex hη b
      rw [abs_le]; constructor <;>
        linarith [(mem_energySimplex_iff.mp hη).1 a, (mem_energySimplex_iff.mp hη).1 b]
    rw [Real.norm_eq_abs]; simp only [gfun, abs_mul]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc |η i0 - η i1| * |η i1 - η i2| * |η i2 - η i0|
        ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) :=
          mul_le_mul (mul_le_mul (hbd i0 i1) (hbd i1 i2) (abs_nonneg _) hN0)
            (hbd i2 i0) (abs_nonneg _) (mul_nonneg hN0 hN0)
      _ = (N : ℝ) ^ 3 := by ring
  let g : EnergySpace N 1 := hg_memLp.toLp gfun
  have hg_coe := hg_memLp.coeFn_toLp
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hae0 : (g : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[uniformSimplexMeasure N 1] 0 := by
      rw [hg0]; exact Lp.coeFn_zero ℝ 2 (uniformSimplexMeasure N 1)
    obtain ⟨η, ⟨h1, h2⟩, ⟨hne01, hne12⟩, hne20⟩ := ((hg_coe.and hae0).and
      (((ae_coord_ne_uniformSimplexMeasure (by omega) h01).and
        (ae_coord_ne_uniformSimplexMeasure (by omega) h12)).and
        (ae_coord_ne_uniformSimplexMeasure (by omega) h20))).exists
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne01) (sub_ne_zero.mpr hne12))
      (sub_ne_zero.mpr hne20) (by change gfun η = 0; rw [← h1, h2, Pi.zero_apply])
  have hg_proj : ∀ k : Fin N, coordProjOp N k g = 0 := by
    intro k
    have hex_swap : ∃ e : Equiv.Perm (Fin N), e k = k ∧ ∀ η : EuclideanSpace ℝ (Fin N),
        gfun (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e η) = -gfun η := by
      have happly : ∀ (a b : Fin N) (η : EuclideanSpace ℝ (Fin N)) (m : Fin N),
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b) η) m =
            η (Equiv.swap a b m) := fun a b η m ↦ by
        rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_swap]
      by_cases hk0 : k = i0
      · exact ⟨Equiv.swap i1 i2, hk0 ▸ Equiv.swap_apply_of_ne_of_ne h01 h20.symm, fun η ↦ by
          simp only [gfun, happly, Equiv.swap_apply_of_ne_of_ne h01 h20.symm,
            Equiv.swap_apply_left, Equiv.swap_apply_right]; ring⟩
      · by_cases hk1 : k = i1
        · exact ⟨Equiv.swap i2 i0, hk1 ▸ Equiv.swap_apply_of_ne_of_ne h12 h01.symm, fun η ↦ by
            simp only [gfun, happly, Equiv.swap_apply_of_ne_of_ne h12 h01.symm,
              Equiv.swap_apply_left, Equiv.swap_apply_right]; ring⟩
        · exact ⟨Equiv.swap i0 i1, Equiv.swap_apply_of_ne_of_ne hk0 hk1, fun η ↦ by
            simp only [gfun, happly, Equiv.swap_apply_of_ne_of_ne h20 h12.symm,
              Equiv.swap_apply_left, Equiv.swap_apply_right]; ring⟩
    obtain ⟨e, hek, heneg⟩ := hex_swap
    let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    have hLk : ∀ η : EuclideanSpace ℝ (Fin N), (L η) k = η k := fun η ↦ by
      rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        (Equiv.symm_apply_eq e).mpr hek.symm]
    have hslice : sliceAvgOp N (by omega) k g = 0 := by
      refine ext_inner_right ℝ fun ψ ↦ ?_
      rw [inner_zero_left, inner_sliceAvgOp_eq]
      have hint : Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ gfun η * ψ (η k))
          (uniformSimplexMeasure N 1) :=
        ((Lp.memLp g).integrable_mul (Lp.memLp (coordEmbed N (by omega) k ψ))).congr
          (by
            filter_upwards [hg_coe, coeFn_coordEmbed N (by omega) k ψ] with η h1 h2
            simp only [Pi.mul_apply, g, h1, h2])
      have hinner_eq : ⟪g, coordEmbed N (by omega) k ψ⟫_ℝ =
          ∫ η, gfun η * ψ (η k) ∂uniformSimplexMeasure N 1 := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg_coe, coeFn_coordEmbed N (by omega) k ψ] with η h1 h2
        simp only [Real.inner_apply, g, h1, h2, mul_comm]
      have hperm := uniformSimplexMeasure_perm 1 e
      have hneg_eq : ∫ η, gfun η * ψ (η k) ∂uniformSimplexMeasure N 1 =
          -(∫ η, gfun η * ψ (η k) ∂uniformSimplexMeasure N 1) :=
        calc ∫ η, gfun η * ψ (η k) ∂uniformSimplexMeasure N 1
            = ∫ η, gfun η * ψ (η k) ∂(uniformSimplexMeasure N 1).map L := by rw [hperm]
          _ = ∫ η, gfun (L η) * ψ ((L η) k) ∂uniformSimplexMeasure N 1 :=
              integral_map L.continuous.measurable.aemeasurable
                (hperm.symm ▸ hint.aestronglyMeasurable)
          _ = ∫ η, -(gfun η * ψ (η k)) ∂uniformSimplexMeasure N 1 :=
              integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
                dsimp only; rw [heneg η, hLk η, neg_mul])
          _ = -(∫ η, gfun η * ψ (η k) ∂uniformSimplexMeasure N 1) := integral_neg _
      linarith
    rw [← DFunLike.congr_fun (coordEmbed_comp_sliceAvgOp N (by omega) k) g,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hslice, map_zero]
  exact ⟨g, hg_ne, by rw [weightedProjOp_zero_apply, zero_smul]; simp [hg_proj]⟩

/-- Symmetric-mode eigenfunctions `∑ j, ι_j(ϕ_n)` (`n ≥ 2`) of `P^{(0)}`. -/
theorem weightedProjOp_zero_symMode {N : ℕ} (hN : 3 ≤ N) {n : ℕ} (hn : 2 ≤ n) :
    let f : EnergySpace N 1 := ∑ j : Fin N, coordEmbed N (by omega) j (orthoPoly N (by omega) n)
    f ≠ 0 ∧ ⟪f, constOne N 1⟫_ℝ = 0 ∧
      weightedProjOp 0 N (by omega) le_rfl f =
        ((1 + ((N : ℝ) - 1) * corrEigenval N n) / (N : ℝ)) • f := by
  have h0 : ⟪orthoPoly N (by omega) n, marginalConstOne N⟫_ℝ = 0 := by
    rw [← orthoPoly_zero (by omega : 2 ≤ N)]; exact inner_orthoPoly_ne (by omega) (by omega)
  have h1 : ⟪orthoPoly N (by omega) n, orthoPoly N (by omega) 1⟫_ℝ = 0 :=
    inner_orthoPoly_ne (by omega) (by omega)
  let φ : canonicalCoeffSpace N (by omega) :=
    ⟨WithLp.toLp 2 (fun _ : Fin N ↦ orthoPoly N (by omega) n),
      (mem_canonicalCoeffSpace_iff (by omega)).mpr
        ((isCanonicalCoeff_iff N (by omega) _).mpr ⟨fun _ ↦ h0, by simp [h1]⟩)⟩
  have hφ_sym : φ ∈ symCoeffSubspace N _ := fun _ _ ↦ rfl
  have hφ_ne : φ ≠ 0 := by
    intro h0'
    have hcoord : orthoPoly N (by omega) n = 0 := by
      simpa [φ] using congrFun (congrArg WithLp.ofLp (congrArg Subtype.val h0')) ⟨0, by omega⟩
    have hnorm := norm_orthoPoly' (by omega : 2 ≤ N) n
    rw [hcoord, norm_zero] at hnorm; norm_num at hnorm
  have hTφ : (sumOp N (by omega) φ : EnergySpace N 1) =
      ∑ j : Fin N, coordEmbed N (by omega) j (orthoPoly N (by omega) n) := by
    simp [coe_sumOp_apply, φ]
  have hMφ : blockCorrOp N hN φ =
      ((1 + ((N : ℝ) - 1) * corrEigenval N n) / (N : ℝ)) • φ := by
    refine Subtype.ext (PiLp.ext fun j ↦ ?_)
    change (blockCorrOp N hN φ).1 j =
      ((1 + ((N : ℝ) - 1) * corrEigenval N n) / (N : ℝ)) • orthoPoly N (by omega) n
    rw [blockCorrOp_apply_of_mem_symCoeffSubspace hN hφ_sym j]
    change (1 / (N : ℝ)) • (orthoPoly N (by omega) n +
        ((N : ℝ) - 1) • corrOp N (by omega) (orthoPoly N (by omega) n)) = _
    rw [corrOp_orthoPoly (by omega) n, smul_smul]
    module
  refine ⟨fun hzero ↦ hφ_ne (sumOp_injective hN (Subtype.ext ?_)), ?_, ?_⟩
  · rw [hTφ, hzero, map_zero, Submodule.coe_zero]
  · rw [← hTφ]
    exact inner_constOne_eq_zero_of_mem_additiveSubspace (by omega) (sumOp N (by omega) φ).2
  · rw [← hTφ, sumOp_comp_blockCorrOp N hN φ, hMφ, map_smul, Submodule.coe_smul]

/-- Antisymmetric-mode eigenfunctions `ι_0(ϕ_n) - ι_1(ϕ_n)` (`n ≥ 1`) of `P^{(0)}`. -/
theorem weightedProjOp_zero_antiMode {N : ℕ} (hN : 3 ≤ N) {n : ℕ} (hn : 1 ≤ n) :
    let f : EnergySpace N 1 :=
      coordEmbed N (by omega) ⟨0, by omega⟩ (orthoPoly N (by omega) n) -
        coordEmbed N (by omega) ⟨1, by omega⟩ (orthoPoly N (by omega) n)
    f ≠ 0 ∧ ⟪f, constOne N 1⟫_ℝ = 0 ∧
      weightedProjOp 0 N (by omega) le_rfl f =
        ((1 - corrEigenval N n) / (N : ℝ)) • f := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h0 : ⟪orthoPoly N (by omega) n, marginalConstOne N⟫_ℝ = 0 := by
    rw [← orthoPoly_zero (by omega : 2 ≤ N)]; exact inner_orthoPoly_ne (by omega) (by omega)
  let c : Fin N → ℝ := fun j ↦ if j = i0 then 1 else if j = i1 then -1 else 0
  have hsum_c : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (v : Fin N → E),
      ∑ j : Fin N, c j • v j = v i0 - v i1 := fun v ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, c j • v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [c, Finset.ne_of_mem_erase hj, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)]
    rw [hrest, add_zero]
    simp [c, h01.symm, sub_eq_add_neg]
  let φfun : Fin N → MarginalSpace N := fun j ↦ c j • orthoPoly N (by omega) n
  have hφ_sum : ∑ j : Fin N, φfun j = 0 := by
    have := hsum_c (fun _ : Fin N ↦ orthoPoly N (by omega) n)
    simpa [φfun] using this
  let φ : canonicalCoeffSpace N (by omega) :=
    ⟨WithLp.toLp 2 φfun, (mem_canonicalCoeffSpace_iff (by omega)).mpr
      ((isCanonicalCoeff_iff N (by omega) _).mpr
        ⟨fun j ↦ by simp only [φfun, real_inner_smul_left, h0, mul_zero],
          by rw [← sum_inner, hφ_sum, inner_zero_left]⟩)⟩
  have hφ_zero : φ ∈ zeroSumCoeffSubspace N _ := by
    simpa [mem_zeroSumCoeffSubspace_iff, φ] using hφ_sum
  have hφ_ne : φ ≠ 0 := by
    intro h0'
    have hcoord : orthoPoly N (by omega) n = 0 := by
      simpa [φ, φfun, c] using congrFun (congrArg WithLp.ofLp (congrArg Subtype.val h0')) i0
    have hnorm := norm_orthoPoly' (by omega : 2 ≤ N) n
    rw [hcoord, norm_zero] at hnorm; norm_num at hnorm
  have hTφ : (sumOp N (by omega) φ : EnergySpace N 1) =
      coordEmbed N (by omega) i0 (orthoPoly N (by omega) n) -
        coordEmbed N (by omega) i1 (orthoPoly N (by omega) n) := by
    rw [coe_sumOp_apply]
    simpa only [φ, φfun, map_smul] using
      hsum_c (fun j : Fin N ↦ coordEmbed N (by omega) j (orthoPoly N (by omega) n))
  have hMφ : blockCorrOp N hN φ = ((1 - corrEigenval N n) / (N : ℝ)) • φ := by
    refine Subtype.ext (PiLp.ext fun j ↦ ?_)
    change (blockCorrOp N hN φ).1 j = ((1 - corrEigenval N n) / (N : ℝ)) • φfun j
    rw [blockCorrOp_apply_of_mem_zeroSumCoeffSubspace hN hφ_zero j]
    change (1 / (N : ℝ)) • (c j • orthoPoly N (by omega) n -
        corrOp N (by omega) (c j • orthoPoly N (by omega) n)) = _
    rw [map_smul, corrOp_orthoPoly (by omega) n, smul_smul]
    dsimp only [φfun]; module
  refine ⟨fun hzero ↦ hφ_ne (sumOp_injective hN (Subtype.ext ?_)), ?_, ?_⟩
  · rw [hTφ, hzero, map_zero, Submodule.coe_zero]
  · rw [← hTφ]
    exact inner_constOne_eq_zero_of_mem_additiveSubspace (by omega) (sumOp N (by omega) φ).2
  · rw [← hTφ, sumOp_comp_blockCorrOp N hN φ, hMφ, map_smul, Submodule.coe_smul]

/-- Complete classification of the eigenvalues of `P^{(0)}` on `EnergySpace N 1` for `3 ≤ N`. -/
theorem isEigenvalue_weightedProjOp_zero_iff {N : ℕ} (hN : 3 ≤ N) (lam : ℝ) :
    (∃ f : EnergySpace N 1, f ≠ 0 ∧ weightedProjOp 0 N (by omega) le_rfl f = lam • f) ↔
      lam = 0 ∨ lam = 1 ∨
        (∃ n : ℕ, 2 ≤ n ∧ lam = (1 + ((N : ℝ) - 1) * corrEigenval N n) / (N : ℝ)) ∨
        (∃ n : ℕ, 1 ≤ n ∧ lam = (1 - corrEigenval N n) / (N : ℝ)) := by
  constructor
  · rintro ⟨f, hf_ne, heig⟩
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨p, h, hf_eq, hp_mem, hh_orth, hh1⟩ := energySpace_decomp hN f
    set c : ℝ := ⟪f, constOne N 1⟫_ℝ
    have hPf : weightedProjOp 0 N (by omega) le_rfl f =
        c • constOne N 1 + weightedProjOp 0 N (by omega) le_rfl p := by
      conv_lhs => rw [hf_eq]
      rw [map_add, map_add, map_smul, weightedProjOp_zero_constOne N (by omega),
        weightedProjOp_zero_eq_zero_of_ortho (by omega) hh_orth hh1, add_zero]
    have hPp_mem := weightedProjOp_zero_mem_additiveSubspace (by omega) hp_mem
    by_cases hc : c ≠ 0
    · right; left
      have hinner := congrArg (fun x ↦ ⟪x, constOne N 1⟫_ℝ) (hPf.symm.trans heig)
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_constOne (by omega : 1 ≤ N) 1, one_pow, mul_one,
        inner_constOne_eq_zero_of_mem_additiveSubspace (by omega) hPp_mem, add_zero, c] at hinner
      exact (mul_right_cancel₀ hc (by linarith)).symm
    · push Not at hc
      by_cases hh : h ≠ 0
      · left
        have hinner := congrArg (fun x ↦ ⟪x, h⟫_ℝ) (hPf.symm.trans heig)
        have h1h : ⟪constOne N 1, h⟫_ℝ = 0 := by rw [real_inner_comm]; exact hh1
        have hPph : ⟪weightedProjOp 0 N (by omega) le_rfl p, h⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hh_orth _ hPp_mem
        have hfh : ⟪f, h⟫_ℝ = ‖h‖ ^ 2 := by
          conv_lhs => rw [hf_eq]
          rw [inner_add_left, inner_add_left, real_inner_smul_left, h1h, mul_zero,
            (Submodule.mem_orthogonal _ _).mp hh_orth _ hp_mem, add_zero, zero_add,
            real_inner_self_eq_norm_sq]
        simp only [inner_add_left, real_inner_smul_left, h1h, mul_zero, hPph, add_zero, hfh]
          at hinner
        exact (mul_eq_zero.mp hinner.symm).resolve_right
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr hh))
      · push Not at hh
        have hfp : f = p := by rw [hf_eq, hc, zero_smul, zero_add, hh, add_zero]
        let φ : canonicalCoeffSpace N (by omega) := (sumOpEquiv N hN).symm ⟨p, hp_mem⟩
        obtain ⟨hφ0, hφ1⟩ := (isCanonicalCoeff_iff N (by omega) _).mp
          ((mem_canonicalCoeffSpace_iff (by omega)).mp φ.2)
        have hTφ : (sumOp N (by omega) φ : EnergySpace N 1) = p := by
          simpa only [sumOpEquiv_apply] using
            congrArg Subtype.val ((sumOpEquiv N hN).apply_symm_apply ⟨p, hp_mem⟩)
        have hMφ_eig : blockCorrOp N hN φ = lam • φ :=
          sumOp_injective hN (Subtype.ext (by
            rw [← sumOp_comp_blockCorrOp N hN φ, hTφ, ← hfp, heig, hfp, map_smul,
              Submodule.coe_smul, hTφ]))
        have hφ_ne : φ ≠ 0 := fun h0 ↦
          (hfp ▸ hf_ne) (by rw [← hTφ, h0, map_zero, Submodule.coe_zero])
        let ψbar : MarginalSpace N := (1 / (N : ℝ)) • ∑ k : Fin N, φ.1 k
        by_cases hbar : ψbar ≠ 0
        · right; right; left
          have hbar_eig : (1 / (N : ℝ)) • (ψbar + ((N : ℝ) - 1) • corrOp N (by omega) ψbar) =
              lam • ψbar := by
            have hsum_eq : ∑ j : Fin N, (blockCorrOp N hN φ).1 j = ∑ j : Fin N, (lam • φ).1 j :=
              Finset.sum_congr rfl fun _ _ ↦ by rw [hMφ_eig]
            have hlhs : ∑ j : Fin N, (blockCorrOp N hN φ).1 j =
                ψbar + ((N : ℝ) - 1) • corrOp N (by omega) ψbar := by
              calc ∑ j : Fin N, (blockCorrOp N hN φ).1 j
                  = ∑ j : Fin N, (1 / (N : ℝ)) • (φ.1 j - corrOp N (by omega) (φ.1 j) +
                      corrOp N (by omega) (∑ k : Fin N, φ.1 k)) :=
                    Finset.sum_congr rfl fun j _ ↦ blockCorrOp_apply_sum N hN φ j
                _ = (1 / (N : ℝ)) • ((∑ j : Fin N, φ.1 j) +
                      ((N : ℝ) - 1) • corrOp N (by omega) (∑ k : Fin N, φ.1 k)) := by
                    rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                      map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                      ← Nat.cast_smul_eq_nsmul ℝ N, sub_smul, one_smul]; congr 1; abel
                _ = ψbar + ((N : ℝ) - 1) • corrOp N (by omega) ψbar := by
                    simp only [ψbar, smul_add, map_smul, smul_comm (1 / (N : ℝ)) ((N : ℝ) - 1)]
            have hrhs : ∑ j : Fin N, (lam • φ).1 j = (N : ℝ) • (lam • ψbar) := by
              change ∑ j : Fin N, lam • φ.1 j = _
              rw [← Finset.smul_sum]; simp only [ψbar, smul_smul]; congr 1; field_simp [hN0]
            rw [hlhs, hrhs] at hsum_eq
            have hsc := congrArg ((1 / (N : ℝ)) • ·) hsum_eq
            simpa only [smul_smul, ← mul_assoc, one_div_mul_cancel hN0, one_mul] using hsc
          obtain ⟨n, hn_ne⟩ := exists_inner_orthoPoly_ne_zero (by omega) hbar
          have hn2 : 2 ≤ n := by
            by_contra hlt
            rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
            · apply hn_ne; rw [real_inner_comm, orthoPoly_zero (by omega)]
              simp only [ψbar, real_inner_smul_left, sum_inner,
                Finset.sum_eq_zero fun k _ ↦ hφ0 k, mul_zero]
            · apply hn_ne; rw [real_inner_comm]
              simp only [ψbar, real_inner_smul_left, sum_inner, hφ1, mul_zero]
          refine ⟨n, hn2, ?_⟩
          have hpair := congrArg (fun x ↦ ⟪orthoPoly N (by omega) n, x⟫_ℝ) hbar_eig
          simp only [real_inner_smul_right, inner_add_right,
            inner_orthoPoly_corrOp (by omega) n ψbar] at hpair
          have hmul : ((1 + ((N : ℝ) - 1) * corrEigenval N n) / (N : ℝ)) *
              ⟪orthoPoly N (by omega) n, ψbar⟫_ℝ = lam * ⟪orthoPoly N (by omega) n, ψbar⟫_ℝ := by
            linear_combination hpair
          exact (mul_right_cancel₀ hn_ne hmul).symm
        · push Not at hbar
          right; right; right
          have hsum0 : ∑ k : Fin N, φ.1 k = 0 := by
            simpa only [ψbar, smul_smul, mul_one_div_cancel hN0, one_smul, smul_zero] using
              congrArg ((N : ℝ) • ·) hbar
          have hex_j : ∃ j : Fin N, φ.1 j ≠ 0 := by
            by_contra hall; push Not at hall
            exact hφ_ne (Subtype.ext (PiLp.ext fun j ↦ hall j))
          obtain ⟨j, hj_ne⟩ := hex_j
          have hj_eig : (1 / (N : ℝ)) • (φ.1 j - corrOp N (by omega) (φ.1 j)) = lam • φ.1 j := by
            have h1 : (blockCorrOp N hN φ).1 j = lam • φ.1 j :=
              congrFun (congrArg WithLp.ofLp (congrArg Subtype.val hMφ_eig)) j
            rwa [blockCorrOp_apply_sum, hsum0, map_zero, add_zero] at h1
          obtain ⟨n, hn_ne⟩ := exists_inner_orthoPoly_ne_zero (by omega) hj_ne
          have hn1 : 1 ≤ n := by
            by_contra hlt; obtain rfl : n = 0 := by omega
            apply hn_ne; rw [real_inner_comm, orthoPoly_zero (by omega)]; exact hφ0 j
          refine ⟨n, hn1, ?_⟩
          have hpair := congrArg (fun x ↦ ⟪orthoPoly N (by omega) n, x⟫_ℝ) hj_eig
          simp only [real_inner_smul_right, inner_sub_right,
            inner_orthoPoly_corrOp (by omega) n (φ.1 j)] at hpair
          have hmul : ((1 - corrEigenval N n) / (N : ℝ)) * ⟪orthoPoly N (by omega) n, φ.1 j⟫_ℝ =
              lam * ⟪orthoPoly N (by omega) n, φ.1 j⟫_ℝ := by
            linear_combination hpair
          exact (mul_right_cancel₀ hn_ne hmul).symm
  · rintro (rfl | rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact exists_eigenvec_zero_weightedProjOp_zero hN
    · refine ⟨constOne N 1, fun h0 ↦ ?_, ?_⟩
      · have h1 := norm_constOne (by omega : 1 ≤ N) 1; rw [h0, norm_zero] at h1; norm_num at h1
      · rw [weightedProjOp_zero_constOne N (by omega), one_smul]
    · obtain ⟨hne, _, heig⟩ := weightedProjOp_zero_symMode hN hn; exact ⟨_, hne, heig⟩
    · obtain ⟨hne, _, heig⟩ := weightedProjOp_zero_antiMode hN hn; exact ⟨_, hne, heig⟩

end Eigenvalues

/-! ### Exact spectrum of `P^{(0)}` and Erratum #2 -/

section FullSpectrum

private def diagMarginalOp {N : ℕ} (hN : 2 ≤ N) (d : ℕ → ℝ) (hd : ∃ C : ℝ, ∀ n, |d n| ≤ C)
    (φ : MarginalSpace N) : MarginalSpace N :=
  let b := orthoPolyBasis N hN
  let x := b.repr φ
  have hmem : Memℓp (fun n : ℕ ↦ d n * x n) 2 := by
    obtain ⟨C, hC⟩ := hd
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hx : Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal :=
      (memℓp_gen_iff (by norm_num)).mp x.2
    refine memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (hx.mul_left (C ^ 2)))
    rw [h2, Real.rpow_two, Real.rpow_two, Real.norm_eq_abs, abs_mul, mul_pow, Real.norm_eq_abs]
    have hsq : |d n| ^ 2 ≤ C ^ 2 := by
      have h0 : 0 ≤ C := (abs_nonneg (d 0)).trans (hC 0)
      nlinarith [hC n, abs_nonneg (d n)]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  b.repr.symm ⟨fun n ↦ d n * x n, hmem⟩

private theorem inner_orthoPoly_diagMarginalOp {N : ℕ} (hN : 2 ≤ N) (d : ℕ → ℝ)
    (hd : ∃ C : ℝ, ∀ n, |d n| ≤ C) (φ : MarginalSpace N) (n : ℕ) :
    ⟪orthoPoly N hN n, diagMarginalOp hN d hd φ⟫_ℝ = d n * ⟪orthoPoly N hN n, φ⟫_ℝ := by
  let b := orthoPolyBasis N hN
  have h1 : ⟪b n, diagMarginalOp hN d hd φ⟫_ℝ = b.repr (diagMarginalOp hN d hd φ) n :=
    (b.repr_apply_apply _ n).symm
  have h2 : b.repr (diagMarginalOp hN d hd φ) n = d n * b.repr φ n := by
    simp [diagMarginalOp, b]
  simpa only [b, orthoPolyBasis_apply, HilbertBasis.repr_apply_apply] using h1.trans h2

private theorem diagMarginalOp_sum {N : ℕ} {ι : Type*} (hN : 2 ≤ N) (d : ℕ → ℝ)
    (hd : ∃ C : ℝ, ∀ n, |d n| ≤ C) (s : Finset ι) (f : ι → MarginalSpace N) :
    diagMarginalOp hN d hd (∑ i ∈ s, f i) = ∑ i ∈ s, diagMarginalOp hN d hd (f i) :=
  ext_inner_orthoPoly hN fun n ↦ by
    simp only [inner_orthoPoly_diagMarginalOp, inner_sum, Finset.mul_sum]

private theorem exists_bound_inv_of_tendsto_ne_zero {a : ℕ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (htend : Filter.Tendsto a Filter.atTop (nhds L)) (m : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, |if m ≤ n then (a n)⁻¹ else 0| ≤ C := by
  have hLpos : 0 < |L| := abs_pos.mpr hL
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) (|L| / 2) (half_pos hLpos)
  refine ⟨max (2 / |L|) (∑ k ∈ Finset.range M, |if m ≤ k then (a k)⁻¹ else 0|), fun n ↦ ?_⟩
  by_cases hnM : n < M
  · exact (Finset.single_le_sum (f := fun k ↦ |if m ≤ k then (a k)⁻¹ else 0|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hnM)).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    by_cases hmn : m ≤ n
    · simp only [hmn, ↓reduceIte, abs_inv]
      have hdist : |a n - L| < |L| / 2 := by
        simpa [Real.dist_eq] using hM n (Nat.le_of_not_lt hnM)
      have habs : |L| / 2 ≤ |a n| := by
        have htri := abs_sub_abs_le_abs_sub L (a n); rw [abs_sub_comm] at htri; linarith
      simpa [inv_div] using inv_anti₀ (half_pos hLpos) habs
    · simp only [hmn, ↓reduceIte, abs_zero]; positivity

/-- Exact spectrum of `P^{(0)}` on `EnergySpace N 1` for all `3 ≤ N`. -/
theorem spectrum_weightedProjOp_zero_eq {N : ℕ} (hN : 3 ≤ N) :
    spectrum ℝ (weightedProjOp 0 N (by omega) le_rfl) =
      {0, 1, 1 / (N : ℝ)} ∪
        { (1 + ((N : ℝ) - 1) * corrEigenval N n) / (N : ℝ) | (n : ℕ) (_ : 2 ≤ n) } ∪
        { (1 - corrEigenval N n) / (N : ℝ) | (n : ℕ) (_ : 1 ≤ n) } := by
  let P : EnergySpace N 1 →L[ℝ] EnergySpace N 1 := weightedProjOp 0 N (by omega) le_rfl
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have heig_mem : ∀ lam : ℝ,
      (∃ f : EnergySpace N 1, f ≠ 0 ∧ P f = lam • f) → lam ∈ spectrum ℝ P := by
    rintro lam ⟨f, hf_ne, heig⟩ hres
    have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp (spectrum.mem_resolventSet_iff.mp hres)
    have hker : (algebraMap ℝ (EnergySpace N 1 →L[ℝ] EnergySpace N 1) lam - P) f = 0 := by
      simp [Algebra.algebraMap_eq_smul_one, heig]
    exact hf_ne (hbij.1 (hker.trans (map_zero _).symm))
  ext lam
  constructor
  · intro hmem
    by_contra hnot
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      not_or, not_exists] at hnot
    obtain ⟨⟨⟨hlam0, hlam1, hlamN⟩, hsym_ne⟩, hanti_ne⟩ := hnot
    let T : EnergySpace N 1 →L[ℝ] EnergySpace N 1 :=
      algebraMap ℝ (EnergySpace N 1 →L[ℝ] EnergySpace N 1) lam - P
    have hT_apply : ∀ f : EnergySpace N 1, T f = lam • f - P f := fun f ↦ by
      simp [T, Algebra.algebraMap_eq_smul_one]
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro f hf; by_contra hf_ne
      have heig : P f = lam • f := (sub_eq_zero.mp (by simpa [hT_apply] using hf)).symm
      rcases (isEigenvalue_weightedProjOp_zero_iff hN lam).mp ⟨f, hf_ne, heig⟩ with
        rfl | rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
      · exact hlam0 rfl
      · exact hlam1 rfl
      · exact hsym_ne n hn rfl
      · exact hanti_ne n hn rfl
    have hT_surj : Function.Surjective T := by
      let a_sym : ℕ → ℝ := fun n ↦ lam - (1 + ((N : ℝ) - 1) * corrEigenval N n) / (N : ℝ)
      let a_anti : ℕ → ℝ := fun n ↦ lam - (1 - corrEigenval N n) / (N : ℝ)
      have hL_ne : lam - 1 / (N : ℝ) ≠ 0 := sub_ne_zero.mpr hlamN
      have htend_sym : Filter.Tendsto a_sym Filter.atTop (nhds (lam - 1 / (N : ℝ))) := by
        have h1 : Filter.Tendsto (fun n ↦ lam - (1 + ((N : ℝ) - 1) * corrEigenval N n) / (N : ℝ))
            Filter.atTop (nhds (lam - (1 + ((N : ℝ) - 1) * 0) / (N : ℝ))) :=
          tendsto_const_nhds.sub
            ((tendsto_const_nhds.add
              (tendsto_const_nhds.mul (tendsto_corrEigenval_zero hN))).div_const (N : ℝ))
        simpa [a_sym] using h1
      have htend_anti : Filter.Tendsto a_anti Filter.atTop (nhds (lam - 1 / (N : ℝ))) := by
        have h1 : Filter.Tendsto (fun n ↦ lam - (1 - corrEigenval N n) / (N : ℝ))
            Filter.atTop (nhds (lam - (1 - 0) / (N : ℝ))) :=
          tendsto_const_nhds.sub
            ((tendsto_const_nhds.sub (tendsto_corrEigenval_zero hN)).div_const (N : ℝ))
        simpa [a_anti] using h1
      have hd_sym := exists_bound_inv_of_tendsto_ne_zero hL_ne htend_sym 2
      have hd_anti := exists_bound_inv_of_tendsto_ne_zero hL_ne htend_anti 1
      let d_sym : ℕ → ℝ := fun n ↦ if 2 ≤ n then (a_sym n)⁻¹ else 0
      let d_anti : ℕ → ℝ := fun n ↦ if 1 ≤ n then (a_anti n)⁻¹ else 0
      let R_sym := diagMarginalOp (by omega : 2 ≤ N) d_sym hd_sym
      let R_anti := diagMarginalOp (by omega : 2 ≤ N) d_anti hd_anti
      intro g
      obtain ⟨p, h, hg_eq, hp_mem, hh_orth, hh1⟩ := energySpace_decomp hN g
      set c : ℝ := ⟪g, constOne N 1⟫_ℝ
      let φ : canonicalCoeffSpace N (by omega) := (sumOpEquiv N hN).symm ⟨p, hp_mem⟩
      have hTφ : (sumOp N (by omega) φ : EnergySpace N 1) = p := by
        simpa only [sumOpEquiv_apply] using
          congrArg Subtype.val ((sumOpEquiv N hN).apply_symm_apply ⟨p, hp_mem⟩)
      obtain ⟨φ_sym, φ_zero, hsym_mem, hzero_mem, hφ_split, _⟩ :=
        exists_sym_add_zeroSum (by omega : 2 ≤ N) φ
      obtain ⟨hφsym0, hφsym1⟩ := (isCanonicalCoeff_iff N (by omega) _).mp
        ((mem_canonicalCoeffSpace_iff (by omega)).mp φ_sym.2)
      obtain ⟨hφzero0, _⟩ := (isCanonicalCoeff_iff N (by omega) _).mp
        ((mem_canonicalCoeffSpace_iff (by omega)).mp φ_zero.2)
      let ψbar : MarginalSpace N := φ_sym.1 ⟨0, by omega⟩
      have hφ_sym_eq : ∀ j : Fin N, φ_sym.1 j = ψbar := fun j ↦ hsym_mem j ⟨0, by omega⟩
      have hψbar0 : ⟪orthoPoly N (by omega) 0, ψbar⟫_ℝ = 0 := by
        rw [real_inner_comm, orthoPoly_zero (by omega)]; exact hφsym0 ⟨0, by omega⟩
      have hψbar1 : ⟪orthoPoly N (by omega) 1, ψbar⟫_ℝ = 0 := by
        have hconst : ∑ j : Fin N, ⟪φ_sym.1 j, orthoPoly N (by omega) 1⟫_ℝ =
            (N : ℝ) * ⟪ψbar, orthoPoly N (by omega) 1⟫_ℝ := by
          simp only [hφ_sym_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hconst, mul_eq_zero] at hφsym1
        rw [real_inner_comm]; exact hφsym1.resolve_left hN0
      have hRsym_0 : ⟪R_sym ψbar, marginalConstOne N⟫_ℝ = 0 := by
        rw [real_inner_comm, ← orthoPoly_zero (by omega), inner_orthoPoly_diagMarginalOp]
        simp [d_sym]
      have hRsym_1 : ⟪R_sym ψbar, orthoPoly N (by omega) 1⟫_ℝ = 0 := by
        rw [real_inner_comm, inner_orthoPoly_diagMarginalOp]; simp [d_sym]
      let u_sym : canonicalCoeffSpace N (by omega) :=
        ⟨WithLp.toLp 2 (fun _ : Fin N ↦ R_sym ψbar),
          (mem_canonicalCoeffSpace_iff (by omega)).mpr
            ((isCanonicalCoeff_iff N (by omega) _).mpr ⟨fun _ ↦ hRsym_0, by simp [hRsym_1]⟩)⟩
      have hRanti_0 : ∀ j : Fin N, ⟪R_anti (φ_zero.1 j), marginalConstOne N⟫_ℝ = 0 := fun j ↦ by
        rw [real_inner_comm, ← orthoPoly_zero (by omega), inner_orthoPoly_diagMarginalOp]
        simp [d_anti]
      have hRanti_sum : ∑ j : Fin N, R_anti (φ_zero.1 j) = 0 := by
        rw [← diagMarginalOp_sum, hzero_mem]
        exact ext_inner_orthoPoly (by omega) fun n ↦ by
          rw [inner_orthoPoly_diagMarginalOp, inner_zero_right, mul_zero]
      let u_zero : canonicalCoeffSpace N (by omega) :=
        ⟨WithLp.toLp 2 (fun j : Fin N ↦ R_anti (φ_zero.1 j)),
          (mem_canonicalCoeffSpace_iff (by omega)).mpr
            ((isCanonicalCoeff_iff N (by omega) _).mpr
              ⟨hRanti_0, by rw [← sum_inner, hRanti_sum, inner_zero_left]⟩)⟩
      have hu_zero_mem : u_zero ∈ zeroSumCoeffSubspace N _ := by
        simpa [mem_zeroSumCoeffSubspace_iff, u_zero] using hRanti_sum
      have hM_sym : lam • u_sym - blockCorrOp N hN u_sym = φ_sym := by
        refine Subtype.ext (PiLp.ext fun j ↦ ?_)
        change lam • R_sym ψbar - (blockCorrOp N hN u_sym).1 j = φ_sym.1 j
        rw [blockCorrOp_apply_of_mem_symCoeffSubspace hN (fun _ _ ↦ rfl) j, hφ_sym_eq j]
        refine ext_inner_orthoPoly (by omega) fun n ↦ ?_
        change ⟪orthoPoly N (by omega) n, lam • R_sym ψbar -
            (1 / (N : ℝ)) • (R_sym ψbar + ((N : ℝ) - 1) • corrOp N (by omega) (R_sym ψbar))⟫_ℝ = _
        simp only [inner_sub_right, real_inner_smul_right, inner_add_right,
          inner_orthoPoly_corrOp (by omega) n (R_sym ψbar), R_sym, inner_orthoPoly_diagMarginalOp]
        by_cases hn2 : 2 ≤ n
        · have ha_ne : a_sym n ≠ 0 := fun h0 ↦ hsym_ne n hn2 (sub_eq_zero.mp h0).symm
          have hcoef : lam * d_sym n -
              1 / (N : ℝ) * (d_sym n + ((N : ℝ) - 1) * (corrEigenval N n * d_sym n)) = 1 := by
            simp only [d_sym, hn2, ↓reduceIte]
            calc lam * (a_sym n)⁻¹ - 1 / (N : ℝ) *
                    ((a_sym n)⁻¹ + ((N : ℝ) - 1) * (corrEigenval N n * (a_sym n)⁻¹))
                = a_sym n * (a_sym n)⁻¹ := by dsimp only [a_sym]; ring
              _ = 1 := mul_inv_cancel₀ ha_ne
          calc _ = (lam * d_sym n - 1 / (N : ℝ) *
                  (d_sym n + ((N : ℝ) - 1) * (corrEigenval N n * d_sym n))) *
                  ⟪orthoPoly N (by omega) n, ψbar⟫_ℝ := by ring
            _ = ⟪orthoPoly N (by omega) n, ψbar⟫_ℝ := by rw [hcoef, one_mul]
        · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
          · rw [hψbar0]; simp [d_sym]
          · simp [d_sym, hψbar1]
      have hM_zero : lam • u_zero - blockCorrOp N hN u_zero = φ_zero := by
        refine Subtype.ext (PiLp.ext fun j ↦ ?_)
        change lam • R_anti (φ_zero.1 j) - (blockCorrOp N hN u_zero).1 j = φ_zero.1 j
        rw [blockCorrOp_apply_of_mem_zeroSumCoeffSubspace hN hu_zero_mem j]
        refine ext_inner_orthoPoly (by omega) fun n ↦ ?_
        change ⟪orthoPoly N (by omega) n, lam • R_anti (φ_zero.1 j) -
            (1 / (N : ℝ)) • (R_anti (φ_zero.1 j) -
              corrOp N (by omega) (R_anti (φ_zero.1 j)))⟫_ℝ = _
        simp only [inner_sub_right, real_inner_smul_right,
          inner_orthoPoly_corrOp (by omega) n (R_anti (φ_zero.1 j)), R_anti,
          inner_orthoPoly_diagMarginalOp]
        by_cases hn1 : 1 ≤ n
        · have ha_ne : a_anti n ≠ 0 := fun h0 ↦ hanti_ne n hn1 (sub_eq_zero.mp h0).symm
          have hcoef : lam * d_anti n -
              1 / (N : ℝ) * (d_anti n - corrEigenval N n * d_anti n) = 1 := by
            simp only [d_anti, hn1, ↓reduceIte]
            calc lam * (a_anti n)⁻¹ -
                    1 / (N : ℝ) * ((a_anti n)⁻¹ - corrEigenval N n * (a_anti n)⁻¹)
                = a_anti n * (a_anti n)⁻¹ := by dsimp only [a_anti]; ring
              _ = 1 := mul_inv_cancel₀ ha_ne
          calc _ = (lam * d_anti n - 1 / (N : ℝ) * (d_anti n - corrEigenval N n * d_anti n)) *
                  ⟪orthoPoly N (by omega) n, φ_zero.1 j⟫_ℝ := by ring
            _ = ⟪orthoPoly N (by omega) n, φ_zero.1 j⟫_ℝ := by rw [hcoef, one_mul]
        · obtain rfl : n = 0 := by omega
          have h0 : ⟪orthoPoly N (by omega) 0, φ_zero.1 j⟫_ℝ = 0 := by
            rw [real_inner_comm, orthoPoly_zero (by omega)]; exact hφzero0 j
          rw [h0]; simp [d_anti]
      let u : canonicalCoeffSpace N (by omega) := u_sym + u_zero
      have hTu : T (sumOp N (by omega) u : EnergySpace N 1) = p := by
        rw [hT_apply, sumOp_comp_blockCorrOp N hN u, ← Submodule.coe_smul, ← Submodule.coe_sub,
          ← map_smul, ← map_sub]
        rw [show lam • u - blockCorrOp N hN u = φ by
          dsimp only [u]; rw [smul_add, map_add, add_sub_add_comm, hM_sym, hM_zero, ← hφ_split],
          hTφ]
      refine ⟨((lam - 1)⁻¹ * c) • constOne N 1 + (sumOp N (by omega) u : EnergySpace N 1) +
        lam⁻¹ • h, ?_⟩
      have hTc : T (((lam - 1)⁻¹ * c) • constOne N 1) = c • constOne N 1 := by
        rw [hT_apply, map_smul, weightedProjOp_zero_constOne N (by omega), smul_smul, ← sub_smul]
        congr 1; field_simp [sub_ne_zero.mpr hlam1]
      have hTh : T (lam⁻¹ • h) = h := by
        rw [hT_apply, map_smul, weightedProjOp_zero_eq_zero_of_ortho (by omega) hh_orth hh1,
          smul_zero, sub_zero, smul_smul, mul_inv_cancel₀ hlam0, one_smul]
      rw [map_add, map_add, hTc, hTu, hTh, ← hg_eq]
    exact hmem (ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hT_inj, hT_surj⟩)
  · intro hmem
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hmem
    rcases hmem with ((rfl | rfl | rfl) | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩
    · exact heig_mem 0 ((isEigenvalue_weightedProjOp_zero_iff hN 0).mpr (Or.inl rfl))
    · exact heig_mem 1 ((isEigenvalue_weightedProjOp_zero_iff hN 1).mpr (Or.inr (Or.inl rfl)))
    · intro hres
      obtain ⟨R, hR⟩ := (spectrum.mem_resolventSet_iff.mp hres).exists_left_inv
      have hbound : ∀ v : EnergySpace N 1, ‖v‖ ≤ ‖R‖ * ‖(1 / (N : ℝ)) • v - P v‖ := fun v ↦ by
        have hRv : R ((1 / (N : ℝ)) • v - P v) = v := by
          have h1 := DFunLike.congr_fun (congrArg ContinuousLinearMap.toLinearMap hR) v
          simpa [ContinuousLinearMap.toLinearMap_mul, Algebra.algebraMap_eq_smul_one] using h1
        calc ‖v‖ = ‖R ((1 / (N : ℝ)) • v - P v)‖ := by rw [hRv]
          _ ≤ ‖R‖ * ‖(1 / (N : ℝ)) • v - P v‖ := R.le_opNorm _
      have hle_seq : ∀ n : ℕ, 1 ≤ ‖R‖ * (|corrEigenval N (n + 1)| / (N : ℝ)) := fun n ↦ by
        obtain ⟨hf_ne, _, heig⟩ := weightedProjOp_zero_antiMode hN (by omega : 1 ≤ n + 1)
        set f : EnergySpace N 1 :=
          coordEmbed N (by omega) ⟨0, by omega⟩ (orthoPoly N (by omega) (n + 1)) -
            coordEmbed N (by omega) ⟨1, by omega⟩ (orthoPoly N (by omega) (n + 1))
        have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
        let u : EnergySpace N 1 := ‖f‖⁻¹ • f
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
        have hdiff : (1 / (N : ℝ)) • u - P u = (corrEigenval N (n + 1) / (N : ℝ)) • u := by
          have hu_eig : P u = ((1 - corrEigenval N (n + 1)) / (N : ℝ)) • u := by
            dsimp only [u]; rw [map_smul, heig, smul_comm]
          rw [hu_eig, ← sub_smul]; congr 1; ring
        have hb := hbound u
        rw [hu_norm, hdiff, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_div,
          abs_of_pos hNpos] at hb
        exact hb
      have htend0 : Filter.Tendsto (fun n : ℕ ↦ ‖R‖ * (|corrEigenval N (n + 1)| / (N : ℝ)))
          Filter.atTop (nhds 0) := by
        have h1 := ((tendsto_zero_iff_abs_tendsto_zero _).mp (tendsto_corrEigenval_zero hN)).comp
          (Filter.tendsto_add_atTop_nat 1)
        simpa using (h1.div_const (N : ℝ)).const_mul ‖R‖
      have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend0 (Filter.Eventually.of_forall hle_seq)
      norm_num at h10
    · exact heig_mem _
        ((isEigenvalue_weightedProjOp_zero_iff hN _).mpr (Or.inr (Or.inr (Or.inl ⟨n, hn, rfl⟩))))
    · exact heig_mem _
        ((isEigenvalue_weightedProjOp_zero_iff hN _).mpr (Or.inr (Or.inr (Or.inr ⟨n, hn, rfl⟩))))

/-- Erratum #2 (counterexample to "the spectrum of `P^{(0)}` consists entirely of eigenvalues" in
Lemma `\label{MUNLEM}`): for every `3 ≤ N`, `1 / N` lies in `spectrum ℝ P^{(0)}` as an
accumulation point of eigenvalues, yet `1 / N` is not an eigenvalue of `P^{(0)}`. -/
theorem one_div_mem_spectrum_not_eigenvalue {N : ℕ} (hN : 3 ≤ N) :
    1 / (N : ℝ) ∈ spectrum ℝ (weightedProjOp 0 N (by omega) le_rfl) ∧
      ∀ f : EnergySpace N 1,
        weightedProjOp 0 N (by omega) le_rfl f = (1 / (N : ℝ)) • f → f = 0 := by
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨?_, fun f heig ↦ ?_⟩
  · rw [spectrum_weightedProjOp_zero_eq hN]
    exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
  · by_contra hf_ne
    rcases (isEigenvalue_weightedProjOp_zero_iff hN (1 / (N : ℝ))).mp ⟨f, hf_ne, heig⟩ with
      h0 | h1 | ⟨n, _, hsym⟩ | ⟨n, _, hanti⟩
    · exact one_div_ne_zero hN0 h0
    · have : (1 : ℝ) = N := by field_simp [hN0] at h1; linarith
      linarith
    · have hmul : (1 : ℝ) = 1 + ((N : ℝ) - 1) * corrEigenval N n := by
        have h1' := congrArg (· * (N : ℝ)) hsym
        rwa [one_div_mul_cancel hN0, div_mul_cancel₀ _ hN0] at h1'
      exact corrEigenval_ne_zero n ((mul_eq_zero.mp (by linarith)).resolve_left hN1)
    · have hmul : (1 : ℝ) = 1 - corrEigenval N n := by
        have h1' := congrArg (· * (N : ℝ)) hanti
        rwa [one_div_mul_cancel hN0, div_mul_cancel₀ _ hN0] at h1'
      exact corrEigenval_ne_zero n (by linarith)

end FullSpectrum

/-! ### Second largest eigenvalue and quadratic spectral bound (Lemma `\label{MUNLEM}`) -/

section SpectralGapBound

/-- Lemma `\label{MUNLEM}` (`\label{mu0val}`): for `3 ≤ N`, `μ_N = 1 / N + 2 / N^2` is an
eigenvalue of `P^{(0)}` strictly less than `1`, and every `λ ∈ spectrum ℝ P^{(0)} \ {1}`
satisfies `λ ≤ μ_N`. -/
theorem second_largest_eigenvalue_weightedProjOp_zero {N : ℕ} (hN : 3 ≤ N) :
    (∃ f : EnergySpace N 1, f ≠ 0 ∧
      weightedProjOp 0 N (by omega) le_rfl f = muN N • f) ∧
    muN N < 1 ∧
    ∀ lam ∈ spectrum ℝ (weightedProjOp 0 N (by omega) le_rfl), lam ≠ 1 → lam ≤ muN N := by
  refine ⟨?_, muN_lt_one hN, ?_⟩
  · obtain ⟨hne, _, heig⟩ := weightedProjOp_zero_symMode hN (n := 2) le_rfl
    rw [muN_eq_symEigenval_two (by omega : 2 ≤ N)] at heig
    exact ⟨_, hne, heig⟩
  · intro lam hmem hne1
    rw [spectrum_weightedProjOp_zero_eq hN] at hmem
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hmem
    rcases hmem with ((rfl | rfl | rfl) | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩
    · exact (muN_pos (by omega)).le
    · exact absurd rfl hne1
    · rw [muN_def]; linarith [show (0 : ℝ) ≤ 2 / (N : ℝ) ^ 2 by positivity]
    · exact (symEigenval_bounds hN hn).2
    · exact (antiEigenval_bounds hN hn).2

private theorem inner_sum_coordEmbed_eq_zeroSum {N : ℕ} (hN : 2 ≤ N)
    (φ ψ : Fin N → MarginalSpace N) (hψ : ∑ k : Fin N, ψ k = 0) :
    ⟪∑ j : Fin N, coordEmbed N hN j (φ j), ∑ k : Fin N, coordEmbed N hN k (ψ k)⟫_ℝ =
      ∑ j : Fin N, ⟪φ j, ψ j - corrOp N hN (ψ j)⟫_ℝ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, ← Finset.add_sum_erase Finset.univ
      (fun k ↦ ⟪coordEmbed N hN j (φ j), coordEmbed N hN k (ψ k)⟫_ℝ) (Finset.mem_univ j),
    (coordEmbed N hN j).inner_map_map]
  have hoff : ∑ k ∈ Finset.univ.erase j,
      ⟪coordEmbed N hN j (φ j), coordEmbed N hN k (ψ k)⟫_ℝ =
      ⟪φ j, -corrOp N hN (ψ j)⟫_ℝ :=
    calc ∑ k ∈ Finset.univ.erase j, ⟪coordEmbed N hN j (φ j), coordEmbed N hN k (ψ k)⟫_ℝ
        = ∑ k ∈ Finset.univ.erase j, ⟪φ j, corrOp N hN (ψ k)⟫_ℝ :=
          Finset.sum_congr rfl fun k hk ↦
            inner_coordEmbed_ne hN (Finset.ne_of_mem_erase hk).symm (φ j) (ψ k)
      _ = ⟪φ j, ∑ k ∈ Finset.univ.erase j, corrOp N hN (ψ k)⟫_ℝ := (inner_sum _ _ _).symm
      _ = ⟪φ j, corrOp N hN (∑ k : Fin N, ψ k) - corrOp N hN (ψ j)⟫_ℝ := by
          rw [← filter_ne_eq_erase, sum_ne_corrOp_eq hN ψ j]
      _ = ⟪φ j, -corrOp N hN (ψ j)⟫_ℝ := by rw [hψ, map_zero, zero_sub]
  rw [hoff, ← inner_add_right, sub_eq_add_neg]

private theorem inner_sum_coordEmbed_const {N : ℕ} (hN : 2 ≤ N) (ψ₁ ψ₂ : MarginalSpace N) :
    ⟪∑ j : Fin N, coordEmbed N hN j ψ₁, ∑ k : Fin N, coordEmbed N hN k ψ₂⟫_ℝ =
      (N : ℝ) * ⟪ψ₁, ψ₂ + ((N : ℝ) - 1) • corrOp N hN ψ₂⟫_ℝ := by
  have hcard : ∀ j : Fin N, ((Finset.univ.erase j).card : ℝ) = (N : ℝ) - 1 := fun j ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [sum_inner]
  have hterm : ∀ j : Fin N,
      ⟪coordEmbed N hN j ψ₁, ∑ k : Fin N, coordEmbed N hN k ψ₂⟫_ℝ =
        ⟪ψ₁, ψ₂ + ((N : ℝ) - 1) • corrOp N hN ψ₂⟫_ℝ := fun j ↦ by
    rw [inner_sum, ← Finset.add_sum_erase Finset.univ
        (fun k ↦ ⟪coordEmbed N hN j ψ₁, coordEmbed N hN k ψ₂⟫_ℝ) (Finset.mem_univ j),
      (coordEmbed N hN j).inner_map_map]
    have hoff : ∑ k ∈ Finset.univ.erase j, ⟪coordEmbed N hN j ψ₁, coordEmbed N hN k ψ₂⟫_ℝ =
        ((N : ℝ) - 1) * ⟪ψ₁, corrOp N hN ψ₂⟫_ℝ :=
      calc ∑ k ∈ Finset.univ.erase j, ⟪coordEmbed N hN j ψ₁, coordEmbed N hN k ψ₂⟫_ℝ
          = ∑ _k ∈ Finset.univ.erase j, ⟪ψ₁, corrOp N hN ψ₂⟫_ℝ :=
            Finset.sum_congr rfl fun k hk ↦
              inner_coordEmbed_ne hN (Finset.ne_of_mem_erase hk).symm ψ₁ ψ₂
        _ = ((N : ℝ) - 1) * ⟪ψ₁, corrOp N hN ψ₂⟫_ℝ := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard j]
    rw [hoff, inner_add_right, real_inner_smul_right]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem parseval_eigenval_le {N : ℕ} (hN : 2 ≤ N) (a b : ℕ → ℝ) (M : ℝ)
    (ψ w1 w2 : MarginalSpace N)
    (hw1 : ∀ n, ⟪orthoPoly N hN n, w1⟫_ℝ = a n * ⟪orthoPoly N hN n, ψ⟫_ℝ)
    (hw2 : ∀ n, ⟪orthoPoly N hN n, w2⟫_ℝ = a n * b n * ⟪orthoPoly N hN n, ψ⟫_ℝ)
    (hle : ∀ n, ⟪orthoPoly N hN n, ψ⟫_ℝ ≠ 0 → 0 ≤ a n ∧ b n ≤ M) :
    ⟪ψ, w2⟫_ℝ ≤ M * ⟪ψ, w1⟫_ℝ := by
  let eb := orthoPolyBasis N hN
  rw [← eb.tsum_inner_mul_inner ψ w2, ← eb.tsum_inner_mul_inner ψ w1, ← tsum_mul_left]
  refine (eb.summable_inner_mul_inner ψ w2).tsum_le_tsum (fun n ↦ ?_)
    ((eb.summable_inner_mul_inner ψ w1).mul_left M)
  simp only [eb, orthoPolyBasis_apply, real_inner_comm (orthoPoly N hN n) ψ, hw1 n, hw2 n]
  by_cases hc : ⟪orthoPoly N hN n, ψ⟫_ℝ = 0
  · simp [hc]
  · obtain ⟨ha, hb⟩ := hle n hc
    have hsq : 0 ≤ ⟪orthoPoly N hN n, ψ⟫_ℝ * ⟪orthoPoly N hN n, ψ⟫_ℝ := mul_self_nonneg _
    nlinarith [mul_nonneg ha hsq]

private theorem inner_sumOp_sym_zeroSum {N : ℕ} (hN : 2 ≤ N)
    {α β : canonicalCoeffSpace N hN} (hα : α ∈ symCoeffSubspace N hN)
    (hβ : β ∈ zeroSumCoeffSubspace N hN) :
    ⟪(sumOp N hN α : EnergySpace N 1), (sumOp N hN β : EnergySpace N 1)⟫_ℝ = 0 := by
  have hβ0 : ∑ j : Fin N, β.1 j = 0 := (mem_zeroSumCoeffSubspace_iff hN).mp hβ
  rw [coe_sumOp_apply, coe_sumOp_apply,
    inner_sum_coordEmbed_eq_zeroSum hN (fun j ↦ α.1 j) (fun j ↦ β.1 j) hβ0]
  have hconst : ∀ j : Fin N, α.1 j = α.1 ⟨0, by omega⟩ := fun j ↦ hα j ⟨0, by omega⟩
  have hrew : ∑ j : Fin N, ⟪α.1 j, β.1 j - corrOp N hN (β.1 j)⟫_ℝ =
      ⟪α.1 ⟨0, by omega⟩, (∑ j : Fin N, β.1 j) - corrOp N hN (∑ j : Fin N, β.1 j)⟫_ℝ := by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hconst j], ← inner_sum, Finset.sum_sub_distrib,
      map_sum]
  rw [hrew, hβ0, map_zero, sub_self, inner_zero_right]

/-- Lemma `\label{MUNLEM}` (quadratic spectral bound on `{1}ᗮ`): for `3 ≤ N` and every
`f : EnergySpace N 1` orthogonal to `constOne N 1`,
`⟪f, P^{(0)} f⟫_ℝ ≤ (1 / N + 2 / N^2) * ‖f‖ ^ 2`. -/
theorem inner_weightedProjOp_zero_le {N : ℕ} (hN : 3 ≤ N) {f : EnergySpace N 1}
    (hf : ⟪f, constOne N 1⟫_ℝ = 0) :
    ⟪f, weightedProjOp 0 N (by omega) le_rfl f⟫_ℝ ≤ muN N * ‖f‖ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  let P := weightedProjOp 0 N (by omega) le_rfl
  obtain ⟨p, h, hf_eq, hp_mem, hh_orth, hh1⟩ := energySpace_decomp hN f
  have hf_ph : f = p + h := by rw [hf_eq, hf, zero_smul, zero_add]
  have hnorm_f : ‖f‖ ^ 2 = ‖p‖ ^ 2 + ‖h‖ ^ 2 := by
    rw [hf_ph, norm_add_sq_real, (Submodule.mem_orthogonal _ _).mp hh_orth p hp_mem]; ring
  have hinner_f : ⟪f, P f⟫_ℝ = ⟪p, P p⟫_ℝ := by
    rw [hf_ph, map_add, weightedProjOp_zero_eq_zero_of_ortho (by omega) hh_orth hh1, add_zero,
      inner_add_left, real_inner_comm (P p) h,
      (Submodule.mem_orthogonal _ _).mp hh_orth (P p)
        (weightedProjOp_zero_mem_additiveSubspace (by omega) hp_mem), add_zero]
  let φ : canonicalCoeffSpace N (by omega) := (sumOpEquiv N hN).symm ⟨p, hp_mem⟩
  have hTφ : (sumOp N (by omega) φ : EnergySpace N 1) = p := by
    simpa only [sumOpEquiv_apply] using
      congrArg Subtype.val ((sumOpEquiv N hN).apply_symm_apply ⟨p, hp_mem⟩)
  obtain ⟨φ_sym, φ_zero, hsym_mem, hzero_mem, hφ_split, _⟩ :=
    exists_sym_add_zeroSum (by omega : 2 ≤ N) φ
  obtain ⟨hφsym0, hφsym1⟩ := (isCanonicalCoeff_iff N (by omega) _).mp
    ((mem_canonicalCoeffSpace_iff (by omega)).mp φ_sym.2)
  obtain ⟨hφzero0, _⟩ := (isCanonicalCoeff_iff N (by omega) _).mp
    ((mem_canonicalCoeffSpace_iff (by omega)).mp φ_zero.2)
  let u : EnergySpace N 1 := (sumOp N (by omega) φ_sym : EnergySpace N 1)
  let v : EnergySpace N 1 := (sumOp N (by omega) φ_zero : EnergySpace N 1)
  have hp_uv : p = u + v := by rw [← hTφ, hφ_split, map_add, Submodule.coe_add]
  have hPv_mem := blockCorrOp_mem_zeroSumCoeffSubspace hN hzero_mem
  have hnorm_p : ‖p‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [hp_uv, norm_add_sq_real, inner_sumOp_sym_zeroSum (by omega) hsym_mem hzero_mem]; ring
  have hinner_p : ⟪p, P p⟫_ℝ = ⟪u, P u⟫_ℝ + ⟪v, P v⟫_ℝ := by
    have hu_Pv : ⟪u, P v⟫_ℝ = 0 := by
      dsimp only [u, v, P]; rw [sumOp_comp_blockCorrOp N hN φ_zero]
      exact inner_sumOp_sym_zeroSum (by omega) hsym_mem hPv_mem
    have hv_Pu : ⟪v, P u⟫_ℝ = 0 := by
      dsimp only [u, v, P]; rw [sumOp_comp_blockCorrOp N hN φ_sym, real_inner_comm]
      exact inner_sumOp_sym_zeroSum (by omega)
        (blockCorrOp_mem_symCoeffSubspace hN hsym_mem) hzero_mem
    rw [hp_uv, map_add, inner_add_left, inner_add_right, inner_add_right, hu_Pv, hv_Pu, add_zero,
      zero_add]
  have hu_bound : ⟪u, P u⟫_ℝ ≤ muN N * ‖u‖ ^ 2 := by
    let ψ : MarginalSpace N := φ_sym.1 ⟨0, by omega⟩
    let ψ' : MarginalSpace N := (1 / (N : ℝ)) • (ψ + ((N : ℝ) - 1) • corrOp N (by omega) ψ)
    have hφ_eq : ∀ j : Fin N, φ_sym.1 j = ψ := fun j ↦ hsym_mem j ⟨0, by omega⟩
    have hu_eq : u = ∑ j : Fin N, coordEmbed N (by omega) j ψ := by
      dsimp only [u]; rw [coe_sumOp_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hφ_eq j]
    have hPu_eq : P u = ∑ j : Fin N, coordEmbed N (by omega) j ψ' := by
      dsimp only [u, P]; rw [sumOp_comp_blockCorrOp N hN φ_sym, coe_sumOp_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [blockCorrOp_apply_of_mem_symCoeffSubspace hN hsym_mem j, hφ_eq j]
    have hψ0 : ⟪orthoPoly N (by omega) 0, ψ⟫_ℝ = 0 := by
      rw [real_inner_comm, orthoPoly_zero (by omega)]; exact hφsym0 ⟨0, by omega⟩
    have hψ1 : ⟪orthoPoly N (by omega) 1, ψ⟫_ℝ = 0 := by
      have hconst : ∑ j : Fin N, ⟪φ_sym.1 j, orthoPoly N (by omega) 1⟫_ℝ =
          (N : ℝ) * ⟪ψ, orthoPoly N (by omega) 1⟫_ℝ := by
        simp only [hφ_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hconst, mul_eq_zero] at hφsym1
      rw [real_inner_comm]; exact hφsym1.resolve_left hN0
    have hle_inner := parseval_eigenval_le (by omega : 2 ≤ N)
      (fun n ↦ 1 + ((N : ℝ) - 1) * corrEigenval N n)
      (fun n ↦ (1 + ((N : ℝ) - 1) * corrEigenval N n) / (N : ℝ)) (muN N) ψ
      (ψ + ((N : ℝ) - 1) • corrOp N (by omega) ψ)
      (ψ' + ((N : ℝ) - 1) • corrOp N (by omega) ψ')
      (fun n ↦ by
        simp only [inner_add_right, real_inner_smul_right, inner_orthoPoly_corrOp (by omega) n ψ]
        ring)
      (fun n ↦ by
        simp only [inner_add_right, real_inner_smul_right, inner_orthoPoly_corrOp (by omega) n ψ',
          ψ', inner_orthoPoly_corrOp (by omega) n ψ]; ring)
      (fun n hn ↦ by
        rcases n with _ | _ | k
        · exact absurd hψ0 hn
        · exact absurd hψ1 hn
        · exact ⟨(symEigenval_bounds hN (by omega : 2 ≤ k + 2)).1.le,
            (symEigenval_bounds hN (by omega : 2 ≤ k + 2)).2⟩)
    rw [hPu_eq, hu_eq, ← real_inner_self_eq_norm_sq, inner_sum_coordEmbed_const (by omega) ψ ψ',
      inner_sum_coordEmbed_const (by omega) ψ ψ]
    nlinarith
  have hv_bound : ⟪v, P v⟫_ℝ ≤ muN N * ‖v‖ ^ 2 := by
    have hnorm_v : ‖v‖ ^ 2 =
        ∑ j : Fin N, ⟪φ_zero.1 j, φ_zero.1 j - corrOp N (by omega) (φ_zero.1 j)⟫_ℝ := by
      dsimp only [v]; rw [← real_inner_self_eq_norm_sq, coe_sumOp_apply]
      exact inner_sum_coordEmbed_eq_zeroSum (by omega) (fun j ↦ φ_zero.1 j) (fun j ↦ φ_zero.1 j)
        hzero_mem
    have hinner_v : ⟪v, P v⟫_ℝ =
        ∑ j : Fin N, ⟪φ_zero.1 j, (blockCorrOp N hN φ_zero).1 j -
          corrOp N (by omega) ((blockCorrOp N hN φ_zero).1 j)⟫_ℝ := by
      dsimp only [v, P]; rw [sumOp_comp_blockCorrOp N hN φ_zero, coe_sumOp_apply, coe_sumOp_apply]
      exact inner_sum_coordEmbed_eq_zeroSum (by omega) (fun j ↦ φ_zero.1 j)
        (fun j ↦ (blockCorrOp N hN φ_zero).1 j) hPv_mem
    rw [hinner_v, hnorm_v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let ψ : MarginalSpace N := φ_zero.1 j
    let ψ' : MarginalSpace N := (1 / (N : ℝ)) • (ψ - corrOp N (by omega) ψ)
    rw [blockCorrOp_apply_of_mem_zeroSumCoeffSubspace hN hzero_mem j]
    refine parseval_eigenval_le (by omega : 2 ≤ N)
      (fun n ↦ 1 - corrEigenval N n) (fun n ↦ (1 - corrEigenval N n) / (N : ℝ)) (muN N) ψ
      (ψ - corrOp N (by omega) ψ) (ψ' - corrOp N (by omega) ψ')
      (fun n ↦ by simp only [inner_sub_right, inner_orthoPoly_corrOp (by omega) n ψ]; ring)
      (fun n ↦ by
        simp only [inner_sub_right, inner_orthoPoly_corrOp (by omega) n ψ', ψ',
          real_inner_smul_right, inner_orthoPoly_corrOp (by omega) n ψ]; ring)
      (fun n hn ↦ by
        cases n with
        | zero =>
          exact absurd (by rw [real_inner_comm, orthoPoly_zero (by omega)]; exact hφzero0 j) hn
        | succ k =>
          exact ⟨(antiEigenval_bounds hN (by omega : 1 ≤ k + 1)).1.le,
            (antiEigenval_bounds hN (by omega : 1 ≤ k + 1)).2⟩)
  rw [hinner_f, hinner_p, hnorm_f, hnorm_p]
  nlinarith [muN_pos (by omega : 1 ≤ N), sq_nonneg ‖h‖]

end SpectralGapBound

end Papers.arxiv_2504_13533
