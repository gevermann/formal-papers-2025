module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen and Martin Schmoll,
   "Probabilistic frames and Wasserstein distances", arXiv:2501.02602 (2025-06-16),
   https://arxiv.org/abs/2501.02602. Original paper copyright (c) 2025 Dongwei Chen and
   Martin Schmoll, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2501_02602.HyperplaneFrame

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Spherical Frame Potentials and $W_p$-Openness of Probabilistic $p$-Frames

This module formalizes spherical $p$-frame potentials, exact $p = 2$ spherical frame-potential
minimization, variational properties of general $p$-frame potential minimizers, Lipschitz
continuity of hyperplane pushforwards on the unit sphere, and $W_p$-openness of probabilistic
$p$-frames on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Spherical frame potential**: `MeasureTheory.sphereProbMeasures`,
  `MeasureTheory.hasFiniteMoment_of_mem_sphereProbMeasures`,
  `MeasureTheory.sphereProbMeasures_nonempty`, `MeasureTheory.probFramePotential`,
  `MeasureTheory.probFramePotential_nonneg`,
  `MeasureTheory.probFramePotential_eq_integral_wasserstein`,
  `MeasureTheory.minProbFramePotential`,
  `MeasureTheory.minProbFramePotential_le_of_mem_sphereProbMeasures`.
- **Spherical $p = 2$ minimization**: `MeasureTheory.inv_natCast_le_probFramePotential_two`,
  `MeasureTheory.probFramePotential_two_eq_inv_natCast_iff`,
  `MeasureTheory.uniformProbMeasure_basisFun_mem_and_isTightProbFrame`,
  `MeasureTheory.minProbFramePotential_two`.
- **Variational properties of $p$-frame potential minimizers**:
  `MeasureTheory.probFramePotential_le_wasserstein_rpow_of_eq_minProbFramePotential`,
  `MeasureTheory.wasserstein_rpow_eq_probFramePotential_of_mem_support`,
  `MeasureTheory.minProbFramePotential_pos`,
  `MeasureTheory.isProbPFrame_of_eq_minProbFramePotential`.
- **Openness of probabilistic $p$-frames in $W_p$**:
  `MeasureTheory.wassersteinEDist_map_orthoProjCompl_toReal_le`,
  `MeasureTheory.sInf_sphere_wasserstein_orthoProjCompl_pos`,
  `MeasureTheory.isProbPFrame_of_wassersteinEDist_lt_sInf_sphere`,
  `MeasureTheory.isOpen_setOf_isProbPFrame`.

## Source correspondence

`Wasserstein2.tex` (`arXiv:2501.02602`, compiled lines `208–209`,
`275–309`, `455–505`):
- Lines `275–288` (probabilistic $p$-frame potential and $p = 2$ minimization):
  `sphereProbMeasures`, `probFramePotential`, `probFramePotential_eq_integral_wasserstein`,
  `minProbFramePotential`, `inv_natCast_le_probFramePotential_two`,
  `probFramePotential_two_eq_inv_natCast_iff`, `minProbFramePotential_two`.
- Lines `290–309` (minimizer lower bound, constancy on the support, and frame non-degeneracy):
  `probFramePotential_le_wasserstein_rpow_of_eq_minProbFramePotential`,
  `wasserstein_rpow_eq_probFramePotential_of_mem_support`, `minProbFramePotential_pos`,
  `isProbPFrame_of_eq_minProbFramePotential`.
- Lines `208–209`, `455–505` (projection perturbation bound and openness in $W_p$):
  `wassersteinEDist_map_orthoProjCompl_toReal_le`,
  `sInf_sphere_wasserstein_orthoProjCompl_pos`,
  `isProbPFrame_of_wassersteinEDist_lt_sInf_sphere`, `isOpen_setOf_isProbPFrame`.

-/

@[expose] public section

noncomputable section

open Filter _root_.MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_02602

namespace MeasureTheory

/-! ### 1. Spherical frame potential and variational properties of minimizers -/

section FramePotential

private lemma integrable_norm_rpow_of_moment {n : ℕ} {p : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] (hp : 0 ≤ p)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p) μ := by
  simpa only [dist_zero_right] using integrable_dist_rpow_of_hasFiniteMoment hμ hp
    (by rw [ENNReal.toReal_ofReal hp]) (0 : EuclideanSpace ℝ (Fin n))

/-- Probability measures on `EuclideanSpace ℝ (Fin n)` supported on the unit sphere $S^{n-1}$. -/
def sphereProbMeasures (n : ℕ) : Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {μ | IsProbabilityMeasure μ ∧ Measure.support μ ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}

/-- Definitional equation for `MeasureTheory.sphereProbMeasures`. -/
theorem sphereProbMeasures_def (n : ℕ) :
    sphereProbMeasures n = {μ | IsProbabilityMeasure μ ∧
      Measure.support μ ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} := rfl

@[simp, grind =]
theorem mem_sphereProbMeasures_iff {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    μ ∈ sphereProbMeasures n ↔ IsProbabilityMeasure μ ∧
      Measure.support μ ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := Iff.rfl

/-- Every spherical probability measure has finite `q`-moment for every `q : ℝ≥0∞`. -/
theorem hasFiniteMoment_of_mem_sphereProbMeasures {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ ∈ sphereProbMeasures n) (q : ℝ≥0∞) : TauCeti.HasFiniteMoment q μ := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 Metric.isBounded_sphere
    (by filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx using hμ.2 hx)

/-- When `n ≠ 0`, `sphereProbMeasures n` is nonempty. -/
theorem sphereProbMeasures_nonempty (n : ℕ) [NeZero n] : (sphereProbMeasures n).Nonempty := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, NeZero.pos n⟩
  have hne₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one ⟨0, _⟩
  refine ⟨Measure.dirac e₀, inferInstance,
    Measure.support_subset_of_isClosed Metric.isClosed_sphere ?_⟩
  rw [mem_ae_iff, Measure.dirac_apply' e₀ Metric.isClosed_sphere.measurableSet.compl]
  simp [hne₀]

/-- The **probabilistic `p`-frame potential**
$\mathrm{PFP}(\mu, p) = \iint |\langle x, y \rangle|^p \, d\mu(y) \, d\mu(x)$. -/
def probFramePotential {n : ℕ} (p : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ x, ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ ∂μ

/-- Definitional equation for `MeasureTheory.probFramePotential`. -/
theorem probFramePotential_def {n : ℕ} (p : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    probFramePotential p μ = ∫ x, ∫ y, |⟪x, y⟫_ℝ| ^ p ∂μ ∂μ := rfl

/-- The probabilistic `p`-frame potential is always nonnegative. -/
theorem probFramePotential_nonneg {n : ℕ} (p : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    0 ≤ probFramePotential p μ :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p

/-- For `1 ≤ p` and `μ ∈ sphereProbMeasures n`, `probFramePotential p μ` equals the spherical
integral of `(W_p(μ, (π_{x^⊥})_# μ)).toReal ^ p`. -/
theorem probFramePotential_eq_integral_wasserstein {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ sphereProbMeasures n) :
    probFramePotential p μ =
      ∫ x, (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal ^ p
        ∂μ := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hmom := hasFiniteMoment_of_mem_sphereProbMeasures hμ (ENNReal.ofReal p)
  rw [probFramePotential_def]
  refine integral_congr_ae ?_
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  exact (wassersteinEDist_orthoProjCompl_toReal_rpow hp hmom (hμ.2 hx)).symm

/-- Minimal spherical `p`-frame potential
$\mathrm{PFP}(p) = \inf_{\mu \in \mathcal{P}(S^{n-1})} \mathrm{PFP}(\mu, p)$. -/
def minProbFramePotential (n : ℕ) (p : ℝ) : ℝ :=
  sInf (probFramePotential p '' sphereProbMeasures n)

/-- Definitional equation for `MeasureTheory.minProbFramePotential`. -/
theorem minProbFramePotential_def (n : ℕ) (p : ℝ) :
    minProbFramePotential n p = sInf (probFramePotential p '' sphereProbMeasures n) := rfl

private lemma bddBelow_image_probFramePotential (n : ℕ) (p : ℝ) :
    BddBelow (probFramePotential p '' sphereProbMeasures n) :=
  ⟨0, fun _ ⟨ν, _, h⟩ ↦ h ▸ probFramePotential_nonneg p ν⟩

/-- For every `μ ∈ sphereProbMeasures n`, `minProbFramePotential n p ≤ probFramePotential p μ`. -/
theorem minProbFramePotential_le_of_mem_sphereProbMeasures {n : ℕ} (p : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ sphereProbMeasures n) :
    minProbFramePotential n p ≤ probFramePotential p μ :=
  csInf_le (bddBelow_image_probFramePotential n p) ⟨μ, hμ, rfl⟩

private lemma probFramePotential_two_sub_inv_natCast {n : ℕ} [NeZero n]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ sphereProbMeasures n) :
    probFramePotential 2 μ - (n : ℝ)⁻¹ =
      ∑ i : Fin n, (((isSelfAdjoint_probFrameOp μ).isSymmetric).eigenvalues
        finrank_euclideanSpace_fin i - (n : ℝ)⁻¹) ^ 2 := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hmom : TauCeti.HasFiniteMoment 2 μ := hasFiniteMoment_of_mem_sphereProbMeasures hμ 2
  let hsym := (isSelfAdjoint_probFrameOp μ).isSymmetric
  let v := hsym.eigenvectorBasis finrank_euclideanSpace_fin
  let lam := hsym.eigenvalues finrank_euclideanSpace_fin
  have hvi (i : Fin n) : probFrameOp μ (v i) = lam i • v i :=
    hsym.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  have hlam (i : Fin n) : lam i = ∫ x, ⟪v i, x⟫_ℝ ^ 2 ∂μ := by
    rw [← inner_probFrameOp_self hmom (v i), hvi i, inner_smul_right, real_inner_self_eq_norm_sq,
      v.orthonormal.norm_eq_one i, one_pow, mul_one]
  have hsum_lam : ∑ i : Fin n, lam i = 1 := by
    have htr : ∑ i : Fin n, lam i = ∫ x, ‖x‖ ^ 2 ∂μ := by
      rw [integral_norm_sq_eq_trace_probFrameOp hmom,
        ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis (probFrameOp μ) v]
      exact Finset.sum_congr rfl fun i _ ↦ (hlam i).trans (inner_probFrameOp_self hmom (v i)).symm
    have hae1 : ∀ᵐ x ∂μ, ‖x‖ ^ 2 = (1 : ℝ) := by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
      rw [mem_sphere_zero_iff_norm.mp (hμ.2 hx), one_pow]
    rw [htr, integral_congr_ae hae1, integral_const, probReal_univ, one_smul]
  have hpfp : probFramePotential 2 μ = ∑ i : Fin n, lam i ^ 2 := by
    have hpt (x : EuclideanSpace ℝ (Fin n)) :
        (∫ y, |⟪x, y⟫_ℝ| ^ (2 : ℝ) ∂μ) = ∑ i : Fin n, ⟪v i, x⟫_ℝ ^ 2 * lam i := by
      simp only [Real.rpow_two, sq_abs]
      rw [← inner_probFrameOp_self hmom x]
      have hrepr : probFrameOp μ x = ∑ i : Fin n, (⟪v i, x⟫_ℝ * lam i) • v i := by
        conv_lhs => rw [← v.sum_repr' x]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [ContinuousLinearMap.map_smul, hvi i, smul_smul]
      rw [hrepr, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, real_inner_comm (v i) x]; ring
    rw [probFramePotential_def, integral_congr_ae (ae_of_all μ hpt),
      integral_finsetSum Finset.univ fun i _ ↦ (integrable_inner_sq hmom (v i)).mul_const (lam i)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_mul_const, ← hlam i, sq]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hexp : (∑ i : Fin n, (lam i - (n : ℝ)⁻¹) ^ 2) =
      (∑ i : Fin n, lam i ^ 2) - 2 * (n : ℝ)⁻¹ * (∑ i : Fin n, lam i) +
        (n : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by
    rw [show (∑ i : Fin n, (lam i - (n : ℝ)⁻¹) ^ 2) =
        ∑ i : Fin n, (lam i ^ 2 - 2 * (n : ℝ)⁻¹ * lam i + ((n : ℝ)⁻¹) ^ 2) from
      Finset.sum_congr rfl fun _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexp, ← hpfp, hsum_lam]; field_simp [hn0]; ring

/-- For `n ≠ 0` and any `μ ∈ sphereProbMeasures n`, `(n : ℝ)⁻¹ ≤ probFramePotential 2 μ`. -/
theorem inv_natCast_le_probFramePotential_two {n : ℕ} [NeZero n]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ sphereProbMeasures n) :
    (n : ℝ)⁻¹ ≤ probFramePotential 2 μ := by
  have hnn : 0 ≤ ∑ i : Fin n,
      (((isSelfAdjoint_probFrameOp μ).isSymmetric).eigenvalues
        finrank_euclideanSpace_fin i - (n : ℝ)⁻¹) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [probFramePotential_two_sub_inv_natCast hμ]

/-- For `n ≠ 0` and `μ ∈ sphereProbMeasures n`, `probFramePotential 2 μ = (n : ℝ)⁻¹` if and only if
`IsTightProbFrame (n : ℝ)⁻¹ μ`. -/
theorem probFramePotential_two_eq_inv_natCast_iff {n : ℕ} [NeZero n]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ sphereProbMeasures n) :
    probFramePotential 2 μ = (n : ℝ)⁻¹ ↔ IsTightProbFrame (n : ℝ)⁻¹ μ := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hmom : TauCeti.HasFiniteMoment 2 μ := hasFiniteMoment_of_mem_sphereProbMeasures hμ 2
  let hsym := (isSelfAdjoint_probFrameOp μ).isSymmetric
  let v := hsym.eigenvectorBasis finrank_euclideanSpace_fin
  let lam := hsym.eigenvalues finrank_euclideanSpace_fin
  have hvi (i : Fin n) : probFrameOp μ (v i) = lam i • v i :=
    hsym.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  have hdiff := probFramePotential_two_sub_inv_natCast hμ
  constructor
  · intro heq
    have hsum0 : ∑ i : Fin n, (lam i - (n : ℝ)⁻¹) ^ 2 = 0 := by linarith
    have hall : ∀ i : Fin n, lam i = (n : ℝ)⁻¹ := fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (lam j - (n : ℝ)⁻¹)).mp hsum0 i
        (Finset.mem_univ i)))
    refine isTightProbFrame_iff_probFrameOp_eq_smul_one.mpr
      ⟨hprob, hmom, inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)), ?_⟩
    refine ContinuousLinearMap.coe_inj.mp (v.toBasis.ext fun i ↦ ?_)
    change probFrameOp μ (v i) = (n : ℝ)⁻¹ • v i
    rw [hvi i, hall i]
  · intro hT
    have hS : probFrameOp μ = (n : ℝ)⁻¹ • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] _) :=
      (isTightProbFrame_iff_probFrameOp_eq_smul_one.mp hT).2.2.2
    have hall : ∀ i : Fin n, lam i = (n : ℝ)⁻¹ := fun i ↦ by
      have hv := hvi i
      rw [hS, smul_apply, one_apply_eq_self] at hv
      exact smul_left_injective ℝ (v.orthonormal.ne_zero i) hv.symm
    have hsum0 : ∑ i : Fin n, (lam i - (n : ℝ)⁻¹) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hall i, sub_self, zero_pow two_ne_zero]
    linarith

/-- For `n ≠ 0`, the uniform measure on the standard orthonormal basis lies in
`sphereProbMeasures n` and is a tight probabilistic frame with bound `(n : ℝ)⁻¹`. -/
theorem uniformProbMeasure_basisFun_mem_and_isTightProbFrame (n : ℕ) [NeZero n] :
    uniformProbMeasure (EuclideanSpace.basisFun (Fin n) ℝ) ∈ sphereProbMeasures n ∧
      IsTightProbFrame (n : ℝ)⁻¹ (uniformProbMeasure (EuclideanSpace.basisFun (Fin n) ℝ)) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hprob : IsProbabilityMeasure (uniformProbMeasure e) :=
    isProbabilityMeasure_uniformProbMeasure e
  have hsph : uniformProbMeasure e ∈ sphereProbMeasures n := by
    refine ⟨hprob, Measure.support_subset_of_isClosed Metric.isClosed_sphere ?_⟩
    rw [uniformProbMeasure_def]
    filter_upwards [finiteProbMeasure_ae_mem_image e (fun _ ↦ (Fintype.card (Fin n) : ℝ)⁻¹)]
      with y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact mem_sphere_zero_iff_norm.mpr (e.orthonormal.norm_eq_one i)
  refine ⟨hsph, (isTightProbFrame_iff (n : ℝ)⁻¹ (uniformProbMeasure e)).mpr
    ⟨hprob, hasFiniteMoment_of_mem_sphereProbMeasures hsph 2,
      inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)), fun x ↦ ?_⟩⟩
  rw [integral_uniformProbMeasure, Fintype.card_fin]
  simp only [smul_eq_mul]; congr 1
  simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using e.sum_sq_norm_inner_right x

/-- For `n ≠ 0`, the minimal spherical $2$-frame potential equals `(n : ℝ)⁻¹`. -/
theorem minProbFramePotential_two (n : ℕ) [NeZero n] :
    minProbFramePotential n 2 = (n : ℝ)⁻¹ := by
  obtain ⟨hsph, htight⟩ := uniformProbMeasure_basisFun_mem_and_isTightProbFrame n
  have hleast : IsLeast (probFramePotential 2 '' sphereProbMeasures n) (n : ℝ)⁻¹ :=
    ⟨⟨_, hsph, (probFramePotential_two_eq_inv_natCast_iff hsph).mpr htight⟩,
      fun _ ⟨_, hν, h⟩ ↦ h ▸ inv_natCast_le_probFramePotential_two hν⟩
  exact hleast.csInf_eq

private lemma integrable_integral_abs_inner_rpow {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ ∫ v, |⟪u, v⟫_ℝ| ^ p ∂μ) μ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine integrable_of_norm_le_one_add_dist_rpow hμ hp0 (by rw [ENNReal.toReal_ofReal hp0])
    (x₀ := 0) (C := ∫ v, ‖v‖ ^ p ∂μ) (continuous_integral_abs_inner_rpow hp hμ).aestronglyMeasurable
    fun u ↦ ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    dist_zero_right]
  have hle : (∫ v, |⟪u, v⟫_ℝ| ^ p ∂μ) ≤ (∫ v, ‖v‖ ^ p ∂μ) * ‖u‖ ^ p := by
    rw [mul_comm, ← integral_const_mul]
    refine integral_mono (integrable_abs_inner_rpow hp hμ u)
      ((integrable_norm_rpow_of_moment hp0 hμ).const_mul (‖u‖ ^ p)) fun v ↦ ?_
    calc |⟪u, v⟫_ℝ| ^ p
        ≤ (‖u‖ * ‖v‖) ^ p := Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm u v) hp0
      _ = ‖u‖ ^ p * ‖v‖ ^ p := Real.mul_rpow (norm_nonneg u) (norm_nonneg v)
  exact hle.trans (mul_le_mul_of_nonneg_left (by linarith)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))

/-- If `μ ∈ sphereProbMeasures n` (`1 ≤ p`) minimizes `probFramePotential p`, then
`probFramePotential p μ ≤ (W_p(μ, (π_{x^⊥})_# μ)).toReal ^ p` for every unit vector `x`. -/
theorem probFramePotential_le_wasserstein_rpow_of_eq_minProbFramePotential {n : ℕ}
    {p : ℝ} (hp : 1 ≤ p) {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ sphereProbMeasures n)
    (hmin : probFramePotential p μ = minProbFramePotential n p)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    probFramePotential p μ ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal ^ p := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hmom := hasFiniteMoment_of_mem_sphereProbMeasures hμ (ENNReal.ofReal p)
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  rw [wassersteinEDist_orthoProjCompl_toReal_rpow hp hmom hx]
  set P := probFramePotential p μ
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ ∫ v, |⟪u, v⟫_ℝ| ^ p ∂μ
  change P ≤ g x
  have hg_int : Integrable g μ := integrable_integral_abs_inner_rpow hp hmom
  have hquad : ∀ t : ℝ, 0 < t → t < 1 →
      P ≤ (1 - t) ^ 2 * P + 2 * t * (1 - t) * g x + t ^ 2 := by
    intro t ht0 ht1
    let ν : Measure (EuclideanSpace ℝ (Fin n)) :=
      ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Measure.dirac x
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
        ← ENNReal.ofReal_add (sub_nonneg.mpr ht1.le) ht0.le, sub_add_cancel, ENNReal.ofReal_one]⟩
    have hν_sph : ν ∈ sphereProbMeasures n := by
      refine ⟨hν_prob, Measure.support_subset_of_isClosed Metric.isClosed_sphere ?_⟩
      rw [mem_ae_iff]
      have hμ_compl : μ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ = 0 := by
        rw [← mem_ae_iff]; filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy using hμ.2 hy
      have hx_compl : Measure.dirac x (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ = 0 := by
        rw [Measure.dirac_apply' x Metric.isClosed_sphere.measurableSet.compl]; simp [hnx]
      simp [ν, hμ_compl, hx_compl]
    have hmin_le : P ≤ probFramePotential p ν :=
      hmin ▸ minProbFramePotential_le_of_mem_sphereProbMeasures p hν_sph
    have hinner_ν (u : EuclideanSpace ℝ (Fin n)) :
        (∫ v, |⟪u, v⟫_ℝ| ^ p ∂ν) = (1 - t) * g u + t * |⟪u, x⟫_ℝ| ^ p := by
      rw [integral_add_measure ((integrable_abs_inner_rpow hp hmom u).smul_measure
          ENNReal.ofReal_ne_top) ((integrable_abs_inner_rpow hp (TauCeti.hasFiniteMoment_dirac _ x)
          u).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
        integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le), ENNReal.toReal_ofReal ht0.le]
      simp [g, smul_eq_mul]
    let h : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ (1 - t) * g u + t * |⟪u, x⟫_ℝ| ^ p
    have hh_x : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ |⟪u, x⟫_ℝ| ^ p) μ :=
      (integrable_abs_inner_rpow hp hmom x).congr
        (ae_of_all μ fun u ↦ by dsimp only; rw [real_inner_comm])
    have hh_μ : Integrable h μ := (hg_int.const_mul (1 - t)).add (hh_x.const_mul t)
    have hpfp_ν : probFramePotential p ν = (1 - t) ^ 2 * P + 2 * t * (1 - t) * g x + t ^ 2 := by
      rw [probFramePotential_def, integral_congr_ae (ae_of_all ν hinner_ν)]
      change ∫ u, h u ∂ν = _
      rw [integral_add_measure (hh_μ.smul_measure ENNReal.ofReal_ne_top)
          ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le), ENNReal.toReal_ofReal ht0.le]
      have hint_h : (∫ u, h u ∂μ) = (1 - t) * P + t * g x := by
        dsimp only [h]
        rw [integral_add (hg_int.const_mul (1 - t)) (hh_x.const_mul t), integral_const_mul,
          integral_const_mul,
          show (∫ u, |⟪u, x⟫_ℝ| ^ p ∂μ) = g x from
            integral_congr_ae (ae_of_all μ fun u ↦ by dsimp only; rw [real_inner_comm])]
        rfl
      rw [hint_h]; dsimp only [h]
      rw [real_inner_self_eq_norm_sq, hnx, one_pow, abs_one, Real.one_rpow, smul_eq_mul,
        smul_eq_mul]
      ring
    linarith
  by_contra hlt
  push Not at hlt
  let δ := P - g x
  have hδ : 0 < δ := sub_pos.mpr hlt
  let M := |P - 2 * g x + 1| + 1
  have hM : 0 < M := by positivity
  let t := min (1 / 2) (δ / M)
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ hM)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hle_t : t * (P - 2 * g x + 1) ≤ δ := by
    calc t * (P - 2 * g x + 1)
        ≤ t * |P - 2 * g x + 1| := mul_le_mul_of_nonneg_left (le_abs_self _) ht0.le
      _ ≤ t * M := mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) ht0.le
      _ ≤ (δ / M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = δ := div_mul_cancel₀ δ hM.ne'
  have hq := hquad t ht0 ht1
  have halg : (1 - t) ^ 2 * P + 2 * t * (1 - t) * g x + t ^ 2 - P =
      t * (t * (P - 2 * g x + 1) - 2 * δ) := by dsimp only [δ]; ring
  nlinarith

/-- If `μ ∈ sphereProbMeasures n` (`1 ≤ p`) minimizes `probFramePotential p`, then
`(W_p(μ, (π_{x^⊥})_# μ)).toReal ^ p = probFramePotential p μ` for every `x ∈ Measure.support μ`. -/
theorem wasserstein_rpow_eq_probFramePotential_of_mem_support {n : ℕ} {p : ℝ}
    (hp : 1 ≤ p) {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ sphereProbMeasures n)
    (hmin : probFramePotential p μ = minProbFramePotential n p)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Measure.support μ) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal ^ p =
      probFramePotential p μ := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hmom := hasFiniteMoment_of_mem_sphereProbMeasures hμ (ENNReal.ofReal p)
  set P := probFramePotential p μ
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ ∫ v, |⟪u, v⟫_ℝ| ^ p ∂μ
  have hg_cont : Continuous g := continuous_integral_abs_inner_rpow hp hmom
  have hg_int : Integrable g μ := integrable_integral_abs_inner_rpow hp hmom
  have hae_ge : ∀ᵐ u ∂μ, 0 ≤ g u - P := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with u hu
    have hle := probFramePotential_le_wasserstein_rpow_of_eq_minProbFramePotential hp hμ hmin
      (hμ.2 hu)
    rw [wassersteinEDist_orthoProjCompl_toReal_rpow hp hmom (hμ.2 hu)] at hle
    exact sub_nonneg.mpr hle
  have hint0 : ∫ u, (g u - P) ∂μ = 0 := by
    rw [integral_sub hg_int (integrable_const P), integral_const, probReal_univ, one_smul]
    exact sub_self P
  have hae_eq : (fun u ↦ g u - P) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_ge (hg_int.sub (integrable_const P))).mp hint0
  have hnull : μ {u : EuclideanSpace ℝ (Fin n) | g u ≠ P} = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae_eq
    have hset : {u : EuclideanSpace ℝ (Fin n) | g u ≠ P} =
        {u : EuclideanSpace ℝ (Fin n) | ¬ g u - P = 0} := by ext u; simp [sub_eq_zero]
    simpa only [hset, Pi.zero_apply] using hae_eq
  have hnot : x ∉ {u : EuclideanSpace ℝ (Fin n) | g u ≠ P} :=
    fun hmem ↦ Measure.subset_compl_support_of_isOpen (isOpen_ne.preimage hg_cont) hnull hmem hx
  rw [wassersteinEDist_orthoProjCompl_toReal_rpow hp hmom (hμ.2 hx)]
  exact not_ne_iff.mp hnot

/-- For `n ≠ 0` and `1 ≤ p`, the minimal spherical `p`-frame potential is strictly positive. -/
theorem minProbFramePotential_pos {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 ≤ p) :
    0 < minProbFramePotential n p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  have hne : (probFramePotential p '' sphereProbMeasures n).Nonempty :=
    (sphereProbMeasures_nonempty n).image (probFramePotential p)
  rcases le_total p 2 with hp2 | h2p
  · refine lt_of_lt_of_le hn_pos (le_csInf hne ?_)
    rintro _ ⟨ν, hν, rfl⟩
    have hprob : IsProbabilityMeasure ν := hν.1
    have hmom_p := hasFiniteMoment_of_mem_sphereProbMeasures hν (ENNReal.ofReal p)
    have hmom_2 := hasFiniteMoment_of_mem_sphereProbMeasures hν (ENNReal.ofReal 2)
    refine (inv_natCast_le_probFramePotential_two hν).trans ?_
    rw [probFramePotential_def, probFramePotential_def]
    refine integral_mono_ae (integrable_integral_abs_inner_rpow (by norm_num) hmom_2)
      (integrable_integral_abs_inner_rpow hp hmom_p) ?_
    filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
    refine integral_mono_ae (integrable_abs_inner_rpow (by norm_num) hmom_2 x)
      (integrable_abs_inner_rpow hp hmom_p x) ?_
    filter_upwards [Measure.support_mem_ae (μ := ν)] with y hy
    have hcs : |⟪x, y⟫_ℝ| ≤ 1 := by
      simpa only [mem_sphere_zero_iff_norm.mp (hν.2 hx), mem_sphere_zero_iff_norm.mp (hν.2 hy),
        mul_one] using abs_real_inner_le_norm x y
    rcases eq_or_lt_of_le (abs_nonneg ⟪x, y⟫_ℝ) with h0 | hpos
    · rw [← h0, Real.zero_rpow two_ne_zero, Real.zero_rpow hp_pos.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos hcs hp2
  · refine lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos (p / 2)) (le_csInf hne ?_)
    rintro _ ⟨ν, hν, rfl⟩
    have hprob : IsProbabilityMeasure ν := hν.1
    have hmom_p := hasFiniteMoment_of_mem_sphereProbMeasures hν (ENNReal.ofReal p)
    have hmom_2 := hasFiniteMoment_of_mem_sphereProbMeasures hν (ENNReal.ofReal 2)
    let r : ℝ := 2 / p
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := div_le_one_of_le₀ h2p hp_pos.le
    have hconc : ConcaveOn ℝ (Ici 0) (fun t : ℝ ↦ t ^ r) := Real.concaveOn_rpow hr0 hr1
    have hcont_r : ContinuousOn (fun t : ℝ ↦ t ^ r) (Ici 0) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr0
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∫ y, |⟪x, y⟫_ℝ| ^ p ∂ν
    have hF_nn (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ F x :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hF_int : Integrable F ν := integrable_integral_abs_inner_rpow hp hmom_p
    have hFr_int : Integrable (fun x ↦ F x ^ r) ν := by
      refine ((integrable_const (1 : ℝ)).add hF_int).mono'
        (((continuous_integral_abs_inner_rpow hp hmom_p).rpow_const
          fun _ ↦ Or.inr hr0).aestronglyMeasurable) (ae_of_all ν fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hF_nn x) r)]
      simp only [Pi.add_apply]
      rcases le_total (F x) 1 with hle1 | hge1
      · linarith [Real.rpow_le_rpow (hF_nn x) hle1 hr0, Real.one_rpow r, hF_nn x]
      · linarith [(Real.rpow_le_rpow_of_exponent_le hge1 hr1).trans_eq (Real.rpow_one (F x))]
    have hinner (x : EuclideanSpace ℝ (Fin n)) : (∫ y, |⟪x, y⟫_ℝ| ^ (2 : ℝ) ∂ν) ≤ F x ^ r := by
      have hcongr : ((fun t : ℝ ↦ t ^ r) ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ |⟪x, y⟫_ℝ| ^ p) =
          fun y ↦ |⟪x, y⟫_ℝ| ^ (2 : ℝ) := by
        ext y; simp only [Function.comp_apply, ← Real.rpow_mul (abs_nonneg _), r]
        rw [mul_div_cancel₀ _ hp_pos.ne']
      have hj := hconc.le_map_integral hcont_r isClosed_Ici
        (ae_of_all ν fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (integrable_abs_inner_rpow hp hmom_p x)
        (hcongr.symm ▸ integrable_abs_inner_rpow (by norm_num) hmom_2 x)
      have heq_int : (∫ y, (|⟪x, y⟫_ℝ| ^ p) ^ r ∂ν) = ∫ y, |⟪x, y⟫_ℝ| ^ (2 : ℝ) ∂ν :=
        integral_congr_ae (ae_of_all ν fun y ↦ congrFun hcongr y)
      rwa [heq_int] at hj
    have h2_le : probFramePotential 2 ν ≤ probFramePotential p ν ^ r :=
      (integral_mono (integrable_integral_abs_inner_rpow (by norm_num) hmom_2) hFr_int
        hinner).trans (hconc.le_map_integral hcont_r isClosed_Ici (ae_of_all ν hF_nn) hF_int
          hFr_int)
    calc ((n : ℝ)⁻¹) ^ (p / 2)
        ≤ (probFramePotential 2 ν) ^ (p / 2) :=
          Real.rpow_le_rpow hn_pos.le (inv_natCast_le_probFramePotential_two hν) (by positivity)
      _ ≤ (probFramePotential p ν ^ r) ^ (p / 2) :=
          Real.rpow_le_rpow (probFramePotential_nonneg 2 ν) h2_le (by positivity)
      _ = probFramePotential p ν := by
          rw [← Real.rpow_mul (probFramePotential_nonneg p ν),
            show r * (p / 2) = 1 by dsimp only [r]; field_simp [hp_pos.ne'], Real.rpow_one]

/-- Every minimizer `μ ∈ sphereProbMeasures n` (`n ≠ 0`, `1 ≤ p`) of `probFramePotential p` is a
probabilistic `p`-frame. -/
theorem isProbPFrame_of_eq_minProbFramePotential {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ sphereProbMeasures n)
    (hmin : probFramePotential p μ = minProbFramePotential n p) :
    IsProbPFrame p μ := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hmom := hasFiniteMoment_of_mem_sphereProbMeasures hμ (ENNReal.ofReal p)
  refine (isProbPFrame_iff_forall_sphere_wasserstein_pos hp hmom).mpr fun x hx ↦ ?_
  have hpos : 0 < (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
      (μ.map (orthoProjCompl x))).toReal ^ p :=
    (hmin ▸ minProbFramePotential_pos hp).trans_le
      (probFramePotential_le_wasserstein_rpow_of_eq_minProbFramePotential hp hμ hmin hx)
  refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ ?_
  rw [← h0, Real.zero_rpow (zero_lt_one.trans_le hp).ne'] at hpos
  exact lt_irrefl 0 hpos

end FramePotential

/-! ### 2. Openness of probabilistic $p$-frames in $W_p$ -/

section Openness

variable {n : ℕ}

/-- Lipschitz perturbation bound
`(W_p((π_{x^⊥})_# μ, (π_{y^⊥})_# μ)).toReal ≤ 2 * (∫ z, ‖z‖ ^ p ∂μ) ^ (1 / p) * ‖y - x‖` for unit
vectors `x, y` and `1 ≤ p`. -/
theorem wassersteinEDist_map_orthoProjCompl_toReal_le {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map (orthoProjCompl x))
      (μ.map (orthoProjCompl y))).toReal ≤
      2 * (∫ z, ‖z‖ ^ p ∂μ) ^ (1 / p) * ‖y - x‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hny : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have hpt (z : EuclideanSpace ℝ (Fin n)) :
      ‖orthoProjCompl x z - orthoProjCompl y z‖ ≤ (2 * ‖y - x‖) * ‖z‖ := by
    have hsub : orthoProjCompl x z - orthoProjCompl y z =
        ⟪y - x, z⟫_ℝ • x + ⟪y, z⟫_ℝ • (y - x) := by
      rw [orthoProjCompl_apply_of_norm_eq_one hnx, orthoProjCompl_apply_of_norm_eq_one hny,
        inner_sub_left, sub_smul, smul_sub]
      abel
    rw [hsub]
    calc ‖⟪y - x, z⟫_ℝ • x + ⟪y, z⟫_ℝ • (y - x)‖
        ≤ ‖⟪y - x, z⟫_ℝ • x‖ + ‖⟪y, z⟫_ℝ • (y - x)‖ := norm_add_le _ _
      _ = |⟪y - x, z⟫_ℝ| * 1 + |⟪y, z⟫_ℝ| * ‖y - x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hnx]
      _ ≤ (‖y - x‖ * ‖z‖) * 1 + (1 * ‖z‖) * ‖y - x‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) zero_le_one)
            (mul_le_mul_of_nonneg_right (hny ▸ abs_real_inner_le_norm y z) (norm_nonneg _))
      _ = (2 * ‖y - x‖) * ‖z‖ := by ring
  have hmeas_xy : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
      edist (orthoProjCompl x z) (orthoProjCompl y z) := by fun_prop
  have hdiag : eLpNorm (fun q : EuclideanSpace ℝ (Fin n) × _ ↦
      edist (orthoProjCompl x q.1) (orthoProjCompl y q.2))
      (ENNReal.ofReal p) (TauCeti.graphPlan id μ) =
      eLpNorm (fun z ↦ edist (orthoProjCompl x z) (orthoProjCompl y z)) (ENNReal.ofReal p) μ := by
    rw [TauCeti.graphPlan_def]
    exact eLpNorm_map_measure
      (continuous_edist.comp (((orthoProjCompl x).continuous.comp continuous_fst).prodMk
        ((orthoProjCompl y).continuous.comp continuous_snd))).aestronglyMeasurable
      (continuous_id.prodMk continuous_id).aemeasurable
  have hpow : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map (orthoProjCompl x))
      (μ.map (orthoProjCompl y)) ^ p ≤
      ENNReal.ofReal ((2 * ‖y - x‖) ^ p * ∫ z, ‖z‖ ^ p ∂μ) := by
    calc TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map (orthoProjCompl x))
          (μ.map (orthoProjCompl y)) ^ p
        ≤ eLpNorm (fun z ↦ edist (orthoProjCompl x z) (orthoProjCompl y z))
            (ENNReal.ofReal p) μ ^ p := by
          rw [← hdiag]
          exact ENNReal.rpow_le_rpow (TauCeti.wassersteinEDist_map_le_eLpNorm
            (TauCeti.isCoupling_graphPlan_id μ) (orthoProjCompl x).continuous.aestronglyMeasurable
            (orthoProjCompl y).continuous.aestronglyMeasurable) hp_pos.le
      _ = ∫⁻ z, edist (orthoProjCompl x z) (orthoProjCompl y z) ^ p ∂μ := by
          simpa only [ENNReal.toReal_ofReal hp_pos.le] using
            TauCeti.eLpNorm_rpow_eq_lintegral (p := ENNReal.ofReal p) (μ := μ) hp0
              ENNReal.ofReal_ne_top hmeas_xy.aemeasurable
      _ ≤ ∫⁻ z, ENNReal.ofReal ((2 * ‖y - x‖) ^ p * ‖z‖ ^ p) ∂μ := lintegral_mono fun z ↦ by
          rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
          exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (norm_nonneg _) (hpt z)
            hp_pos.le).trans_eq (Real.mul_rpow (by positivity) (norm_nonneg z)))
      _ = ENNReal.ofReal ((2 * ‖y - x‖) ^ p * ∫ z, ‖z‖ ^ p ∂μ) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((integrable_norm_rpow_of_moment hp_pos.le hμ).const_mul ((2 * ‖y - x‖) ^ p))
            (ae_of_all μ fun _ ↦ by positivity), integral_const_mul]
  have hreal : (TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map (orthoProjCompl x))
      (μ.map (orthoProjCompl y))).toReal ^ p ≤ (2 * ‖y - x‖) ^ p * ∫ z, ‖z‖ ^ p ∂μ := by
    rw [ENNReal.toReal_rpow]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hpow
  calc (TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map (orthoProjCompl x))
        (μ.map (orthoProjCompl y))).toReal
      = ((TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map (orthoProjCompl x))
          (μ.map (orthoProjCompl y))).toReal ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ ≤ ((2 * ‖y - x‖) ^ p * ∫ z, ‖z‖ ^ p ∂μ) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) hreal (by positivity)
    _ = 2 * ‖y - x‖ * (∫ z, ‖z‖ ^ p ∂μ) ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ = 2 * (∫ z, ‖z‖ ^ p ∂μ) ^ (1 / p) * ‖y - x‖ := by ring

/-- For `n ≠ 0`, `1 ≤ p`, and any probabilistic `p`-frame `μ`, the infimum of
`(W_p(μ, (π_{x^⊥})_# μ)).toReal` over the unit sphere is strictly positive. -/
theorem sInf_sphere_wasserstein_orthoProjCompl_pos [NeZero n] {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsProbPFrame p μ) :
    0 < sInf ((fun x ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hmom := hμ.hasFiniteMoment
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, NeZero.pos n⟩
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    mem_sphere_zero_iff_norm.mpr
      ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one ⟨0, NeZero.pos n⟩)
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal
  have hw_cont : ContinuousOn w (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (((continuous_integral_abs_inner_rpow hp hmom).rpow_const
      fun _ ↦ Or.inr (by positivity)).continuousOn).congr fun x hx ↦
        wassersteinEDist_orthoProjCompl_toReal hp hmom hx
  obtain ⟨xmin, hxmin, hmin⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn ⟨e₀, he₀⟩ hw_cont
  have hleast : IsLeast (w '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (w xmin) :=
    ⟨⟨xmin, hxmin, rfl⟩, fun _ ⟨x, hx, h⟩ ↦ h ▸ hmin hx⟩
  rw [hleast.csInf_eq]
  exact (isProbPFrame_iff_forall_sphere_wasserstein_pos hp hmom).mp hμ xmin hxmin

/-- Any `ν ∈ P_p(ℝ^n)` (`1 ≤ p`) at $W_p$-distance from a probabilistic `p`-frame `μ` strictly
smaller than the minimal hyperplane distance of `μ` is itself a probabilistic `p`-frame. -/
theorem isProbPFrame_of_wassersteinEDist_lt_sInf_sphere {p : ℝ} (hp : 1 ≤ p)
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) (hμ : IsProbPFrame p μ)
    (hlt : (TauCeti.wassersteinEDist (ENNReal.ofReal p) ν μ).toReal <
      sInf ((fun x ↦
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    IsProbPFrame p ν := by
  have hprobμ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hmomμ := hμ.hasFiniteMoment
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans hp)]
  refine (isProbPFrame_iff_forall_sphere_wasserstein_pos hp hν).mpr fun x hx ↦ ?_
  have hbdd : BddBelow ((fun u ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl u))).toReal) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ ENNReal.toReal_nonneg⟩
  have hle1 : sInf ((fun u ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl u))).toReal) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map (orthoProjCompl x))).toReal :=
    csInf_le hbdd ⟨x, hx, rfl⟩
  have hν_proj := map_orthoProjCompl_mem_hyperplaneProbMeasures hν x
  have hprob_νx : IsProbabilityMeasure (ν.map (orthoProjCompl x)) := hν_proj.1
  have hle2 := wassersteinEDist_orthoProjCompl_toReal_le_of_mem_hyperplaneProbMeasures hp hmomμ x
    hν_proj
  have hne1 : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hmomμ).mp hν
  have hne2 : TauCeti.wassersteinEDist (ENNReal.ofReal p) ν (ν.map (orthoProjCompl x)) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hν).mp hν_proj.2.1
  have htri : (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (ν.map (orthoProjCompl x))).toReal ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) ν μ).toReal +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) ν (ν.map (orthoProjCompl x))).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩)
      (TauCeti.wassersteinEDist_triangle measurable_edist hp1 μ ν (ν.map (orthoProjCompl x)))
    rwa [ENNReal.toReal_add hne1 hne2, TauCeti.wassersteinEDist_comm measurable_edist _ μ ν] at h
  linarith

/-- The set of probabilistic `p`-frames is open in `TauCeti.WassersteinSpace (ENNReal.ofReal p)`
for every `n : ℕ` and `1 ≤ p`. -/
theorem isOpen_setOf_isProbPFrame {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    IsOpen {μ : TauCeti.WassersteinSpace (ENNReal.ofReal p) (EuclideanSpace ℝ (Fin n)) |
      IsProbPFrame p ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        Measure (EuclideanSpace ℝ (Fin n)))} := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have hp : 1 ≤ p := by
    by_contra hlt; push Not at hlt
    rcases le_or_gt p 0 with hp0 | hp0
    · rw [ENNReal.ofReal_of_nonpos hp0] at hp1; exact not_le_of_gt zero_lt_one hp1
    · have hlt' := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt
      rw [ENNReal.ofReal_one] at hlt'; exact not_lt_of_ge hp1 hlt'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · suffices h : {μ : TauCeti.WassersteinSpace (ENNReal.ofReal p) (EuclideanSpace ℝ (Fin 0)) |
        IsProbPFrame p ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 0))) :
          Measure (EuclideanSpace ℝ (Fin 0)))} = Set.univ by
      rw [h]; exact isOpen_univ
    ext μ
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    refine (isProbPFrame_iff_forall_sphere_wasserstein_pos hp μ.hasFiniteMoment).mpr fun x hx ↦ ?_
    exfalso
    rw [Subsingleton.elim x 0, mem_sphere_zero_iff_norm, norm_zero] at hx
    exact zero_ne_one hx
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    rw [Metric.isOpen_iff]
    intro μ hμ
    let μm : Measure (EuclideanSpace ℝ (Fin n)) :=
      ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)))
    refine ⟨sInf ((fun x ↦
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μm (μm.map (orthoProjCompl x))).toReal) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      sInf_sphere_wasserstein_orthoProjCompl_pos hp hμ, fun ν hν ↦ ?_⟩
    rw [Metric.mem_ball, TauCeti.WassersteinSpace.dist_def] at hν
    exact isProbPFrame_of_wassersteinEDist_lt_sInf_sphere hp ν.hasFiniteMoment hμ hν

end Openness

end MeasureTheory

end Papers.arxiv_2501_02602
