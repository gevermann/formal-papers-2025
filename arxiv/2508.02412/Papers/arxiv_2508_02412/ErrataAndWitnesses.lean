module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.AeMomAsymptotics
public import Papers.arxiv_2508_02412.JadeAsymptotics
public import Papers.arxiv_2508_02412.MethodOfMomentsAsymptotics
public import Papers.arxiv_2508_02412.TobiAsymptotics

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# I.I.D. Mixture Measure, Standardized Gaussian Limits, and Erratum #4 Repair

This module provides canonical i.i.d. product-space infrastructure, full-vector standardized
Gaussian limits, and the counterexamples, repair, and non-vacuity witness for Erratum #4 of Una
Radojičić, Klaus Nordhausen, and Joni Virta, *Unsupervised linear discrimination using skewness*,
`arXiv:2508.02412v1` (companion witnesses and Section 7 diagnostics appear in
`SimulationAndShortcutWitnesses`):

1. **Canonical i.i.d. product-space constructor & global population equivariance**:
   `iidMixtureMeasure`, `isProbabilityMeasure_iidMixtureMeasure`,
   `isIIDGaussianLocationMixture_iidMixtureMeasure`, and
   `aeMomPopEstimator_isPopAffineEquivariant`.
2. **Full-vector standardized Gaussian limits**: `aeMom_std_clt` for
   $\hat{\boldsymbol{\theta}}_{\mathrm{R}}$ and `unitThirdMomentEstimator_std_clt` for the
   unit-normalized third-moment whitening estimator $\hat{\mathbf{u}}_{\mathrm{R}}(\mathbf{y}) =
   \|\hat{\mathbf{c}}_3(\mathbf{y})\|^{-1}\hat{\mathbf{c}}_3(\mathbf{y})$.
3. **Erratum #4 (`\label{theo:form_of_the_limiting_cov}` & `\label{lem:auxiliary_1}`, $B \ne 0$
   vs. $B > 0$)**: explicit counterexamples `not_ae_standardized_reduction_literal_nonzero_B`
   and `not_limiting_cov_form_literal_nonzero_B` at $B < 0$, general signed repair
   `limiting_cov_form_of_affineEquivariant_nonzero_sign` ($B \ne 0$ with `B / |B|`), and
   joint non-vacuity witness `limiting_cov_form_nonvacuity`.

## Source correspondence

Formalizes global population equivariance in Section 4 (`\label{lem:ae_method_of_moments}`,
`main.tex` lines 267–269) and the counterexamples, signed repair, and non-vacuity witness for
Section 3 (`\label{theo:form_of_the_limiting_cov}`, `main.tex` lines 158–163) and Appendix A
(`\label{lem:auxiliary_1}`, `main.tex` lines 1108–1117) of `arXiv:2508.02412v1`.

## Formalization Notes

See `README.md#formalization-notes` for full details on Errata #1–#4.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Canonical I.I.D. Product Measure & Global Population Equivariance -/

section CanonicalProductAndPopAE

private lemma toEuclideanLin_ofLp_ew {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma inner_eq_dotProduct_ew {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma norm_orthogonal_ew {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖O.toEuclideanLin v‖ = ‖v‖ := by
  have hOtO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hO
  have hsq : ‖O.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_dotProduct_ew,
      inner_eq_dotProduct_ew, toEuclideanLin_ofLp_ew, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hOtO, Matrix.one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma toEuclideanLin_one_ew {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  ext i; rw [toEuclideanLin_ofLp_ew, Matrix.one_mulVec]

/-- Symmetric positive-semidefinite square root of the identity matrix. -/
theorem covSqrt_one {p : ℕ} : covSqrt (1 : Matrix (Fin p) (Fin p) ℝ) = 1 :=
  ((Matrix.PosSemidef.one.eq_covSqrt_iff Matrix.PosSemidef.one).mpr (Matrix.mul_one 1)).symm

/-- Inverse symmetric square root of the identity matrix. -/
theorem posDefInvSqrt_one {p : ℕ} : posDefInvSqrt (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  rw [posDefInvSqrt_def, covSqrt_one, inv_one]

/-- Canonical countable-product probability measure
`∏_{k ∈ ℕ} gaussianLocationMixture α₁ α₂ μ₁ μ₂ S` on trajectory space
`ℕ → EuclideanSpace ℝ (Fin p)`. -/
noncomputable def iidMixtureMeasure {p : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    Measure (ℕ → EuclideanSpace ℝ (Fin p)) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianLocationMixture α₁ α₂ μ₁ μ₂ S)

private lemma iidMixtureMeasure_def {p : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    iidMixtureMeasure α₁ α₂ μ₁ μ₂ S =
      Measure.infinitePi (fun _ : ℕ ↦ gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) := rfl

/-- `iidMixtureMeasure` is a probability measure whenever `0 ≤ α₁`, `0 ≤ α₂`, and `α₁ + α₂ = 1`. -/
theorem isProbabilityMeasure_iidMixtureMeasure {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    IsProbabilityMeasure (iidMixtureMeasure α₁ α₂ μ₁ μ₂ S) := by
  let ν := gaussianLocationMixture α₁ α₂ μ₁ μ₂ S
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum μ₁ μ₂ S
  rw [iidMixtureMeasure_def]
  infer_instance

/-- Coordinate projections `fun k ω ↦ ω k` on `iidMixtureMeasure` form an i.i.d. Gaussian location
mixture sequence without assuming any external probability space. -/
theorem isIIDGaussianLocationMixture_iidMixtureMeasure {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    IsIIDGaussianLocationMixture (iidMixtureMeasure α₁ α₂ μ₁ μ₂ S)
      α₁ α₂ μ₁ μ₂ S (fun k ω ↦ ω k) := by
  let ν := gaussianLocationMixture α₁ α₂ μ₁ μ₂ S
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum μ₁ μ₂ S
  rw [isIIDGaussianLocationMixture_iff, iidMixtureMeasure_def]
  have hindep : iIndepFun (fun (k : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin p)) ↦ ω k)
      (Measure.infinitePi (fun _ : ℕ ↦ ν)) :=
    iIndepFun_infinitePi (X := fun _ (x : EuclideanSpace ℝ (Fin p)) ↦ x) (fun _ ↦ measurable_id)
  refine ⟨hindep, fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, ?_⟩⟩
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k

/-- **Global population affine equivariance of $\boldsymbol{\theta}_{\mathrm{R}}$
(`\label{lem:ae_method_of_moments}`, `main.tex` lines 267–269)**: `aeMomPopEstimator` satisfies
`IsPopAffineEquivariant` across all probability measures with finite second moments (reducing to
`0 = 0` when `popCovMatrix μ` is singular). -/
theorem aeMomPopEstimator_isPopAffineEquivariant {p : ℕ} :
    IsPopAffineEquivariant (aeMomPopEstimator :
      Measure (EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) := by
  intro μ _ hμ A hA b
  by_cases hC : (popCovMatrix μ).PosDef
  · exact aeMomPopEstimator_affineEquivariant hμ hC hA b
  · have hC_zero : posDefInvSqrt (popCovMatrix μ) = 0 :=
      posDefInvSqrt_eq_zero_of_posSemidef_not_posDef (posSemidef_popCovMatrix μ) hC
    have hcov_aff := popCovMatrix_map_affine μ hμ A b
    have hCy_npd : ¬ (popCovMatrix (μ.map (fun x ↦ Aᵀ.toEuclideanLin x + b))).PosDef := by
      intro hCy_pd
      rw [hcov_aff] at hCy_pd
      have hA_inv_unit : IsUnit (A⁻¹)ᵀ := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, Matrix.det_nonsing_inv,
          Ring.inverse_eq_inv]
        exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).inv
      have hstar : star ((A⁻¹)ᵀ) = A⁻¹ := by
        rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
      have hAt_inv : (A⁻¹)ᵀ * Aᵀ = 1 := by
        rw [← Matrix.transpose_mul,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.transpose_one]
      have hCx_eq : popCovMatrix μ =
          (A⁻¹)ᵀ * (Aᵀ * popCovMatrix μ * A) * star ((A⁻¹)ᵀ) := by
        rw [hstar, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAt_inv, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
          Matrix.mul_one]
      exact hC (hCx_eq ▸ (Matrix.IsUnit.posDef_star_right_conjugate_iff hA_inv_unit).mpr hCy_pd)
    have hCy_zero : posDefInvSqrt (popCovMatrix (μ.map (fun x ↦ Aᵀ.toEuclideanLin x + b))) = 0 :=
      posDefInvSqrt_eq_zero_of_posSemidef_not_posDef (posSemidef_popCovMatrix _) hCy_npd
    rw [aeMomPopEstimator_def, aeMomPopEstimator_def, hC_zero, hCy_zero]
    simp

end CanonicalProductAndPopAE

/-! ### 2. Polynomial Growth Combinators & Standardized Full-Vector Gaussian Limits -/

section StandardizedFullCLT

private lemma rawSecondMomentMatrix_sub_eq_sum {p n : ℕ} (hn : (n : ℝ) ≠ 0)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (C₂ : Matrix (Fin p) (Fin p) ℝ) :
    rawSecondMomentMatrix x - C₂ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (Matrix.vecMulVec (x i).ofLp (x i).ofLp - C₂) := by
  ext r s
  rw [Matrix.sub_apply, rawSecondMomentMatrix_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]

private def HasPolyGrowth {p : ℕ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (d : ℕ) (f : EuclideanSpace ℝ (Fin p) → E) : Prop :=
  Measurable f ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖f x‖ ≤ K * (1 + ‖x‖) ^ d

private lemma HasPolyGrowth.mono {p : ℕ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : EuclideanSpace ℝ (Fin p) → E} (hf : HasPolyGrowth d₁ f) :
    HasPolyGrowth d₂ f := by
  obtain ⟨hm, K, hK, hbd⟩ := hf
  refine ⟨hm, K, hK, fun x ↦ (hbd x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) hd) hK

private lemma hasPolyGrowth_const {p : ℕ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (c : E) : HasPolyGrowth (p := p) 0 (fun _ ↦ c) :=
  ⟨measurable_const, ‖c‖, norm_nonneg c, fun _ ↦ by simp⟩

private lemma hasPolyGrowth_id {p : ℕ} :
    HasPolyGrowth 1 (fun x : EuclideanSpace ℝ (Fin p) ↦ x) :=
  ⟨measurable_id, 1, zero_le_one, fun _ ↦ by simp⟩

private lemma HasPolyGrowth.add {p : ℕ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin p) → E} (hf : HasPolyGrowth d f) (hg : HasPolyGrowth d g) :
    HasPolyGrowth d (fun x ↦ f x + g x) := by
  obtain ⟨hmf, Kf, hKf, hbf⟩ := hf
  obtain ⟨hmg, Kg, hKg, hbg⟩ := hg
  refine ⟨hmf.add hmg, Kf + Kg, add_nonneg hKf hKg, fun x ↦ ?_⟩
  calc ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ Kf * (1 + ‖x‖) ^ d + Kg * (1 + ‖x‖) ^ d := add_le_add (hbf x) (hbg x)
    _ = (Kf + Kg) * (1 + ‖x‖) ^ d := by ring

private lemma HasPolyGrowth.sub {p : ℕ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin p) → E} (hf : HasPolyGrowth d f) (hg : HasPolyGrowth d g) :
    HasPolyGrowth d (fun x ↦ f x - g x) := by
  obtain ⟨hmf, Kf, hKf, hbf⟩ := hf
  obtain ⟨hmg, Kg, hKg, hbg⟩ := hg
  refine ⟨hmf.sub hmg, Kf + Kg, add_nonneg hKf hKg, fun x ↦ ?_⟩
  calc ‖f x - g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_sub_le _ _
    _ ≤ Kf * (1 + ‖x‖) ^ d + Kg * (1 + ‖x‖) ^ d := add_le_add (hbf x) (hbg x)
    _ = (Kf + Kg) * (1 + ‖x‖) ^ d := by ring

private lemma HasPolyGrowth.smul {p d₁ d₂ : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : EuclideanSpace ℝ (Fin p) → ℝ} {f : EuclideanSpace ℝ (Fin p) → E}
    (hg : HasPolyGrowth d₁ g) (hf : HasPolyGrowth d₂ f) :
    HasPolyGrowth (d₁ + d₂) (fun x ↦ g x • f x) := by
  obtain ⟨hmg, Kg, hKg, hbg⟩ := hg
  obtain ⟨hmf, Kf, hKf, hbf⟩ := hf
  refine ⟨hmg.smul hmf, Kg * Kf, mul_nonneg hKg hKf, fun x ↦ ?_⟩
  rw [norm_smul]
  calc ‖g x‖ * ‖f x‖ ≤ (Kg * (1 + ‖x‖) ^ d₁) * (Kf * (1 + ‖x‖) ^ d₂) :=
        mul_le_mul (hbg x) (hbf x) (norm_nonneg _) (by positivity)
    _ = (Kg * Kf) * (1 + ‖x‖) ^ (d₁ + d₂) := by rw [pow_add]; ring

private lemma HasPolyGrowth.matrix_apply {p q d : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} (hf : HasPolyGrowth d f) :
    HasPolyGrowth d (fun x ↦ M.toEuclideanLin (f x)) := by
  obtain ⟨hmf, Kf, hKf, hbf⟩ := hf
  let clm := M.toEuclideanLin.toContinuousLinearMap
  refine ⟨clm.measurable.comp hmf, ‖clm‖ * Kf, mul_nonneg (norm_nonneg clm) hKf, fun x ↦ ?_⟩
  calc ‖M.toEuclideanLin (f x)‖ ≤ ‖clm‖ * ‖f x‖ := clm.le_opNorm (f x)
    _ ≤ ‖clm‖ * (Kf * (1 + ‖x‖) ^ d) := mul_le_mul_of_nonneg_left (hbf x) (norm_nonneg clm)
    _ = (‖clm‖ * Kf) * (1 + ‖x‖) ^ d := by ring

private lemma HasPolyGrowth.inner {p d₁ d₂ : ℕ}
    {f g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf : HasPolyGrowth d₁ f) (hg : HasPolyGrowth d₂ g) :
    HasPolyGrowth (d₁ + d₂) (fun x ↦ ⟪f x, g x⟫) := by
  obtain ⟨hmf, Kf, hKf, hbf⟩ := hf
  obtain ⟨hmg, Kg, hKg, hbg⟩ := hg
  have hm : Measurable (fun x ↦ ⟪f x, g x⟫) := by
    have heq : (fun x ↦ ⟪f x, g x⟫) = fun x ↦ ∑ i : Fin p, (f x).ofLp i * (g x).ofLp i := by
      ext x; simp [PiLp.inner_apply, mul_comm]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hmf)).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hmg))
  refine ⟨hm, Kf * Kg, mul_nonneg hKf hKg, fun x ↦ ?_⟩
  rw [Real.norm_eq_abs]
  calc |⟪f x, g x⟫| ≤ ‖f x‖ * ‖g x‖ := abs_real_inner_le_norm _ _
    _ ≤ (Kf * (1 + ‖x‖) ^ d₁) * (Kg * (1 + ‖x‖) ^ d₂) :=
        mul_le_mul (hbf x) (hbg x) (norm_nonneg _) (by positivity)
    _ = (Kf * Kg) * (1 + ‖x‖) ^ (d₁ + d₂) := by rw [pow_add]; ring

private lemma hasPolyGrowth_coord {p : ℕ} (r : Fin p) :
    HasPolyGrowth 1 (fun x : EuclideanSpace ℝ (Fin p) ↦ x.ofLp r) :=
  ⟨(EuclideanSpace.proj (𝕜 := ℝ) r).measurable, 1, zero_le_one, fun x ↦ by
    rw [pow_one, one_mul]
    exact (PiLp.norm_apply_le x r).trans (le_add_of_nonneg_left zero_le_one)⟩

private lemma hasPolyGrowth_sum {p d : ℕ} {ι : Type*} (s : Finset ι)
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {f : ι → EuclideanSpace ℝ (Fin p) → E} (hf : ∀ i ∈ s, HasPolyGrowth d (f i)) :
    HasPolyGrowth d (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (hasPolyGrowth_const (p := p) (0 : E)).mono (Nat.zero_le d)
  | insert a s' ha ih =>
      simpa only [Finset.sum_insert ha] using
        (hf a (Finset.mem_insert_self a s')).add
          (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma hasPolyGrowth_sylvester_apply {p : ℕ}
    (L : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ)
    (C₂ : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    HasPolyGrowth 2 (fun x : EuclideanSpace ℝ (Fin p) ↦
      (L (Matrix.vecMulVec x.ofLp x.ofLp - C₂)).toEuclideanLin v) := by
  let E : Fin p → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun r s ↦ Matrix.of fun i j ↦ if r = i ∧ s = j then 1 else 0
  have hM_eq (M : Matrix (Fin p) (Fin p) ℝ) :
      M = ∑ r : Fin p, ∑ s : Fin p, M r s • E r s := by
    ext i j
    rw [Matrix.sum_apply, Fintype.sum_eq_single i, Matrix.sum_apply, Fintype.sum_eq_single j]
    · simp [E]
    · intro s hs; simp [E, hs]
    · intro r hr; rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun s _ ↦ by simp [E, hr]
  have hfn_eq : (fun x : EuclideanSpace ℝ (Fin p) ↦
        (L (Matrix.vecMulVec x.ofLp x.ofLp - C₂)).toEuclideanLin v) =
      fun x ↦ ∑ r : Fin p, ∑ s : Fin p,
        (x.ofLp r * x.ofLp s - C₂ r s) • ((L (E r s)).toEuclideanLin v) := by
    funext x
    conv_lhs => rw [hM_eq (Matrix.vecMulVec x.ofLp x.ofLp - C₂)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply]
  rw [hfn_eq]
  refine hasPolyGrowth_sum Finset.univ fun r _ ↦ hasPolyGrowth_sum Finset.univ fun s _ ↦ ?_
  have hprod : HasPolyGrowth 2 (fun x : EuclideanSpace ℝ (Fin p) ↦ x.ofLp r * x.ofLp s) := by
    simpa only [smul_eq_mul] using (hasPolyGrowth_coord r).smul (hasPolyGrowth_coord s)
  have hdiff : HasPolyGrowth 2
      (fun x : EuclideanSpace ℝ (Fin p) ↦ x.ofLp r * x.ofLp s - C₂ r s) :=
    hprod.sub ((hasPolyGrowth_const (p := p) (C₂ r s)).mono (by omega))
  exact hdiff.smul (hasPolyGrowth_const (p := p) ((L (E r s)).toEuclideanLin v))

private lemma eq_zero_of_const_littleO_ew {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E]
    {c : E} (hc : IsLittleOInProb (fun _ : ℕ ↦ P) (fun (_ : ℕ) (_ : Ω) ↦ c)) :
    c = 0 := by
  by_contra hc0
  have hlim := (isLittleOInProb_def _ _).mp hc ‖c‖ (norm_pos_iff.mpr hc0)
  have h1 : (fun _ : ℕ ↦ P.real {ω : Ω | ‖c‖ ≤ ‖c‖}) = fun _ ↦ (1 : ℝ) := by
    ext n; have hs : {ω : Ω | ‖c‖ ≤ ‖c‖} = Set.univ := by ext; simp
    rw [hs, probReal_univ]
  rw [h1] at hlim
  linarith [tendsto_nhds_unique tendsto_const_nhds hlim]

private lemma clt_of_sqrt_iid_linearization {p d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z)
    {T : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hT_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦ Real.sqrt n • T n ω) P)
    (hT_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun (n : ℕ) ω ↦ Real.sqrt n • T n ω))
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} (hF : HasPolyGrowth d F)
    (hlin : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦
        Real.sqrt n • T n ω - Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, F (z i.1 ω)))) :
    ∃ Λ : Matrix (Fin p) (Fin p) ℝ, Λ.PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n • T n ω)
        atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Λ) := by
  obtain ⟨hF_meas, K, _, hF_bd⟩ := hF
  let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  have : IsProbabilityMeasure μ_z :=
    isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m) (α₁ • m) 1
  have hF_mem := memLp_of_norm_le_pow_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1 2
    hF_meas hF_bd
  have hpsd : (TauCeti.covMatrix (μ_z.map F)).PosSemidef := posSemidef_covMatrix_map hF_mem
  have hclt := iid_mixture_sample_avg_clt hα₁ hα₂ hsum m hz F hF_meas hF_bd
  dsimp only at hclt
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hT_o : IsLittleOInProb (fun _ : ℕ ↦ P) T :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hT_O
  have hlin_smul : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦ Real.sqrt n • (T n ω - (n : ℝ)⁻¹ • ∑ i : Fin n, F (z i.1 ω))) :=
    hlin.congr_eventually (Eventually.of_forall fun _ _ ↦ (smul_sub _ _ _).symm)
  have hdiff_o : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ T n ω - (n : ℝ)⁻¹ • ∑ i : Fin n, F (z i.1 ω)) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr
      (IsBigOInProb.of_isLittleOInProb hlin_smul)
  have hS_o : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, F (z i.1 ω) - ∫ y, F y ∂μ_z) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr
      (IsBigOInProb.of_tendstoInDistribution hclt)
  have hmean0 : ∫ y, F y ∂μ_z = 0 := by
    have hc_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun (_ : ℕ) (_ : Ω) ↦ -(∫ y, F y ∂μ_z)) := by
      refine ((hdiff_o.add hS_o).sub hT_o).congr_eventually
        ((eventually_ge_atTop 1).mono fun _ _ _ ↦ by abel)
    exact neg_eq_zero.mp (eq_zero_of_const_littleO_ew hc_o)
  change ∫ y, F y ∂(gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1) = 0 at hmean0
  rw [hmean0] at hclt
  have hclt0 : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, F (z i.1 ω)))
      atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 (TauCeti.covMatrix (μ_z.map F))) := by
    simpa only [sub_zero] using hclt
  exact ⟨TauCeti.covMatrix (μ_z.map F), hpsd,
    TendstoInDistribution.of_isLittleOInProb_sub hclt0 hT_meas hlin⟩

/-- Unfolding `sampleThirdMomentVec (whitenSample x)` via `rawSampleThirdMat`. -/
theorem sampleThirdMomentVec_whitenSample_eq_raw {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleThirdMomentVec (whitenSample x) =
      (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin
        (rawSampleThirdMat x (posDefInvSqrt (sampleCovMatrix x) ^ 2)) := by
  rw [whitenSample_def, sampleThirdMomentVec_def, rawSampleThirdMat_def]
  set A := posDefInvSqrt (sampleCovMatrix x)
  have hA_symm : A.IsSymm := isSymm_posDefInvSqrt_of_posSemidef
  have hn₀ : sampleMeanVec (fun i ↦ A.toEuclideanLin (x i - sampleMeanVec x)) = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [sampleMeanVec_def]
    · have hsum_x : ∑ i : Fin n, (x i - sampleMeanVec x) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ n, sampleMeanVec_def, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul, sub_self]
      rw [sampleMeanVec_def, ← map_sum, hsum_x, map_zero, smul_zero]
  have hnorm (i : Fin n) :
      ‖A.toEuclideanLin (x i - sampleMeanVec x) -
          sampleMeanVec (fun j ↦ A.toEuclideanLin (x j - sampleMeanVec x))‖ ^ 2 =
        (x i - sampleMeanVec x).ofLp ⬝ᵥ ((A ^ 2) *ᵥ (x i - sampleMeanVec x).ofLp) := by
    rw [hn₀, sub_zero, ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, hA_symm.eq,
      ← toEuclideanLin_mul_apply, ← sq, inner_eq_dotProduct_ew, toEuclideanLin_ofLp_ew]
  change (n : ℝ)⁻¹ • ∑ i : Fin n,
    ‖A.toEuclideanLin (x i - sampleMeanVec x) -
        sampleMeanVec (fun j ↦ A.toEuclideanLin (x j - sampleMeanVec x))‖ ^ 2 •
      (A.toEuclideanLin (x i - sampleMeanVec x) -
        sampleMeanVec (fun j ↦ A.toEuclideanLin (x j - sampleMeanVec x))) = _
  simp_rw [hnorm, hn₀, sub_zero]
  rw [map_smul, map_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm

/-- **Full-vector standardized Gaussian limit of `aeMomSampleEstimator`**: under the standardized
two-component Gaussian location mixture, $\sqrt{n}(\hat{\boldsymbol{\theta}}_{\mathrm{R}}
(\mathbf{z}_i) - H \mathbf{m}) \rightsquigarrow \mathcal{N}_p(\mathbf{0}, \boldsymbol{\Lambda}_z)$
for a positive-semidefinite covariance matrix $\boldsymbol{\Lambda}_z$. -/
theorem aeMom_std_clt {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (Real.sqrt (1 + β * τ))⁻¹
    let H := β * γ * Δ ^ 4 * τ
    ∃ Λ_z : Matrix (Fin p) (Fin p) ℝ, Λ_z.PosSemidef ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt n •
          (aeMomSampleEstimator (fun i : Fin n ↦ z i.1 ω) - H • m))
        atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Λ_z) := by
  dsimp only
  obtain ⟨_, hz_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz
  set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂
  set τ := ‖m‖ ^ 2
  set Δ := (Real.sqrt (1 + β * τ))⁻¹
  set H := β * γ * Δ ^ 4 * τ
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  set C₂ := popCovMatrix μ_z
  set A₀ := posDefInvSqrt C₂
  set c₃_raw : EuclideanSpace ℝ (Fin p) := (β * γ * (Δ ^ 2 * ‖m‖ ^ 2)) • m
  set zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
  set A₂_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ posDefInvSqrt (sampleCovMatrix (zFin n ω)) ^ 2
  set r_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ rawSampleThirdMat (zFin n ω) (A₂_hat n ω)
  have hβ : 0 ≤ β := mul_nonneg hα₁ hα₂
  have hC₂_eq : C₂ = (1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp :=
    cov_x hα₁ hα₂ hsum m Matrix.PosSemidef.one
  have hA₀2_c₃ : (A₀ ^ 2).toEuclideanLin c₃_raw = H • m := by
    have hAm : A₀.toEuclideanLin m = Δ • m := by
      rw [show A₀ = posDefInvSqrt C₂ from rfl, hC₂_eq]
      exact toEuclideanLin_posDefInvSqrt_one_add_smul_vecMulVec_self m hβ
    dsimp only [c₃_raw, H, τ]
    rw [map_smul, pow_two A₀, toEuclideanLin_mul_apply, hAm, map_smul, hAm, smul_smul, smul_smul]
    congr 1; ring
  have ⟨hr_lin, hr_bigO⟩ := rawSampleThirdMat_linearization hα₁ hα₂ hsum m hz
  have hA2 := posDefInvSqrt_sq_std_linearization hα₁ hα₂ hsum m hz
  have hA2_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ A₂_hat n ω - A₀ ^ 2) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hA2.2
  have hbigO := (aeMom_std_linearization hα₁ hα₂ hsum hm hz).1
  have herr_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (A₂_hat n ω - A₀ ^ 2).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw))) :=
    ((isLittleOInProb_norm_iff.mpr hA2_o).mul_of_isBigOInProb
      (isBigOInProb_norm_iff.mpr hr_bigO)).of_norm_le zero_le_one
        (Eventually.of_forall fun _ _ ↦ by
          rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact norm_toEuclideanLin_le _ _)
  have hlin1 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (A₀ ^ 2).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw)) -
        (A₀ ^ 2).toEuclideanLin (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
            ((z i.1 ω).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (z i.1 ω).ofLp)) • z i.1 ω - c₃_raw) -
          ((p : ℝ) + 2) • (Real.sqrt n • sampleMeanVec (zFin n ω)) +
          (β * γ) • (((sylvesterLinA2 A₀ Δ (Real.sqrt n •
            (rawSecondMomentMatrix (zFin n ω) - C₂)) *ᵥ m.ofLp) ⬝ᵥ m.ofLp) • m))) := by
    refine (hr_lin.of_norm_le (norm_nonneg (A₀ ^ 2))
      (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)).congr_eventually
      (Eventually.of_forall fun _ _ ↦ by rw [map_sub])
  have hlin2 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (Real.sqrt n • (A₂_hat n ω - A₀ ^ 2)).toEuclideanLin c₃_raw -
        (sylvesterLinA2 A₀ Δ (Real.sqrt n •
          (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin c₃_raw) :=
    (isLittleOInProb_toEuclideanLin c₃_raw hA2.1).congr_eventually
      (Eventually.of_forall fun _ _ ↦ by rw [map_sub, LinearMap.sub_apply])
  let L_s2 := sylvesterLinA2 A₀ Δ
  let F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦
    (A₀ ^ 2).toEuclideanLin (((⟪y, (A₀ ^ 2).toEuclideanLin y⟫ • y - c₃_raw) -
      ((p : ℝ) + 2) • y) +
      (β * γ) • (⟪(L_s2 (Matrix.vecMulVec y.ofLp y.ofLp - C₂)).toEuclideanLin m, m⟫ • m)) +
      (L_s2 (Matrix.vecMulVec y.ofLp y.ofLp - C₂)).toEuclideanLin c₃_raw
  have hF_pg : HasPolyGrowth 3 F := by
    have ht1 : HasPolyGrowth 3 (fun y : EuclideanSpace ℝ (Fin p) ↦
        ⟪y, (A₀ ^ 2).toEuclideanLin y⟫ • y) :=
      (hasPolyGrowth_id.inner (hasPolyGrowth_id.matrix_apply (A₀ ^ 2))).smul hasPolyGrowth_id
    have ht2 : HasPolyGrowth 3 (fun _ : EuclideanSpace ℝ (Fin p) ↦ c₃_raw) :=
      (hasPolyGrowth_const c₃_raw).mono (by omega)
    have ht3 : HasPolyGrowth 3 (fun y : EuclideanSpace ℝ (Fin p) ↦ ((p : ℝ) + 2) • y) :=
      ((hasPolyGrowth_const ((p : ℝ) + 2)).smul hasPolyGrowth_id).mono (by omega)
    have hs1 : HasPolyGrowth 2 (fun y : EuclideanSpace ℝ (Fin p) ↦
        ⟪(L_s2 (Matrix.vecMulVec y.ofLp y.ofLp - C₂)).toEuclideanLin m, m⟫) :=
      (hasPolyGrowth_sylvester_apply L_s2 C₂ m).inner (hasPolyGrowth_const m)
    have ht4 : HasPolyGrowth 3 (fun y : EuclideanSpace ℝ (Fin p) ↦
        (β * γ) • (⟪(L_s2 (Matrix.vecMulVec y.ofLp y.ofLp - C₂)).toEuclideanLin m, m⟫ • m)) :=
      ((hasPolyGrowth_const (β * γ)).smul (hs1.smul (hasPolyGrowth_const m))).mono (by omega)
    have ht5 : HasPolyGrowth 3 (fun y : EuclideanSpace ℝ (Fin p) ↦
        (L_s2 (Matrix.vecMulVec y.ofLp y.ofLp - C₂)).toEuclideanLin c₃_raw) :=
      (hasPolyGrowth_sylvester_apply L_s2 C₂ c₃_raw).mono (by omega)
    exact ((((ht1.sub ht2).sub ht3).add ht4).matrix_apply (A₀ ^ 2)).add ht5
  have hT_meas (n : ℕ) : AEMeasurable
      (fun ω ↦ Real.sqrt n • (aeMomSampleEstimator (zFin n ω) - H • m)) P :=
    ((measurable_aeMomSampleEstimator.sub measurable_const).const_smul
      (Real.sqrt n)).comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun i ↦ (hz_law i.1).aemeasurable)
  have hlin_tot : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (aeMomSampleEstimator (zFin n ω) - H • m) -
        Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, F (z i.1 ω))) := by
    refine ((herr_o.add hlin1).add hlin2).congr_eventually
      ((eventually_ge_atTop 1).mono fun n hn ω ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsplit : Real.sqrt n • (aeMomSampleEstimator (zFin n ω) - H • m) =
        (A₂_hat n ω - A₀ ^ 2).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw)) +
          (A₀ ^ 2).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw)) +
          (Real.sqrt n • (A₂_hat n ω - A₀ ^ 2)).toEuclideanLin c₃_raw := by
      rw [aeMom_whiten_unfold_formula (zFin n ω), ← hA₀2_c₃]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toEuclideanLin_ofLp_ew,
        WithLp.ofLp_smul, WithLp.ofLp_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, r_hat,
        A₂_hat, rawSampleThirdMat_def]
      ring
    have hraw_diff : Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂) =
        Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (Matrix.vecMulVec (z i.1 ω).ofLp (z i.1 ω).ofLp - C₂)) := by
      rw [rawSecondMomentMatrix_sub_eq_sum hn_ne]
    have hL_sum (M_sum : Fin n → Matrix (Fin p) (Fin p) ℝ) :
        L_s2 (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, M_sum i)) =
          Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, L_s2 (M_sum i)) := by
      rw [map_smul, map_smul, map_sum]
    have hsum_F : Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, F (z i.1 ω)) =
        (A₀ ^ 2).toEuclideanLin (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
            ((z i.1 ω).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (z i.1 ω).ofLp)) • z i.1 ω - c₃_raw) -
          ((p : ℝ) + 2) • (Real.sqrt n • sampleMeanVec (zFin n ω)) +
          (β * γ) • (((L_s2 (Real.sqrt n •
            (rawSecondMomentMatrix (zFin n ω) - C₂)) *ᵥ m.ofLp) ⬝ᵥ m.ofLp) • m)) +
        (L_s2 (Real.sqrt n •
          (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin c₃_raw := by
      have hf1 (y : EuclideanSpace ℝ (Fin p)) :
          ⟪y, (A₀ ^ 2).toEuclideanLin y⟫ = y.ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ y.ofLp) := by
        rw [inner_eq_dotProduct_ew, toEuclideanLin_ofLp_ew]
      have hf2 (M : Matrix (Fin p) (Fin p) ℝ) :
          ⟪(L_s2 M).toEuclideanLin m, m⟫ = ((L_s2 M) *ᵥ m.ofLp) ⬝ᵥ m.ofLp := by
        rw [inner_eq_dotProduct_ew, toEuclideanLin_ofLp_ew]
      dsimp only [F]
      simp_rw [hf1, hf2]
      rw [hraw_diff, hL_sum, Finset.sum_add_distrib, smul_add, smul_add,
        ← map_sum (A₀ ^ 2).toEuclideanLin, ← map_smul (A₀ ^ 2).toEuclideanLin,
        ← map_smul (A₀ ^ 2).toEuclideanLin]
      congr 1
      · congr 1
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n, ← Finset.smul_sum,
          sampleMeanVec_def, zFin]
        rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, smul_dotProduct,
          smul_dotProduct, sum_dotProduct, ← Finset.sum_smul]
        ext r
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hn_ne]
      · ext r
        simp only [toEuclideanLin_ofLp_ew, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply,
          Matrix.sum_mulVec, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [hsplit, hsum_F]
    abel
  exact clt_of_sqrt_iid_linearization hα₁ hα₂ hsum m hz hT_meas hbigO hF_pg hlin_tot

/-- Unit-normalized sample third central moment $\hat{\mathbf{u}}_{\mathrm{R}}(\mathbf{y}) :=
\|\hat{\mathbf{c}}_3(\mathbf{y})\|^{-1}\hat{\mathbf{c}}_3(\mathbf{y})$. -/
@[expose] noncomputable def unitThirdMomentEstimator {p n : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  ‖sampleThirdMomentVec y‖⁻¹ • sampleThirdMomentVec y

/-- Borel measurability of `unitThirdMomentEstimator`. -/
theorem measurable_unitThirdMomentEstimator {p n : ℕ} :
    Measurable (unitThirdMomentEstimator :
      (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) :=
  ((continuous_norm.measurable.comp measurable_sampleThirdMomentVec).inv).smul
    measurable_sampleThirdMomentVec

/-- Orthogonal equivariance of `unitThirdMomentEstimator`. -/
theorem unitThirdMomentEstimator_isSampleOrthEquivariant {p n : ℕ} :
    IsSampleOrthEquivariant (unitThirdMomentEstimator :
      (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) := by
  intro y O hO
  dsimp only [unitThirdMomentEstimator]
  rw [sampleThirdMomentVec_orthogonal y hO, norm_orthogonal_ew hO, map_smul]

/-- **Standardized `O_P(1)` rate and full-vector Gaussian limit for `whiteningEstimator
unitThirdMomentEstimator`**: when $0 < \alpha_2 < \alpha_1$ and $\mathbf{m} \ne \mathbf{0}$,
$\sqrt{n}(\hat{\mathbf{u}}_{\mathrm{R}}(\hat{\mathbf{z}}_w) - \mathbf{m}/\|\mathbf{m}\|) = O_P(1)$
and $\sqrt{n}(\mathrm{whiteningEstimator}(\hat{\mathbf{u}}_{\mathrm{R}})(\mathbf{z}_i) -
((1 + \beta\tau)^{1/2}\|\mathbf{m}\|)^{-1}\mathbf{m})$ converges in distribution to a centered
multivariate Gaussian. -/
theorem unitThirdMomentEstimator_std_clt {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let β := mixtureBeta α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (Real.sqrt (1 + β * τ))⁻¹
    let H_u := Δ * ‖m‖⁻¹
    IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n •
        (unitThirdMomentEstimator (whitenSample (fun i : Fin n ↦ z i.1 ω)) - ‖m‖⁻¹ • m)) ∧
      ∃ Λ_z : Matrix (Fin p) (Fin p) ℝ, Λ_z.PosSemidef ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ Real.sqrt n •
            (whiteningEstimator unitThirdMomentEstimator (fun i : Fin n ↦ z i.1 ω) - H_u • m))
          atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Λ_z) := by
  dsimp only
  have hα₁ : 0 ≤ α₁ := (hα₂.trans hα).le
  obtain ⟨_, hz_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz
  set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂
  set τ := ‖m‖ ^ 2
  set Δ := (Real.sqrt (1 + β * τ))⁻¹
  set w : EuclideanSpace ℝ (Fin p) := ‖m‖⁻¹ • m
  set B_w : ℝ := β * γ * Δ ^ 3 * τ
  set H_u : ℝ := Δ * ‖m‖⁻¹
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  set C₂ := popCovMatrix μ_z
  set A₀ := posDefInvSqrt C₂
  set c₃_raw : EuclideanSpace ℝ (Fin p) := (β * γ * (Δ ^ 2 * ‖m‖ ^ 2)) • m
  set zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
  set A_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ posDefInvSqrt (sampleCovMatrix (zFin n ω))
  set r_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ rawSampleThirdMat (zFin n ω) (A_hat n ω ^ 2)
  set c₃_w : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ sampleThirdMomentVec (whitenSample (zFin n ω))
  set u_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ unitThirdMomentEstimator (whitenSample (zFin n ω))
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have hβ_pos : 0 < β := mixtureBeta_pos hα₂ hα
  have hγ_pos : 0 < γ := mixtureGamma_pos hα
  have hτ_pos : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hΔ_pos : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hBw_pos : 0 < B_w := by dsimp only [B_w]; positivity
  have hC₂_eq : C₂ = (1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp :=
    cov_x hα₁ hα₂.le hsum m Matrix.PosSemidef.one
  have hAm : A₀.toEuclideanLin m = Δ • m := by
    rw [show A₀ = posDefInvSqrt C₂ from rfl, hC₂_eq]
    exact toEuclideanLin_posDefInvSqrt_one_add_smul_vecMulVec_self m hβ_pos.le
  have hA₀_c₃ : A₀.toEuclideanLin c₃_raw = B_w • m := by
    dsimp only [c₃_raw, B_w, τ]; rw [map_smul, hAm, smul_smul]; congr 1; ring
  have hA₀_w : A₀.toEuclideanLin w = H_u • m := by
    dsimp only [w, H_u]; rw [map_smul, hAm, smul_smul, mul_comm]
  have ⟨hr_lin, hr_bigO⟩ := rawSampleThirdMat_linearization hα₁ hα₂.le hsum m hz
  have hA := posDefInvSqrt_std_linearization hα₁ hα₂.le hsum m hz
  have hr_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hA_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ A_hat n ω - A₀) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr_sqrt hA.2
  have hA_bigO := isBigOInProb_const_add_of_isLittleOInProb hA_o
  have hc3w_split (n : ℕ) (ω : Ω) :
      Real.sqrt n • (c₃_w n ω - B_w • m) =
        (A_hat n ω - A₀).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw)) +
          A₀.toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw)) +
          (Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin c₃_raw := by
    dsimp only [c₃_w, r_hat, A_hat]
    rw [sampleThirdMomentVec_whitenSample_eq_raw (zFin n ω), ← hA₀_c₃]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toEuclideanLin_ofLp_ew,
      WithLp.ofLp_smul, WithLp.ofLp_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
      Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc3w_err_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (A_hat n ω - A₀).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw))) :=
    ((isLittleOInProb_norm_iff.mpr hA_o).mul_of_isBigOInProb
      (isBigOInProb_norm_iff.mpr hr_bigO)).of_norm_le zero_le_one
        (Eventually.of_forall fun _ _ ↦ by
          rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact norm_toEuclideanLin_le _ _)
  have hc3w_bigO : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (c₃_w n ω - B_w • m)) := by
    have ht1 := IsBigOInProb.of_isLittleOInProb hc3w_err_o
    have ht2 : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        A₀.toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw))) :=
      hr_bigO.of_norm_le (norm_nonneg A₀)
        (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)
    have ht3 := isBigOInProb_toEuclideanLin c₃_raw hA.2
    exact ((ht1.add ht2).add ht3).congr_ae_eventually
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ (hc3w_split n ω).symm)
  have hu_lin := isLittleOInProb_sqrt_norm_inv_smul_sub hm hBw_pos hc3w_bigO
  set Qm : Matrix (Fin p) (Fin p) ℝ :=
    (1 : Matrix (Fin p) (Fin p) ℝ) - (‖m‖ ^ 2)⁻¹ • Matrix.vecMulVec m.ofLp m.ofLp
  have hu_bigO : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (u_hat n ω - w)) := by
    have hQ_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (B_w * ‖m‖)⁻¹ • Qm.toEuclideanLin (Real.sqrt n • (c₃_w n ω - B_w • m))) :=
      (hc3w_bigO.of_norm_le (norm_nonneg Qm)
        (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)).const_smul (B_w * ‖m‖)⁻¹
    exact ((IsBigOInProb.of_isLittleOInProb hu_lin).add hQ_O).congr_ae_eventually
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
  refine ⟨hu_bigO, ?_⟩
  have hu_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ u_hat n ω - w) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr_sqrt hu_bigO
  have hθ_split (n : ℕ) (ω : Ω) :
      Real.sqrt n • (whiteningEstimator unitThirdMomentEstimator (zFin n ω) - H_u • m) =
        (A_hat n ω - A₀).toEuclideanLin (Real.sqrt n • (u_hat n ω - w)) +
          A₀.toEuclideanLin (Real.sqrt n • (u_hat n ω - w)) +
          (Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin w := by
    rw [whiteningEstimator_def, ← hA₀_w]
    ext i
    simp only [u_hat, whitenSample_def, zFin, A_hat, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, toEuclideanLin_ofLp_ew, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hθ_err_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (A_hat n ω - A₀).toEuclideanLin (Real.sqrt n • (u_hat n ω - w))) :=
    ((isLittleOInProb_norm_iff.mpr hA_o).mul_of_isBigOInProb
      (isBigOInProb_norm_iff.mpr hu_bigO)).of_norm_le zero_le_one
        (Eventually.of_forall fun _ _ ↦ by
          rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact norm_toEuclideanLin_le _ _)
  have hθ_bigO : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (whiteningEstimator unitThirdMomentEstimator (zFin n ω) - H_u • m)) := by
    have ht1 := IsBigOInProb.of_isLittleOInProb hθ_err_o
    have ht2 : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        A₀.toEuclideanLin (Real.sqrt n • (u_hat n ω - w))) :=
      hu_bigO.of_norm_le (norm_nonneg A₀)
        (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)
    have ht3 := isBigOInProb_toEuclideanLin w hA.2
    exact ((ht1.add ht2).add ht3).congr_ae_eventually
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ (hθ_split n ω).symm)
  let L_s1 := sylvesterLinA A₀ Δ
  let L_s2 := sylvesterLinA2 A₀ Δ
  let F_w : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦
    A₀.toEuclideanLin (((⟪y, (A₀ ^ 2).toEuclideanLin y⟫ • y - c₃_raw) -
      ((p : ℝ) + 2) • y) +
      (β * γ) • (⟪(L_s2 (Matrix.vecMulVec y.ofLp y.ofLp - C₂)).toEuclideanLin m, m⟫ • m)) +
      (L_s1 (Matrix.vecMulVec y.ofLp y.ofLp - C₂)).toEuclideanLin c₃_raw
  let F_tot : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦
    A₀.toEuclideanLin ((B_w * ‖m‖)⁻¹ • Qm.toEuclideanLin (F_w y)) +
      (L_s1 (Matrix.vecMulVec y.ofLp y.ofLp - C₂)).toEuclideanLin w
  have hFw_pg : HasPolyGrowth 3 F_w := by
    have ht1 : HasPolyGrowth 3 (fun y : EuclideanSpace ℝ (Fin p) ↦
        ⟪y, (A₀ ^ 2).toEuclideanLin y⟫ • y) :=
      (hasPolyGrowth_id.inner (hasPolyGrowth_id.matrix_apply (A₀ ^ 2))).smul hasPolyGrowth_id
    have ht2 : HasPolyGrowth 3 (fun _ : EuclideanSpace ℝ (Fin p) ↦ c₃_raw) :=
      (hasPolyGrowth_const (p := p) c₃_raw).mono (by omega)
    have ht3 : HasPolyGrowth 3 (fun y : EuclideanSpace ℝ (Fin p) ↦ ((p : ℝ) + 2) • y) :=
      ((hasPolyGrowth_const (p := p) ((p : ℝ) + 2)).smul hasPolyGrowth_id).mono (by omega)
    have hs1 : HasPolyGrowth 2 (fun y : EuclideanSpace ℝ (Fin p) ↦
        ⟪(L_s2 (Matrix.vecMulVec y.ofLp y.ofLp - C₂)).toEuclideanLin m, m⟫) :=
      (hasPolyGrowth_sylvester_apply L_s2 C₂ m).inner (hasPolyGrowth_const (p := p) m)
    have ht4 : HasPolyGrowth 3 (fun y : EuclideanSpace ℝ (Fin p) ↦
        (β * γ) • (⟪(L_s2 (Matrix.vecMulVec y.ofLp y.ofLp - C₂)).toEuclideanLin m, m⟫ • m)) :=
      ((hasPolyGrowth_const (p := p) (β * γ)).smul
        (hs1.smul (hasPolyGrowth_const (p := p) m))).mono (by omega)
    have ht5 : HasPolyGrowth 3 (fun y : EuclideanSpace ℝ (Fin p) ↦
        (L_s1 (Matrix.vecMulVec y.ofLp y.ofLp - C₂)).toEuclideanLin c₃_raw) :=
      (hasPolyGrowth_sylvester_apply L_s1 C₂ c₃_raw).mono (by omega)
    exact ((((ht1.sub ht2).sub ht3).add ht4).matrix_apply A₀).add ht5
  have hFtot_pg : HasPolyGrowth 3 F_tot := by
    have hu_pg : HasPolyGrowth 3 (fun y ↦
        A₀.toEuclideanLin ((B_w * ‖m‖)⁻¹ • Qm.toEuclideanLin (F_w y))) :=
      ((hasPolyGrowth_const (p := p) (B_w * ‖m‖)⁻¹).smul (hFw_pg.matrix_apply Qm)).matrix_apply A₀
    exact hu_pg.add ((hasPolyGrowth_sylvester_apply L_s1 C₂ w).mono (by omega))
  have hc3w_lin : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (c₃_w n ω - B_w • m) -
        Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, F_w (z i.1 ω))) := by
    have hl1 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        A₀.toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw)) -
          A₀.toEuclideanLin (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
              ((z i.1 ω).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (z i.1 ω).ofLp)) • z i.1 ω - c₃_raw) -
            ((p : ℝ) + 2) • (Real.sqrt n • sampleMeanVec (zFin n ω)) +
            (β * γ) • (((L_s2 (Real.sqrt n •
              (rawSecondMomentMatrix (zFin n ω) - C₂)) *ᵥ m.ofLp) ⬝ᵥ m.ofLp) • m))) :=
      (hr_lin.of_norm_le (norm_nonneg A₀)
        (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)).congr_eventually
        (Eventually.of_forall fun _ _ ↦ by rw [map_sub])
    have hl2 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin c₃_raw -
          (L_s1 (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin c₃_raw) :=
      (isLittleOInProb_toEuclideanLin c₃_raw hA.1).congr_eventually
        (Eventually.of_forall fun _ _ ↦ by rw [map_sub, LinearMap.sub_apply])
    refine ((hc3w_err_o.add hl1).add hl2).congr_eventually
      ((eventually_ge_atTop 1).mono fun n hn ω ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hraw_diff : Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂) =
        Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (Matrix.vecMulVec (z i.1 ω).ofLp (z i.1 ω).ofLp - C₂)) := by
      rw [rawSecondMomentMatrix_sub_eq_sum hn_ne]
    have hsum_Fw : Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, F_w (z i.1 ω)) =
        A₀.toEuclideanLin (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
            ((z i.1 ω).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (z i.1 ω).ofLp)) • z i.1 ω - c₃_raw) -
          ((p : ℝ) + 2) • (Real.sqrt n • sampleMeanVec (zFin n ω)) +
          (β * γ) • (((L_s2 (Real.sqrt n •
            (rawSecondMomentMatrix (zFin n ω) - C₂)) *ᵥ m.ofLp) ⬝ᵥ m.ofLp) • m)) +
        (L_s1 (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin c₃_raw := by
      have hf1 (y : EuclideanSpace ℝ (Fin p)) :
          ⟪y, (A₀ ^ 2).toEuclideanLin y⟫ = y.ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ y.ofLp) := by
        rw [inner_eq_dotProduct_ew, toEuclideanLin_ofLp_ew]
      have hf2 (M : Matrix (Fin p) (Fin p) ℝ) :
          ⟪(L_s2 M).toEuclideanLin m, m⟫ = ((L_s2 M) *ᵥ m.ofLp) ⬝ᵥ m.ofLp := by
        rw [inner_eq_dotProduct_ew, toEuclideanLin_ofLp_ew]
      dsimp only [F_w]
      simp_rw [hf1, hf2]
      rw [hraw_diff, map_smul L_s1, map_smul L_s1, map_sum L_s1,
        map_smul L_s2, map_smul L_s2, map_sum L_s2, Finset.sum_add_distrib, smul_add, smul_add,
        ← map_sum A₀.toEuclideanLin, ← map_smul A₀.toEuclideanLin, ← map_smul A₀.toEuclideanLin]
      congr 1
      · congr 1
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n, ← Finset.smul_sum,
          sampleMeanVec_def, zFin]
        rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, smul_dotProduct,
          smul_dotProduct, sum_dotProduct, ← Finset.sum_smul]
        ext r
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hn_ne]
      · ext r
        simp only [toEuclideanLin_ofLp_ew, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply,
          Matrix.sum_mulVec, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [hc3w_split n ω, hsum_Fw]; abel
  have hθ_lin : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (whiteningEstimator unitThirdMomentEstimator (zFin n ω) - H_u • m) -
        Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, F_tot (z i.1 ω))) := by
    let M_au : Matrix (Fin p) (Fin p) ℝ := (B_w * ‖m‖)⁻¹ • (A₀ * Qm)
    have hl_u1 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        A₀.toEuclideanLin (Real.sqrt n • (u_hat n ω - w)) -
          A₀.toEuclideanLin ((B_w * ‖m‖)⁻¹ • Qm.toEuclideanLin
            (Real.sqrt n • (c₃_w n ω - B_w • m)))) :=
      (hu_lin.of_norm_le (norm_nonneg A₀)
        (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)).congr_eventually
        (Eventually.of_forall fun _ _ ↦ by rw [map_sub]; rfl)
    have hl_u2 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        M_au.toEuclideanLin (Real.sqrt n • (c₃_w n ω - B_w • m) -
          Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, F_w (z i.1 ω)))) :=
      hc3w_lin.of_norm_le (norm_nonneg M_au)
        (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)
    have hl_A : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin w -
          (L_s1 (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin w) :=
      (isLittleOInProb_toEuclideanLin w hA.1).congr_eventually
        (Eventually.of_forall fun _ _ ↦ by rw [map_sub, LinearMap.sub_apply])
    refine (((hθ_err_o.add hl_u1).add hl_u2).add hl_A).congr_eventually
      ((eventually_ge_atTop 1).mono fun n hn ω ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hraw_diff : Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂) =
        Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (Matrix.vecMulVec (z i.1 ω).ofLp (z i.1 ω).ofLp - C₂)) := by
      rw [rawSecondMomentMatrix_sub_eq_sum hn_ne]
    have hMau (v : EuclideanSpace ℝ (Fin p)) :
        M_au.toEuclideanLin v = A₀.toEuclideanLin ((B_w * ‖m‖)⁻¹ • Qm.toEuclideanLin v) := by
      dsimp only [M_au]
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_mul_apply, ← map_smul]
    rw [hθ_split n ω, LinearMap.map_sub M_au.toEuclideanLin, hMau, hMau]
    have hsum_tot : Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, F_tot (z i.1 ω)) =
        A₀.toEuclideanLin ((B_w * ‖m‖)⁻¹ • Qm.toEuclideanLin
          (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, F_w (z i.1 ω)))) +
        (L_s1 (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin w := by
      rw [hraw_diff, map_smul L_s1, map_smul L_s1, map_sum L_s1]
      dsimp only [F_tot]
      rw [Finset.sum_add_distrib, smul_add, smul_add]
      congr 1
      · rw [← map_sum A₀.toEuclideanLin, ← Finset.smul_sum, ← map_sum Qm.toEuclideanLin,
          ← map_smul A₀.toEuclideanLin, ← map_smul A₀.toEuclideanLin,
          smul_comm (n : ℝ)⁻¹ (B_w * ‖m‖)⁻¹, smul_comm (Real.sqrt n) (B_w * ‖m‖)⁻¹,
          ← map_smul Qm.toEuclideanLin, ← map_smul Qm.toEuclideanLin]
      · rw [map_smul Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin,
          map_sum Matrix.toEuclideanLin, LinearMap.smul_apply, LinearMap.smul_apply,
          LinearMap.sum_apply]
    rw [hsum_tot]; abel
  have hT_meas (n : ℕ) : AEMeasurable (fun ω ↦
      Real.sqrt n • (whiteningEstimator unitThirdMomentEstimator (zFin n ω) - H_u • m)) P :=
    (((measurable_whiteningEstimator measurable_unitThirdMomentEstimator).sub
      measurable_const).const_smul (Real.sqrt n)).comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun i ↦ (hz_law i.1).aemeasurable)
  exact clt_of_sqrt_iid_linearization hα₁ hα₂.le hsum m hz hT_meas hθ_bigO hFtot_pg hθ_lin

end StandardizedFullCLT

/-! ### 3. Erratum #4 (`\label{theo:form_of_the_limiting_cov}` & `\label{lem:auxiliary_1}`):
$B \ne 0$ Counterexamples, Signed Repair, and Non-Vacuity -/

section ErratumFour

private lemma stdWitness_iid_p2 (m : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure
        (iidMixtureMeasure (3 / 4) (1 / 4) (-(1 / 4 : ℝ) • m) ((3 / 4 : ℝ) • m) 1) ∧
      IsIIDGaussianLocationMixture
        (iidMixtureMeasure (3 / 4) (1 / 4) (-(1 / 4 : ℝ) • m) ((3 / 4 : ℝ) • m) 1)
        (3 / 4) (1 / 4) (-(1 / 4 : ℝ) • m) ((3 / 4 : ℝ) • m) 1 (fun k ω ↦ ω k) ∧
      posDefInvSqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      WithLp.toLp 2 ![(1 : ℝ), 0] ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
  have : IsProbabilityMeasure
      (iidMixtureMeasure (3 / 4) (1 / 4) (-(1 / 4 : ℝ) • m) ((3 / 4 : ℝ) • m) 1) :=
    isProbabilityMeasure_iidMixtureMeasure (by norm_num) (by norm_num) (by norm_num) _ _ 1
  refine ⟨this,
    isIIDGaussianLocationMixture_iidMixtureMeasure (by norm_num) (by norm_num) (by norm_num) _ _ 1,
    posDefInvSqrt_one, fun h0 ↦ ?_⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp at this

/-- **Erratum #4 (`\label{lem:auxiliary_1}` fails when $B < 0$)**: on `p = 2` with `α₁ = 3/4`,
`α₂ = 1/4`, `h = (1, 0)ᵀ`, `S = I₂`, and the sample affine equivariant estimator
`θhat_n = -aeMomSampleEstimator`, there exists `B ≠ 0` (`B < 0`) with
`√n • (θhat_n(z_i) - B • m) = O_P(1)` for which the literal standardized reduction formula of
`\label{lem:auxiliary_1}` fails on `iidMixtureMeasure`. -/
theorem not_ae_standardized_reduction_literal_nonzero_B :
    let h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let m : EuclideanSpace ℝ (Fin 2) := (posDefInvSqrt S).toEuclideanLin h
    let θ : EuclideanSpace ℝ (Fin 2) := discriminantDir h S
    let P := iidMixtureMeasure (3 / 4) (1 / 4) (-(1 / 4 : ℝ) • m) ((3 / 4 : ℝ) • m) 1
    let θhat : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ -aeMomSampleEstimator x
    have : IsProbabilityMeasure P :=
      isProbabilityMeasure_iidMixtureMeasure (by norm_num) (by norm_num) (by norm_num) _ _ 1
    (∀ n, IsSampleAffineEquivariant (θhat n)) ∧ h ≠ 0 ∧ S.PosDef ∧
      ∃ B : ℝ, B ≠ 0 ∧
        IsBigOInProb (fun _ : ℕ ↦ P)
          (fun n ω ↦ Real.sqrt n • (θhat n (fun i : Fin n ↦ ω i.1) - B • m)) ∧
        ¬ IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
          Real.sqrt n •
              (‖θhat n (fun i : Fin n ↦ (covSqrt S).toEuclideanLin (ω i.1))‖⁻¹ •
                θhat n (fun i : Fin n ↦ (covSqrt S).toEuclideanLin (ω i.1)) - ‖θ‖⁻¹ • θ) -
            (‖m‖ / ‖θ‖) •
              ((orthComplProjMatrix θ * posDefInvSqrt S).toEuclideanLin
                (Real.sqrt n •
                  (‖θhat n (fun i : Fin n ↦ ω i.1)‖⁻¹ • θhat n (fun i : Fin n ↦ ω i.1) -
                    ‖m‖⁻¹ • m)))) := by
  dsimp only
  set h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set S : Matrix (Fin 2) (Fin 2) ℝ := 1
  set m : EuclideanSpace ℝ (Fin 2) := (posDefInvSqrt S).toEuclideanLin h
  set θ : EuclideanSpace ℝ (Fin 2) := discriminantDir h S
  set P := iidMixtureMeasure (3 / 4) (1 / 4) (-(1 / 4 : ℝ) • m) ((3 / 4 : ℝ) • m) 1
  obtain ⟨hP, hz, hinv1, hh⟩ := stdWitness_iid_p2 m
  have : IsProbabilityMeasure P := hP
  have hS : S.PosDef := Matrix.PosDef.one
  have hcov1 : covSqrt S = 1 := covSqrt_one
  have hm_eq : m = h := by dsimp only [m, S]; rw [hinv1, toEuclideanLin_one_ew]
  have hθ_eq : θ = h := by
    dsimp only [θ, discriminantDir_def, S]; rw [inv_one, toEuclideanLin_one_ew]
  have hm : m ≠ 0 := hm_eq ▸ hh
  have hae_neg (n : ℕ) : IsSampleAffineEquivariant
      (fun x : Fin n → EuclideanSpace ℝ (Fin 2) ↦ -aeMomSampleEstimator x) := by
    intro x A hA b; dsimp only
    rw [aeMomSampleEstimator_isSampleAffineEquivariant x A hA b, map_neg]
  refine ⟨hae_neg, hh, hS, ?_⟩
  set β := mixtureBeta (3 / 4) (1 / 4)
  set γ := mixtureGamma (3 / 4) (1 / 4)
  set Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
  set H := β * γ * Δ ^ 4 * ‖m‖ ^ 2
  have hH_pos : 0 < H := by
    have hβ : 0 < β := mixtureBeta_pos (by norm_num) (by norm_num)
    have hγ : 0 < γ := mixtureGamma_pos (by norm_num)
    have hτ : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm)
    have hΔ : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    dsimp only [H]; positivity
  have hpos_O := (aeMom_std_linearization (by norm_num) (by norm_num) (by norm_num) hm hz).1
  have hneg_O : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n • (-aeMomSampleEstimator (fun i : Fin n ↦ ω i.1) - (-H) • m)) := by
    refine hpos_O.neg.congr_ae_eventually
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
    change -(Real.sqrt n • (aeMomSampleEstimator (fun i : Fin n ↦ ω i.1) - H • m)) = _
    rw [← smul_neg]; congr 1; ext i; simp; ring
  refine ⟨-H, neg_ne_zero.mpr hH_pos.ne', hneg_O, fun hred ↦ ?_⟩
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hnorm_lin := isLittleOInProb_sqrt_norm_inv_smul_sub hm hH_pos hpos_O
  have hpos_unit_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n •
      (‖aeMomSampleEstimator (fun i : Fin n ↦ ω i.1)‖⁻¹ •
        aeMomSampleEstimator (fun i : Fin n ↦ ω i.1) - ‖m‖⁻¹ • m)) := by
    set Qm := (1 : Matrix (Fin 2) (Fin 2) ℝ) - (‖m‖ ^ 2)⁻¹ • Matrix.vecMulVec m.ofLp m.ofLp
    have hQ_O := (hpos_O.of_norm_le (norm_nonneg Qm)
      (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)).const_smul (H * ‖m‖)⁻¹
    exact ((IsBigOInProb.of_isLittleOInProb hnorm_lin).add hQ_O).congr_ae_eventually
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
  have hpos_unit_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      ‖aeMomSampleEstimator (fun i : Fin n ↦ ω i.1)‖⁻¹ •
        aeMomSampleEstimator (fun i : Fin n ↦ ω i.1) - ‖m‖⁻¹ • m) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hpos_unit_O
  have hP_pos_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (lineProjMatrix h).toEuclideanLin
        (‖aeMomSampleEstimator (fun i : Fin n ↦ ω i.1)‖⁻¹ •
          aeMomSampleEstimator (fun i : Fin n ↦ ω i.1) - ‖h‖⁻¹ • h)) := by
    rw [← hm_eq]
    exact hpos_unit_o.of_norm_le (norm_nonneg (lineProjMatrix m))
      (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)
  have hred_smul : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • ((lineProjMatrix h).toEuclideanLin
        (‖-aeMomSampleEstimator (fun i : Fin n ↦ ω i.1)‖⁻¹ •
          (-aeMomSampleEstimator (fun i : Fin n ↦ ω i.1)) - ‖h‖⁻¹ • h))) := by
    refine hred.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    have hc1 (v : EuclideanSpace ℝ (Fin 2)) : (covSqrt S).toEuclideanLin v = v := by
      rw [hcov1, toEuclideanLin_one_ew]
    simp_rw [hc1]
    rw [hm_eq, hθ_eq, div_self (norm_ne_zero_iff.mpr hh), one_smul, hinv1, Matrix.mul_one,
      map_smul, ← smul_sub]
    congr 1
    rw [orthComplProjMatrix_def]
    ext i
    simp; ring
  have hred_unscaled : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (lineProjMatrix h).toEuclideanLin
        (‖-aeMomSampleEstimator (fun i : Fin n ↦ ω i.1)‖⁻¹ •
          (-aeMomSampleEstimator (fun i : Fin n ↦ ω i.1)) - ‖h‖⁻¹ • h)) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr
      (IsBigOInProb.of_isLittleOInProb hred_smul)
  have hc_o : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun (_ : ℕ) (_ : _) ↦ -((2 : ℝ) • (‖h‖⁻¹ • h))) := by
    refine (hred_unscaled.add hP_pos_o).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    rw [norm_neg, smul_neg, ← map_add]
    have hadd : -(‖aeMomSampleEstimator (fun i : Fin n ↦ ω i.1)‖⁻¹ •
          aeMomSampleEstimator (fun i : Fin n ↦ ω i.1)) - ‖h‖⁻¹ • h +
        (‖aeMomSampleEstimator (fun i : Fin n ↦ ω i.1)‖⁻¹ •
          aeMomSampleEstimator (fun i : Fin n ↦ ω i.1) - ‖h‖⁻¹ • h) =
        -((2 : ℝ) • (‖h‖⁻¹ • h)) := by
      ext i; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
    rw [hadd, map_neg, map_smul, map_smul, toEuclideanLin_lineProjMatrix_self]
  have hc0 := eq_zero_of_const_littleO_ew hc_o
  have hne : -((2 : ℝ) • (‖h‖⁻¹ • h)) ≠ 0 :=
    neg_ne_zero.mpr (smul_ne_zero (by norm_num)
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hh)) hh))
  exact hne hc0

/-- **Erratum #4 (`\label{theo:form_of_the_limiting_cov}` fails when $B < 0$)**: on `p = 2` with
`α₁ = 3/4`, `α₂ = 1/4`, `μ₁ = 0`, `μ₂ = (1, 0)ᵀ`, `S = I₂`, and `θhat_n = -aeMomSampleEstimator`,
all hypotheses of `\label{theo:form_of_the_limiting_cov}` with literal `B ≠ 0` hold (`B < 0`), yet
`√n (θhat_n(X_i)/‖θhat_n(X_i)‖ - θ/‖θ‖)` cannot converge in distribution to any centered
multivariate Gaussian. -/
theorem not_limiting_cov_form_literal_nonzero_B :
    let μ₁ : EuclideanSpace ℝ (Fin 2) := 0
    let μ₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let h := μ₂ - μ₁
    let τ := mahalanobisTau h S
    let θ := discriminantDir h S
    let m := (posDefInvSqrt S).toEuclideanLin h
    let P := iidMixtureMeasure (3 / 4) (1 / 4) (-(1 / 4 : ℝ) • m) ((3 / 4 : ℝ) • m) 1
    let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun k ω ↦ (covSqrt S).toEuclideanLin (ω k) + ((3 / 4 : ℝ) • μ₁ + (1 / 4 : ℝ) • μ₂)
    let θhat : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ -aeMomSampleEstimator x
    have : IsProbabilityMeasure P :=
      isProbabilityMeasure_iidMixtureMeasure (by norm_num) (by norm_num) (by norm_num) _ _ 1
    μ₁ ≠ μ₂ ∧ S.PosDef ∧ (∀ n, Measurable (θhat n)) ∧ (∀ n, IsSampleAffineEquivariant (θhat n)) ∧
      ∃ (B : ℝ) (Λ_z : Matrix (Fin 2) (Fin 2) ℝ), B ≠ 0 ∧ Λ_z.PosSemidef ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ Real.sqrt n • (θhat n (fun i : Fin n ↦ ω i.1) - B • m))
          atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Λ_z) ∧
        ¬ ∃ C : ℝ, 0 ≤ C ∧
          TendstoInDistribution
            (fun (n : ℕ) ω ↦ Real.sqrt n •
              (‖θhat n (fun i : Fin n ↦ X i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ X i.1 ω) -
                ‖θ‖⁻¹ • θ))
            atTop id (fun _ : ℕ ↦ P)
            (multivariateGaussian 0
              ((C * (τ / ‖θ‖ ^ 2)) • (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ))) := by
  dsimp only
  set μ₁ : EuclideanSpace ℝ (Fin 2) := 0
  set μ₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set S : Matrix (Fin 2) (Fin 2) ℝ := 1
  set h := μ₂ - μ₁
  set τ := mahalanobisTau h S
  set θ := discriminantDir h S
  set m := (posDefInvSqrt S).toEuclideanLin h
  set P := iidMixtureMeasure (3 / 4) (1 / 4) (-(1 / 4 : ℝ) • m) ((3 / 4 : ℝ) • m) 1
  set X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ (covSqrt S).toEuclideanLin (ω k) + ((3 / 4 : ℝ) • μ₁ + (1 / 4 : ℝ) • μ₂)
  obtain ⟨hP, hz, hinv1, hμ₂⟩ := stdWitness_iid_p2 m
  have : IsProbabilityMeasure P := hP
  have hh : h ≠ 0 := by simpa only [h, μ₁, sub_zero] using hμ₂
  have hμ : μ₁ ≠ μ₂ := fun hEq ↦ hh (sub_eq_zero.mpr hEq.symm)
  have hS : S.PosDef := Matrix.PosDef.one
  have hm : m ≠ 0 := by
    have hm_eq : m = h := by dsimp only [m, S]; rw [hinv1, toEuclideanLin_one_ew]
    exact hm_eq ▸ hh
  have hθ : θ ≠ 0 := discriminantDir_ne_zero hh hS
  have hmeas_neg (n : ℕ) :
      Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin 2) ↦ -aeMomSampleEstimator x) :=
    measurable_aeMomSampleEstimator.neg
  have hae_neg (n : ℕ) : IsSampleAffineEquivariant
      (fun x : Fin n → EuclideanSpace ℝ (Fin 2) ↦ -aeMomSampleEstimator x) := fun x A hA b ↦ by
    dsimp only
    rw [aeMomSampleEstimator_isSampleAffineEquivariant x A hA b, map_neg]
  refine ⟨hμ, hS, hmeas_neg, hae_neg, ?_⟩
  obtain ⟨Λ_z, hΛ_psd, hclt_pos⟩ := aeMom_std_clt (by norm_num) (by norm_num) (by norm_num) hm hz
  set β := mixtureBeta (3 / 4) (1 / 4)
  set γ := mixtureGamma (3 / 4) (1 / 4)
  set Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
  set H := β * γ * Δ ^ 4 * ‖m‖ ^ 2
  have hH_pos : 0 < H := by
    have hβ : 0 < β := mixtureBeta_pos (by norm_num) (by norm_num)
    have hγ : 0 < γ := mixtureGamma_pos (by norm_num)
    have hτ_m : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm)
    have hΔ : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    dsimp only [H]; positivity
  have hclt_neg : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n • (-aeMomSampleEstimator (fun i : Fin n ↦ ω i.1) - (-H) • m))
      atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Λ_z) := by
    have hlin_neg := tendstoInDistribution_toEuclideanLin_multivariateGaussian hΛ_psd hclt_pos
      (-1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hmat_eq : (-1 : Matrix (Fin 2) (Fin 2) ℝ) * Λ_z * (-1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
        Λ_z := by simp
    rw [hmat_eq] at hlin_neg
    have hseq : (fun (n : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
          (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
            (Real.sqrt n • (aeMomSampleEstimator (fun i : Fin n ↦ ω i.1) - H • m))) =
        fun (n : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
          Real.sqrt n • (-aeMomSampleEstimator (fun i : Fin n ↦ ω i.1) - (-H) • m) := by
      ext n ω i; simp; ring
    rwa [hseq] at hlin_neg
  refine ⟨-H, Λ_z, neg_ne_zero.mpr hH_pos.ne', hΛ_psd, hclt_neg, ?_⟩
  rintro ⟨C, _, hlim_neg⟩
  have hpos_cov := limiting_cov_form_of_affineEquivariant (by norm_num) (by norm_num)
    (by norm_num) hμ hS (fun _ ↦ measurable_aeMomSampleEstimator)
    (fun _ ↦ aeMomSampleEstimator_isSampleAffineEquivariant) hz hH_pos hΛ_psd hclt_pos
  obtain ⟨C_pos, _, _, hlim_pos⟩ := hpos_cov
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ho_neg : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      ‖-aeMomSampleEstimator (fun i : Fin n ↦ X i.1 ω)‖⁻¹ •
        (-aeMomSampleEstimator (fun i : Fin n ↦ X i.1 ω)) - ‖θ‖⁻¹ • θ) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr
      (IsBigOInProb.of_tendstoInDistribution hlim_neg)
  have ho_pos : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      ‖aeMomSampleEstimator (fun i : Fin n ↦ X i.1 ω)‖⁻¹ •
        aeMomSampleEstimator (fun i : Fin n ↦ X i.1 ω) - ‖θ‖⁻¹ • θ) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr
      (IsBigOInProb.of_tendstoInDistribution hlim_pos)
  have hc_o : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun (_ : ℕ) (_ : _) ↦ -((2 : ℝ) • (‖θ‖⁻¹ • θ))) := by
    refine (ho_neg.add ho_pos).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    rw [norm_neg, smul_neg]
    ext i; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
  exact neg_ne_zero.mpr (smul_ne_zero (by norm_num)
    (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hθ)) hθ)) (eq_zero_of_const_littleO_ew hc_o)

/-- **Erratum #4 general signed repair (`B ≠ 0` with `B / |B|`)**: under any nonzero scaling
`B ≠ 0` in $\sqrt{n}(\hat{\boldsymbol{\theta}}(\mathbf{z}_i) - B\mathbf{m}) \rightsquigarrow
\mathcal{N}_p(\mathbf{0}, \boldsymbol{\Lambda}_z)$, the unit-normalized estimator converges around
$(B / |B|)\,\boldsymbol{\theta}/\|\boldsymbol{\theta}\|$ with the universal limiting
covariance matrix $C (\tau / \|\boldsymbol{\theta}\|^2)\mathbf{Q}_{\boldsymbol{\theta}}
\boldsymbol{\Sigma}^{-1}\mathbf{Q}_{\boldsymbol{\theta}}$ ($C > 0$). -/
theorem limiting_cov_form_of_affineEquivariant_nonzero_sign {p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {θhat : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (hθhat_meas : ∀ n, Measurable (θhat n))
    (hae : ∀ n, IsSampleAffineEquivariant (θhat n))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂
      (-α₂ • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)))
      (α₁ • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))) 1 z)
    {B : ℝ} (hB : B ≠ 0)
    {Λ_z : Matrix (Fin p) (Fin p) ℝ} (hΛ_z : Λ_z.PosSemidef)
    (hlim_z : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n •
        (θhat n (fun i : Fin n ↦ z i.1 ω) - B • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))))
      atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Λ_z)) :
    let h := μ₂ - μ₁
    let τ := mahalanobisTau h S
    let θ := discriminantDir h S
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
      fun k ω ↦ (covSqrt S).toEuclideanLin (z k ω) + (α₁ • μ₁ + α₂ • μ₂)
    ∃ C : ℝ, 0 < C ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt n •
          (‖θhat n (fun i : Fin n ↦ X i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ X i.1 ω) -
            (B / |B|) • (‖θ‖⁻¹ • θ)))
        atTop id (fun _ : ℕ ↦ P)
        (multivariateGaussian 0
          ((C * (τ / ‖θ‖ ^ 2)) •
            (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ))) := by
  dsimp only
  rcases lt_or_gt_of_ne hB with hB_neg | hB_pos
  · rw [abs_of_neg hB_neg, div_neg_eq_neg_div, div_self hB_neg.ne, neg_one_smul]
    let θhat' : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p) :=
      fun n x ↦ -θhat n x
    have hmeas' (n : ℕ) : Measurable (θhat' n) := (hθhat_meas n).neg
    have hae' (n : ℕ) : IsSampleAffineEquivariant (θhat' n) := fun x A hA b ↦ by
      dsimp only [θhat']; rw [hae n x A hA b, map_neg]
    have hlim' : TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt n •
          (θhat' n (fun i : Fin n ↦ z i.1 ω) -
            (-B) • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))))
        atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Λ_z) := by
      have h1 := tendstoInDistribution_toEuclideanLin_multivariateGaussian hΛ_z hlim_z
        (-1 : Matrix (Fin p) (Fin p) ℝ)
      have hm : (-1 : Matrix (Fin p) (Fin p) ℝ) * Λ_z * (-1 : Matrix (Fin p) (Fin p) ℝ)ᵀ = Λ_z :=
        by simp
      rw [hm] at h1
      have hs : (fun (n : ℕ) ω ↦ (-1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin
            (Real.sqrt n • (θhat n (fun i : Fin n ↦ z i.1 ω) -
              B • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))))) =
          fun (n : ℕ) ω ↦ Real.sqrt n •
            (θhat' n (fun i : Fin n ↦ z i.1 ω) -
              (-B) • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))) := by
        ext n ω i; simp [θhat']; ring
      rwa [hs] at h1
    obtain ⟨C, hC_pos, _, hX_lim⟩ := limiting_cov_form_of_affineEquivariant hα₁ hα₂ hsum hμ hS
      hmeas' hae' hz (neg_pos.mpr hB_neg) hΛ_z hlim'
    set h := μ₂ - μ₁
    set τ := mahalanobisTau h S
    set θ := discriminantDir h S
    set M_lim := (C * (τ / ‖θ‖ ^ 2)) • (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ)
    have hM_psd : M_lim.PosSemidef := by
      have hc : 0 ≤ C * (τ / ‖θ‖ ^ 2) :=
        mul_nonneg hC_pos.le (div_nonneg (mahalanobisTau_pos (sub_ne_zero.mpr hμ.symm) hS).le
          (sq_nonneg _))
      have hQ_symm : (orthComplProjMatrix θ)ᵀ = orthComplProjMatrix θ :=
        isSymm_orthComplProjMatrix θ
      have hprod_psd : (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
          change (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ)ᵀ = _
          rw [transpose_mul, transpose_mul, hQ_symm,
            (Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian).eq, Matrix.mul_assoc]),
          fun x ↦ ?_⟩
        have hd : star x ⬝ᵥ ((orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ) *ᵥ x) =
            star (orthComplProjMatrix θ *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (orthComplProjMatrix θ *ᵥ x)) := by
          simp only [star_trivial]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, hQ_symm]
        rw [hd]
        exact hS.inv.posSemidef.dotProduct_mulVec_nonneg _
      exact hprod_psd.smul hc
    have hneg_X := tendstoInDistribution_toEuclideanLin_multivariateGaussian hM_psd hX_lim
      (-1 : Matrix (Fin p) (Fin p) ℝ)
    have hm_M : (-1 : Matrix (Fin p) (Fin p) ℝ) * M_lim * (-1 : Matrix (Fin p) (Fin p) ℝ)ᵀ =
        M_lim := by simp
    rw [hm_M] at hneg_X
    refine ⟨C, hC_pos, ?_⟩
    have hs : (fun (n : ℕ) ω ↦ (-1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin
          (Real.sqrt n • (‖θhat' n (fun i : Fin n ↦
              (covSqrt S).toEuclideanLin (z i.1 ω) + (α₁ • μ₁ + α₂ • μ₂))‖⁻¹ •
            θhat' n (fun i : Fin n ↦
              (covSqrt S).toEuclideanLin (z i.1 ω) + (α₁ • μ₁ + α₂ • μ₂)) - ‖θ‖⁻¹ • θ))) =
        fun (n : ℕ) ω ↦ Real.sqrt n •
          (‖θhat n (fun i : Fin n ↦
              (covSqrt S).toEuclideanLin (z i.1 ω) + (α₁ • μ₁ + α₂ • μ₂))‖⁻¹ •
            θhat n (fun i : Fin n ↦
              (covSqrt S).toEuclideanLin (z i.1 ω) + (α₁ • μ₁ + α₂ • μ₂)) -
            -(‖θ‖⁻¹ • θ)) := by
      ext n ω i; simp [θhat']; ring
    rwa [hs] at hneg_X
  · rw [abs_of_pos hB_pos, div_self hB_pos.ne', one_smul]
    obtain ⟨C, hC_pos, _, hX_lim⟩ := limiting_cov_form_of_affineEquivariant hα₁ hα₂ hsum hμ hS
      hθhat_meas hae hz hB_pos hΛ_z hlim_z
    exact ⟨C, hC_pos, hX_lim⟩

/-- **Joint hypothesis non-vacuity witness for `limiting_cov_form_of_affineEquivariant`**:
instantiates all hypotheses and conclusions (`0 < C`, standardized projection limit, and
general-mixture normalized Gaussian limit) on `p = 2` using `aeMomSampleEstimator` and
`iidMixtureMeasure`. -/
theorem limiting_cov_form_nonvacuity :
    let μ₁ : EuclideanSpace ℝ (Fin 2) := 0
    let μ₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let h := μ₂ - μ₁
    let τ := mahalanobisTau h S
    let θ := discriminantDir h S
    let m := (posDefInvSqrt S).toEuclideanLin h
    let P := iidMixtureMeasure (3 / 4) (1 / 4) (-(1 / 4 : ℝ) • m) ((3 / 4 : ℝ) • m) 1
    let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun k ω ↦ (covSqrt S).toEuclideanLin (ω k) + ((3 / 4 : ℝ) • μ₁ + (1 / 4 : ℝ) • μ₂)
    have : IsProbabilityMeasure P :=
      isProbabilityMeasure_iidMixtureMeasure (by norm_num) (by norm_num) (by norm_num) _ _ 1
    ∃ C : ℝ, 0 < C ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt n •
          (‖aeMomSampleEstimator (fun i : Fin n ↦ X i.1 ω)‖⁻¹ •
            aeMomSampleEstimator (fun i : Fin n ↦ X i.1 ω) - ‖θ‖⁻¹ • θ))
        atTop id (fun _ : ℕ ↦ P)
        (multivariateGaussian 0
          ((C * (τ / ‖θ‖ ^ 2)) • (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ))) := by
  dsimp only
  set μ₁ : EuclideanSpace ℝ (Fin 2) := 0
  set μ₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set S : Matrix (Fin 2) (Fin 2) ℝ := 1
  set h := μ₂ - μ₁
  set m := (posDefInvSqrt S).toEuclideanLin h
  set P := iidMixtureMeasure (3 / 4) (1 / 4) (-(1 / 4 : ℝ) • m) ((3 / 4 : ℝ) • m) 1
  obtain ⟨hP, hz, hinv1, hμ₂⟩ := stdWitness_iid_p2 m
  have : IsProbabilityMeasure P := hP
  have hh : h ≠ 0 := by simpa only [h, μ₁, sub_zero] using hμ₂
  have hμ : μ₁ ≠ μ₂ := fun hEq ↦ hh (sub_eq_zero.mpr hEq.symm)
  have hm : m ≠ 0 := by
    have hm_eq : m = h := by dsimp only [m, S]; rw [hinv1, toEuclideanLin_one_ew]
    exact hm_eq ▸ hh
  obtain ⟨Λ_z, hΛ_psd, hclt⟩ := aeMom_std_clt (by norm_num) (by norm_num) (by norm_num) hm hz
  have hβ : 0 < mixtureBeta (3 / 4) (1 / 4) := mixtureBeta_pos (by norm_num) (by norm_num)
  have hγ : 0 < mixtureGamma (3 / 4) (1 / 4) := mixtureGamma_pos (by norm_num)
  have hτ_m : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hΔ : 0 < (Real.sqrt (1 + mixtureBeta (3 / 4) (1 / 4) * ‖m‖ ^ 2))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hH : 0 < mixtureBeta (3 / 4) (1 / 4) * mixtureGamma (3 / 4) (1 / 4) *
      ((Real.sqrt (1 + mixtureBeta (3 / 4) (1 / 4) * ‖m‖ ^ 2))⁻¹) ^ 4 * ‖m‖ ^ 2 := by positivity
  obtain ⟨C, hC_pos, _, hX_lim⟩ := limiting_cov_form_of_affineEquivariant (by norm_num)
    (by norm_num) (by norm_num) hμ Matrix.PosDef.one (fun _ ↦ measurable_aeMomSampleEstimator)
    (fun _ ↦ aeMomSampleEstimator_isSampleAffineEquivariant) hz hH hΛ_psd hclt
  exact ⟨C, hC_pos, hX_lim⟩

end ErratumFour

end Papers.arxiv_2508_02412
