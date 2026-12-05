/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Betken, Aljosa Marjanovic, Katharina
   Proksch, "Extending Characterizations of Multivariate Laws via Distance Distributions",
   arXiv:2511.04870, https://arxiv.org/abs/2511.04870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04870.BrayCurtis
public import Papers.arxiv_2511_04870.Canberra
public import Papers.arxiv_2511_04870.Entropic
public import Papers.arxiv_2511_04870.MaaRecovery
public import Papers.arxiv_2511_04870.Manifold
public import Papers.arxiv_2511_04870.Quantitative

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

Zero-input-binder joint-hypothesis witnesses instantiating all generalized-distance,
volume-regularity, Ahlfors-regularity, $h$-Lebesgue differentiability, centered-oscillation,
probability-density-law, independence, and $\beta$-Hölder hypotheses simultaneously on
non-degenerate 2-dimensional spaces (`k = 2`).

## Main declarations

- `Papers.«arxiv-2511.04870».canberra_stdNormal_joint_witness`: unconditional joint witness on
  `Fin 2 → ℝ` for `canberraDist 2` and `stdNormalPi 2` (Theorem 3, Example 2).
- `Papers.«arxiv-2511.04870».euclidean_gaussian_quantitative_joint_witness`: unconditional joint
  witness on `EuclideanSpace ℝ (Fin 2)` for two distinct isotropic Gaussian densities (Theorem 4,
  Corollary 3, Remark 4).

## Source correspondence

- `main.tex` (`arXiv:2511.04870`):
  - Section 2, Theorem 3 (`\label{thm::Main}`), Theorem 4 (`\label{thm::inequality}`),
    Corollary 3 (`\label{cor::dim_corollary}`), Remark 4.
  - Section 3, Example 2 (`\label{bsp::Canberra}`).

## Formalization notes

None.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04870

section JointWitnesses

private lemma isProbabilityMeasure_withDensity_of_prob {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : IsProbDensity μ f) :
    IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.2.2.1 (Filter.Eventually.of_forall hf.2.1),
      hf.2.2.2, ENNReal.ofReal_one]

private lemma isProbDensity_isotropicGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : ℝ} (hσ : 0 < σ) :
    IsProbDensity volume (InformationTheory.isotropicGaussianPDF σ : E → ℝ) := by
  have hg := InformationTheory.isProbabilityDensity_isotropicGaussianPDF (E := E) hσ
  exact ⟨(InformationTheory.contDiff_isotropicGaussianPDF σ (k :=
    1)).continuous.aestronglyMeasurable,
    InformationTheory.isotropicGaussianPDF_nonneg σ, hg.integrable, hg.integral_eq_one⟩

private lemma integrable_sq_isotropicGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : E ↦ (InformationTheory.isotropicGaussianPDF σ x) ^ 2) volume := by
  let C : ℝ := (2 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hC : 0 ≤ C := by positivity
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ (InformationTheory.isotropicGaussianPDF σ x) ^ 2) volume :=
    ((InformationTheory.contDiff_isotropicGaussianPDF σ (k := 1)).continuous.pow
      2).aestronglyMeasurable
  refine ((InformationTheory.integrable_isotropicGaussianPDF (E := E) σ).const_mul C).mono'
    hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ InformationTheory.isotropicGaussianPDF σ x :=
    InformationTheory.isotropicGaussianPDF_nonneg σ x
  have hle : InformationTheory.isotropicGaussianPDF σ x ≤ C := by
    rw [InformationTheory.isotropicGaussianPDF_apply hσ x]
    have hexp : Real.exp (-‖x‖ ^ 2 / (2 * σ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    exact mul_le_of_le_one_right hC hexp
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
  exact mul_le_mul_of_nonneg_right hle hnn

private lemma lipschitzWith_isotropicGaussian_fin2 {σ : ℝ} (hσ : 1 ≤ σ) :
    LipschitzWith 1 (InformationTheory.isotropicGaussianPDF σ :
      EuclideanSpace ℝ (Fin 2) → ℝ) := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  let ψ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / (2 * σ))
  have hψ_deriv : ∀ r : ℝ, HasDerivAt ψ (-(r / σ) * Real.exp (-r ^ 2 / (2 * σ))) r := by
    intro r
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * σ)) (-(r / σ)) r := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      convert ((hsq.neg).div_const (2 * σ)) using 1
      field_simp [hσ_pos.ne']
    simpa [ψ, mul_comm] using h1.exp
  have hψ_lip : LipschitzWith 1 ψ := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun r ↦ (hψ_deriv r).differentiableAt) fun r ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hψ_deriv r).deriv,
      Real.norm_eq_abs, abs_mul, abs_neg]
    let u : ℝ := r / Real.sqrt σ
    have hsqrt_ge : 1 ≤ Real.sqrt σ := Real.one_le_sqrt.mpr hσ
    have hsqrt_pos : 0 < Real.sqrt σ := lt_of_lt_of_le zero_lt_one hsqrt_ge
    have hu_sq : -r ^ 2 / (2 * σ) = -(u ^ 2 / 2) := by
      dsimp only [u]
      rw [div_pow, Real.sq_sqrt hσ_pos.le]
      ring
    have hu_abs : |r / σ| = (Real.sqrt σ)⁻¹ * |u| := by
      dsimp only [u]
      rw [abs_div, abs_div, abs_of_pos hσ_pos, abs_of_pos hsqrt_pos, inv_mul_eq_div, div_div,
        Real.mul_self_sqrt hσ_pos.le]
    have h1 : |u| ≤ 1 + (1 / 2 : ℝ) * u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    have h2 : 1 + (1 / 2 : ℝ) * u ^ 2 ≤ Real.exp (u ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (u ^ 2 / 2)]
    have hexp_nn : 0 ≤ Real.exp (-(u ^ 2 / 2)) := (Real.exp_pos _).le
    have hu_bound : |u| * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
      calc |u| * Real.exp (-(u ^ 2 / 2))
          ≤ Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) hexp_nn
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hu_abs, hu_sq, mul_assoc, abs_of_pos (Real.exp_pos (-(u ^ 2 / 2)))]
    calc (Real.sqrt σ)⁻¹ * (|u| * Real.exp (-(u ^ 2 / 2)))
        ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ hsqrt_ge) hu_bound (by positivity) zero_le_one
      _ = 1 := one_mul 1
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul,
    InformationTheory.isotropicGaussianPDF_apply hσ_pos x,
    InformationTheory.isotropicGaussianPDF_apply hσ_pos y,
    finrank_euclideanSpace_fin]
  have hpow : (2 * π * σ) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * π * σ)⁻¹ := by
    rw [show (-((2 : ℕ) : ℝ) / 2) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  rw [hpow, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have hpref : (2 * π * σ)⁻¹ ≤ 1 := by
    have h2pi : 1 ≤ 2 * π * σ := by nlinarith [Real.two_le_pi]
    exact inv_le_one_of_one_le₀ h2pi
  have hdist_ψ : |ψ ‖x‖ - ψ ‖y‖| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact (hψ_lip.dist_le_mul ‖x‖ ‖y‖).trans (by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      exact abs_norm_sub_norm_le x y)
  calc (2 * π * σ)⁻¹ * |ψ ‖x‖ - ψ ‖y‖|
      ≤ 1 * dist x y := mul_le_mul hpref hdist_ψ (abs_nonneg _) zero_le_one
    _ = dist x y := one_mul _

/-- Unconditional non-degenerate (`k = 2`) joint-hypothesis witness for the Canberra distance and
2D standard normal density (`stdNormalPi 2`), jointly inhabiting `IsGenDist`, `IsVolumeRegular`,
`IsProbDensity`, `HasDensityLaw`, `IndepFun`, `IsHLebesgueDiffAt`, `HasUnifBoundedCenteredOsc`,
weighted integrability, and the interpoint distance distribution equivalence of Theorem 3. -/
theorem canberra_stdNormal_joint_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → Fin 2 → ℝ) (ξ : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      IsGenDist (canberraDist 2) ∧
      IsVolumeRegular volume (canberraDist 2) (canberraDelta 2) ξ ∧
      IsProbDensity volume (stdNormalPi 2) ∧
      HasDensityLaw P volume X₁ (stdNormalPi 2) ∧
      HasDensityLaw P volume X₂ (stdNormalPi 2) ∧
      HasDensityLaw P volume X₃ (stdNormalPi 2) ∧
      HasDensityLaw P volume Y₁ (stdNormalPi 2) ∧
      HasDensityLaw P volume Y₂ (stdNormalPi 2) ∧
      HasDensityLaw P volume Y₃ (stdNormalPi 2) ∧
      IndepFun X₁ X₂ P ∧ IndepFun Y₁ Y₂ P ∧ IndepFun X₃ Y₃ P ∧
      (∀ᵐ x ∂volume, IsHLebesgueDiffAt volume (canberraDist 2) (stdNormalPi 2) x) ∧
      HasUnifBoundedCenteredOsc volume (canberraDist 2) (stdNormalPi 2) ∧
      Integrable (fun x ↦ stdNormalPi 2 x * canberraDelta 2 x ξ) volume ∧
      Integrable (fun x ↦ stdNormalPi 2 x ^ 2 * canberraDelta 2 x ξ) volume ∧
      (IdentDistrib (fun ω ↦ canberraDist 2 (X₁ ω) (X₂ ω))
        (fun ω ↦ canberraDist 2 (Y₁ ω) (Y₂ ω)) P P ∧
       IdentDistrib (fun ω ↦ canberraDist 2 (Y₁ ω) (Y₂ ω))
        (fun ω ↦ canberraDist 2 (X₃ ω) (Y₃ ω)) P P) := by
  have hpdf : IsProbDensity volume (stdNormalPi 2) := isProbDensity_stdNormalPi 2
  let ν : Measure (Fin 2 → ℝ) := volume.withDensity (fun x ↦ ENNReal.ofReal (stdNormalPi 2 x))
  have : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_of_prob hpdf
  let Ω := Fin 6 → (Fin 2 → ℝ)
  let P : Measure Ω := Measure.pi (fun _ : Fin 6 ↦ ν)
  have hP : IsProbabilityMeasure P := inferInstance
  let X₁ : Ω → Fin 2 → ℝ := fun ω ↦ ω 0
  let X₂ : Ω → Fin 2 → ℝ := fun ω ↦ ω 1
  let X₃ : Ω → Fin 2 → ℝ := fun ω ↦ ω 2
  let Y₁ : Ω → Fin 2 → ℝ := fun ω ↦ ω 3
  let Y₂ : Ω → Fin 2 → ℝ := fun ω ↦ ω 4
  let Y₃ : Ω → Fin 2 → ℝ := fun ω ↦ ω 5
  let ξ : Fin 2 → ℝ := fun _ ↦ 1
  have hξ : ∀ i : Fin 2, ξ i ≠ 0 := fun _ ↦ one_ne_zero
  have hlaw : ∀ i : Fin 6, HasDensityLaw P volume (fun ω : Ω ↦ ω i) (stdNormalPi 2) := fun i ↦
    ⟨hpdf, ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩⟩
  have hind : iIndepFun (fun (i : Fin 6) (ω : Ω) ↦ ω i) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hX12 : IndepFun X₁ X₂ P := hind.indepFun (by decide : (0 : Fin 6) ≠ 1)
  have hY12 : IndepFun Y₁ Y₂ P := hind.indepFun (by decide : (3 : Fin 6) ≠ 4)
  have hXY3 : IndepFun X₃ Y₃ P := hind.indepFun (by decide : (2 : Fin 6) ≠ 5)
  have hdist := (canberra_stdNormal_characterization (by omega : 1 ≤ 2) hξ
    (hlaw 0) (hlaw 1) (hlaw 2) (hlaw 3) (hlaw 4) (hlaw 5)
    hX12 hY12 hXY3 (ae_isHLebesgueDiffAt_canberraDist_stdNormalPi (by omega : 1 ≤ 2))
    (hasUnifBoundedCenteredOsc_canberraDist_stdNormalPi 2)
    (integrable_stdNormalPi_mul_canberraDelta 2 hξ)
    (integrable_stdNormalPi_sq_mul_canberraDelta 2 hξ)).mp EventuallyEq.rfl
  exact ⟨Ω, inferInstance, P, X₁, X₂, X₃, Y₁, Y₂, Y₃, ξ, hP,
    canberraDist_isGenDist 2, isVolumeRegular_canberraDist (by omega : 1 ≤ 2) hξ,
    hpdf, hlaw 0, hlaw 1, hlaw 2, hlaw 3, hlaw 4, hlaw 5,
    hX12, hY12, hXY3,
    ae_isHLebesgueDiffAt_canberraDist_stdNormalPi (by omega : 1 ≤ 2),
    hasUnifBoundedCenteredOsc_canberraDist_stdNormalPi 2,
    integrable_stdNormalPi_mul_canberraDelta 2 hξ,
    integrable_stdNormalPi_sq_mul_canberraDelta 2 hξ,
    hdist⟩

/-- Unconditional non-degenerate (`k = 2`) joint-hypothesis witness for the quantitative stability
theory (Theorem 4, Corollary 3, Remark 4) on `EuclideanSpace ℝ (Fin 2)` with two distinct
isotropic Gaussian densities `f ≠ g`, jointly inhabiting `IsGenDist`, `IsAhlforsRegularDist`,
`IsVolumeRegular`, `IsProbDensity`, `HasDensityLaw`, `IndepFun`, `IsHLebesgueDiffAt`,
`HasUnifBoundedCenteredOsc`, `IsHHolderContinuous`, and the `Δ_K(∞)^{1/3}` bound. -/
theorem euclidean_gaussian_quantitative_joint_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → EuclideanSpace ℝ (Fin 2))
      (f g : EuclideanSpace ℝ (Fin 2) → ℝ),
      f ≠ g ∧
      IsProbabilityMeasure P ∧
      IsGenDist (fun x y : EuclideanSpace ℝ (Fin 2) ↦ dist x y) ∧
      IsAhlforsRegularDist volume (fun x y : EuclideanSpace ℝ (Fin 2) ↦ dist x y) 2 ∧
      IsVolumeRegular volume (fun x y : EuclideanSpace ℝ (Fin 2) ↦ dist x y) (fun _ _ ↦ 1) 0 ∧
      IsProbDensity volume f ∧ IsProbDensity volume g ∧
      HasDensityLaw P volume X₁ f ∧ HasDensityLaw P volume X₂ f ∧
      HasDensityLaw P volume X₃ f ∧ HasDensityLaw P volume Y₁ g ∧
      HasDensityLaw P volume Y₂ g ∧ HasDensityLaw P volume Y₃ g ∧
      IndepFun X₁ X₂ P ∧ IndepFun Y₂ Y₃ P ∧ IndepFun X₃ Y₁ P ∧
      (∀ᵐ x ∂volume, IsHLebesgueDiffAt volume (fun u v ↦ dist u v) f x) ∧
      (∀ᵐ x ∂volume, IsHLebesgueDiffAt volume (fun u v ↦ dist u v) g x) ∧
      HasUnifBoundedCenteredOsc volume (fun u v ↦ dist u v) f ∧
      HasUnifBoundedCenteredOsc volume (fun u v ↦ dist u v) g ∧
      IsHHolderContinuous (fun u v : EuclideanSpace ℝ (Fin 2) ↦ dist u v) f 1 1 ∧
      IsHHolderContinuous (fun u v : EuclideanSpace ℝ (Fin 2) ↦ dist u v) g 1 1 ∧
      (∃ C_dim > 0,
        ∫ x, (f x - g x) ^ 2 ∂volume ≤
          C_dim * (globalKolmogorovDiscrepancy P
            (fun u v : EuclideanSpace ℝ (Fin 2) ↦ dist u v) X₁ X₂ X₃ Y₁ Y₂ Y₃) ^
            (1 / (2 + 1 : ℝ))) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let d : E → E → ℝ := fun x y ↦ dist x y
  let f : E → ℝ := InformationTheory.isotropicGaussianPDF 1
  let g : E → ℝ := InformationTheory.isotropicGaussianPDF 2
  have hfg : f ≠ g := by
    intro heq
    have h0 := congrFun heq 0
    have hf0 : f 0 = (2 * π)⁻¹ := by
      rw [show f 0 =
        InformationTheory.isotropicGaussianPDF 1 (0 : EuclideanSpace ℝ (Fin 2)) from rfl,
        InformationTheory.isotropicGaussianPDF_apply one_pos, finrank_euclideanSpace_fin]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div, Real.exp_zero, mul_one]
      rw [show (-((2 : ℕ) : ℝ) / 2) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    have hg0 : g 0 = (4 * π)⁻¹ := by
      rw [show g 0 =
        InformationTheory.isotropicGaussianPDF 2 (0 : EuclideanSpace ℝ (Fin 2)) from rfl,
        InformationTheory.isotropicGaussianPDF_apply (by norm_num : (0 : ℝ) < 2),
        finrank_euclideanSpace_fin]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div, Real.exp_zero, mul_one]
      rw [show (-((2 : ℕ) : ℝ) / 2) = (-1 : ℝ) by norm_num, Real.rpow_neg_one,
        show 2 * π * 2 = 4 * π by ring]
    rw [hf0, hg0, inv_inj] at h0
    linarith [Real.two_le_pi]
  have hf_pdf : IsProbDensity volume f := isProbDensity_isotropicGaussian one_pos
  have hg_pdf : IsProbDensity volume g :=
    isProbDensity_isotropicGaussian (by norm_num : (0 : ℝ) < 2)
  let νf : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let νg : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have : IsProbabilityMeasure νf := isProbabilityMeasure_withDensity_of_prob hf_pdf
  have : IsProbabilityMeasure νg := isProbabilityMeasure_withDensity_of_prob hg_pdf
  let ν : Fin 6 → Measure E := fun i ↦ if i.1 < 3 then νf else νg
  have : ∀ i : Fin 6, IsProbabilityMeasure (ν i) := fun i ↦ by
    dsimp only [ν]; split_ifs <;> infer_instance
  let Ω := Fin 6 → E
  let P : Measure Ω := Measure.pi ν
  have hP : IsProbabilityMeasure P := inferInstance
  let X₁ : Ω → E := fun ω ↦ ω 0
  let X₂ : Ω → E := fun ω ↦ ω 1
  let X₃ : Ω → E := fun ω ↦ ω 2
  let Y₁ : Ω → E := fun ω ↦ ω 3
  let Y₂ : Ω → E := fun ω ↦ ω 4
  let Y₃ : Ω → E := fun ω ↦ ω 5
  have hlaw_f : ∀ i : Fin 6, i.1 < 3 → HasDensityLaw P volume (fun ω : Ω ↦ ω i) f := fun i hi ↦ by
    refine ⟨hf_pdf, ⟨(measurable_pi_apply i).aemeasurable, ?_⟩⟩
    have hmp := (measurePreserving_eval ν i).map_eq
    simpa [ν, hi] using hmp
  have hlaw_g : ∀ i : Fin 6, ¬ i.1 < 3 → HasDensityLaw P volume (fun ω : Ω ↦ ω i) g := fun i hi ↦ by
    refine ⟨hg_pdf, ⟨(measurable_pi_apply i).aemeasurable, ?_⟩⟩
    have hmp := (measurePreserving_eval ν i).map_eq
    simpa [ν, hi] using hmp
  have hind : iIndepFun (fun (i : Fin 6) (ω : Ω) ↦ ω i) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hX12 : IndepFun X₁ X₂ P := hind.indepFun (by decide : (0 : Fin 6) ≠ 1)
  have hY23 : IndepFun Y₂ Y₃ P := hind.indepFun (by decide : (4 : Fin 6) ≠ 5)
  have hX3Y1 : IndepFun X₃ Y₁ P := hind.indepFun (by decide : (2 : Fin 6) ≠ 3)
  have hball_eq : ∀ (x : E) (t : ℝ), hBall d x t = Metric.ball x t :=
    fun x t ↦ by ext y; simp [hBall_def, d, Metric.mem_ball, dist_comm]
  let ω₂ := (volume (Metric.ball (0 : E) 1)).toReal
  have hω₂_pos : 0 < ω₂ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  have hAhl : IsAhlforsRegularDist volume d (2 : ℝ) := by
    rw [isAhlforsRegularDist_iff]
    refine ⟨⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero⟩, by norm_num,
      ω₂, ω₂, 1, hω₂_pos, hω₂_pos, zero_lt_one, fun x t _ ↦ ⟨?_, fun ht ↦ ?_⟩⟩
    · rw [hball_eq]; exact Metric.isOpen_ball.measurableSet
    · have hm : volume (hBall d x t) = ENNReal.ofReal (ω₂ * t ^ (2 : ℝ)) := by
        rw [hball_eq, Measure.addHaar_ball_of_pos volume x ht.1, finrank_euclideanSpace_fin,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast,
          ← ENNReal.ofReal_toReal Metric.isBounded_ball.measure_lt_top.ne,
          ← ENNReal.ofReal_mul (sq_nonneg t), mul_comm]
      rw [hm]; exact ⟨le_rfl, le_rfl⟩
  have hreg : IsVolumeRegular volume d (fun _ _ ↦ 1) 0 := hAhl.isVolumeRegular 0
  have hf_diff : ∀ᵐ x ∂volume, IsHLebesgueDiffAt volume d f x :=
    lebesgue_diff_of_doubling_metric hf_pdf.2.2.1.locallyIntegrable
  have hg_diff : ∀ᵐ x ∂volume, IsHLebesgueDiffAt volume d g x :=
    lebesgue_diff_of_doubling_metric hg_pdf.2.2.1.locallyIntegrable
  have hf_lip : LipschitzWith 1 f := lipschitzWith_isotropicGaussian_fin2 le_rfl
  have hg_lip : LipschitzWith 1 g := lipschitzWith_isotropicGaussian_fin2 (by norm_num)
  have hf_hold : IsHHolderContinuous d f 1 1 := fun x y ↦ by
    simpa [Real.rpow_one, Real.dist_eq, d] using hf_lip.dist_le_mul x y
  have hg_hold : IsHHolderContinuous d g 1 1 := fun x y ↦ by
    simpa [Real.rpow_one, Real.dist_eq, d] using hg_lip.dist_le_mul x y
  have hosc_of_lip : ∀ {u : E → ℝ}, LipschitzWith 1 u → HasUnifBoundedCenteredOsc volume d u := by
    intro u hu
    rw [hasUnifBoundedCenteredOsc_iff]
    refine ⟨1, 2, zero_lt_one, by norm_num, Filter.Eventually.of_forall fun x t ht ↦ ?_⟩
    have hfin_ball : volume (Metric.ball x t) < ⊤ := Metric.isBounded_ball.measure_lt_top
    have hfin : volume (hBall d x t) < ⊤ := by rwa [hball_eq]
    have hpos : 0 < hBallVolume volume d x t := by
      rw [hBallVolume_def, hball_eq]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume x ht.1).ne' hfin_ball.ne
    have hball_meas : MeasurableSet (hBall d x t) := by
      rw [hball_eq]; exact Metric.isOpen_ball.measurableSet
    have hint_on : IntegrableOn (fun y : E ↦ |u y - u x|) (hBall d x t) volume := by
      rw [hball_eq]
      have hcont : Continuous fun y : E ↦ |u y - u x| := (hu.continuous.sub continuous_const).abs
      exact (hcont.continuousOn.integrableOn_compact
        (isCompact_closedBall x t)).mono_set Metric.ball_subset_closedBall
    have hint : ∫ y in hBall d x t, |u y - u x| ∂volume ≤ ∫ _ in hBall d x t, (1 : ℝ) ∂volume := by
      refine setIntegral_mono_on hint_on (integrableOn_const hfin.ne) hball_meas fun y hy ↦ ?_
      rw [mem_hBall] at hy
      have hy' : dist x y < t := hy
      calc |u y - u x| = dist (u y) (u x) := (Real.dist_eq _ _).symm
        _ ≤ (1 : ℝ≥0) * dist y x := hu.dist_le_mul y x
        _ = dist x y := by rw [NNReal.coe_one, one_mul, dist_comm]
        _ ≤ 1 := (hy'.trans ht.2).le
    rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one, ← hBallVolume_def] at hint
    rw [div_le_iff₀ hpos]
    linarith
  obtain ⟨C_dim, hC_dim_pos, hrate_all⟩ := lp_lipschitz_kolmogorov_rate.{0} 2 (by omega) 1 1
  have hrate_bound := hrate_all
    (hlaw_f 0 (by decide)) (hlaw_f 1 (by decide)) (hlaw_f 2 (by decide))
    (hlaw_g 3 (by decide)) (hlaw_g 4 (by decide)) (hlaw_g 5 (by decide))
    hX12 hY23 hX3Y1 (integrable_sq_isotropicGaussian one_pos)
    (integrable_sq_isotropicGaussian (by norm_num)) hf_lip hg_lip
  exact ⟨Ω, inferInstance, P, X₁, X₂, X₃, Y₁, Y₂, Y₃, f, g, hfg, hP,
    ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero⟩, hAhl, hreg, hf_pdf, hg_pdf,
    hlaw_f 0 (by decide), hlaw_f 1 (by decide), hlaw_f 2 (by decide),
    hlaw_g 3 (by decide), hlaw_g 4 (by decide), hlaw_g 5 (by decide),
    hX12, hY23, hX3Y1, hf_diff, hg_diff, hosc_of_lip hf_lip, hosc_of_lip hg_lip,
    hf_hold, hg_hold, ⟨C_dim, hC_dim_pos, hrate_bound⟩⟩

end JointWitnesses

end Papers.arxiv_2511_04870
