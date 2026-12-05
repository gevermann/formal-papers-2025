module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2508_16306.GaussianSmoothing
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Posterior Disintegration, Fokker–Planck, and Tweedie Identities (`arXiv:2508.16306v1`)

This module establishes the Bayes posterior disintegration `P_{Y | Z = z}` for the rescaled
Gaussian channel, the standardized Gaussian residual law `(Y - Z) / √(e^{2t} - 1) ~ N(0, I_d)`,
the rescaled Fokker–Planck equation `∂_t q_t = e^{2t} Δ q_t`, and the first- and second-order
Tweedie identities (`Lemma A.5`, `Lemma A.6`, and `Lemma A.14`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16306.isProbabilityMeasure_posteriorMeasure`,
  `Papers.arxiv_2508_16306.posterior_compProd_eq`,
  `Papers.arxiv_2508_16306.bind_posteriorMeasure_map_sub_eq_stdGaussian`,
  `Papers.arxiv_2508_16306.integral_posteriorMeasure_standardized_sub`: Bayes posterior
  disintegration and standardized Gaussian residual law.
* `Papers.arxiv_2508_16306.deriv_rescaledDensity_eq_exp_mul_scalarLaplacian`: rescaled
  Fokker–Planck / heat equation `∂_t q_t(z) = e^{2t} Δ q_t(z)`.
* `Papers.arxiv_2508_16306.rescaledScore_eq_posterior_expectation`: `Lemma A.5` first-order
  Tweedie score formula.
* `Papers.arxiv_2508_16306.rescaledScoreJacobian_eq_posterior_covMatrix_sub`: `Lemma A.6`
  second-order Tweedie Jacobian formula.
* `Papers.arxiv_2508_16306.scalarLaplacian_rescaledDensity_div_eq`,
  `Papers.arxiv_2508_16306.scalarLaplacian_rescaledDensity_div_eq_div_add_norm_sq`: `Lemma A.14`
  Laplacian-to-density ratio identities.

## Source correspondence

* `main.tex`, Lemma A.5 (, lines 561–569),
  Lemma A.6 (, lines 571–600), Eq. `\eqref{fpe_rescaled}` (line 664),
  and Lemma A.14 (, lines 822–839).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology ContDiff
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-- The posterior measure `P(dy | z)` is a probability measure for `0 < t`. -/
theorem isProbabilityMeasure_posteriorMeasure {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (posteriorMeasure pData t z) := by
  rw [isProbabilityMeasure_iff, posteriorMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hq_pos : 0 < rescaledDensity pData t z := rescaledDensity_pos pData ht z
  have hint : Integrable (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal y
      (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z /
        rescaledDensity pData t z) pData :=
    (by simpa using integrable_isotropicGaussianPDFReal_left pData (rescaledVariance_pos ht) 1 z
      : Integrable _ pData).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦
      div_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) hq_pos.le),
    integral_div, ← rescaledDensity_def, div_self hq_pos.ne', ENNReal.ofReal_one]

/-- Nonnegative disintegration / Tonelli bridge between `(q_t, P(· | z))` and
`(pData, rescaledOUKernel)`. -/
theorem lintegral_posteriorMeasure_rescaledMarginal {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t)
    {Φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ z, (∫⁻ y, Φ (y, z) ∂posteriorMeasure pData t z) ∂rescaledMarginal pData t =
      ∫⁻ y, (∫⁻ z, Φ (y, z) ∂rescaledOUKernel d t y) ∂pData := by
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  have hq_meas : Measurable (rescaledDensity pData t) :=
    (contDiff_rescaledDensity pData ht).continuous.measurable
  have hq_ofReal : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData t z)) :=
    ENNReal.measurable_ofReal.comp hq_meas
  have hk_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      TauCeti.Probability.multivariateGaussianPDFReal p.1
        (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2) := by
    simpa [one_smul] using measurable_isotropicGaussianPDFReal hv 1
  have hinner_meas : Measurable (fun z ↦ ∫⁻ y, Φ (y, z) ∂posteriorMeasure pData t z) := by
    have heq : (fun z ↦ ∫⁻ y, Φ (y, z) ∂posteriorMeasure pData t z) =
        fun z ↦ ∫⁻ y, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal y
          (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z /
            rescaledDensity pData t z) * Φ (y, z) ∂pData := by
      ext z
      have hwz : Measurable (fun y ↦ ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal y
            (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z /
              rescaledDensity pData t z)) :=
        ENNReal.measurable_ofReal.comp
          ((hk_meas.comp (measurable_id.prodMk measurable_const)).div measurable_const)
      have hΦz : Measurable (fun y ↦ Φ (y, z)) := hΦ.comp (measurable_id.prodMk measurable_const)
      rw [posteriorMeasure_def, lintegral_withDensity_eq_lintegral_mul pData hwz hΦz]
      simp only [Pi.mul_apply]
    rw [heq]
    exact Measurable.lintegral_prod_left
      ((ENNReal.measurable_ofReal.comp (hk_meas.div (hq_meas.comp measurable_snd))).mul hΦ)
  rw [rescaledMarginal_eq_withDensity pData ht,
    lintegral_withDensity_eq_lintegral_mul volume hq_ofReal hinner_meas]
  have hcancel : ∀ z, ENNReal.ofReal (rescaledDensity pData t z) *
      (∫⁻ y, Φ (y, z) ∂posteriorMeasure pData t z) =
      ∫⁻ y, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal y
        (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z) * Φ (y, z) ∂pData := fun z ↦ by
    have hq_pos : 0 < rescaledDensity pData t z := rescaledDensity_pos pData ht z
    have hwz : Measurable (fun y ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal y
        (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z /
          rescaledDensity pData t z)) :=
      ENNReal.measurable_ofReal.comp
        ((hk_meas.comp (measurable_id.prodMk measurable_const)).div measurable_const)
    have hΦz : Measurable (fun y ↦ Φ (y, z)) := hΦ.comp (measurable_id.prodMk measurable_const)
    have hmul : Measurable (fun y ↦ ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal y
          (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z /
            rescaledDensity pData t z) * Φ (y, z)) := hwz.mul hΦz
    rw [posteriorMeasure_def, lintegral_withDensity_eq_lintegral_mul pData hwz hΦz]
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ hmul]
    exact lintegral_congr fun y ↦ by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hq_pos.le, mul_div_cancel₀ _ hq_pos.ne']
  simp only [Pi.mul_apply, hcancel]
  rw [lintegral_lintegral_swap (((ENNReal.measurable_ofReal.comp (hk_meas.comp measurable_swap)).mul
    (hΦ.comp measurable_swap)).aemeasurable)]
  refine lintegral_congr fun y ↦ ?_
  have hΦy : Measurable (fun z ↦ Φ (y, z)) := hΦ.comp (measurable_const.prodMk measurable_id)
  rw [rescaledOUKernel_apply,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hv),
    lintegral_withDensity_eq_lintegral_mul volume
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _) hΦy]
  simp only [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def]

/-- Measurability of the lifted posterior kernel `z ↦ (posteriorMeasure pData t z).map (·, z)`. -/
theorem measurable_posteriorMeasure_pair {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    Measurable (fun z ↦ (posteriorMeasure pData t z).map (fun y ↦ (y, z))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let oneS : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    s.indicator (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
  have hind : Measurable oneS := measurable_const.indicator hs
  have hk_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      TauCeti.Probability.multivariateGaussianPDFReal p.1
        (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2) := by
    simpa [one_smul] using measurable_isotropicGaussianPDFReal (rescaledVariance_pos ht) 1
  have hq_meas : Measurable (rescaledDensity pData t) :=
    (contDiff_rescaledDensity pData ht).continuous.measurable
  have heq : (fun z ↦ (posteriorMeasure pData t z).map (fun y ↦ (y, z)) s) =
      fun z ↦ ∫⁻ y, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal y
        (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z /
          rescaledDensity pData t z) * oneS (y, z) ∂pData := by
    ext z
    have hwz : Measurable (fun y ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal y
        (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z /
          rescaledDensity pData t z)) :=
      ENNReal.measurable_ofReal.comp
        ((hk_meas.comp (measurable_id.prodMk measurable_const)).div measurable_const)
    have hone_z : Measurable (fun y ↦ oneS (y, z)) :=
      hind.comp (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator_one hs]
    change ∫⁻ a, oneS a ∂(posteriorMeasure pData t z).map (fun y ↦ (y, z)) = _
    rw [lintegral_map hind (by fun_prop : Measurable fun y ↦ (y, z)),
      posteriorMeasure_def, lintegral_withDensity_eq_lintegral_mul pData hwz hone_z]
    simp only [Pi.mul_apply]
  rw [heq]
  exact Measurable.lintegral_prod_left
    ((ENNReal.measurable_ofReal.comp (hk_meas.div (hq_meas.comp measurable_snd))).mul hind)

private theorem measurable_rescaledOUKernel_pair (d : ℕ) (t : ℝ) :
    Measurable (fun y ↦ (rescaledOUKernel d t y).map (fun z ↦ (y, z))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let oneS : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    s.indicator (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
  have hind : Measurable oneS := measurable_const.indicator hs
  have heq : (fun y ↦ (rescaledOUKernel d t y).map (fun z ↦ (y, z)) s) =
      fun y ↦ ∫⁻ z, oneS (y, z) ∂rescaledOUKernel d t y := by
    ext y
    rw [← lintegral_indicator_one hs]
    change ∫⁻ a, oneS a ∂(rescaledOUKernel d t y).map (fun z ↦ (y, z)) = _
    rw [lintegral_map hind (by fun_prop : Measurable fun z ↦ (y, z))]
  rw [heq]
  exact Measurable.lintegral_kernel_prod_right (f := fun y z ↦ oneS (y, z)) hind

/-- Measure-level Bayes disintegration identity equating `(Y, Z)` under
`Z ~ q_t, Y | Z ~ posteriorMeasure` with `Y ~ pData, Z | Y ~ N(Y, v(t) I_d)`. -/
theorem posterior_compProd_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    (rescaledMarginal pData t).bind (fun z ↦ (posteriorMeasure pData t z).map (fun y ↦ (y, z))) =
      pData.bind (fun y ↦ (rescaledOUKernel d t y).map (fun z ↦ (y, z))) := by
  ext s hs
  let oneS : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    s.indicator (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
  have hind : Measurable oneS := measurable_const.indicator hs
  rw [Measure.bind_apply hs (measurable_posteriorMeasure_pair pData ht).aemeasurable,
    Measure.bind_apply hs (measurable_rescaledOUKernel_pair d t).aemeasurable]
  have h1 : ∀ z, (posteriorMeasure pData t z).map (fun y ↦ (y, z)) s =
      ∫⁻ y, oneS (y, z) ∂posteriorMeasure pData t z := fun z ↦ by
    rw [← lintegral_indicator_one hs]
    change ∫⁻ a, oneS a ∂(posteriorMeasure pData t z).map (fun y ↦ (y, z)) = _
    rw [lintegral_map hind (by fun_prop : Measurable fun y ↦ (y, z))]
  have h2 : ∀ y, (rescaledOUKernel d t y).map (fun z ↦ (y, z)) s =
      ∫⁻ z, oneS (y, z) ∂rescaledOUKernel d t y := fun y ↦ by
    rw [← lintegral_indicator_one hs]
    change ∫⁻ a, oneS a ∂(rescaledOUKernel d t y).map (fun z ↦ (y, z)) = _
    rw [lintegral_map hind (by fun_prop : Measurable fun z ↦ (y, z))]
  simp_rw [h1, h2]
  exact lintegral_posteriorMeasure_rescaledMarginal pData ht hind

/-- Bochner expectation bridge between `posteriorMeasure` and `rescaledOUKernel`. -/
theorem integral_posteriorMeasure_rescaledMarginal {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t)
    {Φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → E}
    (hΦ : Integrable Φ (pData.bind (fun y ↦ (rescaledOUKernel d t y).map (fun z ↦ (y, z))))) :
    ∫ z, (∫ y, Φ (y, z) ∂posteriorMeasure pData t z) ∂rescaledMarginal pData t =
      ∫ y, (∫ z, Φ (y, z) ∂rescaledOUKernel d t y) ∂pData := by
  have heq := posterior_compProd_eq pData ht
  have hpost_m := measurable_posteriorMeasure_pair pData ht
  have hker_m := measurable_rescaledOUKernel_pair d t
  have hΦ_lhs : Integrable Φ
      ((rescaledMarginal pData t).bind
        (fun z ↦ (posteriorMeasure pData t z).map (fun y ↦ (y, z)))) := by rwa [heq]
  have h_int_eq :
      ∫ p, Φ p ∂((rescaledMarginal pData t).bind
        (fun z ↦ (posteriorMeasure pData t z).map (fun y ↦ (y, z)))) =
      ∫ p, Φ p ∂(pData.bind (fun y ↦ (rescaledOUKernel d t y).map (fun z ↦ (y, z)))) := by rw [heq]
  rw [Measure.integral_bind hpost_m.aemeasurable hΦ_lhs,
    Measure.integral_bind hker_m.aemeasurable hΦ] at h_int_eq
  have hlhs_ae := ((Measure.integrable_bind_iff hpost_m hΦ_lhs.aestronglyMeasurable).mp hΦ_lhs).1
  have hrhs_ae := ((Measure.integrable_bind_iff hker_m hΦ.aestronglyMeasurable).mp hΦ).1
  refine (integral_congr_ae ?_).symm.trans (h_int_eq.trans (integral_congr_ae ?_))
  · filter_upwards [hlhs_ae] with z hz; exact integral_map (by fun_prop) hz.aestronglyMeasurable
  · filter_upwards [hrhs_ae] with y hy; exact integral_map (by fun_prop) hy.aestronglyMeasurable

/-- Under `Z ~ q_t` and `Y | Z = z ~ posteriorMeasure pData t z`, the standardized residual
`(Y - Z) / √(e^{2t} - 1)` has exact law `N(0, I_d)` (`main.tex`, lines 603, 864). -/
theorem bind_posteriorMeasure_map_sub_eq_stdGaussian {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    (rescaledMarginal pData t).bind (fun z ↦
      (posteriorMeasure pData t z).map
        (fun y ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (y - z))) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (p.1 - p.2)
  have hψ : Measurable ψ := by fun_prop
  have heq := congrArg (fun μ ↦ μ.map ψ) (posterior_compProd_eq pData ht)
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  have hker_std : ∀ y : EuclideanSpace ℝ (Fin d),
      ((rescaledOUKernel d t y).map (fun z ↦ (y, z))).map ψ =
        stdGaussian (EuclideanSpace ℝ (Fin d)) := fun y ↦ by
    rw [Measure.map_map hψ (by fun_prop), rescaledOUKernel_apply]
    have hfn : (ψ ∘ fun z : EuclideanSpace ℝ (Fin d) ↦ (y, z)) =
        fun z ↦ ((Real.sqrt (rescaledVariance t))⁻¹ • y) +
          (-(Real.sqrt (rescaledVariance t))⁻¹) • z := by
      ext z; simp [ψ, sub_eq_add_neg]
    rw [hfn, TauCeti.Probability.map_add_smul_multivariateGaussian y
      (Matrix.PosSemidef.one.smul hv.le)]
    have hmean : (Real.sqrt (rescaledVariance t))⁻¹ • y +
        (-(Real.sqrt (rescaledVariance t))⁻¹) • y = 0 := by simp [neg_smul]
    have hcov : (-(Real.sqrt (rescaledVariance t))⁻¹) ^ 2 •
        (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
      rw [neg_sq, inv_pow, Real.sq_sqrt hv.le, smul_smul, inv_mul_cancel₀ hv.ne', one_smul]
    rw [hmean, hcov, ProbabilityTheory.multivariateGaussian_zero_one]
  ext s hs
  have hrhs : (pData.bind (fun y ↦ (rescaledOUKernel d t y).map (fun z ↦ (y, z)))).map ψ s =
      stdGaussian (EuclideanSpace ℝ (Fin d)) s := by
    rw [Measure.map_bind (measurable_rescaledOUKernel_pair d t).aemeasurable hψ.aemeasurable]
    simp_rw [hker_std]
    rw [Measure.bind_apply hs measurable_const.aemeasurable, lintegral_const, measure_univ, mul_one]
  rw [← hrhs, ← heq,
    Measure.map_bind (measurable_posteriorMeasure_pair pData ht).aemeasurable hψ.aemeasurable]
  have hfun : (fun z ↦ (posteriorMeasure pData t z).map
        (fun y ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (y - z))) =
      fun z ↦ ((posteriorMeasure pData t z).map (fun y ↦ (y, z))).map ψ := by
    ext z : 1
    exact (Measure.map_map hψ
      (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ (y, z))).symm
  rw [hfun]

/-- Bochner expectation of any integrable function of `(Y - Z) / √(e^{2t} - 1)` under
`Z ~ q_t, Y | Z ~ posteriorMeasure` equals its expectation under `stdGaussian`. -/
theorem integral_posteriorMeasure_standardized_sub {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) {g : EuclideanSpace ℝ (Fin d) → E}
    (hg : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ z, (∫ y, g ((Real.sqrt (rescaledVariance t))⁻¹ • (y - z)) ∂posteriorMeasure pData t z)
      ∂rescaledMarginal pData t =
      ∫ η, g η ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (p.1 - p.2)
  have hψ : Measurable ψ := by fun_prop
  have hmap_ker : Measurable (fun z ↦
      (posteriorMeasure pData t z).map
        (fun y ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (y - z))) := by
    have hfn : (fun z ↦ (posteriorMeasure pData t z).map
        (fun y ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (y - z))) =
        fun z ↦ ((posteriorMeasure pData t z).map (fun y ↦ (y, z))).map ψ := by
      ext z s hs; rw [Measure.map_map hψ (by fun_prop)]; rfl
    rw [hfn]; exact (Measure.measurable_map ψ hψ).comp (measurable_posteriorMeasure_pair pData ht)
  have hlaw := bind_posteriorMeasure_map_sub_eq_stdGaussian pData ht
  have hg_bind : Integrable g ((rescaledMarginal pData t).bind (fun z ↦
      (posteriorMeasure pData t z).map
        (fun y ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (y - z)))) := by rwa [hlaw]
  have h_eq : ∫ η, g η ∂((rescaledMarginal pData t).bind (fun z ↦
      (posteriorMeasure pData t z).map
        (fun y ↦ (Real.sqrt (rescaledVariance t))⁻¹ • (y - z)))) =
      ∫ η, g η ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by rw [hlaw]
  rw [Measure.integral_bind hmap_ker.aemeasurable hg_bind] at h_eq
  have hae := ((Measure.integrable_bind_iff hmap_ker hg_bind.aestronglyMeasurable).mp hg_bind).1
  refine (integral_congr_ae ?_).trans h_eq
  filter_upwards [hae] with z hz
  exact (integral_map (by fun_prop) hz.aestronglyMeasurable).symm

/-! ### Explicit Kernel Derivatives and Rescaled Fokker–Planck Equation -/

private theorem hasFDerivAt_gaussPDF {d : ℕ} {v : ℝ} (hv : 0 < v)
    (y z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gaussPDF d v y)
      (gaussPDF d v y z • innerSL ℝ (v⁻¹ • (y - z))) z := by
  have hnorm : HasFDerivAt (fun w ↦ ‖w - y‖ ^ 2) (innerSL ℝ ((2 : ℝ) • (z - y))) z := by
    refine (hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub y z)).congr_fderiv
      ?_
    ext h
    simp
  have harg : HasFDerivAt (fun w ↦ -‖w - y‖ ^ 2 / (2 * v))
      (innerSL ℝ (v⁻¹ • (y - z))) z := by
    have hfn : (fun w ↦ -‖w - y‖ ^ 2 / (2 * v)) = fun w ↦ (2 * v)⁻¹ * (-(‖w - y‖ ^ 2)) := by
      ext w; ring
    rw [hfn]
    refine ((hnorm.neg).const_mul (2 * v)⁻¹).congr_fderiv ?_
    ext h
    simp only [smul_apply, neg_apply, innerSL_apply_apply, real_inner_smul_left,
      inner_sub_left, smul_eq_mul]
    have hv_ne : v ≠ 0 := hv.ne'
    field_simp
    ring
  have hfn_gauss : gaussPDF d v y =
      fun w ↦ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖w - y‖ ^ 2 / (2 * v)) :=
    funext fun w ↦ gaussPDF_def d v y w
  rw [hfn_gauss]
  refine (((Real.hasDerivAt_exp _).comp_hasFDerivAt z harg).const_mul
    ((2 * Real.pi * v) ^ (-(d : ℝ) / 2))).congr_fderiv ?_
  ext h
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private theorem coordDeriv_gaussPDF {d : ℕ} {v : ℝ} (hv : 0 < v) (i : Fin d)
    (y z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i (gaussPDF d v y) z = gaussPDF d v y z * (v⁻¹ * (y i - z i)) := by
  rw [coordDeriv_def, (hasFDerivAt_gaussPDF hv y z).fderiv, smul_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right]; simp

private theorem coordDeriv_coordDeriv_gaussPDF {d : ℕ} {v : ℝ} (hv : 0 < v) (i j : Fin d)
    (y z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv j (coordDeriv i (gaussPDF d v y)) z =
      gaussPDF d v y z *
        ((v⁻¹ * (y i - z i)) * (v⁻¹ * (y j - z j)) - v⁻¹ * (if j = i then 1 else 0)) := by
  have hfn : coordDeriv i (gaussPDF d v y) = fun w ↦ gaussPDF d v y w * (v⁻¹ * (y i - w i)) :=
    funext fun w ↦ coordDeriv_gaussPDF hv i y w
  let proj_i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ v⁻¹ * (y i - w i))
      (-v⁻¹ • proj_i) z := by
    have hsub : (fun w : EuclideanSpace ℝ (Fin d) ↦ v⁻¹ * (y i - w i)) =
        fun w ↦ v⁻¹ * y i - v⁻¹ * proj_i w := by
      ext w; simp [proj_i, EuclideanSpace.inner_single_left, mul_sub]
    rw [hsub]
    convert (hasFDerivAt_const (v⁻¹ * y i) z).sub (proj_i.hasFDerivAt.const_mul v⁻¹) using 1
    ext h; simp [proj_i, EuclideanSpace.inner_single_left]
  rw [hfn, coordDeriv_def, ((hasFDerivAt_gaussPDF hv y z).fun_mul hlin).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, proj_i,
    EuclideanSpace.inner_single_right, PiLp.single_apply,
    conj_trivial, one_mul, smul_eq_mul, PiLp.smul_apply, PiLp.sub_apply]
  ring

/-- Integral formulas for `∂_t q_t`, `∂_i q_t`, and `∂_j ∂_i q_t` via differentiation under the
data integral. -/
theorem rescaledDensity_partials_eq_integral {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    (deriv (fun τ ↦ rescaledDensity pData τ z) t =
      ∫ y, Real.exp (2 * t) * (gaussPDF d (rescaledVariance t) y z *
        (‖y - z‖ ^ 2 / (rescaledVariance t) ^ 2 - (d : ℝ) / rescaledVariance t)) ∂pData) ∧
    (∀ i : Fin d, coordDeriv i (rescaledDensity pData t) z =
      ∫ y, gaussPDF d (rescaledVariance t) y z *
        ((rescaledVariance t)⁻¹ * (y i - z i)) ∂pData) ∧
    (∀ i j : Fin d, coordDeriv j (coordDeriv i (rescaledDensity pData t)) z =
      ∫ y, gaussPDF d (rescaledVariance t) y z *
        (((rescaledVariance t)⁻¹ * (y i - z i)) * ((rescaledVariance t)⁻¹ * (y j - z j)) -
          (rescaledVariance t)⁻¹ * (if j = i then 1 else 0)) ∂pData) := by
  obtain ⟨G, hG, hG_eq, hG_bdd⟩ :=
    exists_norm_iteratedFDeriv_clamped_le (d := d) (a := t / 2) (b := t + 1)
      (by linarith) (by linarith)
  choose C hC using hG_bdd
  have ht_mem : t ∈ Ioo (t / 2) (t + 1) := ⟨by linarith, by linarith⟩
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  let Q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ ∫ y, G (q + (0, -y)) ∂pData
  have hQ_eq : ∀ τ ∈ Ioo (t / 2) (t + 1), ∀ w : EuclideanSpace ℝ (Fin d),
      rescaledDensity pData τ w = Q (τ, w) := fun τ hτ w ↦ by
    rw [rescaledDensity_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hadd : (τ, w) + (0, -y) = (τ, w - y) := by ext <;> simp [sub_eq_add_neg]
    rw [hadd, hG_eq τ hτ (w - y),
      isotropicGaussianPDFReal_eq (rescaledVariance_pos (by linarith [hτ.1])),
      gaussPDF_def, gaussPDF_def, sub_zero]
  have hC0 : ∀ q, ‖G q‖ ≤ C 0 := fun q ↦ by simpa using hC 0 q
  have hC1 : ∀ q, ‖fderiv ℝ G q‖ ≤ C 1 := fun q ↦ by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ G), norm_iteratedFDeriv_fderiv]
    exact hC 1 q
  obtain ⟨hQ_fd_tz, hG_int_tz⟩ := fderiv_clamped_integral pData (hG.of_le (by simp)) hC0 hC1 (t, z)
  have hG_eq_gauss : ∀ τ ∈ Ioo (t / 2) (t + 1), ∀ y w : EuclideanSpace ℝ (Fin d),
      G ((τ, w) + (0, -y)) = gaussPDF d (rescaledVariance τ) y w := fun τ hτ y w ↦ by
    have hadd : (τ, w) + (0, -y) = (τ, w - y) := by ext <;> simp [sub_eq_add_neg]
    rw [hadd, hG_eq τ hτ (w - y), gaussPDF_def, gaussPDF_def, sub_zero]
  refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hev : (fun τ ↦ rescaledDensity pData τ z) =ᶠ[𝓝 t] fun τ ↦ Q (τ, z) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with τ hτ using hQ_eq τ hτ z
    let emb1 : ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have hemb1 : ∀ τ, (τ, z) = (0, z) + emb1 τ := fun τ ↦ by ext <;> simp [emb1]
    have h1_line : HasFDerivAt (fun τ ↦ (0, z) + emb1 τ) emb1 t :=
      ((emb1.hasFDerivAt).const_add (0, z))
    have hcomp_t : HasDerivAt (fun τ ↦ Q (τ, z))
        ((∫ y, fderiv ℝ (fun r ↦ G (r + (0, -y))) (t, z) ∂pData) (1, 0)) t := by
      have hQ_fd_tz' : HasFDerivAt Q
          (∫ y, fderiv ℝ (fun r ↦ G (r + (0, -y))) (t, z) ∂pData) ((0, z) + emb1 t) := by
        rw [← hemb1 t]; exact hQ_fd_tz
      have hfn : (fun τ ↦ Q (τ, z)) = fun τ ↦ Q ((0, z) + emb1 τ) :=
        funext fun τ ↦ by rw [hemb1 τ]
      have hfd : HasFDerivAt (fun τ ↦ Q (τ, z))
          ((∫ y, fderiv ℝ (fun r ↦ G (r + (0, -y))) (t, z) ∂pData).comp emb1) t := by
        rw [hfn]; exact hQ_fd_tz'.comp t h1_line
      simpa [emb1] using hfd.hasDerivAt
    rw [hev.deriv_eq, hcomp_t.deriv, ContinuousLinearMap.integral_apply hG_int_tz]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hgy_diff : DifferentiableAt ℝ (fun r ↦ G (r + (0, -y))) (t, z) :=
      ((hG.comp (contDiff_id.add contDiff_const)).differentiable (by simp)) (t, z)
    have hcomp_y : HasDerivAt (fun τ ↦ G ((τ, z) + (0, -y)))
        (fderiv ℝ (fun r ↦ G (r + (0, -y))) (t, z) (1, 0)) t := by
      have hgy_fd : HasFDerivAt (fun r ↦ G (r + (0, -y)))
          (fderiv ℝ (fun r ↦ G (r + (0, -y))) (t, z)) ((0, z) + emb1 t) := by
        rw [← hemb1 t]; exact hgy_diff.hasFDerivAt
      have hfn : (fun τ ↦ G ((τ, z) + (0, -y))) =
          fun τ ↦ (fun r ↦ G (r + (0, -y))) ((0, z) + emb1 τ) :=
        funext fun τ ↦ by rw [hemb1 τ]
      have hfd : HasFDerivAt (fun τ ↦ G ((τ, z) + (0, -y)))
          ((fderiv ℝ (fun r ↦ G (r + (0, -y))) (t, z)).comp emb1) t := by
        rw [hfn]; exact hgy_fd.comp (g := fun r ↦ G (r + (0, -y))) t h1_line
      simpa [emb1] using hfd.hasDerivAt
    have hev_y : (fun τ ↦ G ((τ, z) + (0, -y))) =ᶠ[𝓝 t]
        fun τ ↦ TauCeti.heatKernel (rescaledVariance τ / 2) (z - y) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with τ hτ
      rw [hG_eq_gauss τ hτ y z, gaussPDF_eq_heatKernel]
    have hv_deriv : HasDerivAt (fun u ↦ rescaledVariance u / 2) (Real.exp (2 * t)) t := by
      have hd1 : HasDerivAt (fun u ↦ Real.exp (2 * u) - 1) (Real.exp (2 * t) * 2) t := by
        simpa using ((Real.hasDerivAt_exp (2 * t)).comp t
          ((hasDerivAt_id t).const_mul 2)).sub_const 1
      convert hd1.div_const 2 using 1
      · ext u; rw [rescaledVariance_def]
      · ring
    have hhk := (TauCeti.hasDerivAt_heatKernel (by positivity : 0 < rescaledVariance t / 2)
      (z - y)).comp t hv_deriv
    rw [TauCeti.laplacian_heatKernel, finrank_euclideanSpace_fin,
      ← gaussPDF_eq_heatKernel, norm_sub_rev z y] at hhk
    have hhk_eq : (fun τ ↦ TauCeti.heatKernel (rescaledVariance τ / 2) (z - y)) =
        (fun s ↦ TauCeti.heatKernel s (z - y)) ∘ fun u ↦ rescaledVariance u / 2 := rfl
    rw [hcomp_y.deriv.symm, hev_y.deriv_eq, hhk_eq, hhk.deriv]
    have hv_ne : rescaledVariance t ≠ 0 := hv.ne'
    field_simp; ring
  · have hQt : rescaledDensity pData t = fun w ↦ Q (t, w) := funext fun w ↦ hQ_eq t ht_mem w
    let emb : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have hemb : ∀ w, (t, w) = (t, (0 : EuclideanSpace ℝ (Fin d))) + emb w := fun w ↦ by
      ext <;> simp [emb]
    have h2 : HasFDerivAt (fun w ↦ (t, (0 : EuclideanSpace ℝ (Fin d))) + emb w) emb z :=
      emb.hasFDerivAt.const_add (t, (0 : EuclideanSpace ℝ (Fin d)))
    have hcomp_z : HasFDerivAt (fun w ↦ Q (t, w)) ((fderiv ℝ Q (t, z)).comp emb) z := by
      have h1 : HasFDerivAt Q (fderiv ℝ Q (t, z))
          ((t, (0 : EuclideanSpace ℝ (Fin d))) + emb z) := by
        rw [← hemb z]; exact hQ_fd_tz.fderiv ▸ hQ_fd_tz
      have hfn : (fun w ↦ Q (t, w)) = fun w ↦ Q ((t, (0 : EuclideanSpace ℝ (Fin d))) + emb w) :=
        funext fun w ↦ by rw [hemb w]
      rw [hfn]; exact h1.comp z h2
    rw [hQt, coordDeriv_def, hcomp_z.fderiv, hQ_fd_tz.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.integral_apply hG_int_tz]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hgy_diff : DifferentiableAt ℝ (fun r ↦ G (r + (0, -y))) (t, z) :=
      ((hG.comp (contDiff_id.add contDiff_const)).differentiable (by simp)) (t, z)
    have hcy : HasFDerivAt (fun w ↦ G ((t, w) + (0, -y)))
        ((fderiv ℝ (fun r ↦ G (r + (0, -y))) (t, z)).comp emb) z := by
      have h1 : HasFDerivAt (fun r ↦ G (r + (0, -y)))
          (fderiv ℝ (fun r ↦ G (r + (0, -y))) (t, z))
          ((t, (0 : EuclideanSpace ℝ (Fin d))) + emb z) := by
        rw [← hemb z]; exact hgy_diff.hasFDerivAt
      have hfn : (fun w ↦ G ((t, w) + (0, -y))) =
          fun w ↦ (fun r ↦ G (r + (0, -y))) ((t, (0 : EuclideanSpace ℝ (Fin d))) + emb w) :=
        funext fun w ↦ by rw [hemb w]
      rw [hfn]; exact h1.comp (g := fun r ↦ G (r + (0, -y))) z h2
    have heq_fn : (fun w ↦ G ((t, w) + (0, -y))) = gaussPDF d (rescaledVariance t) y :=
      funext fun w ↦ hG_eq_gauss t ht_mem y w
    rw [← coordDeriv_gaussPDF hv i y z, ← heq_fn, coordDeriv_def, hcy.fderiv,
      ContinuousLinearMap.comp_apply]
  · let ei : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single i 1)
    let K1 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ fderiv ℝ G q ei
    have hK1_smooth : ContDiff ℝ ∞ K1 :=
      ((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    have hei_norm : ‖ei‖ = 1 := by simp [ei, Prod.norm_def]
    have hK1_0 : ∀ q, ‖K1 q‖ ≤ C 1 := fun q ↦ by
      calc ‖fderiv ℝ G q ei‖ ≤ ‖fderiv ℝ G q‖ * ‖ei‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ G q‖ := by rw [hei_norm, mul_one]
        _ ≤ C 1 := hC1 q
    have hK1_1 : ∀ q, ‖fderiv ℝ K1 q‖ ≤ C 2 := fun q ↦ by
      let ev : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ ei
      have hev_norm : ‖ev‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
        simpa [ev, hei_norm] using L.le_opNorm ei
      have hfd_G : DifferentiableAt ℝ (fderiv ℝ G) q :=
        ((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) q
      have hK1_fd_eq : fderiv ℝ K1 q = ev.comp (fderiv ℝ (fderiv ℝ G) q) :=
        (ev.hasFDerivAt.comp q hfd_G.hasFDerivAt).fderiv
      rw [hK1_fd_eq]
      calc ‖ev.comp (fderiv ℝ (fderiv ℝ G) q)‖
          ≤ ‖ev‖ * ‖fderiv ℝ (fderiv ℝ G) q‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖iteratedFDeriv ℝ 2 G q‖ := by
            refine mul_le_mul hev_norm ?_ (norm_nonneg _) zero_le_one
            rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ G)),
              norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
        _ ≤ C 2 := by rw [one_mul]; exact hC 2 q
    let emb : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have hemb : ∀ w, (t, w) = (t, (0 : EuclideanSpace ℝ (Fin d))) + emb w := fun w ↦ by
      ext <;> simp [emb]
    have hcd1_fn : coordDeriv i (rescaledDensity pData t) =
        fun w ↦ ∫ y, K1 ((t, w) + (0, -y)) ∂pData := by
      ext w
      obtain ⟨hQ_fd_tw, hG_int_tw⟩ :=
        fderiv_clamped_integral pData (hG.of_le (by simp)) hC0 hC1 (t, w)
      have hQt : rescaledDensity pData t = fun u ↦ Q (t, u) := funext fun u ↦ hQ_eq t ht_mem u
      have h2 : HasFDerivAt (fun u ↦ (t, (0 : EuclideanSpace ℝ (Fin d))) + emb u) emb w :=
        emb.hasFDerivAt.const_add (t, (0 : EuclideanSpace ℝ (Fin d)))
      have hcomp_w : HasFDerivAt (fun u ↦ Q (t, u))
          ((∫ y, fderiv ℝ (fun r ↦ G (r + (0, -y))) (t, w) ∂pData).comp emb) w := by
        have h1 : HasFDerivAt Q (∫ y, fderiv ℝ (fun r ↦ G (r + (0, -y))) (t, w) ∂pData)
            ((t, (0 : EuclideanSpace ℝ (Fin d))) + emb w) := by
          rw [← hemb w]; exact hQ_fd_tw
        have hfn : (fun u ↦ Q (t, u)) = fun u ↦ Q ((t, (0 : EuclideanSpace ℝ (Fin d))) + emb u) :=
          funext fun u ↦ by rw [hemb u]
        rw [hfn]; exact h1.comp w h2
      rw [hQt, coordDeriv_def, hcomp_w.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.integral_apply hG_int_tw]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hemb_ei : emb (EuclideanSpace.single i 1) = ei := rfl
      rw [hemb_ei, fderiv_comp_add_right]
    obtain ⟨hK1_fd, hK1_int⟩ :=
      fderiv_clamped_integral pData (hK1_smooth.of_le (by simp)) hK1_0 hK1_1 (t, z)
    have h2 : HasFDerivAt (fun u ↦ (t, (0 : EuclideanSpace ℝ (Fin d))) + emb u) emb z :=
      emb.hasFDerivAt.const_add (t, (0 : EuclideanSpace ℝ (Fin d)))
    have hcomp_k1 : HasFDerivAt (fun w ↦ ∫ y, K1 ((t, w) + (0, -y)) ∂pData)
        ((∫ y, fderiv ℝ (fun r ↦ K1 (r + (0, -y))) (t, z) ∂pData).comp emb) z := by
      have h1 : HasFDerivAt (fun q ↦ ∫ y, K1 (q + (0, -y)) ∂pData)
          (∫ y, fderiv ℝ (fun r ↦ K1 (r + (0, -y))) (t, z) ∂pData)
          ((t, (0 : EuclideanSpace ℝ (Fin d))) + emb z) := by
        rw [← hemb z]; exact hK1_fd
      have hfn : (fun w ↦ ∫ y, K1 ((t, w) + (0, -y)) ∂pData) =
          fun w ↦ (fun q ↦ ∫ y, K1 (q + (0, -y)) ∂pData)
            ((t, (0 : EuclideanSpace ℝ (Fin d))) + emb w) :=
        funext fun w ↦ by rw [hemb w]
      rw [hfn]; exact h1.comp z h2
    rw [hcd1_fn, coordDeriv_def, hcomp_k1.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.integral_apply hK1_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hk1_fn : (fun w ↦ K1 ((t, w) + (0, -y))) =
        coordDeriv i (gaussPDF d (rescaledVariance t) y) := by
      ext w
      have hgy_diff : DifferentiableAt ℝ (fun r ↦ G (r + (0, -y))) (t, w) :=
        ((hG.comp (contDiff_id.add contDiff_const)).differentiable (by simp)) (t, w)
      have h2w : HasFDerivAt (fun u ↦ (t, (0 : EuclideanSpace ℝ (Fin d))) + emb u) emb w :=
        emb.hasFDerivAt.const_add (t, (0 : EuclideanSpace ℝ (Fin d)))
      have hcy : HasFDerivAt (fun u ↦ G ((t, u) + (0, -y)))
          ((fderiv ℝ (fun r ↦ G (r + (0, -y))) (t, w)).comp emb) w := by
        have h1 : HasFDerivAt (fun r ↦ G (r + (0, -y)))
            (fderiv ℝ (fun r ↦ G (r + (0, -y))) (t, w))
            ((t, (0 : EuclideanSpace ℝ (Fin d))) + emb w) := by
          rw [← hemb w]; exact hgy_diff.hasFDerivAt
        have hfn : (fun u ↦ G ((t, u) + (0, -y))) =
            fun u ↦ (fun r ↦ G (r + (0, -y))) ((t, (0 : EuclideanSpace ℝ (Fin d))) + emb u) :=
          funext fun u ↦ by rw [hemb u]
        rw [hfn]; exact h1.comp (g := fun r ↦ G (r + (0, -y))) w h2w
      have heq_fn : (fun u ↦ G ((t, u) + (0, -y))) = gaussPDF d (rescaledVariance t) y :=
        funext fun u ↦ hG_eq_gauss t ht_mem y u
      rw [← heq_fn, coordDeriv_def, hcy.fderiv, ContinuousLinearMap.comp_apply]
      change K1 ((t, w) + (0, -y)) = fderiv ℝ (fun r ↦ G (r + (0, -y))) (t, w) ei
      rw [fderiv_comp_add_right]
    have hk1y_diff : DifferentiableAt ℝ (fun r ↦ K1 (r + (0, -y))) (t, z) :=
      ((hK1_smooth.comp (contDiff_id.add contDiff_const)).differentiable (by simp)) (t, z)
    have hcy2 : HasFDerivAt (fun w ↦ K1 ((t, w) + (0, -y)))
        ((fderiv ℝ (fun r ↦ K1 (r + (0, -y))) (t, z)).comp emb) z := by
      have h1 : HasFDerivAt (fun r ↦ K1 (r + (0, -y)))
          (fderiv ℝ (fun r ↦ K1 (r + (0, -y))) (t, z))
          ((t, (0 : EuclideanSpace ℝ (Fin d))) + emb z) := by
        rw [← hemb z]; exact hk1y_diff.hasFDerivAt
      have hfn : (fun w ↦ K1 ((t, w) + (0, -y))) =
          fun w ↦ (fun r ↦ K1 (r + (0, -y))) ((t, (0 : EuclideanSpace ℝ (Fin d))) + emb w) :=
        funext fun w ↦ by rw [hemb w]
      rw [hfn]; exact h1.comp z h2
    dsimp only
    rw [← coordDeriv_coordDeriv_gaussPDF hv i j y z, ← hk1_fn, coordDeriv_def, hcy2.fderiv,
      ContinuousLinearMap.comp_apply]

private theorem scalarLaplacian_rescaledDensity_eq_integral {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    scalarLaplacian (rescaledDensity pData t) z =
      ∫ y, gaussPDF d (rescaledVariance t) y z *
        (‖y - z‖ ^ 2 / (rescaledVariance t) ^ 2 - (d : ℝ) / rescaledVariance t) ∂pData := by
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  let v := rescaledVariance t
  rw [scalarLaplacian_def]
  simp_rw [(rescaledDensity_partials_eq_integral pData ht z).2.2 _ _, ite_true]
  have hint : ∀ i : Fin d, Integrable (fun y ↦ gaussPDF d v y z *
      ((v⁻¹ * (y i - z i)) * (v⁻¹ * (y i - z i)) - v⁻¹ * 1)) pData := fun i ↦ by
    let C : ℝ := (v⁻¹ ^ 2 + v⁻¹) *
      ((2 * Real.pi * v) ^ (-(d : ℝ) / 2) *
        ((2 : ℕ).factorial / Real.sqrt (2 * v)⁻¹ ^ 2 *
          Real.exp (Real.sqrt (2 * v)⁻¹ + 1 / 4)))
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussPDF d v y z *
        ((v⁻¹ * (y i - z i)) * (v⁻¹ * (y i - z i)) - v⁻¹ * 1)) := by
      simp_rw [gaussPDF_def]; fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall fun y ↦ ?_)
    have hyi : |y i - z i| ≤ ‖y - z‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - z) i
    have hsq : (y i - z i) ^ 2 ≤ (1 + ‖y - z‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hyi.trans (by linarith)) 2
    have hone : (1 : ℝ) ≤ (1 + ‖y - z‖) ^ 2 := by nlinarith [norm_nonneg (y - z)]
    rw [norm_mul, Real.norm_of_nonneg (gaussPDF_pos hv y z).le, Real.norm_eq_abs]
    have habs : |(v⁻¹ * (y i - z i)) * (v⁻¹ * (y i - z i)) - v⁻¹ * 1| ≤
        (v⁻¹ ^ 2 + v⁻¹) * (1 + ‖y - z‖) ^ 2 := by
      calc
        |(v⁻¹ * (y i - z i)) * (v⁻¹ * (y i - z i)) - v⁻¹ * 1|
          ≤ |(v⁻¹ * (y i - z i)) * (v⁻¹ * (y i - z i))| + |v⁻¹ * 1| := abs_sub _ _
        _ = v⁻¹ ^ 2 * (y i - z i) ^ 2 + v⁻¹ * 1 := by
            rw [mul_one, abs_of_nonneg (inv_nonneg.mpr hv.le),
              show (v⁻¹ * (y i - z i)) * (v⁻¹ * (y i - z i)) = v⁻¹ ^ 2 * (y i - z i) ^ 2 by ring,
              abs_of_nonneg (by positivity)]
        _ ≤ (v⁻¹ ^ 2 + v⁻¹) * (1 + ‖y - z‖) ^ 2 := by
            nlinarith [inv_nonneg.mpr hv.le, sq_nonneg v⁻¹]
    exact (mul_le_mul_of_nonneg_left habs (gaussPDF_pos hv y z).le).trans
      ((by ring : gaussPDF d v y z * ((v⁻¹ ^ 2 + v⁻¹) * (1 + ‖y - z‖) ^ 2) =
        (v⁻¹ ^ 2 + v⁻¹) * ((1 + ‖y - z‖) ^ 2 * gaussPDF d v y z)) ▸
        mul_le_mul_of_nonneg_left (norm_pow_mul_gaussPDF_le hv 2 y z) (by positivity))
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum]; congr 1
  have hnorm_sq : ‖y - z‖ ^ 2 = ∑ i : Fin d, (y i - z i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, hnorm_sq,
    show ∑ x : Fin d, (v⁻¹ * (y x - z x)) * (v⁻¹ * (y x - z x)) =
      v⁻¹ ^ 2 * ∑ x : Fin d, (y x - z x) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

/-- Rescaled Fokker–Planck / heat equation (`Eq. \eqref{fpe_rescaled}`, `main.tex`, line 664):
`∂_t q_t(z) = e^{2t} Δ q_t(z)` for `0 < t`. -/
theorem deriv_rescaledDensity_eq_exp_mul_scalarLaplacian {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    deriv (fun τ ↦ rescaledDensity pData τ z) t =
      Real.exp (2 * t) * scalarLaplacian (rescaledDensity pData t) z := by
  rw [(rescaledDensity_partials_eq_integral pData ht z).1,
    scalarLaplacian_rescaledDensity_eq_integral pData ht z, ← integral_const_mul]

/-! ### Section 3: Tweedie Identities (`Lemma A.5`, `Lemma A.6`, `Lemma A.14`) -/

private lemma hasFDerivAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun w ↦ f w / g w)
      ((g x ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have hinv : HasFDerivAt (fun w ↦ (g w)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    ((hasDerivAt_inv hg0).comp_hasFDerivAt x hg)
  have hmul := hf.fun_mul hinv
  have hfn : (fun w ↦ f w * (g w)⁻¹) = fun w ↦ f w / g w :=
    funext fun w ↦ (div_eq_mul_inv _ _).symm
  rw [hfn] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
  field_simp
  ring

/-- Any continuous function of polynomial growth in `‖y - z‖` is integrable under the
posterior measure `P(dy | z)` for `0 < t`. -/
theorem integrable_posteriorMeasure_of_poly_growth {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_cont : Continuous f)
    {C : ℝ} {N : ℕ} (hC : 0 ≤ C) (hf_bdd : ∀ y, ‖f y‖ ≤ C * (1 + ‖y - z‖) ^ N) :
    Integrable f (posteriorMeasure pData t z) := by
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  have hq_pos : 0 < rescaledDensity pData t z := rescaledDensity_pos pData ht z
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal y
      (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z / rescaledDensity pData t z)
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp
      ((((by simpa [one_smul] using measurable_isotropicGaussianPDFReal hv 1 :
          Measurable fun p : EuclideanSpace ℝ (Fin d) × _ ↦ _).comp
        (measurable_id.prodMk measurable_const))).div measurable_const)
  have hw_lt_top : ∀ᵐ y ∂pData, w y < ⊤ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [posteriorMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable hw_lt_top]
  let B : ℝ := (rescaledDensity pData t z)⁻¹ * C *
    ((2 * Real.pi * rescaledVariance t) ^ (-(d : ℝ) / 2) *
      ((N.factorial : ℝ) / Real.sqrt (2 * rescaledVariance t)⁻¹ ^ N *
        Real.exp (Real.sqrt (2 * rescaledVariance t)⁻¹ + 1 / 4)))
  have hcont_smul : Continuous fun y ↦
      (gaussPDF d (rescaledVariance t) y z / rescaledDensity pData t z) • f y :=
    (((by simp_rw [gaussPDF_def]; fun_prop :
      Continuous fun y ↦ gaussPDF d (rescaledVariance t) y z).div_const _).smul hf_cont)
  have hsmul_meas : AEStronglyMeasurable (fun y ↦ (w y).toReal • f y) pData := by
    refine hcont_smul.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [w]
    rw [ENNReal.toReal_ofReal (div_nonneg (gaussPDF_pos hv y z).le hq_pos.le
      |> fun h ↦ by rwa [isotropicGaussianPDFReal_eq hv]),
      isotropicGaussianPDFReal_eq hv]
  refine Integrable.of_bound hsmul_meas B (Filter.Eventually.of_forall fun y ↦ ?_)
  have hw_eq : (w y).toReal = gaussPDF d (rescaledVariance t) y z / rescaledDensity pData t z := by
    simp only [w, isotropicGaussianPDFReal_eq hv]
    exact ENNReal.toReal_ofReal (div_nonneg (gaussPDF_pos hv y z).le hq_pos.le)
  rw [norm_smul, hw_eq, Real.norm_of_nonneg (div_nonneg (gaussPDF_pos hv y z).le hq_pos.le)]
  calc
    gaussPDF d (rescaledVariance t) y z / rescaledDensity pData t z * ‖f y‖
      ≤ gaussPDF d (rescaledVariance t) y z / rescaledDensity pData t z *
          (C * (1 + ‖y - z‖) ^ N) :=
        mul_le_mul_of_nonneg_left (hf_bdd y) (div_nonneg (gaussPDF_pos hv y z).le hq_pos.le)
    _ = (rescaledDensity pData t z)⁻¹ * C *
          ((1 + ‖y - z‖) ^ N * gaussPDF d (rescaledVariance t) y z) := by ring
    _ ≤ B := mul_le_mul_of_nonneg_left (norm_pow_mul_gaussPDF_le hv N y z) (by positivity)

/-- Posterior expectation written as `q_t(z)⁻¹ • ∫ y, gaussPDF d v y z • f y ∂pData`. -/
theorem integral_posteriorMeasure_eq {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ y, f y ∂posteriorMeasure pData t z =
      (rescaledDensity pData t z)⁻¹ •
        ∫ y, gaussPDF d (rescaledVariance t) y z • f y ∂pData := by
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  have hq_pos : 0 < rescaledDensity pData t z := rescaledDensity_pos pData ht z
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal y
      (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z / rescaledDensity pData t z)
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp
      ((((by simpa [one_smul] using measurable_isotropicGaussianPDFReal hv 1 :
          Measurable fun p : EuclideanSpace ℝ (Fin d) × _ ↦ _).comp
        (measurable_id.prodMk measurable_const))).div measurable_const)
  rw [posteriorMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [w, isotropicGaussianPDFReal_eq hv]
  rw [ENNReal.toReal_ofReal (div_nonneg (gaussPDF_pos hv y z).le hq_pos.le),
    div_eq_inv_mul, mul_smul]

/-- **Lemma A.5** (, `main.tex`, lines 561–569): first-order Tweedie identity
expressing the rescaled score as the posterior expectation of `(y - z) / (e^{2t} - 1)`. -/
theorem rescaledScore_eq_posterior_expectation {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    rescaledScore pData t z =
      ∫ y, (rescaledVariance t)⁻¹ • (y - z) ∂posteriorMeasure pData t z := by
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  have hq_pos : 0 < rescaledDensity pData t z := rescaledDensity_pos pData ht z
  have hint : Integrable (fun y ↦ (rescaledVariance t)⁻¹ • (y - z))
      (posteriorMeasure pData t z) := by
    refine integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop)
      (C := (rescaledVariance t)⁻¹) (N := 1) (inv_nonneg.mpr hv.le) fun y ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), pow_one]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hv.le)
  ext i
  have hproj := ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) hint
  have heval : (∫ y, (rescaledVariance t)⁻¹ • (y - z) ∂posteriorMeasure pData t z) i =
      ∫ y, (rescaledVariance t)⁻¹ * (y i - z i) ∂posteriorMeasure pData t z := by
    simpa [EuclideanSpace.proj] using hproj.symm
  rw [heval, integral_posteriorMeasure_eq pData ht z]
  simp only [smul_eq_mul]
  rw [← (rescaledDensity_partials_eq_integral pData ht z).2.1 i,
    coordDeriv_rescaledDensity pData ht i z, inv_mul_cancel_left₀ hq_pos.ne']

/-- **Lemma A.6** (, `main.tex`, lines 571–600): second-order Tweedie
identity expressing `∇ s_r(t, z)` via the posterior covariance of `(y - z) / (e^{2t} - 1)`. -/
theorem rescaledScoreJacobian_eq_posterior_covMatrix_sub {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    rescaledScoreJacobian pData t z =
      TauCeti.covMatrix
          ((posteriorMeasure pData t z).map (fun y ↦ (rescaledVariance t)⁻¹ • (y - z))) -
        (rescaledVariance t)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have : IsProbabilityMeasure (posteriorMeasure pData t z) :=
    isProbabilityMeasure_posteriorMeasure pData ht z
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  let v := rescaledVariance t
  have hq_pos : 0 < rescaledDensity pData t z := rescaledDensity_pos pData ht z
  let U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ v⁻¹ • (y - z)
  have hU_memLp : ∀ k : Fin d, MemLp (fun y ↦ U y k) 2 (posteriorMeasure pData t z) := fun k ↦ by
    refine (memLp_two_iff_integrable_sq
      (by fun_prop : Continuous fun y ↦ U y k).aestronglyMeasurable).mpr ?_
    refine integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop)
      (C := v⁻¹ ^ 2) (N := 2) (sq_nonneg _) fun y ↦ ?_
    simp only [U, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_pow]
    have hyk : |y k - z k| ≤ ‖y - z‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - z) k
    have hk : |y k - z k| ≤ 1 + ‖y - z‖ := hyk.trans (by linarith)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hv.le), mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hk 2) (sq_nonneg _)
  ext i j
  rw [rescaledScoreJacobian_apply, Matrix.sub_apply, TauCeti.covMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  -- Differentiate `s_r(t, w)_i = coordDeriv i q_t(w) / q_t(w)` along `e_j`.
  have hsr_eq : (fun w ↦ rescaledScore pData t w i) =
      fun w ↦ coordDeriv i (rescaledDensity pData t) w / rescaledDensity pData t w := by
    ext w
    rw [coordDeriv_rescaledDensity pData ht i w,
      mul_div_cancel_left₀ _ (rescaledDensity_pos pData ht w).ne']
  have hq_smooth := contDiff_rescaledDensity pData ht
  have hcd_diff : DifferentiableAt ℝ (coordDeriv i (rescaledDensity pData t)) z := by
    have hfn : coordDeriv i (rescaledDensity pData t) =
        fun w ↦ fderiv ℝ (rescaledDensity pData t) w (EuclideanSpace.single i 1) :=
      funext fun w ↦ coordDeriv_def i (rescaledDensity pData t) w
    have : ContDiff ℝ ∞ (coordDeriv i (rescaledDensity pData t)) := by
      rw [hfn]
      exact (hq_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact this.differentiable (by simp) z
  have hq_diff : DifferentiableAt ℝ (rescaledDensity pData t) z :=
    hq_smooth.differentiable (by simp) z
  have hquot := (hasFDerivAt_fun_div hcd_diff.hasFDerivAt hq_diff.hasFDerivAt hq_pos.ne').fderiv
  rw [hsr_eq, coordDeriv_def, hquot]
  simp only [smul_apply, sub_apply, smul_eq_mul]
  rw [← coordDeriv_def j (coordDeriv i (rescaledDensity pData t)) z,
    ← coordDeriv_def j (rescaledDensity pData t) z]
  rw [coordDeriv_rescaledDensity pData ht i z, coordDeriv_rescaledDensity pData ht j z,
    (rescaledDensity_partials_eq_integral pData ht z).2.2 i j]
  have hcov_map : cov[fun u : EuclideanSpace ℝ (Fin d) ↦ u i, fun u ↦ u j;
      (posteriorMeasure pData t z).map U] =
      cov[fun y ↦ U y i, fun y ↦ U y j; posteriorMeasure pData t z] :=
    ProbabilityTheory.covariance_map
      (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ u i).aestronglyMeasurable
      (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ u j).aestronglyMeasurable
      (by fun_prop : Measurable U).aemeasurable
  rw [hcov_map, ProbabilityTheory.covariance_eq_sub (hU_memLp i) (hU_memLp j)]
  have hmean : ∀ k : Fin d,
      (∫ y, U y k ∂posteriorMeasure pData t z) = rescaledScore pData t z k := by
    intro k
    have hint_U : Integrable U (posteriorMeasure pData t z) :=
      integrable_posteriorMeasure_of_poly_growth pData ht z (by fun_prop)
        (C := v⁻¹) (N := 1) (inv_nonneg.mpr hv.le) fun y ↦ by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), pow_one]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hv.le)
    rw [rescaledScore_eq_posterior_expectation pData ht z]
    simpa [EuclideanSpace.proj, U, v] using
      ContinuousLinearMap.integral_comp_comm
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) hint_U
  simp only [Pi.mul_apply, hmean i, hmean j]
  rw [integral_posteriorMeasure_eq pData ht z]
  simp only [U, v, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  -- Split off `- v⁻¹ * (if j = i then 1 else 0)` from the second-derivative integral.
  have hint_prod : Integrable (fun y ↦ gaussPDF d (rescaledVariance t) y z *
      (((rescaledVariance t)⁻¹ * (y i - z i)) *
        ((rescaledVariance t)⁻¹ * (y j - z j)))) pData := by
    let B0 : ℝ := (rescaledVariance t)⁻¹ ^ 2 *
      ((2 * Real.pi * rescaledVariance t) ^ (-(d : ℝ) / 2) *
        ((2 : ℕ).factorial / Real.sqrt (2 * rescaledVariance t)⁻¹ ^ 2 *
          Real.exp (Real.sqrt (2 * rescaledVariance t)⁻¹ + 1 / 4)))
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussPDF d (rescaledVariance t) y z *
        (((rescaledVariance t)⁻¹ * (y i - z i)) *
          ((rescaledVariance t)⁻¹ * (y j - z j)))) := by simp_rw [gaussPDF_def]; fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable B0 (Filter.Eventually.of_forall fun y ↦ ?_)
    have hyi : |y i - z i| ≤ ‖y - z‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - z) i
    have hyj : |y j - z j| ≤ ‖y - z‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - z) j
    have hi : |y i - z i| ≤ 1 + ‖y - z‖ := hyi.trans (by linarith)
    have hj : |y j - z j| ≤ 1 + ‖y - z‖ := hyj.trans (by linarith)
    rw [norm_mul, Real.norm_of_nonneg (gaussPDF_pos hv y z).le, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hv.le)]
    calc
      gaussPDF d (rescaledVariance t) y z *
          (((rescaledVariance t)⁻¹ * |y i - z i|) * ((rescaledVariance t)⁻¹ * |y j - z j|))
        ≤ gaussPDF d (rescaledVariance t) y z *
            ((rescaledVariance t)⁻¹ ^ 2 * (1 + ‖y - z‖) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (gaussPDF_pos hv y z).le
          calc
            ((rescaledVariance t)⁻¹ * |y i - z i|) * ((rescaledVariance t)⁻¹ * |y j - z j|)
              = (rescaledVariance t)⁻¹ ^ 2 * (|y i - z i| * |y j - z j|) := by ring
            _ ≤ (rescaledVariance t)⁻¹ ^ 2 * ((1 + ‖y - z‖) * (1 + ‖y - z‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hi hj (abs_nonneg _) (by positivity)) (sq_nonneg _)
            _ = (rescaledVariance t)⁻¹ ^ 2 * (1 + ‖y - z‖) ^ 2 := by ring
      _ = (rescaledVariance t)⁻¹ ^ 2 *
            ((1 + ‖y - z‖) ^ 2 * gaussPDF d (rescaledVariance t) y z) := by ring
      _ ≤ B0 := mul_le_mul_of_nonneg_left (norm_pow_mul_gaussPDF_le hv 2 y z) (sq_nonneg _)
  have hint_const : Integrable (fun y ↦ gaussPDF d (rescaledVariance t) y z *
      ((rescaledVariance t)⁻¹ * (if j = i then (1 : ℝ) else 0))) pData := by
    have hbase : Integrable (fun y ↦ gaussPDF d (rescaledVariance t) y z) pData :=
      (by simpa using integrable_isotropicGaussianPDFReal_left pData hv 1 z :
        Integrable _ pData).congr
        (Filter.Eventually.of_forall fun y ↦ isotropicGaussianPDFReal_eq hv y z)
    exact hbase.mul_const _
  have hsplit : (∫ y, gaussPDF d (rescaledVariance t) y z *
      (((rescaledVariance t)⁻¹ * (y i - z i)) * ((rescaledVariance t)⁻¹ * (y j - z j)) -
        (rescaledVariance t)⁻¹ * (if j = i then 1 else 0)) ∂pData) =
      (∫ y, gaussPDF d (rescaledVariance t) y z *
        (((rescaledVariance t)⁻¹ * (y i - z i)) *
          ((rescaledVariance t)⁻¹ * (y j - z j))) ∂pData) -
      rescaledDensity pData t z * ((rescaledVariance t)⁻¹ * (if i = j then 1 else 0)) := by
    have hsub_fn : (fun y ↦ gaussPDF d (rescaledVariance t) y z *
        (((rescaledVariance t)⁻¹ * (y i - z i)) * ((rescaledVariance t)⁻¹ * (y j - z j)) -
          (rescaledVariance t)⁻¹ * (if j = i then 1 else 0))) =
        fun y ↦ gaussPDF d (rescaledVariance t) y z *
          (((rescaledVariance t)⁻¹ * (y i - z i)) * ((rescaledVariance t)⁻¹ * (y j - z j))) -
        gaussPDF d (rescaledVariance t) y z *
          ((rescaledVariance t)⁻¹ * (if j = i then 1 else 0)) := by ext y; ring
    rw [hsub_fn, integral_sub hint_prod hint_const, integral_mul_const]
    have hq_int : (∫ y, gaussPDF d (rescaledVariance t) y z ∂pData) =
        rescaledDensity pData t z := by
      rw [rescaledDensity_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
        (isotropicGaussianPDFReal_eq hv y z).symm)
    simp only [hq_int, eq_comm (a := j) (b := i)]
  rw [hsplit]
  have hq_ne : rescaledDensity pData t z ≠ 0 := hq_pos.ne'
  field_simp; ring

/-- **Lemma A.14** (, `main.tex`, lines 822–839): Laplacian-to-density
ratio identity `Δ q_t(z) / q_t(z) = -d / (e^{2t} - 1) + E_{Y|z}[‖Y - z‖^2 / (e^{2t} - 1)^2]`. -/
theorem scalarLaplacian_rescaledDensity_div_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z =
      -(d : ℝ) / rescaledVariance t +
        ∫ y, ‖y - z‖ ^ 2 / (rescaledVariance t) ^ 2 ∂posteriorMeasure pData t z := by
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  have hq_pos : 0 < rescaledDensity pData t z := rescaledDensity_pos pData ht z
  rw [scalarLaplacian_rescaledDensity_eq_integral pData ht z,
    integral_posteriorMeasure_eq pData ht z]
  simp only [smul_eq_mul]
  have hint1 : Integrable (fun y ↦ gaussPDF d (rescaledVariance t) y z *
      (‖y - z‖ ^ 2 / (rescaledVariance t) ^ 2)) pData := by
    let B : ℝ := (rescaledVariance t)⁻¹ ^ 2 *
      ((2 * Real.pi * rescaledVariance t) ^ (-(d : ℝ) / 2) *
        ((2 : ℕ).factorial / Real.sqrt (2 * rescaledVariance t)⁻¹ ^ 2 *
          Real.exp (Real.sqrt (2 * rescaledVariance t)⁻¹ + 1 / 4)))
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussPDF d (rescaledVariance t) y z *
        (‖y - z‖ ^ 2 / (rescaledVariance t) ^ 2)) := by simp_rw [gaussPDF_def]; fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable B (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (gaussPDF_pos hv y z).le,
      Real.norm_of_nonneg (by positivity)]
    have hle : ‖y - z‖ ^ 2 ≤ (1 + ‖y - z‖) ^ 2 := by nlinarith [norm_nonneg (y - z)]
    calc
      gaussPDF d (rescaledVariance t) y z * (‖y - z‖ ^ 2 / (rescaledVariance t) ^ 2)
        ≤ gaussPDF d (rescaledVariance t) y z *
            ((1 + ‖y - z‖) ^ 2 * (rescaledVariance t)⁻¹ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (gaussPDF_pos hv y z).le
          rw [div_eq_mul_inv, inv_pow]
          exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (sq_nonneg _))
      _ = (rescaledVariance t)⁻¹ ^ 2 *
            ((1 + ‖y - z‖) ^ 2 * gaussPDF d (rescaledVariance t) y z) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left (norm_pow_mul_gaussPDF_le hv 2 y z) (sq_nonneg _)
  have hint2 : Integrable (fun y ↦ gaussPDF d (rescaledVariance t) y z *
      ((d : ℝ) / rescaledVariance t)) pData :=
    ((by simpa using integrable_isotropicGaussianPDFReal_left pData hv 1 z :
      Integrable _ pData).congr
        (Filter.Eventually.of_forall fun y ↦ isotropicGaussianPDFReal_eq hv y z)).mul_const _
  have hsub_fn : (fun y ↦ gaussPDF d (rescaledVariance t) y z *
      (‖y - z‖ ^ 2 / (rescaledVariance t) ^ 2 - (d : ℝ) / rescaledVariance t)) =
      fun y ↦ gaussPDF d (rescaledVariance t) y z * (‖y - z‖ ^ 2 / (rescaledVariance t) ^ 2) -
        gaussPDF d (rescaledVariance t) y z * ((d : ℝ) / rescaledVariance t) := by ext y; ring
  have hq_int : (∫ y, gaussPDF d (rescaledVariance t) y z ∂pData) = rescaledDensity pData t z := by
    rw [rescaledDensity_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      (isotropicGaussianPDFReal_eq hv y z).symm)
  rw [hsub_fn, integral_sub hint1 hint2, integral_mul_const, hq_int]
  have hq_ne := hq_pos.ne'
  field_simp; ring

/-- Differential identity `Δ q_t(z) / q_t(z) = div s_r(t, z) + ‖s_r(t, z)‖^2`. -/
theorem scalarLaplacian_rescaledDensity_div_eq_div_add_norm_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    scalarLaplacian (rescaledDensity pData t) z / rescaledDensity pData t z =
      (∑ i : Fin d, rescaledScoreJacobian pData t z i i) + ‖rescaledScore pData t z‖ ^ 2 := by
  have hq_pos : 0 < rescaledDensity pData t z := rescaledDensity_pos pData ht z
  have hq_smooth := contDiff_rescaledDensity pData ht
  have hdiag : ∀ i : Fin d, rescaledScoreJacobian pData t z i i =
      coordDeriv i (coordDeriv i (rescaledDensity pData t)) z / rescaledDensity pData t z -
        (rescaledScore pData t z i) ^ 2 := fun i ↦ by
    have hsr_eq : (fun w ↦ rescaledScore pData t w i) =
        fun w ↦ coordDeriv i (rescaledDensity pData t) w / rescaledDensity pData t w := by
      ext w
      rw [coordDeriv_rescaledDensity pData ht i w,
        mul_div_cancel_left₀ _ (rescaledDensity_pos pData ht w).ne']
    have hcd_diff : DifferentiableAt ℝ (coordDeriv i (rescaledDensity pData t)) z := by
      have hfn : coordDeriv i (rescaledDensity pData t) =
          fun w ↦ fderiv ℝ (rescaledDensity pData t) w (EuclideanSpace.single i 1) :=
        funext fun w ↦ coordDeriv_def i (rescaledDensity pData t) w
      have : ContDiff ℝ ∞ (coordDeriv i (rescaledDensity pData t)) := by
        rw [hfn]
        exact (hq_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      exact this.differentiable (by simp) z
    have hq_diff : DifferentiableAt ℝ (rescaledDensity pData t) z :=
      hq_smooth.differentiable (by simp) z
    rw [rescaledScoreJacobian_apply, hsr_eq, coordDeriv_def,
      (hasFDerivAt_fun_div hcd_diff.hasFDerivAt hq_diff.hasFDerivAt hq_pos.ne').fderiv]
    simp only [smul_apply, sub_apply, smul_eq_mul]
    rw [← coordDeriv_def i (coordDeriv i (rescaledDensity pData t)) z,
      ← coordDeriv_def i (rescaledDensity pData t) z]
    rw [coordDeriv_rescaledDensity pData ht i z]
    have := hq_pos.ne'
    field_simp
  have hnorm_sq : ‖rescaledScore pData t z‖ ^ 2 = ∑ i : Fin d, (rescaledScore pData t z i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hdiag]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← scalarLaplacian_def, hnorm_sq, sub_add_cancel]


end Papers.arxiv_2508_16306
