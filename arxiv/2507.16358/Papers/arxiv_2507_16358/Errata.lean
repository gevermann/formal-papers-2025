module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyrios Christodoulou, "A note on the
   boundary dynamics of holomorphic iterated function systems", arXiv:2507.16358,
   https://arxiv.org/abs/2507.16358, DOI: https://doi.org/10.1017/s0305004126102084. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.BMOA
public import PaperLib.Analysis.Complex.DiskSpace.NevanlinnaComposition
public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Harmonic.Poisson

/-!
# Formalization Notes Counterexamples and Repaired Statements

Formalizes compiling counterexamples and repaired statements for two genuine mathematical
discrepancies in `Comp_corrected.tex`:

1. **Hardy $H^2$ norm normalization factor (`Comp_corrected.tex` lines 123 and 129)**:
   Equations `(2.1)` and `(2.2)` write
   $\|f\|_2 = \bigl(\frac{1}{2\pi}\int_{\mathbb{T}} |f(\zeta)|^2\,\mathrm{d}\ell(\zeta)\bigr)^{1/2}$
   where $\ell$ is already defined on line 125 as the Lebesgue *probability* measure on
   $\mathbb{T}$. With the extra $(2\pi)^{-1}$ factor, the constant function $f \equiv 1$ would
   have squared norm $(2\pi)^{-1} \neq 1$, contradicting the Littlewood--Paley identity `(2.3)`
   ($\|1\|_2^2 = |1|^2 = 1$) and the boundary norm identity used on lines 396--397
   ($\int_{\mathbb{T}} |g(\zeta)|^2\,\mathrm{d}\ell(\zeta) = \|g\|_2^2$).
2. **M\"obius Jacobian index mismatch (`Comp_corrected.tex` line 273)**:
   Line 273 writes $\ell(e_{k-1}(E_k)) = \int_{E_k} |e_k'(\zeta)|\,\mathrm{d}\ell(\zeta)$ using
   the derivative $|e_k'|$ of $e_k$ instead of $|e_{k-1}'|$ of $e_{k-1}$ for $k \ge 2$ (and
   leaves $e_0$ undefined at $k = 1$).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2507_16358

/-! ### Erratum 1: Extra `1 / (2 * π)` Factor in the Hardy $H^2$ Norm Formula -/

/-- **Counterexample to `Comp_corrected.tex` lines 123 and 129**: for the constant function
`f = 1` on `unitCircleSet` with respect to the normalized Lebesgue probability measure
`Complex.unitCircleMeasure` (`ℓ`), `(2 * π)⁻¹ * ∫ ζ, ‖(1 : ℂ)‖ ^ 2 ∂unitCircleMeasure` equals
`(2 * π)⁻¹ ≠ 1 = ‖DiskHardySpace.monomial 2 0‖ ^ 2`. -/
theorem erratum_hardy_norm_factor_counterexample :
    (2 * π)⁻¹ * ∫ _ : ℂ, ‖(1 : ℂ)‖ ^ 2 ∂unitCircleMeasure ≠
      ‖DiskHardySpace.monomial 2 0‖ ^ 2 := by
  have _ : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  rw [DiskHardySpace.norm_monomial]
  simp only [norm_one, one_pow, integral_const, probReal_univ, one_smul, mul_one, ne_eq,
    inv_eq_one]
  nlinarith [Real.two_le_pi]

/-- **Repaired boundary $H^2$ norm formula (`Comp_corrected.tex` line 129)**: for every bounded
`f : Complex.DiskHardySpace 2`, `‖f‖ ^ 2 = ∫ ζ, ‖Complex.innerRadialMap f ζ‖ ^ 2 ∂unitCircleMeasure`
without the extraneous `(2 * π)⁻¹` factor. -/
theorem repaired_hardy_norm_boundary_identity (f : DiskHardySpace 2) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) :
    ‖f‖ ^ 2 = ∫ ζ, ‖innerRadialMap f ζ‖ ^ 2 ∂unitCircleMeasure :=
  DiskHardySpace.norm_sq_eq_integral_innerRadialMap_unitCircleMeasure f hC

/-! ### Erratum 2: Derivative Index Mismatch in `ℓ(e_{k-1}(E_k))` -/

private lemma norm_sq_one_sub_quarter_mul {ζ : ℂ} (hζ : ζ ∈ unitCircleSet) :
    ‖1 - (1 / 4 : ℂ) * ζ‖ ^ 2 = 17 / 16 - (1 / 2 : ℝ) * ζ.re := by
  have hζ1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have hsq := Complex.normSq_eq_norm_sq ζ
    rw [mem_unitCircleSet_iff.mp hζ, one_pow, Complex.normSq_apply] at hsq
    linarith
  have hq : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  rw [hq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, one_re, Complex.re_ofReal_mul, sub_im, one_im, Complex.im_ofReal_mul]
  nlinarith

private lemma norm_sq_one_add_quarter_mul {ζ : ℂ} (hζ : ζ ∈ unitCircleSet) :
    ‖1 + (1 / 4 : ℂ) * ζ‖ ^ 2 = 17 / 16 + (1 / 2 : ℝ) * ζ.re := by
  have hζ1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have hsq := Complex.normSq_eq_norm_sq ζ
    rw [mem_unitCircleSet_iff.mp hζ, one_pow, Complex.normSq_apply] at hsq
    linarith
  have hq : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  rw [hq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [add_re, one_re, Complex.re_ofReal_mul, add_im, one_im, Complex.im_ofReal_mul]
  nlinarith

private lemma rightHalfCircle_measure_pos :
    0 < unitCircleMeasure {ζ ∈ unitCircleSet | 0 < ζ.re} := by
  have hm : MeasurableSet {ζ ∈ unitCircleSet | 0 < ζ.re} :=
    measurableSet_unitCircleSet.inter (Complex.measurable_re measurableSet_Ioi)
  rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_unitCircleParam hm,
    Measure.restrict_apply (measurable_unitCircleParam hm)]
  have hsub : Ioo (0 : ℝ) 1 ⊆
      unitCircleParam ⁻¹' {ζ ∈ unitCircleSet | 0 < ζ.re} ∩ Ioc 0 (2 * π) := by
    intro θ hθ
    refine ⟨⟨unitCircleParam_mem_unitCircleSet θ, ?_⟩, hθ.1,
      hθ.2.le.trans (by nlinarith [Real.two_le_pi])⟩
    rw [unitCircleParam_def, mul_comm I, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hθ.1, Real.two_le_pi],
      by nlinarith [hθ.2, Real.two_le_pi]⟩
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne' ?_
  refine (lt_of_lt_of_le ?_ (measure_mono hsub)).ne'
  rw [Real.volume_Ioo]
  norm_num

/-- **Counterexample to `Comp_corrected.tex` line 273**: on the open right semicircle
`E = {ζ ∈ unitCircleSet | 0 < ζ.re}` with `e_{k-1} = mobiusInvolution (1 / 4)` and
`e_k = mobiusInvolution (-1 / 4)` (both having `‖a‖ = 1 / 4 < 1 / 2`), we have
`‖deriv e_k ζ‖ < 15 / 17 < ‖deriv e_{k-1} ζ‖` everywhere on `E`, so
`unitCircleMeasure (e_{k-1} '' E) ≠ ENNReal.ofReal (∫ ζ in E, ‖deriv e_k ζ‖ ∂unitCircleMeasure)`. -/
theorem erratum_mobius_jacobian_index_counterexample :
    let e_prev : ℂ → ℂ := mobiusInvolution (1 / 4 : ℂ)
    let e_curr : ℂ → ℂ := mobiusInvolution (-1 / 4 : ℂ)
    let E : Set ℂ := {ζ ∈ unitCircleSet | 0 < ζ.re}
    unitCircleMeasure (e_prev '' E) ≠
      ENNReal.ofReal (∫ ζ in E, ‖deriv e_curr ζ‖ ∂unitCircleMeasure) := by
  dsimp only
  have _ : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  let a : ℂ := 1 / 4
  let b : ℂ := -1 / 4
  let E : Set ℂ := {ζ ∈ unitCircleSet | 0 < ζ.re}
  have ha : ‖a‖ < 1 := by norm_num [a]
  have hb : ‖b‖ < 1 := by norm_num [b]
  have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha
  have hE_meas : MeasurableSet E :=
    measurableSet_unitCircleSet.inter (Complex.measurable_re measurableSet_Ioi)
  have hinner : IsInnerFunction (mobiusInvolution a) :=
    isInnerFunction_of_continuousOn_closedBall (differentiableOn_mobiusInvolution ha)
      (mapsTo_mobiusInvolution_ball ha_ball) (continuousOn_mobiusInvolution_closedBall ha)
      fun ζ hζ ↦ mem_unitCircleSet_iff.mpr
        (norm_mobiusInvolution_eq_one ha (mem_unitCircleSet_iff.mp hζ))
  have hrad_eq : ∀ ζ ∈ unitCircleSet,
      innerRadialMap (mobiusInvolution a) ζ = mobiusInvolution a ζ := fun ζ hζ ↦
    innerRadialMap_of_continuousAt hζ
      (hasDerivAt_mobiusInvolution
        (one_sub_star_mul_ne_zero ha (mem_unitCircleSet_iff.mp hζ).le)).continuousAt
  have himg_eq : mobiusInvolution a '' E =
      unitCircleSet ∩ (innerRadialMap (mobiusInvolution a)) ⁻¹' E := by
    ext w
    simp only [mem_image, mem_inter_iff, mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨ζ, hζE, rfl⟩
      have hζU : ζ ∈ unitCircleSet := hζE.1
      have hwU : mobiusInvolution a ζ ∈ unitCircleSet :=
        mem_unitCircleSet_iff.mpr (norm_mobiusInvolution_eq_one ha (mem_unitCircleSet_iff.mp hζU))
      rw [hrad_eq _ hwU, mobiusInvolution_involutive ha (mem_unitCircleSet_iff.mp hζU).le]
      exact ⟨hwU, hζE⟩
    · rintro ⟨hwU, hpre⟩
      rw [hrad_eq w hwU] at hpre
      exact ⟨mobiusInvolution a w, hpre,
        mobiusInvolution_involutive ha (mem_unitCircleSet_iff.mp hwU).le⟩
  have hmeas_lhs : unitCircleMeasure (mobiusInvolution a '' E) =
      ENNReal.ofReal (∫ ζ in E, ‖deriv (mobiusInvolution a) ζ‖ ∂unitCircleMeasure) := by
    rw [himg_eq]
    have hae_eq : unitCircleMeasure (unitCircleSet ∩ (innerRadialMap (mobiusInvolution a)) ⁻¹' E) =
        unitCircleMeasure ((innerRadialMap (mobiusInvolution a)) ⁻¹' E) := by
      have hdiff0 :
          unitCircleMeasure ((innerRadialMap (mobiusInvolution a)) ⁻¹' E \ unitCircleSet) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) (ae_iff.mp ae_mem_unitCircleSet)
      have hadd := measure_inter_add_sdiff
        (s := (innerRadialMap (mobiusInvolution a)) ⁻¹' E) (t := unitCircleSet)
        (μ := unitCircleMeasure) measurableSet_unitCircleSet
      rw [hdiff0, add_zero, inter_comm] at hadd
      exact hadd
    rw [hae_eq, ← Measure.map_apply hinner.measurable_innerRadialMap hE_meas,
      hinner.map_innerRadialMap_unitCircleMeasure, mobiusInvolution_zero_right,
      diskHarmonicMeasure_def, withDensity_apply _ hE_meas]
    have hpk_eq : ∀ ζ ∈ E, poissonKernel 0 a ζ = ‖deriv (mobiusInvolution a) ζ‖ := fun ζ hζ ↦ by
      have hζU : ζ ∈ unitCircleSet := hζ.1
      have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζU
      have hden : 1 - star a * ζ ≠ 0 := one_sub_star_mul_ne_zero ha hζ1.le
      rw [(hasDerivAt_mobiusInvolution hden).deriv, norm_div, norm_neg, norm_pow,
        poissonKernel_def]
      have hcast : 1 - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg a])]
      have hid := norm_sq_one_sub_star_mul_sub_norm_sq_sub a ζ
      rw [hζ1, one_pow, sub_self, mul_zero, sub_eq_zero, norm_sub_rev a ζ] at hid
      simp only [sub_zero, hζ1, one_pow, hid]
    have hnn_pk : ∀ᵐ ζ ∂(unitCircleMeasure.restrict E), 0 ≤ poissonKernel 0 a ζ :=
      ae_restrict_of_forall_mem hE_meas fun ζ hζ ↦ by
        rw [hpk_eq ζ hζ]; exact norm_nonneg _
    have hint_pk : IntegrableOn (poissonKernel 0 a) E unitCircleMeasure := by
      refine IntegrableOn.congr_fun ?_ (fun ζ hζ ↦ (hpk_eq ζ hζ).symm) hE_meas
      refine Integrable.integrableOn (Integrable.of_bound ?_ (16 : ℝ) ?_)
      · have hc : ContinuousOn (fun ζ : ℂ ↦ ‖deriv (mobiusInvolution a) ζ‖) unitCircleSet := by
          refine ContinuousOn.norm fun ζ hζ ↦ ?_
          have hden : 1 - star a * ζ ≠ 0 :=
            one_sub_star_mul_ne_zero ha (mem_unitCircleSet_iff.mp hζ).le
          have han : AnalyticAt ℂ (mobiusInvolution a) ζ :=
            (analyticAt_const.sub analyticAt_id).div
              (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hden
          exact han.deriv.continuousAt.continuousWithinAt
        have hm := hc.aestronglyMeasurable (μ := unitCircleMeasure) measurableSet_unitCircleSet
        rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_unitCircleSet] at hm
      · filter_upwards [ae_mem_unitCircleSet] with ζ hζ
        have hden : 1 - star a * ζ ≠ 0 :=
          one_sub_star_mul_ne_zero ha (mem_unitCircleSet_iff.mp hζ).le
        rw [Real.norm_of_nonneg (norm_nonneg _), (hasDerivAt_mobiusInvolution hden).deriv,
          norm_div, norm_neg, norm_pow]
        have hcast : 1 - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg a])]
        have hden_ge : (1 / 2 : ℝ) ≤ ‖1 - star a * ζ‖ := by
          have htri := norm_le_insert' (1 : ℂ) (star a * ζ)
          rw [norm_one, norm_mul, norm_star, mem_unitCircleSet_iff.mp hζ, mul_one] at htri
          linarith [show ‖a‖ = 1 / 4 by norm_num [a]]
        rw [div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg a]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pk hnn_pk]
    exact congrArg ENNReal.ofReal (setIntegral_congr_fun hE_meas hpk_eq)
  rw [hmeas_lhs]
  have hder_a : ∀ ζ ∈ E, ‖deriv (mobiusInvolution a) ζ‖ =
      (15 / 16 : ℝ) / ‖1 - (1 / 4 : ℂ) * ζ‖ ^ 2 := by
    intro ζ hζ
    have hden : 1 - star a * ζ ≠ 0 :=
      one_sub_star_mul_ne_zero ha (mem_unitCircleSet_iff.mp hζ.1).le
    rw [(hasDerivAt_mobiusInvolution hden).deriv, norm_div, norm_neg, norm_pow]
    have hcast : 1 - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hstar : star a = (1 / 4 : ℂ) := by norm_num [a]
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg a]), hstar]
    congr 1; norm_num [a]
  have hder_b : ∀ ζ ∈ E, ‖deriv (mobiusInvolution b) ζ‖ =
      (15 / 16 : ℝ) / ‖1 + (1 / 4 : ℂ) * ζ‖ ^ 2 := by
    intro ζ hζ
    have hden : 1 - star b * ζ ≠ 0 :=
      one_sub_star_mul_ne_zero hb (mem_unitCircleSet_iff.mp hζ.1).le
    rw [(hasDerivAt_mobiusInvolution hden).deriv, norm_div, norm_neg, norm_pow]
    have hcast : 1 - (‖b‖ : ℂ) ^ 2 = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hstar : star b = -(1 / 4 : ℂ) := by norm_num [b]
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg b]), hstar,
      neg_mul, sub_neg_eq_add]
    congr 1; norm_num [b]
  have hint_a : IntegrableOn (fun ζ ↦ ‖deriv (mobiusInvolution a) ζ‖) E unitCircleMeasure := by
    refine IntegrableOn.congr_fun ?_ (fun ζ hζ ↦ (hder_a ζ hζ).symm) hE_meas
    refine Integrable.integrableOn (Integrable.of_bound ?_ (16 : ℝ) ?_)
    · have hc : ContinuousOn (fun ζ : ℂ ↦ (15 / 16 : ℝ) / ‖1 - (1 / 4 : ℂ) * ζ‖ ^ 2)
          unitCircleSet :=
        continuousOn_const.div
          (((continuous_const.sub (continuous_const.mul continuous_id)).norm.pow 2).continuousOn)
          fun ζ hζ ↦ by
            have hsq := norm_sq_one_sub_quarter_mul hζ
            have hre : ζ.re ≤ 1 := by
              have h := Complex.abs_re_le_norm ζ
              rw [mem_unitCircleSet_iff.mp hζ] at h
              exact (abs_le.mp h).2
            linarith
      have hm := hc.aestronglyMeasurable (μ := unitCircleMeasure) measurableSet_unitCircleSet
      rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_unitCircleSet] at hm
    · filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hsq := norm_sq_one_sub_quarter_mul hζ
      have hre : ζ.re ≤ 1 := by
        have h := Complex.abs_re_le_norm ζ
        rw [mem_unitCircleSet_iff.mp hζ] at h
        exact (abs_le.mp h).2
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
      nlinarith
  have hint_b : IntegrableOn (fun ζ ↦ ‖deriv (mobiusInvolution b) ζ‖) E unitCircleMeasure := by
    refine IntegrableOn.congr_fun ?_ (fun ζ hζ ↦ (hder_b ζ hζ).symm) hE_meas
    refine Integrable.integrableOn (Integrable.of_bound ?_ (16 : ℝ) ?_)
    · have hc : ContinuousOn (fun ζ : ℂ ↦ (15 / 16 : ℝ) / ‖1 + (1 / 4 : ℂ) * ζ‖ ^ 2)
          unitCircleSet :=
        continuousOn_const.div
          (((continuous_const.add (continuous_const.mul continuous_id)).norm.pow 2).continuousOn)
          fun ζ hζ ↦ by
            have hsq := norm_sq_one_add_quarter_mul hζ
            have hre : -1 ≤ ζ.re := by
              have h := Complex.abs_re_le_norm ζ
              rw [mem_unitCircleSet_iff.mp hζ] at h
              exact (abs_le.mp h).1
            linarith
      have hm := hc.aestronglyMeasurable (μ := unitCircleMeasure) measurableSet_unitCircleSet
      rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_unitCircleSet] at hm
    · filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hsq := norm_sq_one_add_quarter_mul hζ
      have hre : -1 ≤ ζ.re := by
        have h := Complex.abs_re_le_norm ζ
        rw [mem_unitCircleSet_iff.mp hζ] at h
        exact (abs_le.mp h).1
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
      nlinarith
  have hlt_int : ∫ ζ in E, ‖deriv (mobiusInvolution b) ζ‖ ∂unitCircleMeasure <
      ∫ ζ in E, ‖deriv (mobiusInvolution a) ζ‖ ∂unitCircleMeasure := by
    rw [← sub_pos, ← integral_sub hint_a hint_b, integral_pos_iff_support_of_nonneg_ae]
    · have hsupp_eq : Function.support (fun ζ ↦ ‖deriv (mobiusInvolution a) ζ‖ -
          ‖deriv (mobiusInvolution b) ζ‖) ∩ E = E := by
        ext ζ
        simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero, and_iff_right_iff_imp]
        intro hζ heq
        rw [hder_a ζ hζ, hder_b ζ hζ, norm_sq_one_sub_quarter_mul hζ.1,
          norm_sq_one_add_quarter_mul hζ.1] at heq
        have hre : 0 < ζ.re := hζ.2
        have h1 : 0 < 17 / 16 - 1 / 2 * ζ.re := by
          have h := Complex.abs_re_le_norm ζ
          rw [mem_unitCircleSet_iff.mp hζ.1] at h
          linarith [(abs_le.mp h).2]
        have h2 : 0 < 17 / 16 + 1 / 2 * ζ.re := by linarith
        rw [div_eq_div_iff h1.ne' h2.ne'] at heq
        linarith
      rw [Measure.restrict_apply' hE_meas, hsupp_eq]
      exact rightHalfCircle_measure_pos
    · refine ae_restrict_of_forall_mem hE_meas fun ζ hζ ↦ ?_
      change 0 ≤ ‖deriv (mobiusInvolution a) ζ‖ - ‖deriv (mobiusInvolution b) ζ‖
      rw [hder_a ζ hζ, hder_b ζ hζ, norm_sq_one_sub_quarter_mul hζ.1,
        norm_sq_one_add_quarter_mul hζ.1, sub_nonneg]
      have hre : 0 < ζ.re := hζ.2
      have h1 : 0 < 17 / 16 - 1 / 2 * ζ.re := by
        have h := Complex.abs_re_le_norm ζ
        rw [mem_unitCircleSet_iff.mp hζ.1] at h
        linarith [(abs_le.mp h).2]
      have h2 : 0 < 17 / 16 + 1 / 2 * ζ.re := by linarith
      exact div_le_div_of_nonneg_left (by norm_num) h1 (by linarith)
    · exact hint_a.sub hint_b
  have hnonneg_a : 0 ≤ ∫ ζ in E, ‖deriv (mobiusInvolution a) ζ‖ ∂unitCircleMeasure :=
    setIntegral_nonneg hE_meas fun _ _ ↦ norm_nonneg _
  intro heq
  change ENNReal.ofReal (∫ ζ in E, ‖deriv (mobiusInvolution a) ζ‖ ∂unitCircleMeasure) =
    ENNReal.ofReal (∫ ζ in E, ‖deriv (mobiusInvolution b) ζ‖ ∂unitCircleMeasure) at heq
  have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff hnonneg_a
    (setIntegral_nonneg hE_meas fun _ _ ↦ norm_nonneg _)).mp heq
  linarith

/-- **Repaired measure-change bound (`Comp_corrected.tex` line 273)**: for `k ≥ 2`, the
pushed-forward measure `unitCircleMeasure (mobiusInvolution a_{k-1} '' E_k)` (where
`a_{k-1} = e_{k-1}(0)` with `‖a_{k-1}‖ ≤ 1 / 2`) satisfies
`ENNReal.ofReal (3 / 16) * unitCircleMeasure E_k ≤`
`unitCircleMeasure (mobiusInvolution a_{k-1} '' E_k)`
because `‖deriv (mobiusInvolution a_{k-1}) ζ‖ ≥ 3 / 16` on `unitCircleSet`. -/
theorem repaired_mobius_jacobian_index {a : ℂ} (ha : ‖a‖ ≤ 1 / 2)
    {E : Set ℂ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ unitCircleSet) :
    (∀ ζ ∈ unitCircleSet, (3 / 16 : ℝ) ≤ ‖deriv (mobiusInvolution a) ζ‖) ∧
      ENNReal.ofReal (3 / 16) * unitCircleMeasure E ≤
        unitCircleMeasure (mobiusInvolution a '' E) := by
  refine ⟨fun ζ hζ ↦ ?_, ?_⟩
  · have ha1 : ‖a‖ < 1 := ha.trans_lt (by norm_num)
    have hden : 1 - star a * ζ ≠ 0 :=
      one_sub_star_mul_ne_zero ha1 (mem_unitCircleSet_iff.mp hζ).le
    rw [(hasDerivAt_mobiusInvolution hden).deriv, norm_div, norm_neg, norm_pow]
    have hcast : 1 - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hnum : (3 / 4 : ℝ) ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hden_le : ‖1 - star a * ζ‖ ≤ 3 / 2 := by
      calc ‖1 - star a * ζ‖ ≤ ‖(1 : ℂ)‖ + ‖star a * ζ‖ := norm_sub_le _ _
        _ = 1 + ‖a‖ * ‖ζ‖ := by simp
        _ ≤ 3 / 2 := by rw [mem_unitCircleSet_iff.mp hζ, mul_one]; linarith
    have hden_pos : 0 < ‖1 - star a * ζ‖ := norm_pos_iff.mpr hden
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hden_pos)]
    nlinarith
  · have ha1 : ‖a‖ < 1 := ha.trans_lt (by norm_num)
    have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha1
    have hinner : IsInnerFunction (mobiusInvolution a) :=
      isInnerFunction_of_continuousOn_closedBall (differentiableOn_mobiusInvolution ha1)
        (mapsTo_mobiusInvolution_ball ha_ball) (continuousOn_mobiusInvolution_closedBall ha1)
        fun ζ hζ ↦ mem_unitCircleSet_iff.mpr
          (norm_mobiusInvolution_eq_one ha1 (mem_unitCircleSet_iff.mp hζ))
    have hrad_eq : ∀ ζ ∈ unitCircleSet,
        innerRadialMap (mobiusInvolution a) ζ = mobiusInvolution a ζ := fun ζ hζ ↦
      innerRadialMap_of_continuousAt hζ
        (hasDerivAt_mobiusInvolution
          (one_sub_star_mul_ne_zero ha1
            (mem_unitCircleSet_iff.mp hζ).le)).continuousAt
    have himg_eq : mobiusInvolution a '' E =
        unitCircleSet ∩ (innerRadialMap (mobiusInvolution a)) ⁻¹' E := by
      ext w
      simp only [mem_image, mem_inter_iff, mem_preimage]
      refine ⟨?_, ?_⟩
      · rintro ⟨ζ, hζE, rfl⟩
        have hζU : ζ ∈ unitCircleSet := hE_sub hζE
        have hwU : mobiusInvolution a ζ ∈ unitCircleSet :=
          mem_unitCircleSet_iff.mpr
            (norm_mobiusInvolution_eq_one ha1 (mem_unitCircleSet_iff.mp hζU))
        rw [hrad_eq _ hwU, mobiusInvolution_involutive ha1 (mem_unitCircleSet_iff.mp hζU).le]
        exact ⟨hwU, hζE⟩
      · rintro ⟨hwU, hpre⟩
        rw [hrad_eq w hwU] at hpre
        exact ⟨mobiusInvolution a w, hpre,
          mobiusInvolution_involutive ha1 (mem_unitCircleSet_iff.mp hwU).le⟩
    rw [himg_eq]
    have hmeas_pre : MeasurableSet ((innerRadialMap (mobiusInvolution a)) ⁻¹' E) :=
      hinner.measurable_innerRadialMap hE_meas
    have hae_eq : unitCircleMeasure (unitCircleSet ∩ (innerRadialMap (mobiusInvolution a)) ⁻¹' E) =
        unitCircleMeasure ((innerRadialMap (mobiusInvolution a)) ⁻¹' E) := by
      have hdiff0 :
          unitCircleMeasure ((innerRadialMap (mobiusInvolution a)) ⁻¹' E \ unitCircleSet) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) (ae_iff.mp ae_mem_unitCircleSet)
      have hadd := measure_inter_add_sdiff
        (s := (innerRadialMap (mobiusInvolution a)) ⁻¹' E) (t := unitCircleSet)
        (μ := unitCircleMeasure) measurableSet_unitCircleSet
      rw [hdiff0, add_zero, inter_comm] at hadd
      exact hadd
    rw [hae_eq, ← Measure.map_apply hinner.measurable_innerRadialMap hE_meas,
      hinner.map_innerRadialMap_unitCircleMeasure, mobiusInvolution_zero_right]
    have hle_ratio : (3 / 16 : ℝ) ≤ (1 - ‖a‖) / (1 + ‖a‖) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [norm_nonneg a]
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle_ratio) _).trans
      (mul_unitCircleMeasure_le_diskHarmonicMeasure ha_ball hE_meas)

end Papers.arxiv_2507_16358
