module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunyuan Shang, Ziyuan Shi, Mohamed-Slim
   Alouini, "SLIPT for Underwater IoT: System Modeling and Performance Analysis",
   arXiv:2511.09680, https://arxiv.org/abs/2511.09680. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxH.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2511_09680.FoxHBridge

import PaperLib.Analysis.MellinTransform.Convolution
import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# Mellin--Density Bridge for Positive Multiplicative Channel Laws

Connects Lebesgue-density probability laws supported on `(0, ∞)` with multiplicative Mellin
convolution (`MeasureTheory.mellinMulConv`), vertical-line Mellin uniqueness
(`MeasureTheory.ae_eq_of_mellin_vertical_eq`), and `HasMellin` / `HasPDF` / `cdf` / expectation
identifications for `Complex.foxH` densities.

## Main declarations

* `Papers.«arxiv-2511.09680».map_const_mul_withDensity_ofReal`: pushforward density under positive
  linear scaling `x ↦ c * x`.
* `Papers.«arxiv-2511.09680».map_mul_prod_withDensity_ofReal_eq_of_mellin_eq`: vertical-line
  Mellin uniqueness lifts pointwise continuity and vertical Mellin agreement on `Re(s) = 1` to
  nonnegativity, integrability, and exact `withDensity` identification for product laws.
* `Papers.«arxiv-2511.09680».hasLaw_const_mul_withDensity`,
  `Papers.«arxiv-2511.09680».hasLaw_mul_withDensity_of_mellin_eq`,
  `Papers.«arxiv-2511.09680».hasLaw_const_mul_mul_withDensity_of_mellin_eq`,
  `Papers.«arxiv-2511.09680».hasPDF_of_hasLaw_withDensity_ofReal`,
  `Papers.«arxiv-2511.09680».pdf_eq_of_hasLaw_withDensity_ofReal`,
  `Papers.«arxiv-2511.09680».cdf_withDensity_ofReal_eq_integral_Ioc`, and
  `Papers.«arxiv-2511.09680».integral_comp_of_hasLaw_withDensity`: law, PDF, CDF, and
  expectation transfer lemmas.
* `Papers.«arxiv-2511.09680».hasMellin_inv_mul_complexFoxH_rpow` and
  `Papers.«arxiv-2511.09680».hasMellin_ofReal_inv_mul_complexFoxH_rpow_re`: `HasMellin` for
  `x⁻¹ * foxH (α * x ^ σ)` and its real part on `(0, ∞)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09680

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Scaling and Multiplicative Product Pushforwards of Real Densities -/

section ProductPushforward

/-- Pushforward of `volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` under positive scaling
`x ↦ c * x` (`0 < c`) has real density `u ↦ c⁻¹ * f (u / c)`. -/
theorem map_const_mul_withDensity_ofReal {f : ℝ → ℝ} (hf_meas : Measurable f)
    {c : ℝ} (hc : 0 < c) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map (fun x ↦ c * x) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (c⁻¹ * f (u / c))) := by
  have hm_g : Measurable (fun u : ℝ ↦ ENNReal.ofReal (c⁻¹ * f (u / c))) :=
    (measurable_const.mul (hf_meas.comp (measurable_id.div_const c))).ennreal_ofReal
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_const_mul c) hs,
    withDensity_apply _ (hs.preimage (measurable_const_mul c)),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage (measurable_const_mul c)),
    ← lintegral_indicator hs]
  set e := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have he : volume.map e = ENNReal.ofReal |c⁻¹| • volume := Real.map_volume_mul_left hc.ne'
  have hsub := MeasureTheory.lintegral_map'
    (f := fun u : ℝ ↦ s.indicator (fun u ↦ ENNReal.ofReal (c⁻¹ * f (u / c))) u)
    (μ := volume) (g := e)
    (hm_g.indicator hs).aemeasurable e.measurable.aemeasurable
  rw [he, lintegral_smul_measure, abs_of_pos (inv_pos.mpr hc), smul_eq_mul] at hsub
  have hlhs :
      (∫⁻ x : ℝ, ((fun x ↦ c * x) ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal (f x)) x) =
      ∫⁻ x : ℝ, ENNReal.ofReal c *
        s.indicator (fun u ↦ ENNReal.ofReal (c⁻¹ * f (u / c))) (e x) := by
    refine lintegral_congr fun x ↦ ?_
    change ((fun x ↦ c * x) ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal (f x)) x =
      ENNReal.ofReal c * s.indicator (fun u ↦ ENNReal.ofReal (c⁻¹ * f (u / c))) (c * x)
    by_cases hcx : c * x ∈ s
    · have hx : x ∈ (fun x ↦ c * x) ⁻¹' s := hcx
      rw [indicator_of_mem hx, indicator_of_mem hcx, mul_div_cancel_left₀ x hc.ne',
        ← ENNReal.ofReal_mul hc.le]
      have hc_fx : c * (c⁻¹ * f x) = f x := by field_simp [hc.ne']
      rw [hc_fx]
    · have hx : x ∉ (fun x ↦ c * x) ⁻¹' s := hcx
      rw [indicator_of_notMem hx, indicator_of_notMem hcx, mul_zero]
  have hm_sub : Measurable
      (fun x : ℝ ↦ s.indicator (fun u ↦ ENNReal.ofReal (c⁻¹ * f (u / c))) (e x)) :=
    (hm_g.indicator hs).comp e.measurable
  rw [hlhs, lintegral_const_mul _ hm_sub, ← hsub, ← mul_assoc, ← ENNReal.ofReal_mul hc.le,
    mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- Auxiliary Tonelli identity: for measurable nonnegative functions `f, g : ℝ → ℝ` supported on
`(0, ∞)`, the multiplicative pushforward
`((volume.withDensity (ofReal ∘ f)).prod (volume.withDensity (ofReal ∘ g))).map (p ↦ p.1 * p.2)`
equals `volume.withDensity` of the `ℝ≥0∞`-valued multiplicative Mellin convolution. -/
private lemma map_mul_prod_withDensity_ofReal_eq_lintegral {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hg_nn : ∀ y, 0 ≤ g y)
    (hf_supp : ∀ x ≤ 0, f x = 0) (hg_supp : ∀ y ≤ 0, g y = 0) :
    ((volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
        (volume.withDensity (fun y ↦ ENNReal.ofReal (g y)))).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      volume.withDensity (fun u : ℝ ↦
        if 0 < u then
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y⁻¹ * f (u / y) * g y)
        else 0) := by
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let ν := volume.withDensity (fun y ↦ ENNReal.ofReal (g y))
  have hm_f : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f x)) := hf_meas.ennreal_ofReal
  have hm_g : Measurable (fun y : ℝ ↦ ENNReal.ofReal (g y)) := hg_meas.ennreal_ofReal
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (p.2⁻¹ * f (p.1 / p.2) * g p.2)
  have hK_meas : Measurable K :=
    ((measurable_snd.inv.mul (hf_meas.comp (measurable_fst.div measurable_snd))).mul
      (hg_meas.comp measurable_snd)).ennreal_ofReal
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_mul hs, withDensity_apply _ hs, ← lintegral_indicator hs]
  let F : ℝ × ℝ → ℝ≥0∞ := ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s).indicator 1
  have hF_meas : Measurable F := measurable_one.indicator (hs.preimage measurable_mul)
  have hstep1 : (μ.prod ν) ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) =
      ∫⁻ y : ℝ, ENNReal.ofReal (g y) *
        ∫⁻ x : ℝ, ENNReal.ofReal (f x) * F (x, y) := by
    rw [← lintegral_indicator_one (hs.preimage measurable_mul)]
    change ∫⁻ p : ℝ × ℝ, F p ∂(μ.prod ν) = _
    rw [lintegral_prod_symm F hF_meas.aemeasurable]
    have hinner_meas : Measurable (fun y : ℝ ↦ ∫⁻ x : ℝ, F (x, y) ∂μ) :=
      hF_meas.lintegral_prod_left'
    rw [lintegral_withDensity_eq_lintegral_mul volume hm_g hinner_meas]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply]
    congr 1
    exact lintegral_withDensity_eq_lintegral_mul volume hm_f (hF_meas.comp measurable_prodMk_right)
  have hstep2 :
      (∫⁻ y : ℝ, ENNReal.ofReal (g y) * ∫⁻ x : ℝ, ENNReal.ofReal (f x) * F (x, y)) =
      ∫⁻ y in Ioi (0 : ℝ),
        ∫⁻ u in Ioi (0 : ℝ), s.indicator 1 u * K (u, y) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : 0 < y
    · rw [indicator_of_mem (mem_Ioi.mpr hy)]
      set e := (Homeomorph.mulRight₀ y hy.ne').toMeasurableEquiv
      have he : volume.map e = ENNReal.ofReal |y⁻¹| • volume := Real.map_volume_mul_right hy.ne'
      have hsub := MeasureTheory.lintegral_map'
        (f := fun u : ℝ ↦ s.indicator 1 u * ENNReal.ofReal (y⁻¹ * f (u / y) * g y))
        (μ := volume) (g := e)
        ((measurable_one.indicator hs).mul (hK_meas.comp measurable_prodMk_right)).aemeasurable
        e.measurable.aemeasurable
      rw [he, lintegral_smul_measure, abs_of_pos (inv_pos.mpr hy), smul_eq_mul] at hsub
      have he_eq :
          (ENNReal.ofReal (g y) * ∫⁻ x : ℝ, ENNReal.ofReal (f x) * F (x, y)) =
          ENNReal.ofReal y *
            (ENNReal.ofReal y⁻¹ *
              ∫⁻ u : ℝ, s.indicator 1 u * ENNReal.ofReal (y⁻¹ * f (u / y) * g y)) := by
        have hm_lhs : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f x) * F (x, y)) :=
          hm_f.mul (hF_meas.comp measurable_prodMk_right)
        have hlhs :
            (ENNReal.ofReal (g y) * ∫⁻ x : ℝ, ENNReal.ofReal (f x) * F (x, y)) =
            ∫⁻ x : ℝ, ENNReal.ofReal y *
              (s.indicator 1 (e x) * ENNReal.ofReal (y⁻¹ * f (e x / y) * g y)) := by
          rw [← lintegral_const_mul _ hm_lhs]
          refine lintegral_congr fun x ↦ ?_
          change ENNReal.ofReal (g y) * (ENNReal.ofReal (f x) * F (x, y)) =
            ENNReal.ofReal y *
              (s.indicator 1 (x * y) * ENNReal.ofReal (y⁻¹ * f ((x * y) / y) * g y))
          rw [mul_div_cancel_right₀ x hy.ne']
          have h1 : ENNReal.ofReal y * ENNReal.ofReal (y⁻¹ * f x * g y) =
              ENNReal.ofReal (g y) * ENNReal.ofReal (f x) := by
            rw [← ENNReal.ofReal_mul hy.le, ← ENNReal.ofReal_mul (hg_nn y)]
            congr 1; field_simp [hy.ne']
          by_cases hxy : x * y ∈ s
          · have hx : (x, y) ∈ (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s := hxy
            simp only [F, indicator_of_mem hx, indicator_of_mem hxy, Pi.one_apply, mul_one,
              one_mul]
            exact h1.symm
          · have hx : (x, y) ∉ (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s := hxy
            simp only [F, indicator_of_notMem hx, indicator_of_notMem hxy, mul_zero, zero_mul]
        have hm_rhs : Measurable (fun x : ℝ ↦
            s.indicator 1 (e x) * ENNReal.ofReal (y⁻¹ * f (e x / y) * g y)) :=
          ((measurable_one.indicator hs).comp e.measurable).mul
            (((measurable_const.mul (hf_meas.comp (e.measurable.div_const y))).mul
              measurable_const).ennreal_ofReal)
        rw [hlhs, lintegral_const_mul _ hm_rhs, ← hsub]
      rw [he_eq, ← mul_assoc, ← ENNReal.ofReal_mul hy.le, mul_inv_cancel₀ hy.ne',
        ENNReal.ofReal_one, one_mul, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : 0 < u
      · rw [indicator_of_mem (mem_Ioi.mpr hu)]
      · have hu' : u ∉ Ioi (0 : ℝ) := hu
        rw [indicator_of_notMem hu',
          hf_supp (u / y) (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hu) hy.le)]
        simp
    · rw [indicator_of_notMem hy, hg_supp y (not_lt.mp hy)]
      simp
  have hswap :
      (∫⁻ y in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), s.indicator 1 u * K (u, y)) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), s.indicator 1 u * K (u, y) := by
    have h1 := setLIntegral_prod_symm (μ := volume) (ν := volume) (s := Ioi 0) (t := Ioi 0)
      (fun p : ℝ × ℝ ↦ s.indicator 1 p.1 * K p)
      (((measurable_one.indicator hs).comp measurable_fst).mul hK_meas).aemeasurable
    have h2 := setLIntegral_prod (μ := volume) (ν := volume) (s := Ioi 0) (t := Ioi 0)
      (fun p : ℝ × ℝ ↦ s.indicator 1 p.1 * K p)
      (((measurable_one.indicator hs).comp measurable_fst).mul hK_meas).aemeasurable
    exact h1.symm.trans h2
  rw [hstep1, hstep2, hswap, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : 0 < u
  · rw [indicator_of_mem (mem_Ioi.mpr hu)]
    by_cases hus : u ∈ s
    · simp only [indicator_of_mem hus, Pi.one_apply, one_mul, hu, ↓reduceIte]; rfl
    · simp only [indicator_of_notMem hus, zero_mul, lintegral_zero]
  · rw [indicator_of_notMem hu]
    by_cases hus : u ∈ s
    · simp only [indicator_of_mem hus, hu, ↓reduceIte]
    · simp only [indicator_of_notMem hus]

end ProductPushforward

/-! ### 2. Mellin Convergence and Vertical-Line Uniqueness for Real Densities -/

section MellinUniqueness

/-- Any real function integrable on `(0, ∞)` is `MellinConvergent` along the entire vertical
line `Re(s) = 1`. -/
theorem mellinConvergent_ofReal_one {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (y : ℝ) :
    MellinConvergent (fun x : ℝ ↦ (f x : ℂ)) (1 + (y : ℂ) * Complex.I) := by
  rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)]
  have hnorm : IntegrableOn (fun t : ℝ ↦ ‖f t‖) (Ioi 0) := hf.norm
  refine hnorm.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp [Real.norm_eq_abs, Real.rpow_zero]

/-- Mellin transform at `s = 1` of a real function equals the complex cast of its integral on
`(0, ∞)`. -/
theorem mellin_ofReal_one {f : ℝ → ℝ} :
    mellin (fun x : ℝ ↦ (f x : ℂ)) 1 = ((∫ x in Ioi (0 : ℝ), f x : ℝ) : ℂ) := by
  rw [mellin]
  have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℂ) - 1) • (f t : ℂ))
      (fun t : ℝ ↦ (f t : ℂ)) (Ioi 0) := fun t _ ↦ by simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, Complex.integral_ofReal_set]

/-- **Vertical-line Mellin uniqueness for multiplicative product densities**: if `f, g` are
measurable nonnegative integrable densities supported on `(0, ∞)`, and `h : ℝ → ℝ` is continuous
on `(0, ∞)`, vanishes on `(-∞, 0]`, is Mellin-convergent at `1`, and satisfies
`mellin h_C (1 + y * I) = mellin f_C (1 + y * I) * mellin g_C (1 + y * I)` for all `y : ℝ`, then:
1. `0 ≤ h x` for all `x ∈ Ioi 0`,
2. `Integrable h volume`, and
3. `((volume.withDensity (ofReal ∘ f)).prod (volume.withDensity (ofReal ∘ g))).map (p ↦ p.1 * p.2)`
   equals `volume.withDensity (fun x ↦ ENNReal.ofReal (h x))`. -/
theorem map_mul_prod_withDensity_ofReal_eq_of_mellin_eq
    {f g h : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y)
    (hf_supp : ∀ x ≤ 0, f x = 0) (hg_supp : ∀ y ≤ 0, g y = 0)
    (hh_supp : ∀ x ≤ 0, h x = 0)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hh_cont : ContinuousOn h (Ioi 0))
    (hh_mellin : MellinConvergent (fun x : ℝ ↦ (h x : ℂ)) 1)
    (heq : ∀ y : ℝ, mellin (fun x : ℝ ↦ (h x : ℂ)) (1 + (y : ℂ) * Complex.I) =
      mellin (fun x : ℝ ↦ (f x : ℂ)) (1 + (y : ℂ) * Complex.I) *
        mellin (fun x : ℝ ↦ (g x : ℂ)) (1 + (y : ℂ) * Complex.I)) :
    (∀ x ∈ Ioi (0 : ℝ), 0 ≤ h x) ∧ Integrable h volume ∧
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
          (volume.withDensity (fun y ↦ ENNReal.ofReal (g y)))).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (h x)) := by
  let fC : ℝ → ℂ := fun x ↦ (f x : ℂ)
  let gC : ℝ → ℂ := fun x ↦ (g x : ℂ)
  let hC : ℝ → ℂ := fun x ↦ (h x : ℂ)
  let convC : ℝ → ℂ := MeasureTheory.mellinMulConv fC gC
  have hf_m1 : MellinConvergent fC 1 := by
    simpa using mellinConvergent_ofReal_one hf_int.integrableOn 0
  have hg_m1 : MellinConvergent gC 1 := by
    simpa using mellinConvergent_ofReal_one hg_int.integrableOn 0
  have hconv_m1 : MellinConvergent convC 1 := hf_m1.mellinMulConv hg_m1
  have hae_mellin : hC =ᵐ[volume.restrict (Ioi 0)] convC := by
    refine MeasureTheory.ae_eq_of_mellin_vertical_eq hh_mellin hconv_m1 fun y ↦ ?_
    have hfy : MellinConvergent fC ((1 : ℝ) + (y : ℂ) * Complex.I) := by
      simpa using mellinConvergent_ofReal_one hf_int.integrableOn y
    have hgy : MellinConvergent gC ((1 : ℝ) + (y : ℂ) * Complex.I) := by
      simpa using mellinConvergent_ofReal_one hg_int.integrableOn y
    have heq' : mellin hC ((1 : ℝ) + (y : ℂ) * Complex.I) =
        mellin fC ((1 : ℝ) + (y : ℂ) * Complex.I) *
          mellin gC ((1 : ℝ) + (y : ℂ) * Complex.I) := by
      simpa [hC, fC, gC] using heq y
    rw [heq', MeasureTheory.mellin_mellinMulConv hfy hgy]
  let convR : ℝ → ℝ := fun u ↦ (convC u).re
  have hae_h_convR : h =ᵐ[volume.restrict (Ioi 0)] convR := by
    filter_upwards [hae_mellin] with u hu
    simpa [hC, convR] using congrArg Complex.re hu
  have hconvR_nonneg : ∀ u : ℝ, 0 ≤ convR u := fun u ↦ by
    dsimp only [convR, convC]
    rw [MeasureTheory.mellinMulConv_eq_integral]
    have hcongr : (fun t : ℝ ↦ t⁻¹ • (fC (u / t) * gC t)) =
        fun t : ℝ ↦ (((t⁻¹ * (f (u / t) * g t) : ℝ)) : ℂ) := by
      ext t; simp [fC, gC, Complex.real_smul]
    rw [hcongr, Complex.integral_ofReal_set, Complex.ofReal_re]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (inv_nonneg.mpr ht.le) (mul_nonneg (hf_nn _) (hg_nn _))
  have hh_nonneg_Ioi : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ h x := by
    have hae_nn : ∀ᵐ u ∂(volume.restrict (Ioi 0)), 0 ≤ h u := by
      filter_upwards [hae_h_convR] with u hu
      rw [hu]; exact hconvR_nonneg u
    intro x hx
    by_contra hx_neg
    have hx_lt : h x < 0 := lt_of_not_ge hx_neg
    have hcont_at : ContinuousAt h x := hh_cont.continuousAt (isOpen_Ioi.mem_nhds hx)
    have hev : ∀ᶠ u in 𝓝 x, u ∈ Ioi (0 : ℝ) ∧ h u < 0 :=
      Filter.Eventually.and (Ioi_mem_nhds hx) (hcont_at.eventually (Iio_mem_nhds hx_lt))
    obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hpos : 0 < volume (Metric.ball x r) := Metric.measure_ball_pos volume x hr
    have hnull : volume (Metric.ball x r) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hae_nn
      refine measure_mono_null (fun u hu ↦ ?_) hae_nn
      have hmem := hr_sub u hu
      simp only [mem_ofPred, not_imp, not_le]
      exact ⟨hmem.1, hmem.2⟩
    exact hpos.ne' hnull
  have hh_int : Integrable h volume := by
    have hh_Ioi : IntegrableOn h (Ioi 0) := by
      have h1 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((1 : ℂ) - 1) • (h x : ℂ)) (Ioi 0) :=
        hh_mellin
      have h2 : IntegrableOn (fun x : ℝ ↦ (h x : ℂ)) (Ioi 0) :=
        h1.congr_fun (fun x _ ↦ by simp) measurableSet_Ioi
      refine (h2.norm).mono' hh_meas.aestronglyMeasurable ?_
      filter_upwards with x
      simp [Real.norm_eq_abs]
    have hh_Iic : IntegrableOn h (Iic 0) :=
      integrableOn_zero.congr_fun (fun x hx ↦ (hh_supp x hx).symm) measurableSet_Iic
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    exact hh_Iic.union hh_Ioi
  refine ⟨hh_nonneg_Ioi, hh_int, ?_⟩
  rw [map_mul_prod_withDensity_ofReal_eq_lintegral hf_meas hg_meas hg_nn hf_supp hg_supp]
  refine withDensity_congr_ae ?_
  have hfin_f : IsFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
    isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
      exact ENNReal.ofReal_ne_top)
  have hfin_g : IsFiniteMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (g y))) :=
    isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
      exact ENNReal.ofReal_ne_top)
  have htot_lt_top :
      (∫⁻ u : ℝ, if 0 < u then
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y⁻¹ * f (u / y) * g y)
        else 0) < ⊤ := by
    have hmap := map_mul_prod_withDensity_ofReal_eq_lintegral
      hf_meas hg_meas hg_nn hf_supp hg_supp
    have htot := congrArg (fun M : Measure ℝ ↦ M univ) hmap
    rw [Measure.map_apply measurable_mul MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at htot
    rw [← htot]
    exact measure_lt_top _ _
  have hae_lt_top : ∀ᵐ u ∂volume,
      (if 0 < u then ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y⁻¹ * f (u / y) * g y) else 0) < ⊤ :=
    ae_lt_top (Measurable.ite measurableSet_Ioi
      (((measurable_snd.inv.mul (hf_meas.comp (measurable_fst.div measurable_snd))).mul
        (hg_meas.comp measurable_snd)).ennreal_ofReal.lintegral_prod_right')
      measurable_const) htot_lt_top.ne
  have hae_Ioi : ∀ᵐ u ∂volume.restrict (Ioi 0), h u = convR u := hae_h_convR
  rw [ae_restrict_iff' measurableSet_Ioi] at hae_Ioi
  filter_upwards [hae_lt_top, hae_Ioi] with u hu_top hu_eq
  by_cases hu : 0 < u
  · simp only [hu, ↓reduceIte] at hu_top ⊢
    have hnn_y : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ y⁻¹ * f (u / y) * g y := fun y hy ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hy.le) (hf_nn _)) (hg_nn _)
    have hmeas_y : AEStronglyMeasurable (fun y : ℝ ↦ y⁻¹ * f (u / y) * g y)
        (volume.restrict (Ioi 0)) :=
      ((measurable_inv.mul (hf_meas.comp (measurable_const.div measurable_id))).mul
        hg_meas).aestronglyMeasurable
    have hfin_y : HasFiniteIntegral (fun y : ℝ ↦ y⁻¹ * f (u / y) * g y)
        (volume.restrict (Ioi 0)) := by
      rw [hasFiniteIntegral_iff_eNorm]
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hu_top
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.eNorm_eq_ofReal (hnn_y y hy)]
    have hint_y : IntegrableOn (fun y : ℝ ↦ y⁻¹ * f (u / y) * g y) (Ioi 0) :=
      ⟨hmeas_y, hfin_y⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnn_y))]
    have hconvR_val : convR u = ∫ y in Ioi (0 : ℝ), y⁻¹ * f (u / y) * g y := by
      dsimp only [convR, convC]
      rw [MeasureTheory.mellinMulConv_eq_integral]
      have hcongr : (fun t : ℝ ↦ t⁻¹ • (fC (u / t) * gC t)) =
          fun t : ℝ ↦ (((t⁻¹ * (f (u / t) * g t) : ℝ)) : ℂ) := by
        ext t; simp [fC, gC, Complex.real_smul]
      rw [hcongr, Complex.integral_ofReal_set, Complex.ofReal_re]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      ring
    rw [← hconvR_val, hu_eq hu]
  · simp only [hu, ↓reduceIte, hh_supp u (not_lt.mp hu), ENNReal.ofReal_zero]

end MellinUniqueness

/-! ### 3. Law, PDF, CDF, and Expectation Transfer for `withDensity` Real Laws -/

section LawAndTransfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Positive scaling law: if `X` has density `f` w.r.t. Lebesgue measure and `0 < c`, then
`fun ω ↦ c * X ω` has density `fun u ↦ c⁻¹ * f (u / c)`. -/
theorem hasLaw_const_mul_withDensity {X : Ω → ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f) {c : ℝ} (hc : 0 < c)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P) :
    HasLaw (fun ω ↦ c * X ω)
      (volume.withDensity (fun u ↦ ENNReal.ofReal (c⁻¹ * f (u / c)))) P where
  aemeasurable := (measurable_const_mul c).comp_aemeasurable hX.aemeasurable
  map_eq := by
    rw [← Function.comp_def (fun x ↦ c * x) X,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul c).aemeasurable hX.aemeasurable,
      hX.map_eq, map_const_mul_withDensity_ofReal hf_meas hc]

/-- Product-law identification via vertical Mellin equality: if `X` and `Y` are independent with
nonnegative integrable densities `f, g` supported on `(0, ∞)`, and `h` satisfies the conditions of
`map_mul_prod_withDensity_ofReal_eq_of_mellin_eq`, then `fun ω ↦ X ω * Y ω` has law
`volume.withDensity (fun x ↦ ENNReal.ofReal (h x))`. -/
theorem hasLaw_mul_withDensity_of_mellin_eq [IsFiniteMeasure P]
    {X Y : Ω → ℝ} {f g h : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y)
    (hf_supp : ∀ x ≤ 0, f x = 0) (hg_supp : ∀ y ≤ 0, g y = 0)
    (hh_supp : ∀ x ≤ 0, h x = 0)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hh_cont : ContinuousOn h (Ioi 0))
    (hh_mellin : MellinConvergent (fun x : ℝ ↦ (h x : ℂ)) 1)
    (heq : ∀ y : ℝ, mellin (fun x : ℝ ↦ (h x : ℂ)) (1 + (y : ℂ) * Complex.I) =
      mellin (fun x : ℝ ↦ (f x : ℂ)) (1 + (y : ℂ) * Complex.I) *
        mellin (fun x : ℝ ↦ (g x : ℂ)) (1 + (y : ℂ) * Complex.I))
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P)
    (hY : HasLaw Y (volume.withDensity (fun y ↦ ENNReal.ofReal (g y))) P)
    (hXY : X ⟂ᵢ[P] Y) :
    HasLaw (fun ω ↦ X ω * Y ω) (volume.withDensity (fun x ↦ ENNReal.ofReal (h x))) P := by
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω))
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
        (volume.withDensity (fun y ↦ ENNReal.ofReal (g y)))) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  have hmul : HasLaw (fun ω ↦ (fun p : ℝ × ℝ ↦ p.1 * p.2) (X ω, Y ω))
      (((volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
        (volume.withDensity (fun y ↦ ENNReal.ofReal (g y)))).map (fun p : ℝ × ℝ ↦ p.1 * p.2))
      P :=
    ⟨measurable_mul.comp_aemeasurable hprod.aemeasurable, by
      rw [← Function.comp_def (fun p : ℝ × ℝ ↦ p.1 * p.2) (fun ω ↦ (X ω, Y ω)),
        ← AEMeasurable.map_map_of_aemeasurable measurable_mul.aemeasurable hprod.aemeasurable,
        hprod.map_eq]⟩
  have hdens := (map_mul_prod_withDensity_ofReal_eq_of_mellin_eq
    hf_meas hg_meas hh_meas hf_nn hg_nn hf_supp hg_supp hh_supp
    hf_int hg_int hh_cont hh_mellin heq).2.2
  exact ⟨hmul.aemeasurable, hmul.map_eq.trans hdens⟩

/-- Scaled product-law identification via vertical Mellin equality: if `X` and `Y` are
independent with nonnegative integrable densities `f, g` supported on `(0, ∞)`, `0 < c`, and
`h` matches the vertical Mellin transform
`c ^ (y * I) * mellin f (1 + y * I) * mellin g (1 + y * I)`,
then `fun ω ↦ c * X ω * Y ω` has law `volume.withDensity (fun x ↦ ENNReal.ofReal (h x))`. -/
theorem hasLaw_const_mul_mul_withDensity_of_mellin_eq [IsFiniteMeasure P]
    {X Y : Ω → ℝ} {f g h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y)
    (hf_supp : ∀ x ≤ 0, f x = 0) (hg_supp : ∀ y ≤ 0, g y = 0)
    (hh_supp : ∀ x ≤ 0, h x = 0)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hh_cont : ContinuousOn h (Ioi 0))
    (hh_mellin : MellinConvergent (fun x : ℝ ↦ (h x : ℂ)) 1)
    (heq : ∀ y : ℝ, mellin (fun x : ℝ ↦ (h x : ℂ)) (1 + (y : ℂ) * Complex.I) =
      (c : ℂ) ^ ((y : ℂ) * Complex.I) *
        mellin (fun x : ℝ ↦ (f x : ℂ)) (1 + (y : ℂ) * Complex.I) *
        mellin (fun x : ℝ ↦ (g x : ℂ)) (1 + (y : ℂ) * Complex.I))
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P)
    (hY : HasLaw Y (volume.withDensity (fun y ↦ ENNReal.ofReal (g y))) P)
    (hXY : X ⟂ᵢ[P] Y) :
    HasLaw (fun ω ↦ c * X ω * Y ω)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (h x))) P := by
  let f₁ : ℝ → ℝ := fun u ↦ c⁻¹ * f (u / c)
  have hf₁_meas : Measurable f₁ :=
    measurable_const.mul (hf_meas.comp (measurable_id.div_const c))
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦ mul_nonneg (inv_nonneg.mpr hc.le) (hf_nn _)
  have hf₁_supp : ∀ x ≤ 0, f₁ x = 0 := fun x hx ↦ by
    dsimp [f₁]; rw [hf_supp (x / c) (div_nonpos_of_nonpos_of_nonneg hx hc.le), mul_zero]
  have hf₁_int : Integrable f₁ volume := by
    have : IsFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
      isFiniteMeasure_withDensity (by
        rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
        exact ENNReal.ofReal_ne_top)
    have hmap := map_const_mul_withDensity_ofReal hf_meas hc
    have : IsFiniteMeasure ((volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map
        (fun x ↦ c * x)) := Measure.isFiniteMeasure_map _ _
    exact TauCeti.Probability.integrable_of_eq_withDensity hmap hf₁_meas.aemeasurable
      (ae_of_all _ hf₁_nn)
  have hcX : HasLaw (fun ω ↦ c * X ω)
      (volume.withDensity (fun u ↦ ENNReal.ofReal (f₁ u))) P :=
    hasLaw_const_mul_withDensity hf_meas hc hX
  have hcXY : (fun ω ↦ c * X ω) ⟂ᵢ[P] Y :=
    hXY.comp (measurable_const_mul c) measurable_id
  have heq' : ∀ y : ℝ, mellin (fun x : ℝ ↦ (h x : ℂ)) (1 + (y : ℂ) * Complex.I) =
      mellin (fun x : ℝ ↦ (f₁ x : ℂ)) (1 + (y : ℂ) * Complex.I) *
        mellin (fun x : ℝ ↦ (g x : ℂ)) (1 + (y : ℂ) * Complex.I) := by
    intro y
    rw [heq y]
    congr 1
    let s : ℂ := 1 + (y : ℂ) * Complex.I
    have hm_div : mellin (fun u : ℝ ↦ (f₁ u : ℂ)) s =
        (c⁻¹ : ℂ) * mellin (fun u : ℝ ↦ (f (c⁻¹ * u) : ℂ)) s := by
      simp only [f₁, mellin, Complex.ofReal_mul, Complex.ofReal_inv, smul_eq_mul, div_eq_inv_mul]
      simp_rw [mul_left_comm _ (c⁻¹ : ℂ)]
      exact integral_const_mul _ _
    have hm_scale := mellin_comp_mul_left (fun x : ℝ ↦ (f x : ℂ)) s (inv_pos.mpr hc)
    simp only [smul_eq_mul, Complex.ofReal_inv] at hm_scale
    rw [hm_div, hm_scale]
    have hcpow : (c : ℂ)⁻¹ * (c : ℂ)⁻¹ ^ (-s) = (c : ℂ) ^ ((y : ℂ) * Complex.I) := by
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
      have harg : (c : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hc.le]
        exact Real.pi_ne_zero.symm
      rw [Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h harg),
        ← Complex.cpow_neg, neg_neg, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hc0]
      congr 1
      simp [s, add_comm]
    rw [← mul_assoc, hcpow]
  exact hasLaw_mul_withDensity_of_mellin_eq hf₁_meas hg_meas hh_meas hf₁_nn hg_nn hf₁_supp
    hg_supp hh_supp hf₁_int hg_int hh_cont hh_mellin heq' hcX hY hcXY

/-- A random variable with law `volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` admits a
Lebesgue PDF. -/
theorem hasPDF_of_hasLaw_withDensity_ofReal {X : Ω → ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P) :
    HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity hf_meas.ennreal_ofReal.aemeasurable hX

/-- The Lebesgue PDF of a random variable with law
`volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` agrees Lebesgue-a.e. with
`fun x ↦ ENNReal.ofReal (f x)`. -/
theorem pdf_eq_of_hasLaw_withDensity_ofReal {X : Ω → ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P) :
    pdf X P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hf_meas.ennreal_ofReal.aemeasurable hX

/-- CDF of a real probability density supported on `(0, ∞)` evaluated at `x > 0` equals the
Lebesgue integral over `(0, x]`. -/
theorem cdf_withDensity_ofReal_eq_integral_Ioc {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hf_supp : ∀ t ≤ 0, f t = 0)
    (hf_int : Integrable f volume)
    (hp : IsProbabilityMeasure (volume.withDensity (fun t ↦ ENNReal.ofReal (f t))))
    {x : ℝ} (hx : 0 < x) :
    cdf (volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) x = ∫ t in Ioc 0 x, f t := by
  rw [@cdf_eq_real _ hp x,
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hf_nn) measurableSet_Iic
      hf_int.integrableOn.aemeasurable]
  have hsplit : Iic x = Iic (0 : ℝ) ∪ Ioc 0 x := (Iic_union_Ioc_eq_Iic hx.le).symm
  rw [hsplit, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    hf_int.integrableOn hf_int.integrableOn]
  have hzero : ∫ t in Iic (0 : ℝ), f t = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ : ℝ ↦ (0 : ℝ))
      fun t ht ↦ hf_supp t ht, integral_zero]
  rw [hzero, zero_add]

/-- Expectation of `F ∘ X` for a random variable `X` with density `f` supported on `(0, ∞)`
reduces to `∫ x in Ioi 0, F x * f x`. -/
theorem integral_comp_of_hasLaw_withDensity {X : Ω → ℝ} {f F : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_supp : ∀ x ≤ 0, f x = 0)
    (hF_meas : AEStronglyMeasurable F (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))))
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P) :
    ∫ ω, F (X ω) ∂P = ∫ x in Ioi (0 : ℝ), F x * f x := by
  rw [← Function.comp_def F X, hX.integral_comp hF_meas,
    TauCeti.Probability.integral_withDensity_ofReal hf_meas.aemeasurable (ae_of_all _ hf_nn)]
  by_cases hint : IntegrableOn (fun x : ℝ ↦ f x • F x) (Ioi 0)
  · have hIic_int : IntegrableOn (fun x : ℝ ↦ f x • F x) (Iic 0) :=
      integrableOn_zero.congr_fun
        (fun x hx ↦ by simp [smul_eq_mul, hf_supp x hx]) measurableSet_Iic
    have hIic : ∫ x in Iic (0 : ℝ), f x • F x = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ : ℝ ↦ (0 : ℝ))
        fun x hx ↦ by simp [smul_eq_mul, hf_supp x hx], integral_zero]
    rw [← setIntegral_univ, ← Iic_union_Ioi,
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic_int hint, hIic, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [smul_eq_mul, mul_comm]
  · have hnot_univ : ¬ Integrable (fun x : ℝ ↦ f x • F x) volume :=
      fun h ↦ hint h.integrableOn
    have hnot_Ioi : ¬ IntegrableOn (fun x : ℝ ↦ F x * f x) (Ioi 0) := by
      refine fun h ↦ hint (h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi)
      simp [smul_eq_mul, mul_comm]
    rw [integral_undef hnot_univ, integral_undef hnot_Ioi]

end LawAndTransfer

/-! ### 4. Mellin Transforms of `x⁻¹ * Complex.foxH (α * x ^ σ)` -/

section FoxHMellin

/-- `HasMellin` for `fun x ↦ (x : ℂ)⁻¹ * Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)`
inside an open valid strip `IsComplexFoxHOpenStrip p q m n a b c₁ c₂`. -/
theorem hasMellin_inv_mul_complexFoxH_rpow {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {c₁ c₂ κ α σ : ℝ} {s : ℂ}
    (hstrip : IsComplexFoxHOpenStrip p q m n a b c₁ c₂)
    (hκ : κ ∈ Ioo c₁ c₂) (hα : 0 < α) (hσ : 0 < σ)
    (hs₀ : c₁ < -((s - 1) / (σ : ℂ)).re) (hs₁ : -((s - 1) / (σ : ℂ)).re < c₂) :
    HasMellin
      (fun x : ℝ ↦ (x : ℂ)⁻¹ * Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ))
      s
      ((σ : ℂ)⁻¹ * (α : ℂ) ^ (-((s - 1) / (σ : ℂ))) *
        Complex.mellinBarnesKernel p q m n a b (-((s - 1) / (σ : ℂ)))) := by
  let w : ℂ := (s - 1) / (σ : ℂ)
  have hm0 : HasMellin (fun y : ℝ ↦ Complex.foxH p q m n a b κ (y : ℂ)) w
      (Complex.mellinBarnesKernel p q m n a b (-w)) :=
    hasMellin_complexFoxH hstrip hκ hs₀ hs₁
  have hconv1 : MellinConvergent
      (fun y : ℝ ↦ Complex.foxH p q m n a b κ ((α * y : ℝ) : ℂ)) w := by
    have h := (MellinConvergent.comp_mul_left (f := fun y : ℝ ↦ Complex.foxH p q m n a b κ (y : ℂ))
      (s := w) hα).mpr hm0.1
    simpa [Complex.ofReal_mul] using h
  have hval1 : mellin (fun y : ℝ ↦ Complex.foxH p q m n a b κ ((α * y : ℝ) : ℂ)) w =
      (α : ℂ) ^ (-w) * Complex.mellinBarnesKernel p q m n a b (-w) := by
    have h := mellin_comp_mul_left (fun y : ℝ ↦ Complex.foxH p q m n a b κ (y : ℂ)) w hα
    simp only [smul_eq_mul] at h
    rw [hm0.2] at h
    simpa [Complex.ofReal_mul] using h
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
  have hdiv : (s - 1) / (σ : ℝ) = w := rfl
  have hconv2 : MellinConvergent
      (fun x : ℝ ↦ Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)) (s - 1) := by
    have h := (MellinConvergent.comp_rpow
      (f := fun y : ℝ ↦ Complex.foxH p q m n a b κ ((α * y : ℝ) : ℂ))
      (s := s - 1) hσ.ne').mpr (by simpa [hdiv] using hconv1)
    exact h
  have hval2 : mellin (fun x : ℝ ↦ Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)) (s - 1) =
      (σ : ℂ)⁻¹ * ((α : ℂ) ^ (-w) * Complex.mellinBarnesKernel p q m n a b (-w)) := by
    have h := mellin_comp_rpow
      (fun y : ℝ ↦ Complex.foxH p q m n a b κ ((α * y : ℝ) : ℂ)) (s - 1) σ
    rw [abs_of_pos hσ, Complex.real_smul, Complex.ofReal_inv, hdiv, hval1] at h
    exact h
  have hconv3 : MellinConvergent
      (fun x : ℝ ↦ (x : ℂ)⁻¹ * Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)) s := by
    have h := (MellinConvergent.cpow_smul
      (f := fun x : ℝ ↦ Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ))
      (s := s) (a := (-1 : ℂ))).mpr (by simpa [sub_eq_add_neg] using hconv2)
    refine h.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    simp [Complex.cpow_neg_one]
  have hval3 : mellin
      (fun x : ℝ ↦ (x : ℂ)⁻¹ * Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)) s =
      (σ : ℂ)⁻¹ * (α : ℂ) ^ (-w) * Complex.mellinBarnesKernel p q m n a b (-w) := by
    have h := mellin_cpow_smul
      (fun x : ℝ ↦ Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)) s (-1)
    have heq_m : mellin
        (fun x : ℝ ↦ (x : ℂ)⁻¹ * Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)) s =
        mellin (fun x : ℝ ↦ (x : ℂ) ^ (-1 : ℂ) •
          Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)) s := by
      rw [mellin, mellin]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp [Complex.cpow_neg_one]
    rw [heq_m, h, show s + (-1 : ℂ) = s - 1 by ring, hval2, mul_assoc]
  exact ⟨hconv3, hval3⟩

/-- Real-cast version of `hasMellin_inv_mul_complexFoxH_rpow` when all Fox-$H$ parameters have
zero imaginary part. -/
theorem hasMellin_ofReal_inv_mul_complexFoxH_rpow_re {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {c₁ c₂ κ α σ : ℝ} {s : ℂ}
    (ha : ∀ i, (a i).1.im = 0) (hb : ∀ j, (b j).1.im = 0)
    (hstrip : IsComplexFoxHOpenStrip p q m n a b c₁ c₂)
    (hκ : κ ∈ Ioo c₁ c₂) (hα : 0 < α) (hσ : 0 < σ)
    (hs₀ : c₁ < -((s - 1) / (σ : ℂ)).re) (hs₁ : -((s - 1) / (σ : ℂ)).re < c₂) :
    HasMellin
      (fun x : ℝ ↦ ((if 0 < x then
        x⁻¹ * (Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)).re else 0 : ℝ) : ℂ))
      s
      ((σ : ℂ)⁻¹ * (α : ℂ) ^ (-((s - 1) / (σ : ℂ))) *
        Complex.mellinBarnesKernel p q m n a b (-((s - 1) / (σ : ℂ)))) := by
  have hm := hasMellin_inv_mul_complexFoxH_rpow hstrip hκ hα hσ hs₀ hs₁
  have hcongr : EqOn
      (fun x : ℝ ↦ (x : ℂ)⁻¹ * Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ))
      (fun x : ℝ ↦ ((if 0 < x then
        x⁻¹ * (Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)).re else 0 : ℝ) : ℂ))
      (Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    have him : (Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)).im = 0 :=
      complexFoxH_im_eq_zero ha hb κ (mul_pos hα (Real.rpow_pos_of_pos hx σ))
    rw [Complex.ofReal_mul] at him
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    apply Complex.ext <;> simp [him]
  refine ⟨hm.1.congr_fun (fun x hx ↦ congrArg ((x : ℂ) ^ (s - 1) • ·) (hcongr hx))
      measurableSet_Ioi, ?_⟩
  rw [← hm.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
    congrArg ((x : ℂ) ^ (s - 1) • ·) (hcongr hx).symm

end FoxHMellin

end Papers.arxiv_2511_09680

end
