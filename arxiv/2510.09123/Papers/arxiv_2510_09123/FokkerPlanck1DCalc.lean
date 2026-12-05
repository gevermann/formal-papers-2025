module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giuseppe Toscani,
   "Energy distance and evolution problems: a promising tool for kinetic equations",
   arXiv:2510.09123, https://arxiv.org/abs/2510.09123v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2510_09123.CramerDistance
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Density

/-!
# One-Dimensional CDF Calculus, Integration by Parts, and Cramér Toolkit

This module provides the shared calculus, dominated differentiation, boundary-decay, and
integration-by-parts toolkit on `ℝ`, `(0, ∞)`, and `(-1, 1)` used across the 1D Fokker–Planck
formalizations of Auricchio and Toscani, *"Energy distance and evolution problems: a promising tool
for kinetic equations"* (`arXiv:2510.09123`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_09123.densityCDF`, `Papers.arxiv_2510_09123.densityIntervalCDF`,
  `Papers.arxiv_2510_09123.cramerDistDensity1D`: density-based cumulative distribution functions
  and Cramér distance on `ℝ` and subintervals.
* `Papers.arxiv_2510_09123.continuous_of_forall_hasDerivAt`,
  `Papers.arxiv_2510_09123.densityCDF_eq_cdf_withDensity`,
  `Papers.arxiv_2510_09123.integrable_cramerDistDensity1D`,
  `Papers.arxiv_2510_09123.tendsto_mul_cdf_sub_sq_zero`,
  `Papers.arxiv_2510_09123.hasDerivAt_densityCDF_x_of_continuous`: CDF regularity,
  measure-theoretic identification, square integrability, and tail decay.
* `Papers.arxiv_2510_09123.hasDerivAt_setIntegral_sq_of_dominated`,
  `Papers.arxiv_2510_09123.integral_deriv_mul_eq_neg_of_tendsto_zero`,
  `Papers.arxiv_2510_09123.setIntegral_Ioi_deriv_mul_eq_neg`,
  `Papers.arxiv_2510_09123.setIntegral_Ioo_neg_one_one_deriv_mul_eq_neg`,
  `Papers.arxiv_2510_09123.hasDerivAt_densityCDF_of_flux`,
  `Papers.arxiv_2510_09123.hasDerivAt_cramerDistDensity1D_of_flux`: dominated time
  differentiation and integration by parts for Fokker–Planck Cramér dissipation identities.

## Source correspondence

- `Energy-RM.tex`, Section 3 (`\label{sec:FP}`, lines 367–466):
  calculus, integration-by-parts, and CDF evolution infrastructure supporting Eq. `(3.1)`–`(3.13)`.

## Formalization Notes

None in this toolkit module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2510_09123

noncomputable section

/-! ### Helper calculus, CDF bounds, integration by parts, and Grönwall lemmas -/

/-- Density-based cumulative distribution function `x ↦ ∫_{-∞}^x f(y) dy`. -/
def densityCDF (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Iic x, f y

lemma densityCDF_def (f : ℝ → ℝ) (x : ℝ) :
    densityCDF f x = ∫ y in Iic x, f y := rfl

/-- On an interval `(a, b)`, the cumulative integral `x ↦ ∫_{a}^x f(y) dy`. -/
def densityIntervalCDF (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in a..x, f y

lemma densityIntervalCDF_def (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    densityIntervalCDF a f x = ∫ y in a..x, f y := rfl

/-- Density-based Cramér distance on `ℝ`. -/
def cramerDistDensity1D (f g : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, (densityCDF f x - densityCDF g x) ^ 2

lemma cramerDistDensity1D_def (f g : ℝ → ℝ) :
    cramerDistDensity1D f g = ∫ x : ℝ, (densityCDF f x - densityCDF g x) ^ 2 := rfl

lemma continuous_of_forall_hasDerivAt {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ (h x).continuousAt

lemma densityCDF_nonneg {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ densityCDF f x :=
  setIntegral_nonneg measurableSet_Iic fun y _ ↦ hf0 y

lemma densityCDF_le_one {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f)
    (hf1 : ∫ x, f x = 1) (x : ℝ) : densityCDF f x ≤ 1 := by
  rw [densityCDF_def, ← hf1]
  exact setIntegral_le_integral hf (ae_of_all _ hf0)

lemma abs_densityCDF_sub_le_one {f g : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : Integrable f) (hg : Integrable g) (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1)
    (x : ℝ) : |densityCDF f x - densityCDF g x| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [densityCDF_nonneg hf0 x, densityCDF_le_one hg0 hg hg1 x],
    by linarith [densityCDF_nonneg hg0 x, densityCDF_le_one hf0 hf hf1 x]⟩

/-- For a nonnegative integrable density `f` with `∫ f = 1`, `densityCDF f x` agrees with
`cdf (volume.withDensity (ENNReal.ofReal ∘ f)) x`. -/
theorem densityCDF_eq_cdf_withDensity {f : ℝ → ℝ} (hf0 : ∀ᵐ x, 0 ≤ f x) (hf : Integrable f)
    (hf1 : ∫ x, f x = 1) (x : ℝ) :
    densityCDF f x = cdf (volume.withDensity (ENNReal.ofReal ∘ f)) x := by
  have hprob : IsProbabilityMeasure (volume.withDensity (ENNReal.ofReal ∘ f)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal hf hf0, hf1, ENNReal.ofReal_one]
  rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic]
  simp_rw [Function.comp_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_restrict_of_ae hf0),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hf0)), densityCDF_def]

private lemma isProbabilityMeasure_withDensity_of_density {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : Integrable f) (hf1 : ∫ x, f x = 1) :
    IsProbabilityMeasure (volume.withDensity (ENNReal.ofReal ∘ f)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [Function.comp_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0), hf1, ENNReal.ofReal_one]

private lemma hasFiniteMoment_one_withDensity {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf0 : ∀ x, 0 ≤ f x) (hxf : Integrable (fun x ↦ x * f x)) :
    HasFiniteMoment (volume.withDensity (ENNReal.ofReal ∘ f)) 1 := by
  rw [hasFiniteMoment_one_iff_integrable_id]
  have h_id : Integrable (fun x : ℝ ↦ f x • x) volume := by
    simpa [smul_eq_mul, mul_comm] using hxf
  exact (TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas.aemeasurable
    (ae_of_all _ hf0)).mpr h_id

/-- Square integrability of the difference of two density CDFs given finite first moments. -/
lemma integrable_cramerDistDensity1D {f g : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : Integrable f) (hg : Integrable g) (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1)
    (hxf : Integrable (fun x ↦ x * f x)) (hxg : Integrable (fun x ↦ x * g x)) :
    Integrable (fun x ↦ (densityCDF f x - densityCDF g x) ^ 2) := by
  have hp1 := isProbabilityMeasure_withDensity_of_density hf0 hf hf1
  have hp2 := isProbabilityMeasure_withDensity_of_density hg0 hg hg1
  have hm1 := hasFiniteMoment_one_withDensity hf.aestronglyMeasurable hf0 hxf
  have hm2 := hasFiniteMoment_one_withDensity hg.aestronglyMeasurable hg0 hxg
  refine (integrable_cdf_sub_cdf_sq hm1 hm2).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [densityCDF_eq_cdf_withDensity (ae_of_all _ hf0) hf hf1 x,
    densityCDF_eq_cdf_withDensity (ae_of_all _ hg0) hg hg1 x]

/-- Tail decay `x * F(x) → 0` as `x → -∞` when `x * f ∈ L¹`. -/
private lemma tendsto_mul_densityCDF_atBot {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f)
    (hxf : Integrable (fun x ↦ x * f x)) :
    Tendsto (fun x ↦ x * densityCDF f x) atBot (𝓝 0) := by
  have hdom : Tendsto (fun x ↦ ∫ y, (Iic x).indicator (fun z ↦ ‖z * f z‖) y) atBot (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (l := atBot)
        (F := fun x y ↦ (Iic x).indicator (fun z ↦ ‖z * f z‖) y) (f := fun _ ↦ (0 : ℝ))
        (fun y ↦ ‖y * f y‖)
        (Eventually.of_forall fun x ↦ hxf.norm.aestronglyMeasurable.indicator measurableSet_Iic)
        (Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ by
          by_cases hy : y ∈ Iic x
          · simp only [Set.indicator_of_mem hy, norm_norm, le_rfl]
          · simp only [Set.indicator_of_notMem hy, norm_zero, norm_nonneg])
        hxf.norm (ae_of_all _ fun y ↦ by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_lt_atBot y] with x hx
          exact (Set.indicator_of_notMem (not_le.mpr hx) (fun z ↦ ‖z * f z‖)).symm)
  have hle : ∀ᶠ x in atBot, ‖x * densityCDF f x‖ ≤
      ∫ y, (Iic x).indicator (fun z ↦ ‖z * f z‖) y := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    have hnn : 0 ≤ (-x) * densityCDF f x := mul_nonneg (by linarith) (densityCDF_nonneg hf0 x)
    rw [Real.norm_eq_abs, ← abs_neg, neg_mul_eq_neg_mul, abs_of_nonneg hnn, densityCDF_def,
      ← integral_const_mul, integral_indicator measurableSet_Iic]
    refine setIntegral_mono_on (hf.integrableOn.const_mul (-x)) hxf.norm.integrableOn
      measurableSet_Iic fun y (hy : y ≤ x) ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (hy.trans hx.le), abs_of_nonneg (hf0 y)]
    exact mul_le_mul_of_nonneg_right (by linarith) (hf0 y)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle hdom)

/-- Tail decay `x * (1 - F(x)) → 0` as `x → +∞` when `x * f ∈ L¹`. -/
private lemma tendsto_mul_one_sub_densityCDF_atTop {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : Integrable f) (hf1 : ∫ x, f x = 1) (hxf : Integrable (fun x ↦ x * f x)) :
    Tendsto (fun x ↦ x * (1 - densityCDF f x)) atTop (𝓝 0) := by
  have hdom : Tendsto (fun x ↦ ∫ y, (Ioi x).indicator (fun z ↦ ‖z * f z‖) y) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (l := atTop)
        (F := fun x y ↦ (Ioi x).indicator (fun z ↦ ‖z * f z‖) y) (f := fun _ ↦ (0 : ℝ))
        (fun y ↦ ‖y * f y‖)
        (Eventually.of_forall fun x ↦ hxf.norm.aestronglyMeasurable.indicator measurableSet_Ioi)
        (Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ by
          by_cases hy : y ∈ Ioi x
          · simp only [Set.indicator_of_mem hy, norm_norm, le_rfl]
          · simp only [Set.indicator_of_notMem hy, norm_zero, norm_nonneg])
        hxf.norm (ae_of_all _ fun y ↦ by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop y] with x hx
          exact (Set.indicator_of_notMem (not_lt.mpr hx.le) (fun z ↦ ‖z * f z‖)).symm)
  have hle : ∀ᶠ x in atTop, ‖x * (1 - densityCDF f x)‖ ≤
      ∫ y, (Ioi x).indicator (fun z ↦ ‖z * f z‖) y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsurv : 1 - densityCDF f x = ∫ y in Ioi x, f y := by
      have hsp := integral_add_compl (s := Iic x) measurableSet_Iic hf
      rw [compl_Iic, hf1, ← densityCDF_def] at hsp
      linarith
    have hnn : 0 ≤ x * (1 - densityCDF f x) := by
      rw [hsurv]
      exact mul_nonneg hx.le (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ hf0 y)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, hsurv, ← integral_const_mul,
      integral_indicator measurableSet_Ioi]
    refine setIntegral_mono_on (hf.integrableOn.const_mul x) hxf.norm.integrableOn
      measurableSet_Ioi fun y (hy : x < y) ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hx.le.trans hy.le), abs_of_nonneg (hf0 y)]
    exact mul_le_mul_of_nonneg_right hy.le (hf0 y)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle hdom)

/-- Boundary decay `(F - G)² * x → 0` at `±∞` for probability densities with finite first
moment. -/
lemma tendsto_mul_cdf_sub_sq_zero {f g : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : Integrable f) (hg : Integrable g) (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1)
    (hxf : Integrable (fun x ↦ x * f x)) (hxg : Integrable (fun x ↦ x * g x)) :
    Tendsto (fun x ↦ (densityCDF f x - densityCDF g x) ^ 2 * x) atBot (𝓝 0) ∧
    Tendsto (fun x ↦ (densityCDF f x - densityCDF g x) ^ 2 * x) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun x ↦ (-2 : ℝ) * (x * densityCDF f x + x * densityCDF g x))
        atBot (𝓝 0) := by
      simpa using ((tendsto_mul_densityCDF_atBot hf0 hf hxf).add
        (tendsto_mul_densityCDF_atBot hg0 hg hxg)).const_mul (-2 : ℝ)
    have hle : ∀ᶠ x in atBot, ‖(densityCDF f x - densityCDF g x) ^ 2 * x‖ ≤
        (-2 : ℝ) * (x * densityCDF f x + x * densityCDF g x) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_neg hx]
      have hf_sq : densityCDF f x ^ 2 ≤ densityCDF f x := by
        nlinarith [densityCDF_nonneg hf0 x, densityCDF_le_one hf0 hf hf1 x]
      have hg_sq : densityCDF g x ^ 2 ≤ densityCDF g x := by
        nlinarith [densityCDF_nonneg hg0 x, densityCDF_le_one hg0 hg hg1 x]
      nlinarith [sq_nonneg (densityCDF f x + densityCDF g x)]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle hlim)
  · have hlim : Tendsto (fun x ↦
        (2 : ℝ) * (x * (1 - densityCDF f x) + x * (1 - densityCDF g x))) atTop (𝓝 0) := by
      simpa using ((tendsto_mul_one_sub_densityCDF_atTop hf0 hf hf1 hxf).add
        (tendsto_mul_one_sub_densityCDF_atTop hg0 hg hg1 hxg)).const_mul (2 : ℝ)
    have hle : ∀ᶠ x in atTop, ‖(densityCDF f x - densityCDF g x) ^ 2 * x‖ ≤
        (2 : ℝ) * (x * (1 - densityCDF f x) + x * (1 - densityCDF g x)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hx]
      have hf_sq : (1 - densityCDF f x) ^ 2 ≤ 1 - densityCDF f x := by
        nlinarith [densityCDF_nonneg hf0 x, densityCDF_le_one hf0 hf hf1 x]
      have hg_sq : (1 - densityCDF g x) ^ 2 ≤ 1 - densityCDF g x := by
        nlinarith [densityCDF_nonneg hg0 x, densityCDF_le_one hg0 hg hg1 x]
      have hrew : densityCDF f x - densityCDF g x = (1 - densityCDF g x) - (1 - densityCDF f x) :=
        by ring
      have hsq : (densityCDF f x - densityCDF g x) ^ 2 ≤
          2 * ((1 - densityCDF f x) + (1 - densityCDF g x)) := by
        rw [hrew]; nlinarith [sq_nonneg ((1 - densityCDF g x) + (1 - densityCDF f x))]
      nlinarith
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle hlim)

/-- Spatial derivative of `densityCDF f` for a continuous integrable density `f`. -/
lemma hasDerivAt_densityCDF_x_of_continuous {f : ℝ → ℝ} (hc : Continuous f) (hf : Integrable f)
    (x : ℝ) : HasDerivAt (densityCDF f) (f x) x := by
  have h1 : HasDerivAt (fun z ↦ ∫ y in (0 : ℝ)..z, f y) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right hf.intervalIntegrable
      (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt
  have hrew : densityCDF f = fun z ↦ (∫ y in Iic (0 : ℝ), f y) + ∫ y in (0 : ℝ)..z, f y := by
    ext z
    rw [densityCDF_def]
    have hlim := intervalIntegral_tendsto_integral_Iic z hf.integrableOn tendsto_id
    change Tendsto (fun a : ℝ ↦ ∫ y in a..z, f y) atBot (𝓝 (∫ y in Iic z, f y)) at hlim
    have hlim0 : Tendsto (fun a : ℝ ↦ (∫ y in a..0, f y) + ∫ y in (0 : ℝ)..z, f y)
        atBot (𝓝 ((∫ y in Iic (0 : ℝ), f y) + ∫ y in (0 : ℝ)..z, f y)) :=
      (intervalIntegral_tendsto_integral_Iic 0 hf.integrableOn tendsto_id).add tendsto_const_nhds
    have heq : (fun a : ℝ ↦ ∫ y in a..z, f y) =
        fun a ↦ (∫ y in a..0, f y) + ∫ y in (0 : ℝ)..z, f y := funext fun a ↦
      (intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable
        hf.intervalIntegrable).symm
    rw [heq] at hlim
    exact tendsto_nhds_unique hlim hlim0
  rw [hrew]
  exact ((hasDerivAt_const x (∫ y in Iic (0 : ℝ), f y)).fun_add h1).congr_deriv (zero_add _)

/-- A continuous function on `ℝ` tending to `0` at `±∞` is globally bounded. -/
lemma bounded_of_continuous_tendsto_zero {f : ℝ → ℝ} (hc : Continuous f)
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto f atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨A, hA⟩ := eventually_atBot.mp (hbot (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨B, hB⟩ := eventually_atTop.mp (htop (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := min A B) (b := max A B)).bddAbove_image
    hc.abs.continuousOn
  refine ⟨max 1 M₀, le_max_of_le_left zero_le_one, fun x ↦ ?_⟩
  rcases le_or_gt x (min A B) with hx | hx
  · have := hA x (hx.trans (min_le_left A B))
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
    exact this.le.trans (le_max_left 1 M₀)
  · rcases le_or_gt (max A B) x with hx2 | hx2
    · have := hB x ((le_max_right A B).trans hx2)
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
      exact this.le.trans (le_max_left 1 M₀)
    · exact (hM₀ ⟨x, ⟨hx.le, hx2.le⟩, rfl⟩).trans (le_max_right 1 M₀)

lemma tendsto_zero_of_integrable_deriv {f fx : ℝ → ℝ} (hc : Continuous fx)
    (hf : Integrable f) (hfx : Integrable fx) (hd : ∀ x, HasDerivAt f (fx x) x) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  have hbot : Tendsto f atBot (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := f 0)).sub
      (intervalIntegral_tendsto_integral_Iic (0 : ℝ) hfx.integrableOn tendsto_id)
    have heq : (fun a : ℝ ↦ f 0 - ∫ y in a..(0 : ℝ), fx y) = f := by
      ext a
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
        (hc.intervalIntegrable a 0)]
      ring
    change Tendsto (fun a : ℝ ↦ f 0 - ∫ y in a..(0 : ℝ), fx y) atBot
      (𝓝 (f 0 - ∫ y in Iic (0 : ℝ), fx y)) at hlim
    rw [heq] at hlim
    have hL : f 0 - ∫ y in Iic (0 : ℝ), fx y = 0 := by
      by_contra hne
      have hpos : 0 < |f 0 - ∫ y in Iic (0 : ℝ), fx y| / 2 := by positivity
      have hev : ∀ᶠ a in atBot, |f 0 - ∫ y in Iic (0 : ℝ), fx y| / 2 ≤ |f a| := by
        filter_upwards [hlim (Metric.ball_mem_nhds _ hpos)] with a ha
        rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at ha
        linarith [abs_sub_abs_le_abs_sub (f 0 - ∫ y in Iic (0 : ℝ), fx y) (f a),
          abs_sub_comm (f 0 - ∫ y in Iic (0 : ℝ), fx y) (f a)]
      obtain ⟨A, hA⟩ := eventually_atBot.mp hev
      have hconst : IntegrableOn (fun _ : ℝ ↦ |f 0 - ∫ y in Iic (0 : ℝ), fx y| / 2) (Iic A) :=
        hf.integrableOn.norm.mono' aestronglyMeasurable_const
          (ae_restrict_of_forall_mem measurableSet_Iic fun a ha ↦ by
            rw [Real.norm_of_nonneg (by positivity)]; exact hA a ha)
      rw [integrableOn_const_iff] at hconst
      simp [hpos.ne'] at hconst
    rwa [hL] at hlim
  have htop : Tendsto f atTop (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := f 0)).add
      (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hfx.integrableOn tendsto_id)
    have heq : (fun b : ℝ ↦ f 0 + ∫ y in (0 : ℝ)..b, fx y) = f := by
      ext b
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
        (hc.intervalIntegrable 0 b)]
      ring
    change Tendsto (fun b : ℝ ↦ f 0 + ∫ y in (0 : ℝ)..b, fx y) atTop
      (𝓝 (f 0 + ∫ y in Ioi (0 : ℝ), fx y)) at hlim
    rw [heq] at hlim
    have hL : f 0 + ∫ y in Ioi (0 : ℝ), fx y = 0 := by
      by_contra hne
      have hpos : 0 < |f 0 + ∫ y in Ioi (0 : ℝ), fx y| / 2 := by positivity
      have hev : ∀ᶠ b in atTop, |f 0 + ∫ y in Ioi (0 : ℝ), fx y| / 2 ≤ |f b| := by
        filter_upwards [hlim (Metric.ball_mem_nhds _ hpos)] with b hb
        rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hb
        linarith [abs_sub_abs_le_abs_sub (f 0 + ∫ y in Ioi (0 : ℝ), fx y) (f b),
          abs_sub_comm (f 0 + ∫ y in Ioi (0 : ℝ), fx y) (f b)]
      obtain ⟨B, hB⟩ := eventually_atTop.mp hev
      have hconst : IntegrableOn (fun _ : ℝ ↦ |f 0 + ∫ y in Ioi (0 : ℝ), fx y| / 2) (Ici B) :=
        hf.integrableOn.norm.mono' aestronglyMeasurable_const
          (ae_restrict_of_forall_mem measurableSet_Ici fun b hb ↦ by
            rw [Real.norm_of_nonneg (by positivity)]; exact hB b hb)
      rw [integrableOn_const_iff] at hconst
      simp [hpos.ne'] at hconst
    rwa [hL] at hlim
  exact ⟨hbot, htop⟩

/-- Differentiating `t ↦ ∫_{Iic x} h(y, t) dy` with respect to `t` under a dominating bound. -/
private lemma hasDerivAt_integral_Iic_of_dominated {h h' : ℝ → ℝ → ℝ} {t₀ ε : ℝ} (hε : 0 < ε)
    {bound : ℝ → ℝ} (hb : Integrable bound)
    (hm : ∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (h t) volume)
    (hi : Integrable (h t₀)) (hm' : AEStronglyMeasurable (h' t₀) volume)
    (hbound : ∀ᵐ y, ∀ t ∈ Metric.ball t₀ ε, ‖h' t y‖ ≤ bound y)
    (hderiv : ∀ᵐ y, ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s ↦ h s y) (h' t y) t) (x : ℝ) :
    HasDerivAt (fun t ↦ ∫ y in Iic x, h t y) (∫ y in Iic x, h' t₀ y) t₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Iic x))
    (F := h) (F' := h') (Metric.ball_mem_nhds t₀ hε)
    (Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hε) fun t ht ↦ (hm t ht).restrict)
    hi.integrableOn hm'.restrict (ae_restrict_of_ae hbound) hb.integrableOn
    (ae_restrict_of_ae hderiv)).2

/-- Differentiating `t ↦ ∫ x in s, (u t x) ^ 2` with respect to `t` under a dominating bound. -/
lemma hasDerivAt_setIntegral_sq_of_dominated {s : Set ℝ} (_hs : MeasurableSet s)
    {u u' : ℝ → ℝ → ℝ} {t₀ ε : ℝ} (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound s)
    (hm : ∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (u t) (volume.restrict s))
    (hi : IntegrableOn (fun x ↦ (u t₀ x) ^ 2) s)
    (hm' : AEStronglyMeasurable (fun x ↦ 2 * u t₀ x * u' t₀ x) (volume.restrict s))
    (hbound : ∀ᵐ x ∂volume.restrict s, ∀ t ∈ Metric.ball t₀ ε,
      ‖2 * u t x * u' t x‖ ≤ bound x)
    (hderiv : ∀ᵐ x ∂volume.restrict s, ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun r ↦ u r x) (u' t x) t) :
    HasDerivAt (fun t ↦ ∫ x in s, (u t x) ^ 2)
      (2 * ∫ x in s, u t₀ x * u' t₀ x) t₀ := by
  have h1 : HasDerivAt (fun t ↦ ∫ x in s, (u t x) ^ 2)
      (∫ x in s, 2 * u t₀ x * u' t₀ x) t₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict s)
      (F := fun t x ↦ (u t x) ^ 2) (F' := fun t x ↦ 2 * u t x * u' t x)
      (Metric.ball_mem_nhds t₀ hε)
      (Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hε) fun t ht ↦ (hm t ht).pow 2)
      hi hm' hbound hb ?_).2
    filter_upwards [hderiv] with x hx t ht
    exact ((hx t ht).fun_pow 2).congr_deriv (by ring)
  simpa only [mul_assoc, integral_const_mul] using h1

/-- Integration by parts on `ℝ`: if `φ, ψ : ℝ → ℝ` are `C¹` with `φ ψ → 0` at `±∞`, and
`φ' ψ, φ ψ'` are integrable, then `∫ φ' ψ = -∫ φ ψ'`. -/
lemma integral_deriv_mul_eq_neg_of_tendsto_zero {φ φ' ψ ψ' : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hcφ' : Continuous φ') (hcψ' : Continuous ψ')
    (h1 : Integrable (fun x ↦ φ' x * ψ x)) (h2 : Integrable (fun x ↦ φ x * ψ' x))
    (hbot : Tendsto (fun x ↦ φ x * ψ x) atBot (𝓝 0))
    (htop : Tendsto (fun x ↦ φ x * ψ x) atTop (𝓝 0)) :
    ∫ x, φ' x * ψ x = -∫ x, φ x * ψ' x := by
  have hadd : Integrable (fun x ↦ φ' x * ψ x + φ x * ψ' x) := h1.add h2
  have h0 : ∫ x, (φ' x * ψ x + φ x * ψ' x) = 0 := by
    have hev := intervalIntegral_tendsto_integral hadd
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    change Tendsto (fun n : ℕ ↦ ∫ x in (-n : ℝ)..n, (φ' x * ψ x + φ x * ψ' x))
      atTop (𝓝 (∫ x, (φ' x * ψ x + φ x * ψ' x))) at hev
    have hsub : (fun n : ℕ ↦ ∫ x in (-n : ℝ)..n, (φ' x * ψ x + φ x * ψ' x)) =
        fun n : ℕ ↦ φ n * ψ n - φ (-n : ℝ) * ψ (-n : ℝ) := by
      ext n
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ φ x * ψ x)
        (fun x _ ↦ (hφ x).fun_mul (hψ x)) ?_
      exact ((hcφ'.mul (continuous_of_forall_hasDerivAt hψ)).add
        ((continuous_of_forall_hasDerivAt hφ).mul hcψ')).intervalIntegrable (-n : ℝ) n
    rw [hsub] at hev
    have hlim : Tendsto (fun n : ℕ ↦ φ n * ψ n - φ (-n : ℝ) * ψ (-n : ℝ)) atTop (𝓝 0) := by
      simpa using (htop.comp tendsto_natCast_atTop_atTop).sub
        (hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    exact tendsto_nhds_unique hev hlim
  rw [integral_add h1 h2] at h0
  linarith

lemma tendsto_setIntegral_Ioc_sub_zero_of_integrableOn {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun a : ℝ ↦ ∫ x in Ioc (0 : ℝ) a, g x) (𝓝[>] 0) (𝓝 0) := by
  have hrew : (fun a : ℝ ↦ ∫ x in Ioc (0 : ℝ) a, g x) =ᶠ[𝓝[>] 0]
      fun a ↦ ∫ x in Ioi (0 : ℝ), (Ioc (0 : ℝ) a).indicator g x := by
    filter_upwards [self_mem_nhdsWithin] with a _
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
  refine Tendsto.congr' hrew.symm ?_
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (F := fun a x ↦ (Ioc (0 : ℝ) a).indicator g x) (f := fun _ ↦ (0 : ℝ)) (fun x ↦ ‖g x‖)
      (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun a ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Ioc (0 : ℝ) a
        · simp only [Set.indicator_of_mem hx, le_rfl]
        · simp only [Set.indicator_of_notMem hx, norm_zero, norm_nonneg])
      hg.norm (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hx] with a ha
        simp only [Set.indicator_of_notMem (fun h : x ∈ Ioc 0 a ↦ ha.2.not_ge h.2)])

private lemma tendsto_setIntegral_Ioi_atTop_of_integrableOn {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun b : ℝ ↦ ∫ x in Ioi b, g x) atTop (𝓝 0) := by
  have hrew : (fun b : ℝ ↦ ∫ x in Ioi b, g x) =ᶠ[atTop]
      fun b ↦ ∫ x in Ioi (0 : ℝ), (Ioi b).indicator g x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi hb.le)]
  refine Tendsto.congr' hrew.symm ?_
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (F := fun b x ↦ (Ioi b).indicator g x) (f := fun _ ↦ (0 : ℝ)) (fun x ↦ ‖g x‖)
      (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun b ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Ioi b
        · simp only [Set.indicator_of_mem hx, le_rfl]
        · simp only [Set.indicator_of_notMem hx, norm_zero, norm_nonneg])
      hg.norm (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop x] with b hb
        exact (Set.indicator_of_notMem (not_lt.mpr hb) g).symm)

/-- Integration by parts on `(0, ∞)`: if `φ, ψ` are `C¹` on `(0, ∞)` with `φ ψ → 0` at `0⁺` and
`+∞`, and `φ' ψ, φ ψ'` are integrable on `(0, ∞)`, then `∫_{Ioi 0} φ' ψ = -∫_{Ioi 0} φ ψ'`. -/
lemma setIntegral_Ioi_deriv_mul_eq_neg {φ φ' ψ ψ' : ℝ → ℝ}
    (hφ : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt φ (φ' x) x)
    (hψ : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt ψ (ψ' x) x)
    (hcφ' : ContinuousOn φ' (Ioi 0)) (hcψ' : ContinuousOn ψ' (Ioi 0))
    (hcφ : ContinuousOn φ (Ioi 0)) (hcψ : ContinuousOn ψ (Ioi 0))
    (h1 : IntegrableOn (fun x ↦ φ' x * ψ x) (Ioi 0))
    (h2 : IntegrableOn (fun x ↦ φ x * ψ' x) (Ioi 0))
    (h0 : Tendsto (fun x ↦ φ x * ψ x) (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (fun x ↦ φ x * ψ x) atTop (𝓝 0)) :
    ∫ x in Ioi (0 : ℝ), φ' x * ψ x = -∫ x in Ioi (0 : ℝ), φ x * ψ' x := by
  have hadd : IntegrableOn (fun x ↦ φ' x * ψ x + φ x * ψ' x) (Ioi 0) := h1.add h2
  have hc_prod : ContinuousOn (fun x ↦ φ' x * ψ x + φ x * ψ' x) (Ioi 0) :=
    (hcφ'.mul hcψ).add (hcφ.mul hcψ')
  have hsplit (a b : ℝ) (ha : 0 < a) (hb : a ≤ b) :
      ∫ x in Ioi (0 : ℝ), (φ' x * ψ x + φ x * ψ' x) =
        (∫ x in Ioc (0 : ℝ) a, (φ' x * ψ x + φ x * ψ' x)) + (φ b * ψ b - φ a * ψ a) +
          (∫ x in Ioi b, (φ' x * ψ x + φ x * ψ' x)) := by
    have hIoc_a : Ioc (0 : ℝ) a ∪ Ioi a = Ioi 0 := by
      ext x; simp only [mem_union, mem_Ioc, mem_Ioi]
      exact ⟨fun h ↦ h.elim And.left ha.trans,
        fun h ↦ le_or_gt x a |>.imp (fun h' ↦ ⟨h, h'⟩) id⟩
    have hIoc_b : Ioc a b ∪ Ioi b = Ioi a := by
      ext x; simp only [mem_union, mem_Ioc, mem_Ioi]
      exact ⟨fun h ↦ h.elim And.left (fun h' ↦ lt_of_le_of_lt hb h'),
        fun h ↦ le_or_gt x b |>.imp (fun h' ↦ ⟨h, h'⟩) id⟩
    have hd1 : Disjoint (Ioc (0 : ℝ) a) (Ioi a) := by
      rw [disjoint_left]; intro x hx1 hx2; exact hx2.not_ge hx1.2
    have hd2 : Disjoint (Ioc a b) (Ioi b) := by
      rw [disjoint_left]; intro x hx1 hx2; exact hx2.not_ge hx1.2
    have hi_a := hadd.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) a ⊆ Ioi 0)
    have hi_Ia := hadd.mono_set (Ioi_subset_Ioi ha.le)
    have hi_ab := hi_Ia.mono_set (Ioc_subset_Ioi_self : Ioc a b ⊆ Ioi a)
    have hi_Ib := hi_Ia.mono_set (Ioi_subset_Ioi hb)
    have hftc : ∫ x in Ioc a b, (φ' x * ψ x + φ x * ψ' x) = φ b * ψ b - φ a * ψ a := by
      rw [← intervalIntegral.integral_of_le hb]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ φ x * ψ x) ?_ ?_
      · intro x hx
        have hx0 : x ∈ Ioi (0 : ℝ) := ha.trans_le (Set.uIcc_of_le hb ▸ hx).1
        exact (hφ x hx0).fun_mul (hψ x hx0)
      · exact (hc_prod.mono (show Icc a b ⊆ Ioi 0 from
          fun x hx ↦ ha.trans_le hx.1)).intervalIntegrable_of_Icc hb
    rw [← hIoc_a, setIntegral_union hd1 measurableSet_Ioi hi_a hi_Ia,
      ← hIoc_b, setIntegral_union hd2 measurableSet_Ioi hi_ab hi_Ib, hftc]
    ring
  have ha_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ by simp only [mem_Ioi]; positivity⟩
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hb_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hconst_lim : Tendsto (fun _ : ℕ ↦ ∫ x in Ioi (0 : ℝ), (φ' x * ψ x + φ x * ψ' x))
      atTop (𝓝 0) := by
    have heq : (fun _ : ℕ ↦ ∫ x in Ioi (0 : ℝ), (φ' x * ψ x + φ x * ψ' x)) =
        fun n : ℕ ↦ (∫ x in Ioc (0 : ℝ) (1 / ((n : ℝ) + 2)), (φ' x * ψ x + φ x * ψ' x)) +
          (φ ((n : ℝ) + 2) * ψ ((n : ℝ) + 2) -
            φ (1 / ((n : ℝ) + 2)) * ψ (1 / ((n : ℝ) + 2))) +
          (∫ x in Ioi ((n : ℝ) + 2), (φ' x * ψ x + φ x * ψ' x)) := by
      ext n
      refine hsplit (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) (by positivity) ?_
      have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    rw [heq]
    have hprod_lim : Tendsto (fun n : ℕ ↦ φ ((n : ℝ) + 2) * ψ ((n : ℝ) + 2) -
        φ (1 / ((n : ℝ) + 2)) * ψ (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using (htop.comp hb_lim).sub (h0.comp ha_lim)
    simpa using ((tendsto_setIntegral_Ioc_sub_zero_of_integrableOn hadd).comp ha_lim |>.add
      hprod_lim).add ((tendsto_setIntegral_Ioi_atTop_of_integrableOn hadd).comp hb_lim)
  have hzero := tendsto_nhds_unique tendsto_const_nhds hconst_lim
  rw [integral_add h1 h2] at hzero
  linarith

/-- Integration by parts on `(-1, 1)`: if `φ, ψ` are `C¹` on `(-1, 1)` with `φ ψ → 0` at `(-1)⁺`
and `1⁻`, and `φ' ψ, φ ψ'` are integrable on `(-1, 1)`, then
`∫_{Ioo (-1) 1} φ' ψ = -∫_{Ioo (-1) 1} φ ψ'`. -/
lemma setIntegral_Ioo_neg_one_one_deriv_mul_eq_neg {φ φ' ψ ψ' : ℝ → ℝ}
    (hφ : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hψ : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt ψ (ψ' x) x)
    (hcφ' : ContinuousOn φ' (Ioo (-1) 1)) (hcψ' : ContinuousOn ψ' (Ioo (-1) 1))
    (hcφ : ContinuousOn φ (Ioo (-1) 1)) (hcψ : ContinuousOn ψ (Ioo (-1) 1))
    (h1 : IntegrableOn (fun x ↦ φ' x * ψ x) (Ioo (-1) 1))
    (h2 : IntegrableOn (fun x ↦ φ x * ψ' x) (Ioo (-1) 1))
    (hleft : Tendsto (fun x ↦ φ x * ψ x) (𝓝[>] (-1)) (𝓝 0))
    (hright : Tendsto (fun x ↦ φ x * ψ x) (𝓝[<] 1) (𝓝 0)) :
    ∫ x in Ioo (-1 : ℝ) 1, φ' x * ψ x = -∫ x in Ioo (-1 : ℝ) 1, φ x * ψ' x := by
  have hadd : IntegrableOn (fun x ↦ φ' x * ψ x + φ x * ψ' x) (Ioo (-1) 1) := h1.add h2
  have hc_prod : ContinuousOn (fun x ↦ φ' x * ψ x + φ x * ψ' x) (Ioo (-1) 1) :=
    (hcφ'.mul hcψ).add (hcφ.mul hcψ')
  have ha_tend : Tendsto (fun n : ℕ ↦ (-1 : ℝ) + 1 / ((n : ℝ) + 3)) atTop (𝓝[>] (-1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ by
      simp only [mem_Ioi]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]⟩
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hb_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 3)) atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ by
      simp only [mem_Iio]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]⟩
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hle_n (n : ℕ) : (-1 : ℝ) + 1 / ((n : ℝ) + 3) ≤ 1 - 1 / ((n : ℝ) + 3) := by
    have : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hsub_n (n : ℕ) : Ioc (-1 + 1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ⊆ Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1, show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity],
      by linarith [hx.2, show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]⟩
  have hlim_int : Tendsto (fun n : ℕ ↦
      ∫ x in (-1 + 1 / ((n : ℝ) + 3))..(1 - 1 / ((n : ℝ) + 3)),
        (φ' x * ψ x + φ x * ψ' x)) atTop
      (𝓝 (∫ x in Ioo (-1 : ℝ) 1, (φ' x * ψ x + φ x * ψ' x))) := by
    have hrew : (fun n : ℕ ↦ ∫ x in (-1 + 1 / ((n : ℝ) + 3))..(1 - 1 / ((n : ℝ) + 3)),
        (φ' x * ψ x + φ x * ψ' x)) = fun n : ℕ ↦
        ∫ x in Ioo (-1 : ℝ) 1, (Ioc (-1 + 1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))).indicator
          (fun y ↦ φ' y * ψ y + φ y * ψ' y) x := by
      ext n
      rw [intervalIntegral.integral_of_le (hle_n n), setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right (hsub_n n)]
    rw [hrew]
    refine tendsto_integral_of_dominated_convergence (bound := fun x ↦ ‖φ' x * ψ x + φ x * ψ' x‖)
      (fun n ↦ hadd.aestronglyMeasurable.indicator measurableSet_Ioc) hadd.norm
      (fun n ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Ioc (-1 + 1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))
        · simp only [Set.indicator_of_mem hx, le_rfl]
        · simp only [Set.indicator_of_notMem hx, norm_zero, norm_nonneg]) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha_tend.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hx.1)),
      hb_tend.eventually (nhdsWithin_le_nhds (Ioi_mem_nhds hx.2))] with n hn1 hn2
    have hx_mem : x ∈ Ioc (-1 + 1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := ⟨hn1, hn2.le⟩
    exact (Set.indicator_of_mem hx_mem (fun y ↦ φ' y * ψ y + φ y * ψ' y)).symm
  have hlim_ftc : Tendsto (fun n : ℕ ↦
      ∫ x in (-1 + 1 / ((n : ℝ) + 3))..(1 - 1 / ((n : ℝ) + 3)),
        (φ' x * ψ x + φ x * ψ' x)) atTop (𝓝 0) := by
    have hftc : (fun n : ℕ ↦
        ∫ x in (-1 + 1 / ((n : ℝ) + 3))..(1 - 1 / ((n : ℝ) + 3)),
          (φ' x * ψ x + φ x * ψ' x)) = fun n : ℕ ↦
        φ (1 - 1 / ((n : ℝ) + 3)) * ψ (1 - 1 / ((n : ℝ) + 3)) -
          φ (-1 + 1 / ((n : ℝ) + 3)) * ψ (-1 + 1 / ((n : ℝ) + 3)) := by
      ext n
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ φ x * ψ x)
        (fun x hx ↦ ?_) ?_
      · rw [Set.uIcc_of_le (hle_n n)] at hx
        have hpos : 0 < 1 / ((n : ℝ) + 3) := by positivity
        exact (hφ x ⟨by linarith [hx.1], by linarith [hx.2]⟩).fun_mul
          (hψ x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      · refine (hc_prod.mono fun x hx ↦ ?_).intervalIntegrable_of_Icc (hle_n n)
        have hpos : 0 < 1 / ((n : ℝ) + 3) := by positivity
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hftc]
    simpa using (hright.comp hb_tend).sub (hleft.comp ha_tend)
  have hzero := tendsto_nhds_unique hlim_int hlim_ftc
  rw [integral_add h1 h2] at hzero
  linarith

lemma hasDerivAt_densityCDF_of_flux {f ft flux : ℝ → ℝ → ℝ} {t : ℝ}
    (hi : Integrable (f t)) (hift : Integrable (ft t)) (hc_ft : Continuous (ft t))
    (hJ_der : ∀ y, HasDerivAt (flux t) (ft t y) y) (hJ_bot : Tendsto (flux t) atBot (𝓝 0))
    (hdom : ∃ ε > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
      (∀ s ∈ Metric.ball t ε, AEStronglyMeasurable (f s) volume) ∧
      (∀ s ∈ Metric.ball t ε, AEStronglyMeasurable (ft s) volume) ∧
      (∀ᵐ x, ∀ s ∈ Metric.ball t ε, ‖ft s x‖ ≤ bound x) ∧
      (∀ᵐ x, ∀ s ∈ Metric.ball t ε, HasDerivAt (fun r ↦ f r x) (ft s x) s)) (x : ℝ) :
    HasDerivAt (fun s ↦ densityCDF (f s) x) (flux t x) t := by
  obtain ⟨ε, hε, bound, hb, hm, _, hbd, hder⟩ := hdom
  have hd := hasDerivAt_integral_Iic_of_dominated hε hb hm hi hift.aestronglyMeasurable hbd hder x
  have hflux : ∫ y in Iic x, ft t y = flux t x := by
    have hlim := intervalIntegral_tendsto_integral_Iic x hift.integrableOn tendsto_id
    change Tendsto (fun a : ℝ ↦ ∫ y in a..x, ft t y) atBot (𝓝 (∫ y in Iic x, ft t y)) at hlim
    have hrw : (fun a : ℝ ↦ ∫ y in a..x, ft t y) = fun a ↦ flux t x - flux t a := by
      ext a; exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hJ_der y)
        (hc_ft.intervalIntegrable a x)
    rw [hrw] at hlim
    exact tendsto_nhds_unique hlim (by simpa using (tendsto_const_nhds (x := flux t x)).sub hJ_bot)
  rwa [hflux] at hd

lemma hasDerivAt_cramerDistDensity1D_of_flux {f₁ f₂ flux₁ flux₂ : ℝ → ℝ → ℝ}
    {tNeg₁ tNeg₂ t : ℝ} (ht1_pos : 0 < tNeg₁) (ht2_pos : 0 < tNeg₂) (ht : 0 ≤ t)
    (hnn1 : ∀ s, -tNeg₁ < s → ∀ x, 0 ≤ f₁ s x) (hnn2 : ∀ s, -tNeg₂ < s → ∀ x, 0 ≤ f₂ s x)
    (hi1 : ∀ s, -tNeg₁ < s → Integrable (f₁ s)) (hi2 : ∀ s, -tNeg₂ < s → Integrable (f₂ s))
    (hm1 : ∀ s, -tNeg₁ < s → ∫ x, f₁ s x = 1) (hm2 : ∀ s, -tNeg₂ < s → ∫ x, f₂ s x = 1)
    (hc1 : ∀ s, -tNeg₁ < s → Continuous (f₁ s)) (hc2 : ∀ s, -tNeg₂ < s → Continuous (f₂ s))
    (hxf1 : Integrable (fun x ↦ x * f₁ t x)) (hxf2 : Integrable (fun x ↦ x * f₂ t x))
    (hc_flux1 : Continuous (flux₁ t)) (hc_flux2 : Continuous (flux₂ t))
    (hder1 : ∀ s, -tNeg₁ < s → ∀ x, HasDerivAt (fun r ↦ densityCDF (f₁ r) x) (flux₁ s x) s)
    (hder2 : ∀ s, -tNeg₂ < s → ∀ x, HasDerivAt (fun r ↦ densityCDF (f₂ r) x) (flux₂ s x) s)
    (hdom1 : ∃ ε > 0, ∃ b : ℝ → ℝ, Integrable b ∧ ∀ᵐ x, ∀ s ∈ Metric.ball t ε, ‖flux₁ s x‖ ≤ b x)
    (hdom2 : ∃ ε > 0, ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ᵐ x, ∀ s ∈ Metric.ball t ε, ‖flux₂ s x‖ ≤ b x) :
    HasDerivAt (fun s ↦ cramerDistDensity1D (f₁ s) (f₂ s))
      (2 * ∫ x, (densityCDF (f₁ t) x - densityCDF (f₂ t) x) * (flux₁ t x - flux₂ t x)) t := by
  have ht1 : -tNeg₁ < t := by linarith
  have ht2 : -tNeg₂ < t := by linarith
  have h_cramer := integrable_cramerDistDensity1D (hnn1 t ht1) (hnn2 t ht2)
    (hi1 t ht1) (hi2 t ht2) (hm1 t ht1) (hm2 t ht2) hxf1 hxf2
  obtain ⟨ε₁, hε₁, b₁, hb₁, hbd₁⟩ := hdom1
  obtain ⟨ε₂, hε₂, b₂, hb₂, hbd₂⟩ := hdom2
  set ε := min ε₁ (min ε₂ (min tNeg₁ tNeg₂ / 2))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (half_pos (lt_min ht1_pos ht2_pos)))
  have hs_gt1 : ∀ s ∈ Metric.ball t ε, -tNeg₁ < s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hle : ε ≤ tNeg₁ / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (by gcongr; exact min_le_left _ _))
    linarith
  have hs_gt2 : ∀ s ∈ Metric.ball t ε, -tNeg₂ < s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hle : ε ≤ tNeg₂ / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (by gcongr; exact min_le_right _ _))
    linarith
  have hm : ∀ s ∈ Metric.ball t ε, AEStronglyMeasurable
      (fun x ↦ densityCDF (f₁ s) x - densityCDF (f₂ s) x) volume := fun s hs ↦
    ((continuous_of_forall_hasDerivAt (hasDerivAt_densityCDF_x_of_continuous (hc1 s (hs_gt1 s hs))
      (hi1 s (hs_gt1 s hs)))).sub (continuous_of_forall_hasDerivAt
        (hasDerivAt_densityCDF_x_of_continuous (hc2 s (hs_gt2 s hs))
          (hi2 s (hs_gt2 s hs))))).aestronglyMeasurable
  have hcdf1 := continuous_of_forall_hasDerivAt (hasDerivAt_densityCDF_x_of_continuous (hc1 t ht1)
    (hi1 t ht1))
  have hcdf2 := continuous_of_forall_hasDerivAt (hasDerivAt_densityCDF_x_of_continuous (hc2 t ht2)
    (hi2 t ht2))
  have hm' : AEStronglyMeasurable (fun x ↦
      2 * (densityCDF (f₁ t) x - densityCDF (f₂ t) x) * (flux₁ t x - flux₂ t x)) volume :=
    ((hcdf1.sub hcdf2).const_mul 2 |>.mul (hc_flux1.sub hc_flux2)).aestronglyMeasurable
  have hbd : ∀ᵐ x, ∀ s ∈ Metric.ball t ε,
      ‖2 * (densityCDF (f₁ s) x - densityCDF (f₂ s) x) * (flux₁ s x - flux₂ s x)‖ ≤
        2 * (b₁ x + b₂ x) := by
    filter_upwards [hbd₁, hbd₂] with x hx1 hx2 s hs
    have hs1 : s ∈ Metric.ball t ε₁ := Metric.ball_subset_ball (min_le_left _ _) hs
    have hs2 : s ∈ Metric.ball t ε₂ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hs
    have hdiff := abs_densityCDF_sub_le_one (hnn1 s (hs_gt1 s hs)) (hnn2 s (hs_gt2 s hs))
      (hi1 s (hs_gt1 s hs)) (hi2 s (hs_gt2 s hs)) (hm1 s (hs_gt1 s hs)) (hm2 s (hs_gt2 s hs)) x
    have hflux : ‖flux₁ s x - flux₂ s x‖ ≤ b₁ x + b₂ x :=
      (norm_sub_le _ _).trans (add_le_add (hx1 s hs1) (hx2 s hs2))
    rw [norm_mul, norm_mul, Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs]
    calc 2 * |densityCDF (f₁ s) x - densityCDF (f₂ s) x| * ‖flux₁ s x - flux₂ s x‖
        ≤ 2 * 1 * (b₁ x + b₂ x) := by gcongr
      _ = 2 * (b₁ x + b₂ x) := by ring
  have hder : ∀ᵐ x, ∀ s ∈ Metric.ball t ε,
      HasDerivAt (fun r ↦ densityCDF (f₁ r) x - densityCDF (f₂ r) x) (flux₁ s x - flux₂ s x) s :=
    ae_of_all _ fun x s hs ↦ (hder1 s (hs_gt1 s hs) x).sub (hder2 s (hs_gt2 s hs) x)
  simpa [cramerDistDensity1D, setIntegral_univ] using
    hasDerivAt_setIntegral_sq_of_dominated (s := Set.univ) MeasurableSet.univ hε
      (hb₁.add hb₂ |>.const_mul 2).integrableOn (fun s hs ↦ (hm s hs).restrict)
      h_cramer.integrableOn hm'.restrict (ae_restrict_of_ae hbd) (ae_restrict_of_ae hder)

lemma integrable_cdf_sub_mul_sub {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hnn1 : ∀ x, 0 ≤ f₁ x)
    (hnn2 : ∀ x, 0 ≤ f₂ x) (hi1 : Integrable f₁) (hi2 : Integrable f₂)
    (hm1 : ∫ x, f₁ x = 1) (hm2 : ∫ x, f₂ x = 1) (hc1 : Continuous f₁) (hc2 : Continuous f₂)
    (hcg1 : Continuous g₁) (hcg2 : Continuous g₂) (hig1 : Integrable g₁) (hig2 : Integrable g₂) :
    Integrable (fun x ↦ (densityCDF f₁ x - densityCDF f₂ x) * (g₁ x - g₂ x)) := by
  have hcdf1 := continuous_of_forall_hasDerivAt (hasDerivAt_densityCDF_x_of_continuous hc1 hi1)
  have hcdf2 := continuous_of_forall_hasDerivAt (hasDerivAt_densityCDF_x_of_continuous hc2 hi2)
  refine (hig1.norm.add hig2.norm).mono'
    ((hcdf1.sub hcdf2).mul (hcg1.sub hcg2)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hdiff := abs_densityCDF_sub_le_one hnn1 hnn2 hi1 hi2 hm1 hm2 x
  rw [Real.norm_eq_abs, abs_mul]
  calc |densityCDF f₁ x - densityCDF f₂ x| * |g₁ x - g₂ x|
      ≤ 1 * (‖g₁ x‖ + ‖g₂ x‖) := by
        gcongr; simpa [Real.norm_eq_abs] using abs_sub (g₁ x) (g₂ x)
    _ = ‖g₁ x‖ + ‖g₂ x‖ := one_mul _

lemma tendsto_mul_cdf_sub_zero_of_tendsto {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hnn1 : ∀ x, 0 ≤ f₁ x)
    (hnn2 : ∀ x, 0 ≤ f₂ x) (hi1 : Integrable f₁) (hi2 : Integrable f₂)
    (hm1 : ∫ x, f₁ x = 1) (hm2 : ∫ x, f₂ x = 1) {F : Filter ℝ}
    (h1 : Tendsto g₁ F (𝓝 0)) (h2 : Tendsto g₂ F (𝓝 0)) :
    Tendsto (fun x ↦ (g₁ x - g₂ x) * (densityCDF f₁ x - densityCDF f₂ x)) F (𝓝 0) := by
  have hlim : Tendsto (fun x ↦ |g₁ x| + |g₂ x|) F (𝓝 0) := by simpa using h1.abs.add h2.abs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun x ↦ ?_) hlim)
  have hdiff := abs_densityCDF_sub_le_one hnn1 hnn2 hi1 hi2 hm1 hm2 x
  rw [Real.norm_eq_abs, abs_mul]
  calc |g₁ x - g₂ x| * |densityCDF f₁ x - densityCDF f₂ x| ≤ (|g₁ x| + |g₂ x|) * 1 := by
        gcongr; exact abs_sub _ _
    _ = |g₁ x| + |g₂ x| := mul_one _

lemma integral_x_cdf_sub_f_sub_eq_neg_cramer {f₁ f₂ : ℝ → ℝ}
    (hnn1 : ∀ x, 0 ≤ f₁ x) (hnn2 : ∀ x, 0 ≤ f₂ x) (hi1 : Integrable f₁) (hi2 : Integrable f₂)
    (hm1 : ∫ x, f₁ x = 1) (hm2 : ∫ x, f₂ x = 1) (hc1 : Continuous f₁) (hc2 : Continuous f₂)
    (hxf1 : Integrable (fun x ↦ x * f₁ x)) (hxf2 : Integrable (fun x ↦ x * f₂ x)) :
    2 * ∫ x, x * (densityCDF f₁ x - densityCDF f₂ x) * (f₁ x - f₂ x) =
      -cramerDistDensity1D f₁ f₂ := by
  have hd1 := hasDerivAt_densityCDF_x_of_continuous hc1 hi1
  have hd2 := hasDerivAt_densityCDF_x_of_continuous hc2 hi2
  have hcdf1 := continuous_of_forall_hasDerivAt hd1
  have hcdf2 := continuous_of_forall_hasDerivAt hd2
  have h_cramer := integrable_cramerDistDensity1D hnn1 hnn2 hi1 hi2 hm1 hm2 hxf1 hxf2
  have h_int : Integrable (fun x ↦
      (2 * (densityCDF f₁ x - densityCDF f₂ x) * (f₁ x - f₂ x)) * x) :=
    ((integrable_cdf_sub_mul_sub hnn1 hnn2 hi1 hi2 hm1 hm2 hc1 hc2 (by fun_prop) (by fun_prop)
      hxf1 hxf2).const_mul 2).congr (ae_of_all _ fun x ↦ by dsimp only; ring)
  have hderiv_sq (x : ℝ) : HasDerivAt (fun y ↦ (densityCDF f₁ y - densityCDF f₂ y) ^ 2)
      (2 * (densityCDF f₁ x - densityCDF f₂ x) * (f₁ x - f₂ x)) x :=
    (((hd1 x).fun_sub (hd2 x)).fun_pow 2).congr_deriv (by ring)
  have h_ten := tendsto_mul_cdf_sub_sq_zero hnn1 hnn2 hi1 hi2 hm1 hm2 hxf1 hxf2
  have hibp := integral_deriv_mul_eq_neg_of_tendsto_zero hderiv_sq
    (fun x ↦ (hasDerivAt_id' x : HasDerivAt (fun y : ℝ ↦ y) 1 x))
    (((hcdf1.sub hcdf2).const_mul 2).mul (hc1.sub hc2)) continuous_const
    h_int (by simpa only [mul_one] using h_cramer) h_ten.1 h_ten.2
  have hleft_eq :
      2 * ∫ x, x * (densityCDF f₁ x - densityCDF f₂ x) * (f₁ x - f₂ x) =
        ∫ x, (2 * (densityCDF f₁ x - densityCDF f₂ x) * (f₁ x - f₂ x)) * x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  rw [hleft_eq]
  simpa [cramerDistDensity1D] using hibp


end

end Papers.arxiv_2510_09123
