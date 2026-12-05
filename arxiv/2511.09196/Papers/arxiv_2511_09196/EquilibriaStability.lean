module

/- Source paper attribution (adapted work):
   Adapted from: Francesca Scarabel, Harry Coldwell, and Tyler Cassidy,
   "Genuine and spurious bistability in a simple epidemic model with waning immunity",
   arXiv:2511.09196 (v1), https://arxiv.org/abs/2511.09196.
   Copyright (c) 2025 Francesca Scarabel, Harry Coldwell, and Tyler Cassidy,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2511_09196.StructuredModel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Equilibria, Linearisation, and Characteristic Equations of the Structured SIS Model

This module formalizes Section 2.4 (`\label{Eq:LinearisedGeneral}`, `\label{Eq:EulerLotka}`,
`\label{Eq:R0}`, and the endemic equilibrium `(EE)`) and the `R₀`-to-`β₀` parameter calibration
from Section 4 of Francesca Scarabel, Harry Coldwell, and Tyler Cassidy, *Genuine and spurious
bistability in a simple epidemic model with waning immunity* (`arXiv:2511.09196v1`):

1. **Basic reproduction number `R₀`**: Generational integral `basicReprodNum β K = ∫₀^∞ A(a) da`,
   nonnegativity and positivity on non-null support, closed-form evaluation
   `basicReprodNum (expInfectivity β₀ k_d) (gammaPDFReal j b) =`
   `(β₀ / k_d) * (1 - (b / (b + k_d)) ^ j)` for Gamma-distributed durations and exponentially
   waning infectivity, and exact inversion `initInfectivityOfR0` solving for `β₀` in terms of `R₀`.
2. **Disease-free equilibrium (DFE)**: Constant zero incidence solution `isRenewalSolution_zero`,
   unit susceptible fraction `susceptibleFrac_characteristicDensity_zero`, and uniqueness of the
   disease-free constant equilibrium among nonnegative constant incidences when `R₀ ≤ 1`.
3. **Positive endemic equilibrium (EE)**: Equilibrium incidence `endemicIncidence`, susceptible
   fraction `endemicSusceptible`, infected fraction `endemicInfected`, existence for `R₀ > 1`
   (`isRenewalSolution_const_endemicIncidence`), complete classification of positive constant
   renewal solutions (`isRenewalSolution_const_pos_iff`), and compartment identities.
4. **Linearisation of the nonlinear renewal equation**: Linearised renewal operator
   `linearisedRenewalRHS` around an arbitrary constant equilibrium `xStar`, Gâteaux derivative
   `hasDerivAt_renewalRHS_const`, and specializations at the DFE (`xStar = 0`) and EE
   (`xStar = endemicIncidence β K`).
5. **Euler--Lotka equation, Malthusian parameter, and EE characteristic equation**: Real and
   complex Euler--Lotka Laplace transforms `eulerLotkaReal` and `eulerLotkaComplex`, exponential
   trial solutions, strict antitonicity `strictAntiOn_eulerLotkaReal`, uniqueness and dominant-root
   inequality for the real Malthusian parameter `IsMalthusianParam`, the sign equivalences
   `sign(r) = sign(R₀ - 1)`, and the endemic characteristic function `endemicCharFunc`.

## Main declarations

* `Papers.arxiv_2511_09196.basicReprodNum`,
  `Papers.arxiv_2511_09196.basicReprodNum_pos_of_pos_on`,
  `Papers.arxiv_2511_09196.basicReprodNum_expInfectivity_gammaPDFReal`,
  `Papers.arxiv_2511_09196.initInfectivityOfR0`
* `Papers.arxiv_2511_09196.isRenewalSolution_zero`,
  `Papers.arxiv_2511_09196.susceptibleFrac_characteristicDensity_zero`,
  `Papers.arxiv_2511_09196.eq_zero_of_isRenewalSolution_const_of_basicReprodNum_le_one`
* `Papers.arxiv_2511_09196.endemicIncidence`, `Papers.arxiv_2511_09196.endemicSusceptible`,
  `Papers.arxiv_2511_09196.endemicInfected`,
  `Papers.arxiv_2511_09196.isRenewalSolution_const_endemicIncidence`,
  `Papers.arxiv_2511_09196.isRenewalSolution_const_pos_iff`
* `Papers.arxiv_2511_09196.linearisedRenewalRHS`,
  `Papers.arxiv_2511_09196.hasDerivAt_renewalRHS_const`
* `Papers.arxiv_2511_09196.eulerLotkaReal`, `Papers.arxiv_2511_09196.eulerLotkaComplex`,
  `Papers.arxiv_2511_09196.strictAntiOn_eulerLotkaReal`,
  `Papers.arxiv_2511_09196.IsMalthusianParam`,
  `Papers.arxiv_2511_09196.IsMalthusianParam.re_le_of_eulerLotkaComplex_eq_one`,
  `Papers.arxiv_2511_09196.IsMalthusianParam.re_lt_of_eulerLotkaComplex_eq_one`,
  `Papers.arxiv_2511_09196.endemicCharFunc`

## Source correspondence

* `main.tex`, Section 2.4, `\label{Eq:LinearisedGeneral}`,
  `\label{Eq:EulerLotka}`, `\label{Eq:R0}`, and `(EE)` (lines 247–276): `basicReprodNum`,
  `isRenewalSolution_zero`, `susceptibleFrac_characteristicDensity_zero`,
  `eq_zero_of_isRenewalSolution_const_of_basicReprodNum_le_one`, `endemicIncidence`,
  `endemicSusceptible`, `endemicInfected`, `isRenewalSolution_const_endemicIncidence`,
  `isRenewalSolution_const_pos_iff`, `linearisedRenewalRHS`, `hasDerivAt_renewalRHS_const`,
  `eulerLotkaReal`, `eulerLotkaComplex`, `strictAntiOn_eulerLotkaReal`, `IsMalthusianParam`,
  `endemicCharFunc`.
* `main.tex`, Section 4 (line 497):
  `basicReprodNum_expInfectivity_gammaPDFReal`, `initInfectivityOfR0`,
  `basicReprodNum_expInfectivity_gammaPDFReal_eq_iff`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_09196

/-! ### 1. Basic reproduction number `R₀` and Gamma/exponential calibration -/

/-- Basic reproduction number `R₀ = ∫₀^∞ β(a) ℱ(a) da` measuring the expected number of secondary
infections generated by one infected individual in a completely susceptible population. -/
def basicReprodNum (β K : ℝ → ℝ) : ℝ := ∫ a in Ioi 0, effectiveKernel β K a

/-- Unfolding identity for `basicReprodNum`. -/
theorem basicReprodNum_def (β K : ℝ → ℝ) :
    basicReprodNum β K = ∫ a in Ioi 0, effectiveKernel β K a := (rfl)

/-- The basic reproduction number is nonnegative whenever `β` is an infectivity kernel and `K` is a
duration probability density function. -/
theorem basicReprodNum_nonneg {β K : ℝ → ℝ} (hβ : IsInfectivityKernel β) (hK : IsDurationPDF K) :
    0 ≤ basicReprodNum β K := by
  rw [basicReprodNum_def]
  exact setIntegral_nonneg measurableSet_Ioi fun _ ha ↦ effectiveKernel_nonneg hβ hK ha.out.le

/-- The basic reproduction number is strictly positive whenever `effectiveKernel β K` is strictly
positive on a subset of `(0, ∞)` of positive Lebesgue measure. -/
theorem basicReprodNum_pos_of_pos_on {β K : ℝ → ℝ} (hβ : IsInfectivityKernel β)
    (hK : IsDurationPDF K) {s : Set ℝ} (hsub : s ⊆ Ioi 0)
    (hvol : 0 < volume s) (hpos : ∀ a ∈ s, 0 < effectiveKernel β K a) :
    0 < basicReprodNum β K := by
  rw [basicReprodNum_def]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] effectiveKernel β K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact effectiveKernel_nonneg hβ hK ha.out.le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (integrableOn_effectiveKernel hβ hK)]
  exact hvol.trans_le (measure_mono fun a ha ↦
    ⟨Function.mem_support.mpr (hpos a ha).ne', hsub ha⟩)

private lemma integral_exp_neg_mul_Ioc {k s : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    ∫ a in Ioc 0 s, Real.exp (-k * a) = (1 - Real.exp (-k * s)) / k := by
  rw [← intervalIntegral.integral_of_le hs]
  have hd : ∀ a ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun x ↦ -Real.exp (-k * x) / k) (Real.exp (-k * a)) a := fun a _ ↦ by
    have h1 : HasDerivAt (fun x ↦ -k * x) (-k) a := by simpa using (hasDerivAt_id a).const_mul (-k)
    have h2 : HasDerivAt (fun x ↦ -Real.exp (-k * x) / k)
        (-(Real.exp (-k * a) * -k) / k) a := (h1.exp.neg).div_const k
    rwa [show -(Real.exp (-k * a) * -k) / k = Real.exp (-k * a) by field_simp [hk.ne']] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 s)]
  simp only [mul_zero, Real.exp_zero]; ring

private lemma integral_exp_neg_mul_gammaPDFReal {k j b : ℝ} (hk : 0 < k) (hj : 0 < j)
    (hb : 0 < b) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-k * s) * ProbabilityTheory.gammaPDFReal j b s =
      (b / (b + k)) ^ j := by
  have hbk : 0 < b + k := by positivity
  have hG : Real.Gamma j ≠ 0 := (Real.Gamma_pos_of_pos hj).ne'
  have hcongr : EqOn (fun s ↦ Real.exp (-k * s) * ProbabilityTheory.gammaPDFReal j b s)
      (fun s ↦ (b ^ j / Real.Gamma j) * (s ^ (j - 1) * Real.exp (-((b + k) * s)))) (Ioi 0) := by
    intro s hs
    have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
    simp only [ProbabilityTheory.gammaPDFReal, hs0, ↓reduceIte]
    have hexp : Real.exp (-(b * s)) * Real.exp (-k * s) = Real.exp (-((b + k) * s)) := by
      rw [← Real.exp_add, show -(b * s) + -k * s = -((b + k) * s) by ring]
    calc Real.exp (-k * s) * (b ^ j / Real.Gamma j * s ^ (j - 1) * Real.exp (-(b * s)))
        = (b ^ j / Real.Gamma j) * (s ^ (j - 1) * (Real.exp (-(b * s)) * Real.exp (-k * s))) := by
          ring
      _ = (b ^ j / Real.Gamma j) * (s ^ (j - 1) * Real.exp (-((b + k) * s))) := by rw [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hj hbk, Real.div_rpow hb.le hbk.le, one_div,
    Real.inv_rpow hbk.le]
  field_simp [hG, (Real.rpow_pos_of_pos hbk j).ne']

/-- Closed-form evaluation of `basicReprodNum` for exponentially waning infectivity
`expInfectivity β₀ k_d` and Gamma-distributed duration `ProbabilityTheory.gammaPDFReal j b`:
`R₀ = (β₀ / k_d) * (1 - (b / (b + k_d)) ^ j)`. -/
theorem basicReprodNum_expInfectivity_gammaPDFReal (β₀ : ℝ) {k_d j b : ℝ}
    (hk : 0 < k_d) (hj : 0 < j) (hb : 0 < b) :
    basicReprodNum (expInfectivity β₀ k_d) (ProbabilityTheory.gammaPDFReal j b) =
      (β₀ / k_d) * (1 - (b / (b + k_d)) ^ j) := by
  set g : ℝ → ℝ := ProbabilityTheory.gammaPDFReal j b
  have hg : IsDurationPDF g := isDurationPDF_gammaPDFReal hj hb
  have houter_eq : ∀ a ∈ Ioi (0 : ℝ),
      effectiveKernel (expInfectivity β₀ k_d) g a =
        β₀ * (Real.exp (-k_d * a) * survivalProb g a) := fun a _ ↦ by
    rw [effectiveKernel_def, expInfectivity_def, neg_mul]; dsimp only [g]; ring
  rw [basicReprodNum_def, setIntegral_congr_fun measurableSet_Ioi houter_eq, integral_const_mul]
  suffices hunit :
      ∫ a in Ioi (0 : ℝ), Real.exp (-k_d * a) * survivalProb g a =
        (1 / k_d) * (1 - (b / (b + k_d)) ^ j) by rw [hunit]; ring
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-k_d * p.1) * (Ioi p.1).indicator g p.2
  have hF_meas : Measurable F := by
    rw [show F = ({p : ℝ × ℝ | p.1 < p.2}).indicator
        (fun p ↦ Real.exp (-k_d * p.1) * g p.2) by ext ⟨a, s⟩; simp [F, Set.indicator, mem_Ioi]]
    exact Measurable.indicator
      ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
        ((ProbabilityTheory.measurable_gammaPDFReal j b).comp measurable_snd))
      (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hF_slice : ∀ a ∈ Ioi (0 : ℝ),
      ∫ s, F (a, s) ∂μ = Real.exp (-k_d * a) * survivalProb g a := fun a ha ↦ by
    have ha0 : 0 ≤ a := (mem_Ioi.mp ha).le
    dsimp only [F]
    rw [integral_const_mul, integral_indicator measurableSet_Ioi, Measure.restrict_restrict
      measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi ha0),
      survivalProb_eq_integral_Ioi hg ha0]
  have hF_int : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a _
      dsimp only [F]; exact (hg.integrableOn.indicator measurableSet_Ioi).const_mul _
    · refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) 0).mono'
        (hF_meas.norm.aestronglyMeasurable.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      have ha0 : 0 ≤ a := (mem_Ioi.mp ha).le
      have hnn_slice : ∀ s, 0 ≤ F (a, s) := fun s ↦ mul_nonneg (Real.exp_nonneg _)
        (indicator_nonneg (fun y hy ↦ hg.nonneg (ha0.trans (mem_Ioi.mp hy).le)) s)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        integral_congr_ae (ae_of_all _ fun s ↦ Real.norm_of_nonneg (hnn_slice s)), hF_slice a ha]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (survivalProb_le_one hg ha0)
  have hinner_s : ∀ s ∈ Ioi (0 : ℝ),
      ∫ a, F (a, s) ∂μ = ((1 - Real.exp (-k_d * s)) / k_d) * g s := fun s hs ↦ by
    have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
    have hslice_eq : (fun a ↦ F (a, s)) =
        (Iio s).indicator (fun a ↦ Real.exp (-k_d * a) * g s) := by
      ext a; simp [F, Set.indicator, mem_Ioi, mem_Iio]
    have hinter : Iio s ∩ Ioi (0 : ℝ) = Ioo 0 s := by ext a; simp [and_comm]
    rw [hslice_eq, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, integral_mul_const, hinter,
      integral_Ioc_eq_integral_Ioo.symm, integral_exp_neg_mul_Ioc hk hs0]
  have h2_int : IntegrableOn (fun s ↦ (1 / k_d) * (Real.exp (-k_d * s) * g s)) (Ioi 0) := by
    refine (hg.integrableOn.const_mul (1 / k_d)).mono'
      (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        (ProbabilityTheory.measurable_gammaPDFReal j b)).aestronglyMeasurable.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
    have hexp_le : Real.exp (-k_d * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hs0)
    rw [Real.norm_of_nonneg
      (mul_nonneg (by positivity) (mul_nonneg (Real.exp_nonneg _) (hg.nonneg hs0)))]
    calc (1 / k_d) * (Real.exp (-k_d * s) * g s)
        ≤ (1 / k_d) * (1 * g s) := by gcongr; exact hg.nonneg hs0
      _ = (1 / k_d) * g s := by ring
  calc ∫ a in Ioi (0 : ℝ), Real.exp (-k_d * a) * survivalProb g a
      = ∫ a, ∫ s, F (a, s) ∂μ ∂μ := (setIntegral_congr_fun measurableSet_Ioi hF_slice).symm
    _ = ∫ s, ∫ a, F (a, s) ∂μ ∂μ := integral_integral_swap hF_int
    _ = ∫ s in Ioi (0 : ℝ), ((1 - Real.exp (-k_d * s)) / k_d) * g s :=
        setIntegral_congr_fun measurableSet_Ioi hinner_s
    _ = ∫ s in Ioi (0 : ℝ), ((1 / k_d) * g s - (1 / k_d) * (Real.exp (-k_d * s) * g s)) :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
    _ = (1 / k_d) * (∫ s in Ioi (0 : ℝ), g s) -
          (1 / k_d) * ∫ s in Ioi (0 : ℝ), Real.exp (-k_d * s) * g s := by
        rw [integral_sub (hg.integrableOn.const_mul (1 / k_d)) h2_int,
          integral_const_mul, integral_const_mul]
    _ = (1 / k_d) * (1 - (b / (b + k_d)) ^ j) := by
        rw [hg.integral_eq_one, integral_exp_neg_mul_gammaPDFReal hk hj hb]; ring

/-- Initial infectivity rate `β₀ = R₀ k_d / (1 - (b / (b + k_d)) ^ j)` calibrated from a target
basic reproduction number `R₀`, infectivity decay rate `k_d`, and Gamma duration parameters
`(j, b)`. -/
def initInfectivityOfR0 (R₀ k_d j b : ℝ) : ℝ := R₀ * k_d / (1 - (b / (b + k_d)) ^ j)

/-- Unfolding identity for `initInfectivityOfR0`. -/
theorem initInfectivityOfR0_def (R₀ k_d j b : ℝ) :
    initInfectivityOfR0 R₀ k_d j b = R₀ * k_d / (1 - (b / (b + k_d)) ^ j) := (rfl)

private lemma one_sub_gamma_laplace_pos {k_d j b : ℝ} (hk : 0 < k_d) (hj : 0 < j) (hb : 0 < b) :
    0 < 1 - (b / (b + k_d)) ^ j := by
  have hlt : b / (b + k_d) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith [Real.rpow_lt_one (by positivity) hlt hj]

/-- Calibration equivalence solving `R₀ = (β₀ / k_d) * (1 - (b / (b + k_d)) ^ j)` for `β₀`. -/
theorem basicReprodNum_expInfectivity_gammaPDFReal_eq_iff {β₀ R₀ k_d j b : ℝ}
    (hk : 0 < k_d) (hj : 0 < j) (hb : 0 < b) :
    basicReprodNum (expInfectivity β₀ k_d) (ProbabilityTheory.gammaPDFReal j b) = R₀ ↔
      β₀ = initInfectivityOfR0 R₀ k_d j b := by
  rw [basicReprodNum_expInfectivity_gammaPDFReal β₀ hk hj hb, initInfectivityOfR0_def]
  have hden : 1 - (b / (b + k_d)) ^ j ≠ 0 := (one_sub_gamma_laplace_pos hk hj hb).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · field_simp [hk.ne', hden] at h ⊢; linarith
  · rw [h]; field_simp [hk.ne', hden]

/-- Evaluating `basicReprodNum` at the calibrated infectivity `initInfectivityOfR0 R₀ k_d j b`
recovers `R₀`. -/
@[simp, grind =]
theorem basicReprodNum_initInfectivityOfR0 (R₀ : ℝ) {k_d j b : ℝ}
    (hk : 0 < k_d) (hj : 0 < j) (hb : 0 < b) :
    basicReprodNum (expInfectivity (initInfectivityOfR0 R₀ k_d j b) k_d)
      (ProbabilityTheory.gammaPDFReal j b) = R₀ :=
  (basicReprodNum_expInfectivity_gammaPDFReal_eq_iff hk hj hb).mpr rfl

/-- Positivity of the calibrated infectivity `initInfectivityOfR0 R₀ k_d j b` for positive `R₀`. -/
theorem initInfectivityOfR0_pos {R₀ k_d j b : ℝ} (hR₀ : 0 < R₀) (hk : 0 < k_d) (hj : 0 < j)
    (hb : 0 < b) :
    0 < initInfectivityOfR0 R₀ k_d j b :=
  div_pos (mul_pos hR₀ hk) (one_sub_gamma_laplace_pos hk hj hb)

/-! ### 2. Disease-free equilibrium (DFE) -/

/-- Evaluation of the nonlinear renewal operator on a constant incidence function
`fun _ ↦ xStar`. -/
theorem renewalRHS_const (β K : ℝ → ℝ) (xStar t : ℝ) :
    renewalRHS β K (fun _ ↦ xStar) t =
      (1 - xStar * meanDuration K) * (xStar * basicReprodNum β K) := by
  rw [renewalRHS_def, integral_const_mul, meanDuration_def, integral_mul_const, basicReprodNum_def]
  ring

private lemma renewalRHS_const_eq_self_of_ne_zero {β K : ℝ → ℝ} {xStar : ℝ} (hx0 : xStar ≠ 0)
    (hsol : IsRenewalSolution β K (fun _ ↦ xStar)) :
    1 = (1 - xStar * meanDuration K) * basicReprodNum β K := by
  have heq : xStar = (1 - xStar * meanDuration K) * (xStar * basicReprodNum β K) := by
    simpa only [renewalRHS_const] using (isRenewalSolution_iff.mp hsol) 0
  exact mul_left_cancel₀ hx0 (by linarith : xStar * 1 = xStar * _)

/-- The disease-free constant incidence `b(t) ≡ 0` solves the generational nonlinear renewal
equation for all kernels `β` and `K`. -/
theorem isRenewalSolution_zero (β K : ℝ → ℝ) : IsRenewalSolution β K (fun _ ↦ 0) := by
  rw [isRenewalSolution_iff]; intro t; rw [renewalRHS_const]; ring

/-- At the disease-free equilibrium `b(t) ≡ 0`, the susceptible population fraction equals `1`. -/
theorem susceptibleFrac_characteristicDensity_zero (K : ℝ → ℝ) (t : ℝ) :
    susceptibleFrac (characteristicDensity K (fun _ ↦ 0)) t = 1 := by
  rw [susceptibleFrac_characteristicDensity]; simp

/-- When `R₀ ≤ 1` and the mean duration is positive, `0` is the unique nonnegative constant
equilibrium incidence of the nonlinear renewal equation. -/
theorem eq_zero_of_isRenewalSolution_const_of_basicReprodNum_le_one {β K : ℝ → ℝ} {xStar : ℝ}
    (hβ : IsInfectivityKernel β) (hK : IsDurationPDF K) (hτ : 0 < meanDuration K)
    (hR0 : basicReprodNum β K ≤ 1) (hx : 0 ≤ xStar)
    (hsol : IsRenewalSolution β K (fun _ ↦ xStar)) :
    xStar = 0 := by
  by_contra hx0
  have hxpos : 0 < xStar := lt_of_le_of_ne hx (Ne.symm hx0)
  have h1 := renewalRHS_const_eq_self_of_ne_zero hx0 hsol
  have hfac_lt : 1 - xStar * meanDuration K < 1 := by linarith [mul_pos hxpos hτ]
  have hR0_nn : 0 ≤ basicReprodNum β K := basicReprodNum_nonneg hβ hK
  have hfac_pos : 0 < 1 - xStar * meanDuration K := by nlinarith
  have hprod_lt : (1 - xStar * meanDuration K) * basicReprodNum β K < 1 :=
    (mul_le_mul_of_nonneg_left hR0 hfac_pos.le).trans_lt (by rwa [mul_one])
  linarith

/-! ### 3. Positive endemic equilibrium (EE) -/

/-- Endemic equilibrium constant incidence `i^* = (1 - 1 / R₀) / ∫₀^∞ ℱ(a) da`. -/
def endemicIncidence (β K : ℝ → ℝ) : ℝ := (1 - 1 / basicReprodNum β K) / meanDuration K

/-- Unfolding identity for `endemicIncidence`. -/
theorem endemicIncidence_def (β K : ℝ → ℝ) :
    endemicIncidence β K = (1 - 1 / basicReprodNum β K) / meanDuration K := (rfl)

/-- Endemic equilibrium susceptible fraction `S^* = 1 / R₀`. -/
def endemicSusceptible (β K : ℝ → ℝ) : ℝ := 1 / basicReprodNum β K

/-- Unfolding identity for `endemicSusceptible`. -/
theorem endemicSusceptible_def (β K : ℝ → ℝ) :
    endemicSusceptible β K = 1 / basicReprodNum β K := (rfl)

/-- Endemic equilibrium total infected fraction `I^* = 1 - 1 / R₀`. -/
def endemicInfected (β K : ℝ → ℝ) : ℝ := 1 - 1 / basicReprodNum β K

/-- Unfolding identity for `endemicInfected`. -/
theorem endemicInfected_def (β K : ℝ → ℝ) :
    endemicInfected β K = 1 - 1 / basicReprodNum β K := (rfl)

@[simp, grind =]
theorem endemicSusceptible_add_endemicInfected (β K : ℝ → ℝ) :
    endemicSusceptible β K + endemicInfected β K = 1 :=
  add_sub_cancel (1 / basicReprodNum β K) 1

/-- Positivity of the endemic equilibrium incidence when `1 < R₀` and `0 < meanDuration K`. -/
theorem endemicIncidence_pos {β K : ℝ → ℝ} (hτ : 0 < meanDuration K)
    (hR0 : 1 < basicReprodNum β K) :
    0 < endemicIncidence β K := by
  rw [endemicIncidence_def]
  exact div_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hR0)).mpr hR0)) hτ

/-- For `1 < R₀` and `0 < meanDuration K`, the constant function `fun _ ↦ endemicIncidence β K`
solves the nonlinear renewal equation. -/
theorem isRenewalSolution_const_endemicIncidence {β K : ℝ → ℝ} (hτ : 0 < meanDuration K)
    (hR0 : 1 < basicReprodNum β K) :
    IsRenewalSolution β K (fun _ ↦ endemicIncidence β K) := by
  rw [isRenewalSolution_iff]; intro t
  rw [renewalRHS_const, endemicIncidence_def]
  have hR0ne : basicReprodNum β K ≠ 0 := (zero_lt_one.trans hR0).ne'
  field_simp [hτ.ne', hR0ne]; ring

/-- Complete classification of strictly positive constant equilibria of the nonlinear renewal
equation: `b(t) ≡ xStar > 0` solves the renewal equation if and only if `1 < R₀` and
`xStar = endemicIncidence β K`. -/
theorem isRenewalSolution_const_pos_iff {β K : ℝ → ℝ} {xStar : ℝ}
    (hβ : IsInfectivityKernel β) (hK : IsDurationPDF K) (hτ : 0 < meanDuration K) :
    (IsRenewalSolution β K (fun _ ↦ xStar) ∧ 0 < xStar) ↔
      1 < basicReprodNum β K ∧ xStar = endemicIncidence β K := by
  refine ⟨?_, fun ⟨hR0, hx⟩ ↦
    hx ▸ ⟨isRenewalSolution_const_endemicIncidence hτ hR0, endemicIncidence_pos hτ hR0⟩⟩
  rintro ⟨hsol, hxpos⟩
  have h1 := renewalRHS_const_eq_self_of_ne_zero hxpos.ne' hsol
  have hR0ne : basicReprodNum β K ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; exact one_ne_zero h1
  have hR0pos : 0 < basicReprodNum β K :=
    lt_of_le_of_ne (basicReprodNum_nonneg hβ hK) (Ne.symm hR0ne)
  have hfac_lt : 1 - xStar * meanDuration K < 1 := by linarith [mul_pos hxpos hτ]
  have hR0gt : 1 < basicReprodNum β K := by
    calc 1 = (1 - xStar * meanDuration K) * basicReprodNum β K := h1
      _ < 1 * basicReprodNum β K := mul_lt_mul_of_pos_right hfac_lt hR0pos
      _ = basicReprodNum β K := one_mul _
  refine ⟨hR0gt, ?_⟩
  rw [endemicIncidence_def]; field_simp [hτ.ne', hR0ne] at h1 ⊢; linarith

/-- Total infected population fraction at the endemic equilibrium equals `endemicInfected β K`. -/
theorem totalInfected_characteristicDensity_endemicIncidence {β K : ℝ → ℝ}
    (hτ : 0 < meanDuration K) (t : ℝ) :
    totalInfected (characteristicDensity K (fun _ ↦ endemicIncidence β K)) t =
      endemicInfected β K := by
  rw [totalInfected_characteristicDensity, integral_const_mul, ← meanDuration_def,
    endemicIncidence_def, endemicInfected_def, div_mul_cancel₀ _ hτ.ne']

/-- Susceptible population fraction at the endemic equilibrium equals `endemicSusceptible β K`. -/
theorem susceptibleFrac_characteristicDensity_endemicIncidence {β K : ℝ → ℝ}
    (hτ : 0 < meanDuration K) (t : ℝ) :
    susceptibleFrac (characteristicDensity K (fun _ ↦ endemicIncidence β K)) t =
      endemicSusceptible β K := by
  rw [susceptibleFrac_def, totalInfected_characteristicDensity_endemicIncidence hτ,
    endemicInfected_def, endemicSusceptible_def]; ring

/-! ### 4. Linearisation of the nonlinear renewal equation -/

/-- Linearised renewal operator around a constant equilibrium incidence `xStar`, acting on a
perturbation `x : ℝ → ℝ` at time `t` (`main.tex`, `\label{Eq:LinearisedGeneral}`). -/
def linearisedRenewalRHS (β K : ℝ → ℝ) (xStar : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  -xStar * basicReprodNum β K * (∫ a in Ioi 0, x (t - a) * survivalProb K a) +
    (1 - xStar * meanDuration K) * ∫ a in Ioi 0, effectiveKernel β K a * x (t - a)

/-- Unfolding identity for `linearisedRenewalRHS`. -/
theorem linearisedRenewalRHS_def (β K : ℝ → ℝ) (xStar : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    linearisedRenewalRHS β K xStar x t =
      -xStar * basicReprodNum β K * (∫ a in Ioi 0, x (t - a) * survivalProb K a) +
        (1 - xStar * meanDuration K) * ∫ a in Ioi 0, effectiveKernel β K a * x (t - a) := (rfl)

/-- Predicate asserting that `x : ℝ → ℝ` solves the linearised renewal equation around `xStar`. -/
def IsLinearisedRenewalSolution (β K : ℝ → ℝ) (xStar : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t, x t = linearisedRenewalRHS β K xStar x t

/-- Unfolding identity for `IsLinearisedRenewalSolution`. -/
theorem isLinearisedRenewalSolution_def (β K : ℝ → ℝ) (xStar : ℝ) (x : ℝ → ℝ) :
    IsLinearisedRenewalSolution β K xStar x = ∀ t, x t = linearisedRenewalRHS β K xStar x t := (rfl)

@[simp, grind =]
theorem isLinearisedRenewalSolution_iff {β K : ℝ → ℝ} {xStar : ℝ} {x : ℝ → ℝ} :
    IsLinearisedRenewalSolution β K xStar x ↔ ∀ t, x t = linearisedRenewalRHS β K xStar x t :=
  Iff.rfl

/-- Directional (Gâteaux) derivative of the nonlinear renewal operator `renewalRHS β K` at a
constant function `fun _ ↦ xStar` in direction `x` equals `linearisedRenewalRHS β K xStar x t`. -/
theorem hasDerivAt_renewalRHS_const {β K : ℝ → ℝ} (xStar : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hK_int : IntegrableOn (survivalProb K) (Ioi 0))
    (hA_int : IntegrableOn (effectiveKernel β K) (Ioi 0))
    (hxF_int : IntegrableOn (fun a ↦ x (t - a) * survivalProb K a) (Ioi 0))
    (hxA_int : IntegrableOn (fun a ↦ effectiveKernel β K a * x (t - a)) (Ioi 0)) :
    HasDerivAt (fun ε ↦ renewalRHS β K (fun s ↦ xStar + ε * x s) t)
      (linearisedRenewalRHS β K xStar x t) 0 := by
  generalize hI₁ : ∫ a in Ioi 0, x (t - a) * survivalProb K a = I₁
  generalize hI₂ : ∫ a in Ioi 0, effectiveKernel β K a * x (t - a) = I₂
  have hpoly : (fun ε ↦ renewalRHS β K (fun s ↦ xStar + ε * x s) t) =
      fun ε ↦ (1 - (xStar * meanDuration K + ε * I₁)) *
        (xStar * basicReprodNum β K + ε * I₂) := by
    ext ε; rw [renewalRHS_def]
    have hint1 : ∫ a in Ioi 0, (xStar + ε * x (t - a)) * survivalProb K a =
        xStar * meanDuration K + ε * I₁ := by
      have hsplit : (fun a ↦ (xStar + ε * x (t - a)) * survivalProb K a) =
          fun a ↦ xStar * survivalProb K a + ε * (x (t - a) * survivalProb K a) := by ext a; ring
      rw [hsplit, integral_add (hK_int.const_mul xStar) (hxF_int.const_mul ε),
        integral_const_mul, integral_const_mul, meanDuration_def, hI₁]
    have hint2 : ∫ a in Ioi 0, effectiveKernel β K a * (xStar + ε * x (t - a)) =
        xStar * basicReprodNum β K + ε * I₂ := by
      have hsplit : (fun a ↦ effectiveKernel β K a * (xStar + ε * x (t - a))) =
          fun a ↦ xStar * effectiveKernel β K a + ε * (effectiveKernel β K a * x (t - a)) := by
        ext a; ring
      rw [hsplit, integral_add (hA_int.const_mul xStar) (hxA_int.const_mul ε),
        integral_const_mul, integral_const_mul, basicReprodNum_def, hI₂]
    rw [hint1, hint2]
  rw [hpoly]
  have hd1 : HasDerivAt (fun ε ↦ 1 - (xStar * meanDuration K + ε * I₁)) (-I₁) 0 := by
    simpa using
      (((hasDerivAt_id (0 : ℝ)).mul_const I₁).const_add (xStar * meanDuration K)).const_sub 1
  have hd2 : HasDerivAt (fun ε ↦ xStar * basicReprodNum β K + ε * I₂) I₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const I₂).const_add (xStar * basicReprodNum β K)
  refine (hd1.fun_mul hd2).congr_deriv ?_
  rw [linearisedRenewalRHS_def, hI₁, hI₂]; ring

/-- Specialization of `linearisedRenewalRHS` at the disease-free equilibrium `xStar = 0`. -/
@[simp, grind =]
theorem linearisedRenewalRHS_zero (β K : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    linearisedRenewalRHS β K 0 x t = ∫ a in Ioi 0, effectiveKernel β K a * x (t - a) := by
  rw [linearisedRenewalRHS_def, neg_zero, zero_mul, zero_mul, zero_mul, sub_zero, one_mul,
    zero_add]

/-- Specialization of `linearisedRenewalRHS` at the positive endemic equilibrium
`xStar = endemicIncidence β K` when `0 < meanDuration K` and `1 < basicReprodNum β K`. -/
theorem linearisedRenewalRHS_endemicIncidence {β K : ℝ → ℝ}
    (hτ : 0 < meanDuration K) (hR0 : 1 < basicReprodNum β K) (x : ℝ → ℝ) (t : ℝ) :
    linearisedRenewalRHS β K (endemicIncidence β K) x t =
      ((1 - basicReprodNum β K) / meanDuration K) * (∫ a in Ioi 0, x (t - a) * survivalProb K a) +
        (1 / basicReprodNum β K) * ∫ a in Ioi 0, effectiveKernel β K a * x (t - a) := by
  rw [linearisedRenewalRHS_def, endemicIncidence_def]
  have hR0ne : basicReprodNum β K ≠ 0 := (zero_lt_one.trans hR0).ne'
  have hc1 : -((1 - 1 / basicReprodNum β K) / meanDuration K) * basicReprodNum β K =
      (1 - basicReprodNum β K) / meanDuration K := by field_simp [hτ.ne', hR0ne]; ring
  have hc2 : 1 - (1 - 1 / basicReprodNum β K) / meanDuration K * meanDuration K =
      1 / basicReprodNum β K := by field_simp [hτ.ne', hR0ne]; ring
  rw [hc1, hc2]

/-! ### 5. Euler--Lotka equation, Malthusian parameter, and EE characteristic equation -/

/-- Real Euler--Lotka characteristic integral `F(r) = ∫₀^∞ e^{-r a} β(a) ℱ(a) da`. -/
def eulerLotkaReal (β K : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ a in Ioi 0, Real.exp (-r * a) * effectiveKernel β K a

/-- Unfolding identity for `eulerLotkaReal`. -/
theorem eulerLotkaReal_def (β K : ℝ → ℝ) (r : ℝ) :
    eulerLotkaReal β K r = ∫ a in Ioi 0, Real.exp (-r * a) * effectiveKernel β K a := (rfl)

/-- Complex Euler--Lotka characteristic integral `F(λ) = ∫₀^∞ e^{-λ a} β(a) ℱ(a) da`. -/
def eulerLotkaComplex (β K : ℝ → ℝ) (lam : ℂ) : ℂ :=
  ∫ a in Ioi (0 : ℝ), Complex.exp (-lam * (a : ℂ)) * (effectiveKernel β K a : ℂ)

/-- Unfolding identity for `eulerLotkaComplex`. -/
theorem eulerLotkaComplex_def (β K : ℝ → ℝ) (lam : ℂ) :
    eulerLotkaComplex β K lam =
      ∫ a in Ioi (0 : ℝ), Complex.exp (-lam * (a : ℂ)) * (effectiveKernel β K a : ℂ) := (rfl)

/-- Evaluating the real Euler--Lotka integral at `r = 0` gives `basicReprodNum β K`. -/
@[simp, grind =]
theorem eulerLotkaReal_zero (β K : ℝ → ℝ) :
    eulerLotkaReal β K 0 = basicReprodNum β K := by
  rw [eulerLotkaReal_def, basicReprodNum_def]; simp

/-- On real arguments `r : ℝ`, `eulerLotkaComplex β K r` coincides with
`(eulerLotkaReal β K r : ℂ)`. -/
theorem eulerLotkaComplex_ofReal (β K : ℝ → ℝ) (r : ℝ) :
    eulerLotkaComplex β K r = (eulerLotkaReal β K r : ℂ) := by
  rw [eulerLotkaComplex_def, eulerLotkaReal_def]
  have hcongr : EqOn (fun a : ℝ ↦ Complex.exp (-(r : ℂ) * (a : ℂ)) * (effectiveKernel β K a : ℂ))
      (fun a : ℝ ↦ (RCLike.ofReal (Real.exp (-r * a) * effectiveKernel β K a) : ℂ)) (Ioi 0) := by
    intro a _; rw [RCLike.ofReal_eq_complex_ofReal]; push_cast; rfl
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_ofReal,
    RCLike.ofReal_eq_complex_ofReal]

/-- Evaluating the complex Euler--Lotka integral at `λ = 0` gives `(basicReprodNum β K : ℂ)`. -/
@[simp, grind =]
theorem eulerLotkaComplex_zero (β K : ℝ → ℝ) :
    eulerLotkaComplex β K 0 = (basicReprodNum β K : ℂ) := by
  simpa only [eulerLotkaReal_zero, Complex.ofReal_zero] using eulerLotkaComplex_ofReal β K 0

/-- Real part of `eulerLotkaComplex β K lam` under exponential integrability at `lam.re`. -/
theorem re_eulerLotkaComplex (β K : ℝ → ℝ) {lam : ℂ}
    (hint : IntegrableOn (fun a ↦ Real.exp (-lam.re * a) * effectiveKernel β K a) (Ioi 0)) :
    (eulerLotkaComplex β K lam).re =
      ∫ a in Ioi 0, Real.cos (lam.im * a) * Real.exp (-lam.re * a) * effectiveKernel β K a := by
  rw [eulerLotkaComplex_def]
  have hexp_meas : AEStronglyMeasurable (fun a : ℝ ↦ Real.exp (lam.re * a))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  have hA_meas : AEStronglyMeasurable (effectiveKernel β K) (volume.restrict (Ioi (0 : ℝ))) := by
    refine (hexp_meas.mul hint.aestronglyMeasurable).congr ?_
    filter_upwards with a; dsimp only [Pi.mul_apply]
    rw [← mul_assoc, ← Real.exp_add, show lam.re * a + -lam.re * a = 0 by ring,
      Real.exp_zero, one_mul]
  have hcint : IntegrableOn
      (fun a : ℝ ↦ Complex.exp (-lam * (a : ℂ)) * (effectiveKernel β K a : ℂ)) (Ioi (0 : ℝ)) := by
    refine hint.norm.mono'
      ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hA_meas)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a _
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _), show (-lam * (a : ℂ)).re = -lam.re * a by simp]
  conv_lhs => rw [← RCLike.re_eq_complex_re, ← integral_re hcint]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
  rw [RCLike.re_eq_complex_re, Complex.mul_re, Complex.exp_re, Complex.exp_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, show (-lam * (a : ℂ)).re = -lam.re * a by simp,
    show (-lam * (a : ℂ)).im = -(lam.im * a) by simp, Real.cos_neg]; ring

/-- Action of the DFE linearised renewal operator on a real exponential trial function
`t ↦ Real.exp (r * t)`. -/
theorem linearisedRenewalRHS_zero_exp (β K : ℝ → ℝ) (r t : ℝ) :
    linearisedRenewalRHS β K 0 (fun s ↦ Real.exp (r * s)) t =
      Real.exp (r * t) * eulerLotkaReal β K r := by
  rw [linearisedRenewalRHS_zero, eulerLotkaReal_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
  rw [show Real.exp (r * (t - a)) = Real.exp (r * t) * Real.exp (-r * a) by
    rw [← Real.exp_add]; congr 1; ring]; ring

/-- A real exponential `t ↦ Real.exp (r * t)` solves the DFE linearised renewal equation if and
only if `r` satisfies the real Euler--Lotka equation `eulerLotkaReal β K r = 1`. -/
theorem isLinearisedRenewalSolution_zero_exp_iff (β K : ℝ → ℝ) (r : ℝ) :
    IsLinearisedRenewalSolution β K 0 (fun s ↦ Real.exp (r * s)) ↔ eulerLotkaReal β K r = 1 := by
  rw [isLinearisedRenewalSolution_iff]; simp_rw [linearisedRenewalRHS_zero_exp]
  refine ⟨fun h ↦ ?_, fun hr t ↦ by rw [hr, mul_one]⟩
  have h0 := h 0; simp only [mul_zero, Real.exp_zero, one_mul] at h0; exact h0.symm

/-- Integrability of `a ↦ Real.exp (-r * a) * effectiveKernel β K a` on `(0, ∞)` for any `r ≥ 0`
when `β` is an infectivity kernel and `K` is a duration density. -/
theorem integrableOn_exp_neg_mul_effectiveKernel_of_nonneg {β K : ℝ → ℝ}
    (hβ : IsInfectivityKernel β) (hK : IsDurationPDF K) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun a ↦ Real.exp (-r * a) * effectiveKernel β K a) (Ioi 0) := by
  refine (integrableOn_effectiveKernel hβ hK).mono'
    (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable).mul
      (integrableOn_effectiveKernel hβ hK).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have ha0 : 0 ≤ a := (mem_Ioi.mp ha).le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (effectiveKernel_nonneg hβ hK ha0))]
  exact mul_le_of_le_one_left (effectiveKernel_nonneg hβ hK ha0)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ha0))

/-- Strict antitonicity of the real Euler--Lotka function `r ↦ eulerLotkaReal β K r` on its
integrability domain whenever `0 < basicReprodNum β K`. -/
theorem strictAntiOn_eulerLotkaReal {β K : ℝ → ℝ}
    (hβ : IsInfectivityKernel β) (hK : IsDurationPDF K) (hR0 : 0 < basicReprodNum β K) :
    StrictAntiOn (eulerLotkaReal β K)
      {r : ℝ | IntegrableOn (fun a ↦ Real.exp (-r * a) * effectiveKernel β K a) (Ioi 0)} := by
  intro r₁ hr₁ r₂ hr₂ hrlt
  rw [eulerLotkaReal_def, eulerLotkaReal_def, ← sub_pos, ← integral_sub hr₁ hr₂]
  have hdiff_eq :
      (fun a ↦ Real.exp (-r₁ * a) * effectiveKernel β K a -
        Real.exp (-r₂ * a) * effectiveKernel β K a) =
      fun a ↦ (Real.exp (-r₁ * a) - Real.exp (-r₂ * a)) * effectiveKernel β K a := by ext a; ring
  rw [hdiff_eq]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun a ↦ (Real.exp (-r₁ * a) - Real.exp (-r₂ * a)) * effectiveKernel β K a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha0 : 0 ≤ a := (mem_Ioi.mp ha).le
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hrlt.le) ha0))) (effectiveKernel_nonneg hβ hK ha0)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn
    (by convert hr₁.sub hr₂ using 1; ext a; simp [sub_mul])]
  have hsupp_R0 : 0 < volume (Function.support (effectiveKernel β K) ∩ Ioi 0) := by
    have hnnA : 0 ≤ᵐ[volume.restrict (Ioi 0)] effectiveKernel β K := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      exact effectiveKernel_nonneg hβ hK ha.out.le
    rw [basicReprodNum_def,
      setIntegral_pos_iff_support_of_nonneg_ae hnnA (integrableOn_effectiveKernel hβ hK)] at hR0
    exact hR0
  refine hsupp_R0.trans_le (measure_mono fun a ha ↦ ⟨Function.mem_support.mpr ?_, ha.2⟩)
  have hexp_lt : Real.exp (-r₂ * a) < Real.exp (-r₁ * a) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hrlt) (mem_Ioi.mp ha.2))
  exact mul_ne_zero (sub_ne_zero.mpr hexp_lt.ne') (Function.mem_support.mp ha.1)

/-- Predicate asserting that `r : ℝ` is the real Malthusian parameter (intrinsic growth rate),
i.e., `e^{-r a} A(a)` is integrable on `(0, ∞)` and solves the Euler--Lotka equation `F(r) = 1`. -/
def IsMalthusianParam (β K : ℝ → ℝ) (r : ℝ) : Prop :=
  IntegrableOn (fun a ↦ Real.exp (-r * a) * effectiveKernel β K a) (Ioi 0) ∧
    eulerLotkaReal β K r = 1

/-- Unfolding identity for `IsMalthusianParam`. -/
theorem isMalthusianParam_def (β K : ℝ → ℝ) (r : ℝ) :
    IsMalthusianParam β K r =
      (IntegrableOn (fun a ↦ Real.exp (-r * a) * effectiveKernel β K a) (Ioi 0) ∧
        eulerLotkaReal β K r = 1) := (rfl)

@[simp, grind =]
theorem isMalthusianParam_iff {β K : ℝ → ℝ} {r : ℝ} :
    IsMalthusianParam β K r ↔
      IntegrableOn (fun a ↦ Real.exp (-r * a) * effectiveKernel β K a) (Ioi 0) ∧
        eulerLotkaReal β K r = 1 :=
  Iff.rfl

/-- Uniqueness of the real Malthusian parameter whenever `0 < basicReprodNum β K`. -/
theorem IsMalthusianParam.unique {β K : ℝ → ℝ}
    (hβ : IsInfectivityKernel β) (hK : IsDurationPDF K) (hR0 : 0 < basicReprodNum β K)
    {r₁ r₂ : ℝ} (hr₁ : IsMalthusianParam β K r₁) (hr₂ : IsMalthusianParam β K r₂) :
    r₁ = r₂ :=
  (strictAntiOn_eulerLotkaReal hβ hK hR0).injOn hr₁.1 hr₂.1 (hr₁.2.trans hr₂.2.symm)

/-- Sign equivalence: the Malthusian parameter `r` is negative if and only if `R₀ < 1`. -/
theorem IsMalthusianParam.lt_zero_iff {β K : ℝ → ℝ}
    (hβ : IsInfectivityKernel β) (hK : IsDurationPDF K) (hR0 : 0 < basicReprodNum β K)
    {r : ℝ} (hr : IsMalthusianParam β K r) :
    r < 0 ↔ basicReprodNum β K < 1 := by
  have h0 := integrableOn_exp_neg_mul_effectiveKernel_of_nonneg hβ hK le_rfl
  rw [← eulerLotkaReal_zero β K, ← hr.2]
  exact ((strictAntiOn_eulerLotkaReal hβ hK hR0).lt_iff_gt h0 hr.1).symm

/-- Sign equivalence: the Malthusian parameter `r` equals `0` if and only if `R₀ = 1`. -/
theorem IsMalthusianParam.eq_zero_iff {β K : ℝ → ℝ}
    (hβ : IsInfectivityKernel β) (hK : IsDurationPDF K) (hR0 : 0 < basicReprodNum β K)
    {r : ℝ} (hr : IsMalthusianParam β K r) :
    r = 0 ↔ basicReprodNum β K = 1 := by
  have h0 := integrableOn_exp_neg_mul_effectiveKernel_of_nonneg hβ hK le_rfl
  refine ⟨fun h ↦ by rw [h] at hr; simpa only [eulerLotkaReal_zero] using hr.2, fun h1 ↦ ?_⟩
  exact (strictAntiOn_eulerLotkaReal hβ hK hR0).injOn hr.1 h0
    (hr.2.trans (by rw [eulerLotkaReal_zero, h1]))

/-- Sign equivalence: the Malthusian parameter `r` is strictly positive if and only if `1 < R₀`. -/
theorem IsMalthusianParam.pos_iff {β K : ℝ → ℝ}
    (hβ : IsInfectivityKernel β) (hK : IsDurationPDF K) (hR0 : 0 < basicReprodNum β K)
    {r : ℝ} (hr : IsMalthusianParam β K r) :
    0 < r ↔ 1 < basicReprodNum β K := by
  have h0 := integrableOn_exp_neg_mul_effectiveKernel_of_nonneg hβ hK le_rfl
  rw [← eulerLotkaReal_zero β K, ← hr.2]
  exact ((strictAntiOn_eulerLotkaReal hβ hK hR0).lt_iff_gt hr.1 h0).symm

private lemma integrableOn_cos_mul_exp_neg_mul {β K : ℝ → ℝ}
    (hβ : IsInfectivityKernel β) (hK : IsDurationPDF K) {r ω : ℝ}
    (hint : IntegrableOn (fun a ↦ Real.exp (-r * a) * effectiveKernel β K a) (Ioi 0)) :
    IntegrableOn
      (fun a ↦ Real.cos (ω * a) * Real.exp (-r * a) * effectiveKernel β K a) (Ioi 0) := by
  have hassoc :
      (fun a ↦ Real.cos (ω * a) * Real.exp (-r * a) * effectiveKernel β K a) =
      fun a ↦ Real.cos (ω * a) * (Real.exp (-r * a) * effectiveKernel β K a) := by ext a; ring
  rw [hassoc]
  refine hint.mono'
    (((Real.measurable_cos.comp (measurable_const.mul measurable_id)).aestronglyMeasurable).mul
      hint.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (effectiveKernel_nonneg hβ hK hs.out.le)]
  exact mul_le_of_le_one_left
    (mul_nonneg (Real.exp_nonneg _) (effectiveKernel_nonneg hβ hK hs.out.le))
    (Real.abs_cos_le_one _)

/-- Dominant root inequality: every complex root `λ` of the Euler--Lotka equation satisfies
`λ.re ≤ r`, where `r` is the real Malthusian parameter. -/
theorem IsMalthusianParam.re_le_of_eulerLotkaComplex_eq_one {β K : ℝ → ℝ}
    (hβ : IsInfectivityKernel β) (hK : IsDurationPDF K) (hR0 : 0 < basicReprodNum β K)
    {r : ℝ} (hr : IsMalthusianParam β K r) {lam : ℂ}
    (hlam_int : IntegrableOn (fun a ↦ Real.exp (-lam.re * a) * effectiveKernel β K a) (Ioi 0))
    (hlam : eulerLotkaComplex β K lam = 1) :
    lam.re ≤ r := by
  by_contra hgt; push Not at hgt
  have hF_lt : eulerLotkaReal β K lam.re < 1 := by
    rw [← hr.2]; exact strictAntiOn_eulerLotkaReal hβ hK hR0 hr.1 hlam_int hgt
  have hre : (eulerLotkaComplex β K lam).re = 1 := by rw [hlam]; simp
  rw [re_eulerLotkaComplex β K hlam_int] at hre
  have hle :
      ∫ a in Ioi 0, Real.cos (lam.im * a) * Real.exp (-lam.re * a) * effectiveKernel β K a ≤
        eulerLotkaReal β K lam.re := by
    rw [eulerLotkaReal_def]
    refine setIntegral_mono_on (integrableOn_cos_mul_exp_neg_mul hβ hK hlam_int)
      hlam_int measurableSet_Ioi fun a ha ↦ ?_
    calc Real.cos (lam.im * a) * Real.exp (-lam.re * a) * effectiveKernel β K a
        ≤ 1 * (Real.exp (-lam.re * a) * effectiveKernel β K a) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (Real.cos_le_one _)
            (mul_nonneg (Real.exp_nonneg _) (effectiveKernel_nonneg hβ hK (mem_Ioi.mp ha).le))
      _ = Real.exp (-lam.re * a) * effectiveKernel β K a := one_mul _
  linarith

/-- Strict dominant root inequality: any complex root `λ` of the Euler--Lotka equation for which
`a ↦ sin(λ.im * a) e^{-r a} A(a)` does not vanish a.e. on `(0, ∞)` satisfies `λ.re < r`. -/
theorem IsMalthusianParam.re_lt_of_eulerLotkaComplex_eq_one {β K : ℝ → ℝ}
    (hβ : IsInfectivityKernel β) (hK : IsDurationPDF K) (hR0 : 0 < basicReprodNum β K)
    {r : ℝ} (hr : IsMalthusianParam β K r) {lam : ℂ}
    (hlam_int : IntegrableOn (fun a ↦ Real.exp (-lam.re * a) * effectiveKernel β K a) (Ioi 0))
    (hlam : eulerLotkaComplex β K lam = 1)
    (hsin : ¬ (fun a ↦ Real.sin (lam.im * a) * Real.exp (-r * a) * effectiveKernel β K a)
      =ᵐ[volume.restrict (Ioi 0)] 0) :
    lam.re < r := by
  refine lt_of_le_of_ne (hr.re_le_of_eulerLotkaComplex_eq_one hβ hK hR0 hlam_int hlam) fun heq ↦ ?_
  have hre : (eulerLotkaComplex β K lam).re = 1 := by rw [hlam]; simp
  rw [re_eulerLotkaComplex β K hlam_int, heq] at hre
  have hcos_int := integrableOn_cos_mul_exp_neg_mul hβ hK (ω := lam.im) hr.1
  have hsub_eq :
      (fun a ↦ (1 - Real.cos (lam.im * a)) * (Real.exp (-r * a) * effectiveKernel β K a)) =
      fun a ↦ Real.exp (-r * a) * effectiveKernel β K a -
        Real.cos (lam.im * a) * Real.exp (-r * a) * effectiveKernel β K a := by ext a; ring
  have hdiff_zero :
      ∫ a in Ioi 0, (1 - Real.cos (lam.im * a)) *
        (Real.exp (-r * a) * effectiveKernel β K a) = 0 := by
    rw [hsub_eq, integral_sub hr.1 hcos_int, ← eulerLotkaReal_def, hr.2, hre, sub_self]
  have hdiff_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun a ↦ (1 - Real.cos (lam.im * a)) * (Real.exp (-r * a) * effectiveKernel β K a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
      (mul_nonneg (Real.exp_nonneg _) (effectiveKernel_nonneg hβ hK ha.out.le))
  have hae : (fun a ↦ (1 - Real.cos (lam.im * a)) * (Real.exp (-r * a) * effectiveKernel β K a))
      =ᵐ[volume.restrict (Ioi 0)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (by rw [hsub_eq]; exact hr.1.sub hcos_int)).mp
      hdiff_zero
  apply hsin
  filter_upwards [hae] with a ha
  dsimp only [Pi.zero_apply] at ha ⊢
  rcases mul_eq_zero.mp ha with hcos1 | hA0
  · have hcos : Real.cos (lam.im * a) = 1 := by linarith
    have hid := Real.sin_sq_add_cos_sq (lam.im * a)
    rw [hcos, one_pow] at hid
    have hsin0 : Real.sin (lam.im * a) = 0 := sq_eq_zero_iff.mp (by linarith)
    rw [hsin0, zero_mul, zero_mul]
  · rw [mul_assoc, hA0, mul_zero]

/-- Complex-valued linearised renewal operator around constant equilibrium incidence `xStar`. -/
def linearisedRenewalRHSComplex (β K : ℝ → ℝ) (xStar : ℝ) (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((-xStar * basicReprodNum β K : ℝ) : ℂ) *
    (∫ a in Ioi (0 : ℝ), x (t - a) * (survivalProb K a : ℂ)) +
  ((1 - xStar * meanDuration K : ℝ) : ℂ) *
    (∫ a in Ioi (0 : ℝ), (effectiveKernel β K a : ℂ) * x (t - a))

/-- Unfolding identity for `linearisedRenewalRHSComplex`. -/
theorem linearisedRenewalRHSComplex_def (β K : ℝ → ℝ) (xStar : ℝ) (x : ℝ → ℂ) (t : ℝ) :
    linearisedRenewalRHSComplex β K xStar x t =
      ((-xStar * basicReprodNum β K : ℝ) : ℂ) *
        (∫ a in Ioi (0 : ℝ), x (t - a) * (survivalProb K a : ℂ)) +
      ((1 - xStar * meanDuration K : ℝ) : ℂ) *
        (∫ a in Ioi (0 : ℝ), (effectiveKernel β K a : ℂ) * x (t - a)) := (rfl)

private lemma integral_complex_exp_shift_mul (f : ℝ → ℝ) (lam : ℂ) (t : ℝ) :
    ∫ a in Ioi (0 : ℝ), Complex.exp (lam * ((t - a : ℝ) : ℂ)) * (f a : ℂ) =
      Complex.exp (lam * (t : ℂ)) *
        ∫ a in Ioi (0 : ℝ), Complex.exp (-lam * (a : ℂ)) * (f a : ℂ) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
  rw [show Complex.exp (lam * ((t - a : ℝ) : ℂ)) =
    Complex.exp (lam * (t : ℂ)) * Complex.exp (-lam * (a : ℂ)) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring

private lemma integral_mul_complex_exp_shift (f : ℝ → ℝ) (lam : ℂ) (t : ℝ) :
    ∫ a in Ioi (0 : ℝ), (f a : ℂ) * Complex.exp (lam * ((t - a : ℝ) : ℂ)) =
      Complex.exp (lam * (t : ℂ)) *
        ∫ a in Ioi (0 : ℝ), Complex.exp (-lam * (a : ℂ)) * (f a : ℂ) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun a _ ↦ mul_comm _ _),
    integral_complex_exp_shift_mul]

private lemma complex_exp_eq_mul_iff (lam c : ℂ) :
    (∀ t : ℝ, Complex.exp (lam * (t : ℂ)) = Complex.exp (lam * (t : ℂ)) * c) ↔ c = 1 := by
  refine ⟨fun h ↦ ?_, fun hc t ↦ by rw [hc, mul_one]⟩
  have h0 := h (0 : ℝ); simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
  exact h0.symm

/-- Action of the complex DFE linearised renewal operator on `t ↦ Complex.exp (lam * t)`. -/
theorem linearisedRenewalRHSComplex_zero_exp (β K : ℝ → ℝ) (lam : ℂ) (t : ℝ) :
    linearisedRenewalRHSComplex β K 0 (fun s ↦ Complex.exp (lam * (s : ℂ))) t =
      Complex.exp (lam * (t : ℂ)) * eulerLotkaComplex β K lam := by
  rw [linearisedRenewalRHSComplex_def, eulerLotkaComplex_def]
  simp only [neg_zero, zero_mul, Complex.ofReal_zero, sub_zero, Complex.ofReal_one, one_mul,
    zero_add, integral_mul_complex_exp_shift]

/-- A complex exponential `t ↦ Complex.exp (lam * t)` solves the DFE linearised renewal equation if
and only if `lam` satisfies the complex Euler--Lotka equation `eulerLotkaComplex β K lam = 1`. -/
theorem linearisedRenewalRHSComplex_zero_exp_eq_iff (β K : ℝ → ℝ) (lam : ℂ) :
    (∀ t : ℝ, Complex.exp (lam * (t : ℂ)) =
      linearisedRenewalRHSComplex β K 0 (fun s ↦ Complex.exp (lam * (s : ℂ))) t) ↔
      eulerLotkaComplex β K lam = 1 := by
  simp_rw [linearisedRenewalRHSComplex_zero_exp]
  exact complex_exp_eq_mul_iff lam (eulerLotkaComplex β K lam)

/-- Characteristic function for the linearisation around the positive endemic equilibrium
(`main.tex`, Section 2.4):
`((1 - R₀) / ∫₀^∞ ℱ(s) ds) ∫₀^∞ e^{-λ a} ℱ(a) da + (1 / R₀) ∫₀^∞ e^{-λ a} β(a) ℱ(a) da`. -/
def endemicCharFunc (β K : ℝ → ℝ) (lam : ℂ) : ℂ :=
  (((1 - basicReprodNum β K) / meanDuration K : ℝ) : ℂ) *
    (∫ a in Ioi (0 : ℝ), Complex.exp (-lam * (a : ℂ)) * (survivalProb K a : ℂ)) +
  ((1 / basicReprodNum β K : ℝ) : ℂ) * eulerLotkaComplex β K lam

/-- Unfolding identity for `endemicCharFunc`. -/
theorem endemicCharFunc_def (β K : ℝ → ℝ) (lam : ℂ) :
    endemicCharFunc β K lam =
      (((1 - basicReprodNum β K) / meanDuration K : ℝ) : ℂ) *
        (∫ a in Ioi (0 : ℝ), Complex.exp (-lam * (a : ℂ)) * (survivalProb K a : ℂ)) +
      ((1 / basicReprodNum β K : ℝ) : ℂ) * eulerLotkaComplex β K lam := (rfl)

/-- Action of the complex EE linearised renewal operator on `t ↦ Complex.exp (lam * t)`. -/
theorem linearisedRenewalRHSComplex_endemicIncidence_exp {β K : ℝ → ℝ}
    (hτ : 0 < meanDuration K) (hR0 : 1 < basicReprodNum β K) (lam : ℂ) (t : ℝ) :
    linearisedRenewalRHSComplex β K (endemicIncidence β K)
        (fun s ↦ Complex.exp (lam * (s : ℂ))) t =
      Complex.exp (lam * (t : ℂ)) * endemicCharFunc β K lam := by
  rw [linearisedRenewalRHSComplex_def, endemicIncidence_def, endemicCharFunc_def,
    eulerLotkaComplex_def]
  have hR0ne : basicReprodNum β K ≠ 0 := (zero_lt_one.trans hR0).ne'
  have hc1 : -((1 - 1 / basicReprodNum β K) / meanDuration K) * basicReprodNum β K =
      (1 - basicReprodNum β K) / meanDuration K := by field_simp [hτ.ne', hR0ne]; ring
  have hc2 : 1 - (1 - 1 / basicReprodNum β K) / meanDuration K * meanDuration K =
      1 / basicReprodNum β K := by field_simp [hτ.ne', hR0ne]; ring
  rw [hc1, hc2, integral_complex_exp_shift_mul, integral_mul_complex_exp_shift]
  ring

/-- A complex exponential `t ↦ Complex.exp (lam * t)` solves the EE linearised renewal equation if
and only if `lam` satisfies the EE characteristic equation `endemicCharFunc β K lam = 1`. -/
theorem linearisedRenewalRHSComplex_endemicIncidence_exp_eq_iff {β K : ℝ → ℝ}
    (hτ : 0 < meanDuration K) (hR0 : 1 < basicReprodNum β K) (lam : ℂ) :
    (∀ t : ℝ, Complex.exp (lam * (t : ℂ)) =
      linearisedRenewalRHSComplex β K (endemicIncidence β K)
        (fun s ↦ Complex.exp (lam * (s : ℂ))) t) ↔
      endemicCharFunc β K lam = 1 := by
  simp_rw [linearisedRenewalRHSComplex_endemicIncidence_exp hτ hR0]
  exact complex_exp_eq_mul_iff lam (endemicCharFunc β K lam)

end Papers.arxiv_2511_09196
