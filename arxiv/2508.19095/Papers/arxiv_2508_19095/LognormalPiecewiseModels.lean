module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, Armin Mohammadioroojeh,
   "Approximating functions on ${\mathbb R}^+$ by exponential sums", arXiv:2508.19095,
   https://arxiv.org/abs/2508.19095, DOI: https://doi.org/10.1016/j.cam.2026.117756. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19095.ExponentialSumLaplace
public import Papers.arxiv_2508_19095.TakahasiMoriQuadrature
public import TauCeti.Probability.Distributions.LogNormal.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lognormal Survival Workaround, Piecewise Benchmarks, and CDF Laplace Inversion

This module formalizes the lognormal survival-function reformulation, the piecewise-smooth hockey
stick and unit step benchmarks, and cumulative distribution function approximation via Laplace
transforms in Sections 3.4 and 3.5 of Alexey Kuznetsov and Armin Mohammadioroojeh, *Approximating
functions on $\mathbb{R}^+$ by exponential sums* (`arXiv:2508.19095v2`), proved under standard Lean
axioms:
1. The lognormal density `LaplaceTransform.lognormalPdf`, canonical identification with
   `TauCeti.Probability.logNormalPDFReal` (`LaplaceTransform.lognormalPdf_eq_logNormalPDFReal`),
   unit normalization on $(0, \infty)$, $C^\infty$ smoothness (`ContDiffOn ℝ ∞`), vanishing of all
   right-hand derivatives at $0^+$
   (`LaplaceTransform.tendsto_iteratedDeriv_lognormalPdf_nhdsGT_zero`), the complementary survival
   function `LaplaceTransform.lognormalSurvival` and its identification with $1 - \mathrm{cdf}$ of
   `TauCeti.Probability.logNormalMeasure`
   (`LaplaceTransform.lognormalSurvival_eq_one_sub_cdf`), its all-orders flat asymptotic
   $f(x) - 1 = O(x^n)$ as $x \to 0^+$, the differentiated exponential sum
   `LaplaceTransform.derivExpSumApprox`, the integration-by-parts Laplace identity
   `LaplaceTransform.realLaplace_lognormalSurvival`, and Takahasi–Mori quadrature summability.
2. The hockey stick function `LaplaceTransform.hockeyStick`, unit step function
   `LaplaceTransform.unitStep`, their exact closed-form Laplace transforms, and cumulative
   distribution function approximation of nonnegative random variables via
   `LaplaceTransform.rvLaplace` (`LaplaceTransform.norm_prob_le_sub_sum_rvLaplace_le`).

## Main declarations

- `LaplaceTransform.lognormalPdf`, `LaplaceTransform.lognormalPdf_eq_logNormalPDFReal`,
  `LaplaceTransform.integral_lognormalPdf_Ioi`, `LaplaceTransform.contDiffOn_lognormalPdf_Ioi`,
  `LaplaceTransform.tendsto_iteratedDeriv_lognormalPdf_nhdsGT_zero`,
  `LaplaceTransform.lognormalSurvival`, `LaplaceTransform.lognormalSurvival_eq_one_sub_cdf`,
  `LaplaceTransform.isBigO_lognormalSurvival_sub_one`, `LaplaceTransform.derivExpSumApprox`,
  `LaplaceTransform.realLaplace_lognormalSurvival`,
  `LaplaceTransform.summable_norm_takahasiMoriTerm_lognormalPdf`
- `LaplaceTransform.hockeyStick`, `LaplaceTransform.realLaplace_hockeyStick`,
  `LaplaceTransform.unitStep`, `LaplaceTransform.realLaplace_unitStep`,
  `LaplaceTransform.rvLaplace`, `LaplaceTransform.norm_prob_le_sub_sum_rvLaplace_le`

## Source correspondence

- `revised_version.tex`, Section 3.4
  (`\label{subsection_Lognormal}`, `\label{tilde_phi}`, `\label{xi_j_lognormal}`,
  `\label{F_in_terms_of_G}`): `LaplaceTransform.lognormalPdf`,
  `LaplaceTransform.lognormalPdf_eq_logNormalPDFReal`,
  `LaplaceTransform.integral_lognormalPdf_Ioi`, `LaplaceTransform.contDiffOn_lognormalPdf_Ioi`,
  `LaplaceTransform.tendsto_iteratedDeriv_lognormalPdf_nhdsGT_zero`,
  `LaplaceTransform.lognormalSurvival`, `LaplaceTransform.lognormalSurvival_eq_one_sub_cdf`,
  `LaplaceTransform.hasDerivAt_lognormalSurvival`,
  `LaplaceTransform.isBigO_lognormalSurvival_sub_one`, `LaplaceTransform.derivExpSumApprox`,
  `LaplaceTransform.derivExpSumApprox_eq_neg_deriv_expSum`,
  `LaplaceTransform.realLaplace_lognormalSurvival`,
  `LaplaceTransform.summable_norm_takahasiMoriTerm_lognormalPdf`.
- `revised_version.tex`, Section 3.5
  (`\label{subsection_hockeystick}`): `LaplaceTransform.hockeyStick`,
  `LaplaceTransform.realLaplace_hockeyStick`, `LaplaceTransform.unitStep`,
  `LaplaceTransform.hasDerivAt_hockeyStick_of_mem_union`, `LaplaceTransform.realLaplace_unitStep`,
  `LaplaceTransform.rvLaplace`, `LaplaceTransform.prob_le_eq_integral_unitStep`,
  `LaplaceTransform.integral_expSum_div_eq_sum_rvLaplace`,
  `LaplaceTransform.norm_prob_le_sub_sum_rvLaplace_le`.
-/

public section

namespace Papers.arxiv_2508_19095

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff ENNReal NNReal Topology Polynomial

namespace LaplaceTransform

open _root_.LaplaceTransform

/-! ### 1. Section 3.4: Lognormal Density and Survival-Function Workaround -/

section LognormalModel

/-- Probability density function of the lognormal distribution with scale parameter $\sigma$:
$g_\sigma(x) = \frac{1}{x \sigma \sqrt{2\pi}} \exp\bigl(-\frac{(\ln x)^2}{2\sigma^2}\bigr)$ for
$x > 0$, extended by $0$ on $(-\infty, 0]$. -/
noncomputable def lognormalPdf (σ x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else 1 / (x * σ * Real.sqrt (2 * Real.pi)) * Real.exp (-(Real.log x) ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `LaplaceTransform.lognormalPdf`. -/
lemma lognormalPdf_def (σ x : ℝ) :
    lognormalPdf σ x =
      if x ≤ 0 then 0
      else 1 / (x * σ * Real.sqrt (2 * Real.pi)) *
        Real.exp (-(Real.log x) ^ 2 / (2 * σ ^ 2)) := by rfl

lemma lognormalPdf_of_nonpos (σ : ℝ) {x : ℝ} (hx : x ≤ 0) : lognormalPdf σ x = 0 := by
  simp [lognormalPdf_def, hx]

lemma lognormalPdf_of_pos (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    lognormalPdf σ x =
      1 / (x * σ * Real.sqrt (2 * Real.pi)) * Real.exp (-(Real.log x) ^ 2 / (2 * σ ^ 2)) := by
  rw [lognormalPdf_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

@[simp, grind =]
lemma lognormalPdf_zero (σ : ℝ) : lognormalPdf σ 0 = 0 := by simp [lognormalPdf_def]

/-- For $\sigma > 0$, `lognormalPdf σ` agrees everywhere on $\mathbb{R}$ with the canonical
lognormal probability density `TauCeti.Probability.logNormalPDFReal` of log-mean $0$ and
log-variance $\sigma^2$. -/
theorem lognormalPdf_eq_logNormalPDFReal {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    lognormalPdf σ x = TauCeti.Probability.logNormalPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  change lognormalPdf σ x = TauCeti.Probability.logNormalPDFReal 0 v x
  clear_value v
  rcases le_or_gt x 0 with hx | hx
  · rw [lognormalPdf_of_nonpos σ hx, TauCeti.Probability.logNormalPDFReal_of_nonpos hx]
  · rw [lognormalPdf_of_pos σ hx, TauCeti.Probability.logNormalPDFReal_of_pos hx, hv_coe]
    simp only [sub_zero, one_div]
    rw [Real.sqrt_mul Real.two_pi_pos.le (σ ^ 2), Real.sqrt_sq hσ.le]
    congr 1; congr 1; ring

/-- For $\sigma > 0$ and $x > 0$, `lognormalPdf σ x` is strictly positive. -/
theorem lognormalPdf_pos {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) : 0 < lognormalPdf σ x := by
  rw [lognormalPdf_of_pos σ hx]; positivity

/-- For $\sigma > 0$, `lognormalPdf σ` is nonnegative everywhere on $\mathbb{R}$. -/
theorem lognormalPdf_nonneg {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 ≤ lognormalPdf σ x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [lognormalPdf_of_nonpos σ hx]
  · exact (lognormalPdf_pos hσ hx).le

/-- For $\sigma > 0$, `lognormalPdf σ` is integrable on $(0, \infty)$. -/
theorem integrableOn_lognormalPdf_Ioi {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (lognormalPdf σ) (Ioi 0) volume := by
  rw [← integrable_comp_exp]
  have heq : (fun u : ℝ ↦ Real.exp u • lognormalPdf σ (Real.exp u)) =
      fun u : ℝ ↦ (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / (2 * σ ^ 2)) * u ^ 2) := by
    ext u; rw [smul_eq_mul, lognormalPdf_of_pos σ (Real.exp_pos u), Real.log_exp]
    field_simp [(Real.exp_pos u).ne', hσ.ne', (Real.sqrt_pos.mpr Real.two_pi_pos).ne']
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

/-- Normalization $\int_0^\infty g_\sigma(x)\,\mathrm{d}x = 1$ of `lognormalPdf σ` for
$\sigma > 0$. -/
theorem integral_lognormalPdf_Ioi {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in Ioi (0 : ℝ), lognormalPdf σ x = 1 := by
  rw [← integral_comp_exp]
  have heq : (fun u : ℝ ↦ Real.exp u • lognormalPdf σ (Real.exp u)) =
      fun u : ℝ ↦ (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / (2 * σ ^ 2)) * u ^ 2) := by
    ext u; rw [smul_eq_mul, lognormalPdf_of_pos σ (Real.exp_pos u), Real.log_exp]
    field_simp [(Real.exp_pos u).ne', hσ.ne', (Real.sqrt_pos.mpr Real.two_pi_pos).ne']
  rw [heq, integral_const_mul, integral_gaussian,
    show Real.pi / (1 / (2 * σ ^ 2)) = σ ^ 2 * (2 * Real.pi) by field_simp [hσ.ne'],
    Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr Real.two_pi_pos).ne']

private lemma integrableOn_and_integral_mul_lognormalPdf_Ioi {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun y : ℝ ↦ y * lognormalPdf σ y) (Ioi 0) volume ∧
      ∫ y in Ioi (0 : ℝ), y * lognormalPdf σ y = Real.exp (σ ^ 2 / 2) := by
  let f : ℝ → ℝ := fun y ↦ y * lognormalPdf σ y
  have heq : (fun u : ℝ ↦ Real.exp u • f (Real.exp u)) =
      fun u : ℝ ↦ Real.exp (σ ^ 2 / 2) * (σ * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(1 / (2 * σ ^ 2)) * (u - σ ^ 2) ^ 2) := by
    ext u; rw [smul_eq_mul]; dsimp [f]
    rw [lognormalPdf_of_pos σ (Real.exp_pos u), Real.log_exp]
    have hmul : Real.exp u * (Real.exp u *
        (1 / (Real.exp u * σ * Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / (2 * σ ^ 2)))) =
        (σ * Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp u * Real.exp (-u ^ 2 / (2 * σ ^ 2))) := by
      field_simp [(Real.exp_pos u).ne', hσ.ne', (Real.sqrt_pos.mpr Real.two_pi_pos).ne']
    rw [hmul, ← Real.exp_add, show u + -u ^ 2 / (2 * σ ^ 2) =
      σ ^ 2 / 2 + -(1 / (2 * σ ^ 2)) * (u - σ ^ 2) ^ 2 by field_simp [hσ.ne']; ring, Real.exp_add]
    ring
  have hgauss : Integrable (fun u : ℝ ↦ Real.exp (-(1 / (2 * σ ^ 2)) * (u - σ ^ 2) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right (σ ^ 2)
  refine ⟨(integrable_comp_exp f).mp (heq ▸ hgauss.const_mul _), ?_⟩
  rw [← integral_comp_exp f, heq, integral_const_mul,
    integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-(1 / (2 * σ ^ 2)) * v ^ 2)) (σ ^ 2),
    integral_gaussian,
    show Real.pi / (1 / (2 * σ ^ 2)) = σ ^ 2 * (2 * Real.pi) by field_simp [hσ.ne'],
    Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr Real.two_pi_pos).ne']

/-- `lognormalPdf σ` is $C^\infty$ smooth on the open half-line $(0, \infty)$ for $\sigma > 0$. -/
theorem contDiffOn_lognormalPdf_Ioi {σ : ℝ} (hσ : 0 < σ) :
    ContDiffOn ℝ ∞ (lognormalPdf σ) (Ioi 0) := by
  have hlog : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
    (Real.contDiffOn_log.of_le le_top).mono fun x hx ↦ (mem_Ioi.mp hx).ne'
  have hden : ∀ x ∈ Ioi (0 : ℝ), x * σ * Real.sqrt (2 * Real.pi) ≠ 0 := fun x hx ↦
    mul_ne_zero (mul_ne_zero (mem_Ioi.mp hx).ne' hσ.ne')
      (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have hpre : ContDiffOn ℝ ∞
      (fun x : ℝ ↦ 1 / (x * σ * Real.sqrt (2 * Real.pi))) (Ioi 0) :=
    contDiffOn_const.div ((contDiffOn_id.mul contDiffOn_const).mul contDiffOn_const) hden
  have hexp : ContDiffOn ℝ ∞
      (fun x : ℝ ↦ Real.exp (-(Real.log x) ^ 2 / (2 * σ ^ 2))) (Ioi 0) :=
    Real.contDiff_exp.comp_contDiffOn (((hlog.pow 2).neg).div_const (2 * σ ^ 2))
  exact (hpre.mul hexp).congr fun x hx ↦ lognormalPdf_of_pos σ hx

private noncomputable def lognormalDerivPoly (σ : ℝ) : ℕ → ℝ[X]
  | 0 => Polynomial.C ((σ * Real.sqrt (2 * Real.pi))⁻¹)
  | j + 1 =>
      Polynomial.C (-(j + 1 : ℝ)) * lognormalDerivPoly σ j +
        (lognormalDerivPoly σ j).derivative -
        Polynomial.C ((σ ^ 2)⁻¹) * Polynomial.X * lognormalDerivPoly σ j

private lemma hasDerivAt_lognormalMode (σ : ℝ) (j : ℕ) (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ ↦ (y⁻¹) ^ (j + 1) * P.eval (Real.log y) *
        Real.exp (-(Real.log y) ^ 2 / (2 * σ ^ 2)))
      ((x⁻¹) ^ (j + 2) *
        (Polynomial.C (-(j + 1 : ℝ)) * P + P.derivative -
          Polynomial.C ((σ ^ 2)⁻¹) * Polynomial.X * P).eval (Real.log x) *
        Real.exp (-(Real.log x) ^ 2 / (2 * σ ^ 2))) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x⁻¹ ^ 2)) x := by
    convert hasDerivAt_inv hx0 using 1
    rw [inv_pow]
  have hpow : HasDerivAt (fun y : ℝ ↦ (y⁻¹) ^ (j + 1))
      (((j + 1 : ℕ) : ℝ) * (x⁻¹) ^ j * -(x⁻¹ ^ 2)) x := hinv.pow (j + 1)
  have hpoly : HasDerivAt (fun y : ℝ ↦ P.eval (Real.log y))
      (P.derivative.eval (Real.log x) * x⁻¹) x :=
    (P.hasDerivAt (Real.log x)).comp x (Real.hasDerivAt_log hx0)
  have hexp_arg : HasDerivAt (fun y : ℝ ↦ -(Real.log y) ^ 2 / (2 * σ ^ 2))
      (-((σ ^ 2)⁻¹ * Real.log x * x⁻¹)) x := by
    have hsq : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ 2) (2 * Real.log x * x⁻¹) x := by
      convert (Real.hasDerivAt_log hx0).pow 2 using 1; ring
    have hdiv := hsq.fun_neg.mul_const (2 * σ ^ 2)⁻¹
    convert hdiv using 1
    · ext y; rw [div_eq_mul_inv]
    · rw [mul_inv]; ring
  have hexp := hexp_arg.exp
  convert (hpow.fun_mul hpoly).fun_mul hexp using 1
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Nat.cast_add, Nat.cast_one]
  ring

private lemma iteratedDeriv_lognormalPdf_eq_of_pos (σ : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (lognormalPdf σ) x =
      (x⁻¹) ^ (j + 1) * (lognormalDerivPoly σ j).eval (Real.log x) *
        Real.exp (-(Real.log x) ^ 2 / (2 * σ ^ 2)) := by
  induction j generalizing x with
  | zero =>
      rw [iteratedDeriv_zero, lognormalPdf_of_pos σ hx, lognormalDerivPoly]
      simp only [Polynomial.eval_C, one_div, mul_inv]; ring
  | succ j ih =>
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j (lognormalPdf σ) =ᶠ[𝓝 x]
          fun y : ℝ ↦ (y⁻¹) ^ (j + 1) * (lognormalDerivPoly σ j).eval (Real.log y) *
            Real.exp (-(Real.log y) ^ 2 / (2 * σ ^ 2)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy; exact ih hy
      rw [hev.deriv_eq, lognormalDerivPoly, (hasDerivAt_lognormalMode σ j _ hx).deriv]

private lemma tendsto_poly_mul_exp_quad_atTop {σ : ℝ} (hσ : 0 < σ) (a : ℝ) (P : ℝ[X]) :
    Tendsto (fun t : ℝ ↦ P.eval (-t) * Real.exp (a * t - t ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add, add_mul, add_zero] using hp.add hq
  | monomial m c =>
      have hpow0 : Tendsto (fun t : ℝ ↦ t ^ m * Real.exp (a * t - t ^ 2 / (2 * σ ^ 2)))
          atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m) ?_ ?_
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact mul_nonneg (pow_nonneg ht m) (Real.exp_nonneg _)
        · filter_upwards [eventually_ge_atTop (max 0 (2 * σ ^ 2 * (|a| + 1)))] with t ht
          have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
          have h2s : 0 < 2 * σ ^ 2 := by positivity
          have hdiv : |a| + 1 ≤ t / (2 * σ ^ 2) :=
            (le_div_iff₀' h2s).mpr ((le_max_right _ _).trans ht)
          have hfac : a * t - t ^ 2 / (2 * σ ^ 2) = t * (a - t / (2 * σ ^ 2)) := by
            field_simp [h2s.ne']
          have hmul := mul_le_mul_of_nonneg_left (by linarith [le_abs_self a] :
            a - t / (2 * σ ^ 2) ≤ -1) ht0
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg ht0 m)
      have heq : (fun t : ℝ ↦ (Polynomial.monomial m c).eval (-t) *
          Real.exp (a * t - t ^ 2 / (2 * σ ^ 2))) =
          fun t : ℝ ↦ (c * (-1 : ℝ) ^ m) * (t ^ m * Real.exp (a * t - t ^ 2 / (2 * σ ^ 2))) := by
        ext t; rw [Polynomial.eval_monomial, neg_eq_neg_one_mul t, mul_pow]; ring
      rw [heq]; simpa using hpow0.const_mul (c * (-1 : ℝ) ^ m)

/-- All right-hand iterated derivatives $g_\sigma^{(j)}(x)$ of `lognormalPdf σ` ($\sigma > 0$)
vanish as $x \to 0^+$. -/
theorem tendsto_iteratedDeriv_lognormalPdf_nhdsGT_zero {σ : ℝ} {j : ℕ} (hσ : 0 < σ) :
    Tendsto (iteratedDeriv j (lognormalPdf σ)) (𝓝[>] 0) (𝓝 0) := by
  have ht_top : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine ((tendsto_poly_mul_exp_quad_atTop hσ ((j + 1 : ℕ) : ℝ)
    (lognormalDerivPoly σ j)).comp ht_top).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  dsimp only [Function.comp_apply]
  rw [iteratedDeriv_lognormalPdf_eq_of_pos σ j hx0, neg_neg, neg_sq]
  have hinv_pow : (x⁻¹) ^ (j + 1) = Real.exp (((j + 1 : ℕ) : ℝ) * (-Real.log x)) := by
    rw [show x⁻¹ = Real.exp (-Real.log x) by rw [Real.exp_neg, Real.exp_log hx0],
      ← Real.exp_nat_mul]
  rw [hinv_pow, sub_eq_add_neg, Real.exp_add, neg_div]; ring

/-- In particular, `lognormalPdf σ x → 0` as $x \to 0^+$ ($\xi_0 = g_\sigma(0^+) = 0$). -/
theorem tendsto_lognormalPdf_nhdsGT_zero {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (lognormalPdf σ) (𝓝[>] 0) (𝓝 0) := by
  simpa using tendsto_iteratedDeriv_lognormalPdf_nhdsGT_zero (j := 0) hσ

private lemma continuous_lognormalPdf {σ : ℝ} (hσ : 0 < σ) : Continuous (lognormalPdf σ) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).continuousAt.congr ?_
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    exact (lognormalPdf_of_nonpos σ (mem_Iio.mp hy).le).symm
  · rw [continuousAt_iff_continuous_left'_right']
    refine ⟨(continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).continuousWithinAt.congr
      (fun y hy ↦ lognormalPdf_of_nonpos σ (mem_Iio.mp hy).le) (lognormalPdf_zero σ), ?_⟩
    rw [ContinuousWithinAt, lognormalPdf_zero]
    exact tendsto_lognormalPdf_nhdsGT_zero hσ
  · exact (contDiffOn_lognormalPdf_Ioi hσ).continuousOn.continuousAt (isOpen_Ioi.mem_nhds hx)

private lemma integrable_lognormalPdf {σ : ℝ} (hσ : 0 < σ) :
    Integrable (lognormalPdf σ) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨integrableOn_zero.congr_fun (fun x hx ↦ (lognormalPdf_of_nonpos σ hx).symm)
    measurableSet_Iic, integrableOn_lognormalPdf_Ioi hσ⟩

/-- Complementary survival function $f(x) = \int_x^\infty g_\sigma(y)\,\mathrm{d}y$ of the
lognormal distribution. -/
noncomputable def lognormalSurvival (σ x : ℝ) : ℝ := ∫ y in Ioi x, lognormalPdf σ y

/-- Definitional unfolding of `LaplaceTransform.lognormalSurvival`. -/
lemma lognormalSurvival_def (σ x : ℝ) :
    lognormalSurvival σ x = ∫ y in Ioi x, lognormalPdf σ y := by rfl

/-- For $\sigma > 0$, `lognormalSurvival σ 0 = 1`. -/
theorem lognormalSurvival_zero {σ : ℝ} (hσ : 0 < σ) : lognormalSurvival σ 0 = 1 := by
  exact integral_lognormalPdf_Ioi hσ

/-- For $\sigma > 0$, `lognormalSurvival σ x` equals $1 - F_\sigma(x)$, where $F_\sigma$ is the
cumulative distribution function `ProbabilityTheory.cdf` of the canonical lognormal law
`TauCeti.Probability.logNormalMeasure` with log-mean $0$ and log-variance $\sigma^2$. -/
theorem lognormalSurvival_eq_one_sub_cdf {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    lognormalSurvival σ x =
      1 - ProbabilityTheory.cdf
        (TauCeti.Probability.logNormalMeasure 0 ⟨σ ^ 2, sq_nonneg σ⟩) x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hv_pdf : ∀ y, TauCeti.Probability.logNormalPDFReal 0 v y = lognormalPdf σ y :=
    fun y ↦ (lognormalPdf_eq_logNormalPDFReal hσ y).symm
  change lognormalSurvival σ x =
    1 - ProbabilityTheory.cdf (TauCeti.Probability.logNormalMeasure 0 v) x
  clear_value v
  have hv : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv_coe]
    exact pow_ne_zero 2 hσ.ne'
  rw [ProbabilityTheory.cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic,
    TauCeti.Probability.logNormalMeasure_eq_withDensity 0 hv,
    MeasureTheory.withDensity_real_apply_eq_integral
      (TauCeti.Probability.measurable_logNormalPDF 0 v).aemeasurable.restrict
      (Filter.Eventually.of_forall fun y _ ↦ by
        rw [TauCeti.Probability.logNormalPDF_eq_ofReal]
        exact ENNReal.ofReal_lt_top)
      measurableSet_Ioi.nullMeasurableSet,
    lognormalSurvival_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [TauCeti.Probability.toReal_logNormalPDF, hv_pdf]

private lemma lognormalSurvival_eq_one_sub_intervalIntegral {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    lognormalSurvival σ x = 1 - ∫ y in (0 : ℝ)..x, lognormalPdf σ y := by
  have hint := integrable_lognormalPdf hσ
  rcases le_total 0 x with hx | hx
  · have hsplit : ∫ y in Ioi (0 : ℝ), lognormalPdf σ y =
        (∫ y in Ioc (0 : ℝ) x, lognormalPdf σ y) + ∫ y in Ioi x, lognormalPdf σ y := by
      rw [← Ioc_union_Ioi_eq_Ioi hx,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint.integrableOn hint.integrableOn]
    rw [integral_lognormalPdf_Ioi hσ] at hsplit
    rw [lognormalSurvival_def, intervalIntegral.integral_of_le hx]; linarith
  · have hzero_seg : ∫ y in Ioc x 0, lognormalPdf σ y = 0 :=
      (setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ lognormalPdf_of_nonpos σ hy.2).trans
        (integral_zero _ _)
    rw [lognormalSurvival_def, ← Ioc_union_Ioi_eq_Ioi hx,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn,
      hzero_seg, zero_add, integral_lognormalPdf_Ioi hσ, intervalIntegral.integral_symm,
      intervalIntegral.integral_of_le hx, hzero_seg, neg_zero, sub_zero]

/-- For $\sigma > 0$, `lognormalSurvival σ` is differentiable everywhere with derivative
$f'(x) = -g_\sigma(x)$ (in particular on $(0, \infty)$). -/
theorem hasDerivAt_lognormalSurvival {σ x : ℝ} (hσ : 0 < σ) :
    HasDerivAt (lognormalSurvival σ) (-lognormalPdf σ x) x := by
  have hcont := continuous_lognormalPdf hσ
  rw [show lognormalSurvival σ = fun t : ℝ ↦ 1 - ∫ y in (0 : ℝ)..t, lognormalPdf σ y from
    funext (lognormalSurvival_eq_one_sub_intervalIntegral hσ)]
  simpa using (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt).const_sub 1

private lemma lognormalSurvival_nonneg {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 ≤ lognormalSurvival σ x :=
  setIntegral_nonneg measurableSet_Ioi fun y _ ↦ lognormalPdf_nonneg hσ y

private lemma tendsto_lognormalSurvival_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (lognormalSurvival σ) atTop (𝓝 0) := by
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_lognormalPdf_Ioi hσ) tendsto_id
  rw [integral_lognormalPdf_Ioi hσ] at hlim
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  rw [sub_self] at hsub
  exact hsub.congr fun x ↦ (lognormalSurvival_eq_one_sub_intervalIntegral hσ x).symm

/-- For $\sigma > 0$, `lognormalSurvival σ` is integrable on $(0, \infty)$ with integral
$\int_0^\infty f(x)\,\mathrm{d}x = \mathrm{e}^{\sigma^2 / 2}$. -/
theorem integrableOn_and_integral_lognormalSurvival_Ioi {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (lognormalSurvival σ) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), lognormalSurvival σ x = Real.exp (σ ^ 2 / 2) := by
  obtain ⟨hmom_int, hmom_val⟩ := integrableOn_and_integral_mul_lognormalPdf_Ioi hσ
  have hcont_yg : Continuous (fun y : ℝ ↦ y * lognormalPdf σ y) :=
    continuous_id.mul (continuous_lognormalPdf hσ)
  let H : ℝ → ℝ := fun x ↦ x * lognormalSurvival σ x + ∫ y in (0 : ℝ)..x, y * lognormalPdf σ y
  have hH0 : H 0 = 0 := by simp [H]
  have hH_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt H (lognormalSurvival σ x) x := fun x _ ↦ by
    have hd1 := (hasDerivAt_id' x).fun_mul (hasDerivAt_lognormalSurvival hσ)
    have hd2 := intervalIntegral.integral_hasDerivAt_right (hcont_yg.intervalIntegrable 0 x)
      (hcont_yg.stronglyMeasurableAtFilter volume (𝓝 x)) hcont_yg.continuousAt
    convert hd1.fun_add hd2 using 1; ring
  have hH_lim : Tendsto H atTop (𝓝 (Real.exp (σ ^ 2 / 2))) := by
    have h2 : Tendsto (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, y * lognormalPdf σ y) atTop
        (𝓝 (Real.exp (σ ^ 2 / 2))) :=
      hmom_val ▸ intervalIntegral_tendsto_integral_Ioi 0 hmom_int tendsto_id
    have htail0 : Tendsto (fun x : ℝ ↦ ∫ y in Ioi x, y * lognormalPdf σ y) atTop (𝓝 0) := by
      have heq_ev : (fun x : ℝ ↦ ∫ y in Ioi x, y * lognormalPdf σ y) =ᶠ[atTop]
          fun x : ℝ ↦ Real.exp (σ ^ 2 / 2) - ∫ y in (0 : ℝ)..x, y * lognormalPdf σ y := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        have hsp : ∫ y in Ioi (0 : ℝ), y * lognormalPdf σ y =
            (∫ y in Ioc (0 : ℝ) x, y * lognormalPdf σ y) +
              ∫ y in Ioi x, y * lognormalPdf σ y := by
          rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
            measurableSet_Ioi (hmom_int.mono_set Ioc_subset_Ioi_self)
            (hmom_int.mono_set (Ioi_subset_Ioi hx))]
        rw [hmom_val] at hsp; rw [intervalIntegral.integral_of_le hx]; linarith
      have hsub := (tendsto_const_nhds (x := Real.exp (σ ^ 2 / 2))).sub h2
      rw [sub_self] at hsub; exact hsub.congr' heq_ev.symm
    have h1 : Tendsto (fun x : ℝ ↦ x * lognormalSurvival σ x) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail0 ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        exact mul_nonneg hx (lognormalSurvival_nonneg hσ x)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [lognormalSurvival_def, ← integral_const_mul]
        exact setIntegral_mono_on
          (((integrableOn_lognormalPdf_Ioi hσ).mono_set (Ioi_subset_Ioi hx.le)).const_mul x)
          (hmom_int.mono_set (Ioi_subset_Ioi hx.le)) measurableSet_Ioi fun y hy ↦
          mul_le_mul_of_nonneg_right (mem_Ioi.mp hy).le (lognormalPdf_nonneg hσ y)
    simpa [H, zero_add] using h1.add h2
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hH_deriv
      (fun x _ ↦ lognormalSurvival_nonneg hσ x) hH_lim, ?_⟩
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ)) hH_deriv
    (fun x _ ↦ lognormalSurvival_nonneg hσ x) hH_lim
  rwa [hH0, sub_zero] at hint

/-- For $\sigma > 0$, `lognormalSurvival σ` is integrable on $(0, \infty)$. -/
theorem integrableOn_lognormalSurvival_Ioi {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (lognormalSurvival σ) (Ioi 0) volume :=
  (integrableOn_and_integral_lognormalSurvival_Ioi hσ).1

/-- For $\sigma > 0$, $\int_0^\infty f(x)\,\mathrm{d}x = \mathrm{e}^{\sigma^2 / 2}$ for the
lognormal survival function. -/
theorem integral_lognormalSurvival_Ioi {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in Ioi (0 : ℝ), lognormalSurvival σ x = Real.exp (σ ^ 2 / 2) :=
  (integrableOn_and_integral_lognormalSurvival_Ioi hσ).2

/-- All-orders flat asymptotic $f(x) - 1 = O(x^n)$ as $x \to 0^+$ ($\xi_0 = 1$ and $\xi_j = 0$ for
all $j \ge 1$) for the lognormal survival function ($\sigma > 0$). -/
theorem isBigO_lognormalSurvival_sub_one {σ : ℝ} {n : ℕ} (hσ : 0 < σ) :
    (fun x : ℝ ↦ lognormalSurvival σ x - 1) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ n) := by
  have ht_top : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hlim0 : Tendsto (fun x : ℝ ↦ (x⁻¹) ^ n * lognormalPdf σ x) (𝓝[>] 0) (𝓝 0) := by
    refine ((tendsto_poly_mul_exp_quad_atTop hσ ((n + 1 : ℕ) : ℝ)
      (Polynomial.C ((σ * Real.sqrt (2 * Real.pi))⁻¹))).comp ht_top).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    dsimp only [Function.comp_apply]
    rw [lognormalPdf_of_pos σ hx0, Polynomial.eval_C, neg_sq]
    have hinv_pow : Real.exp (((n + 1 : ℕ) : ℝ) * (-Real.log x)) = (x⁻¹) ^ n * x⁻¹ := by
      rw [show x⁻¹ = Real.exp (-Real.log x) by rw [Real.exp_neg, Real.exp_log hx0],
        ← pow_succ, ← Real.exp_nat_mul]
    simp only [one_div, mul_inv]
    rw [sub_eq_add_neg, Real.exp_add, hinv_pow, neg_div]
    ring
  obtain ⟨δ, hδ, hbound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim0 1 zero_lt_one
  rw [isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ zero_lt_one)] with x ⟨hx0, hx_lt⟩
  have hx_δ : x < δ := hx_lt.trans_le (min_le_left _ _)
  have hx_1 : x ≤ 1 := (hx_lt.trans_le (min_le_right _ _)).le
  have hg_le : ∀ y ∈ Ioc (0 : ℝ) x, lognormalPdf σ y ≤ x ^ n := fun y ⟨hy0, hyx⟩ ↦ by
    have hy_δ : dist y 0 < δ := by rw [Real.dist_0_eq_abs, abs_of_pos hy0]; exact hyx.trans_lt hx_δ
    have hy_bd := hbound hy0 hy_δ
    rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hy0.le) n)
      (lognormalPdf_nonneg hσ y))] at hy_bd
    have hmul := mul_le_mul_of_nonneg_left hy_bd.le (pow_pos hy0 n).le
    rw [mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hy0.ne', one_pow, one_mul] at hmul
    exact hmul.trans (pow_le_pow_left₀ hy0.le hyx n)
  rw [lognormalSurvival_eq_one_sub_intervalIntegral hσ x, sub_sub_cancel_left, norm_neg,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0.le n), one_mul,
    intervalIntegral.integral_of_le hx0.le,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun y _ ↦ lognormalPdf_nonneg hσ y)]
  calc ∫ y in Ioc (0 : ℝ) x, lognormalPdf σ y
    _ ≤ ∫ _ in Ioc (0 : ℝ) x, x ^ n :=
      setIntegral_mono_on ((continuous_lognormalPdf hσ).integrableOn_Ioc)
        (integrableOn_const (by simp)) measurableSet_Ioc hg_le
    _ = x * x ^ n := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hx0.le, sub_zero, smul_eq_mul]
    _ ≤ 1 * x ^ n := mul_le_mul_of_nonneg_right hx_1 (pow_nonneg hx0.le n)
    _ = x ^ n := one_mul _

/-- Differentiated exponential sum $\widetilde{\phi}(x) = \sum_{j=1}^M c_j \lambda_j
\mathrm{e}^{-\lambda_j x}$ approximating $-f'(x) = g_\sigma(x)$. -/
noncomputable def derivExpSumApprox {M : ℕ} (c lam : Fin M → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin M, c j * lam j * Complex.exp (-lam j * (x : ℂ))

/-- Definitional unfolding of `LaplaceTransform.derivExpSumApprox`. -/
lemma derivExpSumApprox_def {M : ℕ} (c lam : Fin M → ℂ) (x : ℝ) :
    derivExpSumApprox c lam x =
      ∑ j : Fin M, c j * lam j * Complex.exp (-lam j * (x : ℂ)) := by rfl

/-- `derivExpSumApprox c lam` equals `expSum (fun j ↦ c j * lam j) lam`. -/
theorem derivExpSumApprox_eq_expSum {M : ℕ} (c lam : Fin M → ℂ) (x : ℝ) :
    derivExpSumApprox c lam x = expSum (fun j ↦ c j * lam j) lam x := by rfl

/-- `derivExpSumApprox c lam x` equals `-deriv (expSum c lam) x`. -/
theorem derivExpSumApprox_eq_neg_deriv_expSum {M : ℕ} (c lam : Fin M → ℂ) (x : ℝ) :
    derivExpSumApprox c lam x = -deriv (expSum c lam) x := by
  exact (neg_deriv_expSum c lam x).symm

/-- Integration-by-parts Laplace identity $F(z) = \frac{1}{z}\bigl(1 - G(z)\bigr)$ relating the
Laplace transform of `lognormalSurvival σ` to that of `lognormalPdf σ` for $\sigma > 0$,
$\mathrm{Re}(z) \ge 0$, and $z \ne 0$. -/
theorem realLaplace_lognormalSurvival {σ : ℝ} {z : ℂ} (hσ : 0 < σ) (hz_re : 0 ≤ z.re)
    (hz : z ≠ 0) :
    realLaplace (lognormalSurvival σ) z = z⁻¹ * (1 - realLaplace (lognormalPdf σ) z) := by
  have hf_int := integrableOn_ofReal_mul_cexp_Ioi_of_re_nonneg
    (integrableOn_lognormalSurvival_Ioi hσ) hz_re
  have hg_int := integrableOn_ofReal_mul_cexp_Ioi_of_re_nonneg
    (integrableOn_lognormalPdf_Ioi hσ) hz_re
  let K : ℝ → ℂ := fun x ↦ -z⁻¹ * ((lognormalSurvival σ x : ℂ) * Complex.exp (-z * (x : ℂ)))
  let K' : ℝ → ℂ := fun x ↦
    z⁻¹ * ((lognormalPdf σ x : ℂ) * Complex.exp (-z * (x : ℂ))) +
      (lognormalSurvival σ x : ℂ) * Complex.exp (-z * (x : ℂ))
  have hK0 : K 0 = -z⁻¹ := by simp [K, lognormalSurvival_zero hσ]
  have hK_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt K (K' x) x := fun x _ ↦ by
    have hd_surv : HasDerivAt (fun t : ℝ ↦ (lognormalSurvival σ t : ℂ))
        (-(lognormalPdf σ x : ℂ)) x := by
      convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_lognormalSurvival hσ) using 1
      · rfl
      · simp
    have hd_lin : HasDerivAt (fun t : ℝ ↦ -z * (t : ℂ)) (-z) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-z)
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)))
        (Complex.exp (-z * (x : ℂ)) * (-z)) x := hd_lin.cexp
    convert ((hd_surv.fun_mul hd_exp).const_mul (-z⁻¹)) using 1
    dsimp [K']
    have hzz : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
    linear_combination (lognormalSurvival σ x : ℂ) * Complex.exp (-z * (x : ℂ)) * hzz.symm
  have hK'_int : IntegrableOn K' (Ioi 0) volume := (hg_int.const_mul z⁻¹).add hf_int
  have hK_lim : Tendsto K atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (((tendsto_lognormalSurvival_atTop hσ).const_mul ‖z⁻¹‖).trans (by simp))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp [K]
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (lognormalSurvival_nonneg hσ x), Complex.norm_exp, ← mul_assoc]
    have hre : (-z * (x : ℂ)).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz_re) hx
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (lognormalSurvival_nonneg hσ x))
      (Real.exp_le_one_iff.mpr hre)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) hK_deriv hK'_int hK_lim
  rw [hK0, zero_sub, neg_neg] at hftc
  have hsplit : ∫ x in Ioi (0 : ℝ), K' x =
      z⁻¹ * realLaplace (lognormalPdf σ) z + realLaplace (lognormalSurvival σ) z := by
    dsimp [K']
    rw [integral_add (hg_int.const_mul z⁻¹) hf_int, integral_const_mul,
      realLaplace_def, complexLaplace_def, realLaplace_def, complexLaplace_def]
    congr 1
    · congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _
    · exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _
  rw [hsplit] at hftc; linear_combination hftc

/-- Absolute convergence of the Takahasi–Mori quadrature series for `lognormalPdf σ` ($\sigma > 0$)
on $\mathrm{Re}(z) > 0$. -/
theorem summable_norm_takahasiMoriTerm_lognormalPdf {σ h : ℝ} {z : ℂ}
    (hσ : 0 < σ) (hh : 0 < h) (hz : 0 < z.re) :
    Summable (fun n : ℤ ↦ ‖takahasiMoriTerm (lognormalPdf σ) h z n‖) := by
  refine summable_norm_takahasiMoriTerm_of_bdd
    (C := (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (σ ^ 2 / 2)) hh hz fun x hx ↦ ?_
  rw [abs_of_pos (lognormalPdf_pos hσ hx), lognormalPdf_of_pos σ hx]
  have hx_inv : x⁻¹ = Real.exp (-Real.log x) := by rw [Real.exp_neg, Real.exp_log hx]
  have hrew : 1 / (x * σ * Real.sqrt (2 * Real.pi)) * Real.exp (-(Real.log x) ^ 2 / (2 * σ ^ 2)) =
      (σ * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-Real.log x - (Real.log x) ^ 2 / (2 * σ ^ 2)) := by
    simp only [one_div, mul_inv]
    rw [hx_inv, sub_eq_add_neg, Real.exp_add, neg_div]
    ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : 0 ≤ (Real.log x + σ ^ 2) ^ 2 / (2 * σ ^ 2) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hid : -Real.log x - (Real.log x) ^ 2 / (2 * σ ^ 2) =
      σ ^ 2 / 2 - (Real.log x + σ ^ 2) ^ 2 / (2 * σ ^ 2) := by field_simp [hσ.ne']; ring
  linarith

end LognormalModel

/-! ### 2. Section 3.5: Hockey Stick, Unit Step, and CDF Laplace Inversion -/

section HockeyStickAndUnitStep

/-- Hockey stick function $h(x) = \max(1 - x, 0)$. -/
noncomputable def hockeyStick (x : ℝ) : ℝ := max (1 - x) 0

/-- Definitional unfolding of `LaplaceTransform.hockeyStick`. -/
lemma hockeyStick_def (x : ℝ) : hockeyStick x = max (1 - x) 0 := by rfl

lemma hockeyStick_of_le_one {x : ℝ} (hx : x ≤ 1) : hockeyStick x = 1 - x := by
  exact max_eq_left (by linarith)

lemma hockeyStick_of_one_le {x : ℝ} (hx : 1 ≤ x) : hockeyStick x = 0 := by
  exact max_eq_right (by linarith)

@[simp, grind =]
lemma hockeyStick_zero : hockeyStick 0 = 1 := by simp [hockeyStick_def]

private lemma integrableOn_and_integral_Ioi_of_support_Ioc_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hg_Ioc : IntegrableOn g (Ioc 0 1) volume) (hg_zero : ∀ x > 1, g x = 0) :
    IntegrableOn g (Ioi 0) volume ∧ ∫ x in Ioi (0 : ℝ), g x = ∫ x in (0 : ℝ)..1, g x := by
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hg_Ioi1 : IntegrableOn g (Ioi 1) volume :=
    integrableOn_zero.congr_fun (fun x hx ↦ (hg_zero x hx).symm) measurableSet_Ioi
  refine ⟨by rw [← hunion, integrableOn_union]; exact ⟨hg_Ioc, hg_Ioi1⟩, ?_⟩
  rw [← hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg_Ioc hg_Ioi1,
    intervalIntegral.integral_of_le zero_le_one]
  have hzero_int : ∫ x in Ioi (1 : ℝ), g x = 0 :=
    (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hg_zero x hx).trans (integral_zero _ _)
  rw [hzero_int, add_zero]

/-- `hockeyStick` is integrable on $(0, \infty)$. -/
theorem integrableOn_hockeyStick_Ioi : IntegrableOn hockeyStick (Ioi 0) volume := by
  have hcont : Continuous hockeyStick := by
    rw [show hockeyStick = fun x : ℝ ↦ max (1 - x) 0 from funext hockeyStick_def]
    exact (continuous_const.sub continuous_id).max continuous_const
  exact (integrableOn_and_integral_Ioi_of_support_Ioc_one hcont.integrableOn_Ioc
    fun x hx ↦ hockeyStick_of_one_le hx.le).1

/-- Total integral $\int_0^\infty h(x)\,\mathrm{d}x = 1 / 2$ of `hockeyStick`. -/
theorem integral_hockeyStick_Ioi : ∫ x in Ioi (0 : ℝ), hockeyStick x = 1 / 2 := by
  have hcont : Continuous hockeyStick := by
    rw [show hockeyStick = fun x : ℝ ↦ max (1 - x) 0 from funext hockeyStick_def]
    exact (continuous_const.sub continuous_id).max continuous_const
  rw [(integrableOn_and_integral_Ioi_of_support_Ioc_one hcont.integrableOn_Ioc
    fun x hx ↦ hockeyStick_of_one_le hx.le).2]
  have heq : EqOn hockeyStick (fun x : ℝ ↦ 1 - x) (uIcc 0 1) := fun x hx ↦ by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
    exact hockeyStick_of_le_one hx.2
  rw [intervalIntegral.integral_congr heq]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - x) x := fun x _ ↦ by
    convert (hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 2 x).div_const 2) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
  norm_num

/-- Small-$x$ asymptotic $h(x) - (1 - x) = O(x^n)$ as $x \to 0^+$ for all $n \in \mathbb{N}$
($\xi_0 = 1$, $\xi_1 = -1$, and $\xi_j = 0$ for $j \ge 2$). -/
theorem isBigO_hockeyStick_sub_linear (n : ℕ) :
    (fun x : ℝ ↦ hockeyStick x - (1 - x)) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ n) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [hockeyStick_of_le_one hx.2.le, sub_self, norm_zero, zero_mul]

/-- At $z = 0$, `realLaplace hockeyStick 0 = 1 / 2`. -/
theorem realLaplace_hockeyStick_zero : realLaplace hockeyStick 0 = 1 / 2 := by
  rw [realLaplace_def, complexLaplace_def]
  have h : (∫ x in Ioi (0 : ℝ), Complex.exp (-(0 : ℂ) * (x : ℂ)) * (hockeyStick x : ℂ)) =
      ((∫ x in Ioi (0 : ℝ), hockeyStick x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp
  rw [h, integral_hockeyStick_Ioi]; norm_num

/-- Closed-form Laplace transform $F(z) = z^{-2}(\mathrm{e}^{-z} + z - 1)$ of `hockeyStick` for all
$z \in \mathbb{C} \setminus \{0\}$. -/
theorem realLaplace_hockeyStick {z : ℂ} (hz : z ≠ 0) :
    realLaplace hockeyStick z = (z ^ 2)⁻¹ * (Complex.exp (-z) + z - 1) := by
  have hhs_cont : Continuous hockeyStick := by
    rw [show hockeyStick = fun x : ℝ ↦ max (1 - x) 0 from funext hockeyStick_def]
    exact (continuous_const.sub continuous_id).max continuous_const
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (hockeyStick x : ℂ)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))).mul
      (Complex.continuous_ofReal.comp hhs_cont)
  rw [realLaplace_def, complexLaplace_def,
    (integrableOn_and_integral_Ioi_of_support_Ioc_one hcont.integrableOn_Ioc fun x hx ↦ by
      simp [hockeyStick_of_one_le hx.le]).2]
  have heq : EqOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (hockeyStick x : ℂ))
      (fun x : ℝ ↦ (1 - (x : ℂ)) * Complex.exp (-z * (x : ℂ))) (uIcc 0 1) := fun x hx ↦ by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
    simp [hockeyStick_of_le_one hx.2, mul_comm]
  rw [intervalIntegral.integral_congr heq]
  let A : ℝ → ℂ := fun x ↦ (z ^ 2)⁻¹ * ((z * (x : ℂ) - z + 1) * Complex.exp (-z * (x : ℂ)))
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt A ((1 - (x : ℂ)) * Complex.exp (-z * (x : ℂ))) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ z * (t : ℂ) - z + 1) z x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul z).sub_const z |>.add_const 1
    have hd_lin : HasDerivAt (fun t : ℝ ↦ -z * (t : ℂ)) (-z) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-z)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)))
        (Complex.exp (-z * (x : ℂ)) * (-z)) x := hd_lin.cexp
    convert (hd1.fun_mul hd2).const_mul ((z ^ 2)⁻¹) using 1
    have hz2 : (z ^ 2)⁻¹ * z ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hz)
    linear_combination (1 - (x : ℂ)) * Complex.exp (-z * (x : ℂ)) * hz2.symm
  have hint_cont : Continuous (fun x : ℝ ↦ (1 - (x : ℂ)) * Complex.exp (-z * (x : ℂ))) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_cont.intervalIntegrable 0 1)]
  dsimp [A]
  norm_num
  ring

/-- Unit step cutoff function $H(x) = \mathbf{1}_{\{x \le 1\}}$. -/
noncomputable def unitStep (x : ℝ) : ℝ := if x ≤ 1 then 1 else 0

/-- Definitional unfolding of `LaplaceTransform.unitStep`. -/
lemma unitStep_def (x : ℝ) : unitStep x = if x ≤ 1 then 1 else 0 := by rfl

lemma unitStep_of_le_one {x : ℝ} (hx : x ≤ 1) : unitStep x = 1 := by simp [unitStep_def, hx]

lemma unitStep_of_one_lt {x : ℝ} (hx : 1 < x) : unitStep x = 0 := by
  rw [unitStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

@[simp, grind =]
lemma unitStep_zero : unitStep 0 = 1 := by simp [unitStep_def]

/-- For every $x \ne 1$, `hockeyStick` has derivative $h'(x) = -H(x) = -\mathrm{unitStep}(x)$. -/
theorem hasDerivAt_hockeyStick_of_ne_one {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt hockeyStick (-unitStep x) x := by
  rcases hx.lt_or_gt with hx1 | hx1
  · rw [unitStep_of_le_one hx1.le]
    have hev : hockeyStick =ᶠ[𝓝 x] fun y : ℝ ↦ 1 - y := by
      filter_upwards [isOpen_Iio.mem_nhds hx1] with y hy
      exact hockeyStick_of_le_one (mem_Iio.mp hy).le
    exact (by simpa using (hasDerivAt_id x).const_sub 1 :
      HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x).congr_of_eventuallyEq hev
  · rw [unitStep_of_one_lt hx1, neg_zero]
    have hev : hockeyStick =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx1] with y hy
      exact hockeyStick_of_one_le (mem_Ioi.mp hy).le
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

/-- On $(0, 1) \cup (1, \infty)$, `hockeyStick` has derivative `-unitStep x`. -/
theorem hasDerivAt_hockeyStick_of_mem_union {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1 ∪ Ioi 1) :
    HasDerivAt hockeyStick (-unitStep x) x :=
  hx.elim (fun h ↦ hasDerivAt_hockeyStick_of_ne_one h.2.ne)
    (fun h ↦ hasDerivAt_hockeyStick_of_ne_one (mem_Ioi.mp h).ne')

/-- `unitStep` is integrable on $(0, \infty)$. -/
theorem integrableOn_unitStep_Ioi : IntegrableOn unitStep (Ioi 0) volume := by
  have h_Ioc : IntegrableOn unitStep (Ioc 0 1) volume :=
    (integrableOn_const (by simp)).congr_fun
      (fun x hx ↦ (unitStep_of_le_one hx.2).symm) measurableSet_Ioc
  exact (integrableOn_and_integral_Ioi_of_support_Ioc_one h_Ioc
    fun x hx ↦ unitStep_of_one_lt hx).1

/-- Total integral $\int_0^\infty H(x)\,\mathrm{d}x = 1$ of `unitStep`. -/
theorem integral_unitStep_Ioi : ∫ x in Ioi (0 : ℝ), unitStep x = 1 := by
  have h_Ioc : IntegrableOn unitStep (Ioc 0 1) volume :=
    (integrableOn_const (by simp)).congr_fun
      (fun x hx ↦ (unitStep_of_le_one hx.2).symm) measurableSet_Ioc
  rw [(integrableOn_and_integral_Ioi_of_support_Ioc_one h_Ioc
    fun x hx ↦ unitStep_of_one_lt hx).2, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ unitStep_of_le_one hx.2,
    setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]
  norm_num

/-- Small-$x$ asymptotic $H(x) - 1 = O(x^n)$ as $x \to 0^+$ for all $n \in \mathbb{N}$. -/
theorem isBigO_unitStep_sub_one (n : ℕ) :
    (fun x : ℝ ↦ unitStep x - 1) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ n) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [unitStep_of_le_one hx.2.le, sub_self, norm_zero, zero_mul]

/-- At $z = 0$, `realLaplace unitStep 0 = 1`. -/
theorem realLaplace_unitStep_zero : realLaplace unitStep 0 = 1 := by
  rw [realLaplace_def, complexLaplace_def]
  have h : (∫ x in Ioi (0 : ℝ), Complex.exp (-(0 : ℂ) * (x : ℂ)) * (unitStep x : ℂ)) =
      ((∫ x in Ioi (0 : ℝ), unitStep x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp
  rw [h, integral_unitStep_Ioi, Complex.ofReal_one]

/-- Closed-form Laplace transform $F(z) = \frac{1 - \mathrm{e}^{-z}}{z}$ of `unitStep` for all
$z \in \mathbb{C} \setminus \{0\}$. -/
theorem realLaplace_unitStep {z : ℂ} (hz : z ≠ 0) :
    realLaplace unitStep z = (1 - Complex.exp (-z)) / z := by
  have hexp_cont : Continuous (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) := by fun_prop
  have h_Ioc : IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (unitStep x : ℂ))
      (Ioc 0 1) volume :=
    hexp_cont.integrableOn_Ioc.congr_fun
      (fun x hx ↦ by simp [unitStep_of_le_one hx.2]) measurableSet_Ioc
  rw [realLaplace_def, complexLaplace_def,
    (integrableOn_and_integral_Ioi_of_support_Ioc_one h_Ioc fun x hx ↦ by
      simp [unitStep_of_one_lt hx]).2,
    intervalIntegral.integral_of_le zero_le_one]
  have heq : ∫ x in Ioc (0 : ℝ) 1, Complex.exp (-z * (x : ℂ)) * (unitStep x : ℂ) =
      ∫ x in (0 : ℝ)..1, Complex.exp (-z * (x : ℂ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by simp [unitStep_of_le_one hx.2]
  rw [heq]
  let B : ℝ → ℂ := fun x ↦ -z⁻¹ * Complex.exp (-z * (x : ℂ))
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt B (Complex.exp (-z * (x : ℂ))) x := fun x _ ↦ by
    have hd_lin : HasDerivAt (fun t : ℝ ↦ -z * (t : ℂ)) (-z) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-z)
    have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)))
        (Complex.exp (-z * (x : ℂ)) * (-z)) x := hd_lin.cexp
    convert hd.const_mul (-z⁻¹) using 1
    have hzz : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
    linear_combination Complex.exp (-z * (x : ℂ)) * hzz.symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hexp_cont.intervalIntegrable 0 1)]
  dsimp [B]; norm_num
  rw [div_eq_mul_inv]; ring

/-- Laplace transform $F_X(z) = \mathbb{E}[\mathrm{e}^{-z X}]$ of a real-valued random variable $X$
under a measure $\mathbb{P}$. -/
noncomputable def rvLaplace {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (X : Ω → ℝ) (z : ℂ) :
    ℂ :=
  ∫ s, Complex.exp (-z * (X s : ℂ)) ∂ℙ

/-- Definitional unfolding of `LaplaceTransform.rvLaplace`. -/
lemma rvLaplace_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (X : Ω → ℝ) (z : ℂ) :
    rvLaplace ℙ X z = ∫ s, Complex.exp (-z * (X s : ℂ)) ∂ℙ := by rfl

/-- Cumulative distribution identity $\mathbb{P}(X \le u) = \mathbb{E}[H(X / u)]$ and Bochner
integrability of $s \mapsto H(X(s) / u)$ under a probability measure $\mathbb{P}$ for $u > 0$. -/
theorem prob_le_eq_integral_unitStep {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X : Ω → ℝ} {u : ℝ} (hX : Measurable X) (hu : 0 < u) :
    Integrable (fun s : Ω ↦ (unitStep (X s / u) : ℂ)) ℙ ∧
      (ℙ.real {s | X s ≤ u} : ℂ) = ∫ s, (unitStep (X s / u) : ℂ) ∂ℙ := by
  have hmeas : MeasurableSet {s | X s ≤ u} := hX measurableSet_Iic
  have hind : (fun s : Ω ↦ (unitStep (X s / u) : ℂ)) =
      {s | X s ≤ u}.indicator (fun _ ↦ (1 : ℂ)) := by
    ext s
    by_cases hs : X s ≤ u
    · have hdiv : X s / u ≤ 1 := (div_le_one hu).mpr hs
      simp [unitStep_def, hs, hdiv]
    · have hdiv : ¬ X s / u ≤ 1 := fun h ↦ hs ((div_le_one hu).mp h)
      simp [unitStep_def, hs, hdiv]
  refine ⟨hind ▸ (integrable_const (1 : ℂ)).indicator hmeas, ?_⟩
  rw [hind, integral_indicator hmeas, setIntegral_const, Complex.real_smul, mul_one]

private lemma integrable_cexp_neg_div_rv {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X : Ω → ℝ} {w : ℂ} {u : ℝ} (hX : Measurable X)
    (hX_nn : 0 ≤ᵐ[ℙ] X) (hw : 0 ≤ w.re) (hu : 0 < u) :
    Integrable (fun s : Ω ↦ Complex.exp (-w * ((X s / u : ℝ) : ℂ))) ℙ := by
  have hm : Measurable (fun s : Ω ↦ Complex.exp (-w * ((X s / u : ℝ) : ℂ))) := by fun_prop
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hX_nn] with s hs
  rw [Complex.norm_exp]
  have hre : (-w * ((X s / u : ℝ) : ℂ)).re ≤ 0 := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (div_nonneg hs hu.le)
  exact Real.exp_le_one_iff.mpr hre

/-- Expectation of `expSum c lam (X / u)` for a nonnegative random variable $X$ and $u > 0$ equals
$\sum_{j=1}^M c_j F_X(\lambda_j / u)$ whenever active exponents satisfy $\mathrm{Re}(\lambda_j) \ge
0$. -/
theorem integral_expSum_div_eq_sum_rvLaplace {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {M : ℕ} {X : Ω → ℝ} {c lam : Fin M → ℂ} {u : ℝ}
    (hX : Measurable X) (hX_nn : 0 ≤ᵐ[ℙ] X) (hu : 0 < u)
    (hlam : ∀ j, c j ≠ 0 → 0 ≤ (lam j).re) :
    ∫ s, expSum c lam (X s / u) ∂ℙ = ∑ j : Fin M, c j * rvLaplace ℙ X (lam j / (u : ℂ)) := by
  simp_rw [expSum_def]
  rw [integral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, rvLaplace_def]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only; congr 1; push_cast; ring
  · intro j _
    by_cases hc : c j = 0
    · simp [hc]
    · exact (integrable_cexp_neg_div_rv ℙ hX hX_nn (hlam j hc) hu).const_mul (c j)

/-- Uniform approximation of `unitStep` on $[0, \infty)$ by `expSum c lam` within $\varepsilon$
transfers directly to uniform error $\varepsilon$ for the cumulative distribution function
$\mathbb{P}(X \le u)$ approximated by $\sum_{j=1}^M c_j F_X(\lambda_j / u)$ ($u > 0$). -/
theorem norm_prob_le_sub_sum_rvLaplace_le {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {M : ℕ} {X : Ω → ℝ} {c lam : Fin M → ℂ} {u ε : ℝ}
    (hX : Measurable X) (hX_nn : 0 ≤ᵐ[ℙ] X) (hu : 0 < u)
    (hlam : ∀ j, c j ≠ 0 → 0 ≤ (lam j).re)
    (herr : ∀ x : ℝ, 0 ≤ x → ‖(unitStep x : ℂ) - expSum c lam x‖ ≤ ε) :
    ‖(ℙ.real {s | X s ≤ u} : ℂ) - ∑ j : Fin M, c j * rvLaplace ℙ X (lam j / (u : ℂ))‖ ≤ ε := by
  obtain ⟨hint_step, hprob⟩ := prob_le_eq_integral_unitStep ℙ hX hu
  have hint_exp : Integrable (fun s : Ω ↦ expSum c lam (X s / u)) ℙ := by
    simp_rw [expSum_def]
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hc : c j = 0
    · simp [hc]
    · exact (integrable_cexp_neg_div_rv ℙ hX hX_nn (hlam j hc) hu).const_mul (c j)
  rw [hprob, ← integral_expSum_div_eq_sum_rvLaplace ℙ hX hX_nn hu
    hlam, ← integral_sub hint_step hint_exp]
  calc ‖∫ s, ((unitStep (X s / u) : ℂ) - expSum c lam (X s / u)) ∂ℙ‖
    _ ≤ ∫ s, ‖(unitStep (X s / u) : ℂ) - expSum c lam (X s / u)‖ ∂ℙ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _, ε ∂ℙ := by
      refine integral_mono_ae (hint_step.sub hint_exp).norm (integrable_const ε) ?_
      filter_upwards [hX_nn] with s hs
      exact herr (X s / u) (div_nonneg hs hu.le)
    _ = ε := by simp

end HockeyStickAndUnitStep

end LaplaceTransform

end Papers.arxiv_2508_19095
