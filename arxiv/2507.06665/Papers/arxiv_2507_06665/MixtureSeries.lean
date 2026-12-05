module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, "Distributions based
   on Stable Mixtures and Gamma-Stable Convolutions", arXiv:2507.06665,
   https://arxiv.org/abs/2507.06665. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Author: Nomvelo Karabo Sibisi
- Title: Distributions based on Stable Mixtures and Gamma-Stable Convolutions
- Source: arXiv:2507.06665 (v1, 2025-07-09), https://arxiv.org/abs/2507.06665
- Copyright © 2025 Nomvelo Karabo Sibisi, retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ and
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: provided as-is without warranties of any kind (CC BY 4.0, Section 5).
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: nothing here implies endorsement by the original author or licensor.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2507_06665.StableMixtures

import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Analytic.Binomial

/-!
# Real-Analyticity, Gamma-Ratio Moment Series, and Lamperti Closed Forms for Stable Mixtures

This module develops (under standard Lean axioms) the complex-analytic continuation and
Gamma-ratio Pollard moment-series engine underlying the Mittag-Leffler and Lamperti-type scale
mixture families in `arXiv:2507.06665v1`:

1. **Real-analyticity on $(0, \infty)$**: rotating Pollard's Laplace-type integral to the ray angle
   $\theta_0 = \pi \alpha / (1 + \alpha) \in (0, \pi / 2)$ yields a holomorphic extension in a
   complex open half-plane containing $(0, \infty)$ whose integrand is bounded uniformly in the
   mixing scale $u > 0$, proving `AnalyticOnNhd ℝ (stableMixturePDFReal α z F) (Ioi 0)` whenever
   `F.restrict (Ioi 0)` is finite (with zero moment assumptions on $F$) and, in particular,
   `AnalyticOnNhd ℝ (posStablePDFReal α z) (Ioi 0)`.
2. **Gamma-ratio Pollard moment-series trichotomy**: for the unified Gamma-ratio moment sequence
   $$\mu_k = \frac{\Gamma(b)\,\Gamma(c + k)}{\Gamma(c)\,\Gamma(\alpha k + b)}
   \qquad (0 < \alpha < 1,\; b > 0,\; c > 0),$$
   Wendel's log-convexity bounds on $\Gamma$ establish unconditional convergence of Pollard's
   mixture series in the subcritical regime $0 < \sigma < \alpha < 1$ for all $z, t > 0$,
   conditional convergence on $0 < z < t^\alpha$ in the critical regime $\sigma = \alpha$, and
   explicit divergence at $\sigma = \alpha = 1 / 2$ for $0 < t \le z^2$ and at
   $(\alpha, \sigma) = (1 / 4, 1 / 2)$ for all $z, t > 0$.
3. **Closed-form binomial and Lamperti densities ($b = 1$)**: combining critical-regime binomial
   summation on $t > z^{1 / \alpha}$ with the identity theorem for real-analytic functions on
   $(0, \infty)$ proves the closed-form generalized Lamperti-type density
   $$h_\alpha(t \mid z) = \frac{1}{\pi}\,\mathrm{Im}\,
   \frac{t^{\alpha c - 1}}{(z e^{-i \pi \alpha} + t^\alpha)^c}$$
   globally for **all** $z > 0$ and **all** $t > 0$, together with the rational Lamperti formula at
   $c = 1$.

## Main declarations

- **Real-analyticity on $(0, \infty)$ (`Papers.arxiv_2507_06665`)**:
  - `analyticOnNhd_stableMixturePDFReal`,
    `analyticOnNhd_stableMixturePDFReal_of_isProbabilityMeasure`,
    `analyticOnNhd_posStablePDFReal_right`.
- **Gamma-ratio Pollard moment-series trichotomy (`Papers.arxiv_2507_06665`)**:
  - `gammaRatioMoment`, `gammaRatioMoment_zero`, `gammaRatioMoment_pos`,
    `gammaRatioMoment_one_left`, `gammaRatioMoment_one_one`.
  - `summable_pollardMixtureMajorant_gammaRatioMoment_of_lt`,
    `summable_pollardMixtureMajorant_gammaRatioMoment_of_eq`,
    `hasSum_stableMixturePDFReal_of_gammaRatioMoment_lt`,
    `stableMixturePDFReal_eq_pollardSeries_of_gammaRatioMoment_lt`,
    `hasSum_stableMixturePDFReal_of_gammaRatioMoment_eq`,
    `stableMixturePDFReal_eq_pollardSeries_of_gammaRatioMoment_eq`.
  - `not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaRatioMoment_half_of_le`,
    `not_summable_pollardMixtureSeriesTerm_gammaRatioMoment_half_of_le`,
    `not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaRatioMoment_quarter_half`,
    `not_summable_pollardMixtureSeriesTerm_gammaRatioMoment_quarter_half`.
- **Closed-form generalized Lamperti and rational Lamperti densities
  (`Papers.arxiv_2507_06665`)**:
  - `stableMixturePDFReal_eq_im_div_cpow_of_gammaRatioMoment`, `lampertiDenom_pos`,
    `im_div_cexp_neg_pi_mul_add_rpow_eq`,
    `stableMixturePDFReal_eq_lamperti_of_gammaRatioMoment_one`.

## Source correspondence

In `Integral_Representation_2025.tex` (`arXiv:2507.06665v1`):

- Section 6 and Section 7:
  - `\label{eq:ML2parMoment}` ($b = 1 + \theta$, $c = 1 + \theta / \alpha$) and
    `\label{eq:rho_Linnik_convdensitygen_moments}` ($b = \beta + \theta$, $c = \gamma + \theta /
    \alpha$): `gammaRatioMoment`.
  - `\label{prop:ML_rvproduct}`(3) and
    `\label{prop:ML4par_rvproduct}`(3):
    `hasSum_stableMixturePDFReal_of_gammaRatioMoment_lt`,
    `stableMixturePDFReal_eq_pollardSeries_of_gammaRatioMoment_lt`,
    `hasSum_stableMixturePDFReal_of_gammaRatioMoment_eq`,
    `stableMixturePDFReal_eq_pollardSeries_of_gammaRatioMoment_eq`.
  - `\label{eq:hPollard5}`: `lampertiDenom_pos`, `im_div_cexp_neg_pi_mul_add_rpow_eq`,
    `stableMixturePDFReal_eq_lamperti_of_gammaRatioMoment_one`.
  - `\label{prop:Lamperti-type_gen}`:
    `stableMixturePDFReal_eq_im_div_cpow_of_gammaRatioMoment`.

## Formalization Notes

- In `\label{prop:ML_rvproduct}`(3) and
  `\label{prop:ML4par_rvproduct}`(3) of
  `arXiv:2507.06665v1`, the Pollard moment-series representation is stated for all
  $0 < \sigma < 1$, $0 < \alpha < 1$, $z > 0$, and $t > 0$. By Gamma-ratio asymptotics, the series
  converges unconditionally for all $z, t > 0$ when $0 < \sigma < \alpha < 1$
  (`hasSum_stableMixturePDFReal_of_gammaRatioMoment_lt`) and on the open regime $0 < z < t^\alpha$
  when $\sigma = \alpha$ (`hasSum_stableMixturePDFReal_of_gammaRatioMoment_eq`), whereas at
  $\sigma = \alpha = 1 / 2$, $b = c = 1$ (`ML(1 / 2, 0)`) the partial sums fail to converge for all
  $0 < t \le z^2$ (see
  `not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaRatioMoment_half_of_le`), and in the
  supercritical case $\alpha = 1 / 4 < \sigma = 1 / 2$, $b = c = 1$ (`ML(1 / 4, 0)`) the partial
  sums fail to converge for every $z > 0$ and $t > 0$ (see
  `not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaRatioMoment_quarter_half`).
- In `\label{eq:hPollard5}` and `\label{prop:Lamperti-type_gen}`, the binomial power series step
  in the proof
  converges only for $z t^{-\alpha} < 1$ ($t > z^{1 / \alpha}$), but the resulting closed-form
  densities hold globally for all $z > 0$ and all $t > 0$ by real-analytic continuation on
  $(0, \infty)$ (`stableMixturePDFReal_eq_im_div_cpow_of_gammaRatioMoment`,
  `stableMixturePDFReal_eq_lamperti_of_gammaRatioMoment_one`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2507_06665

/-! ### Real-Analyticity of Positive Stable Densities and Scale Mixtures on $(0, \infty)$ -/

private lemma cexp_neg_ofReal_mul_I (x : ℝ) :
    Complex.exp (-((x : ℝ) : ℂ) * Complex.I) =
      ((Real.cos x : ℝ) : ℂ) - ((Real.sin x : ℝ) : ℂ) * Complex.I := by
  rw [show -((x : ℝ) : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private noncomputable def pollardAngle (α : ℝ) : ℝ :=
  Real.pi * α / (1 + α)

private lemma pollardAngle_pos {α : ℝ} (hα0 : 0 < α) : 0 < pollardAngle α := by
  dsimp only [pollardAngle]; positivity

private lemma pollardAngle_lt_pi_div_two {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    pollardAngle α < Real.pi / 2 := by
  dsimp only [pollardAngle]
  rw [div_lt_div_iff₀ (by linarith) zero_lt_two]
  nlinarith [Real.pi_pos]

private lemma cos_pollardAngle_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < Real.cos (pollardAngle α) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, pollardAngle_pos hα0], pollardAngle_lt_pi_div_two hα0 hα1⟩

private lemma pi_mul_sub_mul_pollardAngle {α : ℝ} (hα0 : 0 < α) :
    Real.pi * α - α * pollardAngle α = pollardAngle α := by
  dsimp only [pollardAngle]; field_simp [(by linarith : (1 : ℝ) + α ≠ 0)]; ring

private noncomputable def pollardShiftKernel (α w : ℝ) (ζ s : ℂ) : ℂ :=
  Complex.exp s * Complex.exp (-ζ * Complex.exp s -
    (w : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I + (α : ℂ) * s))

private lemma differentiable_pollardShiftKernel_right (α w : ℝ) (ζ : ℂ) :
    Differentiable ℂ (pollardShiftKernel α w ζ) := by
  unfold pollardShiftKernel; fun_prop

private lemma norm_pollardShiftKernel (α w : ℝ) (ζ : ℂ) (x y : ℝ) :
    ‖pollardShiftKernel α w ζ ((x : ℂ) + (y : ℂ) * Complex.I)‖ =
      Real.exp x * Real.exp (-(Real.exp x * (ζ.re * Real.cos y - ζ.im * Real.sin y)) -
        w * Real.exp (α * x) * Real.cos (Real.pi * α - α * y)) := by
  dsimp only [pollardShiftKernel]
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp,
    show ((x : ℂ) + (y : ℂ) * Complex.I).re = x by simp]
  congr 2
  have hexp1 : Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.exp x * Real.cos y : ℝ) : ℂ) + ((Real.exp x * Real.sin y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]; push_cast; ring
  have hexp2 : Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I +
        (α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ((Real.exp (α * x) * Real.cos (Real.pi * α - α * y) : ℝ) : ℂ) -
        ((Real.exp (α * x) * Real.sin (Real.pi * α - α * y) : ℝ) : ℂ) * Complex.I := by
    rw [show -((Real.pi * α : ℝ) : ℂ) * Complex.I + (α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) =
        ((α * x : ℝ) : ℂ) + -((Real.pi * α - α * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, cexp_neg_ofReal_mul_I]
    push_cast; ring
  rw [hexp1, hexp2]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.sub_im]
  ring

private lemma pollardShiftKernel_bot_eq (α w t x : ℝ) :
    pollardShiftKernel α w (t : ℂ) ((x : ℂ) + (0 : ℝ) * Complex.I) =
      |Real.exp x| • (Complex.exp (-(t : ℂ) * ((Real.exp x : ℝ) : ℂ)) *
        Complex.exp (-(w : ℂ) * (Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) *
          (((Real.exp x ^ α : ℝ) : ℂ))))) := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hrpow : Real.exp x ^ α = Real.exp (α * x) := by
    rw [Real.rpow_def_of_pos hexp_pos, Real.log_exp, mul_comm]
  dsimp only [pollardShiftKernel]
  rw [Complex.ofReal_zero, zero_mul, add_zero, abs_of_pos hexp_pos, Complex.real_smul,
    ← Complex.ofReal_exp, hrpow, sub_eq_add_neg, Complex.exp_add]
  congr 1; congr 1
  · congr 1; rw [Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]; ring

private lemma integrable_exp_mul_exp_neg_exp {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    Integrable (fun x : ℝ ↦ Real.exp (r * x) * Real.exp (-(ε * Real.exp x))) volume := by
  have himg : Real.exp '' univ = Ioi (0 : ℝ) := by
    ext v; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Real.exp_pos x, fun hv ↦ ⟨Real.log v, Real.exp_log hv⟩⟩
  let g : ℝ → ℝ := fun v ↦ ε ^ (-(r - 1)) * (Real.exp (-(ε * v)) * (ε * v) ^ (r - 1))
  have hg_int : IntegrableOn g (Ioi 0) volume := by
    have hscale : IntegrableOn (fun v : ℝ ↦ Real.exp (-(ε * v)) * (ε * v) ^ (r - 1)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ Real.exp (-u) * u ^ (r - 1)) 0 hε).mpr
        (by simpa [mul_zero] using Real.GammaIntegral_convergent hr)
    exact hscale.const_mul _
  have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g).mp
    (by rw [himg]; exact hg_int)
  rw [integrableOn_univ] at hcov
  refine hcov.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [g]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hεc : ε ^ (-(r - 1)) * ε ^ (r - 1) = 1 := by
    rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
  have hrpow : Real.exp x * Real.exp x ^ (r - 1) = Real.exp (r * x) := by
    rw [Real.rpow_def_of_pos hexp, Real.log_exp, ← Real.exp_add]; congr 1; ring
  rw [abs_of_pos hexp, smul_eq_mul, Real.mul_rpow hε.le hexp.le]
  calc Real.exp x * (ε ^ (-(r - 1)) * (Real.exp (-(ε * Real.exp x)) *
          (ε ^ (r - 1) * Real.exp x ^ (r - 1))))
      = (ε ^ (-(r - 1)) * ε ^ (r - 1)) * (Real.exp x * Real.exp x ^ (r - 1)) *
          Real.exp (-(ε * Real.exp x)) := by ring
    _ = Real.exp (r * x) * Real.exp (-(ε * Real.exp x)) := by rw [hεc, one_mul, hrpow]

private lemma tendsto_pollardShiftKernel_left {α w t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hw : 0 < w) (ht : 0 < t) :
    Tendsto (fun M : ℝ ↦ Complex.I • ∫ y : ℝ in (0 : ℝ)..pollardAngle α,
      pollardShiftKernel α w (t : ℂ) ((-M : ℝ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hθ0 : 0 < pollardAngle α := pollardAngle_pos hα0
  have hθpi2 : pollardAngle α < Real.pi / 2 := pollardAngle_lt_pi_div_two hα0 hα1
  rw [show (0 : ℂ) = Complex.I • (0 : ℂ) by simp]
  refine tendsto_const_nhds.smul (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  have hdom : Tendsto (fun M : ℝ ↦ Real.exp (-M) * Real.exp w * pollardAngle α) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const
      (Real.exp w)).mul_const (pollardAngle α)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  rw [norm_norm]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y : ℝ ↦ pollardShiftKernel α w (t : ℂ) (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    (a := 0) (b := pollardAngle α) (C := Real.exp (-M) * Real.exp w) fun y hy ↦ ?_
  · rw [sub_zero, abs_of_pos hθ0] at hle
    simpa only [Complex.ofReal_neg] using hle
  · rw [uIoc_of_le hθ0.le] at hy; rw [norm_pollardShiftKernel]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hcos_nn : 0 ≤ Real.cos y :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hy.1], hy.2.trans hθpi2.le⟩
    have h1 : 0 ≤ Real.exp (-M) * (t * Real.cos y) := by positivity
    have hexp_le : Real.exp (α * -M) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hc := (abs_le.mp (Real.abs_cos_le_one (Real.pi * α - α * y))).1
    have h2 := mul_le_mul_of_nonneg_left (neg_le_neg hc)
      (by positivity : 0 ≤ w * Real.exp (α * -M))
    nlinarith

private lemma tendsto_pollardShiftKernel_right {α w t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hw : 0 < w) (ht : 0 < t) :
    Tendsto (fun M : ℝ ↦ Complex.I • ∫ y : ℝ in (0 : ℝ)..pollardAngle α,
      pollardShiftKernel α w (t : ℂ) ((M : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hθ0 : 0 < pollardAngle α := pollardAngle_pos hα0
  have hθpi2 : pollardAngle α < Real.pi / 2 := pollardAngle_lt_pi_div_two hα0 hα1
  let c₀ : ℝ := Real.cos (pollardAngle α)
  have hc₀ : 0 < c₀ := cos_pollardAngle_pos hα0 hα1
  rw [show (0 : ℂ) = Complex.I • (0 : ℂ) by simp]
  refine tendsto_const_nhds.smul (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  have hlim : Tendsto (fun M : ℝ ↦ (t * c₀ / 2)⁻¹ * ((t * c₀ / 2 * Real.exp M) ^ (1 : ℕ) *
      Real.exp (-(t * c₀ / 2 * Real.exp M))) * pollardAngle α) atTop (𝓝 0) := by
    have hg : Tendsto (fun M : ℝ ↦ t * c₀ / 2 * Real.exp M) atTop atTop :=
      Real.tendsto_exp_atTop.const_mul_atTop' (by positivity)
    simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hg).const_mul
      (t * c₀ / 2)⁻¹).mul_const (pollardAngle α)
  refine squeeze_zero_norm' ?_ hlim
  have hev_dom : ∀ᶠ M : ℝ in atTop, w * Real.exp (α * M) ≤ t * c₀ / 2 * Real.exp M := by
    have hgrow : Tendsto (fun M : ℝ ↦ Real.exp ((1 - α) * M)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith : 0 < 1 - α))
    filter_upwards [hgrow.eventually_ge_atTop (2 * w / (t * c₀))] with M hM
    have hmul := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ t * c₀ / 2 * Real.exp (α * M))
    have hlhs : t * c₀ / 2 * Real.exp (α * M) * (2 * w / (t * c₀)) = w * Real.exp (α * M) := by
      field_simp [ht.ne', hc₀.ne']
    have hrhs : t * c₀ / 2 * Real.exp (α * M) * Real.exp ((1 - α) * M) =
        t * c₀ / 2 * Real.exp M := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  filter_upwards [hev_dom] with M hM; rw [norm_norm]
  have hC_eq : Real.exp M * Real.exp (-(t * c₀ / 2 * Real.exp M)) =
      (t * c₀ / 2)⁻¹ * ((t * c₀ / 2 * Real.exp M) ^ (1 : ℕ) *
        Real.exp (-(t * c₀ / 2 * Real.exp M))) := by
    rw [pow_one]; field_simp [ht.ne', hc₀.ne']
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y : ℝ ↦ pollardShiftKernel α w (t : ℂ) ((M : ℂ) + (y : ℂ) * Complex.I))
    (a := 0) (b := pollardAngle α)
    (C := Real.exp M * Real.exp (-(t * c₀ / 2 * Real.exp M))) fun y hy ↦ ?_
  · rw [hC_eq, sub_zero, abs_of_pos hθ0] at hle; exact hle
  · rw [uIoc_of_le hθ0.le] at hy; rw [norm_pollardShiftKernel]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hcos_ge : c₀ ≤ Real.cos y :=
      Real.antitoneOn_cos ⟨hy.1.le, (hy.2.trans hθpi2.le).trans (by linarith [Real.pi_pos])⟩
        ⟨hθ0.le, hθpi2.le.trans (by linarith [Real.pi_pos])⟩ hy.2
    have hterm1 := mul_le_mul_of_nonneg_left hcos_ge (by positivity : 0 ≤ Real.exp M * t)
    have hc := (abs_le.mp (Real.abs_cos_le_one (Real.pi * α - α * y))).1
    have hterm2 := mul_le_mul_of_nonneg_left (neg_le_neg hc)
      (by positivity : 0 ≤ w * Real.exp (α * M))
    linarith

private lemma posStablePDFReal_eq_shiftedIntegral {α w t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : 0 < w) (ht : 0 < t) :
    posStablePDFReal α w t = (Real.pi)⁻¹ *
      (∫ x : ℝ, pollardShiftKernel α w (t : ℂ)
        ((x : ℂ) + (pollardAngle α : ℂ) * Complex.I)).im := by
  have himg : Real.exp '' univ = Ioi (0 : ℝ) := by
    ext v; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Real.exp_pos x, fun hv ↦ ⟨Real.log v, Real.exp_log hv⟩⟩
  let g : ℝ → ℂ := fun v ↦ Complex.exp (-(t : ℂ) * (v : ℂ)) *
    Complex.exp (-(w : ℂ) * (Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) *
      ((v ^ α : ℝ) : ℂ)))
  have hbot_int : Integrable (fun x : ℝ ↦
      pollardShiftKernel α w (t : ℂ) ((x : ℂ) + (0 : ℝ) * Complex.I)) volume := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g).mp
      (by rw [himg]; exact integrableOn_pollardIntegrand hα0 hα1 w ht)
    rw [integrableOn_univ] at hcov
    exact hcov.congr (ae_of_all _ fun x ↦ (pollardShiftKernel_bot_eq α w t x).symm)
  have hc₀ : 0 < Real.cos (pollardAngle α) := cos_pollardAngle_pos hα0 hα1
  have htop_int : Integrable (fun x : ℝ ↦
      pollardShiftKernel α w (t : ℂ)
        ((x : ℂ) + (pollardAngle α : ℂ) * Complex.I)) volume := by
    have hdom := integrable_exp_mul_exp_neg_exp zero_lt_one (mul_pos ht hc₀)
    have hcont : Continuous fun x : ℝ ↦ pollardShiftKernel α w (t : ℂ)
        ((x : ℂ) + (pollardAngle α : ℂ) * Complex.I) :=
      (differentiable_pollardShiftKernel_right α w (t : ℂ)).continuous.comp (by fun_prop)
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_pollardShiftKernel, one_mul, pi_mul_sub_mul_pollardAngle hα0]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hnn : 0 ≤ w * Real.exp (α * x) * Real.cos (pollardAngle α) := by positivity
    linarith
  have hrect : ∀ M : ℝ,
      (∫ x : ℝ in (-M)..M,
        pollardShiftKernel α w (t : ℂ) ((x : ℂ) + (0 : ℝ) * Complex.I)) -
      (∫ x : ℝ in (-M)..M,
        pollardShiftKernel α w (t : ℂ) ((x : ℂ) + (pollardAngle α : ℂ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in (0 : ℝ)..pollardAngle α,
        pollardShiftKernel α w (t : ℂ) ((M : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ in (0 : ℝ)..pollardAngle α,
        pollardShiftKernel α w (t : ℂ) ((-M : ℝ) + (y : ℂ) * Complex.I)) = 0 := fun M ↦ by
    have hwhole := differentiable_pollardShiftKernel_right α w (t : ℂ)
    exact Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      (pollardShiftKernel α w (t : ℂ)) ⟨-M, 0⟩ ⟨M, pollardAngle α⟩ ∅ countable_empty
      (fun _ _ ↦ hwhole.continuous.continuousAt.continuousWithinAt) (fun s _ ↦ hwhole s)
  have hbot_tend : Tendsto (fun M : ℝ ↦ ∫ x : ℝ in (-M)..M,
      pollardShiftKernel α w (t : ℂ) ((x : ℂ) + (0 : ℝ) * Complex.I))
      atTop (𝓝 (∫ v in Ioi (0 : ℝ), g v)) := by
    have hval : (∫ x : ℝ, pollardShiftKernel α w (t : ℂ) ((x : ℂ) + (0 : ℝ) * Complex.I)) =
        ∫ v in Ioi (0 : ℝ), g v := by
      rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
        setIntegral_univ]
      exact integral_congr_ae (ae_of_all _ fun x ↦ pollardShiftKernel_bot_eq α w t x)
    rw [← hval]; exact intervalIntegral_tendsto_integral hbot_int tendsto_neg_atTop_atBot tendsto_id
  have htop_tend : Tendsto (fun M : ℝ ↦ ∫ x : ℝ in (-M)..M,
      pollardShiftKernel α w (t : ℂ) ((x : ℂ) + (pollardAngle α : ℂ) * Complex.I))
      atTop (𝓝 (∫ x : ℝ, pollardShiftKernel α w (t : ℂ)
        ((x : ℂ) + (pollardAngle α : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral htop_int tendsto_neg_atTop_atBot tendsto_id
  have hlim_eq : (∫ v in Ioi (0 : ℝ), g v) =
      ∫ x : ℝ, pollardShiftKernel α w (t : ℂ) ((x : ℂ) + (pollardAngle α : ℂ) * Complex.I) := by
    have huniq := tendsto_nhds_unique
      (((hbot_tend.sub htop_tend).add (tendsto_pollardShiftKernel_right hα0 hα1 hw ht)).sub
        (tendsto_pollardShiftKernel_left hα0 hα1 hw ht))
      (tendsto_const_nhds.congr fun M ↦ (hrect M).symm)
    simp only [add_zero, sub_zero] at huniq; exact sub_eq_zero.mp huniq
  rw [posStablePDFReal_eq_pollardIntegral hα0 hα1 hw ht, show (∫ v in Ioi (0 : ℝ), _) = _ from
    hlim_eq]

private noncomputable def rotatedMixtureKernel (α z : ℝ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  pollardShiftKernel α (z * max p.1 0) ζ ((p.2 : ℂ) + (pollardAngle α : ℂ) * Complex.I)

private noncomputable def rotatedMixtureKernelDeriv (α z : ℝ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  -Complex.exp ((p.2 : ℂ) + (pollardAngle α : ℂ) * Complex.I) *
    rotatedMixtureKernel α z ζ p

private lemma hasDerivAt_rotatedMixtureKernel (α z : ℝ) (p : ℝ × ℝ) (ζ : ℂ) :
    HasDerivAt (fun ξ ↦ rotatedMixtureKernel α z ξ p)
      (rotatedMixtureKernelDeriv α z ζ p) ζ := by
  unfold rotatedMixtureKernel rotatedMixtureKernelDeriv pollardShiftKernel
  set s : ℂ := (p.2 : ℂ) + (pollardAngle α : ℂ) * Complex.I
  set B : ℂ := ((z * max p.1 0 : ℝ) : ℂ) *
    Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I + (α : ℂ) * s)
  have hd := ((((hasDerivAt_neg ζ).mul_const (Complex.exp s)).sub_const B).cexp).const_mul
    (Complex.exp s)
  refine hd.congr_deriv ?_
  change _ = -Complex.exp s * (Complex.exp s * Complex.exp (-ζ * Complex.exp s - B))
  ring

private lemma norm_rotatedMixtureKernel_le {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 ≤ z)
    (ζ : ℂ) (p : ℝ × ℝ) :
    ‖rotatedMixtureKernel α z ζ p‖ ≤
      Real.exp p.2 * Real.exp (-((ζ.re * Real.cos (pollardAngle α) -
        ζ.im * Real.sin (pollardAngle α)) * Real.exp p.2)) := by
  dsimp only [rotatedMixtureKernel]
  rw [norm_pollardShiftKernel, pi_mul_sub_mul_pollardAngle hα0]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  have hc : 0 < Real.cos (pollardAngle α) := cos_pollardAngle_pos hα0 hα1
  have hw : 0 ≤ z * max p.1 0 := mul_nonneg hz (le_max_right _ _)
  have hnn : 0 ≤ z * max p.1 0 * Real.exp (α * p.2) * Real.cos (pollardAngle α) := by positivity
  linarith

private lemma norm_rotatedMixtureKernelDeriv_le {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 ≤ z)
    (ζ : ℂ) (p : ℝ × ℝ) :
    ‖rotatedMixtureKernelDeriv α z ζ p‖ ≤
      Real.exp (2 * p.2) * Real.exp (-((ζ.re * Real.cos (pollardAngle α) -
        ζ.im * Real.sin (pollardAngle α)) * Real.exp p.2)) := by
  dsimp only [rotatedMixtureKernelDeriv]
  rw [norm_mul, norm_neg, Complex.norm_exp,
    show ((p.2 : ℂ) + (pollardAngle α : ℂ) * Complex.I).re = p.2 by simp]
  calc Real.exp p.2 * ‖rotatedMixtureKernel α z ζ p‖
      ≤ Real.exp p.2 * (Real.exp p.2 * Real.exp (-((ζ.re * Real.cos (pollardAngle α) -
          ζ.im * Real.sin (pollardAngle α)) * Real.exp p.2))) :=
        mul_le_mul_of_nonneg_left (norm_rotatedMixtureKernel_le hα0 hα1 hz ζ p) (Real.exp_pos _).le
    _ = Real.exp (2 * p.2) * Real.exp (-((ζ.re * Real.cos (pollardAngle α) -
          ζ.im * Real.sin (pollardAngle α)) * Real.exp p.2)) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma continuous_rotatedMixtureKernel (α z : ℝ) (ζ : ℂ) :
    Continuous (rotatedMixtureKernel α z ζ) := by
  unfold rotatedMixtureKernel pollardShiftKernel
  have hm : Continuous fun p : ℝ × ℝ ↦ ((z * max p.1 0 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.max continuous_const))
  have hs : Continuous fun p : ℝ × ℝ ↦ (p.2 : ℂ) + (pollardAngle α : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp continuous_snd).add continuous_const
  exact (Complex.continuous_exp.comp hs).mul (Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_exp.comp hs)).sub
      (hm.mul (Complex.continuous_exp.comp (continuous_const.add (continuous_const.mul hs))))))

private lemma integrable_rotatedMixtureKernel {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 ≤ z)
    (F : Measure ℝ) [IsFiniteMeasure (F.restrict (Ioi 0))] {ζ : ℂ}
    (hζ : 0 < ζ.re * Real.cos (pollardAngle α) - ζ.im * Real.sin (pollardAngle α)) :
    Integrable (rotatedMixtureKernel α z ζ) ((F.restrict (Ioi 0)).prod volume) := by
  have hdom := (integrable_exp_mul_exp_neg_exp zero_lt_one hζ).comp_snd (F.restrict (Ioi 0))
  refine hdom.mono' (continuous_rotatedMixtureKernel α z ζ).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  simpa only [one_mul] using norm_rotatedMixtureKernel_le hα0 hα1 hz ζ p

/-- Real-analyticity of `stableMixturePDFReal α z F` on $(0, \infty)$ for $0 < \alpha < 1$,
$z > 0$, and any mixing measure $F$ whose restriction to $(0, \infty)$ is finite (requiring no
moment hypotheses on $F$). -/
theorem analyticOnNhd_stableMixturePDFReal {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (F : Measure ℝ) [IsFiniteMeasure (F.restrict (Ioi 0))] :
    AnalyticOnNhd ℝ (stableMixturePDFReal α z F) (Ioi 0) := by
  let μ : Measure (ℝ × ℝ) := (F.restrict (Ioi 0)).prod volume
  let δ : ℂ → ℝ := fun ζ ↦
    ζ.re * Real.cos (pollardAngle α) - ζ.im * Real.sin (pollardAngle α)
  have hδ_cont : Continuous δ := by dsimp only [δ]; fun_prop
  let V : Set ℂ := {ζ : ℂ | 0 < δ ζ}
  have hV_open : IsOpen V := isOpen_lt continuous_const hδ_cont
  let G : ℂ → ℂ := fun ζ ↦ ∫ p, rotatedMixtureKernel α z ζ p ∂μ
  have hG_diff : DifferentiableOn ℂ G V := fun ζ₀ hζ₀ ↦ by
    have hε : 0 < δ ζ₀ / 2 := half_pos hζ₀
    let W : Set ℂ := {ζ : ℂ | δ ζ₀ / 2 < δ ζ}
    have hW_nhds : W ∈ 𝓝 ζ₀ := (isOpen_lt continuous_const hδ_cont).mem_nhds (half_lt_self hζ₀)
    have hmeas_deriv : AEStronglyMeasurable (rotatedMixtureKernelDeriv α z ζ₀) μ := by
      unfold rotatedMixtureKernelDeriv
      exact (((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)).neg).mul
        (continuous_rotatedMixtureKernel α z ζ₀)).aestronglyMeasurable
    have hdom_deriv : Integrable
        (fun p : ℝ × ℝ ↦ Real.exp (2 * p.2) * Real.exp (-(δ ζ₀ / 2 * Real.exp p.2))) μ :=
      (integrable_exp_mul_exp_neg_exp zero_lt_two hε).comp_snd (F.restrict (Ioi 0))
    have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := rotatedMixtureKernel α z)
      (F' := rotatedMixtureKernelDeriv α z) hW_nhds
      (Eventually.of_forall fun ζ ↦ (continuous_rotatedMixtureKernel α z ζ).aestronglyMeasurable)
      (integrable_rotatedMixtureKernel hα0 hα1 hz.le F hζ₀) hmeas_deriv
      (ae_of_all _ fun p ζ hζW ↦ (norm_rotatedMixtureKernelDeriv_le hα0 hα1 hz.le ζ p).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [mem_ofPred.mp hζW, Real.exp_pos p.2]))
          (Real.exp_pos _).le))
      hdom_deriv
      (ae_of_all _ fun p ζ _ ↦ hasDerivAt_rotatedMixtureKernel α z p ζ)
    exact hkey.2.differentiableAt.differentiableWithinAt
  have hsub : Complex.ofReal '' Ioi (0 : ℝ) ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩
    change 0 < (t : ℂ).re * Real.cos (pollardAngle α) - (t : ℂ).im * Real.sin (pollardAngle α)
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (mem_Ioi.mp ht) (cos_pollardAngle_pos hα0 hα1)
  have hG_ana : AnalyticOnNhd ℂ G (Complex.ofReal '' Ioi (0 : ℝ)) :=
    (hG_diff.analyticOnNhd hV_open).mono hsub
  have him_ana : AnalyticOnNhd ℝ (fun t : ℝ ↦ (Real.pi)⁻¹ * (G t).im) (Ioi 0) :=
    analyticOnNhd_const.mul hG_ana.im_ofReal
  refine him_ana.congr isOpen_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  have htV : (t : ℂ) ∈ V := hsub ⟨t, ht, rfl⟩
  have hint : Integrable (rotatedMixtureKernel α z (t : ℂ)) μ :=
    integrable_rotatedMixtureKernel hα0 hα1 hz.le F htV
  have hfub : G (t : ℂ) = ∫ u in Ioi (0 : ℝ),
      (∫ x : ℝ, rotatedMixtureKernel α z (t : ℂ) (u, x)) ∂F :=
    integral_prod (rotatedMixtureKernel α z (t : ℂ)) hint
  have him_comm : (G (t : ℂ)).im = ∫ u in Ioi (0 : ℝ),
      (∫ x : ℝ, rotatedMixtureKernel α z (t : ℂ) (u, x)).im ∂F := by
    rw [hfub]; exact (Complex.imCLM.integral_comp_comm hint.integral_prod_left).symm
  rw [him_comm, ← integral_const_mul, stableMixturePDFReal_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := mem_Ioi.mp hu
  have hker : ∀ x : ℝ, rotatedMixtureKernel α z (t : ℂ) (u, x) =
      pollardShiftKernel α (z * u) (t : ℂ) ((x : ℂ) + (pollardAngle α : ℂ) * Complex.I) :=
    fun x ↦ by dsimp only [rotatedMixtureKernel]; rw [max_eq_left hu0.le]
  simp_rw [hker]
  exact (posStablePDFReal_eq_shiftedIntegral hα0 hα1 (mul_pos hz hu0) ht0).symm

/-- Real-analyticity of `stableMixturePDFReal α z F` on $(0, \infty)$ for $0 < \alpha < 1$,
$z > 0$, and any probability measure $F$ on $\mathbb{R}$. -/
theorem analyticOnNhd_stableMixturePDFReal_of_isProbabilityMeasure {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (F : Measure ℝ) [IsProbabilityMeasure F] :
    AnalyticOnNhd ℝ (stableMixturePDFReal α z F) (Ioi 0) :=
  analyticOnNhd_stableMixturePDFReal hα0 hα1 hz F

/-- Real-analyticity of the positive one-sided $\alpha$-stable density `posStablePDFReal α z` on
$(0, \infty)$ for $0 < \alpha < 1$ and $z > 0$. -/
theorem analyticOnNhd_posStablePDFReal_right {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    AnalyticOnNhd ℝ (posStablePDFReal α z) (Ioi 0) := by
  refine (analyticOnNhd_stableMixturePDFReal hα0 hα1 hz (Measure.dirac 1)).congr isOpen_Ioi
    fun t _ ↦ ?_
  rw [stableMixturePDFReal_dirac α z one_pos t, mul_one]

/-! ### Gamma-Ratio Pollard Moment-Series Trichotomy -/

/-- Unified Gamma-ratio raw moment sequence
$$\mu_k = \frac{\Gamma(b)\,\Gamma(c + k)}{\Gamma(c)\,\Gamma(\alpha k + b)}$$
arising as the $k$-th moment of Mittag-Leffler (`b = 1 + θ`, `c = 1 + θ / α`) and generalized
four-parameter Mittag-Leffler (`b = β + θ`, `c = γ + θ / α`) mixing laws. -/
noncomputable def gammaRatioMoment (α b c : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma b * Real.Gamma (c + k) / (Real.Gamma c * Real.Gamma (α * k + b))

lemma gammaRatioMoment_def (α b c : ℝ) (k : ℕ) :
    gammaRatioMoment α b c k =
      Real.Gamma b * Real.Gamma (c + k) / (Real.Gamma c * Real.Gamma (α * k + b)) := rfl

@[simp, grind =]
theorem gammaRatioMoment_zero (α : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    gammaRatioMoment α b c 0 = 1 := by
  rw [gammaRatioMoment_def, Nat.cast_zero, add_zero, mul_zero, zero_add, mul_comm]
  exact div_self (mul_ne_zero (Real.Gamma_pos_of_pos hc).ne' (Real.Gamma_pos_of_pos hb).ne')

/-- Strict positivity of `gammaRatioMoment α b c k` for $\alpha, b, c > 0$ and all $k \in
\mathbb{N}$. -/
theorem gammaRatioMoment_pos {α b c : ℝ} (hα : 0 < α) (hb : 0 < b) (hc : 0 < c) (k : ℕ) :
    0 < gammaRatioMoment α b c k := by
  rw [gammaRatioMoment_def]
  have hαk : 0 ≤ α * (k : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg k)
  have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hGc : 0 < Real.Gamma c := Real.Gamma_pos_of_pos hc
  have hGck : 0 < Real.Gamma (c + k) := Real.Gamma_pos_of_pos (by positivity)
  have hGαkb : 0 < Real.Gamma (α * k + b) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Reduction of `gammaRatioMoment α 1 c k` to $\Gamma(c + k) / (\Gamma(c)\,\Gamma(\alpha k + 1))$.
-/
theorem gammaRatioMoment_one_left (α c : ℝ) (k : ℕ) :
    gammaRatioMoment α 1 c k = Real.Gamma (c + k) / (Real.Gamma c * Real.Gamma (α * k + 1)) := by
  rw [gammaRatioMoment_def, Real.Gamma_one, one_mul]

/-- Reduction of `gammaRatioMoment α 1 1 k` to $k! / \Gamma(\alpha k + 1)$. -/
theorem gammaRatioMoment_one_one (α : ℝ) (k : ℕ) :
    gammaRatioMoment α 1 1 k = (k.factorial : ℝ) / Real.Gamma (α * k + 1) := by
  rw [gammaRatioMoment_one_left, Real.Gamma_one, one_mul, add_comm, Real.Gamma_nat_eq_factorial]

private lemma Gamma_add_le_rpow_mul_Gamma {x r : ℝ} (hx : 0 < x) (hr0 : 0 < r) (hr1 : r < 1) :
    Real.Gamma (x + r) ≤ x ^ r * Real.Gamma x := by
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := x) (t := x + 1) (a := 1 - r) (b := r) hx (by linarith) (by linarith) hr0 (by ring)
  have hGpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  rw [show (1 - r) * x + r * (x + 1) = x + r by ring, Real.Gamma_add_one hx.ne',
    Real.mul_rpow hx.le hGpos.le] at hconv
  calc Real.Gamma (x + r) ≤ Real.Gamma x ^ (1 - r) * (x ^ r * Real.Gamma x ^ r) := hconv
    _ = x ^ r * (Real.Gamma x ^ (1 - r) * Real.Gamma x ^ r) := by ring
    _ = x ^ r * Real.Gamma x := by
        rw [← Real.rpow_add hGpos, show 1 - r + r = 1 by ring, Real.rpow_one]

private lemma mul_Gamma_le_add_rpow_mul_Gamma_add {x r : ℝ}
    (hx : 0 < x) (hr0 : 0 < r) (hr1 : r < 1) :
    x * Real.Gamma x ≤ (x + r) ^ (1 - r) * Real.Gamma (x + r) := by
  have hxr : 0 < x + r := by linarith
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := x + r) (t := x + r + 1) (a := r) (b := 1 - r) hxr (by linarith) hr0 (by linarith)
    (by ring)
  have hGpos : 0 < Real.Gamma (x + r) := Real.Gamma_pos_of_pos hxr
  rw [show r * (x + r) + (1 - r) * (x + r + 1) = x + 1 by ring,
    Real.Gamma_add_one hx.ne', Real.Gamma_add_one hxr.ne',
    Real.mul_rpow hxr.le hGpos.le] at hconv
  calc x * Real.Gamma x
      ≤ Real.Gamma (x + r) ^ r * ((x + r) ^ (1 - r) * Real.Gamma (x + r) ^ (1 - r)) := hconv
    _ = (x + r) ^ (1 - r) * (Real.Gamma (x + r) ^ r * Real.Gamma (x + r) ^ (1 - r)) := by ring
    _ = (x + r) ^ (1 - r) * Real.Gamma (x + r) := by
        rw [← Real.rpow_add hGpos, show r + (1 - r) = 1 by ring, Real.rpow_one]

private lemma gammaRatioMajorant_step_le {σ α b c z t : ℝ}
    (hσ0 : 0 < σ) (hσα : σ ≤ α) (hα1 : α < 1) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    {k : ℕ} (hk1 : 1 ≤ k) :
    (|z| ^ (k + 1) / ((k + 1).factorial : ℝ) *
      (Real.Gamma (σ * ((k + 1 : ℕ) : ℝ) + 1) / t ^ (σ * ((k + 1 : ℕ) : ℝ) + 1)) *
      gammaRatioMoment α b c (k + 1)) ≤
      ((|z| / t ^ σ) * ((c + k) / ((k : ℝ) + 1)) * (k : ℝ) ^ (σ - α) *
        ((σ + 1 / (k : ℝ)) ^ σ * (α + (b + α) / (k : ℝ)) ^ (1 - α) / (α + b / (k : ℝ)))) *
      (|z| ^ k / (k.factorial : ℝ) *
        (Real.Gamma (σ * k + 1) / t ^ (σ * k + 1)) * gammaRatioMoment α b c k) := by
  have hα0 : 0 < α := hσ0.trans_le hσα
  have hσ1 : σ < 1 := hσα.trans_lt hα1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hGσ : Real.Gamma (σ * ((k + 1 : ℕ) : ℝ) + 1) ≤
      (σ * (k : ℝ) + 1) ^ σ * Real.Gamma (σ * (k : ℝ) + 1) := by
    rw [show σ * ((k + 1 : ℕ) : ℝ) + 1 = (σ * (k : ℝ) + 1) + σ by push_cast; ring]
    exact Gamma_add_le_rpow_mul_Gamma (by positivity) hσ0 hσ1
  have hGα_low : (α * (k : ℝ) + b) * Real.Gamma (α * (k : ℝ) + b) ≤
      (α * (k : ℝ) + b + α) ^ (1 - α) * Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + b) := by
    rw [show α * ((k + 1 : ℕ) : ℝ) + b = (α * (k : ℝ) + b) + α by push_cast; ring]
    exact mul_Gamma_le_add_rpow_mul_Gamma_add (by positivity) hα0 hα1
  have hGα_div : 1 / Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + b) ≤
      (α * (k : ℝ) + b + α) ^ (1 - α) /
        ((α * (k : ℝ) + b) * Real.Gamma (α * (k : ℝ) + b)) := by
    rw [div_le_div_iff₀ (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))), one_mul]
    exact hGα_low
  have hGc : Real.Gamma (c + ((k + 1 : ℕ) : ℝ)) = (c + k) * Real.Gamma (c + k) := by
    rw [show c + ((k + 1 : ℕ) : ℝ) = (c + (k : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  have ht_split : t ^ (σ * ((k + 1 : ℕ) : ℝ) + 1) = t ^ (σ * (k : ℝ) + 1) * t ^ σ := by
    rw [← Real.rpow_add ht]; congr 1; push_cast; ring
  have hscale1 : (σ * (k : ℝ) + 1) ^ σ = (k : ℝ) ^ σ * (σ + 1 / (k : ℝ)) ^ σ := by
    rw [← Real.mul_rpow hk_pos.le (by positivity)]; congr 1; field_simp [hk_pos.ne']
  have hscale2 : (α * (k : ℝ) + b + α) ^ (1 - α) =
      (k : ℝ) ^ (1 - α) * (α + (b + α) / (k : ℝ)) ^ (1 - α) := by
    rw [← Real.mul_rpow hk_pos.le (by positivity)]; congr 1; field_simp [hk_pos.ne']; ring
  have hscale3 : α * (k : ℝ) + b = (k : ℝ) * (α + b / (k : ℝ)) := by
    field_simp [hk_pos.ne']
  have hk_exp : (k : ℝ) ^ σ * (k : ℝ) ^ (1 - α) / (k : ℝ) = (k : ℝ) ^ (σ - α) := by
    rw [← Real.rpow_add hk_pos, ← Real.rpow_sub_one hk_pos.ne']; congr 1; ring
  rw [gammaRatioMoment_def, gammaRatioMoment_def, hGc, ht_split, pow_succ,
    Nat.factorial_succ, Nat.cast_mul]
  have h1 : Real.Gamma b * ((c + k) * Real.Gamma (c + k)) /
      (Real.Gamma c * Real.Gamma (α * ↑(k + 1) + b)) ≤
      Real.Gamma b * ((c + k) * Real.Gamma (c + k)) / Real.Gamma c *
        ((α * (k : ℝ) + b + α) ^ (1 - α) /
          ((α * (k : ℝ) + b) * Real.Gamma (α * (k : ℝ) + b))) := by
    rw [div_mul_eq_div_div, div_eq_mul_one_div (Real.Gamma b * _ / Real.Gamma c)]
    exact mul_le_mul_of_nonneg_left hGα_div
      (by have := Real.Gamma_pos_of_pos hb; have := Real.Gamma_pos_of_pos hc
          have := Real.Gamma_pos_of_pos (by positivity : 0 < c + (k : ℝ)); positivity)
  have h2 : Real.Gamma (σ * ↑(k + 1) + 1) / (t ^ (σ * (k : ℝ) + 1) * t ^ σ) ≤
      (σ * (k : ℝ) + 1) ^ σ * Real.Gamma (σ * (k : ℝ) + 1) /
        (t ^ (σ * (k : ℝ) + 1) * t ^ σ) := by gcongr
  have hmul := mul_le_mul h2 h1
    (by have := Real.Gamma_pos_of_pos hb; have := Real.Gamma_pos_of_pos hc
        have := Real.Gamma_pos_of_pos (by positivity : 0 < c + (k : ℝ))
        have := Real.Gamma_pos_of_pos (by positivity : 0 < α * ↑(k + 1) + b); positivity)
    (by have := Real.Gamma_pos_of_pos (by positivity : 0 < σ * (k : ℝ) + 1); positivity)
  calc |z| ^ k * |z| / (↑(k + 1) * (k.factorial : ℝ)) *
          (Real.Gamma (σ * ↑(k + 1) + 1) / (t ^ (σ * (k : ℝ) + 1) * t ^ σ)) *
          (Real.Gamma b * ((c + k) * Real.Gamma (c + k)) /
            (Real.Gamma c * Real.Gamma (α * ↑(k + 1) + b)))
      = (|z| ^ k * |z| / (↑(k + 1) * (k.factorial : ℝ))) *
          ((Real.Gamma (σ * ↑(k + 1) + 1) / (t ^ (σ * (k : ℝ) + 1) * t ^ σ)) *
            (Real.Gamma b * ((c + k) * Real.Gamma (c + k)) /
              (Real.Gamma c * Real.Gamma (α * ↑(k + 1) + b)))) := by ring
    _ ≤ (|z| ^ k * |z| / (↑(k + 1) * (k.factorial : ℝ))) *
          (((σ * (k : ℝ) + 1) ^ σ * Real.Gamma (σ * (k : ℝ) + 1) /
              (t ^ (σ * (k : ℝ) + 1) * t ^ σ)) *
            (Real.Gamma b * ((c + k) * Real.Gamma (c + k)) / Real.Gamma c *
              ((α * (k : ℝ) + b + α) ^ (1 - α) /
                ((α * (k : ℝ) + b) * Real.Gamma (α * (k : ℝ) + b))))) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = ((|z| / t ^ σ) * ((c + k) / ((k : ℝ) + 1)) * (k : ℝ) ^ (σ - α) *
          ((σ + 1 / (k : ℝ)) ^ σ * (α + (b + α) / (k : ℝ)) ^ (1 - α) / (α + b / (k : ℝ)))) *
          (|z| ^ k / (k.factorial : ℝ) *
            (Real.Gamma (σ * (k : ℝ) + 1) / t ^ (σ * (k : ℝ) + 1)) *
            (Real.Gamma b * Real.Gamma (c + (k : ℝ)) /
              (Real.Gamma c * Real.Gamma (α * (k : ℝ) + b)))) := by
        rw [hscale1, hscale2, hscale3, ← hk_exp, Nat.cast_add, Nat.cast_one]
        have ht1 : t ^ (σ * (k : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        have ht2 : t ^ σ ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hGc_ne : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
        have hGα_ne : Real.Gamma (α * (k : ℝ) + b) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by positivity)).ne'
        have habk_ne : α + b / (k : ℝ) ≠ 0 := by positivity
        field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0), ht1, ht2, hfac, hGc_ne,
          hGα_ne, habk_ne]

private lemma summable_gammaRatioMajorant_aux {σ α b c z t : ℝ}
    (hσ0 : 0 < σ) (hσα : σ ≤ α) (hα1 : α < 1) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (hconv : σ < α ∨ |z| < t ^ α) :
    Summable fun k : ℕ ↦ |z| ^ k / (k.factorial : ℝ) *
      (Real.Gamma (σ * k + 1) / t ^ (σ * k + 1)) * gammaRatioMoment α b c k := by
  have hα0 : 0 < α := hσ0.trans_le hσα
  let a : ℕ → ℝ := fun k ↦ |z| ^ k / (k.factorial : ℝ) *
    (Real.Gamma (σ * k + 1) / t ^ (σ * k + 1)) * gammaRatioMoment α b c k
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    dsimp only [a]
    have := Real.Gamma_pos_of_pos (by positivity : 0 < σ * k + 1)
    have := gammaRatioMoment_pos hα0 hb hc k
    positivity
  let q : ℕ → ℝ := fun k ↦
    (|z| / t ^ σ) * ((c + k) / ((k : ℝ) + 1)) * (k : ℝ) ^ (σ - α) *
      ((σ + 1 / (k : ℝ)) ^ σ * (α + (b + α) / (k : ℝ)) ^ (1 - α) / (α + b / (k : ℝ)))
  have hstep : ∀ k : ℕ, 1 ≤ k → a (k + 1) ≤ q k * a k := fun k hk1 ↦
    gammaRatioMajorant_step_le hσ0 hσα hα1 hb hc ht hk1
  have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hck : Tendsto (fun k : ℕ ↦ (c + (k : ℝ)) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    have hnum : Tendsto (fun k : ℕ ↦ 1 + c * (1 / (k : ℝ))) atTop (𝓝 (1 + c * 0)) :=
      tendsto_const_nhds.add (hinv0.const_mul c)
    have hden : Tendsto (fun k : ℕ ↦ 1 + 1 / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv0
    have hdiv := hnum.div hden (by norm_num)
    simp only [mul_zero, add_zero, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply]; field_simp [hk_ne]; ring
  have hfrac : Tendsto (fun k : ℕ ↦
      (σ + 1 / (k : ℝ)) ^ σ * (α + (b + α) / (k : ℝ)) ^ (1 - α) / (α + b / (k : ℝ)))
      atTop (𝓝 (σ ^ σ * α ^ (1 - α) / α)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (σ + 1 / (k : ℝ)) ^ σ) atTop (𝓝 ((σ + 0) ^ σ)) :=
      ((tendsto_const_nhds.add hinv0).rpow tendsto_const_nhds (Or.inl (by linarith)))
    have h2 : Tendsto (fun k : ℕ ↦ (α + (b + α) / (k : ℝ)) ^ (1 - α))
        atTop (𝓝 ((α + (b + α) * 0) ^ (1 - α))) := by
      have ha : Tendsto (fun k : ℕ ↦ α + (b + α) * (1 / (k : ℝ))) atTop (𝓝 (α + (b + α) * 0)) :=
        tendsto_const_nhds.add (hinv0.const_mul (b + α))
      exact (ha.rpow tendsto_const_nhds (Or.inl (by linarith))).congr fun k ↦ by
        simp only [mul_one_div]
    have h3 : Tendsto (fun k : ℕ ↦ α + b / (k : ℝ)) atTop (𝓝 (α + b * 0)) := by
      simpa only [mul_one_div] using tendsto_const_nhds.add (hinv0.const_mul b)
    simpa only [Pi.div_def, Pi.mul_def, mul_zero, add_zero] using
      (h1.mul h2).div h3 (by simpa using hα0.ne')
  obtain ⟨L, hL_nn, hL_lt, hq_tend⟩ : ∃ L : ℝ, 0 ≤ L ∧ L < 1 ∧ Tendsto q atTop (𝓝 L) := by
    rcases hσα.lt_or_eq with hlt | rfl
    · refine ⟨0, le_rfl, zero_lt_one, ?_⟩
      have hrp : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (σ - α)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_sub] using
          (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
      have hprod := (((hck.const_mul (|z| / t ^ σ)).mul hrp).mul hfrac)
      simpa only [mul_one, mul_zero, zero_mul] using hprod
    · have hz_lt : |z| < t ^ σ := hconv.resolve_left (lt_irrefl σ)
      have hL_lt' : |z| / t ^ σ < 1 := (div_lt_one (Real.rpow_pos_of_pos ht σ)).mpr hz_lt
      refine ⟨|z| / t ^ σ, by positivity, hL_lt', ?_⟩
      have hsimp : σ ^ σ * σ ^ (1 - σ) / σ = 1 := by
        rw [← Real.rpow_add hσ0, show σ + (1 - σ) = 1 by ring, Real.rpow_one, div_self hσ0.ne']
      have hrp : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (σ - σ)) atTop (𝓝 1) := by
        simp only [sub_self, Real.rpow_zero]; exact tendsto_const_nhds
      have hprod := (((hck.const_mul (|z| / t ^ σ)).mul hrp).mul hfrac)
      simpa only [hsimp, mul_one] using hprod
  let r : ℝ := (L + 1) / 2
  have hr_nn : 0 ≤ r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hL_r : L < r := by dsimp only [r]; linarith
  have hev : ∀ᶠ k : ℕ in atTop, a (k + 1) ≤ r * a k := by
    filter_upwards [eventually_ge_atTop 1, hq_tend.eventually (ge_mem_nhds hL_r)] with k hk1 hqk
    exact (hstep k hk1).trans (mul_le_mul_of_nonneg_right hqk (ha_nn k))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hind : ∀ m : ℕ, a (m + N) ≤ a N * r ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add, pow_succ]
      calc a (m + N + 1) ≤ r * a (m + N) := hN (m + N) (Nat.le_add_left N m)
        _ ≤ r * (a N * r ^ m) := mul_le_mul_of_nonneg_left ih hr_nn
        _ = a N * (r ^ m * r) := by ring
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun m ↦ ha_nn (m + N)) hind
    ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left (a N))

/-- Subcritical ($0 < \sigma < \alpha < 1$) unconditional summability of the unsigned Pollard
mixture majorant weighted by `gammaRatioMoment α b c` for $b, c, t > 0$ and all $z \in \mathbb{R}$.
-/
theorem summable_pollardMixtureMajorant_gammaRatioMoment_of_lt {σ α b c t : ℝ}
    (hσ0 : 0 < σ) (hσα : σ < α) (hα1 : α < 1) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (z : ℝ) :
    Summable fun k : ℕ ↦ |z| ^ (k + 1) / ((k + 1).factorial : ℝ) *
      (Real.Gamma (σ * ((k + 1 : ℕ) : ℝ) + 1) / t ^ (σ * ((k + 1 : ℕ) : ℝ) + 1)) *
      gammaRatioMoment α b c (k + 1) :=
  (summable_nat_add_iff 1).mpr
    (summable_gammaRatioMajorant_aux hσ0 hσα.le hα1 hb hc ht (Or.inl hσα))

/-- Critical ($\sigma = \alpha \in (0, 1)$) summability of the unsigned Pollard mixture majorant
weighted by `gammaRatioMoment α b c` for $b, c, t > 0$ and $|z| < t^\alpha$. -/
theorem summable_pollardMixtureMajorant_gammaRatioMoment_of_eq {α b c z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (hzt : |z| < t ^ α) :
    Summable fun k : ℕ ↦ |z| ^ (k + 1) / ((k + 1).factorial : ℝ) *
      (Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) / t ^ (α * ((k + 1 : ℕ) : ℝ) + 1)) *
      gammaRatioMoment α b c (k + 1) :=
  (summable_nat_add_iff 1).mpr
    (summable_gammaRatioMajorant_aux hα0 le_rfl hα1 hb hc ht (Or.inr hzt))

private lemma restrict_Ioi_eq_self_of_Iic_zero {F : Measure ℝ} (hF_pos : F (Iic 0) = 0) :
    F.restrict (Ioi 0) = F := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]; simpa only [mem_Ioi, not_lt, ← Iic_def] using hF_pos

/-- Subcritical ($0 < \sigma < \alpha < 1$) convergent Pollard moment-series representation (in
`HasSum` form starting at $k = 1$) of `stableMixturePDFReal σ z F t` for all $z > 0$ and $t > 0$
when $F$ is supported on $(0, \infty)$ with raw moments `gammaRatioMoment α b c`. -/
theorem hasSum_stableMixturePDFReal_of_gammaRatioMoment_lt {σ α b c z t : ℝ}
    (hσ0 : 0 < σ) (hσα : σ < α) (hα1 : α < 1) (hb : 0 < b) (hc : 0 < c)
    (hz : 0 < z) (ht : 0 < t)
    {F : Measure ℝ} (hF_pos : F (Iic 0) = 0)
    (hmom_int : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) (F.restrict (Ioi 0)))
    (hmom_eq : ∀ k : ℕ, ∫ u in Ioi 0, u ^ k ∂F = gammaRatioMoment α b c k) :
    HasSum (fun k : ℕ ↦ pollardMixtureSeriesTerm σ z t (gammaRatioMoment α b c) (k + 1))
      (stableMixturePDFReal σ z F t) := by
  have hrest : F.restrict (Ioi 0) = F := restrict_Ioi_eq_self_of_Iic_zero hF_pos
  have hF_mom : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) F := fun k ↦ hrest ▸ hmom_int k
  have hmom_F : ∀ k : ℕ, ∫ u, u ^ k ∂F = gammaRatioMoment α b c k := fun k ↦ by
    rw [← hrest]; exact hmom_eq k
  have hsum : Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1).factorial : ℝ) *
      (Real.Gamma (σ * ((k + 1 : ℕ) : ℝ) + 1) / t ^ (σ * ((k + 1 : ℕ) : ℝ) + 1)) *
      ∫ u, u ^ (k + 1) ∂F) := by
    refine (summable_pollardMixtureMajorant_gammaRatioMoment_of_lt hσ0 hσα hα1 hb hc ht z).congr
      fun k ↦ ?_
    rw [abs_of_pos hz, hmom_F (k + 1)]
  exact (hasSum_stableMixturePDFReal_pollard_nat_add_one hσ0 (hσα.trans hα1) hz ht hF_pos
    hF_mom hsum).congr_fun fun k ↦ by
      rw [pollardMixtureSeriesTerm_eq_mul, pollardMixtureSeriesTerm_eq_mul, hmom_F (k + 1)]

/-- Subcritical ($0 < \sigma < \alpha < 1$) `tsum` Pollard moment-series identity (starting at
$k = 1$) for `stableMixturePDFReal σ z F t` for all $z > 0$ and $t > 0$ when $F$ is supported on
$(0, \infty)$ with raw moments `gammaRatioMoment α b c`. -/
theorem stableMixturePDFReal_eq_pollardSeries_of_gammaRatioMoment_lt {σ α b c z t : ℝ}
    (hσ0 : 0 < σ) (hσα : σ < α) (hα1 : α < 1) (hb : 0 < b) (hc : 0 < c)
    (hz : 0 < z) (ht : 0 < t)
    {F : Measure ℝ} (hF_pos : F (Iic 0) = 0)
    (hmom_int : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) (F.restrict (Ioi 0)))
    (hmom_eq : ∀ k : ℕ, ∫ u in Ioi 0, u ^ k ∂F = gammaRatioMoment α b c k) :
    stableMixturePDFReal σ z F t =
      ∑' k : ℕ, pollardMixtureSeriesTerm σ z t (gammaRatioMoment α b c) (k + 1) :=
  (hasSum_stableMixturePDFReal_of_gammaRatioMoment_lt
    hσ0 hσα hα1 hb hc hz ht hF_pos hmom_int hmom_eq).tsum_eq.symm

/-- Critical ($\sigma = \alpha \in (0, 1)$) convergent Pollard moment-series representation (in
`HasSum` form starting at $k = 1$) of `stableMixturePDFReal α z F t` on the convergence regime
$0 < z < t^\alpha$ when $F$ is supported on $(0, \infty)$ with raw moments
`gammaRatioMoment α b c`. -/
theorem hasSum_stableMixturePDFReal_of_gammaRatioMoment_eq {α b c z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hc : 0 < c)
    (hz : 0 < z) (ht : 0 < t) (hzt : z < t ^ α)
    {F : Measure ℝ} (hF_pos : F (Iic 0) = 0)
    (hmom_int : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) (F.restrict (Ioi 0)))
    (hmom_eq : ∀ k : ℕ, ∫ u in Ioi 0, u ^ k ∂F = gammaRatioMoment α b c k) :
    HasSum (fun k : ℕ ↦ pollardMixtureSeriesTerm α z t (gammaRatioMoment α b c) (k + 1))
      (stableMixturePDFReal α z F t) := by
  have hrest : F.restrict (Ioi 0) = F := restrict_Ioi_eq_self_of_Iic_zero hF_pos
  have hF_mom : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) F := fun k ↦ hrest ▸ hmom_int k
  have hmom_F : ∀ k : ℕ, ∫ u, u ^ k ∂F = gammaRatioMoment α b c k := fun k ↦ by
    rw [← hrest]; exact hmom_eq k
  have habs : |z| < t ^ α := by rwa [abs_of_pos hz]
  have hsum : Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1).factorial : ℝ) *
      (Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) / t ^ (α * ((k + 1 : ℕ) : ℝ) + 1)) *
      ∫ u, u ^ (k + 1) ∂F) := by
    refine (summable_pollardMixtureMajorant_gammaRatioMoment_of_eq hα0 hα1 hb hc ht habs).congr
      fun k ↦ ?_
    rw [abs_of_pos hz, hmom_F (k + 1)]
  exact (hasSum_stableMixturePDFReal_pollard_nat_add_one hα0 hα1 hz ht hF_pos hF_mom hsum).congr_fun
    fun k ↦ by
      rw [pollardMixtureSeriesTerm_eq_mul, pollardMixtureSeriesTerm_eq_mul, hmom_F (k + 1)]

/-- Critical ($\sigma = \alpha \in (0, 1)$) `tsum` Pollard moment-series identity (starting at
$k = 1$) for `stableMixturePDFReal α z F t` on $0 < z < t^\alpha$ when $F$ is supported on
$(0, \infty)$ with raw moments `gammaRatioMoment α b c`. -/
theorem stableMixturePDFReal_eq_pollardSeries_of_gammaRatioMoment_eq {α b c z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hc : 0 < c)
    (hz : 0 < z) (ht : 0 < t) (hzt : z < t ^ α)
    {F : Measure ℝ} (hF_pos : F (Iic 0) = 0)
    (hmom_int : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) (F.restrict (Ioi 0)))
    (hmom_eq : ∀ k : ℕ, ∫ u in Ioi 0, u ^ k ∂F = gammaRatioMoment α b c k) :
    stableMixturePDFReal α z F t =
      ∑' k : ℕ, pollardMixtureSeriesTerm α z t (gammaRatioMoment α b c) (k + 1) :=
  (hasSum_stableMixturePDFReal_of_gammaRatioMoment_eq
    hα0 hα1 hb hc hz ht hzt hF_pos hmom_int hmom_eq).tsum_eq.symm

/-! ### Standing-Assumption Divergence Counterexamples (Critical Boundary & Supercritical) -/

private lemma abs_sin_pi_half_mul_odd (n : ℕ) :
    |Real.sin (Real.pi * (1 / 2) * ((2 * n + 1 : ℕ) : ℝ))| = 1 := by
  induction n with
  | zero =>
    rw [show Real.pi * (1 / 2) * ((2 * 0 + 1 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_two, abs_one]
  | succ n ih =>
    rw [show Real.pi * (1 / 2) * ((2 * (n + 1) + 1 : ℕ) : ℝ) =
        Real.pi * (1 / 2) * ((2 * n + 1 : ℕ) : ℝ) + Real.pi by push_cast; ring,
      Real.sin_add_pi, abs_neg, ih]

private lemma abs_pollardMixture_gammaRatio_half_odd {z t : ℝ} (hz : 0 < z) (ht : 0 < t) (m : ℕ) :
    |pollardMixtureSeriesTerm (1 / 2) z t (gammaRatioMoment (1 / 2) 1 1) (2 * m + 1)| =
      (Real.pi)⁻¹ * (z / t ^ (3 / 2 : ℝ)) * (z ^ 2 / t) ^ m := by
  have hfac_ne : (((2 * m + 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (2 * m + 1).factorial_ne_zero
  have hG_ne : Real.Gamma ((1 / 2 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hexp : (1 / 2 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 3 / 2 := by push_cast; ring
  have hpow_z : z ^ (2 * m + 1) = z * (z ^ 2) ^ m := by rw [pow_add, pow_mul, pow_one]; ring
  have hpow_t : t ^ ((m : ℝ) + 3 / 2) = t ^ m * t ^ (3 / 2 : ℝ) := by
    rw [Real.rpow_add ht, Real.rpow_natCast]
  rw [pollardMixtureSeriesTerm_def, gammaRatioMoment_one_one, abs_mul, abs_neg, abs_inv,
    abs_of_pos Real.pi_pos, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hz,
    Nat.abs_cast, abs_sin_pi_half_mul_odd, mul_one, abs_div, abs_div, Nat.abs_cast,
    abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
    abs_of_pos (Real.rpow_pos_of_pos ht _), hexp, hpow_z, hpow_t, div_pow]
  rw [hexp] at hG_ne
  field_simp [hfac_ne, hG_ne, (pow_pos ht m).ne', (Real.rpow_pos_of_pos ht (3 / 2 : ℝ)).ne']

/-- Critical-regime divergence of partial sums at $\sigma = \alpha = 1 / 2$, $b = c = 1$: for all
$z > 0$, $0 < t \le z^2$, and $L \in \mathbb{R}$, the partial sums of the Pollard moment series do
not converge to $L$. -/
theorem not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaRatioMoment_half_of_le
    {z t : ℝ} (hz : 0 < z) (ht : 0 < t) (htz : t ≤ z ^ 2) (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        pollardMixtureSeriesTerm (1 / 2) z t (gammaRatioMoment (1 / 2) 1 1) (k + 1))
      atTop (𝓝 L) := by
  intro hL
  let a : ℕ → ℝ := fun k ↦
    pollardMixtureSeriesTerm (1 / 2) z t (gammaRatioMoment (1 / 2) 1 1) (k + 1)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range (k + 1), a i) -
        (∑ i ∈ Finset.range k, a i)) atTop (𝓝 (L - L)) :=
      (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at hdiff
    exact hdiff.congr fun k ↦ by rw [Finset.sum_range_succ, add_sub_cancel_left]
  have heven : Tendsto (fun m : ℕ ↦ |a (2 * m)|) atTop (𝓝 0) := by
    have h0 := (ha0.comp (tendsto_id.const_mul_atTop' two_pos)).abs
    rw [abs_zero] at h0; exact h0.congr fun _ ↦ rfl
  let c : ℝ := (Real.pi)⁻¹ * (z / t ^ (3 / 2 : ℝ))
  have hc : 0 < c := by dsimp only [c]; have := Real.rpow_pos_of_pos ht (3 / 2 : ℝ); positivity
  have hr1 : 1 ≤ z ^ 2 / t := (one_le_div ht).mpr htz
  have hge : ∀ m : ℕ, c ≤ |a (2 * m)| := fun m ↦ by
    rw [show |a (2 * m)| = c * (z ^ 2 / t) ^ m from abs_pollardMixture_gammaRatio_half_odd hz ht m]
    exact le_mul_of_one_le_right hc.le (one_le_pow₀ hr1)
  exact not_le_of_gt hc (le_of_tendsto_of_tendsto' tendsto_const_nhds heven hge)

/-- Critical-regime non-summability at $\sigma = \alpha = 1 / 2$, $b = c = 1$ for all $z > 0$ and
$0 < t \le z^2$. -/
theorem not_summable_pollardMixtureSeriesTerm_gammaRatioMoment_half_of_le
    {z t : ℝ} (hz : 0 < z) (ht : 0 < t) (htz : t ≤ z ^ 2) :
    ¬ Summable (fun k : ℕ ↦
        pollardMixtureSeriesTerm (1 / 2) z t (gammaRatioMoment (1 / 2) 1 1) (k + 1)) :=
  fun h ↦ not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaRatioMoment_half_of_le
    hz ht htz _ h.hasSum.tendsto_sum_nat

private lemma factorial_mul_Gamma_div_le_quarter_half (m : ℕ) :
    (m.factorial : ℝ) * (Real.Gamma (3 / 2) / Real.Gamma (5 / 4)) ≤
      Real.Gamma (2 * (m : ℝ) + 3 / 2) / Real.Gamma ((m : ℝ) + 5 / 4) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hnum : Real.Gamma (2 * ((m + 1 : ℕ) : ℝ) + 3 / 2) =
        (2 * (m : ℝ) + 5 / 2) * (2 * (m : ℝ) + 3 / 2) * Real.Gamma (2 * (m : ℝ) + 3 / 2) := by
      rw [show 2 * ((m + 1 : ℕ) : ℝ) + 3 / 2 = ((2 * (m : ℝ) + 3 / 2) + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
      ring
    have hden : Real.Gamma (((m + 1 : ℕ) : ℝ) + 5 / 4) =
        ((m : ℝ) + 5 / 4) * Real.Gamma ((m : ℝ) + 5 / 4) := by
      rw [show ((m + 1 : ℕ) : ℝ) + 5 / 4 = ((m : ℝ) + 5 / 4) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    have hratio : (2 * (m : ℝ) + 5 / 2) * (2 * (m : ℝ) + 3 / 2) / ((m : ℝ) + 5 / 4) =
        4 * (m : ℝ) + 3 := by
      field_simp [(by positivity : (m : ℝ) + 5 / 4 ≠ 0)]; ring
    rw [hnum, hden, mul_div_mul_comm, hratio, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    exact mul_le_mul (by push_cast; linarith) ih (by positivity) (by positivity)

private lemma abs_pollardMixture_gammaRatio_quarter_half {z t : ℝ}
    (hz : 0 < z) (ht : 0 < t) (m : ℕ) :
    |pollardMixtureSeriesTerm (1 / 2) z t (gammaRatioMoment (1 / 4) 1 1) (4 * m + 1)| =
      (Real.pi)⁻¹ * (z / t ^ (3 / 2 : ℝ)) * (z ^ 4 / t ^ 2) ^ m *
        (Real.Gamma (2 * (m : ℝ) + 3 / 2) / Real.Gamma ((m : ℝ) + 5 / 4)) := by
  have hfac_ne : (((4 * m + 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (4 * m + 1).factorial_ne_zero
  have hsin : |Real.sin (Real.pi * (1 / 2) * ((4 * m + 1 : ℕ) : ℝ))| = 1 := by
    simpa [show 2 * (2 * m) + 1 = 4 * m + 1 by omega] using abs_sin_pi_half_mul_odd (2 * m)
  have hexp1 : (1 / 2 : ℝ) * ((4 * m + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 3 / 2 := by
    push_cast; ring
  have hexp2 : (1 / 4 : ℝ) * ((4 * m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 5 / 4 := by
    push_cast; ring
  have hpow_z : z ^ (4 * m + 1) = z * (z ^ 4) ^ m := by rw [pow_add, pow_mul, pow_one]; ring
  have hpow_t : t ^ (2 * (m : ℝ) + 3 / 2) = (t ^ 2) ^ m * t ^ (3 / 2 : ℝ) := by
    rw [Real.rpow_add ht, ← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
  rw [pollardMixtureSeriesTerm_def, gammaRatioMoment_one_one, abs_mul, abs_neg, abs_inv,
    abs_of_pos Real.pi_pos, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hz,
    Nat.abs_cast, hsin, mul_one, abs_div, abs_div, Nat.abs_cast, hexp1, hexp2,
    abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
    abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
    abs_of_pos (Real.rpow_pos_of_pos ht _), hpow_z, hpow_t, div_pow]
  field_simp [hfac_ne, (pow_pos (sq_pos_of_pos ht) m).ne',
    (Real.rpow_pos_of_pos ht (3 / 2 : ℝ)).ne', (Real.Gamma_pos_of_pos (by positivity)).ne']

/-- Supercritical divergence of partial sums at $\alpha = 1 / 4 < \sigma = 1 / 2$, $b = c = 1$:
for **all** $z > 0$, **all** $t > 0$, and every $L \in \mathbb{R}$, the partial sums of the Pollard
moment series do not converge to $L$. -/
theorem not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaRatioMoment_quarter_half
    {z t : ℝ} (hz : 0 < z) (ht : 0 < t) (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        pollardMixtureSeriesTerm (1 / 2) z t (gammaRatioMoment (1 / 4) 1 1) (k + 1))
      atTop (𝓝 L) := by
  intro hL
  let a : ℕ → ℝ := fun k ↦
    pollardMixtureSeriesTerm (1 / 2) z t (gammaRatioMoment (1 / 4) 1 1) (k + 1)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range (k + 1), a i) -
        (∑ i ∈ Finset.range k, a i)) atTop (𝓝 (L - L)) :=
      (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at hdiff
    exact hdiff.congr fun k ↦ by rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hsub : Tendsto (fun m : ℕ ↦ |a (4 * m)|) atTop (𝓝 0) := by
    have h0 := (ha0.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 4))).abs
    rw [abs_zero] at h0; exact h0.congr fun _ ↦ rfl
  let r : ℝ := z ^ 4 / t ^ 2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hu0 : Tendsto (fun m : ℕ ↦ (r⁻¹) ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial r⁻¹).tendsto_atTop_zero
  have hprod0 : Tendsto (fun m : ℕ ↦ ((r⁻¹) ^ m / (m.factorial : ℝ)) * |a (4 * m)|)
      atTop (𝓝 0) := by simpa only [mul_zero] using hu0.mul hsub
  let c : ℝ := (Real.pi)⁻¹ * (z / t ^ (3 / 2 : ℝ))
  have hc : 0 < c := by dsimp only [c]; have := Real.rpow_pos_of_pos ht (3 / 2 : ℝ); positivity
  let R₀ : ℝ := Real.Gamma (3 / 2) / Real.Gamma (5 / 4)
  have hR₀ : 0 < R₀ := div_pos (Real.Gamma_pos_of_pos (by norm_num))
    (Real.Gamma_pos_of_pos (by norm_num))
  have hge : ∀ m : ℕ, c * R₀ ≤ ((r⁻¹) ^ m / (m.factorial : ℝ)) * |a (4 * m)| := fun m ↦ by
    rw [show |a (4 * m)| =
        c * r ^ m * (Real.Gamma (2 * (m : ℝ) + 3 / 2) / Real.Gamma ((m : ℝ) + 5 / 4)) from
      abs_pollardMixture_gammaRatio_quarter_half hz ht m]
    calc c * R₀
        = ((r⁻¹) ^ m / (m.factorial : ℝ)) * (c * r ^ m * ((m.factorial : ℝ) * R₀)) := by
          have hrm : r ^ m ≠ 0 := (pow_pos hr m).ne'
          have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
          rw [inv_pow]; field_simp [hrm, hfm]
      _ ≤ ((r⁻¹) ^ m / (m.factorial : ℝ)) *
            (c * r ^ m * (Real.Gamma (2 * (m : ℝ) + 3 / 2) / Real.Gamma ((m : ℝ) + 5 / 4))) := by
          have := factorial_mul_Gamma_div_le_quarter_half m; gcongr
  exact not_le_of_gt (mul_pos hc hR₀) (le_of_tendsto_of_tendsto' tendsto_const_nhds hprod0 hge)

/-- Supercritical non-summability at $\alpha = 1 / 4 < \sigma = 1 / 2$, $b = c = 1$ for **all**
$z > 0$ and **all** $t > 0$. -/
theorem not_summable_pollardMixtureSeriesTerm_gammaRatioMoment_quarter_half
    {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    ¬ Summable (fun k : ℕ ↦
        pollardMixtureSeriesTerm (1 / 2) z t (gammaRatioMoment (1 / 4) 1 1) (k + 1)) :=
  fun h ↦ not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaRatioMoment_quarter_half
    hz ht _ h.hasSum.tendsto_sum_nat

/-! ### Closed-Form Binomial and Lamperti Density Evaluation for $b = 1$ -/

private lemma ofReal_mul_cpow {a : ℝ} (ha : 0 < a) {A : ℂ} (hA : A ≠ 0) (s : ℂ) :
    ((a : ℂ) * A) ^ s = (a : ℂ) ^ s * A ^ s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hA), Complex.log_ofReal_mul ha hA,
    Complex.ofReal_log ha.le, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero ha_ne,
    ← Complex.cpow_def_of_ne_zero hA]

private lemma cexp_neg_pi_mul_add_mem_slitPlane {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (s : ℝ) :
    (z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) + (s : ℂ) ∈
      Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; right
  rw [cexp_neg_ofReal_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
    add_zero]
  have hsin : 0 < Real.sin (Real.pi * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  linarith [mul_pos hz hsin]

private lemma multichoose_eq_Gamma_div {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Ring.multichoose (c : ℂ) k =
      ((Real.Gamma (c + k) / ((k.factorial : ℝ) * Real.Gamma c) : ℝ) : ℂ) := by
  have hp : (ascPochhammer ℂ k).eval (c : ℂ) = (((ascPochhammer ℝ k).eval c : ℝ) : ℂ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        Complex.ofReal_mul, ih, Complex.ofReal_add, Complex.ofReal_natCast]
  have hcC := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (c : ℂ) k
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval, hp,
    ← Real.Gamma_add_nat_div_Gamma_eq c
      (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
    Complex.ofReal_div] at hcC
  have hfacC : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hGcC : ((Real.Gamma c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hc).ne'
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp [hfacC, hGcC] at hcC ⊢
  linear_combination hcC

private lemma hasSum_pollardMixture_binomial {α c z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hz : 0 < z) (ht : 0 < t) (hzt : z < t ^ α) :
    HasSum (fun k : ℕ ↦ pollardMixtureSeriesTerm α z t (gammaRatioMoment α 1 c) (k + 1))
      ((Real.pi)⁻¹ * (((t ^ (α * c - 1) : ℝ) : ℂ) /
        (((z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) +
          ((t ^ α : ℝ) : ℂ)) ^ (c : ℂ))).im) := by
  let ω : ℂ := Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)
  let w : ℂ := (z : ℂ) * ω * ((t ^ (-α) : ℝ) : ℂ)
  have htα_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have htneg : t ^ (-α) = (t ^ α)⁻¹ := Real.rpow_neg ht.le α
  have hw_norm : ‖-w‖ < 1 := by
    rw [norm_neg]; dsimp only [w, ω]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz.le,
      show -((Real.pi * α : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos ht (-α)).le, htneg, ← div_eq_mul_inv]
    exact (div_lt_one htα_pos).mpr hzt
  have hbin := ((TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
    (r := (c : ℂ)) hw_norm).mul_left (((t⁻¹ : ℝ) : ℂ)))
  have hreal_im := (Complex.imCLM.hasSum hbin).mul_left (Real.pi)⁻¹
  let A : ℂ := (z : ℂ) * ω + ((t ^ α : ℝ) : ℂ)
  have hA_ne : A ≠ 0 := Complex.slitPlane_ne_zero
    (cexp_neg_pi_mul_add_mem_slitPlane hα0 hα1 hz (t ^ α))
  have h1w : 1 - -w = ((t ^ (-α) : ℝ) : ℂ) * A := by
    dsimp only [w, A]
    have hcancel : ((t ^ (-α) : ℝ) : ℂ) * ((t ^ α : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    linear_combination -hcancel
  have hcpow : (1 - -w) ^ (c : ℂ) = ((t ^ (-(α * c)) : ℝ) : ℂ) * A ^ (c : ℂ) := by
    rw [h1w, ofReal_mul_cpow (Real.rpow_pos_of_pos ht (-α)) hA_ne,
      ← Complex.ofReal_cpow (Real.rpow_pos_of_pos ht (-α)).le,
      ← Real.rpow_mul ht.le, show -α * c = -(α * c) by ring]
  have hrhs : ((t⁻¹ : ℝ) : ℂ) * (1 / (1 - -w) ^ (c : ℂ)) =
      ((t ^ (α * c - 1) : ℝ) : ℂ) / A ^ (c : ℂ) := by
    rw [hcpow, Complex.ofReal_inv]
    have ht_eq : t ^ (α * c - 1) * t ^ (-(α * c)) = t⁻¹ := by
      rw [← Real.rpow_add ht, show α * c - 1 + -(α * c) = -1 by ring, Real.rpow_neg_one]
    have ht_c : ((t ^ (α * c - 1) : ℝ) : ℂ) * ((t ^ (-(α * c)) : ℝ) : ℂ) = (t : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ht_eq, Complex.ofReal_inv]
    have hAc_ne : A ^ (c : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hA_ne]; exact Complex.exp_ne_zero _
    have htnc_ne : ((t ^ (-(α * c)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne'
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [← ht_c]; field_simp [hAc_ne, htnc_ne, ht_ne]
  rw [Complex.imCLM_apply, hrhs] at hreal_im
  have h0_series : HasSum (pollardMixtureSeriesTerm α z t (gammaRatioMoment α 1 c))
      ((Real.pi)⁻¹ * (((t ^ (α * c - 1) : ℝ) : ℂ) / A ^ (c : ℂ)).im) := by
    refine hreal_im.congr_fun fun k ↦ ?_
    rw [Complex.imCLM_apply, multichoose_eq_Gamma_div hc k]
    have hwk : (-w) ^ k = (((-z) ^ k * t ^ (-(α * k)) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * α * k : ℝ) : ℂ) * Complex.I) := by
      dsimp only [w, ω]
      have hωk : (Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) ^ k =
          Complex.exp (-((Real.pi * α * k : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have htk : (((t ^ (-α) : ℝ) : ℂ)) ^ k = ((t ^ (-(α * k)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, neg_mul]
      rw [show -((z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) *
          ((t ^ (-α) : ℝ) : ℂ)) = ((-z : ℝ) : ℂ) * ((t ^ (-α) : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        mul_pow, mul_pow, hωk, htk, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [hwk, cexp_neg_ofReal_mul_I]
    have hexp_t : t⁻¹ * t ^ (-(α * k)) = 1 / t ^ (α * k + 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht,
        show (-1 : ℝ) + -(α * k) = -(α * k + 1) by ring, Real.rpow_neg ht.le, one_div]
    have hG_cancel : Real.Gamma (α * k + 1) * gammaRatioMoment α 1 c k =
        Real.Gamma (c + k) / Real.Gamma c := by
      rw [gammaRatioMoment_one_left]
      field_simp [(Real.Gamma_pos_of_pos hc).ne', (Real.Gamma_pos_of_pos (by positivity)).ne']
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero]
    rw [pollardMixtureSeriesTerm_def]
    calc -(Real.pi)⁻¹ * ((-z) ^ k / (k.factorial : ℝ) * Real.sin (Real.pi * α * k) *
            (Real.Gamma (α * k + 1) / t ^ (α * k + 1)) * gammaRatioMoment α 1 c k)
        = -(Real.pi)⁻¹ * ((-z) ^ k / (k.factorial : ℝ) * Real.sin (Real.pi * α * k) *
            (1 / t ^ (α * k + 1)) * (Real.Gamma (α * k + 1) * gammaRatioMoment α 1 c k)) := by ring
      _ = (Real.pi)⁻¹ * (t⁻¹ * (Real.Gamma (c + k) / ((k.factorial : ℝ) * Real.Gamma c) *
            ((-z) ^ k * t ^ (-(α * k)) * (0 - Real.sin (Real.pi * α * k))))) := by
          rw [← hexp_t, hG_cancel]; ring
  have hshift := (hasSum_nat_add_iff' 1).mpr h0_series
  simpa [Finset.sum_range_one, pollardMixtureSeriesTerm_zero, A, ω] using hshift

private lemma analyticOnNhd_im_div_cpow {α c z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ (Real.pi)⁻¹ *
      (((t ^ (α * c - 1) : ℝ) : ℂ) /
        (((z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) +
          ((t ^ α : ℝ) : ℂ)) ^ (c : ℂ))).im) (Ioi 0) := by
  let ω : ℂ := Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)
  let H : ℂ → ℂ := fun ζ ↦ ζ ^ ((α * c - 1 : ℝ) : ℂ) /
    ((z : ℂ) * ω + ζ ^ (α : ℂ)) ^ (c : ℂ)
  have hH_ana : AnalyticOnNhd ℂ H (Complex.ofReal '' Ioi (0 : ℝ)) := by
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := mem_Ioi.mp ht
    have htslit : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht0
    have hnum : AnalyticAt ℂ (fun ζ : ℂ ↦ ζ ^ ((α * c - 1 : ℝ) : ℂ)) (t : ℂ) :=
      analyticAt_id.cpow analyticAt_const htslit
    have hbase : AnalyticAt ℂ (fun ζ : ℂ ↦ (z : ℂ) * ω + ζ ^ (α : ℂ)) (t : ℂ) :=
      analyticAt_const.add (analyticAt_id.cpow analyticAt_const htslit)
    have hbase_slit : (z : ℂ) * ω + (t : ℂ) ^ (α : ℂ) ∈ Complex.slitPlane := by
      rw [← Complex.ofReal_cpow ht0.le]
      exact cexp_neg_pi_mul_add_mem_slitPlane hα0 hα1 hz (t ^ α)
    have hden : AnalyticAt ℂ (fun ζ : ℂ ↦ ((z : ℂ) * ω + ζ ^ (α : ℂ)) ^ (c : ℂ)) (t : ℂ) :=
      hbase.cpow analyticAt_const hbase_slit
    have hden_ne : ((z : ℂ) * ω + (t : ℂ) ^ (α : ℂ)) ^ (c : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hbase_slit)]
      exact Complex.exp_ne_zero _
    exact hnum.div hden hden_ne
  refine ((analyticOnNhd_const (v := (Real.pi)⁻¹)).mul hH_ana.im_ofReal).congr isOpen_Ioi
    fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  dsimp only [H, ω]
  rw [Complex.ofReal_cpow ht0.le, Complex.ofReal_cpow ht0.le]

/-- Closed-form generalized Lamperti-type mixture density for **all** $z > 0$ and **all** $t > 0$
whenever $0 < \alpha < 1$, $c > 0$, and $F$ is a probability measure supported on $(0, \infty)$ with
raw moments `gammaRatioMoment α 1 c`:
$$h_\alpha(t \mid z) = \frac{1}{\pi}\,\mathrm{Im}\,
\frac{t^{\alpha c - 1}}{(z e^{-i \pi \alpha} + t^\alpha)^c}.$$ -/
theorem stableMixturePDFReal_eq_im_div_cpow_of_gammaRatioMoment {α c z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hz : 0 < z) (ht : 0 < t)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hF_pos : F (Iic 0) = 0)
    (hmom_int : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) (F.restrict (Ioi 0)))
    (hmom_eq : ∀ k : ℕ, ∫ u in Ioi 0, u ^ k ∂F = gammaRatioMoment α 1 c k) :
    stableMixturePDFReal α z F t = (Real.pi)⁻¹ *
      (((t ^ (α * c - 1) : ℝ) : ℂ) /
        (((z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) +
          ((t ^ α : ℝ) : ℂ)) ^ (c : ℂ))).im := by
  have hf1 := analyticOnNhd_stableMixturePDFReal_of_isProbabilityMeasure hα0 hα1 hz F
  have hf2 := analyticOnNhd_im_div_cpow (c := c) hα0 hα1 hz
  let t₀ : ℝ := (2 * z) ^ (1 / α)
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (by positivity) _
  have hlt_t₀ : z ^ (1 / α) < t₀ :=
    Real.rpow_lt_rpow hz.le (by linarith) (one_div_pos.mpr hα0)
  have hev : stableMixturePDFReal α z F =ᶠ[𝓝 t₀] fun s : ℝ ↦ (Real.pi)⁻¹ *
      (((s ^ (α * c - 1) : ℝ) : ℂ) /
        (((z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) +
          ((s ^ α : ℝ) : ℂ)) ^ (c : ℂ))).im := by
    filter_upwards [isOpen_Ioi.mem_nhds hlt_t₀] with s hs
    have hz_pos : 0 < z ^ (1 / α) := Real.rpow_pos_of_pos hz _
    have hs_pos : 0 < s := hz_pos.trans hs
    have hzs : z < s ^ α := by
      have hp := Real.rpow_lt_rpow hz_pos.le (mem_Ioi.mp hs) hα0
      rwa [← Real.rpow_mul hz.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at hp
    exact (hasSum_stableMixturePDFReal_of_gammaRatioMoment_eq hα0 hα1 zero_lt_one hc hz hs_pos
      hzs hF_pos hmom_int hmom_eq).unique (hasSum_pollardMixture_binomial hα0 hα1 hc hz hs_pos hzs)
  exact hf1.eqOn_of_preconnected_of_eventuallyEq hf2 isPreconnected_Ioi ht₀_pos hev ht

/-- Strict positivity of the Lamperti rational denominator
$z^2 + 2 z t^\alpha \cos(\pi \alpha) + t^{2 \alpha}$ for $0 < \alpha < 1$, $z > 0$, and $t > 0$. -/
theorem lampertiDenom_pos {α z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    0 < z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α) := by
  have ht2 : t ^ (2 * α) = (t ^ α) ^ 2 := by
    rw [show 2 * α = α * 2 by ring, Real.rpow_mul ht.le, Real.rpow_two]
  have hid : z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α) =
      (z * Real.cos (Real.pi * α) + t ^ α) ^ 2 + (z * Real.sin (Real.pi * α)) ^ 2 := by
    rw [ht2]
    linear_combination z ^ 2 * (Real.cos_sq_add_sin_sq (Real.pi * α)).symm
  have hsin : 0 < Real.sin (Real.pi * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [hid]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hz hsin))

/-- Algebraic reduction of the $c = 1$ complex imaginary-part quotient to the real rational Lamperti
density formula for $t > 0$. -/
theorem im_div_cexp_neg_pi_mul_add_rpow_eq (α z : ℝ) {t : ℝ} (ht : 0 < t) :
    (Real.pi)⁻¹ * (((t ^ (α - 1) : ℝ) : ℂ) /
        (((z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) +
          ((t ^ α : ℝ) : ℂ)) ^ (1 : ℂ))).im =
      Real.sin (Real.pi * α) / Real.pi *
        (z * t ^ (α - 1) /
          (z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α))) := by
  have ht2 : (t ^ α) ^ 2 = t ^ (2 * α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ht.le, mul_comm]
  rw [Complex.cpow_one, cexp_neg_ofReal_mul_I, Complex.div_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
    Complex.normSq_apply]
  have hden : (z * Real.cos (Real.pi * α) + t ^ α) * (z * Real.cos (Real.pi * α) + t ^ α) +
      z * -Real.sin (Real.pi * α) * (z * -Real.sin (Real.pi * α)) =
      z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α) := by
    rw [← ht2]
    linear_combination z ^ 2 * Real.cos_sq_add_sin_sq (Real.pi * α)
  simp only [mul_zero, mul_one, zero_mul, sub_zero, zero_sub, add_zero, zero_div]
  rw [hden]; ring

/-- Closed-form Lamperti rational density for **all** $z > 0$ and **all** $t > 0$ whenever
$0 < \alpha < 1$ and $F$ is a probability measure supported on $(0, \infty)$ with raw moments
`gammaRatioMoment α 1 1`:
$$h_\alpha(t \mid z) = \frac{\sin(\pi \alpha)}{\pi}\,
\frac{z\,t^{\alpha - 1}}{z^2 + 2 z t^\alpha \cos(\pi \alpha) + t^{2 \alpha}}.$$ -/
theorem stableMixturePDFReal_eq_lamperti_of_gammaRatioMoment_one {α z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hF_pos : F (Iic 0) = 0)
    (hmom_int : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) (F.restrict (Ioi 0)))
    (hmom_eq : ∀ k : ℕ, ∫ u in Ioi 0, u ^ k ∂F = gammaRatioMoment α 1 1 k) :
    stableMixturePDFReal α z F t =
      Real.sin (Real.pi * α) / Real.pi *
        (z * t ^ (α - 1) /
          (z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α))) := by
  rw [stableMixturePDFReal_eq_im_div_cpow_of_gammaRatioMoment hα0 hα1 zero_lt_one hz ht
    hF_pos hmom_int hmom_eq, mul_one, Complex.ofReal_one,
    im_div_cexp_neg_pi_mul_add_rpow_eq α z ht]

end Papers.arxiv_2507_06665

end
