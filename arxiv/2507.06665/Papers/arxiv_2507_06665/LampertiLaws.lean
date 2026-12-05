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

public import Papers.arxiv_2507_06665.MittagLefflerLaws
public import Papers.arxiv_2507_06665.MixtureSeries

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Analytic.Binomial

/-!
# Mittag-Leffler Scale Mixtures, Lamperti-Type Laws, and Bondesson's Thorin Density

This module formalizes (under standard Lean axioms) Section 6 and
Section 6.1 of `arXiv:2507.06665v1`:

1. **Mittag-Leffler scale mixtures (Proposition 4)**: density
   $h_{\alpha, \theta; \sigma}(t \mid z)$ and measure $H_{\alpha, \theta; \sigma}(z)$, product law
   $T_{\alpha, \theta, \sigma, z} = S_{\sigma; z} M_{\alpha, \theta}^{1 / \sigma}$, Prabhakar
   Laplace transform $\Gamma(1 + \theta) E^{1 + \theta / \alpha}_{\alpha, 1 + \theta}(-z x^\sigma)$,
   and subcritical ($0 < \sigma < \alpha < 1$) and critical ($\sigma = \alpha$, $0 < z < t^\alpha$)
   Pollard moment-series expansions.
2. **James's polynomially-tilted stable laws**: density
   $f_{\alpha, \theta}(t) = \frac{\Gamma(1 + \theta)}{\Gamma(1 + \theta / \alpha)} t^{-\theta}
   f_\alpha(t \mid 1)$, inverse-power law $S_{\alpha, \theta} \overset{d}{=}
   M_{\alpha, \theta}^{-1 / \alpha}$, and ratio law
   $S_{\alpha; z} / S_{\alpha, \theta} \sim H_{\alpha, \theta; \alpha}(z)$.
3. **Rational Lamperti, Beta-Lamperti, and scale-marginal laws**: specialization at $\theta = 0$,
   $\sigma = \alpha$ to $h_{\alpha, 0; \alpha}(t \mid z)$ with Laplace transform
   $E_\alpha(-z x^\alpha)$, warped Beta-Lamperti pushforward
   $U_{\alpha; z} \overset{d}{=} X_{\alpha; z} / (1 + X_{\alpha; z})$ on $(0, 1)$, and
   scale-marginal pushforward $Z_\alpha \overset{d}{=} X_{\alpha; 1}^\alpha$.
4. **Bondesson's Thorin density and Stieltjes transform (Remark 3)**: Thorin density
   $\tau_\alpha(t \mid \gamma) = \gamma \alpha\,h_{\alpha, 0; \alpha}(t \mid 1)$ for
   $S_{\alpha; 1} G_{\gamma, 1}^{1 / \alpha}$ and equality with $-\frac{d}{ds}\log((1 + s^\alpha)^
   {-\gamma}) = \gamma \alpha s^{\alpha - 1} / (1 + s^\alpha)$ via Stieltjes transformation.

## Main declarations

- **Mittag-Leffler scale mixtures**: `mlMixturePDFReal`, `mlMixturePDF`, `mlMixtureMeasure`,
  `mlMixturePDFReal_eq_integral_mittagLefflerTwoMeasure`, `mlMixturePDFReal_eq_setIntegral`,
  `isProbabilityMeasure_mlMixtureMeasure`,
  `map_mul_rpow_posStableMeasure_prod_mittagLefflerTwoMeasure`,
  `IndepFun.hasLaw_mul_rpow_posStable_mittagLefflerTwo`, `laplace_mlMixturePDFReal`,
  `integral_exp_neg_mul_mlMixtureMeasure`,
  `IndepFun.expect_exp_neg_mul_rpow_posStable_mittagLefflerTwo`,
  `mittagLefflerTwoMoment_eq_gammaRatioMoment`, `hasSum_mlMixturePDFReal_pollard_of_lt`,
  `mlMixturePDFReal_eq_pollardSeries_of_lt`, `hasSum_mlMixturePDFReal_pollard_of_eq`,
  `mlMixturePDFReal_eq_pollardSeries_of_eq`.
- **Polynomially-tilted stable and ratio laws**: `tiltedStablePDFReal`, `tiltedStablePDF`,
  `tiltedStableMeasure`, `tiltedStablePDFReal_zero`, `tiltedStableMeasure_zero`,
  `map_rpow_neg_inv_mittagLefflerTwoMeasure`, `isProbabilityMeasure_tiltedStableMeasure`,
  `HasLaw.rpow_neg_inv_mittagLefflerTwo`, `map_div_posStableMeasure_prod_tiltedStableMeasure`,
  `IndepFun.hasLaw_div_tiltedStable`.
- **Rational Lamperti, Beta-Lamperti, and scale-marginal laws**: `lampertiPDFReal`,
  `lampertiPDF`, `lampertiMeasure`, `mlMixturePDFReal_zero_eq_lampertiPDFReal`,
  `mlMixtureMeasure_zero_eq_lampertiMeasure`, `isProbabilityMeasure_lampertiMeasure`,
  `laplace_lampertiPDFReal`, `integral_exp_neg_mul_lampertiMeasure`,
  `IndepFun.hasLaw_div_posStable_eq_lamperti`, `lampertiBetaPDFReal`, `lampertiBetaPDF`,
  `lampertiBetaMeasure`, `map_div_one_add_lampertiMeasure`,
  `map_div_one_add_mlMixtureMeasure_zero`, `isProbabilityMeasure_lampertiBetaMeasure`,
  `HasLaw.div_one_add_lamperti`, `lampertiScalePDFReal`, `lampertiScalePDF`,
  `lampertiScaleMeasure`, `inv_mul_mlMixturePDFReal_one_eq_lampertiScalePDFReal`,
  `map_rpow_lampertiMeasure_one`, `map_rpow_mlMixtureMeasure_zero_one`,
  `isProbabilityMeasure_lampertiScaleMeasure`, `HasLaw.rpow_lamperti_one`.
- **Bondesson's Thorin density and Stieltjes transform**: `bondessonThorinPDFReal`,
  `bondessonThorinPDFReal_eq_mul_lampertiPDFReal`, `hasDerivAt_neg_log_linnikLaplace`,
  `neg_deriv_log_linnikLaplace`, `stieltjes_bondessonThorinPDFReal`.

## Source correspondence

In `Integral_Representation_2025.tex` (`arXiv:2507.06665v1`):
- Section 6: `\label{prop:ML_rvproduct}`,
  `\label{eq:ML_rvproduct_density_iinfseries}`.
- Section 6.1: `\label{eq:Lamperti_type_rv}`, and Remark 3.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2507_06665

private lemma mittagLefflerTwoMeasure_Iic_zero (α θ : ℝ) :
    mittagLefflerTwoMeasure α θ (Iic 0) = 0 := by
  rw [mittagLefflerTwoMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun t ht ↦ by
      rw [mittagLefflerTwoPDF_def, mittagLefflerTwoPDFReal_of_nonpos α θ ht,
        ENNReal.ofReal_zero], lintegral_zero]

private lemma image_rpow_Ioi_eq {p : ℝ} (hp : p ≠ 0) :
    (fun u : ℝ ↦ u ^ p) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext w; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ Real.rpow_pos_of_pos hu p, fun hw ↦
    ⟨w ^ p⁻¹, Real.rpow_pos_of_pos hw p⁻¹, by
      rw [← Real.rpow_mul hw.le, inv_mul_cancel₀ hp, Real.rpow_one]⟩⟩

private lemma injOn_rpow_Ioi {p : ℝ} (hp : p ≠ 0) : InjOn (fun u : ℝ ↦ u ^ p) (Ioi (0 : ℝ)) := by
  intro u₁ hu₁ u₂ hu₂ heq; have h := congrArg (fun z : ℝ ↦ z ^ p⁻¹) heq; dsimp only at h
  rwa [← Real.rpow_mul (mem_Ioi.mp hu₁).le, ← Real.rpow_mul (mem_Ioi.mp hu₂).le,
    mul_inv_cancel₀ hp, Real.rpow_one, Real.rpow_one] at h

private lemma withDensity_eq_restrict_Ioi_of_nonpos {f : ℝ → ℝ}
    (hf : ∀ t ≤ 0, f t = 0) :
    volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) =
      (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (f t)) := by
  rw [← restrict_withDensity measurableSet_Ioi]
  refine Measure.ext fun s hs ↦ ?_
  have hsub : s \ Ioi (0 : ℝ) ⊆ Iic 0 := fun _ hx ↦ not_lt.mp hx.2
  have h0 : volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) (Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun measurableSet_Iic fun t ht ↦ by rw [hf t ht, ENNReal.ofReal_zero],
      lintegral_zero]
  rw [Measure.restrict_apply hs, ← measure_inter_add_sdiff s (measurableSet_Ioi (a := (0 : ℝ))),
    measure_mono_null hsub h0, add_zero]

/-! ### Section 6 (Proposition 4): Mittag-Leffler Scale Mixture Family -/

/-- Real-valued density $h_{\alpha, \theta; \sigma}(t \mid z) = \int_{(0, \infty)}
f_\sigma(t \mid z u)\,dP_{\alpha, \theta}(u)$ of the Mittag-Leffler scale mixture law
$H_{\alpha, \theta; \sigma}(z)$. -/
noncomputable def mlMixturePDFReal (α θ σ z t : ℝ) : ℝ :=
  stableMixturePDFReal σ z (mittagLefflerTwoMeasure α θ) t
/-- `ℝ≥0∞`-valued Lebesgue density lifting `mlMixturePDFReal α θ σ z`. -/
noncomputable def mlMixturePDF (α θ σ z t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (mlMixturePDFReal α θ σ z t)
/-- Measure $H_{\alpha, \theta; \sigma}(z)$ on $\mathbb{R}$ of the Mittag-Leffler scale mixture
distribution. -/
noncomputable def mlMixtureMeasure (α θ σ z : ℝ) : Measure ℝ :=
  stableMixtureMeasure σ z (mittagLefflerTwoMeasure α θ)

lemma mlMixturePDFReal_def (α θ σ z t : ℝ) :
    mlMixturePDFReal α θ σ z t = stableMixturePDFReal σ z (mittagLefflerTwoMeasure α θ) t := rfl
lemma mlMixturePDF_def (α θ σ z t : ℝ) :
    mlMixturePDF α θ σ z t = ENNReal.ofReal (mlMixturePDFReal α θ σ z t) := rfl
lemma mlMixtureMeasure_def (α θ σ z : ℝ) :
    mlMixtureMeasure α θ σ z = stableMixtureMeasure σ z (mittagLefflerTwoMeasure α θ) := rfl

/-- Pointwise nonnegativity of `mlMixturePDFReal`. -/
theorem mlMixturePDFReal_nonneg (α θ σ z t : ℝ) : 0 ≤ mlMixturePDFReal α θ σ z t :=
  stableMixturePDFReal_nonneg σ z (mittagLefflerTwoMeasure α θ) t

@[simp, grind =] theorem toReal_mlMixturePDF (α θ σ z t : ℝ) :
    (mlMixturePDF α θ σ z t).toReal = mlMixturePDFReal α θ σ z t :=
  ENNReal.toReal_ofReal (mlMixturePDFReal_nonneg α θ σ z t)

/-- For $0 < \sigma < 1$, `mlMixturePDFReal α θ σ z t` vanishes on $t \le 0$. -/
theorem mlMixturePDFReal_of_nonpos_right {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (α θ z : ℝ) {t : ℝ} (ht : t ≤ 0) : mlMixturePDFReal α θ σ z t = 0 :=
  stableMixturePDFReal_of_nonpos_right hσ0 hσ1 z (mittagLefflerTwoMeasure α θ) ht

/-- For $0 < \sigma < 1$, `mlMixtureMeasure α θ σ z` assigns zero mass to $(-\infty, 0]$. -/
theorem mlMixtureMeasure_Iic_zero {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (α θ z : ℝ) :
    mlMixtureMeasure α θ σ z (Iic 0) = 0 :=
  stableMixtureMeasure_Iic_zero hσ0 hσ1 z (mittagLefflerTwoMeasure α θ)

/-- Samples from `mlMixtureMeasure α θ σ z` ($0 < \sigma < 1$) are a.e. strictly positive. -/
theorem ae_pos_mlMixtureMeasure {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (α θ z : ℝ) :
    ∀ᵐ t ∂mlMixtureMeasure α θ σ z, 0 < t :=
  ae_pos_stableMixtureMeasure hσ0 hσ1 z (mittagLefflerTwoMeasure α θ)

/-- Strict positivity of `mlMixturePDFReal α θ σ z t` on $t > 0$ ($0 < \alpha < 1$,
$\theta > -\alpha$, $0 < \sigma < 1$, $z > 0$). -/
theorem mlMixturePDFReal_pos_of_pos {α θ σ z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hz : 0 < z) (ht : 0 < t) : 0 < mlMixturePDFReal α θ σ z t := by
  let _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 hθ
  exact stableMixturePDFReal_pos_of_pos hσ0 hσ1 hz (mittagLefflerTwoMeasure_Iic_zero α θ) ht

/-- Borel measurability of `mlMixturePDFReal α θ σ z` ($0 < \alpha < 1$, $\theta > -\alpha$,
$0 < \sigma < 1$). -/
@[fun_prop] theorem measurable_mlMixturePDFReal {α θ σ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (z : ℝ) :
    Measurable (mlMixturePDFReal α θ σ z) := by
  let _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 hθ
  exact measurable_stableMixturePDFReal hσ0 hσ1 z (mittagLefflerTwoMeasure α θ)

/-- Borel measurability of `mlMixturePDF α θ σ z` ($0 < \alpha < 1$, $\theta > -\alpha$,
$0 < \sigma < 1$). -/
@[fun_prop] theorem measurable_mlMixturePDF {α θ σ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (z : ℝ) :
    Measurable (mlMixturePDF α θ σ z) :=
  (measurable_mlMixturePDFReal hα0 hα1 hθ hσ0 hσ1 z).ennreal_ofReal

/-- Mittag-Leffler measure mixture representation. -/
theorem mlMixturePDFReal_eq_integral_mittagLefflerTwoMeasure (α θ σ z t : ℝ) :
    mlMixturePDFReal α θ σ z t =
      ∫ u in Ioi (0 : ℝ), posStablePDFReal σ (z * u) t ∂mittagLefflerTwoMeasure α θ := rfl

/-- Lebesgue density integral representation of `mlMixturePDFReal`
(`\label{eq:ML_rvproduct_density}`, $0 < \alpha < 1$, $\theta > -\alpha$). -/
theorem mlMixturePDFReal_eq_setIntegral {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (σ z t : ℝ) :
    mlMixturePDFReal α θ σ z t =
      ∫ u in Ioi (0 : ℝ), posStablePDFReal σ (z * u) t * mittagLefflerTwoPDFReal α θ u := by
  rw [mlMixturePDFReal_def, mittagLefflerTwoMeasure_def,
    show mittagLefflerTwoPDF α θ = fun u ↦ ENNReal.ofReal (mittagLefflerTwoPDFReal α θ u) from rfl,
    stableMixturePDFReal_withDensity σ z (measurable_mittagLefflerTwoPDFReal hα0 hα1 θ)
      (mittagLefflerTwoPDFReal_nonneg hα0 hα1 hθ) t]

/-- For $0 < \alpha < 1$, $\theta > -\alpha$, $0 < \sigma < 1$, and $z > 0$,
`mlMixtureMeasure α θ σ z` is a probability measure. -/
theorem isProbabilityMeasure_mlMixtureMeasure {α θ σ z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) :
    IsProbabilityMeasure (mlMixtureMeasure α θ σ z) := by
  let _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 hθ
  exact isProbabilityMeasure_stableMixtureMeasure hσ0 hσ1 hz (mittagLefflerTwoMeasure_Iic_zero α θ)

/-- Integration against `mlMixtureMeasure α θ σ z` ($0 < \alpha < 1$, $\theta > -\alpha$,
$0 < \sigma < 1$) reduces to a half-line Lebesgue integral against `mlMixturePDFReal α θ σ z`. -/
theorem integral_mlMixtureMeasure_eq_setIntegral {α θ σ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (z : ℝ) (g : ℝ → ℝ) :
    ∫ t, g t ∂mlMixtureMeasure α θ σ z =
      ∫ t in Ioi (0 : ℝ), g t * mlMixturePDFReal α θ σ z t := by
  let _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 hθ
  exact integral_stableMixtureMeasure_eq_setIntegral hσ0 hσ1 z (mittagLefflerTwoMeasure α θ) g

/-- Pushforward law of $(s, u) \mapsto s u^{1 / \sigma}$ under `posStableMeasure σ z` $\times$
`mittagLefflerTwoMeasure α θ` (`\label{prop:ML_rvproduct}`(1)). -/
theorem map_mul_rpow_posStableMeasure_prod_mittagLefflerTwoMeasure {α θ σ z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) :
    (((posStableMeasure σ z).prod (mittagLefflerTwoMeasure α θ)).map
      (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ (1 / σ))) = mlMixtureMeasure α θ σ z := by
  let _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 hθ
  rw [mlMixtureMeasure_def]
  exact map_mul_rpow_posStableMeasure_prod hσ0 hσ1 hz (mittagLefflerTwoMeasure_Iic_zero α θ)

/-- Product random-variable law $S_{\sigma; z} M_{\alpha, \theta}^{1 / \sigma} \sim
\mathrm{mlMixtureMeasure}\;\alpha\;\theta\;\sigma\;z$ (`\label{prop:ML_rvproduct}`(1)). -/
theorem IndepFun.hasLaw_mul_rpow_posStable_mittagLefflerTwo
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S M : Ω → ℝ} {α θ σ z : ℝ}
    (hSM : IndepFun S M P)
    (hS : HasLaw S (posStableMeasure σ z) P) (hM : HasLaw M (mittagLefflerTwoMeasure α θ) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) :
    HasLaw (fun ω ↦ S ω * M ω ^ (1 / σ)) (mlMixtureMeasure α θ σ z) P := by
  let _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 hθ
  rw [mlMixtureMeasure_def]
  exact IndepFun.hasLaw_mul_rpow_posStable hSM hS hM hσ0 hσ1 hz
    (mittagLefflerTwoMeasure_Iic_zero α θ)

/-- Laplace transform of `mlMixturePDFReal` (`\label{eq:ML_densityLT}`, $x \ge 0$):
$\int_0^\infty e^{-x t} h_{\alpha, \theta; \sigma}(t \mid z)\,dt =
\Gamma(1 + \theta) E^{1 + \theta / \alpha}_{\alpha, 1 + \theta}(-z x^\sigma)$. -/
theorem laplace_mlMixturePDFReal {α θ σ z x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * mlMixturePDFReal α θ σ z t =
      Real.Gamma (1 + θ) * Real.prabhakar α (1 + θ) (1 + θ / α) (-(z * x ^ σ)) := by
  let _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 hθ
  have hzx : 0 ≤ z * x ^ σ := mul_nonneg hz.le (Real.rpow_nonneg hx σ)
  simp_rw [mlMixturePDFReal_def]
  rw [laplace_stableMixturePDFReal hσ0 hσ1 hz (mittagLefflerTwoMeasure_Iic_zero α θ) hx,
    integral_exp_neg_mul_mittagLefflerTwoMeasure hα0 hα1 hθ hzx]

/-- Laplace-Stieltjes transform of `mlMixtureMeasure` (`\label{eq:ML_densityLT}`, $x \ge 0$). -/
theorem integral_exp_neg_mul_mlMixtureMeasure {α θ σ z x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ t, Real.exp (-(x * t)) ∂mlMixtureMeasure α θ σ z =
      Real.Gamma (1 + θ) * Real.prabhakar α (1 + θ) (1 + θ / α) (-(z * x ^ σ)) := by
  rw [integral_mlMixtureMeasure_eq_setIntegral hα0 hα1 hθ hσ0 hσ1,
    laplace_mlMixturePDFReal hα0 hα1 hθ hσ0 hσ1 hz hx]

/-- Expectation Laplace transform $\mathbb{E}[e^{-x S_{\sigma; z} M_{\alpha, \theta}^{1 / \sigma}}]
= \Gamma(1 + \theta) E^{1 + \theta / \alpha}_{\alpha, 1 + \theta}(-z x^\sigma)$
(`\label{eq:ML_densityLT}`, $x \ge 0$). -/
theorem IndepFun.expect_exp_neg_mul_rpow_posStable_mittagLefflerTwo
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S M : Ω → ℝ} {α θ σ z x : ℝ}
    (hSM : IndepFun S M P)
    (hS : HasLaw S (posStableMeasure σ z) P) (hM : HasLaw M (mittagLefflerTwoMeasure α θ) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ ω, Real.exp (-(x * (S ω * M ω ^ (1 / σ)))) ∂P =
      Real.Gamma (1 + θ) * Real.prabhakar α (1 + θ) (1 + θ / α) (-(z * x ^ σ)) := by
  let _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 hθ
  have hM_int := hM.integral_comp (f := fun u : ℝ ↦ Real.exp (-(z * x ^ σ * u))) (by fun_prop)
  dsimp only [Function.comp_def] at hM_int
  rw [IndepFun.expect_exp_neg_mul_rpow_posStable hSM hS hM hσ0 hσ1 hz
      (mittagLefflerTwoMeasure_Iic_zero α θ) hx,
    hM_int, integral_exp_neg_mul_mittagLefflerTwoMeasure hα0 hα1 hθ
      (mul_nonneg hz.le (Real.rpow_nonneg hx σ))]

/-- Identification of `mittagLefflerTwoMoment α θ k` as `gammaRatioMoment α (1 + θ) (1 + θ / α) k`.
-/
lemma mittagLefflerTwoMoment_eq_gammaRatioMoment (α θ : ℝ) (k : ℕ) :
    mittagLefflerTwoMoment α θ k = gammaRatioMoment α (1 + θ) (1 + θ / α) k := by
  rw [mittagLefflerTwoMoment_def, gammaRatioMoment_def]; congr 2 <;> ring_nf

private lemma mittagLefflerTwoMeasure_gammaRatioMoment_hyps {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    (∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k)
      ((mittagLefflerTwoMeasure α θ).restrict (Ioi 0))) ∧
    (∀ k : ℕ, ∫ u in Ioi 0, u ^ k ∂mittagLefflerTwoMeasure α θ =
      gammaRatioMoment α (1 + θ) (1 + θ / α) k) := by
  have hrest : (mittagLefflerTwoMeasure α θ).restrict (Ioi 0) = mittagLefflerTwoMeasure α θ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]; simpa only [mem_Ioi, not_lt, ← Iic_def] using mittagLefflerTwoMeasure_Iic_zero α θ
  refine ⟨fun k ↦ by rw [hrest]; exact integrable_pow_mittagLefflerTwoMeasure hα0 hα1 hθ k,
    fun k ↦ ?_⟩
  conv_lhs => rw [hrest]
  rw [integral_pow_mittagLefflerTwoMeasure hα0 hα1 hθ k,
    mittagLefflerTwoMoment_eq_gammaRatioMoment]

/-- Subcritical ($0 < \sigma < \alpha < 1$) Pollard moment-series expansion (in `HasSum` form
starting at $k = 1$) of `mlMixturePDFReal α θ σ z t` (`\label{eq:ML_rvproduct_density_iinfseries}`,
`\label{prop:ML_rvproduct}`(3)). -/
theorem hasSum_mlMixturePDFReal_pollard_of_lt {α θ σ z t : ℝ}
    (hσ0 : 0 < σ) (hσα : σ < α) (hα1 : α < 1) (hθ : -α < θ) (hz : 0 < z) (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ pollardMixtureSeriesTerm σ z t (mittagLefflerTwoMoment α θ) (k + 1))
      (mlMixturePDFReal α θ σ z t) := by
  have hα0 : 0 < α := hσ0.trans hσα
  have hc : 0 < 1 + θ / α := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith); linarith
  obtain ⟨hmom_int, hmom_eq⟩ := mittagLefflerTwoMeasure_gammaRatioMoment_hyps hα0 hα1 hθ
  have h := hasSum_stableMixturePDFReal_of_gammaRatioMoment_lt hσ0 hσα hα1 (by linarith) hc hz ht
    (mittagLefflerTwoMeasure_Iic_zero α θ) hmom_int hmom_eq
  rwa [show gammaRatioMoment α (1 + θ) (1 + θ / α) = mittagLefflerTwoMoment α θ from
    funext fun k ↦ (mittagLefflerTwoMoment_eq_gammaRatioMoment α θ k).symm] at h

/-- Subcritical ($0 < \sigma < \alpha < 1$) `tsum` Pollard moment-series formula for
`mlMixturePDFReal α θ σ z t`. -/
theorem mlMixturePDFReal_eq_pollardSeries_of_lt {α θ σ z t : ℝ}
    (hσ0 : 0 < σ) (hσα : σ < α) (hα1 : α < 1) (hθ : -α < θ) (hz : 0 < z) (ht : 0 < t) :
    mlMixturePDFReal α θ σ z t =
      ∑' k : ℕ, pollardMixtureSeriesTerm σ z t (mittagLefflerTwoMoment α θ) (k + 1) :=
  (hasSum_mlMixturePDFReal_pollard_of_lt hσ0 hσα hα1 hθ hz ht).tsum_eq.symm

/-- Critical ($\sigma = \alpha \in (0, 1)$) Pollard moment-series expansion (in `HasSum` form
starting at $k = 1$) of `mlMixturePDFReal α θ α z t` on $0 < z < t^\alpha$
(`\label{eq:ML_rvproduct_density_iinfseries}`, `\label{prop:ML_rvproduct}`(3)). -/
theorem hasSum_mlMixturePDFReal_pollard_of_eq {α θ z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hz : 0 < z) (ht : 0 < t) (hzt : z < t ^ α) :
    HasSum (fun k : ℕ ↦ pollardMixtureSeriesTerm α z t (mittagLefflerTwoMoment α θ) (k + 1))
      (mlMixturePDFReal α θ α z t) := by
  have hc : 0 < 1 + θ / α := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith); linarith
  obtain ⟨hmom_int, hmom_eq⟩ := mittagLefflerTwoMeasure_gammaRatioMoment_hyps hα0 hα1 hθ
  have h := hasSum_stableMixturePDFReal_of_gammaRatioMoment_eq hα0 hα1 (by linarith) hc hz ht hzt
    (mittagLefflerTwoMeasure_Iic_zero α θ) hmom_int hmom_eq
  rwa [show gammaRatioMoment α (1 + θ) (1 + θ / α) = mittagLefflerTwoMoment α θ from
    funext fun k ↦ (mittagLefflerTwoMoment_eq_gammaRatioMoment α θ k).symm] at h

/-- Critical ($\sigma = \alpha \in (0, 1)$) `tsum` Pollard moment-series formula for
`mlMixturePDFReal α θ α z t` on $0 < z < t^\alpha$.
-/
theorem mlMixturePDFReal_eq_pollardSeries_of_eq {α θ z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hz : 0 < z) (ht : 0 < t) (hzt : z < t ^ α) :
    mlMixturePDFReal α θ α z t =
      ∑' k : ℕ, pollardMixtureSeriesTerm α z t (mittagLefflerTwoMoment α θ) (k + 1) :=
  (hasSum_mlMixturePDFReal_pollard_of_eq hα0 hα1 hθ hz ht hzt).tsum_eq.symm

/-! ### Section 6.1: Polynomially-Tilted Stable Law and Lamperti-Type Ratios -/

/-- Real-valued density
$$f_{\alpha, \theta}(t) = \frac{\Gamma(1 + \theta)}{\Gamma(1 + \theta / \alpha)}\,t^{-\theta}
f_\alpha(t \mid 1)$$
on $(0, \infty)$ (extended by $0$ on $(-\infty, 0]$) of James's polynomially-tilted $\alpha$-stable
random variable $S_{\alpha, \theta}$. -/
noncomputable def tiltedStablePDFReal (α θ t : ℝ) : ℝ :=
  if 0 < t then
    Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α) * t ^ (-θ) * posStablePDFReal α 1 t
  else 0
/-- `ℝ≥0∞`-valued Lebesgue density lifting `tiltedStablePDFReal α θ`. -/
noncomputable def tiltedStablePDF (α θ t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (tiltedStablePDFReal α θ t)
/-- Probability measure on $\mathbb{R}$ of the polynomially-tilted $\alpha$-stable distribution
$S_{\alpha, \theta}$. -/
noncomputable def tiltedStableMeasure (α θ : ℝ) : Measure ℝ :=
  volume.withDensity (tiltedStablePDF α θ)

lemma tiltedStablePDFReal_def (α θ t : ℝ) : tiltedStablePDFReal α θ t =
    if 0 < t then Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α) * t ^ (-θ) *
      posStablePDFReal α 1 t else 0 := rfl
lemma tiltedStablePDF_def (α θ t : ℝ) :
    tiltedStablePDF α θ t = ENNReal.ofReal (tiltedStablePDFReal α θ t) := rfl
lemma tiltedStableMeasure_def (α θ : ℝ) :
    tiltedStableMeasure α θ = volume.withDensity (tiltedStablePDF α θ) := rfl

@[simp, grind =] theorem tiltedStablePDFReal_of_pos (α θ : ℝ) {t : ℝ} (ht : 0 < t) :
    tiltedStablePDFReal α θ t =
      Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α) * t ^ (-θ) * posStablePDFReal α 1 t := by
  rw [tiltedStablePDFReal_def, ite_eq_left ht]

@[simp, grind =] theorem tiltedStablePDFReal_of_nonpos (α θ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    tiltedStablePDFReal α θ t = 0 := by
  rw [tiltedStablePDFReal_def, ite_eq_right ht.not_gt]

/-- At $\theta = 0$ ($0 < \alpha < 1$), `tiltedStablePDFReal α 0 t` reduces to
`posStablePDFReal α 1 t`. -/
@[simp, grind =] theorem tiltedStablePDFReal_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    tiltedStablePDFReal α 0 t = posStablePDFReal α 1 t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [tiltedStablePDFReal_of_nonpos α 0 ht, posStablePDFReal_of_nonpos_right hα0 hα1 1 ht]
  · simp [tiltedStablePDFReal_of_pos α 0 ht]

/-- At $\theta = 0$ ($0 < \alpha < 1$), `tiltedStableMeasure α 0` coincides with
`posStableMeasure α 1`. -/
@[simp, grind =] theorem tiltedStableMeasure_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    tiltedStableMeasure α 0 = posStableMeasure α 1 := by
  rw [tiltedStableMeasure_def, posStableMeasure_eq_withDensity hα0 hα1 one_pos]
  congr 1; ext t
  rw [tiltedStablePDF_def, tiltedStablePDFReal_zero hα0 hα1 t, posStablePDF_def]

/-- Pointwise nonnegativity of `tiltedStablePDFReal α θ` for $0 < \alpha < 1$ and
$\theta > -\alpha$. -/
theorem tiltedStablePDFReal_nonneg {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (t : ℝ) :
    0 ≤ tiltedStablePDFReal α θ t := by
  rw [tiltedStablePDFReal_def]; split_ifs with ht
  · have h1θα : 0 < 1 + θ / α := by
      have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith); linarith
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + θ)
    have := Real.Gamma_pos_of_pos h1θα
    have := Real.rpow_pos_of_pos ht (-θ)
    have := posStablePDFReal_nonneg α 1 t
    positivity
  · exact le_rfl

@[simp, grind =] theorem toReal_tiltedStablePDF {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (t : ℝ) :
    (tiltedStablePDF α θ t).toReal = tiltedStablePDFReal α θ t :=
  ENNReal.toReal_ofReal (tiltedStablePDFReal_nonneg hα0 hα1 hθ t)

/-- Borel measurability of `tiltedStablePDFReal α θ`. -/
@[fun_prop] theorem measurable_tiltedStablePDFReal (α θ : ℝ) :
    Measurable (tiltedStablePDFReal α θ) :=
  Measurable.ite measurableSet_Ioi
    ((measurable_const.mul (measurable_id.pow_const (-θ))).mul (measurable_posStablePDFReal α 1))
    measurable_const

/-- Borel measurability of `tiltedStablePDF α θ`. -/
@[fun_prop] theorem measurable_tiltedStablePDF (α θ : ℝ) : Measurable (tiltedStablePDF α θ) :=
  (measurable_tiltedStablePDFReal α θ).ennreal_ofReal

/-- `tiltedStableMeasure α θ` assigns zero mass to $(-\infty, 0]$. -/
theorem tiltedStableMeasure_Iic_zero (α θ : ℝ) : tiltedStableMeasure α θ (Iic 0) = 0 := by
  rw [tiltedStableMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun t ht ↦ by
      rw [tiltedStablePDF_def, tiltedStablePDFReal_of_nonpos α θ ht, ENNReal.ofReal_zero],
    lintegral_zero]

/-- Samples from `tiltedStableMeasure α θ` are almost everywhere strictly positive. -/
theorem ae_pos_tiltedStableMeasure (α θ : ℝ) : ∀ᵐ t ∂tiltedStableMeasure α θ, 0 < t := by
  rw [ae_iff]; simpa only [not_lt, ← Iic_def] using tiltedStableMeasure_Iic_zero α θ

/-- Inverse-power law $S_{\alpha, \theta} \overset{d}{=} M_{\alpha, \theta}^{-1 / \alpha}$
(`0 < α < 1`, `θ ∈ ℝ`): pushing `mittagLefflerTwoMeasure α θ` forward along
$u \mapsto u^{-1 / \alpha}$ yields `tiltedStableMeasure α θ`. -/
theorem map_rpow_neg_inv_mittagLefflerTwoMeasure {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (θ : ℝ) :
    (mittagLefflerTwoMeasure α θ).map (fun u : ℝ ↦ u ^ (-1 / α)) =
      tiltedStableMeasure α θ := by
  let φ : ℝ → ℝ := fun u ↦ u ^ (-1 / α)
  let ψ : ℝ → ℝ := fun t ↦ t ^ (-α)
  have hφ_m : Measurable φ := measurable_id.pow_const (-1 / α)
  have hp : -α ≠ 0 := neg_ne_zero.mpr hα0.ne'
  ext S hS
  have hInd : Measurable ((φ ⁻¹' S).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator (hφ_m hS)
  rw [Measure.map_apply hφ_m hS, ← lintegral_indicator_one (hφ_m hS),
    mittagLefflerTwoMeasure_def,
    show mittagLefflerTwoPDF α θ = fun t ↦ ENNReal.ofReal (mittagLefflerTwoPDFReal α θ t) from rfl,
    withDensity_eq_restrict_Ioi_of_nonpos (fun t ht ↦ mittagLefflerTwoPDFReal_of_nonpos α θ ht),
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_mittagLefflerTwoPDFReal hα0 hα1 θ).ennreal_ofReal hInd,
    ← image_rpow_Ioi_eq hp,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun t ht ↦ (Real.hasDerivAt_rpow_const (p := -α)
        (Or.inl (mem_Ioi.mp ht).ne')).hasDerivWithinAt) (injOn_rpow_Ioi hp),
    tiltedStableMeasure_def, withDensity_apply _ hS, ← lintegral_indicator hS]
  have hcompl : ∫⁻ t in (Ioi (0 : ℝ))ᶜ, S.indicator (tiltedStablePDF α θ) t = 0 :=
    (setLIntegral_congr_fun measurableSet_Ioi.compl (g := fun _ ↦ 0) fun t ht ↦ by
      by_cases htS : t ∈ S
      · simp [indicator_of_mem htS, tiltedStablePDF_def,
          tiltedStablePDFReal_of_nonpos α θ (not_lt.mp ht)]
      · simp [indicator_of_notMem htS]).trans lintegral_zero
  rw [← lintegral_add_compl (S.indicator (tiltedStablePDF α θ)) measurableSet_Ioi, hcompl,
    add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hφψ : φ (ψ t) = t := by
    dsimp only [φ, ψ]; rw [← Real.rpow_mul ht0.le, show -α * (-1 / α) = 1 by field_simp [hα0.ne'],
      Real.rpow_one]
  have hjac : |-α * t ^ (-α - 1)| = α * t ^ (-α - 1) := by
    rw [show -α * t ^ (-α - 1) = -(α * t ^ (-α - 1)) by ring, abs_neg,
      abs_of_pos (mul_pos hα0 (Real.rpow_pos_of_pos ht0 _))]
  dsimp only [Pi.mul_apply]
  by_cases htS : t ∈ S
  · have hmem : ψ t ∈ φ ⁻¹' S := by simpa only [mem_preimage, hφψ] using htS
    have hψ0 : 0 < ψ t := Real.rpow_pos_of_pos ht0 (-α)
    have hψ_inv : ψ t ^ (-1 / α) = t := hφψ
    have hψ_pow : α * t ^ (-α - 1) * (Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α) * α⁻¹ *
        posStablePDFReal α 1 t * (ψ t) ^ ((θ - 1) / α - 1)) =
        Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α) * t ^ (-θ) * posStablePDFReal α 1 t := by
      dsimp only [ψ]
      rw [← Real.rpow_mul ht0.le]
      have hexp : -α - 1 + -α * ((θ - 1) / α - 1) = -θ := by field_simp [hα0.ne']; ring
      calc α * t ^ (-α - 1) *
              (Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α) * α⁻¹ *
                posStablePDFReal α 1 t * t ^ (-α * ((θ - 1) / α - 1)))
          _ = (α * α⁻¹) * (Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α)) *
                (t ^ (-α - 1) * t ^ (-α * ((θ - 1) / α - 1))) * posStablePDFReal α 1 t := by ring
          _ = Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α) * t ^ (-θ) * posStablePDFReal α 1 t := by
                rw [mul_inv_cancel₀ hα0.ne', one_mul, ← Real.rpow_add ht0, hexp]
    rw [indicator_of_mem hmem, Pi.one_apply, mul_one, indicator_of_mem htS, hjac,
      mittagLefflerTwoPDFReal_eq_posStablePDFReal_rpow hα0 hα1 θ hψ0,
      hψ_inv, ← ENNReal.ofReal_mul (mul_pos hα0 (Real.rpow_pos_of_pos ht0 _)).le, hψ_pow,
      tiltedStablePDF_def, tiltedStablePDFReal_of_pos α θ ht0]
  · have hnmem : ψ t ∉ φ ⁻¹' S := by simpa only [mem_preimage, hφψ] using htS
    rw [indicator_of_notMem hnmem, mul_zero, mul_zero, indicator_of_notMem htS]

/-- For $0 < \alpha < 1$ and $\theta > -\alpha$, `tiltedStableMeasure α θ` is a probability
measure. -/
theorem isProbabilityMeasure_tiltedStableMeasure {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    IsProbabilityMeasure (tiltedStableMeasure α θ) := by
  let _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 hθ
  rw [← map_rpow_neg_inv_mittagLefflerTwoMeasure hα0 hα1 θ]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Random-variable inverse-power law: if
$M \sim \mathrm{ML}(\alpha, \theta)$ ($0 < \alpha < 1$, $\theta \in \mathbb{R}$), then
$M^{-1 / \alpha} \sim \mathrm{tiltedStableMeasure}\;\alpha\;\theta$. -/
theorem HasLaw.rpow_neg_inv_mittagLefflerTwo
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {M : Ω → ℝ} {α θ : ℝ}
    (hM : HasLaw M (mittagLefflerTwoMeasure α θ) P)
    (hα0 : 0 < α) (hα1 : α < 1) :
    HasLaw (fun ω ↦ M ω ^ (-1 / α)) (tiltedStableMeasure α θ) P :=
  HasLaw.fun_comp ⟨(measurable_id.pow_const (-1 / α)).aemeasurable,
    map_rpow_neg_inv_mittagLefflerTwoMeasure hα0 hα1 θ⟩ hM

/-- James's Lamperti-type ratio law (`\label{eq:Lamperti_type_rv}`, $0 < \alpha < 1$,
$\theta > -\alpha$, $z > 0$): for independent $S_1 \sim F_\alpha(\cdot \mid z)$ and
$S_2 \sim \mathrm{tiltedStableMeasure}\;\alpha\;\theta$, the ratio $S_1 / S_2$ has law
$H_{\alpha, \theta; \alpha}(z)$. -/
theorem IndepFun.hasLaw_div_tiltedStable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S₁ S₂ : Ω → ℝ} {α θ z : ℝ}
    (hS : IndepFun S₁ S₂ P)
    (hS₁ : HasLaw S₁ (posStableMeasure α z) P) (hS₂ : HasLaw S₂ (tiltedStableMeasure α θ) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hz : 0 < z) :
    HasLaw (fun ω ↦ S₁ ω / S₂ ω) (mlMixtureMeasure α θ α z) P := by
  let _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 hθ
  have hS₂_pos : ∀ᵐ ω ∂P, 0 < S₂ ω :=
    (hS₂.ae_iff (measurable_const.lt measurable_id)).mpr (ae_pos_tiltedStableMeasure α θ)
  have hmap_M : (tiltedStableMeasure α θ).map (fun s : ℝ ↦ s ^ (-α)) =
      mittagLefflerTwoMeasure α θ := by
    rw [← map_rpow_neg_inv_mittagLefflerTwoMeasure hα0 hα1 θ,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hae : ((fun s : ℝ ↦ s ^ (-α)) ∘ (fun u : ℝ ↦ u ^ (-1 / α))) =ᵐ[mittagLefflerTwoMeasure α θ]
        id := by
      have hu_pos : ∀ᵐ u ∂mittagLefflerTwoMeasure α θ, 0 < u := by
        rw [ae_iff]; simpa only [not_lt, ← Iic_def] using mittagLefflerTwoMeasure_Iic_zero α θ
      filter_upwards [hu_pos] with u hu
      dsimp only [Function.comp_apply, id_eq]
      rw [← Real.rpow_mul hu.le, show -1 / α * -α = 1 by field_simp [hα0.ne'], Real.rpow_one]
    rw [Measure.map_congr hae, Measure.map_id]
  have hM : HasLaw (fun ω ↦ S₂ ω ^ (-α)) (mittagLefflerTwoMeasure α θ) P :=
    HasLaw.fun_comp ⟨(measurable_id.pow_const (-α)).aemeasurable, hmap_M⟩ hS₂
  have hSM : IndepFun S₁ (fun ω ↦ S₂ ω ^ (-α)) P :=
    hS.comp measurable_id (measurable_id.pow_const (-α))
  have hprod := IndepFun.hasLaw_mul_rpow_posStable_mittagLefflerTwo
    hSM hS₁ hM hα0 hα1 hθ hα0 hα1 hz
  refine hprod.congr ?_
  filter_upwards [hS₂_pos] with ω hω
  rw [← Real.rpow_mul hω.le, show -α * (1 / α) = -1 by field_simp [hα0.ne'],
    Real.rpow_neg_one, div_eq_mul_inv]

/-- Product-measure pushforward form of James's Lamperti-type ratio law. -/
theorem map_div_posStableMeasure_prod_tiltedStableMeasure {α θ z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hz : 0 < z) :
    (((posStableMeasure α z).prod (tiltedStableMeasure α θ)).map
      (fun p : ℝ × ℝ ↦ p.1 / p.2)) = mlMixtureMeasure α θ α z := by
  let _ := isProbabilityMeasure_posStableMeasure hα0 hα1 z
  let _ := isProbabilityMeasure_tiltedStableMeasure hα0 hα1 hθ
  have hfst : HasLaw Prod.fst (posStableMeasure α z)
      ((posStableMeasure α z).prod (tiltedStableMeasure α θ)) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hsnd : HasLaw Prod.snd (tiltedStableMeasure α θ)
      ((posStableMeasure α z).prod (tiltedStableMeasure α θ)) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hind : IndepFun Prod.fst Prod.snd
      ((posStableMeasure α z).prod (tiltedStableMeasure α θ)) :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr ⟨aemeasurable_id, Measure.map_id⟩
  exact (IndepFun.hasLaw_div_tiltedStable hind hfst hsnd hα0 hα1 hθ hz).map_eq

/-! ### Section 6.1: Rational Lamperti, Warped Beta-Lamperti, and Scale-Marginal Laws -/

/-- Real-valued density
$$h_{\alpha, 0; \alpha}(t \mid z) = \frac{\sin(\pi \alpha)}{\pi}\,
\frac{z\,t^{\alpha - 1}}{z^2 + 2 z t^\alpha \cos(\pi \alpha) + t^{2 \alpha}}$$
on $(0, \infty)$ (extended by $0$ on $(-\infty, 0]$) of the rational Lamperti distribution. -/
noncomputable def lampertiPDFReal (α z t : ℝ) : ℝ :=
  if 0 < t then
    Real.sin (Real.pi * α) / Real.pi *
      (z * t ^ (α - 1) / (z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α)))
  else 0
/-- `ℝ≥0∞`-valued Lebesgue density lifting `lampertiPDFReal α z`. -/
noncomputable def lampertiPDF (α z t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lampertiPDFReal α z t)
/-- Measure $H_{\alpha, 0; \alpha}(z)$ on $\mathbb{R}$ of the rational Lamperti distribution. -/
noncomputable def lampertiMeasure (α z : ℝ) : Measure ℝ :=
  volume.withDensity (lampertiPDF α z)

lemma lampertiPDFReal_def (α z t : ℝ) : lampertiPDFReal α z t =
    if 0 < t then Real.sin (Real.pi * α) / Real.pi *
      (z * t ^ (α - 1) / (z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α)))
    else 0 := rfl
lemma lampertiPDF_def (α z t : ℝ) :
    lampertiPDF α z t = ENNReal.ofReal (lampertiPDFReal α z t) := rfl
lemma lampertiMeasure_def (α z : ℝ) :
    lampertiMeasure α z = volume.withDensity (lampertiPDF α z) := rfl

@[simp, grind =] theorem lampertiPDFReal_of_pos (α z : ℝ) {t : ℝ} (ht : 0 < t) :
    lampertiPDFReal α z t = Real.sin (Real.pi * α) / Real.pi *
      (z * t ^ (α - 1) / (z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α))) := by
  rw [lampertiPDFReal_def, ite_eq_left ht]

@[simp, grind =] theorem lampertiPDFReal_of_nonpos (α z : ℝ) {t : ℝ} (ht : t ≤ 0) :
    lampertiPDFReal α z t = 0 := by
  rw [lampertiPDFReal_def, ite_eq_right ht.not_gt]

/-- Pointwise nonnegativity of `lampertiPDFReal α z` for $0 < \alpha < 1$ and $z \ge 0$. -/
theorem lampertiPDFReal_nonneg {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 ≤ z) (t : ℝ) :
    0 ≤ lampertiPDFReal α z t := by
  rw [lampertiPDFReal_def]; split_ifs with ht
  · rcases hz.eq_or_lt with rfl | hz_pos
    · simp
    · have hsin : 0 < Real.sin (Real.pi * α) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      have hden := lampertiDenom_pos hα0 hα1 hz_pos ht
      have := Real.rpow_pos_of_pos ht (α - 1)
      positivity
  · exact le_rfl

/-- Strict positivity of `lampertiPDFReal α z t` for $0 < \alpha < 1$, $z > 0$, and $t > 0$. -/
theorem lampertiPDFReal_pos {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    0 < lampertiPDFReal α z t := by
  rw [lampertiPDFReal_of_pos α z ht]
  have hsin : 0 < Real.sin (Real.pi * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hden := lampertiDenom_pos hα0 hα1 hz ht
  have := Real.rpow_pos_of_pos ht (α - 1)
  positivity

@[simp, grind =] theorem toReal_lampertiPDF {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 ≤ z) (t : ℝ) :
    (lampertiPDF α z t).toReal = lampertiPDFReal α z t :=
  ENNReal.toReal_ofReal (lampertiPDFReal_nonneg hα0 hα1 hz t)

/-- Borel measurability of `lampertiPDFReal α z`. -/
@[fun_prop] theorem measurable_lampertiPDFReal (α z : ℝ) : Measurable (lampertiPDFReal α z) := by
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hm_num : Measurable fun t : ℝ ↦ z * t ^ (α - 1) :=
    measurable_const.mul (measurable_id.pow_const (α - 1))
  have hm_den : Measurable fun t : ℝ ↦
      z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α) :=
    (measurable_const.add
      ((measurable_const.mul (measurable_id.pow_const α)).mul measurable_const)).add
      (measurable_id.pow_const (2 * α))
  exact measurable_const.mul (hm_num.div hm_den)

/-- Borel measurability of `lampertiPDF α z`. -/
@[fun_prop] theorem measurable_lampertiPDF (α z : ℝ) : Measurable (lampertiPDF α z) :=
  (measurable_lampertiPDFReal α z).ennreal_ofReal

/-- `lampertiMeasure α z` assigns zero mass to $(-\infty, 0]$. -/
theorem lampertiMeasure_Iic_zero (α z : ℝ) : lampertiMeasure α z (Iic 0) = 0 := by
  rw [lampertiMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun t ht ↦ by
      rw [lampertiPDF_def, lampertiPDFReal_of_nonpos α z ht, ENNReal.ofReal_zero],
    lintegral_zero]

/-- Closed-form Lamperti identity (`\label{eq:hPollard5}`, $0 < \alpha < 1$, $z > 0$):
$h_{\alpha, 0; \alpha}(t \mid z) = \mathrm{lampertiPDFReal}\;\alpha\;z\;t$ on $\mathbb{R}$. -/
theorem mlMixturePDFReal_zero_eq_lampertiPDFReal {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (t : ℝ) :
    mlMixturePDFReal α 0 α z t = lampertiPDFReal α z t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [mlMixturePDFReal_of_nonpos_right hα0 hα1 α 0 z ht, lampertiPDFReal_of_nonpos α z ht]
  · let _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 (neg_neg_of_pos hα0)
    obtain ⟨hmom_int, hmom_eq⟩ :=
      mittagLefflerTwoMeasure_gammaRatioMoment_hyps hα0 hα1 (neg_neg_of_pos hα0)
    have hmom_one : ∀ k : ℕ, ∫ u in Ioi 0, u ^ k ∂mittagLefflerTwoMeasure α 0 =
        gammaRatioMoment α 1 1 k := fun k ↦ by
      simpa only [add_zero, zero_div] using hmom_eq k
    rw [mlMixturePDFReal_def,
      stableMixturePDFReal_eq_lamperti_of_gammaRatioMoment_one hα0 hα1 hz ht
        (mittagLefflerTwoMeasure_Iic_zero α 0) hmom_int hmom_one,
      lampertiPDFReal_of_pos α z ht]

/-- Measure-level identification `mlMixtureMeasure α 0 α z = lampertiMeasure α z`
(`\label{eq:hPollard5}`, $0 < \alpha < 1$, $z > 0$). -/
theorem mlMixtureMeasure_zero_eq_lampertiMeasure {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    mlMixtureMeasure α 0 α z = lampertiMeasure α z := by
  rw [mlMixtureMeasure_def, stableMixtureMeasure_def, lampertiMeasure_def]
  congr 1; ext t
  rw [stableMixturePDF_def, lampertiPDF_def,
    ← mlMixturePDFReal_def α 0 α z t, mlMixturePDFReal_zero_eq_lampertiPDFReal hα0 hα1 hz t]

/-- For $0 < \alpha < 1$ and $z > 0$, `lampertiMeasure α z` is a probability measure. -/
theorem isProbabilityMeasure_lampertiMeasure {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    IsProbabilityMeasure (lampertiMeasure α z) := by
  rw [← mlMixtureMeasure_zero_eq_lampertiMeasure hα0 hα1 hz]
  exact isProbabilityMeasure_mlMixtureMeasure hα0 hα1 (neg_neg_of_pos hα0) hα0 hα1 hz

/-- Integration against `lampertiMeasure α z` reduces to a half-line Lebesgue integral against
`lampertiPDFReal α z`. -/
theorem integral_lampertiMeasure_eq_setIntegral {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (g : ℝ → ℝ) :
    ∫ t, g t ∂lampertiMeasure α z = ∫ t in Ioi (0 : ℝ), g t * lampertiPDFReal α z t := by
  rw [← mlMixtureMeasure_zero_eq_lampertiMeasure hα0 hα1 hz,
    integral_mlMixtureMeasure_eq_setIntegral hα0 hα1 (neg_neg_of_pos hα0) hα0 hα1]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [mlMixturePDFReal_zero_eq_lampertiPDFReal hα0 hα1 hz t]

/-- Laplace transform of the rational Lamperti density (`\label{eq:hPollard5}`, line 1095,
$0 < \alpha < 1$, $z > 0$, $x \ge 0$):
$\int_0^\infty e^{-x t} h_{\alpha, 0; \alpha}(t \mid z)\,dt = E_\alpha(-z x^\alpha)$. -/
theorem laplace_lampertiPDFReal {α z x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * lampertiPDFReal α z t =
      Real.mittagLefflerOne α (-(z * x ^ α)) := by
  have h := laplace_mlMixturePDFReal hα0 hα1 (neg_neg_of_pos hα0) hα0 hα1 hz hx
  simp only [add_zero, zero_div, Real.Gamma_one, one_mul, prabhakar_one_one] at h
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [mlMixturePDFReal_zero_eq_lampertiPDFReal hα0 hα1 hz t]

/-- Laplace-Stieltjes transform of `lampertiMeasure` (`\label{eq:hPollard5}`, $x \ge 0$). -/
theorem integral_exp_neg_mul_lampertiMeasure {α z x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ t, Real.exp (-(x * t)) ∂lampertiMeasure α z =
      Real.mittagLefflerOne α (-(z * x ^ α)) := by
  rw [integral_lampertiMeasure_eq_setIntegral hα0 hα1 hz,
    laplace_lampertiPDFReal hα0 hα1 hz hx]

/-- Stable-ratio characterization $X_{\alpha; z} \overset{d}{=} S_{\alpha; z} / S_{\alpha; 1}$
(Section 6.1, line 1135, $0 < \alpha < 1$, $z > 0$). -/
theorem IndepFun.hasLaw_div_posStable_eq_lamperti
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S₁ S₂ : Ω → ℝ} {α z : ℝ}
    (hS : IndepFun S₁ S₂ P)
    (hS₁ : HasLaw S₁ (posStableMeasure α z) P) (hS₂ : HasLaw S₂ (posStableMeasure α 1) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    HasLaw (fun ω ↦ S₁ ω / S₂ ω) (lampertiMeasure α z) P := by
  rw [← tiltedStableMeasure_zero hα0 hα1] at hS₂
  rw [← mlMixtureMeasure_zero_eq_lampertiMeasure hα0 hα1 hz]
  exact IndepFun.hasLaw_div_tiltedStable hS hS₁ hS₂ hα0 hα1 (neg_neg_of_pos hα0) hz

/-- Real-valued density
$$g_{\alpha, 0; \alpha}(u \mid z) = \frac{\sin(\pi \alpha)}{\pi}\,
\frac{z\,u^{\alpha - 1}(1 - u)^{\alpha - 1}}
{z^2(1 - u)^{2 \alpha} + 2 z u^\alpha (1 - u)^\alpha \cos(\pi \alpha) + u^{2 \alpha}}$$
on $(0, 1)$ (extended by $0$ outside $(0, 1)$) of the warped Beta-Lamperti distribution. -/
noncomputable def lampertiBetaPDFReal (α z u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then
    Real.sin (Real.pi * α) / Real.pi *
      (z * u ^ (α - 1) * (1 - u) ^ (α - 1) /
        (z ^ 2 * (1 - u) ^ (2 * α) +
          2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) + u ^ (2 * α)))
  else 0
/-- `ℝ≥0∞`-valued Lebesgue density lifting `lampertiBetaPDFReal α z`. -/
noncomputable def lampertiBetaPDF (α z u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lampertiBetaPDFReal α z u)
/-- Probability measure on $\mathbb{R}$ (supported on $(0, 1)$) of the warped Beta-Lamperti
distribution. -/
noncomputable def lampertiBetaMeasure (α z : ℝ) : Measure ℝ :=
  volume.withDensity (lampertiBetaPDF α z)

lemma lampertiBetaPDFReal_def (α z u : ℝ) : lampertiBetaPDFReal α z u =
    if 0 < u ∧ u < 1 then Real.sin (Real.pi * α) / Real.pi *
      (z * u ^ (α - 1) * (1 - u) ^ (α - 1) /
        (z ^ 2 * (1 - u) ^ (2 * α) +
          2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) + u ^ (2 * α)))
    else 0 := rfl
lemma lampertiBetaPDF_def (α z u : ℝ) :
    lampertiBetaPDF α z u = ENNReal.ofReal (lampertiBetaPDFReal α z u) := rfl
lemma lampertiBetaMeasure_def (α z : ℝ) :
    lampertiBetaMeasure α z = volume.withDensity (lampertiBetaPDF α z) := rfl

@[simp, grind =] theorem lampertiBetaPDFReal_of_mem_Ioo (α z : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    lampertiBetaPDFReal α z u = Real.sin (Real.pi * α) / Real.pi *
      (z * u ^ (α - 1) * (1 - u) ^ (α - 1) /
        (z ^ 2 * (1 - u) ^ (2 * α) +
          2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) + u ^ (2 * α))) := by
  rw [lampertiBetaPDFReal_def, ite_eq_left (mem_Ioo.mp hu)]

@[simp, grind =] theorem lampertiBetaPDFReal_of_notMem_Ioo (α z : ℝ) {u : ℝ}
    (hu : u ∉ Ioo (0 : ℝ) 1) : lampertiBetaPDFReal α z u = 0 := by
  rw [lampertiBetaPDFReal_def, ite_eq_right (mt mem_Ioo.mpr hu)]

private lemma lampertiBeta_jacobian_eq (α z : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ((1 - u) ^ 2)⁻¹ * lampertiPDFReal α z (u / (1 - u)) = lampertiBetaPDFReal α z u := by
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  rw [lampertiPDFReal_of_pos α z (div_pos hu0 h1u), lampertiBetaPDFReal_of_mem_Ioo α z hu,
    Real.div_rpow hu0.le h1u.le, Real.div_rpow hu0.le h1u.le, Real.div_rpow hu0.le h1u.le]
  have h1u_2 : (1 - u) ^ 2 ≠ 0 := (pow_pos h1u 2).ne'
  have h1u_a1 : (1 - u) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos h1u _).ne'
  have h1u_a : (1 - u) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1u _).ne'
  have h1u_2a : (1 - u) ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos h1u _).ne'
  have hpow_num : (1 - u) ^ (2 * α) = (1 - u) ^ 2 * ((1 - u) ^ (α - 1)) ^ 2 := by
    rw [← Real.rpow_natCast (1 - u) 2, sq, ← Real.rpow_add h1u, ← Real.rpow_add h1u]
    congr 1; push_cast; ring
  have hpow_mid : (1 - u) ^ (2 * α) = (1 - u) ^ α * (1 - u) ^ α := by
    rw [← Real.rpow_add h1u]; congr 1; ring
  have hden_eq : (z ^ 2 + 2 * z * (u ^ α / (1 - u) ^ α) * Real.cos (Real.pi * α) +
      u ^ (2 * α) / (1 - u) ^ (2 * α)) * (1 - u) ^ (2 * α) =
      z ^ 2 * (1 - u) ^ (2 * α) +
        2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) + u ^ (2 * α) := by
    calc (z ^ 2 + 2 * z * (u ^ α / (1 - u) ^ α) * Real.cos (Real.pi * α) +
            u ^ (2 * α) / (1 - u) ^ (2 * α)) * (1 - u) ^ (2 * α)
        = z ^ 2 * (1 - u) ^ (2 * α) +
            2 * z * u ^ α * Real.cos (Real.pi * α) * ((1 - u) ^ (2 * α) / (1 - u) ^ α) +
            (u ^ (2 * α) / (1 - u) ^ (2 * α)) * (1 - u) ^ (2 * α) := by ring
      _ = z ^ 2 * (1 - u) ^ (2 * α) +
            2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) + u ^ (2 * α) := by
          rw [div_mul_cancel₀ _ h1u_2a, hpow_mid, mul_div_cancel_right₀ _ h1u_a]; ring
  rw [← hden_eq]
  conv_lhs => rw [hpow_num]
  field_simp [h1u_2, h1u_a1]
  congr 1; rw [show α * 2 = 2 * α by ring, hpow_num]; ring

/-- Strict positivity of the warped Beta-Lamperti denominator for $0 < \alpha < 1$, $z > 0$,
and $0 < u < 1$. -/
theorem lampertiBetaDenom_pos {α z u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < z ^ 2 * (1 - u) ^ (2 * α) +
      2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) + u ^ (2 * α) := by
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have h1u_a : (1 - u) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1u _).ne'
  have h1u_2a : (1 - u) ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos h1u _).ne'
  have hpow_mid : (1 - u) ^ (2 * α) = (1 - u) ^ α * (1 - u) ^ α := by
    rw [← Real.rpow_add h1u]; congr 1; ring
  have hid : z ^ 2 * (1 - u) ^ (2 * α) +
      2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) + u ^ (2 * α) =
      (z ^ 2 + 2 * z * (u / (1 - u)) ^ α * Real.cos (Real.pi * α) +
        (u / (1 - u)) ^ (2 * α)) * (1 - u) ^ (2 * α) := by
    rw [Real.div_rpow hu0.le h1u.le, Real.div_rpow hu0.le h1u.le]
    calc z ^ 2 * (1 - u) ^ (2 * α) +
            2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) + u ^ (2 * α)
        = z ^ 2 * (1 - u) ^ (2 * α) +
            2 * z * u ^ α * Real.cos (Real.pi * α) * ((1 - u) ^ (2 * α) / (1 - u) ^ α) +
            (u ^ (2 * α) / (1 - u) ^ (2 * α)) * (1 - u) ^ (2 * α) := by
          rw [div_mul_cancel₀ _ h1u_2a, hpow_mid, mul_div_cancel_right₀ _ h1u_a]; ring
      _ = _ := by ring
  rw [hid]
  exact mul_pos (lampertiDenom_pos hα0 hα1 hz (div_pos hu0 h1u))
    (Real.rpow_pos_of_pos h1u _)

/-- Pointwise nonnegativity of `lampertiBetaPDFReal α z` for $0 < \alpha < 1$ and $z \ge 0$. -/
theorem lampertiBetaPDFReal_nonneg {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 ≤ z) (u : ℝ) :
    0 ≤ lampertiBetaPDFReal α z u := by
  rw [lampertiBetaPDFReal_def]; split_ifs with hu
  · rcases hz.eq_or_lt with rfl | hz_pos
    · simp
    · have hsin : 0 < Real.sin (Real.pi * α) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      have hden := lampertiBetaDenom_pos hα0 hα1 hz_pos hu
      have := Real.rpow_pos_of_pos hu.1 (α - 1)
      have := Real.rpow_pos_of_pos (sub_pos.mpr hu.2) (α - 1)
      positivity
  · exact le_rfl

@[simp, grind =] theorem toReal_lampertiBetaPDF {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 ≤ z) (u : ℝ) :
    (lampertiBetaPDF α z u).toReal = lampertiBetaPDFReal α z u :=
  ENNReal.toReal_ofReal (lampertiBetaPDFReal_nonneg hα0 hα1 hz u)

/-- Borel measurability of `lampertiBetaPDFReal α z`. -/
@[fun_prop] theorem measurable_lampertiBetaPDFReal (α z : ℝ) :
    Measurable (lampertiBetaPDFReal α z) := by
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  have hm_num : Measurable fun u : ℝ ↦ z * u ^ (α - 1) * (1 - u) ^ (α - 1) :=
    (measurable_const.mul (measurable_id.pow_const (α - 1))).mul
      ((measurable_const.sub measurable_id).pow_const (α - 1))
  have hm_den : Measurable fun u : ℝ ↦
      z ^ 2 * (1 - u) ^ (2 * α) +
        2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) + u ^ (2 * α) :=
    ((measurable_const.mul ((measurable_const.sub measurable_id).pow_const (2 * α))).add
      (((measurable_const.mul (measurable_id.pow_const α)).mul
        ((measurable_const.sub measurable_id).pow_const α)).mul measurable_const)).add
      (measurable_id.pow_const (2 * α))
  exact measurable_const.mul (hm_num.div hm_den)

/-- Borel measurability of `lampertiBetaPDF α z`. -/
@[fun_prop] theorem measurable_lampertiBetaPDF (α z : ℝ) : Measurable (lampertiBetaPDF α z) :=
  (measurable_lampertiBetaPDFReal α z).ennreal_ofReal

private lemma image_div_one_sub_Ioo_eq :
    (fun u : ℝ ↦ u / (1 - u)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
  ext t; simp only [mem_image, mem_Ioo, mem_Ioi]
  refine ⟨fun ⟨u, ⟨hu0, hu1⟩, h⟩ ↦ h ▸ div_pos hu0 (sub_pos.mpr hu1), fun ht ↦ ?_⟩
  have h1t : 0 < 1 + t := by linarith
  refine ⟨t / (1 + t), ⟨div_pos ht h1t, (div_lt_one h1t).mpr (by linarith)⟩, ?_⟩
  have hsub : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp [h1t.ne']; ring
  rw [hsub]; field_simp [h1t.ne']

private lemma injOn_div_one_sub_Ioo : InjOn (fun u : ℝ ↦ u / (1 - u)) (Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have h1 : 1 - u₁ ≠ 0 := (sub_pos.mpr hu₁.2).ne'
  have h2 : 1 - u₂ ≠ 0 := (sub_pos.mpr hu₂.2).ne'
  field_simp [h1, h2] at heq; linarith

private lemma hasDerivAt_div_one_sub {u : ℝ} (hu : u ≠ 1) :
    HasDerivAt (fun v : ℝ ↦ v / (1 - v)) (((1 - u) ^ 2)⁻¹) u := by
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have hd := (hasDerivAt_id u).div ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)) h1u
  refine hd.congr_deriv ?_
  dsimp only [Pi.sub_apply, id_eq]; field_simp [h1u]; ring

/-- Change-of-variables pushforward (`\label{eq:hPollard6}`, line 1096): pushing
`lampertiMeasure α z` forward along $t \mapsto t / (1 + t)$ yields `lampertiBetaMeasure α z`. -/
theorem map_div_one_add_lampertiMeasure (α z : ℝ) :
    (lampertiMeasure α z).map (fun t : ℝ ↦ t / (1 + t)) = lampertiBetaMeasure α z := by
  let φ : ℝ → ℝ := fun t ↦ t / (1 + t)
  let ψ : ℝ → ℝ := fun u ↦ u / (1 - u)
  have hφ_m : Measurable φ := measurable_id.div (measurable_const.add measurable_id)
  ext S hS
  have hInd : Measurable ((φ ⁻¹' S).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator (hφ_m hS)
  rw [Measure.map_apply hφ_m hS, ← lintegral_indicator_one (hφ_m hS),
    lampertiMeasure_def,
    show lampertiPDF α z = fun t ↦ ENNReal.ofReal (lampertiPDFReal α z t) from rfl,
    withDensity_eq_restrict_Ioi_of_nonpos (fun t ht ↦ lampertiPDFReal_of_nonpos α z ht),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_lampertiPDFReal α z).ennreal_ofReal hInd,
    ← image_div_one_sub_Ioo_eq,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun u hu ↦ (hasDerivAt_div_one_sub (mem_Ioo.mp hu).2.ne).hasDerivWithinAt)
      injOn_div_one_sub_Ioo,
    lampertiBetaMeasure_def, withDensity_apply _ hS, ← lintegral_indicator hS]
  have hcompl : ∫⁻ u in (Ioo (0 : ℝ) 1)ᶜ, S.indicator (lampertiBetaPDF α z) u = 0 :=
    (setLIntegral_congr_fun measurableSet_Ioo.compl (g := fun _ ↦ 0) fun u hu ↦ by
      by_cases huS : u ∈ S
      · simp [indicator_of_mem huS, lampertiBetaPDF_def,
          lampertiBetaPDFReal_of_notMem_Ioo α z hu]
      · simp [indicator_of_notMem huS]).trans lintegral_zero
  rw [← lintegral_add_compl (S.indicator (lampertiBetaPDF α z)) measurableSet_Ioo, hcompl,
    add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hφψ : φ (ψ u) = u := by
    dsimp only [φ, ψ]
    have hden : 1 + u / (1 - u) = 1 / (1 - u) := by field_simp [h1u.ne']; ring
    rw [hden]; field_simp [h1u.ne']
  have hjac : |((1 - u) ^ 2)⁻¹| = ((1 - u) ^ 2)⁻¹ :=
    abs_of_pos (inv_pos.mpr (pow_pos h1u 2))
  dsimp only [Pi.mul_apply]
  by_cases huS : u ∈ S
  · have hmem : ψ u ∈ φ ⁻¹' S := by simpa only [mem_preimage, hφψ] using huS
    rw [indicator_of_mem hmem, Pi.one_apply, mul_one, indicator_of_mem huS, hjac,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg (1 - u))),
      lampertiBeta_jacobian_eq α z hu, lampertiBetaPDF_def]
  · have hnmem : ψ u ∉ φ ⁻¹' S := by simpa only [mem_preimage, hφψ] using huS
    rw [indicator_of_notMem hnmem, mul_zero, mul_zero, indicator_of_notMem huS]

/-- Pushforward law of $t \mapsto t / (1 + t)$ under `mlMixtureMeasure α 0 α z`
(`\label{eq:hPollard6}`, line 1137). -/
theorem map_div_one_add_mlMixtureMeasure_zero {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    (mlMixtureMeasure α 0 α z).map (fun t : ℝ ↦ t / (1 + t)) = lampertiBetaMeasure α z := by
  rw [mlMixtureMeasure_zero_eq_lampertiMeasure hα0 hα1 hz, map_div_one_add_lampertiMeasure]

/-- For $0 < \alpha < 1$ and $z > 0$, `lampertiBetaMeasure α z` is a probability measure. -/
theorem isProbabilityMeasure_lampertiBetaMeasure {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    IsProbabilityMeasure (lampertiBetaMeasure α z) := by
  let _ := isProbabilityMeasure_lampertiMeasure hα0 hα1 hz
  rw [← map_div_one_add_lampertiMeasure]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Warped Beta-Lamperti law $U_{\alpha; z} \overset{d}{=} X_{\alpha; z} / (1 + X_{\alpha; z})$
(Section 6.1, line 1137). -/
theorem HasLaw.div_one_add_lamperti
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ} {α z : ℝ}
    (hX : HasLaw X (lampertiMeasure α z) P) :
    HasLaw (fun ω ↦ X ω / (1 + X ω)) (lampertiBetaMeasure α z) P :=
  HasLaw.fun_comp ⟨(measurable_id.div (measurable_const.add measurable_id)).aemeasurable,
    map_div_one_add_lampertiMeasure α z⟩ hX

/-- Real-valued density
$$q_\alpha(z) = \frac{\sin(\pi \alpha)}{\pi \alpha}\,\frac{1}{z^2 + 2 z \cos(\pi \alpha) + 1}$$
on $(0, \infty)$ (extended by $0$ on $(-\infty, 0]$) of the scale-marginal Lamperti random
variable $Z_\alpha \overset{d}{=} X_{\alpha; 1}^\alpha$. -/
noncomputable def lampertiScalePDFReal (α z : ℝ) : ℝ :=
  if 0 < z then
    Real.sin (Real.pi * α) / (Real.pi * α) * (1 / (z ^ 2 + 2 * z * Real.cos (Real.pi * α) + 1))
  else 0
/-- `ℝ≥0∞`-valued Lebesgue density lifting `lampertiScalePDFReal α`. -/
noncomputable def lampertiScalePDF (α z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lampertiScalePDFReal α z)
/-- Probability measure on $\mathbb{R}$ of the scale-marginal Lamperti law $Z_\alpha$. -/
noncomputable def lampertiScaleMeasure (α : ℝ) : Measure ℝ :=
  volume.withDensity (lampertiScalePDF α)

lemma lampertiScalePDFReal_def (α z : ℝ) : lampertiScalePDFReal α z =
    if 0 < z then Real.sin (Real.pi * α) / (Real.pi * α) *
      (1 / (z ^ 2 + 2 * z * Real.cos (Real.pi * α) + 1)) else 0 := rfl
lemma lampertiScalePDF_def (α z : ℝ) :
    lampertiScalePDF α z = ENNReal.ofReal (lampertiScalePDFReal α z) := rfl
lemma lampertiScaleMeasure_def (α : ℝ) :
    lampertiScaleMeasure α = volume.withDensity (lampertiScalePDF α) := rfl

@[simp, grind =] theorem lampertiScalePDFReal_of_pos (α : ℝ) {z : ℝ} (hz : 0 < z) :
    lampertiScalePDFReal α z = Real.sin (Real.pi * α) / (Real.pi * α) *
      (1 / (z ^ 2 + 2 * z * Real.cos (Real.pi * α) + 1)) := by
  rw [lampertiScalePDFReal_def, ite_eq_left hz]

@[simp, grind =] theorem lampertiScalePDFReal_of_nonpos (α : ℝ) {z : ℝ} (hz : z ≤ 0) :
    lampertiScalePDFReal α z = 0 := by
  rw [lampertiScalePDFReal_def, ite_eq_right hz.not_gt]

/-- Pointwise nonnegativity of `lampertiScalePDFReal α` for $0 < \alpha < 1$. -/
theorem lampertiScalePDFReal_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    0 ≤ lampertiScalePDFReal α z := by
  rw [lampertiScalePDFReal_def]; split_ifs with hz
  · have hsin : 0 < Real.sin (Real.pi * α) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hden : 0 < z ^ 2 + 2 * z * Real.cos (Real.pi * α) + 1 := by
      have h := lampertiDenom_pos hα0 hα1 hz zero_lt_one
      simpa only [Real.one_rpow, mul_one] using h
    positivity
  · exact le_rfl

@[simp, grind =] theorem toReal_lampertiScalePDF {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    (lampertiScalePDF α z).toReal = lampertiScalePDFReal α z :=
  ENNReal.toReal_ofReal (lampertiScalePDFReal_nonneg hα0 hα1 z)

/-- Borel measurability of `lampertiScalePDFReal α`. -/
@[fun_prop] theorem measurable_lampertiScalePDFReal (α : ℝ) :
    Measurable (lampertiScalePDFReal α) := by
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact measurable_const.mul (measurable_const.div
    (((measurable_id.pow_const 2).add
      ((measurable_const.mul measurable_id).mul measurable_const)).add measurable_const))

/-- Borel measurability of `lampertiScalePDF α`. -/
@[fun_prop] theorem measurable_lampertiScalePDF (α : ℝ) : Measurable (lampertiScalePDF α) :=
  (measurable_lampertiScalePDFReal α).ennreal_ofReal

/-- Scale-marginal identity (`\label{eq:hPollard7}`, line 1106, $0 < \alpha < 1$, $z > 0$):
$(\alpha z)^{-1} h_{\alpha, 0; \alpha}(1 \mid z) = \mathrm{lampertiScalePDFReal}\;\alpha\;z$. -/
theorem inv_mul_mlMixturePDFReal_one_eq_lampertiScalePDFReal {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    (α * z)⁻¹ * mlMixturePDFReal α 0 α z 1 = lampertiScalePDFReal α z := by
  rw [mlMixturePDFReal_zero_eq_lampertiPDFReal hα0 hα1 hz 1,
    lampertiPDFReal_of_pos α z zero_lt_one, lampertiScalePDFReal_of_pos α hz]
  simp only [Real.one_rpow, mul_one]
  field_simp [hα0.ne', hz.ne', Real.pi_pos.ne']

/-- Power-law pushforward (`\label{eq:hPollard7}`, line 1139, $0 < \alpha < 1$):
pushing `lampertiMeasure α 1` forward along $t \mapsto t^\alpha$ yields
`lampertiScaleMeasure α`. -/
theorem map_rpow_lampertiMeasure_one {α : ℝ} (hα0 : 0 < α) :
    (lampertiMeasure α 1).map (fun t : ℝ ↦ t ^ α) = lampertiScaleMeasure α := by
  let φ : ℝ → ℝ := fun t ↦ t ^ α
  let ψ : ℝ → ℝ := fun z ↦ z ^ (1 / α)
  have hφ_m : Measurable φ := measurable_id.pow_const α
  have hp : 1 / α ≠ 0 := one_div_ne_zero hα0.ne'
  ext S hS
  have hInd : Measurable ((φ ⁻¹' S).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator (hφ_m hS)
  rw [Measure.map_apply hφ_m hS, ← lintegral_indicator_one (hφ_m hS),
    lampertiMeasure_def,
    show lampertiPDF α 1 = fun t ↦ ENNReal.ofReal (lampertiPDFReal α 1 t) from rfl,
    withDensity_eq_restrict_Ioi_of_nonpos (fun t ht ↦ lampertiPDFReal_of_nonpos α 1 ht),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_lampertiPDFReal α 1).ennreal_ofReal hInd,
    ← image_rpow_Ioi_eq hp,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun z hz ↦ (Real.hasDerivAt_rpow_const (p := 1 / α)
        (Or.inl (mem_Ioi.mp hz).ne')).hasDerivWithinAt) (injOn_rpow_Ioi hp),
    lampertiScaleMeasure_def, withDensity_apply _ hS, ← lintegral_indicator hS]
  have hcompl : ∫⁻ z in (Ioi (0 : ℝ))ᶜ, S.indicator (lampertiScalePDF α) z = 0 :=
    (setLIntegral_congr_fun measurableSet_Ioi.compl (g := fun _ ↦ 0) fun z hz ↦ by
      by_cases hzS : z ∈ S
      · simp [indicator_of_mem hzS, lampertiScalePDF_def,
          lampertiScalePDFReal_of_nonpos α (not_lt.mp hz)]
      · simp [indicator_of_notMem hzS]).trans lintegral_zero
  rw [← lintegral_add_compl (S.indicator (lampertiScalePDF α)) measurableSet_Ioi, hcompl,
    add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
  have hz0 : 0 < z := mem_Ioi.mp hz
  have hφψ : φ (ψ z) = z := by
    dsimp only [φ, ψ]; rw [← Real.rpow_mul hz0.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hjac : |1 / α * z ^ (1 / α - 1)| = α⁻¹ * z ^ (1 / α - 1) := by
    rw [one_div, abs_of_pos (mul_pos (inv_pos.mpr hα0) (Real.rpow_pos_of_pos hz0 _))]
  dsimp only [Pi.mul_apply]
  by_cases hzS : z ∈ S
  · have hmem : ψ z ∈ φ ⁻¹' S := by simpa only [mem_preimage, hφψ] using hzS
    have hψ0 : 0 < ψ z := Real.rpow_pos_of_pos hz0 (1 / α)
    have hψ_a : ψ z ^ α = z := hφψ
    have hψ_2a : (ψ z) ^ (2 * α) = z ^ 2 := by
      dsimp only [ψ]
      rw [← Real.rpow_mul hz0.le, show 1 / α * (2 * α) = (2 : ℕ) by field_simp [hα0.ne']; norm_num,
        Real.rpow_natCast]
    have hψ_a1 : α⁻¹ * z ^ (1 / α - 1) * (ψ z) ^ (α - 1) = α⁻¹ := by
      dsimp only [ψ]
      rw [← Real.rpow_mul hz0.le, mul_assoc, ← Real.rpow_add hz0,
        show 1 / α - 1 + 1 / α * (α - 1) = 0 by field_simp [hα0.ne']; ring,
        Real.rpow_zero, mul_one]
    have halg : α⁻¹ * z ^ (1 / α - 1) * (Real.sin (Real.pi * α) / Real.pi *
        (1 * (ψ z) ^ (α - 1) / (1 ^ 2 + 2 * 1 * z * Real.cos (Real.pi * α) + z ^ 2))) =
        lampertiScalePDFReal α z := by
      rw [lampertiScalePDFReal_of_pos α hz0]
      have hpull : α⁻¹ * z ^ (1 / α - 1) * (Real.sin (Real.pi * α) / Real.pi *
          (1 * (ψ z) ^ (α - 1) / (1 ^ 2 + 2 * 1 * z * Real.cos (Real.pi * α) + z ^ 2))) =
          Real.sin (Real.pi * α) / Real.pi *
            ((α⁻¹ * z ^ (1 / α - 1) * (ψ z) ^ (α - 1)) /
              (z ^ 2 + 2 * z * Real.cos (Real.pi * α) + 1)) := by ring
      rw [hpull, hψ_a1]; field_simp [hα0.ne', Real.pi_pos.ne']
    rw [indicator_of_mem hmem, Pi.one_apply, mul_one, indicator_of_mem hzS, hjac,
      ← ENNReal.ofReal_mul (mul_pos (inv_pos.mpr hα0) (Real.rpow_pos_of_pos hz0 _)).le,
      lampertiPDFReal_of_pos α 1 hψ0, hψ_a, hψ_2a, halg, lampertiScalePDF_def]
  · have hnmem : ψ z ∉ φ ⁻¹' S := by simpa only [mem_preimage, hφψ] using hzS
    rw [indicator_of_notMem hnmem, mul_zero, mul_zero, indicator_of_notMem hzS]

/-- Pushforward law of $t \mapsto t^\alpha$ under `mlMixtureMeasure α 0 α 1`
(`\label{eq:hPollard7}`, line 1139). -/
theorem map_rpow_mlMixtureMeasure_zero_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (mlMixtureMeasure α 0 α 1).map (fun t : ℝ ↦ t ^ α) = lampertiScaleMeasure α := by
  rw [mlMixtureMeasure_zero_eq_lampertiMeasure hα0 hα1 one_pos,
    map_rpow_lampertiMeasure_one hα0]

/-- For $0 < \alpha < 1$, `lampertiScaleMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_lampertiScaleMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsProbabilityMeasure (lampertiScaleMeasure α) := by
  let _ := isProbabilityMeasure_lampertiMeasure hα0 hα1 one_pos
  rw [← map_rpow_lampertiMeasure_one hα0]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Scale-marginal Lamperti identity $Z_\alpha \overset{d}{=} X_{\alpha; 1}^\alpha$
(Section 6.1, line 1139, $\alpha > 0$). -/
theorem HasLaw.rpow_lamperti_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ} {α : ℝ}
    (hX : HasLaw X (lampertiMeasure α 1) P) (hα0 : 0 < α) :
    HasLaw (fun ω ↦ X ω ^ α) (lampertiScaleMeasure α) P :=
  HasLaw.fun_comp ⟨(measurable_id.pow_const α).aemeasurable,
    map_rpow_lampertiMeasure_one hα0⟩ hX

/-! ### Section 6.1 (Remark 3): Bondesson's Thorin Density and Stieltjes Transform -/

/-- Bondesson's Thorin density
$$\tau_\alpha(t \mid \gamma) = \gamma \alpha\,\frac{\sin(\pi \alpha)}{\pi}\,
\frac{t^{\alpha - 1}}{1 + 2 t^\alpha \cos(\pi \alpha) + t^{2 \alpha}}$$
on $(0, \infty)$ (extended by $0$ on $(-\infty, 0]$) for the generalized gamma convolution
$S_{\alpha; 1} G_{\gamma, 1}^{1 / \alpha}$ (Remark 3 in Section 6.1). -/
noncomputable def bondessonThorinPDFReal (α γ t : ℝ) : ℝ :=
  if 0 < t then
    γ * α * (Real.sin (Real.pi * α) / Real.pi) *
      (t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α)))
  else 0

lemma bondessonThorinPDFReal_def (α γ t : ℝ) : bondessonThorinPDFReal α γ t =
    if 0 < t then γ * α * (Real.sin (Real.pi * α) / Real.pi) *
      (t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α)))
    else 0 := rfl

@[simp, grind =] theorem bondessonThorinPDFReal_of_pos (α γ : ℝ) {t : ℝ} (ht : 0 < t) :
    bondessonThorinPDFReal α γ t = γ * α * (Real.sin (Real.pi * α) / Real.pi) *
      (t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α))) := by
  rw [bondessonThorinPDFReal_def, ite_eq_left ht]

@[simp, grind =] theorem bondessonThorinPDFReal_of_nonpos (α γ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    bondessonThorinPDFReal α γ t = 0 := by
  rw [bondessonThorinPDFReal_def, ite_eq_right ht.not_gt]

/-- Relation $\tau_\alpha(t \mid \gamma) = \gamma \alpha\,h_{\alpha, 0; \alpha}(t \mid 1)$
between Bondesson's Thorin density and the unit-scale Lamperti density (Remark 3). -/
theorem bondessonThorinPDFReal_eq_mul_lampertiPDFReal (α γ t : ℝ) :
    bondessonThorinPDFReal α γ t = γ * α * lampertiPDFReal α 1 t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [bondessonThorinPDFReal_of_nonpos α γ ht, lampertiPDFReal_of_nonpos α 1 ht, mul_zero]
  · rw [bondessonThorinPDFReal_of_pos α γ ht, lampertiPDFReal_of_pos α 1 ht]
    simp only [one_pow, one_mul, mul_one]; ring

/-- Pointwise nonnegativity of `bondessonThorinPDFReal α γ` for $0 < \alpha < 1$ and $\gamma \ge 0$.
-/
theorem bondessonThorinPDFReal_nonneg {α γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 ≤ γ) (t : ℝ) :
    0 ≤ bondessonThorinPDFReal α γ t := by
  rw [bondessonThorinPDFReal_eq_mul_lampertiPDFReal]
  exact mul_nonneg (mul_nonneg hγ hα0.le) (lampertiPDFReal_nonneg hα0 hα1 zero_le_one t)

/-- `HasDerivAt` for minus the logarithm of the unit-rate Linnik Laplace transform
$\widetilde{\ell}_\alpha(s \mid \gamma) = (1 + s^\alpha)^{-\gamma}$ on $s > 0$ (Remark 3):
$$-\frac{d}{ds}\log \widetilde{\ell}_\alpha(s \mid \gamma) =
\gamma \alpha\,\frac{s^{\alpha - 1}}{1 + s^\alpha}.$$ -/
theorem hasDerivAt_neg_log_linnikLaplace {α γ s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ ↦ -Real.log ((1 + r ^ α) ^ (-γ)))
      (γ * α * (s ^ (α - 1) / (1 + s ^ α))) s := by
  have h1s : 0 < 1 + s ^ α := add_pos one_pos (Real.rpow_pos_of_pos hs α)
  have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ α) (α * s ^ (α - 1)) s :=
    (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_add 1
  have hd2 : HasDerivAt (fun r : ℝ ↦ Real.log (1 + r ^ α))
      (α * s ^ (α - 1) / (1 + s ^ α)) s := hd1.log h1s.ne'
  have hd3 : HasDerivAt (fun r : ℝ ↦ γ * Real.log (1 + r ^ α))
      (γ * α * (s ^ (α - 1) / (1 + s ^ α))) s :=
    (hd2.const_mul γ).congr_deriv (by ring)
  refine hd3.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
  have h1r : 0 < 1 + r ^ α := add_pos one_pos (Real.rpow_pos_of_pos hr α)
  rw [Real.log_rpow h1r, neg_mul, neg_neg]

/-- Derivative identity for minus the logarithm of the unit-rate Linnik Laplace transform
$\widetilde{\ell}_\alpha(s \mid \gamma) = (1 + s^\alpha)^{-\gamma}$ on $s > 0$ (Remark 3):
$$-\frac{d}{ds}\log \widetilde{\ell}_\alpha(s \mid \gamma) =
\gamma \alpha\,\frac{s^{\alpha - 1}}{1 + s^\alpha}.$$ -/
theorem neg_deriv_log_linnikLaplace {α γ s : ℝ} (hs : 0 < s) :
    -deriv (fun r : ℝ ↦ Real.log ((1 + r ^ α) ^ (-γ))) s =
      γ * α * (s ^ (α - 1) / (1 + s ^ α)) := by
  have hd0 := (hasDerivAt_neg_log_linnikLaplace (α := α) (γ := γ) hs).neg
  have hd : HasDerivAt (fun r : ℝ ↦ Real.log ((1 + r ^ α) ^ (-γ)))
      (-(γ * α * (s ^ (α - 1) / (1 + s ^ α)))) s :=
    hd0.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by dsimp only [Pi.neg_apply]; rw [neg_neg])
  rw [hd.deriv, neg_neg]

private lemma integrable_lampertiPDFReal_one_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Integrable (lampertiPDFReal α 1) (volume.restrict (Ioi 0)) := by
  have _ := isProbabilityMeasure_lampertiMeasure hα0 hα1 one_pos
  have htot : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (lampertiMeasure α 1) := integrable_const 1
  rw [lampertiMeasure_def, show lampertiPDF α 1 = fun t ↦ ENNReal.ofReal (lampertiPDFReal α 1 t)
    from rfl, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_lampertiPDFReal α 1).aemeasurable
    (ae_of_all _ (lampertiPDFReal_nonneg hα0 hα1 zero_le_one))] at htot
  simp only [smul_eq_mul, mul_one] at htot
  exact htot.integrableOn

private lemma stieltjes_lampertiPDFReal_one_of_gt_one {α s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hs1 : 1 < s) :
    ∫ t in Ioi (0 : ℝ), lampertiPDFReal α 1 t / (s + t) = s ^ (α - 1) / (1 + s ^ α) := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have h1_int := integrable_lampertiPDFReal_one_Ioi hα0 hα1
  have hint_st : IntegrableOn (fun t : ℝ ↦ lampertiPDFReal α 1 t / (s + t)) (Ioi 0) volume := by
    refine (h1_int.const_mul s⁻¹).mono'
      ((measurable_lampertiPDFReal α 1).div
        (measurable_const.add measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hnn := lampertiPDFReal_nonneg hα0 hα1 zero_le_one t
    rw [Real.norm_of_nonneg (div_nonneg hnn (by linarith))]
    calc lampertiPDFReal α 1 t / (s + t) ≤ lampertiPDFReal α 1 t / s :=
          div_le_div_of_nonneg_left hnn hs0 (by linarith)
      _ = s⁻¹ * lampertiPDFReal α 1 t := by ring
  have heval := integral_exp_neg_mul_rpow_prabhakar_neg
    hα0 zero_lt_one zero_lt_one one_pos hs0 (by simpa using Real.one_lt_rpow hs1 hα0)
  simp only [sub_self, Real.rpow_zero, one_mul, mul_one, Real.rpow_one, prabhakar_one_one] at heval
  have hint_ml : IntegrableOn
      (fun x : ℝ ↦ Real.exp (-(s * x)) * Real.mittagLefflerOne α (-x ^ α)) (Ioi 0) volume := by
    have h0 := integrableOn_exp_neg_mul_rpow_prabhakar_neg
      hα0 zero_lt_one zero_lt_one one_pos hs0 (by simpa using Real.one_lt_rpow hs1 hα0)
    refine h0.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [sub_self, Real.rpow_zero, one_mul, prabhakar_one_one]
  have hnn_st : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ lampertiPDFReal α 1 t / (s + t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact div_nonneg (lampertiPDFReal_nonneg hα0 hα1 zero_le_one t) (by linarith [mem_Ioi.mp ht])
  have hnn_ml : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ Real.exp (-(s * x)) * Real.mittagLefflerOne α (-x ^ α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [← one_mul (x ^ α), ← laplace_lampertiPDFReal hα0 hα1 one_pos (mem_Ioi.mp hx).le]
    exact mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi fun t _ ↦
      mul_nonneg (Real.exp_pos _).le (lampertiPDFReal_nonneg hα0 hα1 zero_le_one t))
  rw [← heval,
    integral_eq_lintegral_of_nonneg_ae hnn_st hint_st.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn_ml hint_ml.aestronglyMeasurable]
  congr 1
  have hswap_meas : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-(s * p.2)) *
        (Real.exp (-(p.2 * p.1)) * lampertiPDFReal α 1 p.1)) :=
    (((Measurable.exp (measurable_const.mul measurable_snd).neg).mul
      ((Measurable.exp (measurable_snd.mul measurable_fst).neg).mul
        ((measurable_lampertiPDFReal α 1).comp measurable_fst)))).ennreal_ofReal
  have hpt_t : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (lampertiPDFReal α 1 t / (s + t)) =
      ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(s * x)) *
          (Real.exp (-(x * t)) * lampertiPDFReal α 1 t)) := fun t ht ↦ by
    have hst : 0 < s + t := add_pos hs0 (mem_Ioi.mp ht)
    have hint_x : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) *
        (Real.exp (-(x * t)) * lampertiPDFReal α 1 t)) (Ioi 0) volume := by
      refine IntegrableOn.congr_fun
        ((integrableOn_exp_neg_mul_powerKernel one_pos hst).mul_const (lampertiPDFReal α 1 t))
        (fun x hx ↦ ?_) measurableSet_Ioi
      rw [powerKernel_of_pos hx, sub_self, Real.rpow_zero, Real.Gamma_one, div_one, mul_one,
        ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.exp_pos _).le (lampertiPDFReal_nonneg hα0 hα1 zero_le_one t)))]
    congr 1
    have hconv : (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) *
        (Real.exp (-(x * t)) * lampertiPDFReal α 1 t)) =
        (∫ x in Ioi (0 : ℝ), Real.exp (-((s + t) * x)) * powerKernel 1 x) *
          lampertiPDFReal α 1 t := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [powerKernel_of_pos hx, sub_self, Real.rpow_zero, Real.Gamma_one, div_one, mul_one,
        ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hconv, laplace_powerKernel one_pos hst, Real.rpow_neg_one, div_eq_inv_mul, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt_t,
    lintegral_lintegral_swap hswap_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * x)) *
      (Real.exp (-(x * t)) * lampertiPDFReal α 1 t)) (Ioi 0) volume := by
    refine (h1_int.const_mul (Real.exp (-(s * x)))).mono'
      ((measurable_const.mul ((Measurable.exp (measurable_const.mul measurable_id).neg).mul
        (measurable_lampertiPDFReal α 1)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnn : 0 ≤ Real.exp (-(s * x)) * (Real.exp (-(x * t)) * lampertiPDFReal α 1 t) :=
      mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.exp_pos _).le (lampertiPDFReal_nonneg hα0 hα1 zero_le_one t))
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (lampertiPDFReal_nonneg hα0 hα1 zero_le_one t)
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hx, mem_Ioi.mp ht])))
      (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_t
    (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (lampertiPDFReal_nonneg hα0 hα1 zero_le_one t))),
    integral_const_mul, laplace_lampertiPDFReal hα0 hα1 one_pos (mem_Ioi.mp hx).le, one_mul]

private lemma analyticOnNhd_stieltjes_lampertiPDFReal_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    AnalyticOnNhd ℝ (fun s : ℝ ↦ ∫ t in Ioi (0 : ℝ), lampertiPDFReal α 1 t / (s + t)) (Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have h1_int := integrable_lampertiPDFReal_one_Ioi hα0 hα1
  let V : Set ℂ := {ζ : ℂ | 0 < ζ.re}
  let K : ℂ → ℝ → ℂ := fun ζ t ↦ ((lampertiPDFReal α 1 t : ℝ) : ℂ) / (ζ + (t : ℂ))
  let K' : ℂ → ℝ → ℂ := fun ζ t ↦ -(((lampertiPDFReal α 1 t : ℝ) : ℂ) / (ζ + (t : ℂ)) ^ 2)
  let G : ℂ → ℂ := fun ζ ↦ ∫ t, K ζ t ∂μ
  have hG_diff : DifferentiableOn ℂ G V := fun ζ₀ hζ₀ ↦ by
    have hε : 0 < ζ₀.re / 2 := half_pos hζ₀
    let W : Set ℂ := {ζ : ℂ | ζ₀.re / 2 < ζ.re}
    have hW_nhds : W ∈ 𝓝 ζ₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hζ₀)
    have hK_meas : ∀ ζ : ℂ, AEStronglyMeasurable (K ζ) μ := fun ζ ↦
      ((Complex.continuous_ofReal.measurable.comp (measurable_lampertiPDFReal α 1)).div
        (measurable_const.add Complex.continuous_ofReal.measurable)).aestronglyMeasurable
    have hK'_meas : AEStronglyMeasurable (K' ζ₀) μ :=
      (((Complex.continuous_ofReal.measurable.comp (measurable_lampertiPDFReal α 1)).div
        ((measurable_const.add Complex.continuous_ofReal.measurable).pow_const 2)).neg
        ).aestronglyMeasurable
    have hK_int : Integrable (K ζ₀) μ := by
      refine (h1_int.const_mul (ζ₀.re)⁻¹).mono' (hK_meas ζ₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hre : ζ₀.re ≤ ‖ζ₀ + (t : ℂ)‖ := by
        calc ζ₀.re ≤ ζ₀.re + t := by linarith [mem_Ioi.mp ht]
          _ = (ζ₀ + (t : ℂ)).re := by simp
          _ ≤ ‖ζ₀ + (t : ℂ)‖ := Complex.re_le_norm _
      dsimp only [K]
      rw [norm_div, Complex.norm_real,
        Real.norm_of_nonneg (lampertiPDFReal_nonneg hα0 hα1 zero_le_one t), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hζ₀ hre)
        (lampertiPDFReal_nonneg hα0 hα1 zero_le_one t)
    have hdom : Integrable (fun t : ℝ ↦ ((ζ₀.re / 2) ^ 2)⁻¹ * lampertiPDFReal α 1 t) μ :=
      h1_int.const_mul _
    have hbound : ∀ᵐ t ∂μ, ∀ ζ ∈ W,
        ‖K' ζ t‖ ≤ ((ζ₀.re / 2) ^ 2)⁻¹ * lampertiPDFReal α 1 t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht ζ hζW
      have hre : ζ₀.re / 2 ≤ ‖ζ + (t : ℂ)‖ := by
        calc ζ₀.re / 2 ≤ ζ.re := (mem_ofPred.mp hζW).le
          _ ≤ ζ.re + t := by linarith [mem_Ioi.mp ht]
          _ = (ζ + (t : ℂ)).re := by simp
          _ ≤ ‖ζ + (t : ℂ)‖ := Complex.re_le_norm _
      dsimp only [K']
      rw [norm_neg, norm_div, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (lampertiPDFReal_nonneg hα0 hα1 zero_le_one t), div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hε) ?_)
        (lampertiPDFReal_nonneg hα0 hα1 zero_le_one t)
      exact sq_le_sq.mpr (by rw [abs_of_pos hε, abs_of_nonneg (norm_nonneg _)]; exact hre)
    have hderiv : ∀ᵐ t ∂μ, ∀ ζ ∈ W, HasDerivAt (fun ξ ↦ K ξ t) (K' ζ t) ζ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht ζ hζW
      have hne : ζ + (t : ℂ) ≠ 0 := by
        intro h0
        have hre0 := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre0
        linarith [mem_ofPred.mp hζW, mem_Ioi.mp ht]
      have hd := ((hasDerivAt_id ζ).add_const (t : ℂ)).inv hne
      dsimp only [K, K']
      refine (hd.const_mul ((lampertiPDFReal α 1 t : ℝ) : ℂ)).congr_deriv ?_
      dsimp only [id_eq]; ring
    have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := K') hW_nhds
      (Eventually.of_forall hK_meas) hK_int hK'_meas hbound hdom hderiv
    exact hkey.2.differentiableAt.differentiableWithinAt
  have hsub : Complex.ofReal '' Ioi (0 : ℝ) ⊆ V := by
    rintro _ ⟨s, hs, rfl⟩; change 0 < (s : ℂ).re; simpa using mem_Ioi.mp hs
  have hG_ana : AnalyticOnNhd ℂ G (Complex.ofReal '' Ioi (0 : ℝ)) :=
    (hG_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).mono hsub
  refine hG_ana.re_ofReal.congr isOpen_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hK_s : Integrable (K (s : ℂ)) μ := by
    refine (h1_int.const_mul s⁻¹).mono'
      (((Complex.continuous_ofReal.measurable.comp (measurable_lampertiPDFReal α 1)).div
        (measurable_const.add Complex.continuous_ofReal.measurable))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [K]
    rw [← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (lampertiPDFReal_nonneg hα0 hα1 zero_le_one t)
        (by linarith [mem_Ioi.mp ht]))]
    calc lampertiPDFReal α 1 t / (s + t) ≤ lampertiPDFReal α 1 t / s :=
          div_le_div_of_nonneg_left (lampertiPDFReal_nonneg hα0 hα1 zero_le_one t) hs0
            (by linarith [mem_Ioi.mp ht])
      _ = s⁻¹ * lampertiPDFReal α 1 t := by ring
  dsimp only [G]
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hK_s]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp only [K]
  rw [← Complex.ofReal_add, ← Complex.ofReal_div, Complex.reCLM_apply, Complex.ofReal_re]

private lemma analyticOnNhd_rpow_sub_one_div_one_add_rpow {α : ℝ} :
    AnalyticOnNhd ℝ (fun r : ℝ ↦ r ^ (α - 1) / (1 + r ^ α)) (Ioi 0) := by
  let H : ℂ → ℂ := fun ζ ↦ ζ ^ ((α - 1 : ℝ) : ℂ) / (1 + ζ ^ (α : ℂ))
  have hH_ana : AnalyticOnNhd ℂ H (Complex.ofReal '' Ioi (0 : ℝ)) := by
    rintro _ ⟨r, hr, rfl⟩
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hrslit : (r : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr0
    have hnum : AnalyticAt ℂ (fun ζ : ℂ ↦ ζ ^ ((α - 1 : ℝ) : ℂ)) (r : ℂ) :=
      analyticAt_id.cpow analyticAt_const hrslit
    have hden : AnalyticAt ℂ (fun ζ : ℂ ↦ 1 + ζ ^ (α : ℂ)) (r : ℂ) :=
      analyticAt_const.add (analyticAt_id.cpow analyticAt_const hrslit)
    have hne : (1 : ℂ) + (r : ℂ) ^ (α : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cpow hr0.le, ← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (add_pos one_pos (Real.rpow_pos_of_pos hr0 α)).ne'
    exact hnum.div hden hne
  refine hH_ana.re_ofReal.congr isOpen_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := mem_Ioi.mp hr
  dsimp only [H]
  rw [← Complex.ofReal_cpow hr0.le, ← Complex.ofReal_cpow hr0.le, ← Complex.ofReal_one,
    ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Stieltjes transform of Bondesson's Thorin density (Remark 3 in Section 6.1,
$0 < \alpha < 1$, $\gamma > 0$, $s > 0$):
$$\int_0^\infty \frac{\tau_\alpha(t \mid \gamma)}{s + t}\,dt =
\gamma \alpha\,\frac{s^{\alpha - 1}}{1 + s^\alpha} =
-\frac{d}{ds}\log \widetilde{\ell}_\alpha(s \mid \gamma).$$ -/
theorem stieltjes_bondessonThorinPDFReal {α γ s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), bondessonThorinPDFReal α γ t / (s + t) =
      γ * α * (s ^ (α - 1) / (1 + s ^ α)) := by
  have hp : ∀ t : ℝ, bondessonThorinPDFReal α γ t / (s + t) =
      (γ * α) * (lampertiPDFReal α 1 t / (s + t)) := fun t ↦ by
    rw [bondessonThorinPDFReal_eq_mul_lampertiPDFReal]; ring
  simp_rw [hp, integral_const_mul]
  congr 1
  have hev : (fun r : ℝ ↦ ∫ t in Ioi (0 : ℝ), lampertiPDFReal α 1 t / (r + t)) =ᶠ[𝓝 (2 : ℝ)]
      fun r : ℝ ↦ r ^ (α - 1) / (1 + r ^ α) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)] with r hr
    exact stieltjes_lampertiPDFReal_one_of_gt_one hα0 hα1 hr
  exact (analyticOnNhd_stieltjes_lampertiPDFReal_one hα0 hα1).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_rpow_sub_one_div_one_add_rpow isPreconnected_Ioi (by norm_num : (0 : ℝ) < 2)
    hev hs

end Papers.arxiv_2507_06665

end
