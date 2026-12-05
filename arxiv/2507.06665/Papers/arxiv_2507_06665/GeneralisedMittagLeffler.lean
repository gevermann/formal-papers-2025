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

import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Generalised Four-Parameter Mittag-Leffler Laws and Scale Mixtures

This module formalizes (under standard Lean axioms) the generalised four-parameter Mittag-Leffler
distribution $\mathrm{ML}(\alpha, \theta \mid \beta, \gamma)$, its Laplace transform, all-order
moments, boundary reductions, Beta-product representations, positive-stable scale mixtures,
Pollard moment series, and generalised Lamperti-type densities (Sections 7 and 7.1 of
`arXiv:2507.06665v1`).

## Main declarations

- **Four-parameter Mittag-Leffler distribution (`Papers.arxiv_2507_06665`)**:
  - `mittagLefflerFourPDFReal`, `mittagLefflerFourPDF`, `mittagLefflerFourMeasure`,
    `mittagLefflerFourMoment`: density $p_{\alpha, \theta}(t \mid \beta, \gamma)$, measure
    $\mathrm{ML}(\alpha, \theta \mid \beta, \gamma)$, and $k$-th raw moment
    $\mu_{\alpha, \theta \mid \beta, \gamma; k}$.
  - `mittagLefflerFourPDFReal_of_pos`, `mittagLefflerFourPDFReal_one_one`,
    `mittagLefflerFourMeasure_one_one`, `mittagLefflerFourPDFReal_nonneg`,
    `mittagLefflerFourPDFReal_pos`, `measurable_mittagLefflerFourPDFReal`,
    `isProbabilityMeasure_mittagLefflerFourMeasure`.
  - `laplace_mittagLefflerFourPDFReal`, `integral_exp_neg_mul_mittagLefflerFourMeasure`,
    `integrable_pow_mittagLefflerFourMeasure`, `integral_pow_mittagLefflerFourMeasure`.
  - `mittagLefflerFourPDFReal_boundary_right`, `mittagLefflerFourMeasure_boundary_right`,
    `mittagLefflerFourPDFReal_boundary_left`, `mittagLefflerFourMeasure_boundary_left`.
- **Beta-product decompositions (`Papers.arxiv_2507_06665`)**:
  - `mittagLefflerFourPDFReal_eq_betaScaleProductPDFReal`,
    `mittagLefflerFourPDFReal_eq_betaScaleProductPDFReal_boundary`,
    `map_mul_mittagLefflerTwoMeasure_prod_betaMeasure_four`,
    `IndepFun.hasLaw_mul_mittagLefflerTwo_beta_four`,
    `IndepFun.hasLaw_mul_mittagLefflerFour_boundary_beta`,
    `IndepFun.hasLaw_mul_mittagLefflerFour_gamma_zero`,
    `IndepFun.hasLaw_mul_mittagLefflerFour_theta_zero`.
- **Positive-stable mixtures and Pollard series (`Papers.arxiv_2507_06665`)**:
  - `mlFourMixturePDFReal`, `mlFourMixturePDF`, `mlFourMixtureMeasure`,
    `isProbabilityMeasure_mlFourMixtureMeasure`,
    `mlFourMixturePDFReal_eq_integral_mittagLefflerFourMeasure`,
    `mlFourMixturePDFReal_eq_setIntegral_mittagLefflerFourPDFReal`,
    `IndepFun.hasLaw_mul_rpow_posStable_mittagLefflerFour`,
    `laplace_mlFourMixturePDFReal`, `integral_exp_neg_mul_mlFourMixtureMeasure`,
    `IndepFun.expect_exp_neg_mul_rpow_posStable_mittagLefflerFour`,
    `hasSum_mlFourMixturePDFReal_pollard_of_lt`,
    `mlFourMixturePDFReal_eq_pollardSeries_of_lt`,
    `hasSum_mlFourMixturePDFReal_pollard_of_eq`,
    `mlFourMixturePDFReal_eq_pollardSeries_of_eq`,
    `mlFourMixturePDFReal_one_one`, `mlFourMixtureMeasure_one_one`.
- **Generalised Lamperti-type laws (`Papers.arxiv_2507_06665`)**:
  - `mlFourMixturePDFReal_one_sub_eq_im_div_cpow`, `laplace_mlFourMixturePDFReal_one_sub`,
    `mlFourMixturePDFReal_one_sub_eq_lamperti`,
    `mlFourMixturePDFReal_one_sub_zero_self_eq_lamperti`.

## Source correspondence

In `Integral_Representation_2025.tex` (`arXiv:2507.06665v1`):
- Section 7:
  - `\label{eq:rho_Linnik_convdensitygen}`,
    `\label{eq:ML4par_identity}`: `mittagLefflerFourPDFReal`, `mittagLefflerFourMeasure`,
    `mittagLefflerFourMoment`, `laplace_mittagLefflerFourPDFReal`,
    `integral_pow_mittagLefflerFourMeasure`, `mittagLefflerFourPDFReal_boundary_right`,
    `mittagLefflerFourPDFReal_boundary_left`.
  - `\label{prop:rho_Linnik_convdensitygen_beta}`, `\label{rem:ML4par_rvproduct}`:
    `mittagLefflerFourPDFReal_eq_betaScaleProductPDFReal`,
    `mittagLefflerFourPDFReal_eq_betaScaleProductPDFReal_boundary`,
    `map_mul_mittagLefflerTwoMeasure_prod_betaMeasure_four`,
    `IndepFun.hasLaw_mul_mittagLefflerTwo_beta_four`,
    `IndepFun.hasLaw_mul_mittagLefflerFour_boundary_beta`,
    `IndepFun.hasLaw_mul_mittagLefflerFour_gamma_zero`,
    `IndepFun.hasLaw_mul_mittagLefflerFour_theta_zero`.
  - `\label{prop:ML4par_rvproduct}`,
    `\label{rem:ML4par_rvproduct1}`: `mlFourMixturePDFReal`, `mlFourMixtureMeasure`,
    `IndepFun.hasLaw_mul_rpow_posStable_mittagLefflerFour`, `laplace_mlFourMixturePDFReal`,
    `IndepFun.expect_exp_neg_mul_rpow_posStable_mittagLefflerFour`,
    `hasSum_mlFourMixturePDFReal_pollard_of_lt`, `hasSum_mlFourMixturePDFReal_pollard_of_eq`,
    `mlFourMixturePDFReal_one_one`, `mlFourMixtureMeasure_one_one`.
- Section 7.1:
  - `\label{prop:Lamperti-type_gen}`,
    `\label{eq:Lamperti-type_gen_density_infseries}`:
    `mlFourMixturePDFReal_one_sub_eq_im_div_cpow`, `laplace_mlFourMixturePDFReal_one_sub`,
    `mlFourMixturePDFReal_one_sub_eq_lamperti`,
    `mlFourMixturePDFReal_one_sub_zero_self_eq_lamperti`.

## Formalization Notes

Minor domain-convention notes in the compiled source (`arXiv:2507.06665v1`):
- In Section 7, the boundary reduction
  $p_{\alpha, \theta}(t \mid \beta, \beta / \alpha) = p_{\alpha, \beta + \theta}(t)$ holds in the
  ambient parameter domain $\beta + \theta > 0$ (i.e., $-\theta < \alpha \gamma$ at
  $\gamma = \beta / \alpha$, where $\Gamma(\beta + \theta)$ is finite and nonzero).
- In `\label{prop:ML4par_rvproduct}`(3), the
  Pollard moment series converges unconditionally for all $z, t > 0$ in the subcritical regime
  $0 < \sigma < \alpha < 1$ (`hasSum_mlFourMixturePDFReal_pollard_of_lt`) and on $0 < z < t^\alpha$
  in the critical regime $\sigma = \alpha$ (`hasSum_mlFourMixturePDFReal_pollard_of_eq`).
- In `\label{prop:Lamperti-type_gen}`, the
  binomial series step holds on $0 < z < t^\alpha$ and extends globally to all $z, t > 0$ by
  real-analytic continuation (`mlFourMixturePDFReal_one_sub_eq_im_div_cpow`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2507_06665

/-! ### Section 7: Four-Parameter Mittag-Leffler Distribution `ML(α, θ | β, γ)` -/

/-- Real-valued density
$$p_{\alpha, \theta}(t \mid \beta, \gamma) = \frac{\Gamma(\beta + \theta)}{\Gamma(\gamma + \theta /
\alpha)}\,t^{\gamma + \theta / \alpha - 1}\,\{\rho_{\beta - \alpha \gamma} \star
f_\alpha(\cdot \mid t)\}(1)$$
of the four-parameter Mittag-Leffler distribution $\mathrm{ML}(\alpha, \theta \mid \beta, \gamma)$
on $(0, \infty)$, extended by $0$ on $(-\infty, 0]$. -/
noncomputable def mittagLefflerFourPDFReal (α θ β γ t : ℝ) : ℝ :=
  Real.Gamma (β + θ) *
    powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1 *
    powerKernel (γ + θ / α) t

/-- `ℝ≥0∞`-valued Lebesgue density lifting `mittagLefflerFourPDFReal α θ β γ`. -/
noncomputable def mittagLefflerFourPDF (α θ β γ t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (mittagLefflerFourPDFReal α θ β γ t)

/-- Probability measure $P_{\alpha, \theta \mid \beta, \gamma} \equiv
\mathrm{ML}(\alpha, \theta \mid \beta, \gamma)$ on $\mathbb{R}$ with Lebesgue density
`mittagLefflerFourPDF α θ β γ`. -/
noncomputable def mittagLefflerFourMeasure (α θ β γ : ℝ) : Measure ℝ :=
  volume.withDensity (mittagLefflerFourPDF α θ β γ)

/-- Closed-form $k$-th raw moment $\mu_{\alpha, \theta \mid \beta, \gamma; k}$ of
$\mathrm{ML}(\alpha, \theta \mid \beta, \gamma)$. -/
noncomputable def mittagLefflerFourMoment (α θ β γ : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (β + θ) * Real.Gamma (γ + θ / α + k) /
    (Real.Gamma (γ + θ / α) * Real.Gamma (β + θ + k * α))

lemma mittagLefflerFourPDFReal_def (α θ β γ t : ℝ) :
    mittagLefflerFourPDFReal α θ β γ t =
      Real.Gamma (β + θ) *
        powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1 *
        powerKernel (γ + θ / α) t := rfl

lemma mittagLefflerFourPDF_def (α θ β γ t : ℝ) :
    mittagLefflerFourPDF α θ β γ t = ENNReal.ofReal (mittagLefflerFourPDFReal α θ β γ t) := rfl

lemma mittagLefflerFourMeasure_def (α θ β γ : ℝ) :
    mittagLefflerFourMeasure α θ β γ =
      volume.withDensity (mittagLefflerFourPDF α θ β γ) := rfl

lemma mittagLefflerFourMoment_def (α θ β γ : ℝ) (k : ℕ) :
    mittagLefflerFourMoment α θ β γ k =
      Real.Gamma (β + θ) * Real.Gamma (γ + θ / α + k) /
        (Real.Gamma (γ + θ / α) * Real.Gamma (β + θ + k * α)) := rfl

/-- Identification of `mittagLefflerFourMoment α θ β γ k` with
`gammaRatioMoment α (β + θ) (γ + θ / α) k`. -/
theorem mittagLefflerFourMoment_eq_gammaRatioMoment (α θ β γ : ℝ) (k : ℕ) :
    mittagLefflerFourMoment α θ β γ k = gammaRatioMoment α (β + θ) (γ + θ / α) k := by
  rw [mittagLefflerFourMoment_def, gammaRatioMoment_def,
    show α * (k : ℝ) + (β + θ) = β + θ + k * α by ring]

private lemma mittagLefflerFour_param_pos {α θ β γ : ℝ}
    (hα0 : 0 < α) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β) :
    0 < β + θ ∧ 0 < γ + θ / α ∧ 0 ≤ β - α * γ ∧
      (β + θ) - α * (γ + θ / α) = β - α * γ := by
  have hγ : 0 < γ + θ / α := by
    have h1 : (-θ) / α < γ := (div_lt_iff₀' hα0).mpr hθγ
    rw [neg_div] at h1
    linarith
  exact ⟨by linarith, hγ, sub_nonneg.mpr hγβ, by field_simp [hα0.ne']; ring⟩

@[simp, grind =]
theorem mittagLefflerFourPDFReal_of_nonpos (α θ β γ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    mittagLefflerFourPDFReal α θ β γ t = 0 := by
  rw [mittagLefflerFourPDFReal_def, powerKernel_of_nonpos ht, mul_zero]

/-- Explicit density formula for `mittagLefflerFourPDFReal` on $t > 0$. -/
theorem mittagLefflerFourPDFReal_of_pos (α θ β γ : ℝ) {t : ℝ} (ht : 0 < t) :
    mittagLefflerFourPDFReal α θ β γ t =
      Real.Gamma (β + θ) / Real.Gamma (γ + θ / α) * t ^ (γ + θ / α - 1) *
        powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1 := by
  rw [mittagLefflerFourPDFReal_def, powerKernel_of_pos ht]
  ring

/-- Setting $\beta = \gamma = 1$ recovers the two-parameter Mittag-Leffler density
$\mathrm{ML}(\alpha, \theta \mid 1, 1) \equiv \mathrm{ML}(\alpha, \theta)$. -/
theorem mittagLefflerFourPDFReal_one_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (θ t : ℝ) :
    mittagLefflerFourPDFReal α θ 1 1 t = mittagLefflerTwoPDFReal α θ t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [mittagLefflerFourPDFReal_of_nonpos α θ 1 1 ht, mittagLefflerTwoPDFReal_of_nonpos α θ ht]
  · rw [mittagLefflerFourPDFReal_def, mul_one,
      powerDiracConv_posStablePDFReal_of_pos (sub_pos.mpr hα1),
      mittagLefflerTwoPDFReal_eq_powerStableConv_mul_powerKernel hα0 hα1 θ ht,
      add_comm (1 : ℝ) θ, add_comm (1 : ℝ) (θ / α)]

/-- Setting $\beta = \gamma = 1$ recovers `mittagLefflerTwoPDF α θ` ($0 < \alpha < 1$). -/
theorem mittagLefflerFourPDF_one_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (θ t : ℝ) :
    mittagLefflerFourPDF α θ 1 1 t = mittagLefflerTwoPDF α θ t := by
  rw [mittagLefflerFourPDF_def, mittagLefflerTwoPDF_def,
    mittagLefflerFourPDFReal_one_one hα0 hα1 θ t]

/-- Setting $\beta = \gamma = 1$ recovers the two-parameter Mittag-Leffler measure
$\mathrm{ML}(\alpha, \theta \mid 1, 1) = \mathrm{ML}(\alpha, \theta)$ ($0 < \alpha < 1$). -/
theorem mittagLefflerFourMeasure_one_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (θ : ℝ) :
    mittagLefflerFourMeasure α θ 1 1 = mittagLefflerTwoMeasure α θ := by
  rw [mittagLefflerFourMeasure_def, mittagLefflerTwoMeasure_def]
  exact congrArg volume.withDensity (funext (mittagLefflerFourPDF_one_one hα0 hα1 θ))

/-- Pointwise nonnegativity of `mittagLefflerFourPDFReal α θ β γ` for $0 < \alpha < 1$ and
$-\theta < \alpha \gamma \le \beta$. -/
theorem mittagLefflerFourPDFReal_nonneg {α θ β γ : ℝ}
    (hα0 : 0 < α) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β) (t : ℝ) :
    0 ≤ mittagLefflerFourPDFReal α θ β γ t := by
  obtain ⟨_, hγ, hν, hsub⟩ := mittagLefflerFour_param_pos hα0 hθγ hγβ
  rw [mittagLefflerFourPDFReal_def, ← hsub]
  exact mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel_nonneg hα0 hγ
    (by linarith) t

@[simp, grind =]
theorem toReal_mittagLefflerFourPDF {α θ β γ : ℝ}
    (hα0 : 0 < α) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β) (t : ℝ) :
    (mittagLefflerFourPDF α θ β γ t).toReal = mittagLefflerFourPDFReal α θ β γ t :=
  ENNReal.toReal_ofReal (mittagLefflerFourPDFReal_nonneg hα0 hθγ hγβ t)

/-- Strict positivity of `mittagLefflerFourPDFReal α θ β γ t` on $t > 0$ for $0 < \alpha < 1$ and
$-\theta < \alpha \gamma \le \beta$. -/
theorem mittagLefflerFourPDFReal_pos {α θ β γ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β) (ht : 0 < t) :
    0 < mittagLefflerFourPDFReal α θ β γ t := by
  obtain ⟨hβθ, hγ, hν, _⟩ := mittagLefflerFour_param_pos hα0 hθγ hγβ
  rw [mittagLefflerFourPDFReal_def]
  have hconv : 0 < powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1 := by
    rcases hν.eq_or_lt with h0 | hpos
    · rw [← h0, powerDiracConv_zero_posStablePDFReal hα0 hα1 t 1]
      exact (posStablePDFReal_pos_iff hα0 hα1 ht).mpr one_pos
    · rw [powerDiracConv_posStablePDFReal_of_pos hpos]
      exact powerStableConv_pos hpos hα0 hα1 ht one_pos
  exact mul_pos (mul_pos (Real.Gamma_pos_of_pos hβθ) hconv) (powerKernel_pos hγ ht)

/-- Borel measurability of `mittagLefflerFourPDFReal α θ β γ` ($0 < \alpha < 1$,
$\alpha \gamma \le \beta$). -/
@[fun_prop]
theorem measurable_mittagLefflerFourPDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {θ β γ : ℝ} (hγβ : α * γ ≤ β) :
    Measurable (mittagLefflerFourPDFReal α θ β γ) := by
  have hsub : (β + θ) - α * (γ + θ / α) = β - α * γ := by field_simp [hα0.ne']; ring
  have hν : 0 ≤ (β + θ) - α * (γ + θ / α) := by linarith
  have heq : mittagLefflerFourPDFReal α θ β γ = fun t : ℝ ↦
      Real.Gamma (β + θ) *
        powerDiracConv ((β + θ) - α * (γ + θ / α)) (fun y ↦ posStablePDFReal α t y) 1 *
        powerKernel (γ + θ / α) t := by
    ext t; rw [mittagLefflerFourPDFReal_def, hsub]
  rw [heq]
  exact measurable_mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel hα0 hα1 hν

/-- Borel measurability of `mittagLefflerFourPDF α θ β γ` ($0 < \alpha < 1$,
$\alpha \gamma \le \beta$). -/
@[fun_prop]
theorem measurable_mittagLefflerFourPDF {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {θ β γ : ℝ} (hγβ : α * γ ≤ β) :
    Measurable (mittagLefflerFourPDF α θ β γ) :=
  (measurable_mittagLefflerFourPDFReal hα0 hα1 hγβ).ennreal_ofReal

/-- For $0 < \alpha < 1$ and $-\theta < \alpha \gamma \le \beta$,
`mittagLefflerFourMeasure α θ β γ` is a probability measure. -/
theorem isProbabilityMeasure_mittagLefflerFourMeasure {α θ β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β) :
    IsProbabilityMeasure (mittagLefflerFourMeasure α θ β γ) := by
  obtain ⟨_, hγ, hν, hsub⟩ := mittagLefflerFour_param_pos hα0 hθγ hγβ
  have heq : mittagLefflerFourMeasure α θ β γ = volume.withDensity fun t : ℝ ↦ ENNReal.ofReal
      (Real.Gamma (β + θ) *
        powerDiracConv ((β + θ) - α * (γ + θ / α)) (fun y ↦ posStablePDFReal α t y) 1 *
        powerKernel (γ + θ / α) t) := by
    rw [mittagLefflerFourMeasure_def]
    refine congrArg volume.withDensity (funext fun t ↦ ?_)
    rw [mittagLefflerFourPDF_def, mittagLefflerFourPDFReal_def, hsub]
  rw [heq]
  exact isProbabilityMeasure_withDensity_mul_gamma_powerDiracConv_posStablePDFReal_one hα0 hα1 hγ
    (by linarith)

/-- `mittagLefflerFourMeasure α θ β γ` assigns zero mass to $(-\infty, 0]$. -/
theorem mittagLefflerFourMeasure_Iic_zero (α θ β γ : ℝ) :
    mittagLefflerFourMeasure α θ β γ (Iic 0) = 0 := by
  rw [mittagLefflerFourMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun t ht ↦ by
      rw [mittagLefflerFourPDF_def, mittagLefflerFourPDFReal_of_nonpos α θ β γ ht,
        ENNReal.ofReal_zero], lintegral_zero]

/-- Samples from `mittagLefflerFourMeasure α θ β γ` are almost everywhere strictly positive. -/
theorem ae_pos_mittagLefflerFourMeasure (α θ β γ : ℝ) :
    ∀ᵐ t ∂mittagLefflerFourMeasure α θ β γ, 0 < t := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using mittagLefflerFourMeasure_Iic_zero α θ β γ

private lemma integral_mittagLefflerFourMeasure_eq_setIntegral {α θ β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β) (g : ℝ → ℝ) :
    ∫ t, g t ∂mittagLefflerFourMeasure α θ β γ =
      ∫ t in Ioi (0 : ℝ), g t * mittagLefflerFourPDFReal α θ β γ t := by
  have hrest : mittagLefflerFourMeasure α θ β γ =
      (volume.restrict (Ioi 0)).withDensity (mittagLefflerFourPDF α θ β γ) := by
    rw [← restrict_withDensity measurableSet_Ioi, ← mittagLefflerFourMeasure_def]
    refine Measure.ext fun s hs ↦ ?_
    have hsub_s : s \ Ioi (0 : ℝ) ⊆ Iic 0 := fun _ hx ↦ not_lt.mp hx.2
    rw [Measure.restrict_apply hs, ← measure_inter_add_sdiff s (measurableSet_Ioi (a := (0 : ℝ))),
      measure_mono_null hsub_s (mittagLefflerFourMeasure_Iic_zero α θ β γ), add_zero]
  rw [hrest,
    show mittagLefflerFourPDF α θ β γ =
      fun t ↦ ENNReal.ofReal (mittagLefflerFourPDFReal α θ β γ t) from rfl,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_mittagLefflerFourPDFReal hα0 hα1 hγβ).aemeasurable
      (ae_of_all _ (mittagLefflerFourPDFReal_nonneg hα0 hθγ hγβ))]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

/-- Laplace transform of `mittagLefflerFourPDFReal` (`\label{eq:rho_Linnik_convdensitygen}`,
$0 < \alpha < 1$, $-\theta < \alpha \gamma \le \beta$, $x \ge 0$):
$$\int_0^\infty e^{-x t} p_{\alpha, \theta}(t \mid \beta, \gamma)\,dt =
\Gamma(\beta + \theta)\,E^{\gamma + \theta / \alpha}_{\alpha, \beta + \theta}(-x).$$ -/
theorem laplace_mittagLefflerFourPDFReal {α θ β γ x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * mittagLefflerFourPDFReal α θ β γ t =
      Real.Gamma (β + θ) * Real.prabhakar α (β + θ) (γ + θ / α) (-x) := by
  obtain ⟨_, hγ, hν, hsub⟩ := mittagLefflerFour_param_pos hα0 hθγ hγβ
  have heq : ∀ t : ℝ, mittagLefflerFourPDFReal α θ β γ t = Real.Gamma (β + θ) *
      powerDiracConv ((β + θ) - α * (γ + θ / α)) (fun y ↦ posStablePDFReal α t y) 1 *
      powerKernel (γ + θ / α) t := fun t ↦ by rw [mittagLefflerFourPDFReal_def, hsub]
  simp_rw [heq]
  exact laplace_mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel
    hα0 hα1 hγ (by linarith) hx

/-- Laplace-Stieltjes transform of `mittagLefflerFourMeasure`
(`\label{eq:rho_Linnik_convdensitygen}`, $0 < \alpha < 1$, $-\theta < \alpha \gamma \le \beta$,
$x \ge 0$). -/
theorem integral_exp_neg_mul_mittagLefflerFourMeasure {α θ β γ x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β) (hx : 0 ≤ x) :
    ∫ t, Real.exp (-(x * t)) ∂mittagLefflerFourMeasure α θ β γ =
      Real.Gamma (β + θ) * Real.prabhakar α (β + θ) (γ + θ / α) (-x) := by
  rw [integral_mittagLefflerFourMeasure_eq_setIntegral hα0 hα1 hθγ hγβ,
    laplace_mittagLefflerFourPDFReal hα0 hα1 hθγ hγβ hx]

private lemma integrableOn_and_moment_mittagLefflerFourPDFReal {α θ β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * mittagLefflerFourPDFReal α θ β γ t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ k * mittagLefflerFourPDFReal α θ β γ t =
        mittagLefflerFourMoment α θ β γ k := by
  obtain ⟨hβθ, hγ, hν, _⟩ := mittagLefflerFour_param_pos hα0 hθγ hγβ
  let γ' : ℝ := γ + θ / α + k
  let β' : ℝ := β + θ + k * α
  have hγ' : 0 < γ' := by dsimp only [γ']; positivity
  have hβ' : 0 < β' := by dsimp only [β']; positivity
  have hsub' : β' - α * γ' = β - α * γ := by
    dsimp only [β', γ']; field_simp [hα0.ne']; ring
  have hbase_int := integrableOn_exp_neg_mul_powerDiracConv_posStablePDFReal_mul_powerKernel
    hα0 hα1 hγ' (by linarith : 0 ≤ β' - α * γ') le_rfl one_pos
  have hbase_lap := laplace_powerDiracConv_posStablePDFReal_mul_powerKernel
    hα0 hα1 hγ' (by linarith : 0 ≤ β' - α * γ') le_rfl one_pos
  let C : ℝ := Real.Gamma (β + θ) * Real.Gamma γ' / Real.Gamma (γ + θ / α)
  have hcongr : ∀ t ∈ Ioi (0 : ℝ), t ^ k * mittagLefflerFourPDFReal α θ β γ t =
      C * (Real.exp (-(0 * t)) *
        (powerDiracConv (β' - α * γ') (fun y ↦ posStablePDFReal α t y) 1 *
          powerKernel γ' t)) := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hpow : t ^ k * t ^ (γ + θ / α - 1) = t ^ (γ' - 1) := by
      rw [← Real.rpow_natCast t k, ← Real.rpow_add ht0]
      congr 1; dsimp only [γ']; ring
    rw [mittagLefflerFourPDFReal_of_pos α θ β γ ht0, zero_mul, neg_zero, Real.exp_zero, one_mul,
      hsub', powerKernel_of_pos ht0]
    dsimp only [C]
    have hGγ : Real.Gamma (γ + θ / α) ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
    have hGγ' : Real.Gamma γ' ≠ 0 := (Real.Gamma_pos_of_pos hγ').ne'
    calc t ^ k * (Real.Gamma (β + θ) / Real.Gamma (γ + θ / α) * t ^ (γ + θ / α - 1) *
            powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1)
        = Real.Gamma (β + θ) / Real.Gamma (γ + θ / α) * (t ^ k * t ^ (γ + θ / α - 1)) *
            powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1 := by ring
      _ = _ := by rw [hpow]; field_simp [hGγ, hGγ']
  refine ⟨IntegrableOn.congr_fun (hbase_int.const_mul C)
    (fun t ht ↦ (hcongr t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hbase_lap,
    Real.one_rpow, one_mul, zero_mul, neg_zero, Real.prabhakar_zero, mittagLefflerFourMoment_def]
  dsimp only [C, β', γ']
  ring

/-- Finite moments of all orders (`\label{eq:rho_Linnik_convdensitygen_moments}`, $0 < \alpha < 1$,
$-\theta < \alpha \gamma \le \beta$): $t \mapsto t^k$ is integrable under
`mittagLefflerFourMeasure α θ β γ` for every $k \in \mathbb{N}$. -/
theorem integrable_pow_mittagLefflerFourMeasure {α θ β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β) (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k) (mittagLefflerFourMeasure α θ β γ) := by
  rw [mittagLefflerFourMeasure_def,
    show mittagLefflerFourPDF α θ β γ =
      fun t ↦ ENNReal.ofReal (mittagLefflerFourPDFReal α θ β γ t) from rfl,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_mittagLefflerFourPDFReal hα0 hα1 hγβ).aemeasurable
      (ae_of_all _ (mittagLefflerFourPDFReal_nonneg hα0 hθγ hγβ)),
    ← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Iic,
    IntegrableOn.congr_fun (integrableOn_and_moment_mittagLefflerFourPDFReal hα0 hα1 hθγ hγβ k).1
      (fun _ _ ↦ by rw [smul_eq_mul, mul_comm]) measurableSet_Ioi⟩
  dsimp only
  rw [mittagLefflerFourPDFReal_of_nonpos α θ β γ ht, zero_smul]

/-- Closed-form $k$-th raw moment of `mittagLefflerFourMeasure`
(`\label{eq:rho_Linnik_convdensitygen_moments}`, $0 < \alpha < 1$,
$-\theta < \alpha \gamma \le \beta$, $k \in \mathbb{N}$). -/
theorem integral_pow_mittagLefflerFourMeasure {α θ β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β) (k : ℕ) :
    ∫ t, t ^ k ∂mittagLefflerFourMeasure α θ β γ = mittagLefflerFourMoment α θ β γ k := by
  rw [integral_mittagLefflerFourMeasure_eq_setIntegral hα0 hα1 hθγ hγβ,
    (integrableOn_and_moment_mittagLefflerFourPDFReal hα0 hα1 hθγ hγβ k).2]

/-- Boundary identity at $\gamma = \beta / \alpha$ (`\label{eq:ML4par_identity}`,
$0 < \alpha < 1$, $-\theta < \beta$):
$p_{\alpha, \theta}(t \mid \beta, \beta / \alpha) = p_{\alpha, \beta + \theta}(t)$. -/
theorem mittagLefflerFourPDFReal_boundary_right {α θ β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθβ : -θ < β) (t : ℝ) :
    mittagLefflerFourPDFReal α θ β (β / α) t = mittagLefflerTwoPDFReal α (β + θ) t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [mittagLefflerFourPDFReal_of_nonpos α θ β (β / α) ht,
      mittagLefflerTwoPDFReal_of_nonpos α (β + θ) ht]
  · have hβθ : 0 < β + θ := by linarith
    have hβαθ : 0 < (β + θ) / α := div_pos hβθ hα0
    have hsub : β - α * (β / α) = 0 := by field_simp [hα0.ne']; ring
    have hsum : β / α + θ / α = (β + θ) / α := by ring
    have hpow : t ^ ((β + θ) / α - 1) * t = t ^ ((β + θ) / α) := by
      rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
    rw [mittagLefflerFourPDFReal_of_pos α θ β (β / α) ht, hsub, hsum,
      powerDiracConv_zero_posStablePDFReal hα0 hα1 t 1,
      mittagLefflerTwoPDFReal_def, mittagLefflerOnePDFReal_of_pos ht,
      add_comm (1 : ℝ) (β + θ), Real.Gamma_add_one hβθ.ne',
      add_comm (1 : ℝ) ((β + θ) / α), Real.Gamma_add_one hβαθ.ne']
    have hG1 : Real.Gamma ((β + θ) / α) ≠ 0 := (Real.Gamma_pos_of_pos hβαθ).ne'
    calc Real.Gamma (β + θ) / Real.Gamma ((β + θ) / α) *
            t ^ ((β + θ) / α - 1) * posStablePDFReal α t 1
        = Real.Gamma (β + θ) / Real.Gamma ((β + θ) / α) *
            (t ^ ((β + θ) / α - 1) * t) * t⁻¹ * posStablePDFReal α t 1 := by
          field_simp [ht.ne']
      _ = ((β + θ) * Real.Gamma (β + θ)) /
            (((β + θ) / α) * Real.Gamma ((β + θ) / α)) *
            t ^ ((β + θ) / α) * ((α * t)⁻¹ * posStablePDFReal α t 1) := by
          rw [hpow]; field_simp [hα0.ne', hβθ.ne', hG1, ht.ne']

/-- Measure-level boundary identity $\mathrm{ML}(\alpha, \theta \mid \beta, \beta / \alpha) =
\mathrm{ML}(\alpha, \beta + \theta)$ (`\label{eq:ML4par_identity}`, $0 < \alpha < 1$,
$-\theta < \beta$). -/
theorem mittagLefflerFourMeasure_boundary_right {α θ β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθβ : -θ < β) :
    mittagLefflerFourMeasure α θ β (β / α) = mittagLefflerTwoMeasure α (β + θ) := by
  rw [mittagLefflerFourMeasure_def, mittagLefflerTwoMeasure_def]
  exact congrArg volume.withDensity
    (funext fun t ↦ by rw [mittagLefflerFourPDF_def, mittagLefflerTwoPDF_def,
      mittagLefflerFourPDFReal_boundary_right hα0 hα1 hθβ t])

/-- Boundary identity at $\beta = \alpha \gamma$ (`\label{eq:ML4par_identity}`,
$0 < \alpha < 1$, $-\theta < \alpha \gamma$):
$p_{\alpha, \theta}(t \mid \alpha \gamma, \gamma) = p_{\alpha, \alpha \gamma + \theta}(t)$. -/
theorem mittagLefflerFourPDFReal_boundary_left {α θ γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (t : ℝ) :
    mittagLefflerFourPDFReal α θ (α * γ) γ t = mittagLefflerTwoPDFReal α (α * γ + θ) t := by
  have h := mittagLefflerFourPDFReal_boundary_right hα0 hα1 hθγ t
  rwa [mul_div_cancel_left₀ γ hα0.ne'] at h

/-- Measure-level boundary identity $\mathrm{ML}(\alpha, \theta \mid \alpha \gamma, \gamma) =
\mathrm{ML}(\alpha, \alpha \gamma + \theta)$ (`\label{eq:ML4par_identity}`, $0 < \alpha < 1$,
$-\theta < \alpha \gamma$). -/
theorem mittagLefflerFourMeasure_boundary_left {α θ γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) :
    mittagLefflerFourMeasure α θ (α * γ) γ = mittagLefflerTwoMeasure α (α * γ + θ) := by
  have h := mittagLefflerFourMeasure_boundary_right hα0 hα1 hθγ
  rwa [mul_div_cancel_left₀ γ hα0.ne'] at h

/-! ### Section 7 (Proposition 5 & Remark 4): Beta-Product Decomposition -/

/-- Beta-scale mixture density identity (`\label{eq:rho_Linnik_convdensitygen_beta}`, $0 <
\alpha < 1$,
$-\theta < \alpha \gamma < \beta$, $t > 0$):
$$p_{\alpha, \theta}(t \mid \beta, \gamma) = \int_0^1 p_{\alpha, \beta + \theta}(t / u)\,
\mathrm{beta}\!\left(u \,\middle|\, \frac{\theta}{\alpha} + \gamma, \frac{\beta}{\alpha} -
\gamma\right)\frac{du}{u}.$$ -/
theorem mittagLefflerFourPDFReal_eq_betaScaleProductPDFReal {α θ β γ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ < β) (ht : 0 < t) :
    mittagLefflerFourPDFReal α θ β γ t =
      betaScaleProductPDFReal (mittagLefflerTwoPDFReal α (β + θ))
        (θ / α + γ) (β / α - γ) t := by
  obtain ⟨hβθ, hγ, _, _⟩ := mittagLefflerFour_param_pos hα0 hθγ hγβ.le
  have ha : 0 < θ / α + γ := by linarith
  have hb : 0 < β / α - γ := by
    have : γ < β / α := (lt_div_iff₀' hα0).mpr hγβ
    linarith
  have hν : 0 < β - α * γ := sub_pos.mpr hγβ
  have hconv := powerStableConv_eq_Ioo_zero_one_integral hν hα0 hα1 ht 1
  have hν_div : (β - α * γ) / α = β / α - γ := by field_simp [hα0.ne']
  rw [mittagLefflerFourPDFReal_of_pos α θ β γ ht,
    powerDiracConv_posStablePDFReal_of_pos hν, hconv, hν_div,
    betaScaleProductPDFReal_def, ite_eq_left ht, mul_right_comm, mul_assoc,
    ← integral_const_mul, ← integral_mul_const, ← integral_const_mul]
  refine setIntegral_congr_fun (E := ℝ) measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  have htu : 0 < t / u := div_pos ht hu0
  rw [mittagLefflerTwoPDFReal_def, mittagLefflerOnePDFReal_of_pos htu,
    betaPDFReal_eq_gamma_ratio ha hb ⟨hu0, hu1⟩]
  have hab : (θ / α + γ) + (β / α - γ) = (β + θ) / α := by ring
  have hG1 : Real.Gamma (1 + (β + θ)) = (β + θ) * Real.Gamma (β + θ) := by
    rw [add_comm (1 : ℝ) (β + θ), Real.Gamma_add_one hβθ.ne']
  have hG2 : Real.Gamma (1 + (β + θ) / α) =
      ((β + θ) / α) * Real.Gamma ((θ / α + γ) + (β / α - γ)) := by
    rw [hab, add_comm (1 : ℝ) ((β + θ) / α),
      Real.Gamma_add_one (div_pos hβθ hα0).ne']
  have hpow_t : t ^ (β / α - γ) * t ^ (γ + θ / α - 1) =
      (t / u) ^ ((β + θ) / α) * t⁻¹ * u ^ ((β + θ) / α) := by
    rw [← Real.rpow_add ht, Real.div_rpow ht.le hu0.le, div_mul_eq_mul_div,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu0 _).ne',
      ← Real.rpow_neg_one t, ← Real.rpow_add ht]
    congr 1; ring
  have hpow_u : u ^ (-(β / α - γ)) * (1 - u) ^ (β / α - γ - 1) * u⁻¹ =
      (1 - u) ^ (β / α - γ - 1) * u ^ (-(β / α - γ) - 1) := by
    rw [mul_right_comm, ← Real.rpow_neg_one u, ← Real.rpow_add hu0, ← sub_eq_add_neg, mul_comm]
  have hu_split : u ^ ((β + θ) / α) * u ^ (-(β / α - γ) - 1) = u ^ (γ + θ / α - 1) := by
    rw [← Real.rpow_add hu0]; congr 1; ring
  have ha_eq : θ / α + γ = γ + θ / α := add_comm _ _
  have hGγ : Real.Gamma (γ + θ / α) ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  have hGb : Real.Gamma (β / α - γ) ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGab : Real.Gamma ((θ / α + γ) + (β / α - γ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hGab' : Real.Gamma ((γ * α + θ + (β - γ * α)) / α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (by linarith) hα0)).ne'
  rw [hG1, hG2]
  have hLHS : Real.Gamma (β + θ) / Real.Gamma (γ + θ / α) *
      (t ^ (β / α - γ) / Real.Gamma (β / α - γ) *
        (posStablePDFReal α (t / u) 1 * u ^ (-(β / α - γ)) *
          (1 - u) ^ (β / α - γ - 1) / u) * t ^ (γ + θ / α - 1)) =
      Real.Gamma (β + θ) / (Real.Gamma (γ + θ / α) * Real.Gamma (β / α - γ)) *
        (t ^ (β / α - γ) * t ^ (γ + θ / α - 1)) *
        (u ^ (-(β / α - γ)) * (1 - u) ^ (β / α - γ - 1) * u⁻¹) *
        posStablePDFReal α (t / u) 1 := by
    rw [div_eq_mul_inv (posStablePDFReal α (t / u) 1 * _ * _) u]; ring
  rw [hLHS, hpow_t, hpow_u, ha_eq]
  have hLHS2 : Real.Gamma (β + θ) / (Real.Gamma (γ + θ / α) * Real.Gamma (β / α - γ)) *
      ((t / u) ^ ((β + θ) / α) * t⁻¹ * u ^ ((β + θ) / α)) *
      ((1 - u) ^ (β / α - γ - 1) * u ^ (-(β / α - γ) - 1)) *
      posStablePDFReal α (t / u) 1 =
      Real.Gamma (β + θ) / (Real.Gamma (γ + θ / α) * Real.Gamma (β / α - γ)) *
        ((t / u) ^ ((β + θ) / α) * t⁻¹ * (1 - u) ^ (β / α - γ - 1) *
          (u ^ ((β + θ) / α) * u ^ (-(β / α - γ) - 1))) *
        posStablePDFReal α (t / u) 1 := by ring
  rw [hLHS2, hu_split]
  field_simp [hα0.ne', hβθ.ne', hGγ, hGb, hGab, hGab', hu0.ne', ht.ne']

/-- Boundary-form Beta-scale mixture density identity
(`\label{eq:rho_Linnik_convdensitygen_beta_1}`, $0 < \alpha < 1$,
$-\theta < \alpha \gamma < \beta$, $t > 0$):
$$p_{\alpha, \theta}(t \mid \beta, \gamma) =
\int_0^1 p_{\alpha, \theta}\!\left(\frac{t}{u} \,\middle|\, \beta, \frac{\beta}{\alpha}\right)
\mathrm{beta}\!\left(u \,\middle|\, \frac{\theta}{\alpha} + \gamma, \frac{\beta}{\alpha} -
\gamma\right)\frac{du}{u}.$$ -/
theorem mittagLefflerFourPDFReal_eq_betaScaleProductPDFReal_boundary {α θ β γ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ < β) (ht : 0 < t) :
    mittagLefflerFourPDFReal α θ β γ t =
      betaScaleProductPDFReal (mittagLefflerFourPDFReal α θ β (β / α))
        (θ / α + γ) (β / α - γ) t := by
  have hθβ : -θ < β := lt_trans hθγ hγβ
  rw [mittagLefflerFourPDFReal_eq_betaScaleProductPDFReal hα0 hα1 hθγ hγβ ht,
    betaScaleProductPDFReal_def, betaScaleProductPDFReal_def, ite_eq_left ht, ite_eq_left ht]
  refine setIntegral_congr_fun (E := ℝ) measurableSet_Ioo fun u _ ↦ ?_
  rw [mittagLefflerFourPDFReal_boundary_right hα0 hα1 hθβ (t / u)]

/-- Pushforward law of $(m, b) \mapsto m b$ under
`mittagLefflerTwoMeasure α (β + θ)` $\times$ `betaMeasure (θ / α + γ) (β / α - γ)`
(`\label{eq:ML4par_rvproduct}`, $0 < \alpha < 1$, $-\theta < \alpha \gamma < \beta$). -/
theorem map_mul_mittagLefflerTwoMeasure_prod_betaMeasure_four {α θ β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ < β) :
    (((mittagLefflerTwoMeasure α (β + θ)).prod
        (betaMeasure (θ / α + γ) (β / α - γ))).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) =
      mittagLefflerFourMeasure α θ β γ := by
  obtain ⟨hβθ, hγ, _, _⟩ := mittagLefflerFour_param_pos hα0 hθγ hγβ.le
  have ha : 0 < θ / α + γ := by linarith
  have hb : 0 < β / α - γ := by
    have : γ < β / α := (lt_div_iff₀' hα0).mpr hγβ
    linarith
  have hθ' : -α < β + θ := by linarith
  have _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 hθ'
  have hint_one : Integrable (fun _ : ℝ ↦ (1 : ℝ))
      (volume.withDensity (mittagLefflerTwoPDF α (β + θ))) := by
    rw [← mittagLefflerTwoMeasure_def]
    exact integrable_const (1 : ℝ)
  have hint_ml : Integrable (mittagLefflerTwoPDFReal α (β + θ)) volume := by
    simpa only [smul_eq_mul, mul_one] using
      (TauCeti.Probability.integrable_withDensity_ofReal_iff
        (measurable_mittagLefflerTwoPDFReal hα0 hα1 (β + θ)).aemeasurable
        (ae_of_all _ (mittagLefflerTwoPDFReal_nonneg hα0 hα1 hθ'))).mp hint_one
  have hmap := map_mul_prod_withDensity_betaMeasure
    (measurable_mittagLefflerTwoPDFReal hα0 hα1 (β + θ))
    (mittagLefflerTwoPDFReal_nonneg hα0 hα1 hθ')
    (fun u hu ↦ mittagLefflerTwoPDFReal_of_nonpos α (β + θ) hu.le)
    hint_ml ha hb
  change (((mittagLefflerTwoMeasure α (β + θ)).prod
      (betaMeasure (θ / α + γ) (β / α - γ))).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) =
    betaScaleProductMeasure (mittagLefflerTwoPDFReal α (β + θ)) (θ / α + γ) (β / α - γ) at hmap
  rw [hmap, betaScaleProductMeasure_def, mittagLefflerFourMeasure_def]
  refine congrArg volume.withDensity (funext fun t ↦ ?_)
  rcases le_or_gt t 0 with ht | ht
  · have hzero : ∫ u in Ioo (0 : ℝ) 1,
        mittagLefflerTwoPDFReal α (β + θ) (t / u) *
          betaPDFReal (θ / α + γ) (β / α - γ) u / u = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      have htu : t / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hu.1.le
      rw [mittagLefflerTwoPDFReal_of_nonpos α (β + θ) htu, zero_mul, zero_div]
    rw [betaScaleProductPDF_def, mittagLefflerFourPDF_def,
      mittagLefflerFourPDFReal_of_nonpos α θ β γ ht, betaScaleProductPDFReal_def,
      hzero, ite_self, ENNReal.ofReal_zero]
  · rw [betaScaleProductPDF_def, mittagLefflerFourPDF_def,
      mittagLefflerFourPDFReal_eq_betaScaleProductPDFReal hα0 hα1 hθγ hγβ ht]

/-- Distributional product decomposition: for independent
$M_{\alpha, \beta + \theta} \sim \mathrm{ML}(\alpha, \beta + \theta)$ and
$B \sim \mathrm{Beta}(\theta / \alpha + \gamma, \beta / \alpha - \gamma)$ with $0 < \alpha < 1$
and $-\theta < \alpha \gamma < \beta$, the product $M_{\alpha, \beta + \theta} \cdot B$ has law
$\mathrm{ML}(\alpha, \theta \mid \beta, \gamma)$. -/
theorem IndepFun.hasLaw_mul_mittagLefflerTwo_beta_four
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {M B : Ω → ℝ} {α θ β γ : ℝ}
    (hMB : IndepFun M B P)
    (hM : HasLaw M (mittagLefflerTwoMeasure α (β + θ)) P)
    (hB : HasLaw B (betaMeasure (θ / α + γ) (β / α - γ)) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ < β) :
    HasLaw (fun ω ↦ M ω * B ω) (mittagLefflerFourMeasure α θ β γ) P := by
  obtain ⟨_, hγ, _, _⟩ := mittagLefflerFour_param_pos hα0 hθγ hγβ.le
  have ha : 0 < θ / α + γ := by linarith
  have hb : 0 < β / α - γ := by
    have : γ < β / α := (lt_div_iff₀' hα0).mpr hγβ
    linarith
  have _ : IsProbabilityMeasure (betaMeasure (θ / α + γ) (β / α - γ)) :=
    isProbabilityMeasureBeta ha hb
  have _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hprod : HasLaw (fun ω ↦ (M ω, B ω))
      ((mittagLefflerTwoMeasure α (β + θ)).prod (betaMeasure (θ / α + γ) (β / α - γ))) P :=
    (indepFun_iff_hasLaw_prodMk_prod hM hB).mp hMB
  exact HasLaw.fun_comp
    ⟨(measurable_fst.mul measurable_snd).aemeasurable,
      map_mul_mittagLefflerTwoMeasure_prod_betaMeasure_four hα0 hα1 hθγ hγβ⟩ hprod

/-- Boundary-form distributional product decomposition:
$M_{\alpha, \theta \mid \beta, \beta / \alpha} \cdot
B_{\theta / \alpha + \gamma, \beta / \alpha - \gamma} \sim
\mathrm{ML}(\alpha, \theta \mid \beta, \gamma)$ for $0 < \alpha < 1$ and
$-\theta < \alpha \gamma < \beta$. -/
theorem IndepFun.hasLaw_mul_mittagLefflerFour_boundary_beta
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {M B : Ω → ℝ} {α θ β γ : ℝ}
    (hMB : IndepFun M B P)
    (hM : HasLaw M (mittagLefflerFourMeasure α θ β (β / α)) P)
    (hB : HasLaw B (betaMeasure (θ / α + γ) (β / α - γ)) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ < β) :
    HasLaw (fun ω ↦ M ω * B ω) (mittagLefflerFourMeasure α θ β γ) P := by
  have hθβ : -θ < β := lt_trans hθγ hγβ
  rw [mittagLefflerFourMeasure_boundary_right hα0 hα1 hθβ] at hM
  exact IndepFun.hasLaw_mul_mittagLefflerTwo_beta_four hMB hM hB hα0 hα1 hθγ hγβ

/-- Specialization at $\gamma = 0$ (`\label{rem:ML4par_rvproduct}`, Banderier et al.):
$M_{\alpha, \beta + \theta} \cdot B_{\theta / \alpha, \beta / \alpha} \sim
\mathrm{ML}(\alpha, \theta \mid \beta, 0)$ for $0 < \alpha < 1$, $\theta > 0$, $\beta > 0$. -/
theorem IndepFun.hasLaw_mul_mittagLefflerFour_gamma_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {M B : Ω → ℝ} {α θ β : ℝ}
    (hMB : IndepFun M B P)
    (hM : HasLaw M (mittagLefflerTwoMeasure α (β + θ)) P)
    (hB : HasLaw B (betaMeasure (θ / α) (β / α)) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hβ : 0 < β) :
    HasLaw (fun ω ↦ M ω * B ω) (mittagLefflerFourMeasure α θ β 0) P := by
  have hB' : HasLaw B (betaMeasure (θ / α + 0) (β / α - 0)) P := by
    simpa only [add_zero, sub_zero] using hB
  exact IndepFun.hasLaw_mul_mittagLefflerTwo_beta_four hMB hM hB' hα0 hα1
    (by simp [hθ]) (by simp [hβ])

/-- Specialization at $\theta = 0$ (`\label{rem:ML4par_rvproduct}`, Bertoin and Yor):
$M_{\alpha, 0 \mid \beta, \beta / \alpha} \cdot B_{\gamma, \beta / \alpha - \gamma} \sim
\mathrm{ML}(\alpha, 0 \mid \beta, \gamma)$ for $0 < \alpha < 1$, $\gamma > 0$,
$\alpha \gamma < \beta$. -/
theorem IndepFun.hasLaw_mul_mittagLefflerFour_theta_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {M B : Ω → ℝ} {α β γ : ℝ}
    (hMB : IndepFun M B P)
    (hM : HasLaw M (mittagLefflerFourMeasure α 0 β (β / α)) P)
    (hB : HasLaw B (betaMeasure γ (β / α - γ)) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hγβ : α * γ < β) :
    HasLaw (fun ω ↦ M ω * B ω) (mittagLefflerFourMeasure α 0 β γ) P := by
  have hB' : HasLaw B (betaMeasure (0 / α + γ) (β / α - γ)) P := by
    simpa only [zero_div, zero_add] using hB
  exact IndepFun.hasLaw_mul_mittagLefflerFour_boundary_beta hMB hM hB' hα0 hα1
    (by simpa only [neg_zero] using mul_pos hα0 hγ) hγβ

/-! ### Section 7 (Proposition 6 & Remark 5): Positive-Stable Mixtures of `ML(α, θ | β, γ)` -/

/-- Real-valued density
$$h_{\alpha, \theta; \sigma}(t \mid z, \beta, \gamma) =
\int_0^\infty f_\sigma(t \mid z u)\,dP_{\alpha, \theta}(u \mid \beta, \gamma)$$
of the $\sigma$-stable scale mixture mixed by $\mathrm{ML}(\alpha, \theta \mid \beta, \gamma)$. -/
noncomputable def mlFourMixturePDFReal (α θ β γ σ z t : ℝ) : ℝ :=
  stableMixturePDFReal σ z (mittagLefflerFourMeasure α θ β γ) t

/-- `ℝ≥0∞`-valued Lebesgue density lifting `mlFourMixturePDFReal α θ β γ σ z`. -/
noncomputable def mlFourMixturePDF (α θ β γ σ z t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (mlFourMixturePDFReal α θ β γ σ z t)

/-- Probability measure $H_{\alpha, \theta; \sigma}(z, \beta, \gamma)$ on $\mathbb{R}$ with
Lebesgue density `mlFourMixturePDF α θ β γ σ z`. -/
noncomputable def mlFourMixtureMeasure (α θ β γ σ z : ℝ) : Measure ℝ :=
  volume.withDensity (mlFourMixturePDF α θ β γ σ z)

lemma mlFourMixturePDFReal_def (α θ β γ σ z t : ℝ) :
    mlFourMixturePDFReal α θ β γ σ z t =
      stableMixturePDFReal σ z (mittagLefflerFourMeasure α θ β γ) t := rfl

lemma mlFourMixturePDF_def (α θ β γ σ z t : ℝ) :
    mlFourMixturePDF α θ β γ σ z t = ENNReal.ofReal (mlFourMixturePDFReal α θ β γ σ z t) := rfl

lemma mlFourMixtureMeasure_def (α θ β γ σ z : ℝ) :
    mlFourMixtureMeasure α θ β γ σ z = volume.withDensity (mlFourMixturePDF α θ β γ σ z) := rfl

lemma mlFourMixtureMeasure_eq_stableMixtureMeasure (α θ β γ σ z : ℝ) :
    mlFourMixtureMeasure α θ β γ σ z =
      stableMixtureMeasure σ z (mittagLefflerFourMeasure α θ β γ) := rfl

/-- Pointwise nonnegativity of `mlFourMixturePDFReal α θ β γ σ z t`. -/
theorem mlFourMixturePDFReal_nonneg (α θ β γ σ z t : ℝ) :
    0 ≤ mlFourMixturePDFReal α θ β γ σ z t :=
  stableMixturePDFReal_nonneg σ z (mittagLefflerFourMeasure α θ β γ) t

/-- For $0 < \alpha < 1$, $-\theta < \alpha \gamma \le \beta$, $0 < \sigma < 1$, and $z > 0$,
`mlFourMixtureMeasure α θ β γ σ z` is a probability measure. -/
theorem isProbabilityMeasure_mlFourMixtureMeasure {α θ β γ σ z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) :
    IsProbabilityMeasure (mlFourMixtureMeasure α θ β γ σ z) := by
  let _ := isProbabilityMeasure_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ
  rw [mlFourMixtureMeasure_eq_stableMixtureMeasure]
  exact isProbabilityMeasure_stableMixtureMeasure hσ0 hσ1 hz
    (mittagLefflerFourMeasure_Iic_zero α θ β γ)

/-- Measure-integral representation of `mlFourMixturePDFReal`. -/
theorem mlFourMixturePDFReal_eq_integral_mittagLefflerFourMeasure (α θ β γ σ z t : ℝ) :
    mlFourMixturePDFReal α θ β γ σ z t =
      ∫ u in Ioi (0 : ℝ), posStablePDFReal σ (z * u) t ∂mittagLefflerFourMeasure α θ β γ :=
  rfl

/-- Explicit Lebesgue density integral representation of `mlFourMixturePDFReal`
(`\label{eq:ML4par_rvproduct_density}`, $0 < \alpha < 1$, $-\theta < \alpha \gamma \le \beta$). -/
theorem mlFourMixturePDFReal_eq_setIntegral_mittagLefflerFourPDFReal {α θ β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β) (σ z t : ℝ) :
    mlFourMixturePDFReal α θ β γ σ z t =
      ∫ u in Ioi (0 : ℝ),
        posStablePDFReal σ (z * u) t * mittagLefflerFourPDFReal α θ β γ u := by
  rw [mlFourMixturePDFReal_def, mittagLefflerFourMeasure_def]
  exact stableMixturePDFReal_withDensity σ z
    (measurable_mittagLefflerFourPDFReal hα0 hα1 hγβ)
    (mittagLefflerFourPDFReal_nonneg hα0 hθγ hγβ) t

/-- Proposition 6, item 1:
for independent $S_{\sigma; z} \sim F_\sigma(z)$ and
$M_{\alpha, \theta \mid \beta, \gamma} \sim \mathrm{ML}(\alpha, \theta \mid \beta, \gamma)$
($0 < \alpha < 1$, $-\theta < \alpha \gamma \le \beta$, $0 < \sigma < 1$, $z > 0$), the product
$S_{\sigma; z} M_{\alpha, \theta \mid \beta, \gamma}^{1 / \sigma}$ has law
`mlFourMixtureMeasure α θ β γ σ z`. -/
theorem IndepFun.hasLaw_mul_rpow_posStable_mittagLefflerFour
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S M : Ω → ℝ}
    {α θ β γ σ z : ℝ}
    (hSM : IndepFun S M P)
    (hS : HasLaw S (posStableMeasure σ z) P)
    (hM : HasLaw M (mittagLefflerFourMeasure α θ β γ) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) :
    HasLaw (fun ω ↦ S ω * M ω ^ (1 / σ)) (mlFourMixtureMeasure α θ β γ σ z) P := by
  let _ := isProbabilityMeasure_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ
  rw [mlFourMixtureMeasure_eq_stableMixtureMeasure]
  exact IndepFun.hasLaw_mul_rpow_posStable hSM hS hM hσ0 hσ1 hz
    (mittagLefflerFourMeasure_Iic_zero α θ β γ)

/-- Proposition 6, item 2 (density Laplace transform,
$0 < \alpha < 1$, $-\theta < \alpha \gamma \le \beta$, $0 < \sigma < 1$, $z > 0$, $x \ge 0$):
$$\int_0^\infty e^{-x t} h_{\alpha, \theta; \sigma}(t \mid z, \beta, \gamma)\,dt =
\Gamma(\beta + \theta)\,E^{\gamma + \theta / \alpha}_{\alpha, \beta + \theta}(-z x^\sigma).$$ -/
theorem laplace_mlFourMixturePDFReal {α θ β γ σ z x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * mlFourMixturePDFReal α θ β γ σ z t =
      Real.Gamma (β + θ) * Real.prabhakar α (β + θ) (γ + θ / α) (-(z * x ^ σ)) := by
  let _ := isProbabilityMeasure_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ
  simp_rw [mlFourMixturePDFReal_def]
  rw [laplace_stableMixturePDFReal hσ0 hσ1 hz (mittagLefflerFourMeasure_Iic_zero α θ β γ) hx,
    integral_exp_neg_mul_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ
      (mul_nonneg hz.le (Real.rpow_nonneg hx σ))]

/-- Laplace-Stieltjes transform of `mlFourMixtureMeasure`
(`\label{eq:ML4par_rvproduct_LT}`, $x \ge 0$). -/
theorem integral_exp_neg_mul_mlFourMixtureMeasure {α θ β γ σ z x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ t, Real.exp (-(x * t)) ∂mlFourMixtureMeasure α θ β γ σ z =
      Real.Gamma (β + θ) * Real.prabhakar α (β + θ) (γ + θ / α) (-(z * x ^ σ)) := by
  let _ := isProbabilityMeasure_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ
  rw [mlFourMixtureMeasure_eq_stableMixtureMeasure,
    integral_exp_neg_mul_stableMixtureMeasure hσ0 hσ1 hz
      (mittagLefflerFourMeasure_Iic_zero α θ β γ) hx,
    integral_exp_neg_mul_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ
      (mul_nonneg hz.le (Real.rpow_nonneg hx σ))]

/-- Proposition 6, item 2 (`\label{eq:ML4par_rvproduct_LT}`, $x \ge 0$):
$$\mathbb{E}\!\left[e^{-x S_{\sigma; z} M_{\alpha, \theta \mid \beta, \gamma}^{1 / \sigma}}\right]
= \Gamma(\beta + \theta)\,E^{\gamma + \theta / \alpha}_{\alpha, \beta + \theta}(-z x^\sigma).$$ -/
theorem IndepFun.expect_exp_neg_mul_rpow_posStable_mittagLefflerFour
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S M : Ω → ℝ}
    {α θ β γ σ z x : ℝ}
    (hSM : IndepFun S M P)
    (hS : HasLaw S (posStableMeasure σ z) P)
    (hM : HasLaw M (mittagLefflerFourMeasure α θ β γ) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ ω, Real.exp (-(x * (S ω * M ω ^ (1 / σ)))) ∂P =
      Real.Gamma (β + θ) * Real.prabhakar α (β + θ) (γ + θ / α) (-(z * x ^ σ)) := by
  let _ := isProbabilityMeasure_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ
  rw [IndepFun.expect_exp_neg_mul_rpow_posStable hSM hS hM hσ0 hσ1 hz
    (mittagLefflerFourMeasure_Iic_zero α θ β γ) hx]
  have h1 := hM.integral_comp
    (f := fun u : ℝ ↦ Real.exp (-(z * x ^ σ * u))) (by fun_prop)
  dsimp only [Function.comp_def] at h1
  rw [h1, integral_exp_neg_mul_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ
    (mul_nonneg hz.le (Real.rpow_nonneg hx σ))]

/-- Proposition 6, item 3 (`\label{eq:ML4par_rvproduct_density_infseries}`, subcritical regime
$0 < \sigma < \alpha < 1$, $-\theta < \alpha \gamma \le \beta$, all $z > 0$ and $t > 0$):
convergent Pollard moment-series representation of `mlFourMixturePDFReal`. -/
theorem hasSum_mlFourMixturePDFReal_pollard_of_lt {α θ β γ σ z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β)
    (hσ0 : 0 < σ) (hσα : σ < α) (hz : 0 < z) (ht : 0 < t) :
    HasSum (fun k : ℕ ↦
        pollardMixtureSeriesTerm σ z t (mittagLefflerFourMoment α θ β γ) (k + 1))
      (mlFourMixturePDFReal α θ β γ σ z t) := by
  obtain ⟨hb, hc, _, _⟩ := mittagLefflerFour_param_pos hα0 hθγ hγβ
  have hrest : (mittagLefflerFourMeasure α θ β γ).restrict (Ioi 0) =
      mittagLefflerFourMeasure α θ β γ :=
    Measure.restrict_eq_self_of_ae_mem (ae_pos_mittagLefflerFourMeasure α θ β γ)
  have hmom_int : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k)
      ((mittagLefflerFourMeasure α θ β γ).restrict (Ioi 0)) := fun k ↦
    (integrable_pow_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ k).integrableOn
  have hmom_eq : ∀ k : ℕ, ∫ u in Ioi (0 : ℝ), u ^ k ∂mittagLefflerFourMeasure α θ β γ =
      gammaRatioMoment α (β + θ) (γ + θ / α) k := fun k ↦ by
    rw [hrest, integral_pow_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ k,
      mittagLefflerFourMoment_eq_gammaRatioMoment]
  exact (hasSum_stableMixturePDFReal_of_gammaRatioMoment_lt hσ0 hσα hα1 hb hc hz ht
    (mittagLefflerFourMeasure_Iic_zero α θ β γ) hmom_int hmom_eq).congr_fun fun k ↦ by
      rw [show mittagLefflerFourMoment α θ β γ = gammaRatioMoment α (β + θ) (γ + θ / α) from
        funext (mittagLefflerFourMoment_eq_gammaRatioMoment α θ β γ)]

/-- Subcritical ($0 < \sigma < \alpha < 1$) `tsum` Pollard moment-series identity for
`mlFourMixturePDFReal`. -/
theorem mlFourMixturePDFReal_eq_pollardSeries_of_lt {α θ β γ σ z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β)
    (hσ0 : 0 < σ) (hσα : σ < α) (hz : 0 < z) (ht : 0 < t) :
    mlFourMixturePDFReal α θ β γ σ z t =
      ∑' k : ℕ, pollardMixtureSeriesTerm σ z t (mittagLefflerFourMoment α θ β γ) (k + 1) :=
  (hasSum_mlFourMixturePDFReal_pollard_of_lt hα0 hα1 hθγ hγβ hσ0 hσα hz ht).tsum_eq.symm

/-- Proposition 6, item 3 (`\label{eq:ML4par_rvproduct_density_infseries}`, critical regime
$\sigma = \alpha \in (0, 1)$, $-\theta < \alpha \gamma \le \beta$, $0 < z < t^\alpha$):
convergent Pollard moment-series representation of `mlFourMixturePDFReal`. -/
theorem hasSum_mlFourMixturePDFReal_pollard_of_eq {α θ β γ z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β)
    (hz : 0 < z) (ht : 0 < t) (hzt : z < t ^ α) :
    HasSum (fun k : ℕ ↦
        pollardMixtureSeriesTerm α z t (mittagLefflerFourMoment α θ β γ) (k + 1))
      (mlFourMixturePDFReal α θ β γ α z t) := by
  obtain ⟨hb, hc, _, _⟩ := mittagLefflerFour_param_pos hα0 hθγ hγβ
  have hrest : (mittagLefflerFourMeasure α θ β γ).restrict (Ioi 0) =
      mittagLefflerFourMeasure α θ β γ :=
    Measure.restrict_eq_self_of_ae_mem (ae_pos_mittagLefflerFourMeasure α θ β γ)
  have hmom_int : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k)
      ((mittagLefflerFourMeasure α θ β γ).restrict (Ioi 0)) := fun k ↦
    (integrable_pow_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ k).integrableOn
  have hmom_eq : ∀ k : ℕ, ∫ u in Ioi (0 : ℝ), u ^ k ∂mittagLefflerFourMeasure α θ β γ =
      gammaRatioMoment α (β + θ) (γ + θ / α) k := fun k ↦ by
    rw [hrest, integral_pow_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ k,
      mittagLefflerFourMoment_eq_gammaRatioMoment]
  exact (hasSum_stableMixturePDFReal_of_gammaRatioMoment_eq hα0 hα1 hb hc hz ht hzt
    (mittagLefflerFourMeasure_Iic_zero α θ β γ) hmom_int hmom_eq).congr_fun fun k ↦ by
      rw [show mittagLefflerFourMoment α θ β γ = gammaRatioMoment α (β + θ) (γ + θ / α) from
        funext (mittagLefflerFourMoment_eq_gammaRatioMoment α θ β γ)]

/-- Critical ($\sigma = \alpha \in (0, 1)$, $0 < z < t^\alpha$) `tsum` Pollard moment-series
identity for `mlFourMixturePDFReal`. -/
theorem mlFourMixturePDFReal_eq_pollardSeries_of_eq {α θ β γ z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθγ : -θ < α * γ) (hγβ : α * γ ≤ β)
    (hz : 0 < z) (ht : 0 < t) (hzt : z < t ^ α) :
    mlFourMixturePDFReal α θ β γ α z t =
      ∑' k : ℕ, pollardMixtureSeriesTerm α z t (mittagLefflerFourMoment α θ β γ) (k + 1) :=
  (hasSum_mlFourMixturePDFReal_pollard_of_eq hα0 hα1 hθγ hγβ hz ht hzt).tsum_eq.symm

/-- Remark 5: setting $\beta = \gamma = 1$ specializes
`mlFourMixturePDFReal` to the two-parameter Mittag-Leffler stable mixture density. -/
theorem mlFourMixturePDFReal_one_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (θ σ z t : ℝ) :
    mlFourMixturePDFReal α θ 1 1 σ z t =
      stableMixturePDFReal σ z (mittagLefflerTwoMeasure α θ) t := by
  rw [mlFourMixturePDFReal_def, mittagLefflerFourMeasure_one_one hα0 hα1 θ]

/-- Remark 5: setting $\beta = \gamma = 1$ specializes
`mlFourMixtureMeasure` to `stableMixtureMeasure σ z (mittagLefflerTwoMeasure α θ)`. -/
theorem mlFourMixtureMeasure_one_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (θ σ z : ℝ) :
    mlFourMixtureMeasure α θ 1 1 σ z =
      stableMixtureMeasure σ z (mittagLefflerTwoMeasure α θ) := by
  rw [mlFourMixtureMeasure_eq_stableMixtureMeasure, mittagLefflerFourMeasure_one_one hα0 hα1 θ]

/-! ### Section 7.1 (Proposition 7): Generalised Lamperti-Type Laws -/

/-- Proposition 7: for $0 < \alpha < 1$,
$0 < \alpha \gamma + \theta \le 1$, $z > 0$, and $t > 0$, the density of
$S_{\alpha; z} M_{\alpha, \theta \mid 1 - \theta, \gamma}^{1 / \alpha}$ is given globally by
$$h_{\alpha, \theta; \alpha}(t \mid z, 1 - \theta, \gamma) =
\frac{1}{\pi}\,\mathrm{Im}\,
\frac{t^{\alpha \gamma + \theta - 1}}{(z e^{-i \pi \alpha} + t^\alpha)^{\gamma + \theta / \alpha}}
$$
for all $z > 0$ and $t > 0$. -/
theorem mlFourMixturePDFReal_one_sub_eq_im_div_cpow {α θ γ z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (h0 : 0 < α * γ + θ) (h1 : α * γ + θ ≤ 1)
    (hz : 0 < z) (ht : 0 < t) :
    mlFourMixturePDFReal α θ (1 - θ) γ α z t =
      (Real.pi)⁻¹ * (((t ^ (α * γ + θ - 1) : ℝ) : ℂ) /
        (((z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) +
          ((t ^ α : ℝ) : ℂ)) ^ ((γ + θ / α : ℝ) : ℂ))).im := by
  have hθγ : -θ < α * γ := by linarith
  have hγβ : α * γ ≤ 1 - θ := by linarith
  let _ := isProbabilityMeasure_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ
  have hc : 0 < γ + θ / α := (mittagLefflerFour_param_pos hα0 hθγ hγβ).2.1
  have hrest : (mittagLefflerFourMeasure α θ (1 - θ) γ).restrict (Ioi 0) =
      mittagLefflerFourMeasure α θ (1 - θ) γ :=
    Measure.restrict_eq_self_of_ae_mem (ae_pos_mittagLefflerFourMeasure α θ (1 - θ) γ)
  have hmom_int : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k)
      ((mittagLefflerFourMeasure α θ (1 - θ) γ).restrict (Ioi 0)) := fun k ↦
    (integrable_pow_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ k).integrableOn
  have hmom_eq : ∀ k : ℕ,
      ∫ u in Ioi (0 : ℝ), u ^ k ∂mittagLefflerFourMeasure α θ (1 - θ) γ =
        gammaRatioMoment α 1 (γ + θ / α) k := fun k ↦ by
    rw [hrest, integral_pow_mittagLefflerFourMeasure hα0 hα1 hθγ hγβ k,
      mittagLefflerFourMoment_eq_gammaRatioMoment, sub_add_cancel]
  have hαc : α * (γ + θ / α) - 1 = α * γ + θ - 1 := by field_simp [hα0.ne']
  rw [mlFourMixturePDFReal_def,
    stableMixturePDFReal_eq_im_div_cpow_of_gammaRatioMoment hα0 hα1 hc hz ht
      (mittagLefflerFourMeasure_Iic_zero α θ (1 - θ) γ) hmom_int hmom_eq,
    hαc]

/-- Proposition 7 Laplace transform (`\label{prop:Lamperti-type_gen}`,
$0 < \alpha < 1$, $0 < \alpha \gamma + \theta \le 1$, $z > 0$, $x \ge 0$):
$$\int_0^\infty e^{-x t} h_{\alpha, \theta; \alpha}(t \mid z, 1 - \theta, \gamma)\,dt =
E^{\gamma + \theta / \alpha}_{\alpha, 1}(-z x^\alpha).$$ -/
theorem laplace_mlFourMixturePDFReal_one_sub {α θ γ z x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (h0 : 0 < α * γ + θ) (h1 : α * γ + θ ≤ 1)
    (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * mlFourMixturePDFReal α θ (1 - θ) γ α z t =
      Real.prabhakar α 1 (γ + θ / α) (-(z * x ^ α)) := by
  have h := laplace_mlFourMixturePDFReal hα0 hα1 (by linarith : -θ < α * γ)
    (by linarith : α * γ ≤ 1 - θ) hα0 hα1 hz hx
  rwa [sub_add_cancel, Real.Gamma_one, one_mul] at h

/-- Proposition 7 rational Lamperti reduction:
when $\alpha \gamma + \theta = \alpha$ ($0 < \alpha < 1$, $z > 0$, $t > 0$),
$h_{\alpha, \theta; \alpha}(t \mid z, 1 - \theta, \gamma)$ reduces to the rational Lamperti
density. -/
theorem mlFourMixturePDFReal_one_sub_eq_lamperti {α θ γ z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαγθ : α * γ + θ = α) (hz : 0 < z) (ht : 0 < t) :
    mlFourMixturePDFReal α θ (1 - θ) γ α z t =
      Real.sin (Real.pi * α) / Real.pi *
        (z * t ^ (α - 1) /
          (z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α))) := by
  have hc1 : γ + θ / α = 1 := by field_simp [hα0.ne']; linarith
  rw [mlFourMixturePDFReal_one_sub_eq_im_div_cpow hα0 hα1 (by linarith) (by linarith) hz ht,
    hαγθ, hc1, Complex.ofReal_one, im_div_cexp_neg_pi_mul_add_rpow_eq α z ht]

/-- Specialization of Proposition 7 at $(\gamma, \theta) = (0, \alpha)$:
$h_{\alpha, \alpha; \alpha}(t \mid z, 1 - \alpha, 0)$ equals the rational Lamperti density
for all $0 < \alpha < 1$, $z > 0$, and $t > 0$. -/
theorem mlFourMixturePDFReal_one_sub_zero_self_eq_lamperti {α z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    mlFourMixturePDFReal α α (1 - α) 0 α z t =
      Real.sin (Real.pi * α) / Real.pi *
        (z * t ^ (α - 1) /
          (z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α))) :=
  mlFourMixturePDFReal_one_sub_eq_lamperti hα0 hα1 (by ring) hz ht

end Papers.arxiv_2507_06665

end
