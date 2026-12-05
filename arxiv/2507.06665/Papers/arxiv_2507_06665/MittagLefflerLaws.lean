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

public import PaperLib.Probability.Kernel.ConditionalDensity
public import Papers.arxiv_2507_06665.LinnikLaws

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Mittag-Leffler Laws, Beta-Product Recursion, and the Mittag-Leffler Markov Chain

This module formalizes (under standard Lean axioms) the 1- and 2-parameter Mittag-Leffler
distributions $\mathrm{ML}(\alpha)$ and $\mathrm{ML}(\alpha, \theta)$, their convolution
representations, Laplace transforms, inverse-power stable law, all-order raw moments, the
$\theta \mapsto \theta + 1$ Beta-product recursion, and the time-homogeneous Mittag-Leffler
Markov chain (Sections 2.4 and 5 of `arXiv:2507.06665v1`).

## Main declarations

- **1- and 2-parameter Mittag-Leffler distributions (`Papers.arxiv_2507_06665`)**:
  `mittagLefflerOnePDFReal`, `mittagLefflerOnePDF`, `mittagLefflerOneMeasure`,
  `mittagLefflerOnePDFReal_eq_powerStableConv`, `mittagLefflerOnePDFReal_eq_posStablePDFReal_rpow`,
  `laplace_mittagLefflerOnePDFReal`, `integral_exp_neg_mul_mittagLefflerOneMeasure`,
  `map_rpow_neg_posStableMeasure_one`, `HasLaw.rpow_neg_posStable_one`,
  `mittagLefflerTwoPDFReal`, `mittagLefflerTwoPDF`, `mittagLefflerTwoMeasure`,
  `mittagLefflerTwoMoment`, `mittagLefflerTwoPDFReal_eq_posStablePDFReal_rpow`,
  `mittagLefflerTwoPDFReal_eq_powerStableConv_mul_powerKernel`, `laplace_mittagLefflerTwoPDFReal`,
  `integral_exp_neg_mul_mittagLefflerTwoMeasure`, `integrable_pow_mittagLefflerTwoMeasure`,
  `integral_pow_mittagLefflerTwoMeasure`.
- **Beta-product recursion (`Papers.arxiv_2507_06665`)**:
  `mittagLefflerTwoPDFReal_eq_betaScaleProductPDFReal`,
  `map_mul_mittagLefflerTwoMeasure_prod_betaMeasure`, `IndepFun.hasLaw_mul_mittagLefflerTwo_beta`.
- **Time-homogeneous Mittag-Leffler Markov chain (`Papers.arxiv_2507_06665`)**:
  `mlTransitionPDFReal`, `mlTransitionPDFReal_of_lt`, `mlTransitionPDFReal_of_not_lt`,
  `mlTransitionPDFReal_nonneg`, `mlTransitionPDFReal_pos`, `measurable_uncurry_mlTransitionPDFReal`,
  `mittagLefflerTwoPDFReal_mul_mlTransitionPDFReal`,
  `mlTransitionPDFReal_eq_div_mittagLefflerTwoPDFReal`, `integrableOn_mlTransitionPDFReal_Ioi`,
  `setIntegral_mlTransitionPDFReal_Ioi`,
  `setIntegral_mittagLefflerTwoPDFReal_mul_mlTransitionPDFReal`, `mlTransitionKernel`,
  `isMarkovKernel_mlTransitionKernel`, `mlTransitionKernel_apply_of_pos`,
  `mlTransitionKernel_comp_mittagLefflerTwoMeasure`.

## Source correspondence

In `Integral_Representation_2025.tex` (`arXiv:2507.06665v1`):
- Section 2.4: `\label{eq:ML1parLT}`, $S_{\alpha; 1}^{-\alpha}$, `\label{eq:ML2parMoment}`
  (`mittagLefflerOnePDFReal`,
  `mittagLefflerOneMeasure`, `laplace_mittagLefflerOnePDFReal`, `map_rpow_neg_posStableMeasure_one`,
  `mittagLefflerTwoPDFReal`, `mittagLefflerTwoMeasure`, `mittagLefflerTwoMoment`,
  `laplace_mittagLefflerTwoPDFReal`, `integral_pow_mittagLefflerTwoMeasure`).
- Section 5:
  - `\label{prop:ML_laws}`, `\label{ML1parconv_density}`:
    `mittagLefflerOnePDFReal_eq_powerStableConv`,
    `mittagLefflerOnePDFReal_eq_posStablePDFReal_rpow`,
    `mittagLefflerTwoPDFReal_eq_powerStableConv_mul_powerKernel`, `laplace_mittagLefflerTwoPDFReal`.
  - `\label{prop:ML_beta}`, `\label{eq:ML_beta_product}`:
    `mittagLefflerTwoPDFReal_eq_betaScaleProductPDFReal`,
    `map_mul_mittagLefflerTwoMeasure_prod_betaMeasure`, `IndepFun.hasLaw_mul_mittagLefflerTwo_beta`.
  - `\label{sec:MLMC}`, `\label{eq:MLMC}`: `mlTransitionPDFReal`,
    `mittagLefflerTwoPDFReal_mul_mlTransitionPDFReal`,
    `mlTransitionPDFReal_eq_div_mittagLefflerTwoPDFReal`, `setIntegral_mlTransitionPDFReal_Ioi`,
    `mlTransitionKernel`, `isMarkovKernel_mlTransitionKernel`,
    `mlTransitionKernel_comp_mittagLefflerTwoMeasure`.

## Formalization Notes

Minor domain-convention notes in the compiled source (`arXiv:2507.06665v1`):
- In Section 2.4, the continuous density formula
  $p_\alpha(t) = f_\alpha(t^{-1 / \alpha}) t^{-1 / \alpha - 1} / \alpha$ applies to
  $0 < \alpha < 1$.
- In Section 5 (`\label{prop:ML_beta}` and `\label{lem:MLMC}`), the ambient parameter conditions
  $0 < \alpha < 1$, $\theta > -\alpha$, and $t > 0$ (plus $u > t > 0$ for the transition density)
  are stated explicitly.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2507_06665

/-! ### Sections 2.4 & 5: 1- and 2-Parameter Mittag-Leffler Laws -/

/-- Real-valued density $p_\alpha(t) = (\alpha t)^{-1} f_\alpha(1 \mid t)$ of the 1-parameter
Mittag-Leffler distribution on $(0, \infty)$, extended by $0$ on $(-\infty, 0]$. -/
noncomputable def mittagLefflerOnePDFReal (α t : ℝ) : ℝ :=
  if 0 < t then (α * t)⁻¹ * posStablePDFReal α t 1 else 0
/-- `ℝ≥0∞`-valued Lebesgue density lifting `mittagLefflerOnePDFReal α`. -/
noncomputable def mittagLefflerOnePDF (α t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (mittagLefflerOnePDFReal α t)
/-- Measure $P_\alpha \equiv \mathrm{ML}(\alpha, 0)$ of the 1-parameter Mittag-Leffler law. -/
noncomputable def mittagLefflerOneMeasure (α : ℝ) : Measure ℝ :=
  volume.withDensity (mittagLefflerOnePDF α)

lemma mittagLefflerOnePDFReal_def (α t : ℝ) :
    mittagLefflerOnePDFReal α t = if 0 < t then (α * t)⁻¹ * posStablePDFReal α t 1 else 0 := rfl
lemma mittagLefflerOnePDF_def (α t : ℝ) :
    mittagLefflerOnePDF α t = ENNReal.ofReal (mittagLefflerOnePDFReal α t) := rfl
lemma mittagLefflerOneMeasure_def (α : ℝ) :
    mittagLefflerOneMeasure α = volume.withDensity (mittagLefflerOnePDF α) := rfl

@[simp, grind =] theorem mittagLefflerOnePDFReal_of_pos {α t : ℝ} (ht : 0 < t) :
    mittagLefflerOnePDFReal α t = (α * t)⁻¹ * posStablePDFReal α t 1 := by
  rw [mittagLefflerOnePDFReal_def, ite_eq_left ht]
@[simp, grind =] theorem mittagLefflerOnePDFReal_of_nonpos {α t : ℝ} (ht : t ≤ 0) :
    mittagLefflerOnePDFReal α t = 0 := by rw [mittagLefflerOnePDFReal_def, ite_eq_right ht.not_gt]
/-- Nonnegativity of `mittagLefflerOnePDFReal` for $\alpha > 0$. -/
theorem mittagLefflerOnePDFReal_nonneg {α : ℝ} (hα0 : 0 < α) (t : ℝ) :
    0 ≤ mittagLefflerOnePDFReal α t := by
  rw [mittagLefflerOnePDFReal_def]; split_ifs with ht
  · exact mul_nonneg (inv_nonneg.mpr (mul_pos hα0 ht).le) (posStablePDFReal_nonneg α t 1)
  · exact le_rfl
@[simp, grind =] theorem toReal_mittagLefflerOnePDF {α : ℝ} (hα0 : 0 < α) (t : ℝ) :
    (mittagLefflerOnePDF α t).toReal = mittagLefflerOnePDFReal α t :=
  ENNReal.toReal_ofReal (mittagLefflerOnePDFReal_nonneg hα0 t)
/-- Convolution representation (`\label{ML1parconv_density}`, $0 < \alpha < 1$, $t > 0$):
$p_\alpha(t) = \{\rho_{1 - \alpha} \star f_\alpha(\cdot \mid t)\}(1)$. -/
theorem mittagLefflerOnePDFReal_eq_powerStableConv {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    mittagLefflerOnePDFReal α t = powerStableConv (1 - α) α t 1 := by
  rw [mittagLefflerOnePDFReal_of_pos ht, powerStableConv_one_sub_eq hα0 hα1 ht 1, one_mul,
    mul_comm t α]
/-- Inverse-power stable density representation (`\label{ML1parconv_density}`, $0 < \alpha < 1$,
$t > 0$): $p_\alpha(t) = \alpha^{-1} f_\alpha(t^{-1 / \alpha} \mid 1) t^{-1 / \alpha - 1}$. -/
theorem mittagLefflerOnePDFReal_eq_posStablePDFReal_rpow {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) : mittagLefflerOnePDFReal α t =
      α⁻¹ * posStablePDFReal α 1 (t ^ (-1 / α)) * t ^ (-1 / α - 1) := by
  have ht_pow : t⁻¹ * t ^ (-1 / α) = t ^ (-1 / α - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; congr 1; ring
  rw [mittagLefflerOnePDFReal_of_pos ht, posStablePDFReal_scale hα0 hα1 ht 1, one_mul, mul_inv]
  linear_combination α⁻¹ * posStablePDFReal α 1 (t ^ (-1 / α)) * ht_pow

/-- Real-valued density $p_{\alpha, \theta}(t) = \frac{\Gamma(1 + \theta)}{\Gamma(1 + \theta /
\alpha)} t^{\theta / \alpha} p_\alpha(t)$ of Pitman's 2-parameter Mittag-Leffler distribution
$\mathrm{ML}(\alpha, \theta)$. -/
noncomputable def mittagLefflerTwoPDFReal (α θ t : ℝ) : ℝ :=
  Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α) * t ^ (θ / α) * mittagLefflerOnePDFReal α t
/-- `ℝ≥0∞`-valued Lebesgue density lifting `mittagLefflerTwoPDFReal α θ`. -/
noncomputable def mittagLefflerTwoPDF (α θ t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (mittagLefflerTwoPDFReal α θ t)
/-- Measure $P_{\alpha, \theta} \equiv \mathrm{ML}(\alpha, \theta)$ of the 2-parameter
Mittag-Leffler distribution on $\mathbb{R}$. -/
noncomputable def mittagLefflerTwoMeasure (α θ : ℝ) : Measure ℝ :=
  volume.withDensity (mittagLefflerTwoPDF α θ)
/-- Closed-form $k$-th raw moment $\mu_{\alpha, \theta; k}$ of $\mathrm{ML}(\alpha, \theta)$. -/
noncomputable def mittagLefflerTwoMoment (α θ : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (1 + θ) * Real.Gamma (1 + k + θ / α) /
    (Real.Gamma (1 + θ / α) * Real.Gamma (1 + k * α + θ))

lemma mittagLefflerTwoPDFReal_def (α θ t : ℝ) : mittagLefflerTwoPDFReal α θ t =
    Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α) * t ^ (θ / α) * mittagLefflerOnePDFReal α t := rfl
lemma mittagLefflerTwoPDF_def (α θ t : ℝ) :
    mittagLefflerTwoPDF α θ t = ENNReal.ofReal (mittagLefflerTwoPDFReal α θ t) := rfl
lemma mittagLefflerTwoMeasure_def (α θ : ℝ) :
    mittagLefflerTwoMeasure α θ = volume.withDensity (mittagLefflerTwoPDF α θ) := rfl
lemma mittagLefflerTwoMoment_def (α θ : ℝ) (k : ℕ) : mittagLefflerTwoMoment α θ k =
    Real.Gamma (1 + θ) * Real.Gamma (1 + k + θ / α) /
      (Real.Gamma (1 + θ / α) * Real.Gamma (1 + k * α + θ)) := rfl

@[simp, grind =] theorem mittagLefflerTwoPDFReal_of_nonpos (α θ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    mittagLefflerTwoPDFReal α θ t = 0 := by
  rw [mittagLefflerTwoPDFReal_def, mittagLefflerOnePDFReal_of_nonpos ht, mul_zero]
@[simp, grind =] theorem mittagLefflerTwoPDFReal_zero (α t : ℝ) :
    mittagLefflerTwoPDFReal α 0 t = mittagLefflerOnePDFReal α t := by
  simp [mittagLefflerTwoPDFReal_def]
@[simp, grind =] theorem mittagLefflerTwoPDF_zero (α t : ℝ) :
    mittagLefflerTwoPDF α 0 t = mittagLefflerOnePDF α t := by
  simp [mittagLefflerTwoPDF_def, mittagLefflerOnePDF_def]
@[simp, grind =] theorem mittagLefflerTwoMeasure_zero (α : ℝ) :
    mittagLefflerTwoMeasure α 0 = mittagLefflerOneMeasure α := by
  rw [mittagLefflerTwoMeasure_def, mittagLefflerOneMeasure_def]
  exact congrArg volume.withDensity (funext (mittagLefflerTwoPDF_zero α))
/-- Polynomially-tilted stable density formula (`\label{eq:ML2par}`, $0 < \alpha < 1$, $t > 0$). -/
theorem mittagLefflerTwoPDFReal_eq_posStablePDFReal_rpow {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (θ : ℝ) (ht : 0 < t) : mittagLefflerTwoPDFReal α θ t =
      Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α) * α⁻¹ *
        posStablePDFReal α 1 (t ^ (-1 / α)) * t ^ ((θ - 1) / α - 1) := by
  have ht_pow : t ^ (θ / α) * t ^ (-1 / α - 1) = t ^ ((θ - 1) / α - 1) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [mittagLefflerTwoPDFReal_def, mittagLefflerOnePDFReal_eq_posStablePDFReal_rpow hα0 hα1 ht]
  linear_combination Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α) * α⁻¹ *
    posStablePDFReal α 1 (t ^ (-1 / α)) * ht_pow
/-- Gamma-stable convolution representation (`\label{prop:ML_laws}`, $0 < \alpha < 1$, $t > 0$):
$p_{\alpha, \theta}(t) = \Gamma(1 + \theta) \{\rho_{1 - \alpha} \star f_\alpha(\cdot \mid t)\}(1)
\rho_{1 + \theta / \alpha}(t)$. -/
theorem mittagLefflerTwoPDFReal_eq_powerStableConv_mul_powerKernel {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (θ : ℝ) (ht : 0 < t) : mittagLefflerTwoPDFReal α θ t =
      Real.Gamma (1 + θ) * powerStableConv (1 - α) α t 1 * powerKernel (1 + θ / α) t := by
  rw [mittagLefflerTwoPDFReal_def, mittagLefflerOnePDFReal_eq_powerStableConv hα0 hα1 ht,
    powerKernel_of_pos ht, add_sub_cancel_left]; ring

private lemma mittagLefflerTwo_param_pos {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    0 < 1 + θ ∧ 0 < 1 + θ / α ∧ (1 + θ) - α * (1 + θ / α) = 1 - α := by
  have hγ : 0 < 1 + θ / α := by have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith); linarith
  exact ⟨by linarith, hγ, by field_simp [hα0.ne']; ring⟩

private lemma mittagLefflerTwoPDFReal_eq_gamma_powerDiracConv {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (θ t : ℝ) : mittagLefflerTwoPDFReal α θ t = Real.Gamma (1 + θ) *
      powerDiracConv ((1 + θ) - α * (1 + θ / α)) (fun y ↦ posStablePDFReal α t y) 1 *
      powerKernel (1 + θ / α) t := by
  have hsub : (1 + θ) - α * (1 + θ / α) = 1 - α := by field_simp [hα0.ne']; ring
  rcases le_or_gt t 0 with ht | ht
  · rw [mittagLefflerTwoPDFReal_of_nonpos α θ ht, powerKernel_of_nonpos ht, mul_zero]
  · rw [hsub, powerDiracConv_posStablePDFReal_of_pos (sub_pos.mpr hα1),
      mittagLefflerTwoPDFReal_eq_powerStableConv_mul_powerKernel hα0 hα1 θ ht]

/-- Pointwise nonnegativity of `mittagLefflerTwoPDFReal α θ` ($0 < \alpha < 1$, $\theta > -\alpha$).
-/
theorem mittagLefflerTwoPDFReal_nonneg {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (t : ℝ) : 0 ≤ mittagLefflerTwoPDFReal α θ t := by
  obtain ⟨_, hγ, hsub⟩ := mittagLefflerTwo_param_pos hα0 hα1 hθ
  rw [mittagLefflerTwoPDFReal_eq_gamma_powerDiracConv hα0 hα1 θ t]
  exact mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel_nonneg hα0 hγ
    (by linarith : 0 ≤ (1 + θ) - α * (1 + θ / α)) t
/-- Continuity of `mittagLefflerTwoPDFReal α θ` on $(0, \infty)$ ($0 < \alpha < 1$). -/
@[fun_prop] theorem continuousOn_mittagLefflerTwoPDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (θ : ℝ) : ContinuousOn (mittagLefflerTwoPDFReal α θ) (Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun t ht ↦
    mittagLefflerTwoPDFReal_eq_posStablePDFReal_rpow hα0 hα1 θ (mem_Ioi.mp ht))
  exact (continuousOn_const.mul ((continuous_posStablePDFReal α 1).comp_continuousOn
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne'))).mul
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')
/-- Continuity of `mittagLefflerOnePDFReal α` on $(0, \infty)$ ($0 < \alpha < 1$). -/
@[fun_prop] theorem continuousOn_mittagLefflerOnePDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousOn (mittagLefflerOnePDFReal α) (Ioi 0) := by
  rw [← funext (mittagLefflerTwoPDFReal_zero α)]
  exact continuousOn_mittagLefflerTwoPDFReal hα0 hα1 0
/-- Strict positivity of `mittagLefflerTwoPDFReal α θ t` on $t > 0$ ($0 < \alpha < 1$,
$\theta > -\alpha$). -/
theorem mittagLefflerTwoPDFReal_pos {α θ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (ht : 0 < t) : 0 < mittagLefflerTwoPDFReal α θ t := by
  obtain ⟨_, hγ, _⟩ := mittagLefflerTwo_param_pos hα0 hα1 hθ
  rw [mittagLefflerTwoPDFReal_eq_powerStableConv_mul_powerKernel hα0 hα1 θ ht]
  exact mul_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (powerStableConv_pos (sub_pos.mpr hα1) hα0 hα1 ht one_pos)) (powerKernel_pos hγ ht)
/-- Strict positivity of `mittagLefflerOnePDFReal α t` on $t > 0$ ($0 < \alpha < 1$). -/
theorem mittagLefflerOnePDFReal_pos {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    0 < mittagLefflerOnePDFReal α t := by
  simpa only [mittagLefflerTwoPDFReal_zero] using
    mittagLefflerTwoPDFReal_pos hα0 hα1 (neg_neg_of_pos hα0) ht
/-- Borel measurability of `mittagLefflerTwoPDFReal α θ` ($0 < \alpha < 1$). -/
@[fun_prop] theorem measurable_mittagLefflerTwoPDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (θ : ℝ) : Measurable (mittagLefflerTwoPDFReal α θ) := by
  rw [funext (mittagLefflerTwoPDFReal_eq_gamma_powerDiracConv hα0 hα1 θ)]
  have hsub : 0 ≤ (1 + θ) - α * (1 + θ / α) := by
    have : (1 + θ) - α * (1 + θ / α) = 1 - α := by field_simp [hα0.ne']; ring
    linarith
  exact measurable_mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel hα0 hα1 hsub
/-- Borel measurability of `mittagLefflerOnePDFReal α` ($0 < \alpha < 1$). -/
@[fun_prop] theorem measurable_mittagLefflerOnePDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Measurable (mittagLefflerOnePDFReal α) := by
  rw [← funext (mittagLefflerTwoPDFReal_zero α)]
  exact measurable_mittagLefflerTwoPDFReal hα0 hα1 0
/-- For $0 < \alpha < 1$ and $\theta > -\alpha$, `mittagLefflerTwoMeasure α θ` is a probability
measure. -/
theorem isProbabilityMeasure_mittagLefflerTwoMeasure {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    IsProbabilityMeasure (mittagLefflerTwoMeasure α θ) := by
  obtain ⟨_, hγ, hsub⟩ := mittagLefflerTwo_param_pos hα0 hα1 hθ
  have heq : mittagLefflerTwoMeasure α θ = volume.withDensity fun t : ℝ ↦ ENNReal.ofReal
      (Real.Gamma (1 + θ) * powerDiracConv ((1 + θ) - α * (1 + θ / α))
        (fun y ↦ posStablePDFReal α t y) 1 * powerKernel (1 + θ / α) t) := by
    rw [mittagLefflerTwoMeasure_def]; refine congrArg volume.withDensity (funext fun t ↦ ?_)
    rw [mittagLefflerTwoPDF_def, mittagLefflerTwoPDFReal_eq_gamma_powerDiracConv hα0 hα1 θ t]
  rw [heq]
  exact isProbabilityMeasure_withDensity_mul_gamma_powerDiracConv_posStablePDFReal_one hα0 hα1 hγ
    (by linarith)
/-- For $0 < \alpha < 1$, `mittagLefflerOneMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_mittagLefflerOneMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsProbabilityMeasure (mittagLefflerOneMeasure α) := by
  rw [← mittagLefflerTwoMeasure_zero]
  exact isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 (neg_neg_of_pos hα0)

private lemma integral_mittagLefflerTwoMeasure_eq_setIntegral {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (g : ℝ → ℝ) :
    ∫ t, g t ∂mittagLefflerTwoMeasure α θ =
      ∫ t in Ioi (0 : ℝ), g t * mittagLefflerTwoPDFReal α θ t := by
  have hrest : mittagLefflerTwoMeasure α θ =
      (volume.restrict (Ioi 0)).withDensity (mittagLefflerTwoPDF α θ) := by
    rw [← restrict_withDensity measurableSet_Ioi, ← mittagLefflerTwoMeasure_def]
    refine Measure.ext fun s hs ↦ ?_
    have hsub_s : s \ Ioi (0 : ℝ) ⊆ Iic 0 := fun _ hx ↦ not_lt.mp hx.2
    have h0 : mittagLefflerTwoMeasure α θ (Iic 0) = 0 := by
      rw [mittagLefflerTwoMeasure_def, withDensity_apply _ measurableSet_Iic,
        setLIntegral_congr_fun measurableSet_Iic fun t ht ↦ by
          rw [mittagLefflerTwoPDF_def, mittagLefflerTwoPDFReal_of_nonpos α θ ht,
            ENNReal.ofReal_zero], lintegral_zero]
    rw [Measure.restrict_apply hs, ← measure_inter_add_sdiff s (measurableSet_Ioi (a := (0 : ℝ))),
      measure_mono_null hsub_s h0, add_zero]
  rw [hrest, show mittagLefflerTwoPDF α θ = fun t ↦ ENNReal.ofReal (mittagLefflerTwoPDFReal α θ t)
    from rfl, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_mittagLefflerTwoPDFReal hα0 hα1 θ).aemeasurable
      (ae_of_all _ (mittagLefflerTwoPDFReal_nonneg hα0 hα1 hθ))]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

/-- Laplace transform of `mittagLefflerTwoPDFReal` (`\label{eq:ML2parLT}`,
$0 < \alpha < 1$, $\theta > -\alpha$, $x \ge 0$):
$\int_0^\infty e^{-x t} p_{\alpha, \theta}(t)\,dt = \Gamma(1 + \theta)
E^{1 + \theta / \alpha}_{\alpha, 1 + \theta}(-x)$. -/
theorem laplace_mittagLefflerTwoPDFReal {α θ x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * mittagLefflerTwoPDFReal α θ t =
      Real.Gamma (1 + θ) * Real.prabhakar α (1 + θ) (1 + θ / α) (-x) := by
  obtain ⟨_, hγ, hsub⟩ := mittagLefflerTwo_param_pos hα0 hα1 hθ
  simp_rw [mittagLefflerTwoPDFReal_eq_gamma_powerDiracConv hα0 hα1 θ]
  exact laplace_mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel
    hα0 hα1 hγ (by linarith) hx
/-- Laplace-Stieltjes transform of `mittagLefflerTwoMeasure` (`\label{eq:ML2parLT}`, $x \ge 0$). -/
theorem integral_exp_neg_mul_mittagLefflerTwoMeasure {α θ x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (hx : 0 ≤ x) :
    ∫ t, Real.exp (-(x * t)) ∂mittagLefflerTwoMeasure α θ =
      Real.Gamma (1 + θ) * Real.prabhakar α (1 + θ) (1 + θ / α) (-x) := by
  rw [integral_mittagLefflerTwoMeasure_eq_setIntegral hα0 hα1 hθ,
    laplace_mittagLefflerTwoPDFReal hα0 hα1 hθ hx]
/-- Laplace transform of `mittagLefflerOnePDFReal` (`\label{eq:ML1parLT}`, $0 < \alpha < 1$,
$x \ge 0$): $\int_0^\infty e^{-x t} p_\alpha(t)\,dt = E_\alpha(-x)$. -/
theorem laplace_mittagLefflerOnePDFReal {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * mittagLefflerOnePDFReal α t =
      Real.mittagLefflerOne α (-x) := by
  have h := laplace_mittagLefflerTwoPDFReal hα0 hα1 (neg_neg_of_pos hα0) hx
  simpa only [mittagLefflerTwoPDFReal_zero, add_zero, zero_div, Real.Gamma_one, one_mul,
    prabhakar_one_one] using h
/-- Laplace-Stieltjes transform of `mittagLefflerOneMeasure` (`\label{eq:ML1parLT}`, $x \ge 0$). -/
theorem integral_exp_neg_mul_mittagLefflerOneMeasure {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    ∫ t, Real.exp (-(x * t)) ∂mittagLefflerOneMeasure α = Real.mittagLefflerOne α (-x) := by
  have h := integral_exp_neg_mul_mittagLefflerTwoMeasure hα0 hα1 (neg_neg_of_pos hα0) hx
  simpa only [mittagLefflerTwoMeasure_zero, add_zero, zero_div, Real.Gamma_one, one_mul,
    prabhakar_one_one] using h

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

/-- Inverse-power law $S_{\alpha; 1}^{-\alpha} \sim \mathrm{ML}(\alpha)$ ($0 < \alpha < 1$):
pushing `posStableMeasure α 1` forward along $s \mapsto s^{-\alpha}$ yields
`mittagLefflerOneMeasure α`. -/
theorem map_rpow_neg_posStableMeasure_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (posStableMeasure α 1).map (fun s : ℝ ↦ s ^ (-α)) = mittagLefflerOneMeasure α := by
  let φ : ℝ → ℝ := fun s ↦ s ^ (-α)
  let ψ : ℝ → ℝ := fun t ↦ t ^ (-1 / α)
  have hφ_m : Measurable φ := measurable_id.pow_const (-α)
  have hp : -1 / α ≠ 0 := div_ne_zero (by norm_num) hα0.ne'
  ext S hS
  have hInd : Measurable ((φ ⁻¹' S).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator (hφ_m hS)
  rw [Measure.map_apply hφ_m hS, ← lintegral_indicator_one (hφ_m hS),
    posStableMeasure_eq_withDensity_restrict_Ioi hα0 hα1 one_pos,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_posStablePDF α 1) hInd,
    ← image_rpow_Ioi_eq hp,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun t ht ↦ (Real.hasDerivAt_rpow_const (p := -1 / α)
        (Or.inl (mem_Ioi.mp ht).ne')).hasDerivWithinAt) (injOn_rpow_Ioi hp),
    mittagLefflerOneMeasure_def, withDensity_apply _ hS, ← lintegral_indicator hS]
  have hcompl : ∫⁻ t in (Ioi (0 : ℝ))ᶜ, S.indicator (mittagLefflerOnePDF α) t = 0 :=
    (setLIntegral_congr_fun measurableSet_Ioi.compl (g := fun _ ↦ 0) fun t ht ↦ by
      by_cases htS : t ∈ S
      · simp [indicator_of_mem htS, mittagLefflerOnePDF_def,
          mittagLefflerOnePDFReal_of_nonpos (not_lt.mp ht)]
      · simp [indicator_of_notMem htS]).trans lintegral_zero
  rw [← lintegral_add_compl (S.indicator (mittagLefflerOnePDF α)) measurableSet_Ioi, hcompl,
    add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hφψ : φ (ψ t) = t := by
    dsimp only [φ, ψ]; rw [← Real.rpow_mul ht0.le, show -1 / α * -α = 1 by field_simp [hα0.ne'],
      Real.rpow_one]
  have hjac : |-1 / α * t ^ (-1 / α - 1)| = α⁻¹ * t ^ (-1 / α - 1) := by
    rw [show -1 / α * t ^ (-1 / α - 1) = -(α⁻¹ * t ^ (-1 / α - 1)) by ring, abs_neg,
      abs_of_pos (mul_pos (inv_pos.mpr hα0) (Real.rpow_pos_of_pos ht0 _))]
  dsimp only [Pi.mul_apply]
  by_cases htS : t ∈ S
  · have hmem : ψ t ∈ φ ⁻¹' S := by simpa only [mem_preimage, hφψ] using htS
    rw [indicator_of_mem hmem, Pi.one_apply, mul_one, indicator_of_mem htS, hjac, posStablePDF_def,
      ← ENNReal.ofReal_mul (mul_pos (inv_pos.mpr hα0) (Real.rpow_pos_of_pos ht0 _)).le,
      mittagLefflerOnePDF_def, mittagLefflerOnePDFReal_eq_posStablePDFReal_rpow hα0 hα1 ht0]
    congr 1; ring
  · have hnmem : ψ t ∉ φ ⁻¹' S := by simpa only [mem_preimage, hφψ] using htS
    rw [indicator_of_notMem hnmem, mul_zero, mul_zero, indicator_of_notMem htS]
/-- Random-variable inverse-power law: if $S \sim F_\alpha(\cdot \mid 1)$ ($0 < \alpha < 1$), then
$S^{-\alpha} \sim \mathrm{mittagLefflerOneMeasure}\;\alpha$. -/
theorem HasLaw.rpow_neg_posStable_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : Ω → ℝ} {α : ℝ}
    (hS : HasLaw S (posStableMeasure α 1) P) (hα0 : 0 < α) (hα1 : α < 1) :
    HasLaw (fun ω ↦ S ω ^ (-α)) (mittagLefflerOneMeasure α) P :=
  HasLaw.fun_comp
    ⟨(measurable_id.pow_const (-α)).aemeasurable, map_rpow_neg_posStableMeasure_one hα0 hα1⟩ hS

/-! ### All-Order Moments of `mittagLefflerTwoMeasure` -/

private lemma integrableOn_and_moment_mittagLefflerTwoPDFReal {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * mittagLefflerTwoPDFReal α θ t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ k * mittagLefflerTwoPDFReal α θ t =
        mittagLefflerTwoMoment α θ k := by
  obtain ⟨h1θ, h1θα, _⟩ := mittagLefflerTwo_param_pos hα0 hα1 hθ
  cases k with
  | zero =>
    have _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 hθ
    have h1 := (integral_mittagLefflerTwoMeasure_eq_setIntegral hα0 hα1 hθ (fun _ ↦ (1 : ℝ))).symm
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h1
    have hint0 : IntegrableOn (mittagLefflerTwoPDFReal α θ) (Ioi 0) := by
      obtain ⟨_, hγ, hsub⟩ := mittagLefflerTwo_param_pos hα0 hα1 hθ
      rw [funext (mittagLefflerTwoPDFReal_eq_gamma_powerDiracConv hα0 hα1 θ)]
      exact integrableOn_mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel
        hα0 hα1 hγ (by linarith)
    refine ⟨by simpa only [pow_zero, one_mul] using hint0, ?_⟩
    simp only [pow_zero, mittagLefflerTwoMoment_def, Nat.cast_zero, add_zero, zero_mul]
    rw [h1, mul_comm (Real.Gamma (1 + θ / α)),
      div_self (mul_ne_zero (Real.Gamma_pos_of_pos h1θ).ne' (Real.Gamma_pos_of_pos h1θα).ne')]
  | succ m =>
    let k : ℕ := m + 1
    have hk_ge : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    let γ' : ℝ := (k : ℝ) + θ / α
    have hγ' : 0 < γ' := by dsimp only [γ']; linarith
    have hβ' : 0 < α * γ' := mul_pos hα0 hγ'
    have hbase_int := integrableOn_exp_neg_mul_powerDiracConv_posStablePDFReal_mul_powerKernel
      hα0 hα1 hγ' (by simp : (0 : ℝ) ≤ α * γ' - α * γ') le_rfl one_pos
    have hbase_lap := laplace_powerDiracConv_posStablePDFReal_mul_powerKernel
      hα0 hα1 hγ' (by simp : (0 : ℝ) ≤ α * γ' - α * γ') le_rfl one_pos
    let C : ℝ := Real.Gamma (1 + θ) * Real.Gamma γ' / (α * Real.Gamma (1 + θ / α))
    have hcongr : ∀ t ∈ Ioi (0 : ℝ), t ^ k * mittagLefflerTwoPDFReal α θ t =
        C * (Real.exp (-(0 * t)) * (powerDiracConv (α * γ' - α * γ')
          (fun y ↦ posStablePDFReal α t y) 1 * powerKernel γ' t)) := fun t ht ↦ by
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hpow : t ^ k * t ^ (θ / α) * t⁻¹ = t ^ (γ' - 1) := by
        rw [← Real.rpow_natCast t k, ← Real.rpow_neg_one, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
        congr 1
      rw [mittagLefflerTwoPDFReal_def, mittagLefflerOnePDFReal_of_pos ht0, zero_mul, neg_zero,
        Real.exp_zero, one_mul, sub_self, powerDiracConv_zero_posStablePDFReal hα0 hα1 t 1,
        powerKernel_of_pos ht0, mul_inv]; dsimp only [C]
      have hGγ' : Real.Gamma γ' ≠ 0 := (Real.Gamma_pos_of_pos hγ').ne'
      have hG1θα : Real.Gamma (1 + θ / α) ≠ 0 := (Real.Gamma_pos_of_pos h1θα).ne'
      calc t ^ k * (Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α) * t ^ (θ / α) *
              (α⁻¹ * t⁻¹ * posStablePDFReal α t 1))
          = Real.Gamma (1 + θ) / (α * Real.Gamma (1 + θ / α)) *
              (t ^ k * t ^ (θ / α) * t⁻¹) * posStablePDFReal α t 1 := by field_simp [hα0.ne', hG1θα]
        _ = _ := by rw [hpow]; field_simp [hα0.ne', hG1θα, hGγ']
    refine ⟨IntegrableOn.congr_fun (hbase_int.const_mul C)
      (fun t ht ↦ (hcongr t ht).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hbase_lap,
      Real.one_rpow, one_mul, zero_mul, neg_zero, Real.prabhakar_zero, mittagLefflerTwoMoment_def,
      show 1 + (k : ℝ) + θ / α = γ' + 1 by dsimp only [γ']; ring,
      show 1 + (k : ℝ) * α + θ = α * γ' + 1 by dsimp only [γ']; field_simp [hα0.ne']; ring,
      Real.Gamma_add_one hγ'.ne', Real.Gamma_add_one hβ'.ne']; dsimp only [C]
    field_simp [hα0.ne', hγ'.ne', (Real.Gamma_pos_of_pos h1θα).ne', (Real.Gamma_pos_of_pos hβ').ne']

/-- Finite moments of all orders (`\label{eq:ML2parMoment}`, $0 < \alpha < 1$, $\theta > -\alpha$):
$t \mapsto t^k$ is integrable under `mittagLefflerTwoMeasure α θ` for every $k \in \mathbb{N}$. -/
theorem integrable_pow_mittagLefflerTwoMeasure {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k) (mittagLefflerTwoMeasure α θ) := by
  rw [mittagLefflerTwoMeasure_def,
    show mittagLefflerTwoPDF α θ = fun t ↦ ENNReal.ofReal (mittagLefflerTwoPDFReal α θ t) from rfl,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_mittagLefflerTwoPDFReal hα0 hα1 θ).aemeasurable
      (ae_of_all _ (mittagLefflerTwoPDFReal_nonneg hα0 hα1 hθ)),
    ← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Iic,
    IntegrableOn.congr_fun (integrableOn_and_moment_mittagLefflerTwoPDFReal hα0 hα1 hθ k).1
      (fun _ _ ↦ by rw [smul_eq_mul, mul_comm]) measurableSet_Ioi⟩
  dsimp only; rw [mittagLefflerTwoPDFReal_of_nonpos α θ ht, zero_smul]
/-- Closed-form $k$-th moment of `mittagLefflerTwoMeasure` (`\label{eq:ML2parMoment}`,
$0 < \alpha < 1$, $\theta > -\alpha$, $k \in \mathbb{N}$). -/
theorem integral_pow_mittagLefflerTwoMeasure {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (k : ℕ) :
    ∫ t, t ^ k ∂mittagLefflerTwoMeasure α θ = mittagLefflerTwoMoment α θ k := by
  rw [integral_mittagLefflerTwoMeasure_eq_setIntegral hα0 hα1 hθ,
    (integrableOn_and_moment_mittagLefflerTwoPDFReal hα0 hα1 hθ k).2]

/-! ### Section 5 (Proposition 3): Beta-Product Recursion `ML(α, θ) = ML(α, θ + 1) × Beta` -/

/-- Beta-scale mixture density identity (`\label{eq:ML2parconvint1}`,
$0 < \alpha < 1$, $\theta > -\alpha$, $t > 0$):
$$p_{\alpha, \theta}(t) = \int_0^1 p_{\alpha, \theta + 1}(t / u)\,
\mathrm{beta}\!\left(u \,\middle|\, \frac{\theta}{\alpha} + 1, \frac{1}{\alpha} - 1\right)\,
\frac{du}{u}.$$ -/
theorem mittagLefflerTwoPDFReal_eq_betaScaleProductPDFReal {α θ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (ht : 0 < t) :
    mittagLefflerTwoPDFReal α θ t =
      betaScaleProductPDFReal (mittagLefflerTwoPDFReal α (θ + 1)) (θ / α + 1) (1 / α - 1) t := by
  have ha : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith); linarith
  have hb : 0 < 1 / α - 1 := sub_pos.mpr (one_lt_one_div hα0 hα1)
  have h1θ : 0 < 1 + θ := by linarith
  have h1θα : 0 < 1 + θ / α := by linarith
  have hconv := powerStableConv_eq_Ioo_zero_one_integral (sub_pos.mpr hα1) hα0 hα1 ht 1
  have hnu : (1 - α) / α = 1 / α - 1 := by field_simp [hα0.ne']
  rw [mittagLefflerTwoPDFReal_eq_powerStableConv_mul_powerKernel hα0 hα1 θ ht,
    powerKernel_of_pos ht, add_sub_cancel_left, hconv, hnu, betaScaleProductPDFReal_def,
    ite_eq_left ht, mul_right_comm, mul_assoc, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun (E := ℝ) (measurableSet_Ioo (α := ℝ)) fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  have htu : 0 < t / u := div_pos ht hu0
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  rw [mittagLefflerTwoPDFReal_def, mittagLefflerOnePDFReal_of_pos htu,
    betaPDFReal_eq_gamma_ratio ha hb ⟨hu0, hu1⟩]
  have hG2 : Real.Gamma (1 + (θ + 1)) = (1 + θ) * Real.Gamma (1 + θ) := by
    rw [show 1 + (θ + 1) = (1 + θ) + 1 by ring, Real.Gamma_add_one h1θ.ne']
  have hab : (θ / α + 1) + (1 / α - 1) = (θ + 1) / α := by ring
  have hGsum : Real.Gamma (1 + (θ + 1) / α) =
      ((θ + 1) / α) * Real.Gamma ((θ / α + 1) + (1 / α - 1)) := by
    rw [hab, add_comm (1 : ℝ), Real.Gamma_add_one (div_pos (by linarith) hα0).ne']
  have hpow_t : t ^ (θ / α) * t ^ (1 / α - 1) =
      (t / u) ^ ((θ + 1) / α) * t⁻¹ * u ^ ((θ + 1) / α) := by
    rw [← Real.rpow_add ht, Real.div_rpow ht.le hu0.le,
      div_mul_eq_mul_div, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu0 _).ne',
      ← Real.rpow_neg_one t, ← Real.rpow_add ht]
    congr 1; ring
  have hpow_u : u ^ (-(1 / α - 1)) * (1 - u) ^ (1 / α - 1 - 1) * u⁻¹ =
      (1 - u) ^ (1 / α - 1 - 1) * u ^ (-1 / α) := by
    rw [mul_right_comm, ← Real.rpow_neg_one u, ← Real.rpow_add hu0,
      show -(1 / α - 1) + -1 = -1 / α by ring]; ring
  rw [hG2, hGsum]
  have h1θα_eq : 1 + θ / α = (α + θ) / α := by field_simp [hα0.ne']
  have hne1G' : Real.Gamma ((α + θ) / α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (by linarith) hα0)).ne'
  have hne2G : Real.Gamma (1 / α - 1) ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hne4G : Real.Gamma ((θ / α + 1) + (1 / α - 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hne4G' : Real.Gamma ((α + θ + (1 - α)) / α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (by linarith) hα0)).ne'
  have hθ1_eq : θ + 1 = 1 + θ := add_comm _ _
  have hθα_eq : θ / α + 1 = 1 + θ / α := add_comm _ _
  calc Real.Gamma (1 + θ) *
          (t ^ (θ / α) / Real.Gamma (1 + θ / α) *
            (t ^ (1 / α - 1) / Real.Gamma (1 / α - 1) *
              (posStablePDFReal α (t / u) 1 * u ^ (-(1 / α - 1)) *
                (1 - u) ^ (1 / α - 1 - 1) / u)))
      = Real.Gamma (1 + θ) / (Real.Gamma (1 + θ / α) * Real.Gamma (1 / α - 1)) *
          (t ^ (θ / α) * t ^ (1 / α - 1)) *
          (u ^ (-(1 / α - 1)) * (1 - u) ^ (1 / α - 1 - 1) * u⁻¹) *
          posStablePDFReal α (t / u) 1 := by
        rw [div_eq_mul_inv (posStablePDFReal α (t / u) 1 * _ * _) u]; ring
    _ = (1 + θ) * Real.Gamma (1 + θ) /
          ((θ + 1) / α * Real.Gamma ((θ / α + 1) + (1 / α - 1))) *
          (t / u) ^ ((θ + 1) / α) * ((α * (t / u))⁻¹ * posStablePDFReal α (t / u) 1) *
          (Real.Gamma ((θ / α + 1) + (1 / α - 1)) /
            (Real.Gamma (θ / α + 1) * Real.Gamma (1 / α - 1)) *
            u ^ (θ / α + 1 - 1) * (1 - u) ^ (1 / α - 1 - 1)) * u⁻¹ := by
        rw [hθ1_eq, hθα_eq, h1θα_eq, hpow_t, hpow_u,
          show (θ + 1) / α = θ / α + 1 / α by ring, Real.rpow_add hu0,
          neg_div, Real.rpow_neg hu0.le (1 / α), show (α + θ) / α - 1 = θ / α by
            field_simp [hα0.ne']; ring]
        field_simp [hα0.ne', h1θ.ne', hne1G', hne2G, hne4G, hne4G', hu0.ne', ht.ne',
          (Real.rpow_pos_of_pos hu0 (1 / α)).ne']
        rw [hθ1_eq]; ring

/-- Pushforward law of $(m, b) \mapsto m b$ under
`mittagLefflerTwoMeasure α (θ + 1)` $\times$ `betaMeasure (θ / α + 1) (1 / α - 1)`
(`\label{eq:ML_beta_product}`, $0 < \alpha < 1$, $\theta > -\alpha$). -/
theorem map_mul_mittagLefflerTwoMeasure_prod_betaMeasure {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    (((mittagLefflerTwoMeasure α (θ + 1)).prod
        (betaMeasure (θ / α + 1) (1 / α - 1))).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) =
      mittagLefflerTwoMeasure α θ := by
  have ha : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith); linarith
  have hb : 0 < 1 / α - 1 := sub_pos.mpr (one_lt_one_div hα0 hα1)
  have _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 (by linarith : -α < θ + 1)
  have hint_one : Integrable (fun _ : ℝ ↦ (1 : ℝ))
      (volume.withDensity (mittagLefflerTwoPDF α (θ + 1))) := by
    rw [← mittagLefflerTwoMeasure_def]; exact integrable_const (1 : ℝ)
  have hint_ml : Integrable (mittagLefflerTwoPDFReal α (θ + 1)) volume := by
    simpa only [smul_eq_mul, mul_one] using
      (TauCeti.Probability.integrable_withDensity_ofReal_iff
        (measurable_mittagLefflerTwoPDFReal hα0 hα1 (θ + 1)).aemeasurable
        (ae_of_all _ (mittagLefflerTwoPDFReal_nonneg hα0 hα1 (by linarith)))).mp hint_one
  have hmap := map_mul_prod_withDensity_betaMeasure
    (measurable_mittagLefflerTwoPDFReal hα0 hα1 (θ + 1))
    (mittagLefflerTwoPDFReal_nonneg hα0 hα1 (by linarith))
    (fun u hu ↦ mittagLefflerTwoPDFReal_of_nonpos α (θ + 1) hu.le)
    hint_ml ha hb
  change (((mittagLefflerTwoMeasure α (θ + 1)).prod
      (betaMeasure (θ / α + 1) (1 / α - 1))).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) =
    betaScaleProductMeasure (mittagLefflerTwoPDFReal α (θ + 1)) (θ / α + 1) (1 / α - 1) at hmap
  rw [hmap, betaScaleProductMeasure_def, mittagLefflerTwoMeasure_def]
  refine congrArg volume.withDensity (funext fun t ↦ ?_)
  rcases le_or_gt t 0 with ht | ht
  · have hzero : ∫ u in Ioo (0 : ℝ) 1,
        mittagLefflerTwoPDFReal α (θ + 1) (t / u) *
          betaPDFReal (θ / α + 1) (1 / α - 1) u / u = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      have htu : t / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hu.1.le
      rw [mittagLefflerTwoPDFReal_of_nonpos α (θ + 1) htu, zero_mul, zero_div]
    rw [betaScaleProductPDF_def, mittagLefflerTwoPDF_def,
      mittagLefflerTwoPDFReal_of_nonpos α θ ht, betaScaleProductPDFReal_def,
      hzero, ite_self, ENNReal.ofReal_zero]
  · rw [betaScaleProductPDF_def, mittagLefflerTwoPDF_def,
      mittagLefflerTwoPDFReal_eq_betaScaleProductPDFReal hα0 hα1 hθ ht]

/-- Distributional product identity:
for independent $M_{\alpha, \theta + 1} \sim \mathrm{ML}(\alpha, \theta + 1)$ and
$B \sim \mathrm{Beta}(\theta / \alpha + 1, 1 / \alpha - 1)$ with $0 < \alpha < 1$ and
$\theta > -\alpha$, the product $M_{\alpha, \theta + 1} \cdot B$ has law
$\mathrm{ML}(\alpha, \theta)$. -/
theorem IndepFun.hasLaw_mul_mittagLefflerTwo_beta
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {M B : Ω → ℝ} {α θ : ℝ}
    (hMB : IndepFun M B P)
    (hM : HasLaw M (mittagLefflerTwoMeasure α (θ + 1)) P)
    (hB : HasLaw B (betaMeasure (θ / α + 1) (1 / α - 1)) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    HasLaw (fun ω ↦ M ω * B ω) (mittagLefflerTwoMeasure α θ) P := by
  have ha : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith); linarith
  have hb : 0 < 1 / α - 1 := sub_pos.mpr (one_lt_one_div hα0 hα1)
  have _ : IsProbabilityMeasure (betaMeasure (θ / α + 1) (1 / α - 1)) :=
    isProbabilityMeasureBeta ha hb
  have _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hprod : HasLaw (fun ω ↦ (M ω, B ω))
      ((mittagLefflerTwoMeasure α (θ + 1)).prod (betaMeasure (θ / α + 1) (1 / α - 1))) P :=
    (indepFun_iff_hasLaw_prodMk_prod hM hB).mp hMB
  exact HasLaw.fun_comp
    ⟨(measurable_fst.mul measurable_snd).aemeasurable,
      map_mul_mittagLefflerTwoMeasure_prod_betaMeasure hα0 hα1 hθ⟩ hprod

/-! ### Section 5.1 (Lemma 2): Time-Homogeneous Mittag-Leffler Markov Chain -/

/-- One-step transition density
$$q_\alpha(t, u) = \frac{\alpha u}{\Gamma(1 / \alpha - 1)}\,\frac{p_\alpha(u)}{p_\alpha(t)}\,
(u - t)^{1 / \alpha - 2} \qquad (0 < t < u)$$
of the time-homogeneous Mittag-Leffler Markov chain $\{M_{\alpha, \theta + k}, k \ge 0\}$,
extended by $0$ outside $\{0 < t < u\}$. Notice that $q_\alpha(t, u)$ is
explicitly independent of both $\theta$ and $k$. -/
noncomputable def mlTransitionPDFReal (α t u : ℝ) : ℝ :=
  if 0 < t ∧ t < u then
    α * u / Real.Gamma (1 / α - 1) *
      (mittagLefflerOnePDFReal α u / mittagLefflerOnePDFReal α t) * (u - t) ^ (1 / α - 2)
  else 0

lemma mlTransitionPDFReal_def (α t u : ℝ) :
    mlTransitionPDFReal α t u = if 0 < t ∧ t < u then
      α * u / Real.Gamma (1 / α - 1) *
        (mittagLefflerOnePDFReal α u / mittagLefflerOnePDFReal α t) * (u - t) ^ (1 / α - 2)
    else 0 := rfl

@[simp, grind =] theorem mlTransitionPDFReal_of_lt {α t u : ℝ} (ht : 0 < t) (htu : t < u) :
    mlTransitionPDFReal α t u = α * u / Real.Gamma (1 / α - 1) *
      (mittagLefflerOnePDFReal α u / mittagLefflerOnePDFReal α t) * (u - t) ^ (1 / α - 2) := by
  rw [mlTransitionPDFReal_def, ite_eq_left ⟨ht, htu⟩]

@[simp, grind =] theorem mlTransitionPDFReal_of_not_lt {α t u : ℝ} (h : ¬ (0 < t ∧ t < u)) :
    mlTransitionPDFReal α t u = 0 := by
  rw [mlTransitionPDFReal_def, ite_eq_right h]

/-- Nonnegativity of `mlTransitionPDFReal` for $0 < \alpha < 1$. -/
theorem mlTransitionPDFReal_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t u : ℝ) :
    0 ≤ mlTransitionPDFReal α t u := by
  rw [mlTransitionPDFReal_def]; split_ifs with h
  · have hb : 0 < 1 / α - 1 := sub_pos.mpr (one_lt_one_div hα0 hα1)
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hα0.le (h.1.trans h.2).le)
      (Real.Gamma_pos_of_pos hb).le)
      (div_nonneg (mittagLefflerOnePDFReal_nonneg hα0 u) (mittagLefflerOnePDFReal_nonneg hα0 t)))
      (Real.rpow_nonneg (sub_nonneg.mpr h.2.le) _)
  · exact le_rfl

/-- Strict positivity of `mlTransitionPDFReal α t u` on $0 < t < u$ ($0 < \alpha < 1$). -/
theorem mlTransitionPDFReal_pos {α t u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (htu : t < u) :
    0 < mlTransitionPDFReal α t u := by
  have hb : 0 < 1 / α - 1 := sub_pos.mpr (one_lt_one_div hα0 hα1)
  rw [mlTransitionPDFReal_of_lt ht htu]
  exact mul_pos (mul_pos (div_pos (mul_pos hα0 (ht.trans htu)) (Real.Gamma_pos_of_pos hb))
    (div_pos (mittagLefflerOnePDFReal_pos hα0 hα1 (ht.trans htu))
      (mittagLefflerOnePDFReal_pos hα0 hα1 ht)))
    (Real.rpow_pos_of_pos (sub_pos.mpr htu) _)

/-- Joint Borel measurability of `Function.uncurry (mlTransitionPDFReal α)` for $0 < \alpha < 1$. -/
theorem measurable_uncurry_mlTransitionPDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Measurable (Function.uncurry (mlTransitionPDFReal α)) := by
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hbody : Measurable fun p : ℝ × ℝ ↦ α * p.2 / Real.Gamma (1 / α - 1) *
      (mittagLefflerOnePDFReal α p.2 / mittagLefflerOnePDFReal α p.1) *
      (p.2 - p.1) ^ (1 / α - 2) :=
    (((measurable_const.mul measurable_snd).div_const _).mul
      ((measurable_mittagLefflerOnePDFReal hα0 hα1).comp measurable_snd |>.div
        ((measurable_mittagLefflerOnePDFReal hα0 hα1).comp measurable_fst))).mul
      ((measurable_snd.sub measurable_fst).pow_const _)
  exact hbody.ite hset measurable_const

/-- Joint-density factorization (`\label{lem:MLMC}`, $0 < \alpha < 1$, $\theta + k > -\alpha$,
$0 < t < u$):
$$p_{\alpha, \theta + k}(t)\,q_\alpha(t, u) =
p_{\alpha, \theta + k + 1}(u)\,\frac{1}{u}\,
\mathrm{beta}\!\left(\frac{t}{u} \,\middle|\,
\frac{\theta + k}{\alpha} + 1, \frac{1}{\alpha} - 1\right).$$ -/
theorem mittagLefflerTwoPDFReal_mul_mlTransitionPDFReal {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hθk : -α < θ + k) {t u : ℝ} (ht : 0 < t) (htu : t < u) :
    mittagLefflerTwoPDFReal α (θ + k) t * mlTransitionPDFReal α t u =
      mittagLefflerTwoPDFReal α (θ + k + 1) u * u⁻¹ *
        betaPDFReal ((θ + k) / α + 1) (1 / α - 1) (t / u) := by
  have hu : 0 < u := ht.trans htu
  have ha : 0 < (θ + k) / α + 1 := by
    have : -1 < (θ + k) / α := (lt_div_iff₀ hα0).mpr (by linarith); linarith
  have hb : 0 < 1 / α - 1 := sub_pos.mpr (one_lt_one_div hα0 hα1)
  have htu0 : 0 < t / u := div_pos ht hu
  have htu1 : t / u < 1 := (div_lt_one hu).mpr htu
  rw [mittagLefflerTwoPDFReal_def, mittagLefflerTwoPDFReal_def, mlTransitionPDFReal_of_lt ht htu,
    betaPDFReal_eq_gamma_ratio ha hb ⟨htu0, htu1⟩]
  have h1θk : 0 < 1 + (θ + k) := by linarith
  have hGnum : Real.Gamma (1 + (θ + k + 1)) = (1 + (θ + k)) * Real.Gamma (1 + (θ + k)) := by
    rw [show 1 + (θ + k + 1) = (1 + (θ + k)) + 1 by ring, Real.Gamma_add_one h1θk.ne']
  have hab : ((θ + k) / α + 1) + (1 / α - 1) = (θ + k + 1) / α := by ring
  have hGden : Real.Gamma (1 + (θ + k + 1) / α) =
      ((θ + k + 1) / α) * Real.Gamma (((θ + k) / α + 1) + (1 / α - 1)) := by
    rw [add_comm (1 : ℝ), Real.Gamma_add_one (div_pos (by linarith) hα0).ne', ← hab]
  have hpow_u : u ^ ((θ + k + 1) / α) * u⁻¹ * (t / u) ^ ((θ + k) / α + 1 - 1) =
      u * t ^ ((θ + k) / α) * u ^ (1 / α - 2) := by
    rw [show (θ + k) / α + 1 - 1 = (θ + k) / α by ring, Real.div_rpow ht.le hu.le,
      ← Real.rpow_neg_one u, ← Real.rpow_add hu]
    have hexp : (θ + k + 1) / α + -1 - (θ + k) / α = 1 + (1 / α - 2) := by ring
    have hdiv : u ^ ((θ + k + 1) / α + -1) / u ^ ((θ + k) / α) =
        u ^ ((θ + k + 1) / α + -1 - (θ + k) / α) := (Real.rpow_sub hu _ _).symm
    calc u ^ ((θ + k + 1) / α + -1) * (t ^ ((θ + k) / α) / u ^ ((θ + k) / α))
        = (u ^ ((θ + k + 1) / α + -1) / u ^ ((θ + k) / α)) * t ^ ((θ + k) / α) := by ring
      _ = u ^ (1 + (1 / α - 2)) * t ^ ((θ + k) / α) := by rw [hdiv, hexp]
      _ = u * t ^ ((θ + k) / α) * u ^ (1 / α - 2) := by
          rw [Real.rpow_add hu, Real.rpow_one]; ring
  have hsub : (1 - t / u) ^ (1 / α - 1 - 1) * u ^ (1 / α - 2) = (u - t) ^ (1 / α - 2) := by
    rw [show 1 - t / u = (u - t) / u by field_simp [hu.ne'],
      show 1 / α - 1 - 1 = 1 / α - 2 by ring, Real.div_rpow (sub_nonneg.mpr htu.le) hu.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu _).ne']
  rw [hGnum, hGden]
  have hpt_ne : mittagLefflerOnePDFReal α t ≠ 0 := (mittagLefflerOnePDFReal_pos hα0 hα1 ht).ne'
  have hG1 : Real.Gamma (1 + (θ + k)) ≠ 0 := (Real.Gamma_pos_of_pos h1θk).ne'
  have hG2 : Real.Gamma (1 + (θ + k) / α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma (1 / α - 1) ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hG4 : Real.Gamma (((θ + k) / α + 1) + (1 / α - 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hG4' : Real.Gamma ((α + (θ + k) + (1 - α)) / α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (by linarith) hα0)).ne'
  have hθk_eq : θ + k + 1 = 1 + (θ + k) := by ring
  have hθα_eq : (θ + k) / α + 1 = 1 + (θ + k) / α := add_comm _ _
  calc Real.Gamma (1 + (θ + k)) / Real.Gamma (1 + (θ + k) / α) * t ^ ((θ + k) / α) *
          mittagLefflerOnePDFReal α t *
          (α * u / Real.Gamma (1 / α - 1) *
            (mittagLefflerOnePDFReal α u / mittagLefflerOnePDFReal α t) * (u - t) ^ (1 / α - 2))
      = Real.Gamma (1 + (θ + k)) / Real.Gamma (1 + (θ + k) / α) * t ^ ((θ + k) / α) *
          (α * u / Real.Gamma (1 / α - 1) *
            mittagLefflerOnePDFReal α u * (u - t) ^ (1 / α - 2)) := by
        field_simp [hpt_ne]
    _ = ((1 + (θ + k)) * Real.Gamma (1 + (θ + k)) /
          ((θ + k + 1) / α * Real.Gamma (((θ + k) / α + 1) + (1 / α - 1))) *
          u ^ ((θ + k + 1) / α) * mittagLefflerOnePDFReal α u) * u⁻¹ *
          (Real.Gamma (((θ + k) / α + 1) + (1 / α - 1)) /
            (Real.Gamma ((θ + k) / α + 1) * Real.Gamma (1 / α - 1)) *
            (t / u) ^ ((θ + k) / α + 1 - 1) * (1 - t / u) ^ (1 / α - 1 - 1)) := by
        rw [show ((1 + (θ + k)) * Real.Gamma (1 + (θ + k)) /
              ((θ + k + 1) / α * Real.Gamma (((θ + k) / α + 1) + (1 / α - 1))) *
              u ^ ((θ + k + 1) / α) * mittagLefflerOnePDFReal α u) * u⁻¹ *
              (Real.Gamma (((θ + k) / α + 1) + (1 / α - 1)) /
                (Real.Gamma ((θ + k) / α + 1) * Real.Gamma (1 / α - 1)) *
                (t / u) ^ ((θ + k) / α + 1 - 1) * (1 - t / u) ^ (1 / α - 1 - 1)) =
            (u ^ ((θ + k + 1) / α) * u⁻¹ * (t / u) ^ ((θ + k) / α + 1 - 1)) *
              (1 - t / u) ^ (1 / α - 1 - 1) * mittagLefflerOnePDFReal α u *
              ((1 + (θ + k)) * Real.Gamma (1 + (θ + k)) /
                ((θ + k + 1) / α * Real.Gamma (((θ + k) / α + 1) + (1 / α - 1)))) *
              (Real.Gamma (((θ + k) / α + 1) + (1 / α - 1)) /
                (Real.Gamma ((θ + k) / α + 1) * Real.Gamma (1 / α - 1))) by ring,
          hpow_u,
          show u * t ^ ((θ + k) / α) * u ^ (1 / α - 2) * (1 - t / u) ^ (1 / α - 1 - 1) =
            u * t ^ ((θ + k) / α) * ((1 - t / u) ^ (1 / α - 1 - 1) * u ^ (1 / α - 2)) by ring,
          hsub, hθk_eq, hθα_eq]
        field_simp [hα0.ne', h1θk.ne', hG2, hG3, hG4, hG4']

/-- Conditional density formula (`\label{eq:MLMC}`, $0 < \alpha < 1$, $\theta + k > -\alpha$,
$0 < t < u$): the ratio of the joint density of
$(M_{\alpha, \theta + k}, M_{\alpha, \theta + k + 1})$ to the marginal density
$p_{\alpha, \theta + k}(t)$ equals $q_\alpha(t, u)$, which is independent of $k$ and $\theta$. -/
theorem mlTransitionPDFReal_eq_div_mittagLefflerTwoPDFReal {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hθk : -α < θ + k) {t u : ℝ} (ht : 0 < t) (htu : t < u) :
    mittagLefflerTwoPDFReal α (θ + k + 1) u * u⁻¹ *
        betaPDFReal ((θ + k) / α + 1) (1 / α - 1) (t / u) /
      mittagLefflerTwoPDFReal α (θ + k) t = mlTransitionPDFReal α t u := by
  rw [← mittagLefflerTwoPDFReal_mul_mlTransitionPDFReal hα0 hα1 k hθk ht htu,
    mul_div_cancel_left₀ _ (mittagLefflerTwoPDFReal_pos hα0 hα1 hθk ht).ne']

/-- Half-line integrability and unit total transition mass $\int_t^\infty q_\alpha(t, u)\,du = 1$
for every $t > 0$ ($0 < \alpha < 1$). -/
theorem integrableOn_and_setIntegral_mlTransitionPDFReal_Ioi {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    IntegrableOn (mlTransitionPDFReal α t) (Ioi t) ∧
      ∫ u in Ioi t, mlTransitionPDFReal α t u = 1 := by
  have h1 := betaScaleProductPDFReal_eq_setIntegral_Ioi
    (measurable_mittagLefflerTwoPDFReal hα0 hα1 1)
    (mittagLefflerTwoPDFReal_nonneg hα0 hα1 (by linarith))
    (by norm_num : (0 : ℝ) < 1) (sub_pos.mpr (one_lt_one_div hα0 hα1)) ht
  have hp0 := mittagLefflerOnePDFReal_pos hα0 hα1 ht
  have hml0 : betaScaleProductPDFReal
      (mittagLefflerTwoPDFReal α (0 + 1)) (0 / α + 1) (1 / α - 1) t =
      mittagLefflerOnePDFReal α t := by
    rw [← mittagLefflerTwoPDFReal_eq_betaScaleProductPDFReal
        hα0 hα1 (by linarith : -α < (0 : ℝ)) ht,
      mittagLefflerTwoPDFReal_zero]
  rw [zero_add, zero_div, zero_add] at hml0
  rw [hml0] at h1
  have hjoint : ∀ u ∈ Ioi t, mlTransitionPDFReal α t u = (mittagLefflerOnePDFReal α t)⁻¹ *
      (mittagLefflerTwoPDFReal α 1 u * betaPDFReal 1 (1 / α - 1) (t / u) / u) := fun u hu ↦ by
    have hθ0' : -α < (0 : ℝ) + (0 : ℕ) := by rw [Nat.cast_zero, add_zero]; linarith
    have h := mittagLefflerTwoPDFReal_mul_mlTransitionPDFReal hα0 hα1 0 hθ0' ht (mem_Ioi.mp hu)
    simp only [Nat.cast_zero, add_zero] at h
    rw [mittagLefflerTwoPDFReal_zero] at h
    calc mlTransitionPDFReal α t u
        = (mittagLefflerOnePDFReal α t)⁻¹ *
            (mittagLefflerOnePDFReal α t * mlTransitionPDFReal α t u) := by
          rw [inv_mul_cancel_left₀ hp0.ne']
      _ = (mittagLefflerOnePDFReal α t)⁻¹ *
            (mittagLefflerTwoPDFReal α 1 u * u⁻¹ * betaPDFReal 1 (1 / α - 1) (t / u)) := by
          rw [h, zero_add, zero_div, zero_add]
      _ = _ := by
          rw [div_eq_mul_inv (mittagLefflerTwoPDFReal α 1 u * betaPDFReal 1 (1 / α - 1) (t / u)) u]
          ring
  have hint_prod : IntegrableOn (fun u : ℝ ↦
      mittagLefflerTwoPDFReal α 1 u * betaPDFReal 1 (1 / α - 1) (t / u) / u) (Ioi t) := by
    by_contra hnot
    rw [integral_undef hnot] at h1
    exact hp0.ne' h1
  refine ⟨IntegrableOn.congr_fun (hint_prod.const_mul (mittagLefflerOnePDFReal α t)⁻¹)
    (fun u hu ↦ (hjoint u hu).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hjoint, integral_const_mul, ← h1,
    inv_mul_cancel₀ hp0.ne']

/-- Forward marginal propagation along the Mittag-Leffler Markov transition density
(`\label{lem:MLMC}`, $0 < \alpha < 1$, $\theta + k > -\alpha$, $u > 0$):
$$\int_0^u p_{\alpha, \theta + k}(t)\,q_\alpha(t, u)\,dt = p_{\alpha, \theta + k + 1}(u).$$ -/
theorem setIntegral_mittagLefflerTwoPDFReal_mul_mlTransitionPDFReal {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hθk : -α < θ + k) {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioo (0 : ℝ) u,
        mittagLefflerTwoPDFReal α (θ + k) t * mlTransitionPDFReal α t u =
      mittagLefflerTwoPDFReal α (θ + k + 1) u := by
  have ha : 0 < (θ + k) / α + 1 := by
    have : -1 < (θ + k) / α := (lt_div_iff₀ hα0).mpr (by linarith); linarith
  have hb : 0 < 1 / α - 1 := sub_pos.mpr (one_lt_one_div hα0 hα1)
  have hcongr : ∀ t ∈ Ioo (0 : ℝ) u,
      mittagLefflerTwoPDFReal α (θ + k) t * mlTransitionPDFReal α t u =
        mittagLefflerTwoPDFReal α (θ + k + 1) u *
          (u⁻¹ * betaPDFReal ((θ + k) / α + 1) (1 / α - 1) (t / u)) := fun t ht ↦ by
    obtain ⟨ht0, htu⟩ := mem_Ioo.mp ht
    rw [mittagLefflerTwoPDFReal_mul_mlTransitionPDFReal hα0 hα1 k hθk ht0 htu]; ring
  have himg : (fun v : ℝ ↦ u * v) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) u := by
    ext t; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨v, ⟨hv0, hv1⟩, h⟩ ↦ h ▸ ⟨mul_pos hu hv0, mul_lt_of_lt_one_right hu hv1⟩,
      fun ⟨ht0, htu⟩ ↦ ⟨t / u, ⟨div_pos ht0 hu, (div_lt_one hu).mpr htu⟩,
        mul_div_cancel₀ t hu.ne'⟩⟩
  have hsub : ∫ t in Ioo (0 : ℝ) u,
      u⁻¹ * betaPDFReal ((θ + k) / α + 1) (1 / α - 1) (t / u) = 1 := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul (f := fun v : ℝ ↦ u * v) measurableSet_Ioo
      (fun v _ ↦ ((hasDerivAt_id v).const_mul u).hasDerivWithinAt)
      (fun v₁ _ v₂ _ h ↦ mul_left_cancel₀ hu.ne' h)]
    have _ : IsProbabilityMeasure (betaMeasure ((θ + k) / α + 1) (1 / α - 1)) :=
      isProbabilityMeasureBeta ha hb
    have huniv : betaMeasure ((θ + k) / α + 1) (1 / α - 1) univ = 1 := measure_univ
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        betaPDFReal ((θ + k) / α + 1) (1 / α - 1) :=
      ae_of_all _ fun v ↦ TauCeti.Probability.betaPDFReal_nonneg ha hb v
    have hint : IntegrableOn (betaPDFReal ((θ + k) / α + 1) (1 / α - 1)) (Ioo 0 1) :=
      ⟨(measurable_betaPDFReal _ _).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal hnn).mpr (huniv ▸ ENNReal.one_lt_top)⟩
    have h1 : ∫ v in Ioo (0 : ℝ) 1, betaPDFReal ((θ + k) / α + 1) (1 / α - 1) v = 1 :=
      (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) zero_le_one).mp
        ((ofReal_integral_eq_lintegral_ofReal hint hnn).trans (huniv.trans ENNReal.ofReal_one.symm))
    simp only [mul_one]
    calc ∫ v in Ioo (0 : ℝ) 1,
          |u| • (u⁻¹ * betaPDFReal ((θ + k) / α + 1) (1 / α - 1) (u * v / u))
        = ∫ v in Ioo (0 : ℝ) 1, betaPDFReal ((θ + k) / α + 1) (1 / α - 1) v := by
          refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
          rw [abs_of_pos hu, smul_eq_mul, mul_div_cancel_left₀ v hu.ne',
            mul_inv_cancel_left₀ hu.ne']
      _ = 1 := h1
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hsub, mul_one]

/-- Time-homogeneous Markov kernel on $\mathbb{R}$ associated with the Mittag-Leffler Markov
chain transition density $q_\alpha(t, u)$. Notice that `mlTransitionKernel α`
depends only on $\alpha$ and is independent of both $\theta$ and the step index $k$. -/
noncomputable def mlTransitionKernel (α : ℝ) : Kernel ℝ ℝ :=
  condDensityKernel (mlTransitionPDFReal α)

/-- `mlTransitionKernel α` is a Markov kernel (`IsMarkovKernel`). -/
instance isMarkovKernel_mlTransitionKernel (α : ℝ) : IsMarkovKernel (mlTransitionKernel α) :=
  instIsMarkovKernelCondDensityKernel (mlTransitionPDFReal α)

/-- For every $t > 0$ ($0 < \alpha < 1$), `mlTransitionKernel α t` has exact Lebesgue density
$u \mapsto q_\alpha(t, u)$. -/
theorem mlTransitionKernel_apply_of_pos {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    mlTransitionKernel α t =
      volume.withDensity (fun u : ℝ ↦ ENNReal.ofReal (mlTransitionPDFReal α t u)) := by
  obtain ⟨hint_Ioi, h1⟩ := integrableOn_and_setIntegral_mlTransitionPDFReal_Ioi hα0 hα1 ht
  have hint_vol : Integrable (mlTransitionPDFReal α t) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := t), integrableOn_union]
    exact ⟨integrableOn_zero.congr_fun (fun u hu ↦
      (mlTransitionPDFReal_of_not_lt fun h ↦ h.2.not_ge (mem_Iic.mp hu)).symm) measurableSet_Iic,
      hint_Ioi⟩
  have hpos_vol : 0 < ∫ u, mlTransitionPDFReal α t u := by
    rw [← integral_add_compl measurableSet_Iic hint_vol, compl_Iic,
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
        mlTransitionPDFReal_of_not_lt fun h ↦ h.2.not_ge hu, zero_add, h1]
    exact zero_lt_one
  have hcond_eq : condPDF (mlTransitionPDFReal α) t = mlTransitionPDFReal α t := by
    ext u
    rw [condPDF_of_integrable_of_integral_ne_zero hint_vol hpos_vol.ne',
      ← integral_add_compl measurableSet_Iic hint_vol, compl_Iic,
      setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦
        mlTransitionPDFReal_of_not_lt fun h ↦ h.2.not_ge hv, zero_add, h1, div_one]
  rw [mlTransitionKernel,
    condDensityKernel_apply_eq_withDensity_condPDF (measurable_uncurry_mlTransitionPDFReal hα0 hα1)
      (mlTransitionPDFReal_nonneg hα0 hα1) hint_vol hpos_vol, hcond_eq]

/-- Time-homogeneous Markov chain evolution (`\label{lem:MLMC}`, $0 < \alpha < 1$,
$\theta + k > -\alpha$): pushing `mittagLefflerTwoMeasure α (θ + k)` forward through the
$k$-independent Markov kernel `mlTransitionKernel α` yields
`mittagLefflerTwoMeasure α (θ + k + 1)`. -/
theorem mlTransitionKernel_comp_mittagLefflerTwoMeasure {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hθk : -α < θ + k) :
    mlTransitionKernel α ∘ₘ mittagLefflerTwoMeasure α (θ + k) =
      mittagLefflerTwoMeasure α (θ + k + 1) := by
  have _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 hθk
  have _ := isProbabilityMeasure_mittagLefflerTwoMeasure hα0 hα1 (by linarith : -α < θ + k + 1)
  have hm_pdf : Measurable (mittagLefflerTwoPDF α (θ + k)) :=
    (measurable_mittagLefflerTwoPDFReal hα0 hα1 (θ + k)).ennreal_ofReal
  ext S hS
  rw [Measure.bind_apply hS (mlTransitionKernel α).aemeasurable,
    mittagLefflerTwoMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ hm_pdf (Kernel.measurable_coe _ hS),
    mittagLefflerTwoMeasure_def,
    withDensity_apply _ hS, ← lintegral_indicator hS]
  have hcompl_t : ∫⁻ t in (Ioi (0 : ℝ))ᶜ,
      mittagLefflerTwoPDF α (θ + k) t * mlTransitionKernel α t S = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioi.compl fun t ht ↦ ?_).trans lintegral_zero
    rw [mittagLefflerTwoPDF_def, mittagLefflerTwoPDFReal_of_nonpos α (θ + k) (not_lt.mp ht),
      ENNReal.ofReal_zero, zero_mul]
  dsimp only [Pi.mul_apply]
  rw [← lintegral_add_compl (fun t ↦ mittagLefflerTwoPDF α (θ + k) t * mlTransitionKernel α t S)
    measurableSet_Ioi, hcompl_t, add_zero]
  have hstep1 : (∫⁻ t in Ioi (0 : ℝ),
        mittagLefflerTwoPDF α (θ + k) t * mlTransitionKernel α t S) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        S.indicator (fun u' ↦ ENNReal.ofReal
          (mittagLefflerTwoPDFReal α (θ + k) t * mlTransitionPDFReal α t u')) u := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hm_u : Measurable (S.indicator fun u' : ℝ ↦ ENNReal.ofReal (mlTransitionPDFReal α t u')) :=
      (((measurable_uncurry_mlTransitionPDFReal hα0 hα1).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal).indicator hS
    rw [mlTransitionKernel_apply_of_pos hα0 hα1 ht0, withDensity_apply _ hS,
      ← lintegral_indicator hS, ← lintegral_const_mul _ hm_u]
    have hcompl_u : ∫⁻ u in (Ioi (0 : ℝ))ᶜ,
        mittagLefflerTwoPDF α (θ + k) t *
          S.indicator (fun u' ↦ ENNReal.ofReal (mlTransitionPDFReal α t u')) u = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioi.compl fun u hu ↦ ?_).trans lintegral_zero
      by_cases huS : u ∈ S
      · rw [indicator_of_mem huS,
          mlTransitionPDFReal_of_not_lt fun h ↦ (h.1.trans h.2).not_ge (not_lt.mp hu),
          ENNReal.ofReal_zero, mul_zero]
      · rw [indicator_of_notMem huS, mul_zero]
    rw [← lintegral_add_compl (fun u ↦ mittagLefflerTwoPDF α (θ + k) t *
          S.indicator (fun u' ↦ ENNReal.ofReal (mlTransitionPDFReal α t u')) u)
        measurableSet_Ioi, hcompl_u, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    by_cases huS : u ∈ S
    · rw [indicator_of_mem huS, indicator_of_mem huS, mittagLefflerTwoPDF_def,
        ← ENNReal.ofReal_mul (mittagLefflerTwoPDFReal_nonneg hα0 hα1 hθk t)]
    · rw [indicator_of_notMem huS, indicator_of_notMem huS, mul_zero]
  have hmeas2 : Measurable fun p : ℝ × ℝ ↦
      S.indicator (fun u' ↦ ENNReal.ofReal
        (mittagLefflerTwoPDFReal α (θ + k) p.1 * mlTransitionPDFReal α p.1 p.2)) p.2 :=
    ((((measurable_mittagLefflerTwoPDFReal hα0 hα1 (θ + k)).comp measurable_fst).mul
      (measurable_uncurry_mlTransitionPDFReal hα0 hα1)).ennreal_ofReal).indicator
      (hS.preimage measurable_snd)
  rw [hstep1, lintegral_lintegral_swap
    (f := fun t u : ℝ ↦ S.indicator (fun u' ↦ ENNReal.ofReal
      (mittagLefflerTwoPDFReal α (θ + k) t * mlTransitionPDFReal α t u')) u)
    (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioi (0 : ℝ)))
    hmeas2.aemeasurable]
  have hcompl_rhs : ∫⁻ u in (Ioi (0 : ℝ))ᶜ,
      S.indicator (mittagLefflerTwoPDF α (θ + k + 1)) u = 0 := by
    refine (setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))).compl fun u hu ↦ ?_).trans
      lintegral_zero
    by_cases huS : u ∈ S
    · rw [indicator_of_mem huS, mittagLefflerTwoPDF_def,
        mittagLefflerTwoPDFReal_of_nonpos α (θ + k + 1) (not_lt.mp hu), ENNReal.ofReal_zero]
    · exact indicator_of_notMem huS _
  rw [← lintegral_add_compl (S.indicator (mittagLefflerTwoPDF α (θ + k + 1)))
    (measurableSet_Ioi (a := (0 : ℝ))), hcompl_rhs, add_zero]
  refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun u hu ↦ ?_
  have hu0 : 0 < u := mem_Ioi.mp hu
  by_cases huS : u ∈ S
  · simp_rw [indicator_of_mem huS]
    have hIoi_Ioo : (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (mittagLefflerTwoPDFReal α (θ + k) t * mlTransitionPDFReal α t u)) =
        ∫⁻ t in Ioo (0 : ℝ) u,
          ENNReal.ofReal (mittagLefflerTwoPDFReal α (θ + k) t * mlTransitionPDFReal α t u) := by
      rw [← lintegral_indicator (measurableSet_Ioi (a := (0 : ℝ))),
        ← lintegral_indicator (measurableSet_Ioo (a := (0 : ℝ)) (b := u))]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht0 : 0 < t
      · by_cases htu : t < u
        · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
            indicator_of_mem (show t ∈ Ioo (0 : ℝ) u from ⟨ht0, htu⟩)]
        · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
            indicator_of_notMem (fun (h : t ∈ Ioo (0 : ℝ) u) ↦ htu h.2),
            mlTransitionPDFReal_of_not_lt fun h ↦ htu h.2, mul_zero, ENNReal.ofReal_zero]
      · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
          indicator_of_notMem (fun (h : t ∈ Ioo (0 : ℝ) u) ↦ ht0 h.1)]
    rw [hIoi_Ioo, ← ofReal_integral_eq_lintegral_ofReal,
      setIntegral_mittagLefflerTwoPDFReal_mul_mlTransitionPDFReal hα0 hα1 k hθk hu0,
      mittagLefflerTwoPDF_def]
    · by_contra hnot
      have h0 := integral_undef hnot
      rw [setIntegral_mittagLefflerTwoPDFReal_mul_mlTransitionPDFReal hα0 hα1 k hθk hu0] at h0
      exact (mittagLefflerTwoPDFReal_pos hα0 hα1 (by linarith : -α < θ + k + 1) hu0).ne' h0
    · exact ae_of_all _ fun t ↦ mul_nonneg
        (mittagLefflerTwoPDFReal_nonneg hα0 hα1 hθk t)
        (mlTransitionPDFReal_nonneg hα0 hα1 t u)
  · simp_rw [indicator_of_notMem huS]
    exact lintegral_zero

end Papers.arxiv_2507_06665

