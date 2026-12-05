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

public import Papers.arxiv_2507_06665.GammaStableConv
public import Papers.arxiv_2507_06665.StableMixtures

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Convolution.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Generalised Positive Linnik Laws and Power-Linnik Convolutions

This module formalizes (under standard Lean axioms) the generalised positive Linnik distribution
(Section 4) and the power-or-Dirac gamma-Linnik convolution identities and two-dimensional Laplace
transform Fubini structure (Lemma 1 and Remark 2 in Section 4) from `arXiv:2507.06665v1`.

## Main declarations

- **Generalised positive Linnik distribution (`Papers.arxiv_2507_06665`)**:
  `posLinnikPDFReal`, `posLinnikPDF`, `posLinnikMeasure`,
  `posLinnikPDFReal_eq_integral_gammaMeasure`, `posLinnikPDFReal_eq_setIntegral_powerKernel`,
  `map_mul_rpow_posStableMeasure_prod_gammaMeasure`, `IndepFun.hasLaw_mul_rpow_posLinnik`,
  `laplace_posLinnikPDFReal`, `integral_exp_neg_mul_posLinnikMeasure`,
  `IndepFun.expect_exp_neg_mul_rpow_posLinnik`, `laplace_posLinnikPDFReal_one_rate`,
  `IndepFun.expect_exp_neg_mul_rpow_posLinnik_one_rate`.
- **Power-or-Dirac convolution and gamma-Linnik identities (`Papers.arxiv_2507_06665`)**:
  `powerDiracConv`, `withDensity_powerDiracConv`, `powerDiracConv_posStablePDFReal_of_pos`,
  `powerDiracConv_zero_posStablePDFReal`, `powerDiracConv_posLinnikPDFReal_one`,
  `posLinnikPDFReal_one_eq_prabhakar`, `posLinnikPDFReal_eq_prabhakar`,
  `integrableOn_exp_neg_mul_powerDiracConv_posStablePDFReal_mul_powerKernel`,
  `laplace_powerDiracConv_posStablePDFReal_mul_powerKernel`,
  `laplace_mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel`,
  `iteratedLaplace_dx_dt_powerDiracConv_posStablePDFReal`,
  `iteratedLaplace_dt_dx_powerDiracConv_posStablePDFReal`.

## Source correspondence

In `Integral_Representation_2025.tex` (`arXiv:2507.06665v1`):
- Section 4: `\label{prop:Linnik_rvproduct}`, `\label{rem:Linnik}` (`posLinnikPDFReal`,
  `posLinnikMeasure`,
  `IndepFun.hasLaw_mul_rpow_posLinnik`, `laplace_posLinnikPDFReal`,
  `laplace_posLinnikPDFReal_one_rate`), `\label{rem:gammaLinnik_conv}` (`powerDiracConv`,
  `withDensity_powerDiracConv`, `powerDiracConv_posLinnikPDFReal_one`,
  `posLinnikPDFReal_eq_prabhakar`, `laplace_powerDiracConv_posStablePDFReal_mul_powerKernel`,
  `laplace_mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel`,
  `iteratedLaplace_dx_dt_powerDiracConv_posStablePDFReal`,
  `iteratedLaplace_dt_dx_powerDiracConv_posStablePDFReal`).

## Formalization Notes

Minor typographical and domain-convention notes in the compiled source (`arXiv:2507.06665v1`):
- In `\label{prop:Linnik_rvproduct}` (item 2, line 738), $G_{\gamma, \lambda} \sim G(\gamma > 0,
  z > 0)$ writes $z > 0$ inside the Gamma parameter list in place of the rate $\lambda > 0$ of
  $G(\gamma, \lambda)$, while $z > 0$ is the scale parameter of $S_{\alpha; z}$.
- In `\label{lem:gammaLinnik_conv}`, the ambient hypotheses $0 < \alpha < 1$, $\gamma > 0$, and
  $x > 0$ (plus $\lambda > 0$ in `\label{eq:gammaLinnik_conv}`) are stated explicitly.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Convolution ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2507_06665

private lemma gammaMeasure_Iic_zero (γ lam : ℝ) : gammaMeasure γ lam (Iic 0) = 0 := by
  have h := TauCeti.Probability.ae_pos_gammaMeasure γ lam
  rwa [ae_iff, show {x : ℝ | ¬ 0 < x} = Iic 0 by ext; simp] at h

private lemma integrableOn_and_integral_of_lintegral_eq {f : ℝ → ℝ} {c : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ t, 0 ≤ f t) (hc : 0 ≤ c)
    (hl : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) = ENNReal.ofReal c) :
    IntegrableOn f (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), f t = c := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := ae_of_all _ hf_nn
  have hint : IntegrableOn f (Ioi 0) := ⟨hf_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (hl ▸ ENNReal.ofReal_lt_top)⟩
  exact ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hc).mp
    ((ofReal_integral_eq_lintegral_ofReal hint hnn).trans hl)⟩

/-! ### Section 4: Generalised Positive Linnik Distribution -/

/-- Real-valued density $\ell_\alpha(x \mid \gamma, \lambda, z) = \int_{(0, \infty)}
f_\alpha(x \mid z u)\,dG(u \mid \gamma, \lambda)$ of the generalised positive Linnik law. -/
noncomputable def posLinnikPDFReal (α γ lam z x : ℝ) : ℝ :=
  stableMixturePDFReal α z (gammaMeasure γ lam) x
/-- `ℝ≥0∞`-valued Lebesgue density lifting `posLinnikPDFReal α γ lam z`. -/
noncomputable def posLinnikPDF (α γ lam z x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (posLinnikPDFReal α γ lam z x)
/-- Measure on $\mathbb{R}$ of the generalised positive Linnik distribution. -/
noncomputable def posLinnikMeasure (α γ lam z : ℝ) : Measure ℝ :=
  stableMixtureMeasure α z (gammaMeasure γ lam)

lemma posLinnikPDFReal_def (α γ lam z x : ℝ) :
    posLinnikPDFReal α γ lam z x = stableMixturePDFReal α z (gammaMeasure γ lam) x := rfl
lemma posLinnikPDF_def (α γ lam z x : ℝ) :
    posLinnikPDF α γ lam z x = ENNReal.ofReal (posLinnikPDFReal α γ lam z x) := rfl
lemma posLinnikMeasure_def (α γ lam z : ℝ) :
    posLinnikMeasure α γ lam z = stableMixtureMeasure α z (gammaMeasure γ lam) := rfl

/-- `posLinnikMeasure` expressed directly as `volume.withDensity (posLinnikPDF α γ lam z)`. -/
theorem posLinnikMeasure_eq_withDensity (α γ lam z : ℝ) :
    posLinnikMeasure α γ lam z = volume.withDensity (posLinnikPDF α γ lam z) := by
  rw [posLinnikMeasure_def, stableMixtureMeasure_def]
  exact congrArg volume.withDensity
    (funext fun x ↦ by rw [posLinnikPDF_def, posLinnikPDFReal_def, stableMixturePDF_def])

/-- Nonnegativity of `posLinnikPDFReal` for all parameters. -/
theorem posLinnikPDFReal_nonneg (α γ lam z x : ℝ) : 0 ≤ posLinnikPDFReal α γ lam z x := by
  rw [posLinnikPDFReal_def]; exact stableMixturePDFReal_nonneg α z (gammaMeasure γ lam) x
@[simp, grind =]
theorem toReal_posLinnikPDF (α γ lam z x : ℝ) :
    (posLinnikPDF α γ lam z x).toReal = posLinnikPDFReal α γ lam z x :=
  ENNReal.toReal_ofReal (posLinnikPDFReal_nonneg α γ lam z x)

/-- For $0 < \alpha < 1$, `posLinnikPDFReal α γ lam z x` vanishes on $x \le 0$. -/
theorem posLinnikPDFReal_of_nonpos_right {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (γ lam z : ℝ) {x : ℝ} (hx : x ≤ 0) : posLinnikPDFReal α γ lam z x = 0 := by
  rw [posLinnikPDFReal_def]
  exact stableMixturePDFReal_of_nonpos_right hα0 hα1 z (gammaMeasure γ lam) hx
/-- For $0 < \alpha < 1$, `posLinnikPDF α γ lam z x` vanishes on $x \le 0$. -/
theorem posLinnikPDF_of_nonpos_right {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (γ lam z : ℝ) {x : ℝ} (hx : x ≤ 0) : posLinnikPDF α γ lam z x = 0 := by
  rw [posLinnikPDF_def, posLinnikPDFReal_of_nonpos_right hα0 hα1 γ lam z hx, ENNReal.ofReal_zero]

@[simp, grind =] theorem posLinnikPDFReal_zero_scale (α γ lam x : ℝ) :
    posLinnikPDFReal α γ lam 0 x = 0 := by
  rw [posLinnikPDFReal_def, stableMixturePDFReal_zero_scale]
@[simp, grind =] theorem posLinnikPDF_zero_scale (α γ lam x : ℝ) :
    posLinnikPDF α γ lam 0 x = 0 := by
  rw [posLinnikPDF_def, posLinnikPDFReal_zero_scale, ENNReal.ofReal_zero]
@[simp, grind =] theorem posLinnikMeasure_zero_scale (α γ lam : ℝ) :
    posLinnikMeasure α γ lam 0 = 0 := by rw [posLinnikMeasure_def, stableMixtureMeasure_zero_scale]

/-- For $0 < \alpha < 1$, `posLinnikMeasure α γ lam z` assigns zero mass to $(-\infty, 0]$. -/
theorem posLinnikMeasure_Iic_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (γ lam z : ℝ) :
    posLinnikMeasure α γ lam z (Iic 0) = 0 := by
  rw [posLinnikMeasure_def]; exact stableMixtureMeasure_Iic_zero hα0 hα1 z (gammaMeasure γ lam)
/-- Samples from `posLinnikMeasure α γ lam z` ($0 < \alpha < 1$) are a.e. strictly positive. -/
theorem ae_pos_posLinnikMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (γ lam z : ℝ) :
    ∀ᵐ x ∂posLinnikMeasure α γ lam z, 0 < x := by
  rw [posLinnikMeasure_def]; exact ae_pos_stableMixtureMeasure hα0 hα1 z (gammaMeasure γ lam)
/-- Pointwise continuity of `posLinnikPDFReal α γ lam z` at $x > 0$ ($0 < \alpha < 1$,
$\gamma, \lambda > 0$). -/
theorem continuousAt_posLinnikPDFReal {α γ lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hlam : 0 < lam) (z : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (posLinnikPDFReal α γ lam z) x := by
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  exact continuousAt_stableMixturePDFReal hα0 hα1 z (gammaMeasure γ lam) hx
/-- Continuity of `posLinnikPDFReal α γ lam z` on $(0, \infty)$ ($0 < \alpha < 1$,
$\gamma, \lambda > 0$). -/
@[fun_prop] theorem continuousOn_posLinnikPDFReal {α γ lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hlam : 0 < lam) (z : ℝ) : ContinuousOn (posLinnikPDFReal α γ lam z) (Ioi 0) := by
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  exact continuousOn_stableMixturePDFReal hα0 hα1 z (gammaMeasure γ lam)
/-- Strict positivity of `posLinnikPDFReal α γ lam z x` on $x > 0$ ($0 < \alpha < 1$,
$\gamma, \lambda, z > 0$). -/
theorem posLinnikPDFReal_pos_of_pos {α γ lam z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hlam : 0 < lam) (hz : 0 < z) (hx : 0 < x) :
    0 < posLinnikPDFReal α γ lam z x := by
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  exact stableMixturePDFReal_pos_of_pos hα0 hα1 hz (gammaMeasure_Iic_zero γ lam) hx
/-- Strict positivity characterization of `posLinnikPDFReal` ($0 < \alpha < 1$,
$\gamma, \lambda, z > 0$). -/
theorem posLinnikPDFReal_pos_iff {α γ lam z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hlam : 0 < lam) (hz : 0 < z) : 0 < posLinnikPDFReal α γ lam z x ↔ 0 < x := by
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  exact stableMixturePDFReal_pos_iff hα0 hα1 hz (gammaMeasure_Iic_zero γ lam)
/-- Borel measurability of `posLinnikPDFReal α γ lam z` for $0 < \alpha < 1$. -/
@[fun_prop] theorem measurable_posLinnikPDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (γ lam z : ℝ) : Measurable (posLinnikPDFReal α γ lam z) :=
  measurable_stableMixturePDFReal hα0 hα1 z (gammaMeasure γ lam)
/-- Borel measurability of `posLinnikPDF α γ lam z` for $0 < \alpha < 1$. -/
@[fun_prop] theorem measurable_posLinnikPDF {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (γ lam z : ℝ) : Measurable (posLinnikPDF α γ lam z) :=
  measurable_stableMixturePDF hα0 hα1 z (gammaMeasure γ lam)
/-- Global Lebesgue integrability of `posLinnikPDFReal α γ lam z` ($0 < \alpha < 1$,
$\gamma, \lambda > 0$). -/
theorem integrable_posLinnikPDFReal {α γ lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hlam : 0 < lam) (z : ℝ) : Integrable (posLinnikPDFReal α γ lam z) volume := by
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  exact integrable_stableMixturePDFReal hα0 hα1 z (gammaMeasure γ lam)
/-- For $0 < \alpha < 1$ and $\gamma, \lambda, z > 0$, `posLinnikMeasure α γ lam z` is a
probability measure. -/
theorem isProbabilityMeasure_posLinnikMeasure {α γ lam z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) (hz : 0 < z) :
    IsProbabilityMeasure (posLinnikMeasure α γ lam z) := by
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  exact isProbabilityMeasure_stableMixtureMeasure hα0 hα1 hz (gammaMeasure_Iic_zero γ lam)
/-- Integration against `posLinnikMeasure α γ lam z` ($0 < \alpha < 1$) reduces to a half-line
Lebesgue integral against `posLinnikPDFReal α γ lam z`. -/
theorem integral_posLinnikMeasure_eq_setIntegral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (γ lam z : ℝ) (g : ℝ → ℝ) : ∫ x, g x ∂posLinnikMeasure α γ lam z =
      ∫ x in Ioi (0 : ℝ), g x * posLinnikPDFReal α γ lam z x :=
  integral_stableMixtureMeasure_eq_setIntegral hα0 hα1 z (gammaMeasure γ lam) g
/-- Half-line normalization $\int_0^\infty \ell_\alpha(x \mid \gamma, \lambda, z)\,dx = 1$. -/
theorem setIntegral_posLinnikPDFReal_Ioi {α γ lam z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) (hz : 0 < z) :
    ∫ x in Ioi (0 : ℝ), posLinnikPDFReal α γ lam z x = 1 := by
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  exact setIntegral_stableMixturePDFReal_Ioi hα0 hα1 hz (gammaMeasure_Iic_zero γ lam)

/-- Gamma-measure mixture representation of `posLinnikPDFReal`. -/
theorem posLinnikPDFReal_eq_integral_gammaMeasure (α γ lam z x : ℝ) :
    posLinnikPDFReal α γ lam z x =
      ∫ u in Ioi (0 : ℝ), posStablePDFReal α (z * u) x ∂gammaMeasure γ lam := by
  rw [posLinnikPDFReal_def, stableMixturePDFReal_def]
/-- Power-kernel Lebesgue integral formula for `posLinnikPDFReal` (`\label{eq:Linnik_density}`,
$\gamma, \lambda > 0$). -/
theorem posLinnikPDFReal_eq_setIntegral_powerKernel (α : ℝ) {γ lam : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (z x : ℝ) : posLinnikPDFReal α γ lam z x =
      lam ^ γ * ∫ u in Ioi (0 : ℝ),
        posStablePDFReal α (z * u) x * powerKernel γ u * Real.exp (-(lam * u)) := by
  rw [posLinnikPDFReal_def, TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    stableMixturePDFReal_withDensity α z (measurable_gammaPDFReal γ lam)
      (gammaPDFReal_nonneg hγ hlam) x, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hu ↦ by
    rw [gammaPDFReal_eq_mul_powerKernel hu]; ring
/-- Rate-scale trade-off $\ell_\alpha(x \mid \gamma, \lambda, z) =
\ell_\alpha(x \mid \gamma, \lambda / z, 1)$ for $0 < \alpha < 1$ and $z > 0$. -/
theorem posLinnikPDFReal_eq_one_scale {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (γ lam : ℝ) {z : ℝ} (hz : 0 < z) (x : ℝ) :
    posLinnikPDFReal α γ lam z x = posLinnikPDFReal α γ (lam / z) 1 x := by
  have hrest_lhs : (gammaMeasure γ lam).restrict (Ioi 0) = gammaMeasure γ lam :=
    Measure.restrict_eq_self_of_ae_mem (TauCeti.Probability.ae_pos_gammaMeasure γ lam)
  have hrest_rhs : (gammaMeasure γ (lam / z)).restrict (Ioi 0) = gammaMeasure γ (lam / z) :=
    Measure.restrict_eq_self_of_ae_mem (TauCeti.Probability.ae_pos_gammaMeasure γ (lam / z))
  have hm : Measurable (fun u : ℝ ↦ posStablePDFReal α u x) :=
    (measurable_uncurry_posStablePDFReal hα0 hα1).comp (measurable_id.prodMk measurable_const)
  rw [posLinnikPDFReal_eq_integral_gammaMeasure, posLinnikPDFReal_eq_integral_gammaMeasure,
    hrest_lhs, hrest_rhs, ← TauCeti.Probability.gammaMeasure_map_const_mul (a := γ) (r := lam) hz]
  simp only [one_mul]
  exact (integral_map (measurable_const_mul z).aemeasurable hm.aestronglyMeasurable).symm
/-- Pushforward law of $(s, u) \mapsto s u^{1 / \alpha}$ under `posStableMeasure α z` $\times$
`gammaMeasure γ lam` ($0 < \alpha < 1$, $\gamma, \lambda, z > 0$). -/
theorem map_mul_rpow_posStableMeasure_prod_gammaMeasure {α γ lam z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) (hz : 0 < z) :
    (((posStableMeasure α z).prod (gammaMeasure γ lam)).map
      (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ (1 / α))) = posLinnikMeasure α γ lam z := by
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  rw [posLinnikMeasure_def]
  exact map_mul_rpow_posStableMeasure_prod hα0 hα1 hz (gammaMeasure_Iic_zero γ lam)
/-- Product law $S_{\alpha; z} G_{\gamma, \lambda}^{1 / \alpha} \sim \mathrm{posLinnikMeasure}\;
\alpha\;\gamma\;\lambda\;z$. -/
theorem IndepFun.hasLaw_mul_rpow_posLinnik
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S G : Ω → ℝ} {α γ lam z : ℝ}
    (hSG : IndepFun S G P)
    (hS : HasLaw S (posStableMeasure α z) P) (hG : HasLaw G (gammaMeasure γ lam) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) (hz : 0 < z) :
    HasLaw (fun ω ↦ S ω * G ω ^ (1 / α)) (posLinnikMeasure α γ lam z) P := by
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  rw [posLinnikMeasure_def]
  exact IndepFun.hasLaw_mul_rpow_posStable hSG hS hG hα0 hα1 hz (gammaMeasure_Iic_zero γ lam)
/-- Unilateral Laplace transform of `posLinnikPDFReal` (`\label{eq:Linnik_densityLT}`, $s \ge 0$):
$\int_0^\infty e^{-s x} \ell_\alpha(x \mid \gamma, \lambda, z)\,dx =
(\lambda / (\lambda + z s^\alpha))^\gamma$. -/
theorem laplace_posLinnikPDFReal {α γ lam z s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) (hz : 0 < z) (hs : 0 ≤ s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * posLinnikPDFReal α γ lam z x =
      (lam / (lam + z * s ^ α)) ^ γ := by
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  have hzs : 0 ≤ z * s ^ α := mul_nonneg hz.le (Real.rpow_nonneg hs α)
  simp_rw [posLinnikPDFReal_def]
  rw [laplace_stableMixturePDFReal hα0 hα1 hz (gammaMeasure_Iic_zero γ lam) hs,
    laplace_gammaMeasure hγ hlam hzs, Real.div_rpow hlam.le (by positivity)]
/-- Laplace-Stieltjes transform of `posLinnikMeasure` (`\label{eq:Linnik_densityLT}`, $s \ge 0$). -/
theorem integral_exp_neg_mul_posLinnikMeasure {α γ lam z s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) (hz : 0 < z) (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂posLinnikMeasure α γ lam z = (lam / (lam + z * s ^ α)) ^ γ := by
  rw [integral_posLinnikMeasure_eq_setIntegral hα0 hα1 γ lam z,
    laplace_posLinnikPDFReal hα0 hα1 hγ hlam hz hs]
/-- Expectation Laplace transform $\mathbb{E}[e^{-s S G^{1 / \alpha}}] =
(\lambda / (\lambda + z s^\alpha))^\gamma$ (`\label{eq:Linnik_densityLT}`, $s \ge 0$). -/
theorem IndepFun.expect_exp_neg_mul_rpow_posLinnik
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S G : Ω → ℝ} {α γ lam z s : ℝ}
    (hSG : IndepFun S G P)
    (hS : HasLaw S (posStableMeasure α z) P) (hG : HasLaw G (gammaMeasure γ lam) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) (hz : 0 < z) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(s * (S ω * G ω ^ (1 / α)))) ∂P = (lam / (lam + z * s ^ α)) ^ γ := by
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  have hG_int := hG.integral_comp (f := fun u : ℝ ↦ Real.exp (-(z * s ^ α * u))) (by fun_prop)
  dsimp only [Function.comp_def] at hG_int
  rw [IndepFun.expect_exp_neg_mul_rpow_posStable hSG hS hG hα0 hα1 hz
      (gammaMeasure_Iic_zero γ lam) hs,
    hG_int, laplace_gammaMeasure hγ hlam (mul_nonneg hz.le (Real.rpow_nonneg hs α)),
    Real.div_rpow hlam.le (by positivity)]
/-- Unit-rate Pakes specialisation (`\label{rem:Linnik}`, $\lambda = 1$, $s \ge 0$). -/
theorem laplace_posLinnikPDFReal_one_rate {α γ z s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hz : 0 < z) (hs : 0 ≤ s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * posLinnikPDFReal α γ 1 z x =
      (1 + z * s ^ α) ^ (-γ) := by
  have hpos : 0 < 1 + z * s ^ α :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hz.le (Real.rpow_nonneg hs α))
  rw [laplace_posLinnikPDFReal hα0 hα1 hγ one_pos hz hs, one_div,
    Real.inv_rpow hpos.le, Real.rpow_neg hpos.le]
/-- Unit-rate Pakes specialisation (`\label{rem:Linnik}`, $\lambda = 1$, $s \ge 0$):
$\mathbb{E}[e^{-s S G^{1 / \alpha}}] = (1 + z s^\alpha)^{-\gamma}$. -/
theorem IndepFun.expect_exp_neg_mul_rpow_posLinnik_one_rate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S G : Ω → ℝ} {α γ z s : ℝ}
    (hSG : IndepFun S G P)
    (hS : HasLaw S (posStableMeasure α z) P) (hG : HasLaw G (gammaMeasure γ 1) P)
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hz : 0 < z) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(s * (S ω * G ω ^ (1 / α)))) ∂P = (1 + z * s ^ α) ^ (-γ) := by
  have hpos : 0 < 1 + z * s ^ α :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hz.le (Real.rpow_nonneg hs α))
  rw [IndepFun.expect_exp_neg_mul_rpow_posLinnik hSG hS hG hα0 hα1 hγ one_pos hz hs, one_div,
    Real.inv_rpow hpos.le, Real.rpow_neg hpos.le]

/-! ### Power-or-Dirac Convolution Operator and Gamma-Linnik Identities -/

/-- Causal power-or-Dirac convolution $\{\rho_\nu \star g\}(x)$ on $(0, \infty)$ with convention
$\rho_0 = \delta_0$: equals $\int_0^x \rho_\nu(x - y) g(y)\,dy$ for $\nu > 0, x > 0$, equals
$g(x)$ for $\nu = 0, x > 0$, and vanishes on $x \le 0$ or $\nu < 0$. -/
noncomputable def powerDiracConv (ν : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < ν then (if 0 < x then ∫ y in Ioo (0 : ℝ) x, powerKernel ν (x - y) * g y else 0)
  else if ν = 0 then (if 0 < x then g x else 0)
  else 0

lemma powerDiracConv_def (ν : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    powerDiracConv ν g x =
      if 0 < ν then (if 0 < x then ∫ y in Ioo (0 : ℝ) x, powerKernel ν (x - y) * g y else 0)
      else if ν = 0 then (if 0 < x then g x else 0)
      else 0 := rfl

@[simp, grind =] theorem powerDiracConv_of_pos {ν : ℝ} (hν : 0 < ν) (g : ℝ → ℝ) (x : ℝ) :
    powerDiracConv ν g x =
      if 0 < x then ∫ y in Ioo (0 : ℝ) x, powerKernel ν (x - y) * g y else 0 := by
  rw [powerDiracConv_def, ite_eq_left hν]
@[simp, grind =] theorem powerDiracConv_zero (g : ℝ → ℝ) (x : ℝ) :
    powerDiracConv 0 g x = if 0 < x then g x else 0 := by simp [powerDiracConv_def]
@[simp, grind =] theorem powerDiracConv_of_neg {ν : ℝ} (hν : ν < 0) (g : ℝ → ℝ) (x : ℝ) :
    powerDiracConv ν g x = 0 := by
  rw [powerDiracConv_def, ite_eq_right hν.not_gt, ite_eq_right hν.ne]
@[simp, grind =] theorem powerDiracConv_of_nonpos_right (ν : ℝ) (g : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    powerDiracConv ν g x = 0 := by simp [powerDiracConv_def, hx.not_gt]

/-- For $\nu > 0$, `powerDiracConv ν (posStablePDFReal α z)` equals `powerStableConv ν α z`. -/
theorem powerDiracConv_posStablePDFReal_of_pos {ν : ℝ} (hν : 0 < ν) (α z x : ℝ) :
    powerDiracConv ν (posStablePDFReal α z) x = powerStableConv ν α z x := by
  rw [powerDiracConv_of_pos hν, powerStableConv_def]

/-- At $\nu = 0$ ($\rho_0 = \delta_0$) and $0 < \alpha < 1$, `powerDiracConv 0` fixes
`posStablePDFReal α z`. -/
theorem powerDiracConv_zero_posStablePDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z x : ℝ) :
    powerDiracConv 0 (posStablePDFReal α z) x = posStablePDFReal α z x := by
  rw [powerDiracConv_zero]; split_ifs with hx
  · rfl
  · exact (posStablePDFReal_of_nonpos_right hα0 hα1 z (not_lt.mp hx)).symm

private lemma integrableOn_powerKernel_Ioo {ν R : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) :
    IntegrableOn (powerKernel ν) (Ioo 0 R) volume := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (ν - 1)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact IntegrableOn.congr_fun
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le hR).mp h1).div_const _)
    (fun u hu ↦ (powerKernel_of_pos hu.1).symm) measurableSet_Ioo

private lemma ae_lconvolution_powerKernel_lt_top {ν : ℝ} (hν : 0 < ν) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_zero : ∀ x ≤ 0, g x = 0)
    (hg_loc : LocallyIntegrable g volume) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      ((fun y ↦ ENNReal.ofReal (powerKernel ν y)) ⋆ₗ
        (fun y ↦ ENNReal.ofReal (g y))) x < ⊤ := by
  let k₁ : ℕ → ℝ → ℝ≥0∞ := fun N ↦
    (Ioo 0 ((N : ℝ) + 1)).indicator (fun y ↦ ENNReal.ofReal (powerKernel ν y))
  let k₂ : ℕ → ℝ → ℝ≥0∞ := fun N ↦
    (Ioo 0 ((N : ℝ) + 1)).indicator (fun y ↦ ENNReal.ofReal (g y))
  have hk_ae : ∀ N : ℕ, ∀ᵐ x ∂(volume : Measure ℝ), (k₁ N ⋆ₗ k₂ N) x < ⊤ := fun N ↦ by
    let R : ℝ := (N : ℝ) + 1
    have hk₁_m : Measurable (k₁ N) :=
      (measurable_powerKernel ν).ennreal_ofReal.indicator measurableSet_Ioo
    have hk₂_m : Measurable (k₂ N) := hg_meas.ennreal_ofReal.indicator measurableSet_Ioo
    have hk₁_fin : ∫⁻ y, k₁ N y < ⊤ := (lintegral_indicator measurableSet_Ioo _).trans_lt <|
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (powerKernel_nonneg hν))).mp
        (integrableOn_powerKernel_Ioo hν (by positivity)).hasFiniteIntegral
    have hk₂_fin : ∫⁻ y, k₂ N y < ⊤ := (lintegral_indicator measurableSet_Ioo _).trans_lt <|
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg_nonneg)).mp
        ((hg_loc.integrableOn_isCompact (isCompact_Icc (a := 0) (b := R))).mono_set
          Ioo_subset_Icc_self).hasFiniteIntegral
    have hprod_m : Measurable fun p : ℝ × ℝ ↦ k₁ N p.2 * k₂ N (-p.2 + p.1) :=
      (hk₁_m.comp measurable_snd).mul (hk₂_m.comp (measurable_snd.neg.add measurable_fst))
    have htot : ∫⁻ x, (k₁ N ⋆ₗ k₂ N) x < ⊤ := by
      simp_rw [MeasureTheory.lconvolution_def]; rw [lintegral_lintegral_swap hprod_m.aemeasurable]
      have hinner : ∀ y : ℝ, ∫⁻ x, k₁ N y * k₂ N (-y + x) = k₁ N y * ∫⁻ u, k₂ N u := fun y ↦ by
        rw [lintegral_const_mul (k₁ N y) (by fun_prop : Measurable fun x ↦ k₂ N (-y + x)),
          lintegral_add_left_eq_self (k₂ N) (-y)]
      simp_rw [hinner]; rw [lintegral_mul_const _ hk₁_m]; exact ENNReal.mul_lt_top hk₁_fin hk₂_fin
    exact ae_lt_top (by fun_prop) htot.ne
  filter_upwards [ae_all_iff.mpr hk_ae] with x hx
  refine (le_or_gt x 0).elim (fun hx0 ↦ ?_) fun hx0 ↦ ?_
  · rw [MeasureTheory.lconvolution_def]
    have h0 : ∀ y : ℝ, ENNReal.ofReal (powerKernel ν y) * ENNReal.ofReal (g (-y + x)) = 0 :=
      fun y ↦ (le_or_gt y 0).elim (fun hy ↦ by simp [powerKernel_of_nonpos hy])
        (fun hy ↦ by simp [hg_zero (-y + x) (by linarith)])
    simp only [h0, lintegral_zero, ENNReal.zero_lt_top]
  · let N : ℕ := ⌊x⌋₊
    have hxR : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    refine lt_of_le_of_lt ?_ (hx N)
    rw [MeasureTheory.lconvolution_def, MeasureTheory.lconvolution_def]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ Ioo (0 : ℝ) x
    · have hyR : y ∈ Ioo (0 : ℝ) ((N : ℝ) + 1) := ⟨hy.1, hy.2.trans hxR⟩
      have hxyR : -y + x ∈ Ioo (0 : ℝ) ((N : ℝ) + 1) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      simp [k₁, k₂, indicator_of_mem hyR, indicator_of_mem hxyR]
    · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy
      exact hy.elim (fun hy0 ↦ by simp [powerKernel_of_nonpos hy0])
        (fun hxy ↦ by simp [hg_zero (-y + x) (by linarith)])

/-- Genuine measure-convolution bridge for `powerDiracConv` ($\nu \ge 0$): convolving
$\rho_\nu(x)\,dx$ (for $\nu > 0$) or $\delta_0$ (for $\nu = 0$) with $g(x)\,dx$ (for measurable
nonnegative locally integrable $g$ vanishing on $(-\infty, 0]$) yields the measure with Lebesgue
density `powerDiracConv ν g`. -/
theorem withDensity_powerDiracConv {ν : ℝ} (hν : 0 ≤ ν) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_zero : ∀ x ≤ 0, g x = 0)
    (hg_loc : LocallyIntegrable g volume) :
    (if 0 < ν then volume.withDensity (fun x ↦ ENNReal.ofReal (powerKernel ν x))
      else Measure.dirac 0).conv (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (powerDiracConv ν g x)) := by
  let G₂ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
  have _ : SigmaFinite (volume.withDensity G₂) :=
    SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
  rcases hν.eq_or_lt with rfl | hν_pos
  · simp only [lt_irrefl, ↓reduceIte, Measure.dirac_zero_conv]
    refine congrArg volume.withDensity (funext fun x ↦ ?_)
    rw [powerDiracConv_zero]; split_ifs with hx <;> [rfl; rw [hg_zero x (not_lt.mp hx)]]
  · rw [ite_eq_left hν_pos]
    let G₁ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (powerKernel ν x)
    change (volume.withDensity G₁) ∗ (volume.withDensity G₂) = _
    rw [MeasureTheory.conv_withDensity_eq_lconvolution
      (measurable_powerKernel ν).ennreal_ofReal hg_meas.ennreal_ofReal]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_lconvolution_powerKernel_lt_top hν_pos hg_meas hg_nonneg hg_zero hg_loc]
      with x hx_fin
    rw [MeasureTheory.lconvolution_def] at hx_fin ⊢
    have hsub : (∫⁻ y, G₁ y * G₂ (-y + x)) =
        ∫⁻ y, ENNReal.ofReal (powerKernel ν (x - y) * g y) := by
      rw [← lintegral_sub_left_eq_self (μ := (volume : Measure ℝ))
        (fun y : ℝ ↦ G₁ y * G₂ (-y + x)) x]
      exact lintegral_congr fun y ↦ by
        dsimp only [G₁, G₂]
        rw [← ENNReal.ofReal_mul (powerKernel_nonneg hν_pos (x - y)), show -(x - y) + x = y by ring]
    rw [hsub] at hx_fin ⊢
    by_cases hx : 0 < x
    · rw [powerDiracConv_of_pos hν_pos, ite_eq_left hx]
      have hcompl : ∫⁻ y in (Ioo 0 x)ᶜ, ENNReal.ofReal (powerKernel ν (x - y) * g y) = 0 :=
        (setLIntegral_congr_fun measurableSet_Ioo.compl (g := fun _ ↦ 0) fun y hy ↦ by
          rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hy
          exact hy.elim (fun hy0 ↦ by simp [hg_zero y hy0])
            (fun hyx ↦ by simp [powerKernel_of_nonpos (sub_nonpos.mpr hyx)])).trans lintegral_zero
      have hset : ∫⁻ y, ENNReal.ofReal (powerKernel ν (x - y) * g y) =
          ∫⁻ y in Ioo 0 x, ENNReal.ofReal (powerKernel ν (x - y) * g y) := by
        rw [← lintegral_add_compl (fun y ↦ ENNReal.ofReal (powerKernel ν (x - y) * g y))
          measurableSet_Ioo, hcompl, add_zero]
      rw [hset] at hx_fin ⊢
      have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 x)] fun y ↦ powerKernel ν (x - y) * g y :=
        ae_of_all _ fun y ↦ mul_nonneg (powerKernel_nonneg hν_pos _) (hg_nonneg y)
      have hm : Measurable fun y : ℝ ↦ powerKernel ν (x - y) * g y :=
        ((measurable_powerKernel ν).comp (measurable_const.sub measurable_id)).mul hg_meas
      exact (ofReal_integral_eq_lintegral_ofReal
        ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr hx_fin⟩ hnn).symm
    · rw [powerDiracConv_of_nonpos_right ν g (not_lt.mp hx), ENNReal.ofReal_zero]
      have h0 : ∀ y : ℝ, ENNReal.ofReal (powerKernel ν (x - y) * g y) = 0 := fun y ↦
        (le_or_gt y 0).elim (fun hy ↦ by simp [hg_zero y hy])
          (fun hy ↦ by simp [powerKernel_of_nonpos (by linarith [not_lt.mp hx] : x - y ≤ 0)])
      simp only [h0, lintegral_zero]

/-! ### Uniform Bounds, Mixture Fubini, and Lemma 1 -/

private lemma exists_mul_posStablePDFReal_one_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, s * posStablePDFReal α 1 s ≤ M := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_id.mul (continuous_posStablePDFReal α 1)).continuousOn (s := Icc (0 : ℝ) 1))
  have hmaj := summable_pollardMajorant hα0 hα1 1 one_pos
  let C₂ : ℝ := (Real.pi)⁻¹ * ∑' k : ℕ,
    |(1 : ℝ)| ^ k / (k.factorial : ℝ) * (Real.Gamma (α * k + 1) / (1 : ℝ) ^ (α * k + 1))
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (tsum_nonneg fun k ↦ by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < α * k + 1); positivity)
  refine ⟨max (max 0 C₁) C₂, le_max_of_le_right hC₂_nn, fun s ↦ ?_⟩
  rcases le_or_gt s 0 with hs0 | hs_pos
  · rw [posStablePDFReal_of_nonpos_right hα0 hα1 1 hs0, mul_zero]
    exact le_max_of_le_left (le_max_left 0 C₁)
  rcases le_or_gt s 1 with hs1 | hs1
  · exact ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hC₁ s ⟨hs_pos.le, hs1⟩)).trans
      (le_max_of_le_left (le_max_right 0 C₁))
  · refine (?_ : s * posStablePDFReal α 1 s ≤ C₂).trans (le_max_right _ _)
    rw [posStablePDFReal_eq_pollardSeries hα0 hα1 one_pos hs_pos, ← tsum_mul_left]
    change (∑' k : ℕ, s * pollardSeriesTerm α 1 s k) ≤ (Real.pi)⁻¹ * ∑' k : ℕ, _
    rw [← tsum_mul_left]
    refine ((summable_pollardSeriesTerm hα0 hα1 1 hs_pos).mul_left s).tsum_le_tsum (fun k ↦ ?_)
      (hmaj.mul_left (Real.pi)⁻¹)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_pos hs_pos, pollardSeriesTerm_def, abs_mul, abs_neg, abs_inv,
      abs_of_pos Real.pi_pos, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast, abs_div,
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
      abs_of_pos (Real.rpow_pos_of_pos hs_pos _), Real.rpow_add hs_pos, Real.rpow_one]
    have hs_ge : (1 : ℝ) ≤ s ^ (α * (k : ℝ)) := Real.one_le_rpow hs1.le (by positivity)
    have hsin : |Real.sin (Real.pi * α * k)| ≤ 1 := Real.abs_sin_le_one _
    calc s * ((Real.pi)⁻¹ * (|(1 : ℝ)| ^ k / (k.factorial : ℝ) * |Real.sin (Real.pi * α * k)| *
            (Real.Gamma (α * k + 1) / (s ^ (α * k) * s))))
        = (Real.pi)⁻¹ * (|(1 : ℝ)| ^ k / (k.factorial : ℝ) * |Real.sin (Real.pi * α * k)| *
            (Real.Gamma (α * k + 1) / s ^ (α * k))) := by field_simp [hs_pos.ne']
      _ ≤ (Real.pi)⁻¹ * (|(1 : ℝ)| ^ k / (k.factorial : ℝ) * 1 *
            (Real.Gamma (α * k + 1) / 1)) := by gcongr
      _ = _ := by rw [Real.one_rpow, mul_one]

private lemma exists_posStablePDFReal_le_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : ℝ) {y : ℝ}, 0 < y → posStablePDFReal α w y ≤ M / y := by
  obtain ⟨M, hM0, hM⟩ := exists_mul_posStablePDFReal_one_le hα0 hα1
  refine ⟨M, hM0, fun w {y} hy ↦ (le_or_gt w 0).elim
    (fun hw ↦ by rw [posStablePDFReal_of_nonpos_left α hw y]; exact div_nonneg hM0 hy.le)
    fun hw ↦ ?_⟩
  rw [le_div_iff₀' hy, posStablePDFReal_scale hα0 hα1 hw y,
    show y * (posStablePDFReal α 1 (y * w ^ (-1 / α)) * w ^ (-1 / α)) =
      (y * w ^ (-1 / α)) * posStablePDFReal α 1 (y * w ^ (-1 / α)) by ring]
  exact hM (y * w ^ (-1 / α))

private lemma exists_powerStableConv_le_const {ν α x₀ x₁ : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hx₀ : 0 < x₀) (hx₀₁ : x₀ ≤ x₁) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, ∀ x ∈ Icc x₀ x₁, powerStableConv ν α u x ≤ B := by
  obtain ⟨M, hM0, hM⟩ := exists_posStablePDFReal_le_div hα0 hα1
  have hx₀2 : 0 < x₀ / 2 := half_pos hx₀
  have hGν : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have hGν1 : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  let K₁ : ℝ := max ((x₀ / 2) ^ (ν - 1)) (x₁ ^ (ν - 1)) / Real.Gamma ν
  let K₂ : ℝ := (M / (x₀ / 2)) * x₁ ^ ν / Real.Gamma (ν + 1)
  have hK₁_nn : 0 ≤ K₁ := div_nonneg (le_max_of_le_left (Real.rpow_nonneg hx₀2.le _)) hGν.le
  have hK₂_nn : 0 ≤ K₂ := by have : 0 ≤ x₁ := (hx₀.trans_le hx₀₁).le; dsimp only [K₂]; positivity
  refine ⟨K₁ + K₂, add_nonneg hK₁_nn hK₂_nn, fun u x hx ↦ ?_⟩
  rcases le_or_gt u 0 with hu | hu
  · rw [powerStableConv_of_nonpos_scale ν α hu x]; exact add_nonneg hK₁_nn hK₂_nn
  · have hx_pos : 0 < x := hx₀.trans_le hx.1
    have hunion : Ioc (0 : ℝ) (x / 2) ∪ Ioo (x / 2) x = Ioo 0 x := by
      ext y; simp only [mem_union, mem_Ioc, mem_Ioo]
      exact ⟨fun h ↦ h.elim (fun hy ↦ ⟨hy.1, hy.2.trans_lt (half_lt_self hx_pos)⟩)
        (fun hy ↦ ⟨(half_pos hx_pos).trans hy.1, hy.2⟩),
        fun hy ↦ (le_or_gt y (x / 2)).imp (fun h ↦ ⟨hy.1, h⟩) (fun h ↦ ⟨h, hy.2⟩)⟩
    have hint := integrableOn_powerKernel_mul_posStablePDFReal hν α u x
    rw [powerStableConv_of_pos hx_pos, ← hunion,
      setIntegral_union ((Ioc_disjoint_Ioi le_rfl).mono_right Ioo_subset_Ioi_self)
        measurableSet_Ioo (hint.mono_set (hunion ▸ subset_union_left))
        (hint.mono_set (hunion ▸ subset_union_right))]
    refine add_le_add ?_ ?_
    · have hker_le : ∀ y ∈ Ioc (0 : ℝ) (x / 2), powerKernel ν (x - y) ≤ K₁ := fun y hy ↦ by
        have hxy_lo : x₀ / 2 ≤ x - y := by linarith [hx.1, hy.2]
        have hxy_hi : x - y ≤ x₁ := by linarith [hx.2, hy.1]
        rw [powerKernel_of_pos (hx₀2.trans_le hxy_lo)]
        refine div_le_div_of_nonneg_right ?_ hGν.le
        exact (le_or_gt 0 (ν - 1)).elim
          (fun hν1 ↦ (Real.rpow_le_rpow (hx₀2.trans_le hxy_lo).le hxy_hi hν1).trans
            (le_max_right _ _))
          (fun hν1 ↦ (Real.rpow_le_rpow_of_nonpos hx₀2 hxy_lo hν1.le).trans (le_max_left _ _))
      calc (∫ y in Ioc (0 : ℝ) (x / 2), powerKernel ν (x - y) * posStablePDFReal α u y)
          ≤ ∫ y in Ioc (0 : ℝ) (x / 2), K₁ * posStablePDFReal α u y :=
            setIntegral_mono_on (hint.mono_set (hunion ▸ subset_union_left))
              (IntegrableOn.mono_set ((integrableOn_posStablePDFReal α u).const_mul K₁)
                fun _ h ↦ h.1)
              measurableSet_Ioc
              fun y hy ↦ mul_le_mul_of_nonneg_right (hker_le y hy) (posStablePDFReal_nonneg _ _ _)
        _ ≤ ∫ y in Ioi (0 : ℝ), K₁ * posStablePDFReal α u y :=
            setIntegral_mono_set ((integrableOn_posStablePDFReal α u).const_mul K₁)
              (ae_of_all _ fun _ ↦ mul_nonneg hK₁_nn (posStablePDFReal_nonneg _ _ _))
              (Eventually.of_forall fun _ hy ↦ hy.1)
        _ = K₁ := by rw [integral_const_mul, setIntegral_posStablePDFReal_Ioi hα0 hα1 hu, mul_one]
    · have hrl_eq : (∫ y in Ioo (x / 2) x, powerKernel ν (x - y) * posStablePDFReal α u y) =
          MeasureTheory.riemannLiouvilleIntegral ν (x / 2) (posStablePDFReal α u) x := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def]
        exact setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
          rw [powerKernel_of_pos (sub_pos.mpr hy.2), smul_eq_mul]
      rw [hrl_eq]; refine (le_abs_self _).trans (Real.norm_eq_abs _ ▸
        (MeasureTheory.norm_riemannLiouvilleIntegral_le hν (half_lt_self hx_pos).le
          (M := M / (x₀ / 2)) fun y hy ↦ ?_).trans ?_)
      · rw [Real.norm_of_nonneg (posStablePDFReal_nonneg α u y)]
        have hy_lo : x₀ / 2 < y := by linarith [hx.1, hy.1]
        exact (hM u (hx₀2.trans hy_lo)).trans (div_le_div_of_nonneg_left hM0 hx₀2 hy_lo.le)
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith [hx.2]) hν.le)
            (div_nonneg hM0 hx₀2.le)) hGν1.le

private lemma integrableOn_powerStableConv_measure {ν α : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (F : Measure ℝ) [IsFiniteMeasure F] (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ powerStableConv ν α u x) (Ioi 0) F := by
  have hm : Measurable fun u : ℝ ↦ powerStableConv ν α u x :=
    (measurable_uncurry_powerStableConv ν hα0 hα1).comp (measurable_id.prodMk measurable_const)
  refine (le_or_gt x 0).elim
    (fun hx ↦ integrableOn_zero.congr_fun (fun _ _ ↦ (powerStableConv_of_nonpos hx).symm)
      measurableSet_Ioi) fun hx ↦ ?_
  obtain ⟨B, _, hB⟩ := exists_powerStableConv_le_const hν hα0 hα1 hx le_rfl
  refine (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (powerStableConv_nonneg hν α u x)]; exact hB u x ⟨le_rfl, le_rfl⟩

private lemma powerDiracConv_stableMixturePDFReal_eq {ν α : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (F : Measure ℝ) [IsFiniteMeasure F] (x : ℝ) :
    powerDiracConv ν (stableMixturePDFReal α 1 F) x =
      ∫ u in Ioi (0 : ℝ), powerStableConv ν α u x ∂F := by
  refine (le_or_gt x 0).elim (fun hx ↦ by
    rw [powerDiracConv_of_nonpos_right ν _ hx]
    exact (setIntegral_eq_zero_of_forall_eq_zero fun _ _ ↦ powerStableConv_of_nonpos hx).symm)
    fun hx ↦ ?_
  rw [powerDiracConv_of_pos hν, ite_eq_left hx]
  have hpt : ∀ y : ℝ, ENNReal.ofReal (powerKernel ν (x - y) * stableMixturePDFReal α 1 F y) =
      ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (powerKernel ν (x - y) * posStablePDFReal α u y) ∂F := fun y ↦ by
    have hint_y : IntegrableOn (fun u : ℝ ↦ posStablePDFReal α u y) (Ioi 0) F := by
      simpa only [one_mul] using integrableOn_posStablePDFReal_Ioi_measure hα0 hα1 1 F y
    simp_rw [stableMixturePDFReal_def, one_mul]; rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hint_y.const_mul _)
      (ae_of_all _ fun _ ↦ mul_nonneg (powerKernel_nonneg hν _) (posStablePDFReal_nonneg _ _ _))
  have hmeas2 : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (powerKernel ν (x - p.1) * posStablePDFReal α p.2 p.1) :=
    (((measurable_powerKernel ν).comp (measurable_const.sub measurable_fst)).mul
      ((measurable_uncurry_posStablePDFReal hα0 hα1).comp
        (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
  have hm : Measurable fun y : ℝ ↦ powerKernel ν (x - y) * stableMixturePDFReal α 1 F y :=
    ((measurable_powerKernel ν).comp (measurable_const.sub measurable_id)).mul
      (measurable_stableMixturePDFReal hα0 hα1 1 F)
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y ↦ mul_nonneg (powerKernel_nonneg hν _)
        (stableMixturePDFReal_nonneg α 1 F y)) hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun u ↦ powerStableConv_nonneg hν α u x)
      (integrableOn_powerStableConv_measure hν hα0 hα1 F x).aestronglyMeasurable]
  congr 1; simp_rw [hpt]; rw [lintegral_lintegral_swap hmeas2.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [powerStableConv_of_pos hx, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_powerKernel_mul_posStablePDFReal hν α u x)
    (ae_of_all _ fun _ ↦ mul_nonneg (powerKernel_nonneg hν _) (posStablePDFReal_nonneg _ _ _))]

private lemma continuousOn_powerDiracConv_stableMixture {ν α : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (F : Measure ℝ) [IsFiniteMeasure F] :
    ContinuousOn (powerDiracConv ν (stableMixturePDFReal α 1 F)) (Ioi 0) := by
  rw [funext (powerDiracConv_stableMixturePDFReal_eq hν hα0 hα1 F)]; intro x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  obtain ⟨B, _, hB⟩ := exists_powerStableConv_le_const hν hα0 hα1 (half_pos hx0)
    (by linarith : x / 2 ≤ x + 1)
  refine (continuousAt_of_dominated (F := fun s u ↦ powerStableConv ν α u s) (bound := fun _ ↦ B)
    (Eventually.of_forall fun _ ↦ ((measurable_uncurry_powerStableConv ν hα0 hα1).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_ (integrable_const B)
    (ae_of_all _ fun u ↦ (continuous_powerStableConv hν α u).continuousAt)).continuousWithinAt
  filter_upwards [Ioo_mem_nhds (half_lt_self hx0) (lt_add_one x)] with s hs
  exact ae_of_all _ fun u ↦ (Real.norm_of_nonneg (powerStableConv_nonneg hν α u s)).trans_le
    (hB u s ⟨hs.1.le, hs.2.le⟩)

private lemma integrableOn_and_laplace_powerDiracConv_posLinnik {α β γ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hν : 0 ≤ β - α * γ) (hlam : 0 < lam) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) *
        powerDiracConv (β - α * γ) (posLinnikPDFReal α γ lam 1) x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) *
          powerDiracConv (β - α * γ) (posLinnikPDFReal α γ lam 1) x =
        lam ^ γ * s ^ (α * γ - β) / (lam + s ^ α) ^ γ := by
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  rcases hν.eq_or_lt with hν0 | hν_pos
  · have hcongr : ∀ x ∈ Ioi (0 : ℝ),
        Real.exp (-(s * x)) * powerDiracConv (β - α * γ) (posLinnikPDFReal α γ lam 1) x =
          Real.exp (-(s * x)) * posLinnikPDFReal α γ lam 1 x := fun x hx ↦ by
      rw [← hν0, powerDiracConv_zero, ite_eq_left (mem_Ioi.mp hx)]
    have hint : IntegrableOn (fun x ↦ Real.exp (-(s * x)) * posLinnikPDFReal α γ lam 1 x) (Ioi 0) :=
      (integrable_posLinnikPDFReal hα0 hα1 hγ hlam 1).integrableOn.mono'
        ((Measurable.exp (measurable_const.mul measurable_id).neg).mul
          (measurable_posLinnikPDFReal hα0 hα1 γ lam 1)).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
              (posLinnikPDFReal_nonneg _ _ _ _ _))]
            exact mul_le_of_le_one_left (posLinnikPDFReal_nonneg _ _ _ _ _)
              (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hx])))
    refine ⟨hint.congr_fun (fun x hx ↦ (hcongr x hx).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      laplace_posLinnikPDFReal hα0 hα1 hγ hlam one_pos hs.le, one_mul,
      Real.div_rpow hlam.le (by positivity), show α * γ - β = 0 by linarith, Real.rpow_zero,
      mul_one]
  · let ν := β - α * γ
    have hfun : posLinnikPDFReal α γ lam 1 = stableMixturePDFReal α 1 (gammaMeasure γ lam) :=
      funext (posLinnikPDFReal_def α γ lam 1)
    have hm_f : Measurable (powerDiracConv ν (posLinnikPDFReal α γ lam 1)) := by
      rw [hfun, funext (powerDiracConv_stableMixturePDFReal_eq hν_pos hα0 hα1 (gammaMeasure γ lam))]
      exact ((measurable_uncurry_powerStableConv ν hα0 hα1).stronglyMeasurable
        |>.integral_prod_left).measurable
    have hnn_f : ∀ x, 0 ≤ powerDiracConv ν (posLinnikPDFReal α γ lam 1) x := fun x ↦ by
      rw [hfun, powerDiracConv_stableMixturePDFReal_eq hν_pos hα0 hα1 (gammaMeasure γ lam)]
      exact integral_nonneg fun u ↦ powerStableConv_nonneg hν_pos α u x
    refine integrableOn_and_integral_of_lintegral_eq
      ((Measurable.exp (measurable_const.mul measurable_id).neg).mul hm_f)
      (fun x ↦ mul_nonneg (Real.exp_pos _).le (hnn_f x)) (by positivity) ?_
    have hpt : ∀ x : ℝ, ENNReal.ofReal
        (Real.exp (-(s * x)) * powerDiracConv ν (posLinnikPDFReal α γ lam 1) x) =
        ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(s * x)) * powerStableConv ν α u x) ∂gammaMeasure γ lam :=
      fun x ↦ by
        rw [hfun, powerDiracConv_stableMixturePDFReal_eq hν_pos hα0 hα1 (gammaMeasure γ lam),
          ← integral_const_mul]
        exact ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_powerStableConv_measure hν_pos hα0 hα1 (gammaMeasure γ lam) x).const_mul _)
          (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (powerStableConv_nonneg hν_pos _ _ _))
    dsimp only [ν] at hpt; simp_rw [hpt]
    have hmeas2 : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (Real.exp (-(s * p.1)) * powerStableConv ν α p.2 p.1) :=
      ((Measurable.exp (measurable_const.mul measurable_fst).neg).mul
        ((measurable_uncurry_powerStableConv ν hα0 hα1).comp
          (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
    rw [lintegral_lintegral_swap hmeas2.aemeasurable]
    have hinner : ∀ u ∈ Ioi (0 : ℝ),
        (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) * powerStableConv ν α u x)) =
        ENNReal.ofReal (s ^ (-ν) * Real.exp (-(s ^ α * u))) := fun u hu ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_neg_mul_powerStableConv hν_pos hα0 hα1 hu hs)
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (powerStableConv_nonneg hν_pos _ _ _)),
        laplace_powerStableConv hν_pos hα0 hα1 hu hs, show -(u * s ^ α) = -(s ^ α * u) by ring]
    have hrest : (gammaMeasure γ lam).restrict (Ioi 0) = gammaMeasure γ lam :=
      Measure.restrict_eq_self_of_ae_mem (TauCeti.Probability.ae_pos_gammaMeasure γ lam)
    have hint_u : Integrable (fun u : ℝ ↦ s ^ (-ν) * Real.exp (-(s ^ α * u)))
        (gammaMeasure γ lam) := by
      rw [← hrest]; refine (integrable_const (s ^ (-ν))).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hs.le _)
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hu, Real.rpow_pos_of_pos hs α]))
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner, hrest,
      ← ofReal_integral_eq_lintegral_ofReal hint_u
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le),
      integral_const_mul, laplace_gammaMeasure hγ hlam (Real.rpow_nonneg hs.le α),
      show -ν = α * γ - β by dsimp only [ν]; ring]
    congr 1; ring

/-- Gamma-Linnik convolution identity. -/
theorem powerDiracConv_posLinnikPDFReal_one {α β γ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hν : 0 ≤ β - α * γ) (hlam : 0 < lam) (hx : 0 < x) :
    powerDiracConv (β - α * γ) (posLinnikPDFReal α γ lam 1) x =
      lam ^ γ * x ^ (β - 1) * Real.prabhakar α β γ (-(lam * x ^ α)) := by
  have hβ : 0 < β := by nlinarith [mul_pos hα0 hγ]
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  let s₀ : ℝ := (lam + 1) ^ (1 / α)
  have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos (by linarith) _
  have hs₀_conv : ∀ {s : ℝ}, s₀ ≤ s → lam < s ^ α := fun {s} hs ↦ by
    have h1 : lam + 1 = s₀ ^ α := by
      dsimp only [s₀]; rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hα0.ne', Real.rpow_one]
    linarith [h1, Real.rpow_le_rpow hs₀_pos.le hs hα0.le]
  let g : ℝ → ℝ := fun t ↦ lam ^ γ * (t ^ (β - 1) * Real.prabhakar α β γ (-(lam * t ^ α)))
  have hf_cont :
      ContinuousOn (powerDiracConv (β - α * γ) (posLinnikPDFReal α γ lam 1)) (Ioi 0) := by
    rcases hν.eq_or_lt with hν0 | hν_pos
    · refine (continuousOn_posLinnikPDFReal hα0 hα1 hγ hlam 1).congr fun t ht ↦ ?_
      rw [← hν0, powerDiracConv_zero, ite_eq_left (mem_Ioi.mp ht)]
    · rw [show posLinnikPDFReal α γ lam 1 = stableMixturePDFReal α 1 (gammaMeasure γ lam) from
        funext (posLinnikPDFReal_def α γ lam 1)]
      exact continuousOn_powerDiracConv_stableMixture hν_pos hα0 hα1 (gammaMeasure γ lam)
  have hg_cont : ContinuousOn g (Ioi 0) :=
    continuousOn_const.mul ((continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul
      ((Real.contDiff_prabhakar hα0 β γ).continuous.comp_continuousOn (continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')).neg))
  have hg_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * g t) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_rpow_prabhakar_neg hα0 hβ hγ hlam
      hs₀_pos (hs₀_conv le_rfl)).const_mul (lam ^ γ)) (fun _ _ ↦ by dsimp only [g]; ring)
      measurableSet_Ioi
  have heq := eq_of_laplace_eq_of_continuousOn (s₀ := s₀) hf_cont hg_cont
    (integrableOn_and_laplace_powerDiracConv_posLinnik hα0 hα1 hγ hν hlam hs₀_pos).1 hg_int
    (fun s hs ↦ ?_) hx
  · simpa only [g, mul_assoc] using heq
  · have hs_pos : 0 < s := hs₀_pos.trans_le hs
    have hpull : (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * g t) = lam ^ γ * ∫ t in Ioi (0 : ℝ),
        Real.exp (-(s * t)) * (t ^ (β - 1) * Real.prabhakar α β γ (-(lam * t ^ α))) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [(integrableOn_and_laplace_powerDiracConv_posLinnik hα0 hα1 hγ hν hlam hs_pos).2,
      hpull, integral_exp_neg_mul_rpow_prabhakar_neg hα0 hβ hγ hlam hs_pos (hs₀_conv hs),
      mul_div_assoc]
/-- Closed-form Prabhakar representation of the unit-scale positive Linnik density. -/
theorem posLinnikPDFReal_one_eq_prabhakar {α γ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) (hx : 0 < x) :
    posLinnikPDFReal α γ lam 1 x =
      lam ^ γ * x ^ (α * γ - 1) * Real.prabhakar α (α * γ) γ (-(lam * x ^ α)) := by
  have h := powerDiracConv_posLinnikPDFReal_one hα0 hα1 hγ
    (by simp : (0 : ℝ) ≤ α * γ - α * γ) hlam hx
  rwa [sub_self, powerDiracConv_zero, ite_eq_left hx] at h
/-- Closed-form Prabhakar representation of the general positive Linnik density. -/
theorem posLinnikPDFReal_eq_prabhakar {α γ lam z x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) (hz : 0 < z) (hx : 0 < x) :
    posLinnikPDFReal α γ lam z x =
      (lam / z) ^ γ * x ^ (α * γ - 1) * Real.prabhakar α (α * γ) γ (-(lam / z * x ^ α)) := by
  rw [posLinnikPDFReal_eq_one_scale hα0 hα1 γ lam hz x]
  exact posLinnikPDFReal_one_eq_prabhakar hα0 hα1 hγ (div_pos hlam hz) hx

private lemma measurable_powerDiracConv_posStable {ν α : ℝ}
    (hν : 0 ≤ ν) (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    Measurable fun t : ℝ ↦ powerDiracConv ν (fun y ↦ posStablePDFReal α t y) x := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · simp_rw [powerDiracConv_zero_posStablePDFReal hα0 hα1]
    exact (measurable_uncurry_posStablePDFReal hα0 hα1).comp (measurable_id.prodMk measurable_const)
  · simp_rw [powerDiracConv_posStablePDFReal_of_pos hν_pos]
    exact (measurable_uncurry_powerStableConv ν hα0 hα1).comp
      (measurable_id.prodMk measurable_const)

private lemma powerDiracConv_posStable_nonneg {ν : ℝ} (hν : 0 ≤ ν) (α t x : ℝ) :
    0 ≤ powerDiracConv ν (fun y ↦ posStablePDFReal α t y) x := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · rw [powerDiracConv_zero]; split_ifs <;> [exact posStablePDFReal_nonneg α t x; exact le_rfl]
  · rw [powerDiracConv_posStablePDFReal_of_pos hν_pos]; exact powerStableConv_nonneg hν_pos α t x

private lemma integrableOn_and_laplace_powerDiracConv_posStable_of_pos {α β γ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hν : 0 ≤ β - α * γ) (hlam : 0 < lam) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        (powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x * powerKernel γ t))
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) *
          (powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x * powerKernel γ t) =
        x ^ (β - 1) * Real.prabhakar α β γ (-(lam * x ^ α)) := by
  let _ := isProbabilityMeasure_gammaMeasure hγ hlam
  let ν := β - α * γ
  have hint_G : IntegrableOn (fun t : ℝ ↦ powerDiracConv ν (posStablePDFReal α t) x)
      (Ioi 0) (gammaMeasure γ lam) ∧
      (∫ t in Ioi (0 : ℝ), powerDiracConv ν (posStablePDFReal α t) x ∂gammaMeasure γ lam) =
        powerDiracConv ν (posLinnikPDFReal α γ lam 1) x := by
    rcases hν.eq_or_lt with hν0 | hν_pos
    · have h0 : ν = 0 := hν0.symm
      simp_rw [h0, powerDiracConv_zero_posStablePDFReal hα0 hα1]
      refine ⟨by simpa only [one_mul] using
        integrableOn_posStablePDFReal_Ioi_measure hα0 hα1 1 (gammaMeasure γ lam) x, ?_⟩
      rw [powerDiracConv_zero, ite_eq_left hx, posLinnikPDFReal_eq_integral_gammaMeasure]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [one_mul]
    · dsimp only [ν]
      simp_rw [powerDiracConv_posStablePDFReal_of_pos hν_pos]
      refine ⟨integrableOn_powerStableConv_measure hν_pos hα0 hα1 (gammaMeasure γ lam) x, ?_⟩
      rw [show posLinnikPDFReal α γ lam 1 = stableMixturePDFReal α 1 (gammaMeasure γ lam) from
        funext (posLinnikPDFReal_def α γ lam 1),
        powerDiracConv_stableMixturePDFReal_eq hν_pos hα0 hα1 (gammaMeasure γ lam) x]
  have hrest : (gammaMeasure γ lam).restrict (Ioi 0) = gammaMeasure γ lam :=
    Measure.restrict_eq_self_of_ae_mem (TauCeti.Probability.ae_pos_gammaMeasure γ lam)
  have hint1 := hint_G.1; rw [IntegrableOn, hrest] at hint1
  have hint_w := (TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hγ hlam
    (fun t ↦ powerDiracConv ν (posStablePDFReal α t) x)).mp hint1
  have hlamγ : lam ^ γ ≠ 0 := (Real.rpow_pos_of_pos hlam γ).ne'
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-(lam * t)) *
          (powerDiracConv ν (fun y ↦ posStablePDFReal α t y) x * powerKernel γ t) =
        (lam ^ γ)⁻¹ * ((lam ^ γ / Real.Gamma γ * t ^ (γ - 1) * Real.exp (-(lam * t))) •
          powerDiracConv ν (posStablePDFReal α t) x) := fun t ht ↦ by
    rw [powerKernel_of_pos ht, smul_eq_mul]; field_simp [hlamγ]
  refine ⟨IntegrableOn.congr_fun (hint_w.const_mul (lam ^ γ)⁻¹)
    (fun t ht ↦ (hcongr t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    ← TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hγ hlam,
    ← hrest, hint_G.2, powerDiracConv_posLinnikPDFReal_one hα0 hα1 hγ hν hlam hx]
  field_simp [hlamγ]

private lemma integrableOn_and_laplace_powerDiracConv_posStable {α β γ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hν : 0 ≤ β - α * γ) (hlam : 0 ≤ lam) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        (powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x * powerKernel γ t))
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) *
          (powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x * powerKernel γ t) =
        x ^ (β - 1) * Real.prabhakar α β γ (-(lam * x ^ α)) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hβ : 0 < β := by nlinarith [mul_pos hα0 hγ]
    let H : ℝ → ℝ := fun t ↦
      powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x * powerKernel γ t
    have hH_m : Measurable H :=
      (measurable_powerDiracConv_posStable hν hα0 hα1 x).mul (measurable_powerKernel γ)
    have hH_nn : ∀ t, 0 ≤ H t := fun t ↦
      mul_nonneg (powerDiracConv_posStable_nonneg hν α t x) (powerKernel_nonneg hγ t)
    let lamSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hlamSeq_pos : ∀ n, 0 < lamSeq n := fun _ ↦ by dsimp only [lamSeq]; positivity
    have hlamSeq_anti : Antitone lamSeq := fun _ _ hmn ↦
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hlamSeq_tend : Tendsto lamSeq atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [lamSeq, one_div]
    let F : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ENNReal.ofReal (Real.exp (-(lamSeq n * t)) * H t)
    have hF_m : ∀ n, Measurable (F n) := fun _ ↦
      ((Measurable.exp (measurable_const.mul measurable_id).neg).mul hH_m).ennreal_ofReal
    have hF_mono : Monotone F := fun m n hmn t ↦ (le_or_gt t 0).elim
      (fun ht0 ↦ by simp [F, H, powerKernel_of_nonpos ht0]) fun ht0 ↦
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [hlamSeq_anti hmn])) (hH_nn t))
    have hF_sup : ∀ t ∈ Ioi (0 : ℝ), (⨆ n : ℕ, F n t) = ENNReal.ofReal (H t) := fun t _ ↦ by
      have h1 : Tendsto (fun n ↦ Real.exp (-(lamSeq n * t)) * H t) atTop
          (𝓝 (Real.exp (-(0 * t)) * H t)) :=
        ((Real.continuous_exp.tendsto _).comp (hlamSeq_tend.mul_const t).neg).mul_const (H t)
      rw [zero_mul, neg_zero, Real.exp_zero, one_mul] at h1
      exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hF_mono hmn t)
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1)
    have hlin_n : ∀ n : ℕ, ∫⁻ t in Ioi (0 : ℝ), F n t =
        ENNReal.ofReal (x ^ (β - 1) * Real.prabhakar α β γ (-(lamSeq n * x ^ α))) := fun n ↦ by
      have hpos := integrableOn_and_laplace_powerDiracConv_posStable_of_pos
        hα0 hα1 hγ hν (hlamSeq_pos n) hx
      rw [← ofReal_integral_eq_lintegral_ofReal hpos.1
        (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le (hH_nn t)), hpos.2]
    have hlin_tend : Tendsto (fun n : ℕ ↦ ∫⁻ t in Ioi (0 : ℝ), F n t) atTop
        (𝓝 (ENNReal.ofReal (x ^ (β - 1) * Real.prabhakar α β γ 0))) := by
      simp_rw [hlin_n]; refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hc : Continuous fun w : ℝ ↦ x ^ (β - 1) * Real.prabhakar α β γ (-(w * x ^ α)) :=
        continuous_const.mul ((Real.contDiff_prabhakar hα0 β γ).continuous.comp
          (continuous_id.mul continuous_const).neg)
      simpa only [Function.comp_def, zero_mul, neg_zero] using hc.continuousAt.tendsto.comp
        hlamSeq_tend
    have hlin_H : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (H t) =
        ENNReal.ofReal (x ^ (β - 1) * Real.prabhakar α β γ 0) := by
      rw [← setLIntegral_congr_fun measurableSet_Ioi hF_sup, lintegral_iSup hF_m hF_mono]
      exact tendsto_nhds_unique
        (tendsto_atTop_iSup fun _ n hmn ↦ setLIntegral_mono (hF_m n) fun t _ ↦ hF_mono hmn t)
        hlin_tend
    have hc_nn : 0 ≤ x ^ (β - 1) * Real.prabhakar α β γ 0 := by
      rw [Real.prabhakar_zero]; exact mul_nonneg (Real.rpow_nonneg hx.le _)
        (inv_nonneg.mpr (Real.Gamma_pos_of_pos hβ).le)
    simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul, H] using
      integrableOn_and_integral_of_lintegral_eq hH_m hH_nn hc_nn hlin_H
  · exact integrableOn_and_laplace_powerDiracConv_posStable_of_pos hα0 hα1 hγ hν hlam_pos hx

/-- Half-line Bochner integrability for `\label{eq:gammaLinnik_conv_LT_x}` ($\lambda \ge 0$). -/
theorem integrableOn_exp_neg_mul_powerDiracConv_posStablePDFReal_mul_powerKernel
    {α β γ lam x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hν : 0 ≤ β - α * γ)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        (powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x * powerKernel γ t))
      (Ioi 0) :=
  (integrableOn_and_laplace_powerDiracConv_posStable hα0 hα1 hγ hν hlam hx).1
/-- Scale-parameter Laplace transform (`\label{eq:gammaLinnik_conv_LT_x}`, $\lambda \ge 0$,
$x > 0$): $\int_0^\infty e^{-\lambda t} \{\rho_{\beta - \alpha \gamma} \star f_\alpha(\cdot \mid
t)\}(x) \rho_\gamma(t)\,dt = x^{\beta - 1} E^\gamma_{\alpha, \beta}(-\lambda x^\alpha)$. -/
theorem laplace_powerDiracConv_posStablePDFReal_mul_powerKernel
    {α β γ lam x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hν : 0 ≤ β - α * γ)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        (powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x * powerKernel γ t) =
      x ^ (β - 1) * Real.prabhakar α β γ (-(lam * x ^ α)) :=
  (integrableOn_and_laplace_powerDiracConv_posStable hα0 hα1 hγ hν hlam hx).2
/-- Pointwise nonnegativity of $t \mapsto \Gamma(\beta) \{\rho_{\beta - \alpha \gamma} \star
f_\alpha(\cdot \mid t)\}(1) \rho_\gamma(t)$. -/
theorem mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel_nonneg
    {α β γ : ℝ} (hα0 : 0 < α) (hγ : 0 < γ) (hν : 0 ≤ β - α * γ) (t : ℝ) :
    0 ≤ Real.Gamma β * powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1 *
        powerKernel γ t := by
  have hβ : 0 < β := by nlinarith [mul_pos hα0 hγ]
  exact mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hβ).le
    (powerDiracConv_posStable_nonneg hν α t 1)) (powerKernel_nonneg hγ t)
/-- Borel measurability of $t \mapsto \Gamma(\beta) \{\rho_{\beta - \alpha \gamma} \star
f_\alpha(\cdot \mid t)\}(1) \rho_\gamma(t)$. -/
@[fun_prop] theorem measurable_mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel
    {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 ≤ β - α * γ) :
    Measurable fun t : ℝ ↦
      Real.Gamma β * powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1 *
        powerKernel γ t :=
  (measurable_const.mul (measurable_powerDiracConv_posStable hν hα0 hα1 1)).mul
    (measurable_powerKernel γ)
/-- Half-line Lebesgue integrability of $t \mapsto \Gamma(\beta) \{\rho_{\beta - \alpha \gamma}
\star f_\alpha(\cdot \mid t)\}(1) \rho_\gamma(t)$ on $(0, \infty)$. -/
theorem integrableOn_mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel
    {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hν : 0 ≤ β - α * γ) :
    IntegrableOn (fun t : ℝ ↦
      Real.Gamma β * powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1 *
        powerKernel γ t) (Ioi 0) := by
  have h0 := integrableOn_exp_neg_mul_powerDiracConv_posStablePDFReal_mul_powerKernel
    hα0 hα1 hγ hν le_rfl one_pos
  exact IntegrableOn.congr_fun (h0.const_mul (Real.Gamma β))
    (fun _ _ ↦ by simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]; ring) measurableSet_Ioi
/-- Half-line normalisation $\int_0^\infty \Gamma(\beta)
\{\rho_{\beta - \alpha \gamma} \star f_\alpha(\cdot \mid t)\}(1) \rho_\gamma(t)\,dt = 1$. -/
theorem setIntegral_mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel_Ioi
    {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hν : 0 ≤ β - α * γ) :
    ∫ t in Ioi (0 : ℝ), Real.Gamma β * powerDiracConv (β - α * γ)
      (fun y ↦ posStablePDFReal α t y) 1 * powerKernel γ t = 1 := by
  have hβ : 0 < β := by nlinarith [mul_pos hα0 hγ]
  have h0 := laplace_powerDiracConv_posStablePDFReal_mul_powerKernel hα0 hα1 hγ hν le_rfl one_pos
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, Real.one_rpow, Real.prabhakar_zero] at h0
  have hpull : (∫ t in Ioi (0 : ℝ), Real.Gamma β * powerDiracConv (β - α * γ)
      (fun y ↦ posStablePDFReal α t y) 1 * powerKernel γ t) = Real.Gamma β * ∫ t in Ioi (0 : ℝ),
        powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1 * powerKernel γ t := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hpull, h0, mul_inv_cancel₀ (Real.Gamma_pos_of_pos hβ).ne']
/-- The measure with Lebesgue density $t \mapsto \Gamma(\beta) \{\rho_{\beta - \alpha \gamma} \star
f_\alpha(\cdot \mid t)\}(1) \rho_\gamma(t)$ is a probability measure. -/
theorem isProbabilityMeasure_withDensity_mul_gamma_powerDiracConv_posStablePDFReal_one
    {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hν : 0 ≤ β - α * γ) :
    IsProbabilityMeasure (volume.withDensity fun t : ℝ ↦ ENNReal.ofReal
      (Real.Gamma β * powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1 *
        powerKernel γ t)) where
  measure_univ := by
    let f : ℝ → ℝ := fun t ↦ Real.Gamma β * powerDiracConv (β - α * γ)
      (fun y ↦ posStablePDFReal α t y) 1 * powerKernel γ t
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcompl : ∫⁻ t in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (f t) = 0 :=
      (setLIntegral_congr_fun measurableSet_Ioi.compl (g := fun _ ↦ 0) fun t ht ↦ by
        simp [f, powerKernel_of_nonpos (not_lt.mp ht)]).trans lintegral_zero
    rw [← lintegral_add_compl (fun t ↦ ENNReal.ofReal (f t)) measurableSet_Ioi, hcompl, add_zero,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel hα0 hα1 hγ hν)
        (ae_of_all _ (mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel_nonneg
          hα0 hγ hν)),
      setIntegral_mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel_Ioi hα0 hα1 hγ hν,
      ENNReal.ofReal_one]
/-- Normalised probability density Laplace transform (`\label{eq:gammaLinnik_conv_LT}`,
$\lambda \ge 0$). -/
theorem laplace_mul_gamma_powerDiracConv_posStablePDFReal_one_mul_powerKernel
    {α β γ lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hν : 0 ≤ β - α * γ)
    (hlam : 0 ≤ lam) : ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        (Real.Gamma β * powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1 *
          powerKernel γ t) = Real.Gamma β * Real.prabhakar α β γ (-lam) := by
  have hpull : (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (Real.Gamma β *
      powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1 * powerKernel γ t)) =
      Real.Gamma β * ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        (powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) 1 * powerKernel γ t) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hpull, laplace_powerDiracConv_posStablePDFReal_mul_powerKernel hα0 hα1 hγ hν hlam one_pos,
    Real.one_rpow, Real.one_rpow, mul_one, one_mul]

/-- Two-dimensional Laplace transform (`\label{rem:gammaLinnik_conv}`, $dx$ inner then $dt$ outer)
for $0 < \alpha < 1$, $\gamma > 0$, $\beta - \alpha \gamma \ge 0$, and $s, \lambda > 0$. -/
theorem iteratedLaplace_dx_dt_powerDiracConv_posStablePDFReal {α β γ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hν : 0 ≤ β - α * γ) (hlam : 0 < lam) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) *
      (powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x * powerKernel γ t)) =
      s ^ (α * γ - β) / (lam + s ^ α) ^ γ := by
  have hinner : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-(lam * t)) *
      (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) *
        (powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x * powerKernel γ t)) =
      s ^ (α * γ - β) * (Real.exp (-((lam + s ^ α) * t)) * powerKernel γ t) := fun t ht ↦ by
    have hpull : (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) *
        (powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x * powerKernel γ t)) =
        (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) *
          powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x) * powerKernel γ t := by
      rw [← integral_mul_const]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    have hlap_x : (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) *
        powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x) =
        s ^ (α * γ - β) * Real.exp (-(t * s ^ α)) := by
      rcases hν.eq_or_lt with hν0 | hν_pos
      · simp_rw [← hν0, powerDiracConv_zero_posStablePDFReal hα0 hα1]
        rw [laplace_posStablePDFReal hα0 hα1 ht hs.le, show α * γ - β = 0 by linarith,
          Real.rpow_zero, one_mul]
      · simp_rw [powerDiracConv_posStablePDFReal_of_pos hν_pos]
        rw [laplace_powerStableConv hν_pos hα0 hα1 ht hs, show -(β - α * γ) = α * γ - β by ring]
    rw [hpull, hlap_x, show Real.exp (-(lam * t)) * (s ^ (α * γ - β) * Real.exp (-(t * s ^ α)) *
        powerKernel γ t) = s ^ (α * γ - β) * ((Real.exp (-(lam * t)) * Real.exp (-(t * s ^ α))) *
        powerKernel γ t) by ring, ← Real.exp_add,
      show -(lam * t) + -(t * s ^ α) = -((lam + s ^ α) * t) by ring]
  have hlams : 0 < lam + s ^ α := add_pos hlam (Real.rpow_pos_of_pos hs α)
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    laplace_powerKernel hγ hlams, Real.rpow_neg hlams.le, div_eq_mul_inv]
/-- Two-dimensional Laplace transform (`\label{rem:gammaLinnik_conv}`, $dt$ inner then $dx$ outer)
for $0 < \alpha < 1$, $\gamma > 0$, $\beta - \alpha \gamma \ge 0$, and $s, \lambda > 0$. -/
theorem iteratedLaplace_dt_dx_powerDiracConv_posStablePDFReal {α β γ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hν : 0 ≤ β - α * γ) (hlam : 0 < lam) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) *
      (powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x * powerKernel γ t)) =
      s ^ (α * γ - β) / (lam + s ^ α) ^ γ := by
  have hlamγ : lam ^ γ ≠ 0 := (Real.rpow_pos_of_pos hlam γ).ne'
  have hinner : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-(s * x)) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        (powerDiracConv (β - α * γ) (fun y ↦ posStablePDFReal α t y) x * powerKernel γ t)) =
      (lam ^ γ)⁻¹ * (Real.exp (-(s * x)) *
        powerDiracConv (β - α * γ) (posLinnikPDFReal α γ lam 1) x) := fun x hx ↦ by
    rw [laplace_powerDiracConv_posStablePDFReal_mul_powerKernel hα0 hα1 hγ hν hlam.le hx,
      powerDiracConv_posLinnikPDFReal_one hα0 hα1 hγ hν hlam hx]
    field_simp [hlamγ]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    (integrableOn_and_laplace_powerDiracConv_posLinnik hα0 hα1 hγ hν hlam hs).2]
  field_simp [hlamγ]

end Papers.arxiv_2507_06665
