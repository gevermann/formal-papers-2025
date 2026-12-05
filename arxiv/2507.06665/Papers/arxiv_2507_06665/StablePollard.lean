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

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import Mathlib.Probability.CDF

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Levy.Basic
import TauCeti.Probability.Distributions.Stable.Levy
import TauCeti.Probability.Distributions.Stable.Smooth

/-!
# Positive One-Sided Stable Laws, Pollard's Series, and Prabhakar Laplace Transforms

Formalizes the analytic and probabilistic foundations for positive one-sided $\alpha$-stable
distributions ($0 < \alpha < 1$, scale parameter $z > 0$), Pollard's Laplace-type contour integral
and convergent inverse-power series representation of the stable density, and the three-parameter
Prabhakar (Mittag-Leffler) Gamma-ratio series and Laplace transform.

## Main declarations

- **Three-parameter Prabhakar / Mittag-Leffler identities (`Papers.arxiv_2507_06665`)**:
  - `prabhakar_eq_inv_Gamma_mul_tsum_complex`, `hasSum_prabhakar_gamma_div_complex`,
    `prabhakar_eq_inv_Gamma_mul_tsum`, `hasSum_prabhakar_gamma_div`,
    `summable_prabhakar_gamma_term`: Gamma-ratio series for $E^\gamma_{\alpha, \beta}$.
  - `prabhakar_one_one_complex`, `prabhakar_one_one`: specialization
    $E^1_{\alpha, 1} = E_\alpha$.
  - `integrableOn_exp_neg_mul_rpow_prabhakar_neg`,
    `integral_exp_neg_mul_rpow_prabhakar_neg`: unilateral Laplace transform of
    $x^{\beta - 1} E^\gamma_{\alpha, \beta}(-\lambda x^\alpha)$ for $\alpha, \beta, \gamma, \lambda,
    s > 0$ with $\lambda < s^\alpha$.
- **Positive one-sided $\alpha$-stable law and density (`Papers.arxiv_2507_06665`)**:
  - `posStableMeasure`, `posStablePDFReal`, `posStablePDF`: positive one-sided $\alpha$-stable
    law $F_\alpha(\cdot \mid z)$ and smooth density $f_\alpha(u \mid z)$ on $(0, \infty)$.
  - `laplace_posStablePDFReal`, `integral_exp_neg_mul_posStableMeasure`: Laplace and
    Laplace-Stieltjes transforms $\int_0^\infty e^{-x u} f_\alpha(u \mid z)\,du = e^{-z x^\alpha}$.
  - `posStableMeasure_map_scale`, `posStableMeasure_map_scale_mul`, `posStablePDFReal_scale`,
    `posStablePDFReal_scale_mul`, `cdf_posStableMeasure_scale`: exact $z^{1 / \alpha}$ scale
    equivariance of measures, densities, and CDFs.
- **Pollard's integral and infinite series (`Papers.arxiv_2507_06665`)**:
  - `pollardSeriesTerm`, `summable_pollardMajorant`, `summable_abs_pollardSeriesTerm`: Pollard's
    inverse-power series terms and global absolute summability for all $0 < \alpha < 1$,
    $z \in \mathbb{R}$, and $u > 0$.
  - `integrableOn_pollardIntegrand`, `posStablePDFReal_eq_pollardIntegral`,
    `posStablePDFReal_eq_pollardIntegralSeries`, `hasSum_pollardSeries`,
    `hasSum_pollardSeries_nat_add_one`, `posStablePDFReal_eq_pollardSeries`,
    `posStablePDFReal_eq_pollardSeries_nat_add_one`: Pollard's Laplace-type contour integral and
    convergent series representation of $f_\alpha(u \mid z)$.
  - `posStablePDFReal_one_half`, `posStablePDFReal_half_pos`, `hasSum_pollardSeries_half`:
    closed-form Lévy benchmark at $\alpha = 1 / 2$.

## Source correspondence

In `Integral_Representation_2025.tex`:

- Appendix A:
  - `\label{eq:ML3parseries}`: `prabhakar_eq_inv_Gamma_mul_tsum_complex`,
    `hasSum_prabhakar_gamma_div_complex`, `prabhakar_eq_inv_Gamma_mul_tsum`,
    `hasSum_prabhakar_gamma_div`, `prabhakar_one_one_complex`, `prabhakar_one_one`.
  - `\label{eq:ML3parseriesLT}`: `integrableOn_exp_neg_mul_rpow_prabhakar_neg`,
    `integral_exp_neg_mul_rpow_prabhakar_neg`.
- Section 2.3:
  - `\label{eq:stable}`: `posStableMeasure`, `posStablePDFReal`, `posStablePDF`,
    `laplace_posStablePDFReal`, `integral_exp_neg_mul_posStableMeasure` (with boundary
    $\alpha = 1$ represented by `MeasureTheory.Measure.dirac z`).
  - Scale relations (lines 462--464): `posStableMeasure_map_scale`,
    `posStableMeasure_map_scale_mul`, `posStablePDFReal_scale`, `posStablePDFReal_scale_mul`,
    `cdf_posStableMeasure_scale`.
  - Closed-form $\alpha = 1 / 2$ case (line 469): `posStablePDFReal_one_half`,
    `posStablePDFReal_half_pos`, `hasSum_pollardSeries_half`.
  - `\label{eq:Pollard}`: `integrableOn_pollardIntegrand`, `posStablePDFReal_eq_pollardIntegral`.
  - `\label{eq:Pollardinfsum1}`: `posStablePDFReal_eq_pollardIntegralSeries`.
  - `\label{eq:Pollardinfsum2}`: `pollardSeriesTerm`, `summable_pollardMajorant`,
    `summable_abs_pollardSeriesTerm`, `hasSum_pollardSeries`, `hasSum_pollardSeries_nat_add_one`,
    `posStablePDFReal_eq_pollardSeries`, `posStablePDFReal_eq_pollardSeries_nat_add_one`.

## Formalization Notes

- In Appendix A, the termwise binomial Laplace transform derivation
  for $\int_0^\infty e^{-s x} x^{\beta - 1} E^\gamma_{\alpha, \beta}(-\lambda x^\alpha)\,dx$
  requires $s > 0$ and the binomial series convergence bound $\lambda < s^\alpha$ at general
  $\alpha > 0$; both hypotheses are stated explicitly in
  `integrableOn_exp_neg_mul_rpow_prabhakar_neg` and `integral_exp_neg_mul_rpow_prabhakar_neg`.
  Meanwhile, the Pochhammer-to-Gamma series rewrite
  in `\label{eq:ML3parseries}` holds for all $\alpha, \beta$ whenever $\mathrm{Re}(\gamma) > 0$
  (`prabhakar_eq_inv_Gamma_mul_tsum_complex`), with absolute convergence requiring only
  $\mathrm{Re}(\alpha) > 0$ (`hasSum_prabhakar_gamma_div_complex`).
-/

@[expose] public section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Interval NNReal Real Topology

namespace Papers.arxiv_2507_06665

/-! ### Three-Parameter Prabhakar Series and Laplace Transform -/

private lemma ascPochhammer_eval_eq_Gamma_div_complex {γ : ℂ} (hγ : 0 < γ.re) (k : ℕ) :
    (ascPochhammer ℂ k).eval γ = Complex.Gamma (γ + k) / Complex.Gamma γ := by
  have hGne : Complex.Gamma γ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hγ
  induction k with
  | zero => simp [div_self hGne]
  | succ k ih =>
    have hkne : γ + (k : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [ascPochhammer_succ_eval, ih, Nat.cast_succ, ← add_assoc,
      Complex.Gamma_add_one (γ + k) hkne]
    field_simp [hGne]

/-- Gamma-ratio series representation of `Complex.prabhakar` for $\mathrm{Re}(\gamma) > 0$. -/
theorem prabhakar_eq_inv_Gamma_mul_tsum_complex (α β : ℂ) {γ : ℂ} (hγ : 0 < γ.re) (z : ℂ) :
    Complex.prabhakar α β γ z = (Complex.Gamma γ)⁻¹ * ∑' k : ℕ,
      Complex.Gamma (γ + k) / ((k.factorial : ℂ) * Complex.Gamma (α * k + β)) * z ^ k := by
  rw [Complex.prabhakar_def, ← tsum_mul_left]; congr 1; ext k
  rw [ascPochhammer_eval_eq_Gamma_div_complex hγ k]; ring

/-- Convergent `HasSum` Gamma-ratio series for `Complex.prabhakar` when $\mathrm{Re}(\alpha) > 0$
and $\mathrm{Re}(\gamma) > 0$. -/
theorem hasSum_prabhakar_gamma_div_complex {α : ℂ} (hα : 0 < α.re) (β : ℂ) {γ : ℂ} (hγ : 0 < γ.re)
    (z : ℂ) :
    HasSum (fun k : ℕ ↦ (Complex.Gamma γ)⁻¹ *
      (Complex.Gamma (γ + k) / ((k.factorial : ℂ) * Complex.Gamma (α * k + β)) * z ^ k))
      (Complex.prabhakar α β γ z) :=
  (Complex.hasSum_prabhakar hα β γ z).congr_fun fun k ↦ by
    rw [ascPochhammer_eval_eq_Gamma_div_complex hγ k]; ring

/-- Specialization of `Complex.prabhakar` at $\beta = \gamma = 1$ to `Complex.mittagLefflerOne`. -/
theorem prabhakar_one_one_complex (α z : ℂ) :
    Complex.prabhakar α 1 1 z = Complex.mittagLefflerOne α z := by
  rw [Complex.prabhakar_one_gamma, Complex.mittagLefflerOne_def]

private lemma ascPochhammer_eval_eq_Gamma_div {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    (ascPochhammer ℝ k).eval γ = Real.Gamma (γ + k) / Real.Gamma γ := by
  have hGne : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  induction k with
  | zero => simp [div_self hGne]
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity : γ + (k : ℝ) ≠ 0)]
    field_simp [hGne]

/-- Summability of the unnormalized Gamma-ratio term of `Real.prabhakar` for $\alpha, \gamma > 0$.
-/
theorem summable_prabhakar_gamma_term {α : ℝ} (hα : 0 < α) (β : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    Summable fun k : ℕ ↦
      Real.Gamma (γ + k) / ((k.factorial : ℝ) * Real.Gamma (α * k + β)) * x ^ k := by
  refine ((Real.summable_norm_prabhakar_term hα β γ x).of_norm.mul_left (Real.Gamma γ)).congr
    fun k ↦ ?_
  rw [ascPochhammer_eval_eq_Gamma_div hγ k]; field_simp [(Real.Gamma_pos_of_pos hγ).ne']

/-- Convergent `HasSum` Gamma-ratio series for `Real.prabhakar` when $\alpha, \gamma > 0$. -/
theorem hasSum_prabhakar_gamma_div {α : ℝ} (hα : 0 < α) (β : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (Real.Gamma γ)⁻¹ *
      (Real.Gamma (γ + k) / ((k.factorial : ℝ) * Real.Gamma (α * k + β)) * x ^ k))
      (Real.prabhakar α β γ x) :=
  (Real.hasSum_prabhakar hα β γ x).congr_fun fun k ↦ by
    rw [ascPochhammer_eval_eq_Gamma_div hγ k]; ring

/-- Gamma-ratio series representation of `Real.prabhakar` for $\gamma > 0$. -/
theorem prabhakar_eq_inv_Gamma_mul_tsum (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    Real.prabhakar α β γ x = (Real.Gamma γ)⁻¹ *
      ∑' k : ℕ, Real.Gamma (γ + k) / ((k.factorial : ℝ) * Real.Gamma (α * k + β)) * x ^ k := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prabhakar,
    prabhakar_eq_inv_Gamma_mul_tsum_complex (α : ℂ) (β : ℂ) (by simpa using hγ) (x : ℂ),
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.Gamma_ofReal, Complex.ofReal_tsum]
  congr 2; ext k
  have hG1 : (Real.Gamma (γ + k) : ℂ) = Complex.Gamma ((γ : ℂ) + k) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hG2 : (Real.Gamma (α * k + β) : ℂ) = Complex.Gamma ((α : ℂ) * k + (β : ℂ)) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, hG1, hG2]

/-- Specialization of `Real.prabhakar` at $\beta = \gamma = 1$ to `Real.mittagLefflerOne`. -/
theorem prabhakar_one_one (α x : ℝ) : Real.prabhakar α 1 1 x = Real.mittagLefflerOne α x := by
  rw [Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]

/-- Half-line Bochner integrability of $e^{-s x} x^{\beta - 1} E^\gamma_{\alpha, \beta}(-\lambda
x^\alpha)$ on $(0, \infty)$ for $\alpha, \beta, \gamma, \lambda, s > 0$ with $\lambda < s^\alpha$.
-/
theorem integrableOn_exp_neg_mul_rpow_prabhakar_neg {α β γ lam s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hlam : 0 < lam) (hs : 0 < s) (hconv : lam < s ^ α) :
    IntegrableOn
      (fun x : ℝ ↦ Real.exp (-(s * x)) * (x ^ (β - 1) * Real.prabhakar α β γ (-(lam * x ^ α))))
      (Ioi 0) := by
  have hw : |-lam| < s ^ α := by rwa [abs_neg, abs_of_pos hlam]
  exact (Real.integrableOn_exp_neg_mul_rpow_mul_prabhakar hα hβ hγ hs hw).congr_fun
    (fun _ _ ↦ by simp only [neg_mul]) measurableSet_Ioi

/-- Unilateral Laplace transform of $x^{\beta - 1} E^\gamma_{\alpha, \beta}(-\lambda x^\alpha)$ for
$\alpha, \beta, \gamma, \lambda, s > 0$ with $\lambda < s^\alpha$:
$$\int_0^\infty e^{-s x} x^{\beta - 1} E^\gamma_{\alpha, \beta}(-\lambda x^\alpha)\,dx
= \frac{s^{\alpha \gamma - \beta}}{(\lambda + s^\alpha)^\gamma}.$$ -/
theorem integral_exp_neg_mul_rpow_prabhakar_neg {α β γ lam s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hlam : 0 < lam) (hs : 0 < s) (hconv : lam < s ^ α) :
    (∫ x in Ioi (0 : ℝ),
      Real.exp (-(s * x)) * (x ^ (β - 1) * Real.prabhakar α β γ (-(lam * x ^ α)))) =
      s ^ (α * γ - β) / (lam + s ^ α) ^ γ := by
  have hw : |-lam| < s ^ α := by rwa [abs_neg, abs_of_pos hlam]
  have heq : (∫ x in Ioi (0 : ℝ),
      Real.exp (-(s * x)) * (x ^ (β - 1) * Real.prabhakar α β γ (-(lam * x ^ α)))) =
      ∫ x in Ioi (0 : ℝ),
        Real.exp (-s * x) * (x ^ (β - 1) * Real.prabhakar α β γ ((-lam) * x ^ α)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [neg_mul]
  rw [heq, Real.integral_exp_neg_mul_rpow_mul_prabhakar hα hβ hγ hs hw]; congr 2; ring

/-! ### Positive One-Sided $\alpha$-Stable Law, Density, and Scaling -/

/-- Probability measure $F_\alpha(\cdot \mid z)$ of the positive one-sided $\alpha$-stable
distribution ($0 < \alpha < 1$) with scale parameter $z$ (Dirac mass at $0$ for $z \le 0$). -/
noncomputable def posStableMeasure (α z : ℝ) : Measure ℝ := stableSubMeasure (2 * α) z
/-- Continuous real-valued Lebesgue density $f_\alpha(u \mid z)$ of the positive one-sided
$\alpha$-stable distribution ($0 < \alpha < 1$, $z > 0$), extended by $0$ on $u \le 0$ and
$z \le 0$. -/
noncomputable def posStablePDFReal (α z u : ℝ) : ℝ := stableSubDensity (2 * α) z u
/-- `ℝ≥0∞`-valued Lebesgue density of `posStableMeasure α z`. -/
noncomputable def posStablePDF (α z u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (posStablePDFReal α z u)

lemma posStableMeasure_def (α z : ℝ) : posStableMeasure α z = stableSubMeasure (2 * α) z := rfl
lemma posStablePDFReal_def (α z u : ℝ) : posStablePDFReal α z u = stableSubDensity (2 * α) z u :=
  rfl
lemma posStablePDF_def (α z u : ℝ) : posStablePDF α z u = ENNReal.ofReal (posStablePDFReal α z u) :=
  rfl

/-- `posStableMeasure α z` is a probability measure for $0 < \alpha < 1$ and all $z \in \mathbb{R}$.
-/
theorem isProbabilityMeasure_posStableMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    IsProbabilityMeasure (posStableMeasure α z) :=
  isProbabilityMeasure_stableSubMeasure (by linarith) (by linarith) z
/-- For $0 < \alpha < 1$ and $z \le 0$, `posStableMeasure α z` reduces to `Measure.dirac 0`. -/
theorem posStableMeasure_of_nonpos {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : z ≤ 0) :
    posStableMeasure α z = Measure.dirac 0 :=
  stableSubMeasure_of_nonpos (by linarith) (by linarith) hz
@[simp, grind =]
theorem posStableMeasure_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    posStableMeasure α 0 = Measure.dirac 0 :=
  posStableMeasure_of_nonpos hα0 hα1 le_rfl
/-- `posStableMeasure α z` assigns zero mass to $(-\infty, 0)$ for $0 < \alpha < 1$. -/
theorem posStableMeasure_Iio_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    posStableMeasure α z (Iio 0) = 0 :=
  stableSubMeasure_Iio_zero (by linarith) (by linarith) z
/-- Nonnegativity of `posStablePDFReal α z u` for all parameters. -/
theorem posStablePDFReal_nonneg (α z u : ℝ) : 0 ≤ posStablePDFReal α z u :=
  stableSubDensity_nonneg (2 * α) z u
@[simp, grind =]
theorem toReal_posStablePDF (α z u : ℝ) : (posStablePDF α z u).toReal = posStablePDFReal α z u :=
  ENNReal.toReal_ofReal (posStablePDFReal_nonneg α z u)
/-- Strict positivity characterization of `posStablePDFReal` for $0 < \alpha < 1$ and $z > 0$. -/
theorem posStablePDFReal_pos_iff {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    0 < posStablePDFReal α z u ↔ 0 < u :=
  stableSubDensity_pos_iff (by linarith) (by linarith) hz
/-- `posStablePDFReal α z u` vanishes for $z \le 0$. -/
theorem posStablePDFReal_of_nonpos_left (α : ℝ) {z : ℝ} (hz : z ≤ 0) (u : ℝ) :
    posStablePDFReal α z u = 0 :=
  stableSubDensity_of_nonpos_left (2 * α) hz u
/-- `posStablePDFReal α z u` vanishes on $u \le 0$ when $0 < \alpha < 1$. -/
theorem posStablePDFReal_of_nonpos_right {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ)
    {u : ℝ} (hu : u ≤ 0) : posStablePDFReal α z u = 0 :=
  stableSubDensity_of_nonpos_right (by linarith) (by linarith) z hu
@[simp, grind =]
theorem posStablePDFReal_zero_left (α u : ℝ) : posStablePDFReal α 0 u = 0 :=
  posStablePDFReal_of_nonpos_left α le_rfl u
@[simp, grind =]
theorem posStablePDFReal_zero_right {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    posStablePDFReal α z 0 = 0 :=
  posStablePDFReal_of_nonpos_right hα0 hα1 z le_rfl
@[simp, grind =]
theorem posStablePDF_zero_left (α u : ℝ) : posStablePDF α 0 u = 0 := by
  simp [posStablePDF_def]
@[simp, grind =]
theorem posStablePDF_zero_right {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    posStablePDF α z 0 = 0 := by
  simp [posStablePDF_def, posStablePDFReal_zero_right hα0 hα1 z]

/-- Continuity of $u \mapsto f_\alpha(u \mid z)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_posStablePDFReal (α z : ℝ) : Continuous (posStablePDFReal α z) :=
  continuous_stableSubDensity (2 * α) z
/-- Smoothness ($C^\infty$ on $\mathbb{R}$) of $u \mapsto f_\alpha(u \mid z)$ for all parameters. -/
@[fun_prop]
theorem contDiff_posStablePDFReal (α z : ℝ) : ContDiff ℝ ∞ (posStablePDFReal α z) := by
  by_cases hz : 0 < z
  · have heq : posStablePDFReal α z = TauCeti.Probability.stablePDFReal (2 * α / 2) 1
        (stableSubScale (2 * α) z) (stableSubLoc (2 * α) z) :=
      funext fun u ↦ by rw [posStablePDFReal_def, stableSubDensity_def, ite_eq_left hz]
    rw [heq]; exact TauCeti.Probability.contDiff_stablePDFReal _ _ _ _
  · have heq : posStablePDFReal α z = fun _ ↦ 0 :=
      funext fun u ↦ posStablePDFReal_of_nonpos_left α (not_lt.mp hz) u
    rw [heq]; exact contDiff_const
/-- Borel measurability of `posStablePDFReal α z`. -/
@[fun_prop]
theorem measurable_posStablePDFReal (α z : ℝ) : Measurable (posStablePDFReal α z) :=
  measurable_stableSubDensity (2 * α) z
/-- Borel measurability of `posStablePDF α z`. -/
@[fun_prop]
theorem measurable_posStablePDF (α z : ℝ) : Measurable (posStablePDF α z) :=
  (measurable_posStablePDFReal α z).ennreal_ofReal
/-- Joint Borel measurability of $(z, u) \mapsto f_\alpha(u \mid z)$ for $0 < \alpha < 1$. -/
theorem measurable_uncurry_posStablePDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Measurable (fun p : ℝ × ℝ ↦ posStablePDFReal α p.1 p.2) :=
  measurable_uncurry_stableSubDensity (by linarith) (by linarith)
/-- Global Lebesgue integrability of `posStablePDFReal α z` on $\mathbb{R}$. -/
theorem integrable_posStablePDFReal (α z : ℝ) : Integrable (posStablePDFReal α z) :=
  integrable_stableSubDensity (2 * α) z
/-- Half-line Lebesgue integrability of `posStablePDFReal α z` on $(0, \infty)$. -/
theorem integrableOn_posStablePDFReal (α z : ℝ) :
    IntegrableOn (posStablePDFReal α z) (Ioi 0) volume :=
  integrableOn_stableSubDensity (2 * α) z

/-- For $0 < \alpha < 1$ and $z > 0$, `posStableMeasure α z` has density `posStablePDF α z`. -/
theorem posStableMeasure_eq_withDensity {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    posStableMeasure α z = volume.withDensity (posStablePDF α z) :=
  stableSubMeasure_eq_withDensity (by linarith) (by linarith) hz
/-- For $0 < \alpha < 1$ and $z > 0$, `posStableMeasure α z` assigns zero mass to $(-\infty, 0]$. -/
theorem posStableMeasure_Iic_zero {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    posStableMeasure α z (Iic 0) = 0 := by
  rw [posStableMeasure_eq_withDensity hα0 hα1 hz, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun u hu ↦ by
      rw [posStablePDF_def, posStablePDFReal_of_nonpos_right hα0 hα1 z hu, ENNReal.ofReal_zero],
    lintegral_zero]
/-- Samples from `posStableMeasure α z` ($0 < \alpha < 1$, $z > 0$) are a.e. strictly positive. -/
theorem ae_pos_posStableMeasure {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    ∀ᵐ u ∂posStableMeasure α z, 0 < u := by
  rw [ae_iff]; simpa only [not_lt, ← Iic_def] using posStableMeasure_Iic_zero hα0 hα1 hz
/-- For $0 < \alpha < 1$ and $z > 0$, `posStableMeasure α z` coincides with `posStablePDF α z`
weighted against `volume.restrict (Ioi 0)`. -/
theorem posStableMeasure_eq_withDensity_restrict_Ioi {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    posStableMeasure α z = (volume.restrict (Ioi 0)).withDensity (posStablePDF α z) := by
  rw [← restrict_withDensity measurableSet_Ioi, ← posStableMeasure_eq_withDensity hα0 hα1 hz]
  refine Measure.ext fun s hs ↦ ?_
  have hsub : s \ Ioi (0 : ℝ) ⊆ Iic 0 := fun _ hx ↦ not_lt.mp hx.2
  rw [Measure.restrict_apply hs, ← measure_inter_add_sdiff s (measurableSet_Ioi (a := (0 : ℝ))),
    measure_mono_null hsub (posStableMeasure_Iic_zero hα0 hα1 hz), add_zero]
/-- Integration against `posStableMeasure α z` ($0 < \alpha < 1$, $z > 0$) reduces to a half-line
Lebesgue integral against `posStablePDFReal α z`. -/
theorem integral_posStableMeasure_eq_setIntegral {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (f : ℝ → ℝ) :
    ∫ u, f u ∂posStableMeasure α z = ∫ u in Ioi 0, f u * posStablePDFReal α z u :=
  integral_stableSubMeasure_eq_setIntegral (by linarith) (by linarith) hz f
/-- Normalization $\int_0^\infty f_\alpha(u \mid z)\,du = 1$ for $0 < \alpha < 1$ and $z > 0$. -/
theorem setIntegral_posStablePDFReal_Ioi {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    ∫ u in Ioi 0, posStablePDFReal α z u = 1 :=
  setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) hz
/-- Negative-moment integrability $\int_0^\infty u^{-r} f_\alpha(u \mid z)\,du < \infty$ for all
$0 < \alpha < 1$, $z > 0$, and $r > 0$. -/
theorem integrableOn_rpow_neg_mul_posStablePDFReal {α z r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-r) * posStablePDFReal α z u) (Ioi 0) volume :=
  integrableOn_rpow_neg_mul_stableSubDensity (by linarith) (by linarith) hz hr

/-- Defining unilateral Laplace transform of `posStablePDFReal`: for $0 < \alpha < 1$, $z > 0$, and
$x \ge 0$, $\int_0^\infty e^{-x u} f_\alpha(u \mid z)\,du = e^{-z x^\alpha}$. -/
theorem laplace_posStablePDFReal {α z x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ u in Ioi 0, Real.exp (-(x * u)) * posStablePDFReal α z u = Real.exp (-(z * x ^ α)) := by
  have h := laplace_stableSubDensity (α := 2 * α) (t := z) (u := x)
    (by linarith) (by linarith) hz hx
  rwa [show 2 * α / 2 = α by ring] at h
/-- Laplace-Stieltjes transform of `posStableMeasure`: for $0 < \alpha < 1$, $z \ge 0$, and
$x \ge 0$, $\int_{\mathbb{R}} e^{-x u}\,dF_\alpha(u \mid z) = e^{-z x^\alpha}$. -/
theorem integral_exp_neg_mul_posStableMeasure {α z x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 ≤ z) (hx : 0 ≤ x) :
    ∫ u, Real.exp (-(x * u)) ∂posStableMeasure α z = Real.exp (-(z * x ^ α)) := by
  rcases hz.eq_or_lt with rfl | hzpos
  · rw [posStableMeasure_zero hα0 hα1, integral_dirac]; simp
  · rw [integral_posStableMeasure_eq_setIntegral hα0 hα1 hzpos,
      laplace_posStablePDFReal hα0 hα1 hzpos hx]

/-- Scale transport of `posStableMeasure`: pushing `posStableMeasure α 1` forward along
$u \mapsto z^{1 / \alpha} u$ ($z > 0$) yields `posStableMeasure α z`. -/
theorem posStableMeasure_map_scale {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    (posStableMeasure α 1).map (fun u ↦ z ^ (1 / α) * u) = posStableMeasure α z := by
  have h := stableSubMeasure_map_scale (α := 2 * α) (t := z) (by linarith) (by linarith) hz
  have hexp : 2 / (2 * α) = 1 / α := by field_simp [hα0.ne']
  rwa [hexp] at h
/-- Multiplicative scale transport of `posStableMeasure` for $0 < \alpha < 1$ and $z, c > 0$. -/
theorem posStableMeasure_map_scale_mul {α z c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hc : 0 < c) :
    (posStableMeasure α z).map (fun u ↦ c ^ (1 / α) * u) = posStableMeasure α (z * c) := by
  rw [← posStableMeasure_map_scale hα0 hα1 hz, ← posStableMeasure_map_scale hα0 hα1 (mul_pos hz hc),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext u; dsimp only [Function.comp_apply]; rw [Real.mul_rpow hz.le hc.le]; ring

private lemma posStablePDFReal_eq_charFunDensity {α z : ℝ} (hz : 0 < z) (u : ℝ) :
    posStablePDFReal α z u = (posStableMeasure α z).charFunDensity u := by
  rw [posStablePDFReal_def, stableSubDensity_def, ite_eq_left hz,
    TauCeti.Probability.stablePDFReal_def, posStableMeasure_def, stableSubMeasure_def]

private lemma charFunDensity_map_mul_pos (μ : Measure ℝ) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (μ.map (fun v ↦ a * v)).charFunDensity u = μ.charFunDensity (u * a⁻¹) * a⁻¹ := by
  rw [Measure.charFunDensity_def, Measure.charFunDensity_def]
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-(s * ((u * a⁻¹ : ℝ) : ℂ) * Complex.I)) * charFun μ s
  have hint : (∫ t : ℝ, Complex.exp (-(t * u * Complex.I)) * charFun (μ.map (fun v ↦ a * v)) t) =
      ∫ t : ℝ, g (a * t) :=
    integral_congr_ae (ae_of_all _ fun t ↦ by
      dsimp only [g]; rw [charFun_map_mul a t]; congr 2; push_cast; field_simp [ha.ne'])
  rw [hint, Measure.integral_comp_mul_left g a, abs_inv, abs_of_pos ha, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  dsimp only [g]; ring

/-- Pointwise scale equivariance of `posStablePDFReal`: for $0 < \alpha < 1$, $z > 0$, and all
$u \in \mathbb{R}$, $f_\alpha(u \mid z) = f_\alpha(u z^{-1 / \alpha} \mid 1)\,z^{-1 / \alpha}$. -/
theorem posStablePDFReal_scale {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (u : ℝ) :
    posStablePDFReal α z u = posStablePDFReal α 1 (u * z ^ (-1 / α)) * z ^ (-1 / α) := by
  have ha : 0 < z ^ (1 / α) := Real.rpow_pos_of_pos hz _
  have hinv : (z ^ (1 / α))⁻¹ = z ^ (-1 / α) := by rw [← Real.rpow_neg hz.le, neg_div]
  rw [posStablePDFReal_eq_charFunDensity hz, posStablePDFReal_eq_charFunDensity one_pos,
    ← posStableMeasure_map_scale hα0 hα1 hz, charFunDensity_map_mul_pos _ ha, hinv]
/-- Two-parameter scale equivariance of `posStablePDFReal` for $0 < \alpha < 1$ and $z, c > 0$. -/
theorem posStablePDFReal_scale_mul {α z c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hc : 0 < c) (u : ℝ) :
    posStablePDFReal α (z * c) u = posStablePDFReal α z (u * c ^ (-1 / α)) * c ^ (-1 / α) := by
  have ha : 0 < c ^ (1 / α) := Real.rpow_pos_of_pos hc _
  have hinv : (c ^ (1 / α))⁻¹ = c ^ (-1 / α) := by rw [← Real.rpow_neg hc.le, neg_div]
  rw [posStablePDFReal_eq_charFunDensity (mul_pos hz hc), posStablePDFReal_eq_charFunDensity hz,
    ← posStableMeasure_map_scale_mul hα0 hα1 hz hc, charFunDensity_map_mul_pos _ ha, hinv]
/-- Scale equivariance of the cumulative distribution function of `posStableMeasure`:
for $0 < \alpha < 1$, $z > 0$, and $u \in \mathbb{R}$,
$F_\alpha(u \mid z) = F_\alpha(z^{-1 / \alpha} u \mid 1)$. -/
theorem cdf_posStableMeasure_scale {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (u : ℝ) :
    cdf (posStableMeasure α z) u = cdf (posStableMeasure α 1) (z ^ (-1 / α) * u) := by
  let _ := isProbabilityMeasure_posStableMeasure hα0 hα1 z
  let _ := isProbabilityMeasure_posStableMeasure hα0 hα1 1
  have ha : 0 < z ^ (1 / α) := Real.rpow_pos_of_pos hz _
  have hinv : (z ^ (1 / α))⁻¹ = z ^ (-1 / α) := by rw [← Real.rpow_neg hz.le, neg_div]
  rw [cdf_eq_real, cdf_eq_real, ← posStableMeasure_map_scale hα0 hα1 hz,
    map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1; ext v
  rw [mem_preimage, mem_Iic, mem_Iic, ← hinv, ← le_div_iff₀' ha, div_eq_inv_mul]

/-! ### Pollard's Contour Integral and Infinite Series Representation -/

/-- The $k$-th term of Pollard's inverse-power series for $f_\alpha(u \mid z)$:
$-\pi^{-1} ((-z)^k / k!) \sin(\pi \alpha k) \Gamma(\alpha k + 1) / u^{\alpha k + 1}$. -/
noncomputable def pollardSeriesTerm (α z u : ℝ) (k : ℕ) : ℝ :=
  -(Real.pi)⁻¹ * ((-z) ^ k / (k.factorial : ℝ) * Real.sin (Real.pi * α * k) *
    (Real.Gamma (α * k + 1) / u ^ (α * k + 1)))
lemma pollardSeriesTerm_def (α z u : ℝ) (k : ℕ) :
    pollardSeriesTerm α z u k = -(Real.pi)⁻¹ *
      ((-z) ^ k / (k.factorial : ℝ) * Real.sin (Real.pi * α * k) *
        (Real.Gamma (α * k + 1) / u ^ (α * k + 1))) := rfl
@[simp, grind =]
theorem pollardSeriesTerm_zero (α z u : ℝ) : pollardSeriesTerm α z u 0 = 0 := by
  simp [pollardSeriesTerm_def]

private lemma Gamma_add_le_rpow_mul_Gamma {s α : ℝ} (hs : 0 < s) (hα0 : 0 < α) (hα1 : α < 1) :
    Real.Gamma (s + α) ≤ s ^ α * Real.Gamma s := by
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := s) (t := s + 1) (a := 1 - α) (b := α) hs (by linarith) (by linarith) hα0 (by ring)
  have hGpos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  rw [show (1 - α) * s + α * (s + 1) = s + α by ring, Real.Gamma_add_one hs.ne',
    Real.mul_rpow hs.le hGpos.le] at hconv
  calc Real.Gamma (s + α) ≤ Real.Gamma s ^ (1 - α) * (s ^ α * Real.Gamma s ^ α) := hconv
    _ = s ^ α * (Real.Gamma s ^ (1 - α) * Real.Gamma s ^ α) := by ring
    _ = s ^ α * Real.Gamma s := by
        rw [← Real.rpow_add hGpos, show 1 - α + α = 1 by ring, Real.rpow_one]

/-- Global summability of the unsigned majorant of Pollard's series for all $0 < \alpha < 1$,
$z \in \mathbb{R}$, and $u > 0$. -/
theorem summable_pollardMajorant {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) {u : ℝ} (hu : 0 < u) :
    Summable fun k : ℕ ↦
      |z| ^ k / (k.factorial : ℝ) * (Real.Gamma (α * k + 1) / u ^ (α * k + 1)) := by
  let a : ℕ → ℝ := fun k ↦
    |z| ^ k / (k.factorial : ℝ) * (Real.Gamma (α * k + 1) / u ^ (α * k + 1))
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    dsimp only [a]; have := Real.Gamma_pos_of_pos (by positivity : 0 < α * k + 1); positivity
  have hstep : ∀ k : ℕ, 1 ≤ k → a (k + 1) ≤ (|z| / u ^ α * ((k : ℝ) + 1) ^ (α - 1)) * a k := by
    intro k _
    have hk_le : α * (k : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith
    have hG_le : Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) ≤
        ((k : ℝ) + 1) ^ α * Real.Gamma (α * (k : ℝ) + 1) := by
      rw [show α * ((k + 1 : ℕ) : ℝ) + 1 = (α * (k : ℝ) + 1) + α by push_cast; ring]
      exact (Gamma_add_le_rpow_mul_Gamma (by positivity) hα0 hα1).trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hk_le hα0.le)
          (Real.Gamma_pos_of_pos (by positivity)).le)
    have hrpow_div : ((k : ℝ) + 1) ^ α / ((k : ℝ) + 1) = ((k : ℝ) + 1) ^ (α - 1) := by
      rw [Real.rpow_sub (by positivity), Real.rpow_one]
    have hu_split : u ^ (α * ((k + 1 : ℕ) : ℝ) + 1) = u ^ (α * (k : ℝ) + 1) * u ^ α := by
      rw [← Real.rpow_add hu]; congr 1; push_cast; ring
    dsimp only [a]; rw [hu_split, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    calc |z| ^ k * |z| / (↑(k + 1) * (k.factorial : ℝ)) *
            (Real.Gamma (α * ↑(k + 1) + 1) / (u ^ (α * (k : ℝ) + 1) * u ^ α))
        ≤ |z| ^ k * |z| / (↑(k + 1) * (k.factorial : ℝ)) *
            (((k : ℝ) + 1) ^ α * Real.Gamma (α * (k : ℝ) + 1) /
              (u ^ (α * (k : ℝ) + 1) * u ^ α)) := by gcongr
      _ = (|z| / u ^ α * (((k : ℝ) + 1) ^ α / ((k : ℝ) + 1))) *
            (|z| ^ k / (k.factorial : ℝ) *
              (Real.Gamma (α * (k : ℝ) + 1) / u ^ (α * (k : ℝ) + 1))) := by
          rw [Nat.cast_add, Nat.cast_one]
          have hu1 : u ^ (α * (k : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
          have hu2 : u ^ α ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
          have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
          field_simp [hu1, hu2, hfac, (by positivity : (k : ℝ) + 1 ≠ 0)]
      _ = (|z| / u ^ α * ((k : ℝ) + 1) ^ (α - 1)) * a k := by rw [hrpow_div]
  have htend : Tendsto (fun k : ℕ ↦ |z| / u ^ α * ((k : ℝ) + 1) ^ (α - 1)) atTop (𝓝 0) := by
    have hrp : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (1 - α)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 1 - α)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (α - 1)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hrp).congr fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [← Real.rpow_neg (by positivity), show -(1 - α) = α - 1 by ring]
    simpa only [mul_zero] using hinv.const_mul (|z| / u ^ α)
  have hev : ∀ᶠ k : ℕ in atTop, a (k + 1) ≤ (1 / 2 : ℝ) * a k := by
    filter_upwards [eventually_ge_atTop 1,
      htend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk1 hlt
    exact (hstep k hk1).trans (mul_le_mul_of_nonneg_right hlt (ha_nn k))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hind : ∀ m : ℕ, a (m + N) ≤ a N * (1 / 2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add, pow_succ]
      calc a (m + N + 1) ≤ (1 / 2 : ℝ) * a (m + N) := hN (m + N) (Nat.le_add_left N m)
        _ ≤ (1 / 2 : ℝ) * (a N * (1 / 2 : ℝ) ^ m) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = a N * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) := by ring
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun m ↦ ha_nn (m + N)) hind
    (summable_geometric_two.mul_left (a N))

/-- Absolute summability of Pollard's series for all $0 < \alpha < 1$, $z \in \mathbb{R}$, and
$u > 0$. -/
theorem summable_abs_pollardSeriesTerm {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) {u : ℝ} (hu : 0 < u) :
    Summable fun k : ℕ ↦ |pollardSeriesTerm α z u k| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    ((summable_pollardMajorant hα0 hα1 z hu).mul_left (Real.pi)⁻¹)
  rw [pollardSeriesTerm_def, abs_mul, abs_neg, abs_inv, abs_of_pos Real.pi_pos, abs_mul, abs_mul,
    abs_div, abs_pow, abs_neg, Nat.abs_cast, abs_div,
    abs_of_pos (Real.Gamma_pos_of_pos (by positivity)), abs_of_pos (Real.rpow_pos_of_pos hu _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |z| ^ k / (k.factorial : ℝ) * |Real.sin (Real.pi * α * k)| *
          (Real.Gamma (α * k + 1) / u ^ (α * k + 1))
      ≤ |z| ^ k / (k.factorial : ℝ) * 1 * (Real.Gamma (α * k + 1) / u ^ (α * k + 1)) := by
        gcongr; exact Real.abs_sin_le_one _
    _ = |z| ^ k / (k.factorial : ℝ) * (Real.Gamma (α * k + 1) / u ^ (α * k + 1)) := by ring
/-- Summability of Pollard's series for all $0 < \alpha < 1$, $z \in \mathbb{R}$, and $u > 0$. -/
theorem summable_pollardSeriesTerm {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) {u : ℝ} (hu : 0 < u) :
    Summable (pollardSeriesTerm α z u) :=
  (summable_abs_pollardSeriesTerm hα0 hα1 z hu).of_abs

private lemma cexp_neg_ofReal_mul_I (x : ℝ) :
    Complex.exp (-((x : ℝ) : ℂ) * Complex.I) =
      ((Real.cos x : ℝ) : ℂ) - ((Real.sin x : ℝ) : ℂ) * Complex.I := by
  rw [show -((x : ℝ) : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma sin_nonpos_of_mem_Icc {y : ℝ} (hy1 : -Real.pi / 2 ≤ y) (hy2 : y ≤ 0) :
    Real.sin y ≤ 0 := by
  have hpos : 0 ≤ Real.sin (-y) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  rwa [Real.sin_neg, Left.nonneg_neg_iff] at hpos

private noncomputable def pollardIntegrand (α z u v : ℝ) : ℂ :=
  Complex.exp (-(u : ℂ) * (v : ℂ)) * Complex.exp (-(z : ℂ) *
    (Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) * ((v ^ α : ℝ) : ℂ)))

private lemma norm_pollardIntegrand {α z u v : ℝ} :
    ‖pollardIntegrand α z u v‖ = Real.exp (-(u * v) - z * Real.cos (Real.pi * α) * v ^ α) := by
  dsimp only [pollardIntegrand]
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, cexp_neg_ofReal_mul_I]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
  ring

/-- Half-line Bochner integrability of Pollard's complex Laplace-type integrand on $(0, \infty)$
for $0 < \alpha < 1$, $z \in \mathbb{R}$, and $u > 0$. -/
theorem integrableOn_pollardIntegrand {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ)
    {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun v : ℝ ↦ Complex.exp (-(u : ℂ) * (v : ℂ)) *
      Complex.exp (-(z : ℂ) *
        (Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) * ((v ^ α : ℝ) : ℂ)))) (Ioi 0) := by
  let R : ℝ := max 1 ((2 * |z| / u) ^ (1 / (1 - α)))
  have ha : 0 < u / 2 := half_pos hu
  have hdom : IntegrableOn (fun v : ℝ ↦ Real.exp (|z| * R ^ α) * Real.exp (-(u / 2 * v)))
      (Ioi 0) := by
    have h0 : IntegrableOn (fun v : ℝ ↦ Real.exp (-(u / 2 * v))) (Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine (((integrable_indicator_iff measurableSet_Ioi).mpr
        (integrableOn_exp_neg_Ioi 0)).comp_mul_left' ha.ne').congr (ae_of_all _ fun v ↦ ?_)
      by_cases hv : 0 < v
      · simp [hv, mul_pos ha hv]
      · simp [hv, show ¬ 0 < u / 2 * v from fun h ↦ hv ((mul_pos_iff_of_pos_left ha).mp h)]
    exact h0.const_mul (Real.exp (|z| * R ^ α))
  have hmeas : AEStronglyMeasurable (pollardIntegrand α z u) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Continuous.continuousOn (by fun_prop)).mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun v hv ↦ Or.inl (mem_Ioi.mp hv).ne')))))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 : 0 < v := mem_Ioi.mp hv
  change ‖pollardIntegrand α z u v‖ ≤ Real.exp (|z| * R ^ α) * Real.exp (-(u / 2 * v))
  rw [norm_pollardIntegrand, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hcos : -z * Real.cos (Real.pi * α) * v ^ α ≤ |z| * v ^ α := by
    have habs : |-z * Real.cos (Real.pi * α)| ≤ |z| := by
      rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_cos_le_one _)
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hv0.le α)).trans
      (mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hv0.le α))
  rcases le_or_gt v R with hvR | hvR
  · have hzv := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv0.le hvR hα0.le) (abs_nonneg z)
    linarith [mul_pos ha hv0]
  · have hbase : 2 * |z| / u ≤ v ^ (1 - α) := by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp only [abs_zero, mul_zero, zero_div]; exact Real.rpow_nonneg hv0.le _
      · have hpos : 0 < 2 * |z| / u := by have := abs_pos.mpr hz0; positivity
        have hp := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hvR.le)
          (by linarith : 0 ≤ 1 - α)
        rwa [← Real.rpow_mul hpos.le, one_div_mul_cancel (by linarith : 1 - α ≠ 0),
          Real.rpow_one] at hp
    have hzv : |z| * v ^ α ≤ u / 2 * v := by
      have hm := mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hv0.le α)
      rw [← Real.rpow_add hv0, show 1 - α + α = 1 by ring, Real.rpow_one] at hm
      have hm' := mul_le_mul_of_nonneg_left hm ha.le
      have hsimp : u / 2 * (2 * |z| / u) = |z| := by field_simp [hu.ne']
      rwa [← mul_assoc, hsimp] at hm'
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hRnn : 0 ≤ |z| * R ^ α := by positivity
    linarith

private noncomputable def pollardFourierIntegrand (α z u t : ℝ) : ℂ :=
  Complex.exp (-(t * u * Complex.I)) * Complex.exp (-(z : ℂ) *
    (Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I) * ((t ^ α : ℝ) : ℂ)))

private lemma charFun_posStableMeasure_of_pos {α z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    charFun (posStableMeasure α z) t = Complex.exp (-(z : ℂ) *
      (Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I) * ((t ^ α : ℝ) : ℂ))) := by
  have h2α : 2 * α / 2 = α := by ring
  rw [posStableMeasure_def, stableSubMeasure_def,
    TauCeti.Probability.charFun_stableMeasure ⟨by linarith, by linarith⟩ (by norm_num),
    TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one
      (by linarith) (by linarith),
    stableS1Location_stableSub (by linarith)]
  have habs : |(stableSubScale (2 * α) z : ℝ) * t| ^ (2 * α / 2) =
      z * Real.cos (Real.pi * α / 2) * t ^ α := by
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _), abs_of_pos ht,
      Real.mul_rpow (NNReal.coe_nonneg _) ht.le,
      stableSubScale_rpow (by linarith) (by linarith) hz.le, h2α]
  have hcos_pos : 0 < Real.cos (Real.pi * α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have htan : Real.cos (Real.pi * α / 2) * Real.tan (Real.pi * α / 2) =
      Real.sin (Real.pi * α / 2) := by rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_pos.ne']
  congr 1; rw [habs, Real.sign_of_pos ht, h2α, cexp_neg_ofReal_mul_I]
  simp only [zero_mul, zero_add, one_mul]
  rw [show z * Real.cos (Real.pi * α / 2) * t ^ α * Real.tan (Real.pi * α / 2) =
      z * (Real.cos (Real.pi * α / 2) * Real.tan (Real.pi * α / 2)) * t ^ α by ring, htan]
  push_cast; ring

private lemma posStablePDFReal_eq_re_fourier_Ioi {α z u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    posStablePDFReal α z u =
      (Real.pi)⁻¹ * (∫ t in Ioi (0 : ℝ), pollardFourierIntegrand α z u t).re := by
  let F : ℝ → ℂ := fun t ↦ Complex.exp (-(t * u * Complex.I)) * charFun (posStableMeasure α z) t
  have hcf : Integrable (charFun (posStableMeasure α z)) volume := by
    rw [posStableMeasure_def, stableSubMeasure_def]
    exact TauCeti.Probability.integrable_charFun_stableMeasure _ _
      (stableSubScale_pos (by linarith) (by linarith) hz) _
  have hF_int : Integrable F volume :=
    hcf.norm.mono' (by fun_prop) (ae_of_all _ fun t ↦ by
      dsimp only [F]
      rw [norm_mul, show -(t * u * Complex.I) = ((-(t * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul])
  have hF_neg : ∀ t : ℝ, F (-t) = starRingEnd ℂ (F t) := fun t ↦ by
    dsimp only [F]
    rw [posStableMeasure_def, stableSubMeasure_def,
      TauCeti.Probability.charFun_stableMeasure ⟨by linarith, by linarith⟩ (by norm_num),
      TauCeti.Probability.charFun_stableMeasure ⟨by linarith, by linarith⟩ (by norm_num),
      map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
    congr 1
    · congr 1; simp only [Complex.ofReal_neg, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    · congr 1
      rw [show (stableSubScale (2 * α) z : ℝ) * -t = -((stableSubScale (2 * α) z : ℝ) * t) by ring,
        TauCeti.Probability.stableCharacteristicExponent_neg, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
  have hsplit : (∫ t : ℝ, F t) =
      starRingEnd ℂ (∫ t in Ioi (0 : ℝ), F t) + ∫ t in Ioi (0 : ℝ), F t := by
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ici (0 : ℝ)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ (not_le.mpr hx1) hx2
    have hneg_Ioi : (∫ t in Iic (0 : ℝ), F t) = ∫ t in Ioi (0 : ℝ), F (-t) := by
      simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) F).symm
    rw [← setIntegral_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)),
      setIntegral_union hdisj measurableSet_Ici hF_int.integrableOn hF_int.integrableOn,
      integral_Ici_eq_integral_Ioi, ← integral_Iic_eq_integral_Iio, hneg_Ioi]
    simp_rw [hF_neg]; rw [integral_conj]
  have hIoi_eq : (∫ t in Ioi (0 : ℝ), F t) = ∫ t in Ioi (0 : ℝ), pollardFourierIntegrand α z u t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      dsimp only [F, pollardFourierIntegrand]
      rw [charFun_posStableMeasure_of_pos hα0 hα1 hz (mem_Ioi.mp ht)]
  rw [posStablePDFReal_eq_charFunDensity hz, Measure.charFunDensity_def, hsplit, hIoi_eq,
    Complex.add_re, Complex.conj_re]
  field_simp [Real.pi_ne_zero]; ring

private noncomputable def pollardLogKernel (α z u : ℝ) (w : ℂ) : ℂ :=
  Complex.exp w * Complex.exp (-Complex.I * (u : ℂ) * Complex.exp w -
    (z : ℂ) * Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I + (α : ℂ) * w))

private lemma differentiable_pollardLogKernel (α z u : ℝ) :
    Differentiable ℂ (pollardLogKernel α z u) := by unfold pollardLogKernel; fun_prop

private lemma norm_pollardLogKernel (α z u x y : ℝ) :
    ‖pollardLogKernel α z u ((x : ℂ) + (y : ℂ) * Complex.I)‖ =
      Real.exp x * Real.exp (u * Real.exp x * Real.sin y -
        z * Real.exp (α * x) * Real.cos (Real.pi * α / 2 - α * y)) := by
  dsimp only [pollardLogKernel]
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp,
    show ((x : ℂ) + (y : ℂ) * Complex.I).re = x by simp]
  congr 2
  have hexp1 : Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.exp x * Real.cos y : ℝ) : ℂ) + ((Real.exp x * Real.sin y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]; push_cast; ring
  have hexp2 : Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I +
        (α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ((Real.exp (α * x) * Real.cos (Real.pi * α / 2 - α * y) : ℝ) : ℂ) -
        ((Real.exp (α * x) * Real.sin (Real.pi * α / 2 - α * y) : ℝ) : ℂ) * Complex.I := by
    rw [show -((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I + (α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) =
        ((α * x : ℝ) : ℂ) + -((Real.pi * α / 2 - α * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, cexp_neg_ofReal_mul_I]
    push_cast; ring
  rw [hexp1, hexp2]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.sub_im]
  ring

private lemma pollardLogKernel_top_eq (α z u x : ℝ) :
    pollardLogKernel α z u ((x : ℂ) + (0 : ℝ) * Complex.I) =
      |Real.exp x| • pollardFourierIntegrand α z u (Real.exp x) := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hrpow : Real.exp x ^ α = Real.exp (α * x) := by
    rw [Real.rpow_def_of_pos hexp_pos, Real.log_exp, mul_comm]
  dsimp only [pollardLogKernel, pollardFourierIntegrand]
  rw [Complex.ofReal_zero, zero_mul, add_zero, abs_of_pos hexp_pos, Complex.real_smul,
    ← Complex.ofReal_exp, hrpow, sub_eq_add_neg, Complex.exp_add]
  congr 1; congr 1
  · congr 1; push_cast; ring
  · congr 1; rw [Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]; ring

private lemma pollardLogKernel_bot_eq (α z u x : ℝ) :
    pollardLogKernel α z u ((x : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I) =
      (-Complex.I) * (|Real.exp x| • pollardIntegrand α z u (Real.exp x)) := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hrpow : Real.exp x ^ α = Real.exp (α * x) := by
    rw [Real.rpow_def_of_pos hexp_pos, Real.log_exp, mul_comm]
  have hexp_w : Complex.exp ((x : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I) =
      -Complex.I * (Real.exp x : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp [mul_comm]
  dsimp only [pollardLogKernel, pollardIntegrand]
  rw [hexp_w, abs_of_pos hexp_pos, Complex.real_smul, hrpow, mul_assoc (-Complex.I),
    ← Complex.exp_add]
  congr 1; congr 1; congr 1
  have h1 : -Complex.I * (u : ℂ) * (-Complex.I * (Real.exp x : ℂ)) =
      -(u : ℂ) * (Real.exp x : ℂ) := by
    linear_combination (u : ℂ) * (Real.exp x : ℂ) * Complex.I_sq
  have h2 : -((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I +
        (α : ℂ) * ((x : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I) =
      -((Real.pi * α : ℝ) : ℂ) * Complex.I + ((α * x : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, Complex.exp_add, ← Complex.ofReal_exp, sub_eq_add_neg]; ring

private lemma tendsto_pollardLogKernel_left {α z u : ℝ} (hα0 : 0 < α) (hz : 0 < z) (hu : 0 < u) :
    Tendsto (fun M : ℝ ↦ Complex.I • ∫ y : ℝ in (-Real.pi / 2)..0,
      pollardLogKernel α z u ((-M : ℝ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  rw [show (0 : ℂ) = Complex.I • (0 : ℂ) by simp]
  refine tendsto_const_nhds.smul (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  have hdom : Tendsto (fun M : ℝ ↦ Real.exp (-M) * Real.exp z * (Real.pi / 2)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const
      (Real.exp z)).mul_const (Real.pi / 2)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  rw [norm_norm]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y : ℝ ↦ pollardLogKernel α z u (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    (a := -Real.pi / 2) (b := 0) (C := Real.exp (-M) * Real.exp z) fun y hy ↦ ?_
  · rw [show (0 : ℝ) - (-Real.pi / 2) = Real.pi / 2 by ring,
      abs_of_pos (half_pos Real.pi_pos)] at hle
    simpa only [Complex.ofReal_neg] using hle
  · rw [uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ 0)] at hy; rw [norm_pollardLogKernel]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hterm1 : u * Real.exp (-M) * Real.sin y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sin_nonpos_of_mem_Icc hy.1.le hy.2)
    have hexp_le : Real.exp (α * -M) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hc := (abs_le.mp (Real.abs_cos_le_one (Real.pi * α / 2 - α * y))).1
    have h1 := mul_le_mul_of_nonneg_left (neg_le_neg hc)
      (by positivity : 0 ≤ z * Real.exp (α * -M))
    nlinarith

private lemma tendsto_pollardLogKernel_right {α z u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hu : 0 < u) :
    Tendsto (fun M : ℝ ↦ Complex.I • ∫ y : ℝ in (-Real.pi / 2)..0,
      pollardLogKernel α z u ((M : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  let θ₀ : ℝ := Real.pi * (1 - α) / 4
  have hθ₀_pos : 0 < θ₀ := by dsimp only [θ₀]; nlinarith [Real.pi_pos]
  have hθ₀_lt : θ₀ < Real.pi / 2 := by dsimp only [θ₀]; nlinarith [Real.pi_pos]
  let φ₁ : ℝ := Real.pi * α / 2 + α * θ₀
  have hφ₁_pos : 0 < φ₁ := by dsimp only [φ₁]; positivity
  have hφ₁_lt : φ₁ < Real.pi / 2 := by
    have hdiff : Real.pi / 2 - φ₁ = Real.pi * (1 - α) * (2 - α) / 4 := by dsimp only [φ₁, θ₀]; ring
    have h1 : 0 < 1 - α := by linarith
    have h2 : 0 < 2 - α := by linarith
    have hpos : 0 < Real.pi * (1 - α) * (2 - α) / 4 := by positivity
    linarith
  let c₁ : ℝ := Real.cos φ₁
  have hc₁_pos : 0 < c₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁_lt⟩
  let s₀ : ℝ := Real.sin θ₀
  have hs₀_pos : 0 < s₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  rw [show (0 : ℂ) = Complex.I • ((0 : ℂ) + (0 : ℂ)) by simp]
  refine tendsto_const_nhds.smul ?_
  have hsplit : ∀ M : ℝ,
      (∫ y : ℝ in (-Real.pi / 2)..0, pollardLogKernel α z u ((M : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ y : ℝ in (-Real.pi / 2)..(-θ₀),
          pollardLogKernel α z u ((M : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ y : ℝ in (-θ₀)..0, pollardLogKernel α z u ((M : ℂ) + (y : ℂ) * Complex.I)) := fun M ↦ by
    have hcont : Continuous fun y : ℝ ↦ pollardLogKernel α z u ((M : ℂ) + (y : ℂ) * Complex.I) :=
      (differentiable_pollardLogKernel α z u).continuous.comp (by fun_prop)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  simp_rw [hsplit]; refine Tendsto.add ?_ ?_
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun M : ℝ ↦ (u * s₀ / 2)⁻¹ * ((u * s₀ / 2 * Real.exp M) ^ (1 : ℕ) *
        Real.exp (-(u * s₀ / 2 * Real.exp M))) * (Real.pi / 2 - θ₀)) atTop (𝓝 0) := by
      have hw : Tendsto (fun M : ℝ ↦ u * s₀ / 2 * Real.exp M) atTop atTop :=
        Real.tendsto_exp_atTop.const_mul_atTop' (by positivity)
      simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hw).const_mul
        (u * s₀ / 2)⁻¹).mul_const (Real.pi / 2 - θ₀)
    refine squeeze_zero_norm' ?_ hlim
    have hev_dom : ∀ᶠ M : ℝ in atTop, z * Real.exp (α * M) ≤ u * s₀ / 2 * Real.exp M := by
      have hgrow : Tendsto (fun M : ℝ ↦ Real.exp ((1 - α) * M)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith : 0 < 1 - α))
      filter_upwards [hgrow.eventually_ge_atTop (2 * z / (u * s₀))] with M hM
      have hmul := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u * s₀ / 2 * Real.exp (α * M))
      have hlhs : u * s₀ / 2 * Real.exp (α * M) * (2 * z / (u * s₀)) = z * Real.exp (α * M) := by
        field_simp [hu.ne', hs₀_pos.ne']
      have hrhs : u * s₀ / 2 * Real.exp (α * M) * Real.exp ((1 - α) * M) =
          u * s₀ / 2 * Real.exp M := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith
    filter_upwards [hev_dom] with M hM; rw [norm_norm]
    have hC_eq : Real.exp M * Real.exp (-(u * s₀ / 2 * Real.exp M)) =
        (u * s₀ / 2)⁻¹ * ((u * s₀ / 2 * Real.exp M) ^ (1 : ℕ) *
          Real.exp (-(u * s₀ / 2 * Real.exp M))) := by
      rw [pow_one]; field_simp [hu.ne', hs₀_pos.ne']
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ ↦ pollardLogKernel α z u ((M : ℂ) + (y : ℂ) * Complex.I))
      (a := -Real.pi / 2) (b := -θ₀)
      (C := Real.exp M * Real.exp (-(u * s₀ / 2 * Real.exp M))) fun y hy ↦ ?_
    · rw [hC_eq, show -θ₀ - (-Real.pi / 2) = Real.pi / 2 - θ₀ by ring,
        abs_of_pos (by linarith)] at hle
      exact hle
    · rw [uIoc_of_le (by linarith : -Real.pi / 2 ≤ -θ₀)] at hy; rw [norm_pollardLogKernel]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have hsin_ge : s₀ ≤ Real.sin (-y) :=
        Real.monotoneOn_sin ⟨le_trans (by linarith [Real.pi_pos]) hθ₀_pos.le, hθ₀_lt.le⟩
          ⟨by linarith [hy.2], by linarith [hy.1]⟩ (by linarith [hy.2])
      have hsin_le : Real.sin y ≤ -s₀ := by linarith [Real.sin_neg y]
      have hterm1 := mul_le_mul_of_nonneg_left hsin_le (by positivity : 0 ≤ u * Real.exp M)
      have hc := (abs_le.mp (Real.abs_cos_le_one (Real.pi * α / 2 - α * y))).1
      have hterm2 := mul_le_mul_of_nonneg_left (neg_le_neg hc)
        (by positivity : 0 ≤ z * Real.exp (α * M))
      linarith
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    let n : ℕ := Nat.ceil (1 / α)
    have hnα : 1 ≤ (n : ℝ) * α := (div_le_iff₀ hα0).mp (Nat.le_ceil _)
    have hlim : Tendsto (fun M : ℝ ↦ (z * c₁)⁻¹ ^ n * ((z * c₁ * Real.exp (α * M)) ^ n *
        Real.exp (-(z * c₁ * Real.exp (α * M)))) * θ₀) atTop (𝓝 0) := by
      have hw : Tendsto (fun M : ℝ ↦ z * c₁ * Real.exp (α * M)) atTop atTop :=
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hα0)).const_mul_atTop'
          (by positivity)
      simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hw).const_mul
        ((z * c₁)⁻¹ ^ n)).mul_const θ₀
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM; rw [norm_norm]
    have hexpM_le : Real.exp M ≤ (z * c₁)⁻¹ ^ n * (z * c₁ * Real.exp (α * M)) ^ n := by
      calc Real.exp M ≤ Real.exp ((n : ℝ) * (α * M)) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (Real.exp (α * M)) ^ n := Real.exp_nat_mul _ _
        _ = (z * c₁)⁻¹ ^ n * (z * c₁ * Real.exp (α * M)) ^ n := by
            rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ ↦ pollardLogKernel α z u ((M : ℂ) + (y : ℂ) * Complex.I))
      (a := -θ₀) (b := 0)
      (C := (z * c₁)⁻¹ ^ n * ((z * c₁ * Real.exp (α * M)) ^ n *
        Real.exp (-(z * c₁ * Real.exp (α * M))))) fun y hy ↦ ?_
    · rw [sub_neg_eq_add, zero_add, abs_of_pos hθ₀_pos] at hle; exact hle
    · rw [uIoc_of_le (by linarith : -θ₀ ≤ (0 : ℝ))] at hy; rw [norm_pollardLogKernel]
      have hterm1 : u * Real.exp M * Real.sin y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sin_nonpos_of_mem_Icc (by linarith [hy.1, hθ₀_lt]) hy.2)
      have hle_φ : Real.pi * α / 2 - α * y ≤ φ₁ := by dsimp only [φ₁]; nlinarith [hy.1]
      have hcos_ge : c₁ ≤ Real.cos (Real.pi * α / 2 - α * y) :=
        Real.antitoneOn_cos ⟨by nlinarith [hy.2, Real.pi_pos],
          le_trans hle_φ (by linarith [Real.pi_pos])⟩ ⟨hφ₁_pos.le, by linarith [Real.pi_pos]⟩ hle_φ
      have hterm2 := mul_le_mul_of_nonneg_left hcos_ge (by positivity : 0 ≤ z * Real.exp (α * M))
      calc Real.exp M * Real.exp (u * Real.exp M * Real.sin y -
              z * Real.exp (α * M) * Real.cos (Real.pi * α / 2 - α * y))
          ≤ Real.exp M * Real.exp (-(z * c₁ * Real.exp (α * M))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
        _ ≤ ((z * c₁)⁻¹ ^ n * (z * c₁ * Real.exp (α * M)) ^ n) *
              Real.exp (-(z * c₁ * Real.exp (α * M))) :=
            mul_le_mul_of_nonneg_right hexpM_le (Real.exp_pos _).le
        _ = (z * c₁)⁻¹ ^ n * ((z * c₁ * Real.exp (α * M)) ^ n *
              Real.exp (-(z * c₁ * Real.exp (α * M)))) := by ring

/-- Pollard's Laplace-type contour integral representation of the positive one-sided $\alpha$-stable
density: for $0 < \alpha < 1$, $z > 0$, and $u > 0$,
$$f_\alpha(u \mid z) = \frac{1}{\pi} \mathrm{Im} \int_0^\infty e^{-u v}
e^{-z e^{-i \pi \alpha} v^\alpha}\,dv.$$ -/
theorem posStablePDFReal_eq_pollardIntegral {α z u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hu : 0 < u) :
    posStablePDFReal α z u = (Real.pi)⁻¹ *
      (∫ v in Ioi (0 : ℝ), Complex.exp (-(u : ℂ) * (v : ℂ)) *
        Complex.exp (-(z : ℂ) *
          (Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) * ((v ^ α : ℝ) : ℂ)))).im := by
  have himg : Real.exp '' univ = Ioi (0 : ℝ) := by
    ext r; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Real.exp_pos x, fun hr ↦ ⟨Real.log r, Real.exp_log hr⟩⟩
  have htop_int : Integrable (fun x : ℝ ↦
      pollardLogKernel α z u ((x : ℂ) + (0 : ℝ) * Complex.I)) volume := by
    have hcf : Integrable (charFun (posStableMeasure α z)) volume := by
      rw [posStableMeasure_def, stableSubMeasure_def]
      exact TauCeti.Probability.integrable_charFun_stableMeasure _ _
        (stableSubScale_pos (by linarith) (by linarith) hz) _
    have hF_Ioi : IntegrableOn (pollardFourierIntegrand α z u) (Ioi 0) volume := by
      refine hcf.norm.integrableOn.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        exact (Continuous.continuousOn (by fun_prop)).mul (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (continuousOn_const.mul
            (Complex.continuous_ofReal.comp_continuousOn
              (ContinuousOn.rpow_const continuousOn_id fun v hv ↦ Or.inl (mem_Ioi.mp hv).ne')))))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        dsimp only [pollardFourierIntegrand]
        rw [← charFun_posStableMeasure_of_pos hα0 hα1 hz (mem_Ioi.mp ht), norm_mul,
          show -(t * u * Complex.I) = ((-(t * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
      (pollardFourierIntegrand α z u)).mp (by rw [himg]; exact hF_Ioi)
    rw [integrableOn_univ] at hcov
    exact hcov.congr (ae_of_all _ fun x ↦ (pollardLogKernel_top_eq α z u x).symm)
  have hbot_int : Integrable (fun x : ℝ ↦
      pollardLogKernel α z u ((x : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I)) volume := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
      (pollardIntegrand α z u)).mp (by rw [himg]; exact integrableOn_pollardIntegrand hα0 hα1 z hu)
    rw [integrableOn_univ] at hcov
    exact (hcov.const_mul (-Complex.I)).congr
      (ae_of_all _ fun x ↦ (pollardLogKernel_bot_eq α z u x).symm)
  have hrect : ∀ M : ℝ,
      (∫ x : ℝ in (-M)..M, pollardLogKernel α z u ((x : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I)) -
      (∫ x : ℝ in (-M)..M, pollardLogKernel α z u ((x : ℂ) + (0 : ℝ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in (-Real.pi / 2)..0,
        pollardLogKernel α z u ((M : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ in (-Real.pi / 2)..0,
        pollardLogKernel α z u ((-M : ℝ) + (y : ℂ) * Complex.I)) = 0 := fun M ↦ by
    have hwhole := differentiable_pollardLogKernel α z u
    simpa [neg_div] using Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      (pollardLogKernel α z u) ⟨-M, -Real.pi / 2⟩ ⟨M, 0⟩ ∅ countable_empty
      (fun _ _ ↦ hwhole.continuous.continuousAt.continuousWithinAt) (fun w _ ↦ hwhole w)
  have hbot_tend : Tendsto (fun M : ℝ ↦ ∫ x : ℝ in (-M)..M,
      pollardLogKernel α z u ((x : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I))
      atTop (𝓝 ((-Complex.I) * ∫ v in Ioi (0 : ℝ), pollardIntegrand α z u v)) := by
    have hval : (∫ x : ℝ, pollardLogKernel α z u ((x : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I)) =
        (-Complex.I) * ∫ v in Ioi (0 : ℝ), pollardIntegrand α z u v := by
      rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
        setIntegral_univ, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ pollardLogKernel_bot_eq α z u x)
    rw [← hval]; exact intervalIntegral_tendsto_integral hbot_int tendsto_neg_atTop_atBot tendsto_id
  have htop_tend : Tendsto (fun M : ℝ ↦ ∫ x : ℝ in (-M)..M,
      pollardLogKernel α z u ((x : ℂ) + (0 : ℝ) * Complex.I))
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), pollardFourierIntegrand α z u t)) := by
    have hval : (∫ x : ℝ, pollardLogKernel α z u ((x : ℂ) + (0 : ℝ) * Complex.I)) =
        ∫ t in Ioi (0 : ℝ), pollardFourierIntegrand α z u t := by
      rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
        setIntegral_univ]
      exact integral_congr_ae (ae_of_all _ fun x ↦ pollardLogKernel_top_eq α z u x)
    rw [← hval]; exact intervalIntegral_tendsto_integral htop_int tendsto_neg_atTop_atBot tendsto_id
  have hlim_eq : (-Complex.I) * (∫ v in Ioi (0 : ℝ), pollardIntegrand α z u v) =
      ∫ t in Ioi (0 : ℝ), pollardFourierIntegrand α z u t := by
    have huniq := tendsto_nhds_unique
      (((hbot_tend.sub htop_tend).add (tendsto_pollardLogKernel_right hα0 hα1 hz hu)).sub
        (tendsto_pollardLogKernel_left hα0 hz hu))
      (tendsto_const_nhds.congr fun M ↦ (hrect M).symm)
    simp only [add_zero, sub_zero] at huniq; exact sub_eq_zero.mp huniq
  rw [posStablePDFReal_eq_re_fourier_Ioi hα0 hα1 hz, ← hlim_eq]
  congr 1; simp [pollardIntegrand, Complex.mul_re]

private noncomputable def pollardComplexIntegrandTerm (α z u : ℝ) (k : ℕ) (v : ℝ) : ℂ :=
  ((-z : ℝ) : ℂ) ^ k / (k.factorial : ℂ) *
    Complex.exp (-((Real.pi * α * k : ℝ) : ℂ) * Complex.I) *
    ((Real.exp (-(u * v)) * v ^ (α * k) : ℝ) : ℂ)

private lemma integrableOn_exp_neg_mul_rpow_Ioi {α u : ℝ} (hα0 : 0 < α) (hu : 0 < u) (k : ℕ) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-(u * v)) * v ^ (α * k)) (Ioi 0) := by
  have hpos : 0 < α * (k : ℝ) + 1 := by positivity
  have hscale : IntegrableOn (fun v : ℝ ↦ Real.exp (-u * v) * (u * v) ^ (α * k + 1 - 1)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun w : ℝ ↦ Real.exp (-w) * w ^ (α * k + 1 - 1)) 0 hu).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hpos)).congr_fun
      (fun v _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  refine IntegrableOn.congr_fun (hscale.const_mul (u ^ (-(α * k)))) (fun v hv ↦ ?_)
    measurableSet_Ioi
  have hu_c : u ^ (-(α * k)) * u ^ (α * k) = 1 := by
    rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
  rw [add_sub_cancel_right, Real.mul_rpow hu.le (mem_Ioi.mp hv).le, neg_mul]
  linear_combination Real.exp (-(u * v)) * v ^ (α * k) * hu_c

private lemma integral_exp_neg_mul_rpow_Ioi {α u : ℝ} (hα0 : 0 < α) (hu : 0 < u) (k : ℕ) :
    (∫ v in Ioi (0 : ℝ), Real.exp (-(u * v)) * v ^ (α * k)) =
      Real.Gamma (α * k + 1) / u ^ (α * k + 1) := by
  have hpos : 0 < α * (k : ℝ) + 1 := by positivity
  have hcomm : (∫ v in Ioi (0 : ℝ), Real.exp (-(u * v)) * v ^ (α * k)) =
      ∫ v in Ioi (0 : ℝ), v ^ (α * k + 1 - 1) * Real.exp (-(u * v)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [add_sub_cancel_right, mul_comm]
  rw [hcomm, Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hu, one_div, Real.inv_rpow hu.le]
  field_simp [(Real.rpow_pos_of_pos hu _).ne']

private lemma hasSum_pollardComplexSeries {α u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) (hu : 0 < u) :
    HasSum (fun k : ℕ ↦ ((-z : ℝ) : ℂ) ^ k / (k.factorial : ℂ) *
      Complex.exp (-((Real.pi * α * k : ℝ) : ℂ) * Complex.I) *
      ((∫ v in Ioi (0 : ℝ), Real.exp (-(u * v)) * v ^ (α * k) : ℝ) : ℂ))
      (∫ v in Ioi (0 : ℝ), pollardIntegrand α z u v) := by
  let F : ℕ → ℝ → ℂ := pollardComplexIntegrandTerm α z u
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) := fun k ↦
    (integrableOn_exp_neg_mul_rpow_Ioi hα0 hu k).ofReal.const_mul _
  have hF_norm_int : Summable fun k : ℕ ↦ ∫ v in Ioi (0 : ℝ), ‖F k v‖ := by
    refine (summable_pollardMajorant hα0 hα1 z hu).congr fun k ↦ ?_
    rw [← integral_exp_neg_mul_rpow_Ioi hα0 hu k, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := mem_Ioi.mp hv
    dsimp only [F, pollardComplexIntegrandTerm]
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      Complex.norm_natCast,
      show -((Real.pi * α * k : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi * α * k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hF_norm_int
  have hpt : ∀ v ∈ Ioi (0 : ℝ), ∑' k : ℕ, F k v = pollardIntegrand α z u v := fun v hv ↦ by
    have hv0 : 0 < v := mem_Ioi.mp hv
    set ζ : ℂ := -(z : ℂ) *
      (Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) * ((v ^ α : ℝ) : ℂ))
    have hexp_ser : HasSum (fun k : ℕ ↦ ζ ^ k / (k.factorial : ℂ)) (Complex.exp ζ) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp ζ
    refine ((hexp_ser.mul_left (Complex.exp (-(u : ℂ) * (v : ℂ)))).congr_fun fun k ↦ ?_).tsum_eq
    dsimp only [F, pollardComplexIntegrandTerm, ζ]
    have hexp_k : (Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) ^ k =
        Complex.exp (-((Real.pi * α * k : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hrpow_k : (((v ^ α : ℝ) : ℂ)) ^ k = ((v ^ (α * k) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hv0.le]
    have hexp_uv : Complex.exp (-(u : ℂ) * (v : ℂ)) = ((Real.exp (-(u * v)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, hexp_k, hrpow_k, hexp_uv, Complex.ofReal_mul]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt] at htsum
  refine htsum.congr_fun fun k ↦ ?_
  dsimp only [F, pollardComplexIntegrandTerm]; rw [integral_const_mul]; congr 1
  exact (Complex.ofRealCLM.integral_comp_comm (integrableOn_exp_neg_mul_rpow_Ioi hα0 hu k)).symm

/-- Termwise integral expansion of Pollard's representation for $0 < \alpha < 1$ and $z, u > 0$. -/
theorem posStablePDFReal_eq_pollardIntegralSeries {α z u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hu : 0 < u) :
    posStablePDFReal α z u = (Real.pi)⁻¹ *
      (∑' k : ℕ, ((-z : ℝ) : ℂ) ^ k / (k.factorial : ℂ) *
        Complex.exp (-((Real.pi * α * k : ℝ) : ℂ) * Complex.I) *
        ((∫ v in Ioi (0 : ℝ), Real.exp (-(u * v)) * v ^ (α * k) : ℝ) : ℂ)).im := by
  rw [posStablePDFReal_eq_pollardIntegral hα0 hα1 hz hu,
    show (∫ v in Ioi (0 : ℝ), Complex.exp (-(u : ℂ) * (v : ℂ)) *
        Complex.exp (-(z : ℂ) *
          (Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) * ((v ^ α : ℝ) : ℂ)))) =
      ∫ v in Ioi (0 : ℝ), pollardIntegrand α z u v from rfl,
    ← (hasSum_pollardComplexSeries hα0 hα1 z hu).tsum_eq]

/-- Pollard's infinite series representation in `HasSum` form (indexed from $k = 0$) for
$0 < \alpha < 1$, $z > 0$, and $u > 0$. -/
theorem hasSum_pollardSeries {α z u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hu : 0 < u) :
    HasSum (pollardSeriesTerm α z u) (posStablePDFReal α z u) := by
  have hc := (Complex.imCLM.hasSum (hasSum_pollardComplexSeries hα0 hα1 z hu)).mul_left
    (Real.pi)⁻¹
  rw [Complex.imCLM_apply,
    show (Real.pi)⁻¹ * (∫ v in Ioi (0 : ℝ), pollardIntegrand α z u v).im =
      posStablePDFReal α z u from (posStablePDFReal_eq_pollardIntegral hα0 hα1 hz hu).symm] at hc
  refine hc.congr_fun fun k ↦ ?_
  rw [Complex.imCLM_apply, integral_exp_neg_mul_rpow_Ioi hα0 hu k, pollardSeriesTerm_def]
  have hreal : ((-z : ℝ) : ℂ) ^ k / (k.factorial : ℂ) = (((-z) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) :=
    by rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hreal, cexp_neg_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero]
  ring
/-- Pollard's infinite series representation in `HasSum` form starting at $k = 1$ (`k + 1` for
`k : ℕ`) for $0 < \alpha < 1$, $z > 0$, and $u > 0$. -/
theorem hasSum_pollardSeries_nat_add_one {α z u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hu : 0 < u) :
    HasSum (fun k : ℕ ↦ pollardSeriesTerm α z u (k + 1)) (posStablePDFReal α z u) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_pollardSeries hα0 hα1 hz hu)
  simpa [Finset.sum_range_one, pollardSeriesTerm_zero] using h
/-- Pollard's `tsum` representation indexed from $k = 0$ for $0 < \alpha < 1$ and $z, u > 0$. -/
theorem posStablePDFReal_eq_pollardSeries {α z u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hu : 0 < u) :
    posStablePDFReal α z u = ∑' k : ℕ, pollardSeriesTerm α z u k :=
  (hasSum_pollardSeries hα0 hα1 hz hu).tsum_eq.symm
/-- Pollard's infinite series representation indexed from $k = 1$ for $0 < \alpha < 1$ and
$z, u > 0$:
$$f_\alpha(u \mid z) = -\frac{1}{\pi} \sum_{k=1}^\infty \frac{(-z)^k}{k!} \sin(\pi \alpha k)
\frac{\Gamma(\alpha k + 1)}{u^{\alpha k + 1}}.$$ -/
theorem posStablePDFReal_eq_pollardSeries_nat_add_one {α z u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hu : 0 < u) :
    posStablePDFReal α z u = ∑' k : ℕ, pollardSeriesTerm α z u (k + 1) :=
  (hasSum_pollardSeries_nat_add_one hα0 hα1 hz hu).tsum_eq.symm

/-! ### Closed-Form Lévy Benchmark at $\alpha = 1 / 2$ -/

/-- Strict positivity of the one-sided $(1 / 2)$-stable density on $(0, \infty)$ for $z > 0$. -/
theorem posStablePDFReal_half_pos {z u : ℝ} (hz : 0 < z) (hu : 0 < u) :
    0 < posStablePDFReal (1 / 2) z u :=
  (posStablePDFReal_pos_iff (by norm_num) (by norm_num) hz).mpr hu

/-- Closed-form Lévy density of the positive one-sided $(1 / 2)$-stable distribution for $z > 0$:
$f_{1 / 2}(u \mid z) = \frac{z}{2 \sqrt{\pi}} u^{-3 / 2} e^{-z^2 / (4 u)}$ for $u > 0$, and $0$ for
$u \le 0$. -/
theorem posStablePDFReal_one_half {z : ℝ} (hz : 0 < z) (u : ℝ) :
    posStablePDFReal (1 / 2) z u = if 0 < u then
      z / (2 * √Real.pi) * u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) else 0 := by
  by_cases hu : 0 < u
  · rw [ite_eq_left hu]
    have hscale_coe : (stableSubScale 1 z : ℝ) = z ^ 2 / 2 := by
      rw [stableSubScale_of_pos zero_lt_one (by norm_num) hz,
        show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, div_one,
        Real.rpow_two]
      calc (z * (√2 / 2)) ^ 2 = z ^ 2 * ((√2) ^ 2 / 4) := by ring
        _ = z ^ 2 / 2 := by rw [Real.sq_sqrt zero_le_two]; ring
    have hloc : stableSubLoc 1 z = z ^ 2 / 2 := by
      rw [stableSubLoc_def, hscale_coe, show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring,
        Real.tan_pi_div_four, mul_one]
    have hmeas_eq : posStableMeasure (1 / 2) z = TauCeti.Probability.levyMeasure 0 (z ^ 2 / 2) := by
      rw [posStableMeasure_def, show (2 : ℝ) * (1 / 2) = 1 by norm_num, stableSubMeasure_def,
        show (1 : ℝ) / 2 = 2⁻¹ by norm_num,
        TauCeti.Probability.stableMeasure_one_half_one
          (stableSubScale_pos zero_lt_one (by norm_num) hz),
        hloc, hscale_coe, sub_self]
    have hwd : volume.withDensity (posStablePDF (1 / 2) z) =
        volume.withDensity (TauCeti.Probability.levyPDF 0 (z ^ 2 / 2)) := by
      rw [← posStableMeasure_eq_withDensity (by norm_num) (by norm_num) hz,
        ← TauCeti.Probability.levyMeasure_eq_withDensity, hmeas_eq]
    have haeENN := (withDensity_eq_iff_of_sigmaFinite
      (measurable_posStablePDF (1 / 2) z).aemeasurable
      (TauCeti.Probability.measurable_levyPDF 0 (z ^ 2 / 2)).aemeasurable).mp hwd
    have hae : posStablePDFReal (1 / 2) z =ᵐ[volume.restrict (Ioi 0)]
        TauCeti.Probability.levyPDFReal 0 (z ^ 2 / 2) := by
      filter_upwards [ae_restrict_of_ae haeENN] with x hx
      rw [posStablePDF_def, TauCeti.Probability.levyPDF_eq_ofReal] at hx
      exact (ENNReal.ofReal_eq_ofReal_iff (posStablePDFReal_nonneg _ _ _)
        (TauCeti.Probability.levyPDFReal_nonneg _ _ _)).mp hx
    have hcont1 : ContinuousOn (posStablePDFReal (1 / 2) z) (Ioi 0) :=
      (continuous_posStablePDFReal (1 / 2) z).continuousOn
    have hcont2 : ContinuousOn (TauCeti.Probability.levyPDFReal 0 (z ^ 2 / 2)) (Ioi 0) := by
      refine ContinuousOn.congr ?_ fun x hx ↦ TauCeti.Probability.levyPDFReal_of_lt (mem_Ioi.mp hx)
      have hsub : ContinuousOn (fun x : ℝ ↦ x - 0) (Ioi 0) := continuousOn_id.sub continuousOn_const
      exact (continuousOn_const.mul
        (ContinuousOn.rpow_const hsub fun x hx ↦ Or.inl (by linarith [mem_Ioi.mp hx]))).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.div
          (continuousOn_const.mul hsub) fun x hx ↦ by linarith [mem_Ioi.mp hx]))
    have hpt : posStablePDFReal (1 / 2) z u = TauCeti.Probability.levyPDFReal 0 (z ^ 2 / 2) u := by
      by_contra hne
      let d : ℝ → ℝ := fun x ↦
        posStablePDFReal (1 / 2) z x - TauCeti.Probability.levyPDFReal 0 (z ^ 2 / 2) x
      have hopen : IsOpen (Ioi (0 : ℝ) ∩ {x : ℝ | d x ≠ 0}) := by
        rw [show {x : ℝ | d x ≠ 0} = d ⁻¹' {0}ᶜ by ext; simp]
        exact (hcont1.sub hcont2).isOpen_inter_preimage isOpen_Ioi isClosed_singleton.isOpen_compl
      have hpos := hopen.measure_pos volume ⟨u, hu, sub_ne_zero.mpr hne⟩
      have hnull : volume (Ioi (0 : ℝ) ∩ {x : ℝ | d x ≠ 0}) = 0 := by
        rw [inter_comm, ← Measure.restrict_apply' measurableSet_Ioi]
        exact ae_iff.mp (hae.mono fun _ hx ↦ sub_eq_zero.mpr hx)
      exact hpos.ne' hnull
    rw [hpt, TauCeti.Probability.levyPDFReal_of_lt hu, sub_zero]
    have hsqrt_pi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsq : z ^ 2 / 2 / (2 * Real.pi) = (z / (2 * √Real.pi)) ^ 2 := by
      field_simp [Real.pi_ne_zero, hsqrt_pi.ne']; rw [Real.sq_sqrt Real.pi_pos.le]
    rw [hsq, Real.sqrt_sq (by positivity : 0 ≤ z / (2 * √Real.pi))]
    congr 2; ring
  · rw [ite_eq_right hu]
    exact posStablePDFReal_of_nonpos_right (by norm_num) (by norm_num) z (not_lt.mp hu)

/-- Concrete evaluation of Pollard's series at $\alpha = 1 / 2$ against the closed-form Lévy
density for $z > 0$ and $u > 0$. -/
theorem hasSum_pollardSeries_half {z u : ℝ} (hz : 0 < z) (hu : 0 < u) :
    HasSum (fun k : ℕ ↦ pollardSeriesTerm (1 / 2) z u (k + 1))
      (z / (2 * √Real.pi) * u ^ (-(3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u))) := by
  have h := hasSum_pollardSeries_nat_add_one (α := 1 / 2) (by norm_num) (by norm_num) hz hu
  rwa [posStablePDFReal_one_half hz u, ite_eq_left hu] at h

end Papers.arxiv_2507_06665
