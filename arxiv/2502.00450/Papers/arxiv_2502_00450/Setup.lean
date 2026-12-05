module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Kaplan, Xin Liu, "Confidence
   intervals for intentionally biased estimators", arXiv:2502.00450 (v1),
   https://arxiv.org/abs/2502.00450v1, DOI: https://doi.org/10.1080/07474938.2024.2312288.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Smooth

import PaperLib.Probability.GaussianTail.SzarekWerner
import Mathlib.Topology.Order.IntermediateValue

/-!
# Confidence Intervals for Intentionally Biased Estimators: Setup and Core Coverage Theory

This module formalizes the foundational statistical setup, Gaussian estimator laws, mean squared
error decomposition, confidence intervals $\mathrm{CI}_1$–$\mathrm{CI}_5$, coverage probability
formulas, bias-monotonicity inequalities, equal-MSE trigonometric parameterization, and calibrated
critical values from David M. Kaplan and Xin Liu, *"Confidence intervals for intentionally biased
estimators"* (`arXiv:2502.00450v1`), proved under standard Lean axioms.

## Main declarations

- `stdNormalCdf`, `stdNormalPdf`, `stdNormalQuantile`, `critVal`: standard normal cumulative
  distribution function $\Phi$, density $\phi$, quantile $z_p$, and critical value
  $z_{1 - \alpha / 2}$.
- `stdNormalPdf_add_sub_gt`, `stdNormalPdf_add_sub_le`, `stdNormalCdf_add_sub_gt_of_abs_lt`,
  `stdNormalCdf_add_sub_ge_of_abs_le`: symmetric Gaussian interval-mass decrease under center shift.
- `gaussianLaw`, `mseParam`, `estimatorMse`, `integral_of_hasLaw_gaussianLaw`,
  `variance_of_hasLaw_gaussianLaw`, `estimatorMse_of_hasLaw_gaussianLaw`: Gaussian estimator laws
  $\mathcal{N}(\theta + b, s^2)$ and the exact bridge $\mathbb{E}[(X - \theta)^2] = b^2 + s^2$.
- `ciSymmetric`, `ci1`, `ci2`, `ci3`, `ci4`, `coverageProbFormula`,
  `measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw`,
  `measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw_zero_se`,
  `measureReal_mem_ci1_of_hasLaw_gaussianLaw`, `measureReal_mem_ci3_lt_of_hasLaw_gaussianLaw`,
  `measureReal_add_bias_mem_ci4_of_hasLaw_gaussianLaw`,
  `measureReal_mem_ci4_lt_of_hasLaw_gaussianLaw`: two-sided confidence intervals, exact coverage of
  $\mathrm{CI}_1$, undercoverage of $\mathrm{CI}_3$ and $\mathrm{CI}_4$, and the $s_2 = 0$ boundary.
- `coverageProbFormula_lt_of_abs_lt`, `coverageProbFormula_le_of_abs_le`,
  `measureReal_mem_ciSymmetric_gt_of_abs_bias_lt`,
  `measureReal_mem_ciSymmetric_ge_of_abs_bias_le`: strict and weak coverage increase as bias
  magnitude decreases at fixed standard error.
- `equalMseBias`, `equalMseSe`, `cp`, `calibratedCritVal`, `tildeZ`, `ci5`: equal-MSE
  parameterization $(b_2, s_2) = (s_1 \sin t, s_1 \cos t)$, normalized coverage probability
  $\mathrm{CP}(t, z)$, calibrated critical value $\tilde{z}_{1 - \alpha / 2}$, and $\mathrm{CI}_5$.

## Source correspondence

`Kaplan_Liu_2024_CI_AM_arXiv.tex` (`arXiv:2502.00450v1`):
- `\label{sec:intro}` (lines 368–371): `stdNormalCdf`, `stdNormalPdf`, `stdNormalQuantile`,
  `critVal`, and their analytic properties.
- `\label{sec:setup-dist}`,
  `\label{eqn:equal-MSE}` (Section 2.1, lines 399–418): `gaussianLaw`, `mseParam`, `estimatorMse`,
  `integral_of_hasLaw_gaussianLaw`, `bias_of_hasLaw_gaussianLaw`, `variance_of_hasLaw_gaussianLaw`,
  `estimatorMse_of_hasLaw_gaussianLaw`.
- `\label{sec:setup-CIs}`, `\label{eqn:CI2-CP-b2}` (Section 2.2, lines 449–477,
  and Section 3, lines 553–601): `ciSymmetric`, `ci1`, `ci2`, `ci3`, `ci4`,
  `volume_real_ciSymmetric`, `volume_real_ci1_eq_volume_real_ci2`, `coverageProbFormula`,
  `measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw`,
  `measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw_zero_se`,
  `measureReal_mem_ci2_of_hasLaw_gaussianLaw_zero_se`,
  `measureReal_mem_ci1_of_hasLaw_gaussianLaw`, `measureReal_mem_ci3_lt_of_hasLaw_gaussianLaw`,
  `measureReal_add_bias_mem_ci4_of_hasLaw_gaussianLaw`,
  `measureReal_mem_ci4_lt_of_hasLaw_gaussianLaw`.
- `\label{eqn:sin-cos}`, `\label{eqn:CI2-CP-t}` (Section 3, lines 566–636): `equalMseBias`,
  `equalMseSe`, `mseParam_equalMse`, `cp`, `cp_eq_div`, `cp_neg`, `cp_zero`, `cp_zero_critVal`,
  `cp_zero_right`, `coverageProbFormula_equalMse`, `coverageProbFormula_eq_cp_arccos`.
- `\label{res:lower-bias-higher-CP}` (Section 4, Lemma 3, lines 708–757):
  `coverageProbFormula_lt_of_abs_lt`, `coverageProbFormula_le_of_abs_le`,
  `measureReal_mem_ciSymmetric_gt_of_abs_bias_lt`, `measureReal_mem_ciSymmetric_ge_of_abs_bias_le`.
- `\label{eqn:CI5}`, `\label{eqn:CI5-CP-even}` (Section 5.1, lines 784–839):
  `stdNormalCdf_sub_neg_even`, `coverageProbFormula_neg_bias`, `hasDerivAt_cp_z`,
  `strictMono_cp_z`, `continuous_cp_z`, `tendsto_cp_atTop`, `existsUnique_cp_eq`,
  `calibratedCritVal`, `calibratedCritVal_pos`, `cp_calibratedCritVal`, `calibratedCritVal_eq_iff`,
  `calibratedCritVal_lt_iff`, `le_calibratedCritVal_iff`, `calibratedCritVal_zero`, `tildeZ`, `ci5`.
- `\label{res:shift-in}`, `\label{eqn:phi-ineq}` (Appendix A, Lemma 7, lines 1301–1345):
  `stdNormalPdf_add_sub_gt`, `stdNormalPdf_add_sub_gt_of_add_pos`, `stdNormalPdf_add_sub_le`,
  `stdNormalCdf_add_sub_gt_of_abs_lt`, `stdNormalCdf_add_sub_ge_of_abs_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal

namespace Papers.arxiv_2502_00450

/-! ### Section 1: Standard Normal CDF, PDF, Quantile, and Two-Sided Critical Value -/

/-- The cumulative distribution function $\Phi(x)$ of the standard normal distribution
$\mathcal{N}(0, 1)$. -/
def stdNormalCdf (x : ℝ) : ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Defining formula for `stdNormalCdf`. -/
theorem stdNormalCdf_def (x : ℝ) :
    stdNormalCdf x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by rfl

/-- At the origin, the standard normal cumulative distribution function takes the value $1 / 2$. -/
@[simp, grind =]
theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- Reflection symmetry of the standard normal cumulative distribution function:
$\Phi(-x) = 1 - \Phi(x)$. -/
theorem stdNormalCdf_neg (x : ℝ) : stdNormalCdf (-x) = 1 - stdNormalCdf x :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- The standard normal cumulative distribution function is strictly positive on $\mathbb{R}$. -/
theorem stdNormalCdf_pos (x : ℝ) : 0 < stdNormalCdf x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- The standard normal cumulative distribution function is strictly bounded above by $1$. -/
theorem stdNormalCdf_lt_one (x : ℝ) : stdNormalCdf x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- The standard normal cumulative distribution function is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_stdNormalCdf : StrictMono stdNormalCdf :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- The standard normal cumulative distribution function is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_stdNormalCdf : Continuous stdNormalCdf :=
  (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 1) one_ne_zero).continuous

/-- The standard normal cumulative distribution function tends to $1$ at $+\infty$. -/
theorem tendsto_stdNormalCdf_atTop : Tendsto stdNormalCdf atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)

/-- The standard normal cumulative distribution function tends to $0$ at $-\infty$. -/
theorem tendsto_stdNormalCdf_atBot : Tendsto stdNormalCdf atBot (𝓝 0) :=
  ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)

/-- The probability density function $\phi(x)$ of the standard normal distribution
$\mathcal{N}(0, 1)$. -/
def stdNormalPdf (x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 x

/-- Defining formula for `stdNormalPdf`. -/
theorem stdNormalPdf_def (x : ℝ) : stdNormalPdf x = ProbabilityTheory.gaussianPDFReal 0 1 x := by
  rfl

/-- Explicit exponential formula $\phi(x) = (2\pi)^{-1/2} \exp(-x^2 / 2)$ for the standard normal
density. -/
theorem stdNormalPdf_eq (x : ℝ) :
    stdNormalPdf x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
  TauCeti.Probability.gaussianPDFReal_zero_one x

/-- The standard normal density is strictly positive at every real point. -/
theorem stdNormalPdf_pos (x : ℝ) : 0 < stdNormalPdf x :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero

/-- The standard normal density is an even function: $\phi(-x) = \phi(x)$. -/
@[simp, grind =]
theorem stdNormalPdf_neg (x : ℝ) : stdNormalPdf (-x) = stdNormalPdf x :=
  TauCeti.Probability.gaussianPDFReal_zero_neg 1 x

/-- The standard normal cumulative distribution function $\Phi$ has derivative $\phi(x)$ at every
$x \in \mathbb{R}$. -/
theorem hasDerivAt_stdNormalCdf (x : ℝ) : HasDerivAt stdNormalCdf (stdNormalPdf x) x :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

/-- Comparison of standard normal density values in terms of absolute values:
$\phi(x) < \phi(y)$ if and only if $|y| < |x|$. -/
theorem stdNormalPdf_lt_stdNormalPdf_iff {x y : ℝ} :
    stdNormalPdf x < stdNormalPdf y ↔ |y| < |x| := by
  have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  rw [stdNormalPdf_eq, stdNormalPdf_eq, mul_lt_mul_iff_right₀ hc, Real.exp_lt_exp,
    neg_lt_neg_iff, div_lt_div_iff_of_pos_right two_pos, sq_lt_sq]

/-- Weak comparison of standard normal density values in terms of absolute values:
$\phi(x) \le \phi(y)$ if and only if $|y| \le |x|$. -/
theorem stdNormalPdf_le_stdNormalPdf_iff {x y : ℝ} :
    stdNormalPdf x ≤ stdNormalPdf y ↔ |y| ≤ |x| := by
  rw [← not_lt, stdNormalPdf_lt_stdNormalPdf_iff, not_lt]

/-- The standard normal density is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_stdNormalPdf_Ici : StrictAntiOn stdNormalPdf (Set.Ici 0) := by
  intro x hx y hy hxy
  rwa [stdNormalPdf_lt_stdNormalPdf_iff, abs_of_nonneg hx, abs_of_nonneg hy]

/-- The $p$-quantile function $z_p = \Phi^{-1}(p)$ of the standard normal distribution
$\mathcal{N}(0, 1)$. -/
def stdNormalQuantile (p : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).quantile p

/-- Defining formula for `stdNormalQuantile`. -/
theorem stdNormalQuantile_def (p : ℝ) :
    stdNormalQuantile p = (ProbabilityTheory.gaussianReal 0 1).quantile p := by rfl

/-- The median ($1/2$-quantile) of the standard normal distribution is $0$. -/
@[grind =]
theorem stdNormalQuantile_half : stdNormalQuantile (1 / 2) = 0 :=
  ProbabilityTheory.quantile_gaussianReal_zero_one_half

/-- Antisymmetry of the standard normal quantile about $p = 1 / 2$:
$z_{1 - p} = -z_p$ for all $p \in (0, 1)$. -/
theorem stdNormalQuantile_one_sub {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    stdNormalQuantile (1 - p) = -stdNormalQuantile p :=
  ProbabilityTheory.quantile_gaussianReal_zero_one_one_sub hp

/-- The standard normal cumulative distribution function is a left inverse to `stdNormalQuantile` on
$(0, 1)$: $\Phi(z_p) = p$. -/
@[simp, grind =]
theorem stdNormalCdf_stdNormalQuantile {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    stdNormalCdf (stdNormalQuantile p) = p := by
  have hq := ProbabilityTheory.gaussianQ_quantile_gaussianReal hp
  rw [ProbabilityTheory.gaussianQ_eq_one_sub_cdf] at hq
  change 1 - stdNormalCdf (stdNormalQuantile p) = 1 - p at hq
  linarith

/-- The standard normal quantile function is a left inverse to `stdNormalCdf` on $\mathbb{R}$:
$z_{\Phi(x)} = x$. -/
@[simp, grind =]
theorem stdNormalQuantile_stdNormalCdf (x : ℝ) : stdNormalQuantile (stdNormalCdf x) = x :=
  strictMono_stdNormalCdf.injective
    (stdNormalCdf_stdNormalQuantile ⟨stdNormalCdf_pos x, stdNormalCdf_lt_one x⟩)

/-- Galois connection upper bound between `stdNormalQuantile` and `stdNormalCdf` for
$p \in (0, 1)$: $z_p < x \leftrightarrow p < \Phi(x)$. -/
theorem stdNormalQuantile_lt_iff {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (x : ℝ) :
    stdNormalQuantile p < x ↔ p < stdNormalCdf x := by
  rw [← strictMono_stdNormalCdf.lt_iff_lt, stdNormalCdf_stdNormalQuantile hp]

/-- Galois connection lower bound between `stdNormalQuantile` and `stdNormalCdf` for
$p \in (0, 1)$: $x < z_p \leftrightarrow \Phi(x) < p$. -/
theorem lt_stdNormalQuantile_iff {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (x : ℝ) :
    x < stdNormalQuantile p ↔ stdNormalCdf x < p := by
  rw [← strictMono_stdNormalCdf.lt_iff_lt, stdNormalCdf_stdNormalQuantile hp]

/-- The standard normal quantile function is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_stdNormalQuantile : StrictMonoOn stdNormalQuantile (Set.Ioo 0 1) := by
  intro p hp q hq hpq
  rwa [stdNormalQuantile_lt_iff hp, stdNormalCdf_stdNormalQuantile hq]

/-- For $p \in (1 / 2, 1)$, the standard normal quantile $z_p$ is strictly positive. -/
theorem stdNormalQuantile_pos {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2) 1) : 0 < stdNormalQuantile p := by
  rw [← stdNormalQuantile_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by linarith [hp.1], hp.2⟩ hp.1

/-- The standard two-sided normal critical value $z_{1 - \alpha / 2}$ at significance level
$\alpha$. -/
def critVal (α : ℝ) : ℝ := stdNormalQuantile (1 - α / 2)

/-- Defining formula for `critVal`. -/
theorem critVal_def (α : ℝ) : critVal α = stdNormalQuantile (1 - α / 2) := by rfl

/-- For $\alpha \in (0, 1)$, the critical value $z_{1 - \alpha / 2}$ is strictly positive. -/
theorem critVal_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : 0 < critVal α :=
  stdNormalQuantile_pos ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- Evaluating the standard normal CDF at $z_{1 - \alpha / 2}$ gives $1 - \alpha / 2$ for
$\alpha \in (0, 1)$. -/
@[simp, grind =]
theorem stdNormalCdf_critVal {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    stdNormalCdf (critVal α) = 1 - α / 2 :=
  stdNormalCdf_stdNormalQuantile ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- Evaluating the standard normal CDF at $-z_{1 - \alpha / 2}$ gives $\alpha / 2$ for
$\alpha \in (0, 1)$. -/
@[simp, grind =]
theorem stdNormalCdf_neg_critVal {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    stdNormalCdf (-critVal α) = α / 2 := by
  rw [stdNormalCdf_neg, stdNormalCdf_critVal hα]; ring

/-- The standard normal mass of $[-z_{1 - \alpha / 2}, z_{1 - \alpha / 2}]$ equals the nominal
confidence level $1 - \alpha$ for $\alpha \in (0, 1)$. -/
theorem stdNormalCdf_critVal_sub_neg {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    stdNormalCdf (critVal α) - stdNormalCdf (-critVal α) = 1 - α := by
  rw [stdNormalCdf_critVal hα, stdNormalCdf_neg_critVal hα]; ring

/-! ### Appendix Lemma 7: Symmetric Gaussian Interval Shift Inequality -/

/-- Strict pointwise density inequality $\phi(x + a + d) < \phi(x + a - d)$ whenever $x + a > 0$
and $d > 0$. -/
theorem stdNormalPdf_add_sub_gt_of_add_pos {x a d : ℝ} (hxa : 0 < x + a) (hd : 0 < d) :
    stdNormalPdf (x + a + d) < stdNormalPdf (x + a - d) := by
  rw [stdNormalPdf_lt_stdNormalPdf_iff, ← sq_lt_sq]; nlinarith

/-- Strict pointwise density inequality $\phi(x + a + d) < \phi(x + a - d)$ on the interior
$x > 0$ with $a \ge 0$ and $d > 0$. -/
theorem stdNormalPdf_add_sub_gt {x a d : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hd : 0 < d) :
    stdNormalPdf (x + a + d) < stdNormalPdf (x + a - d) :=
  stdNormalPdf_add_sub_gt_of_add_pos (by linarith) hd

/-- Weak pointwise density inequality $\phi(x + a + d) \le \phi(x + a - d)$ for $x \ge 0$,
$a \ge 0$, and $d \ge 0$. -/
theorem stdNormalPdf_add_sub_le {x a d : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    stdNormalPdf (x + a + d) ≤ stdNormalPdf (x + a - d) := by
  rw [stdNormalPdf_le_stdNormalPdf_iff, ← sq_le_sq]; nlinarith

/-- Evenness of the symmetric standard normal interval probability
$a \mapsto \Phi(z - a) - \Phi(-z - a)$. -/
theorem stdNormalCdf_sub_neg_even (a z : ℝ) :
    stdNormalCdf (z - (-a)) - stdNormalCdf (-z - (-a)) =
      stdNormalCdf (z - a) - stdNormalCdf (-z - a) := by
  rw [show z - -a = -(-z - a) by ring, show -z - -a = -(z - a) by ring,
    stdNormalCdf_neg, stdNormalCdf_neg]
  ring

private lemma stdNormalCdf_add_sub_abs (u d : ℝ) :
    stdNormalCdf (|u| + d) - stdNormalCdf (|u| - d) =
      stdNormalCdf (u + d) - stdNormalCdf (u - d) := by
  rcases abs_choice u with h | h
  · rw [h]
  · rw [h, show -u + d = -(u - d) by ring, show -u - d = -(u + d) by ring,
      stdNormalCdf_neg, stdNormalCdf_neg]
    ring

/-- Shifting a symmetric interval of positive half-width $d > 0$ closer to the origin strictly
increases its standard normal probability: for $|a| < |b|$ and $d > 0$,
$\Phi(b + d) - \Phi(b - d) < \Phi(a + d) - \Phi(a - d)$. -/
theorem stdNormalCdf_add_sub_gt_of_abs_lt {a b d : ℝ} (hab : |a| < |b|) (hd : 0 < d) :
    stdNormalCdf (b + d) - stdNormalCdf (b - d) <
      stdNormalCdf (a + d) - stdNormalCdf (a - d) := by
  let g : ℝ → ℝ := fun u ↦ stdNormalCdf (u + d) - stdNormalCdf (u - d)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (stdNormalPdf (u + d) - stdNormalPdf (u - d)) u := fun u ↦
    (((hasDerivAt_stdNormalCdf (u + d)).comp u ((hasDerivAt_id u).add_const d)).congr_deriv
      (mul_one _)).sub
    (((hasDerivAt_stdNormalCdf (u - d)).comp u ((hasDerivAt_id u).sub_const d)).congr_deriv
      (mul_one _))
  have hanti : StrictAntiOn g (Set.Ici 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
      (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hg_deriv u).hasDerivWithinAt) fun u hu ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hpdf := stdNormalPdf_add_sub_gt hu (le_refl (0 : ℝ)) hd
    simp only [add_zero] at hpdf
    exact sub_neg.mpr hpdf
  rw [← stdNormalCdf_add_sub_abs a d, ← stdNormalCdf_add_sub_abs b d]
  exact hanti (abs_nonneg a) (abs_nonneg b) hab

/-- Shifting a symmetric interval of nonnegative half-width $d \ge 0$ closer to the origin weakly
increases its standard normal probability: for $|a| \le |b|$ and $d \ge 0$,
$\Phi(b + d) - \Phi(b - d) \le \Phi(a + d) - \Phi(a - d)$. -/
theorem stdNormalCdf_add_sub_ge_of_abs_le {a b d : ℝ} (hab : |a| ≤ |b|) (hd : 0 ≤ d) :
    stdNormalCdf (b + d) - stdNormalCdf (b - d) ≤
      stdNormalCdf (a + d) - stdNormalCdf (a - d) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp
  · rcases eq_or_lt_of_le hab with hab_eq | hab_lt
    · rw [← stdNormalCdf_add_sub_abs a d, ← stdNormalCdf_add_sub_abs b d, hab_eq]
    · exact (stdNormalCdf_add_sub_gt_of_abs_lt hab_lt hd_pos).le

/-! ### Section 2.1: Estimators, Distributions, and Mean Squared Error -/

/-- The univariate normal distribution $\mathcal{N}(\mu, s^2)$ parameterized by mean $\mu$ and
standard error $s \in \mathbb{R}$. When $s = 0$, this is the Dirac mass at $\mu$. -/
def gaussianLaw (μ s : ℝ) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal μ ⟨s ^ 2, sq_nonneg s⟩

/-- Defining formula for `gaussianLaw`. -/
theorem gaussianLaw_def (μ s : ℝ) :
    gaussianLaw μ s = ProbabilityTheory.gaussianReal μ ⟨s ^ 2, sq_nonneg s⟩ := by rfl

private lemma gaussianLaw_eq_toNNReal (μ s : ℝ) :
    gaussianLaw μ s = ProbabilityTheory.gaussianReal μ (s ^ 2).toNNReal := by
  rw [gaussianLaw_def]; congr 1; ext; exact (Real.coe_toNNReal (s ^ 2) (sq_nonneg s)).symm

/-- Every univariate Gaussian law `gaussianLaw μ s` is a probability measure. -/
instance instIsProbabilityMeasureGaussianLaw (μ s : ℝ) :
    IsProbabilityMeasure (gaussianLaw μ s) := by
  rw [gaussianLaw_eq_toNNReal]; infer_instance

/-- The parametric mean squared error $b^2 + s^2$ of an estimator with bias $b$ and standard error
$s$. -/
def mseParam (b s : ℝ) : ℝ := b ^ 2 + s ^ 2

/-- Defining formula for `mseParam`. -/
theorem mseParam_def (b s : ℝ) : mseParam b s = b ^ 2 + s ^ 2 := by rfl

/-- An unbiased estimator ($b = 0$) with standard error $s$ has parametric MSE $s^2$. -/
@[simp, grind =]
theorem mseParam_zero_bias (s : ℝ) : mseParam 0 s = s ^ 2 := by simp [mseParam]

/-- The parametric mean squared error $b^2 + s^2$ is nonnegative. -/
theorem mseParam_nonneg (b s : ℝ) : 0 ≤ mseParam b s := add_nonneg (sq_nonneg b) (sq_nonneg s)

/-- The mean squared error $\mathrm{MSE}(X) = \int (X(\omega) - \theta)^2\,\mathrm{d}P(\omega)$ of
an estimator $X : \Omega \to \mathbb{R}$ for $\theta \in \mathbb{R}$ under $P$. -/
def estimatorMse {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (X : Ω → ℝ)
    (θ : ℝ) : ℝ := ∫ ω, (X ω - θ) ^ 2 ∂P

/-- Defining integral formula for `estimatorMse`. -/
theorem estimatorMse_def {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (X : Ω → ℝ) (θ : ℝ) : estimatorMse P X θ = ∫ ω, (X ω - θ) ^ 2 ∂P := by rfl

/-- If $X \sim \mathcal{N}(\theta + b, s^2)$ under $P$, its expectation is $\theta + b$. -/
theorem integral_of_hasLaw_gaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → ℝ} {θ b s : ℝ}
    (hX : ProbabilityTheory.HasLaw X (gaussianLaw (θ + b) s) P) :
    ∫ ω, X ω ∂P = θ + b := by
  rw [hX.integral_eq, gaussianLaw_eq_toNNReal, ProbabilityTheory.integral_id_gaussianReal]

/-- If $X \sim \mathcal{N}(\theta + b, s^2)$ under $P$, its bias $\mathbb{E}[X] - \theta$ is $b$. -/
theorem bias_of_hasLaw_gaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → ℝ} {θ b s : ℝ}
    (hX : ProbabilityTheory.HasLaw X (gaussianLaw (θ + b) s) P) :
    (∫ ω, X ω ∂P) - θ = b := by
  rw [integral_of_hasLaw_gaussianLaw hX, add_sub_cancel_left]

/-- If $X \sim \mathcal{N}(\theta + b, s^2)$ under $P$, its variance $\mathrm{Var}[X; P]$ is
$s^2$. -/
theorem variance_of_hasLaw_gaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → ℝ} {θ b s : ℝ}
    (hX : ProbabilityTheory.HasLaw X (gaussianLaw (θ + b) s) P) :
    ProbabilityTheory.variance X P = s ^ 2 := by
  rw [hX.variance_eq, gaussianLaw_eq_toNNReal, ProbabilityTheory.variance_id_gaussianReal,
    Real.coe_toNNReal (s ^ 2) (sq_nonneg s)]

/-- Bias-variance decomposition of the mean squared error: if $X \sim \mathcal{N}(\theta + b, s^2)$
under $P$, then $\mathrm{MSE}(X) = \int (X - \theta)^2\,\mathrm{d}P = b^2 + s^2$. -/
theorem estimatorMse_of_hasLaw_gaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → ℝ} {θ b s : ℝ}
    (hX : ProbabilityTheory.HasLaw X (gaussianLaw (θ + b) s) P) :
    estimatorMse P X θ = mseParam b s := by
  have hY : ProbabilityTheory.HasLaw (fun ω ↦ X ω - θ) (gaussianLaw (0 + b) s) P := by
    rw [gaussianLaw_eq_toNNReal] at hX ⊢
    rw [zero_add, ← add_sub_cancel_left θ b]
    exact ProbabilityTheory.gaussianReal_sub_const hX θ
  have := hY.isProbabilityMeasure
  have hY_Lp : MemLp (fun ω ↦ X ω - θ) 2 P := by
    rw [gaussianLaw_eq_toNNReal] at hY
    exact hY.memLp (ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  have hvar := ProbabilityTheory.variance_eq_sub hY_Lp
  rw [variance_of_hasLaw_gaussianLaw hY, integral_of_hasLaw_gaussianLaw hY, zero_add] at hvar
  simp only [Pi.pow_apply] at hvar
  rw [estimatorMse_def, mseParam_def]; linarith

/-! ### Section 2.2: Two-Sided Confidence Intervals and Coverage Probability -/

/-- A two-sided symmetric confidence interval $[c - z \cdot \mathrm{se},\, c + z \cdot \mathrm{se}]$
centered at $c$ with standard error $\mathrm{se}$ and critical value $z$. -/
def ciSymmetric (center se z : ℝ) : Set ℝ := Set.Icc (center - z * se) (center + z * se)

/-- Defining interval formula for `ciSymmetric`. -/
theorem ciSymmetric_def (center se z : ℝ) :
    ciSymmetric center se z = Set.Icc (center - z * se) (center + z * se) := by rfl

/-- Membership characterization for `ciSymmetric`. -/
@[simp, grind =]
theorem mem_ciSymmetric_iff {θ center se z : ℝ} :
    θ ∈ ciSymmetric center se z ↔ center - z * se ≤ θ ∧ θ ≤ center + z * se := Set.mem_Icc

/-- Dual membership characterization:
$\theta \in [c - z \cdot \mathrm{se}, c + z \cdot \mathrm{se}] \leftrightarrow
c \in [\theta - z \cdot \mathrm{se}, \theta + z \cdot \mathrm{se}]$. -/
theorem mem_ciSymmetric_comm {θ center se z : ℝ} :
    θ ∈ ciSymmetric center se z ↔ center ∈ Set.Icc (θ - z * se) (θ + z * se) := by
  rw [mem_ciSymmetric_iff, Set.mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A symmetric confidence interval with $\mathrm{se} \ge 0$ and $z \ge 0$ is nonempty. -/
theorem ciSymmetric_nonempty {center se z : ℝ} (hse : 0 ≤ se) (hz : 0 ≤ z) :
    (ciSymmetric center se z).Nonempty := by
  rw [ciSymmetric_def, Set.nonempty_Icc]; linarith [mul_nonneg hz hse]

/-- The Lebesgue length (`volume.real`) of $[c - z \cdot \mathrm{se}, c + z \cdot \mathrm{se}]$
with $\mathrm{se} \ge 0$ and $z \ge 0$ is $2 z \cdot \mathrm{se}$. -/
theorem volume_real_ciSymmetric {center se z : ℝ} (hse : 0 ≤ se) (hz : 0 ≤ z) :
    MeasureTheory.volume.real (ciSymmetric center se z) = 2 * z * se := by
  have hle : center - z * se ≤ center + z * se := by linarith [mul_nonneg hz hse]
  rw [ciSymmetric_def, Real.volume_real_Icc_of_le hle]; ring

/-- The benchmark confidence interval $\mathrm{CI}_1 = \hat\theta_1 \pm z_{1 - \alpha / 2} s_1$
centered at the unbiased estimator $\hat\theta_1$ using its own standard error $s_1$. -/
def ci1 (θHat₁ s₁ α : ℝ) : Set ℝ := ciSymmetric θHat₁ s₁ (critVal α)

/-- Defining formula for `ci1`. -/
theorem ci1_def (θHat₁ s₁ α : ℝ) : ci1 θHat₁ s₁ α = ciSymmetric θHat₁ s₁ (critVal α) := by rfl

/-- The proposed confidence interval $\mathrm{CI}_2 = \hat\theta_2 \pm z_{1 - \alpha / 2} s_1$
centered at the biased estimator $\hat\theta_2$ using the unbiased estimator's standard error
$s_1$. -/
def ci2 (θHat₂ s₁ α : ℝ) : Set ℝ := ciSymmetric θHat₂ s₁ (critVal α)

/-- Defining formula for `ci2`. -/
theorem ci2_def (θHat₂ s₁ α : ℝ) : ci2 θHat₂ s₁ α = ciSymmetric θHat₂ s₁ (critVal α) := by rfl

/-- The auxiliary confidence interval $\mathrm{CI}_3 = \hat\theta_1 \pm z_{1 - \alpha / 2} s_2$
centered at the unbiased estimator $\hat\theta_1$ using the biased estimator's standard error
$s_2$. -/
def ci3 (θHat₁ s₂ α : ℝ) : Set ℝ := ciSymmetric θHat₁ s₂ (critVal α)

/-- Defining formula for `ci3`. -/
theorem ci3_def (θHat₁ s₂ α : ℝ) : ci3 θHat₁ s₂ α = ciSymmetric θHat₁ s₂ (critVal α) := by rfl

/-- The naive confidence interval $\mathrm{CI}_4 = \hat\theta_2 \pm z_{1 - \alpha / 2} s_2$
centered at the biased estimator $\hat\theta_2$ using its own standard error $s_2$. -/
def ci4 (θHat₂ s₂ α : ℝ) : Set ℝ := ciSymmetric θHat₂ s₂ (critVal α)

/-- Defining formula for `ci4`. -/
theorem ci4_def (θHat₂ s₂ α : ℝ) : ci4 θHat₂ s₂ α = ciSymmetric θHat₂ s₂ (critVal α) := by rfl

/-- $\mathrm{CI}_1$ and $\mathrm{CI}_2$ have identical Lebesgue length
$2 z_{1 - \alpha / 2} s_1$. -/
theorem volume_real_ci1_eq_volume_real_ci2 {θHat₁ θHat₂ s₁ α : ℝ}
    (hs₁ : 0 ≤ s₁) (hα : α ∈ Set.Ioo 0 1) :
    MeasureTheory.volume.real (ci1 θHat₁ s₁ α) =
      MeasureTheory.volume.real (ci2 θHat₂ s₁ α) := by
  have hz : 0 ≤ critVal α := (critVal_pos hα).le
  rw [ci1_def, ci2_def, volume_real_ciSymmetric hs₁ hz, volume_real_ciSymmetric hs₁ hz]

/-- Closed-form coverage probability
$\Phi((z s_1 - b_2) / s_2) - \Phi((-z s_1 - b_2) / s_2)$ of $\hat\theta_2 \pm z s_1$ when
$\hat\theta_2 \sim \mathcal{N}(\theta + b_2, s_2^2)$ with $s_2 > 0$. -/
def coverageProbFormula (s₁ b₂ s₂ z : ℝ) : ℝ :=
  stdNormalCdf ((z * s₁ - b₂) / s₂) - stdNormalCdf ((-z * s₁ - b₂) / s₂)

/-- Defining formula for `coverageProbFormula`. -/
theorem coverageProbFormula_def (s₁ b₂ s₂ z : ℝ) :
    coverageProbFormula s₁ b₂ s₂ z =
      stdNormalCdf ((z * s₁ - b₂) / s₂) - stdNormalCdf ((-z * s₁ - b₂) / s₂) := by rfl

/-- Evenness of `coverageProbFormula` in the bias parameter $b_2$: replacing $b_2$ with $-b_2$
leaves the coverage probability unchanged. -/
@[simp, grind =]
theorem coverageProbFormula_neg_bias (s₁ b₂ s₂ z : ℝ) :
    coverageProbFormula s₁ (-b₂) s₂ z = coverageProbFormula s₁ b₂ s₂ z := by
  rw [coverageProbFormula_def, coverageProbFormula_def,
    show (z * s₁ - -b₂) / s₂ = z * s₁ / s₂ - -(b₂ / s₂) by ring,
    show (-z * s₁ - -b₂) / s₂ = -(z * s₁ / s₂) - -(b₂ / s₂) by ring,
    show (z * s₁ - b₂) / s₂ = z * s₁ / s₂ - b₂ / s₂ by ring,
    show (-z * s₁ - b₂) / s₂ = -(z * s₁ / s₂) - b₂ / s₂ by ring,
    stdNormalCdf_sub_neg_even (b₂ / s₂) (z * s₁ / s₂)]

/-- Exact measure-theoretic bridge for the coverage probability of $\hat\theta_2 \pm z s_1$:
if $\hat\theta_2 \sim \mathcal{N}(\theta + b_2, s_2^2)$ under $P$ with $s_2 > 0$, $s_1 \ge 0$,
and $z \ge 0$, then
$P(\theta \in \hat\theta_2 \pm z s_1) = \Phi((z s_1 - b_2)/s_2) - \Phi((-z s_1 - b_2)/s_2)$. -/
theorem measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ : Ω → ℝ} {θ s₁ b₂ s₂ z : ℝ}
    (hX : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 < s₂) (hz : 0 ≤ z) :
    P.real {ω | θ ∈ ciSymmetric (θHat₂ ω) s₁ z} = coverageProbFormula s₁ b₂ s₂ z := by
  have hset : {ω | θ ∈ ciSymmetric (θHat₂ ω) s₁ z} =
      {ω | θHat₂ ω ∈ Set.Icc (θ - z * s₁) (θ + z * s₁)} := by ext ω; exact mem_ciSymmetric_comm
  have hv : (s₂ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hs₂)).ne'
  have hlr : θ - z * s₁ ≤ θ + z * s₁ := by linarith [mul_nonneg hz hs₁]
  rw [hset,
    hX.measureReal_eq (p := fun x ↦ x ∈ Set.Icc (θ - z * s₁) (θ + z * s₁)) measurableSet_Icc,
    gaussianLaw_eq_toNNReal]
  change (gaussianReal (θ + b₂) (s₂ ^ 2).toNNReal).real
      (Set.Icc (θ - z * s₁) (θ + z * s₁)) = coverageProbFormula s₁ b₂ s₂ z
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one (θ + b₂) hv hlr
    Set.Ioo_subset_Icc_self Subset.rfl, Real.coe_toNNReal (s₂ ^ 2) (sq_nonneg s₂),
    Real.sqrt_sq hs₂.le, coverageProbFormula_def, stdNormalCdf_def, stdNormalCdf_def,
    show θ + z * s₁ - (θ + b₂) = z * s₁ - b₂ by ring,
    show θ - z * s₁ - (θ + b₂) = -z * s₁ - b₂ by ring]

/-- Degenerate zero-standard-error boundary ($s_2 = 0$) for coverage probability: if
$\hat\theta_2 \sim \mathcal{N}(\theta + b_2, 0)$ (a Dirac mass at $\theta + b_2$), then the
coverage probability of $\hat\theta_2 \pm z s_1$ is $1$ if $|b_2| \le z s_1$ and $0$ otherwise. -/
theorem measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw_zero_se {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ : Ω → ℝ} {θ s₁ b₂ z : ℝ}
    (hX : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) 0) P) :
    P.real {ω | θ ∈ ciSymmetric (θHat₂ ω) s₁ z} = if |b₂| ≤ z * s₁ then 1 else 0 := by
  have hset : {ω | θ ∈ ciSymmetric (θHat₂ ω) s₁ z} =
      {ω | θHat₂ ω ∈ Set.Icc (θ - z * s₁) (θ + z * s₁)} := by ext ω; exact mem_ciSymmetric_comm
  have hv0 : ((0 : ℝ) ^ 2).toNNReal = 0 := by simp
  have hmem : θ + b₂ ∈ Set.Icc (θ - z * s₁) (θ + z * s₁) ↔ |b₂| ≤ z * s₁ := by
    rw [Set.mem_Icc, abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset,
    hX.measureReal_eq (p := fun x ↦ x ∈ Set.Icc (θ - z * s₁) (θ + z * s₁)) measurableSet_Icc,
    gaussianLaw_eq_toNNReal, hv0, ProbabilityTheory.gaussianReal_zero_var]
  change (Measure.dirac (θ + b₂)).real (Set.Icc (θ - z * s₁) (θ + z * s₁)) =
    if |b₂| ≤ z * s₁ then 1 else 0
  rw [MeasureTheory.measureReal_def, Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_apply]
  by_cases h : |b₂| ≤ z * s₁ <;> simp [h, hmem.mpr, mt hmem.mp]

/-- At the maximal equal-MSE bias boundary $|b_2| = s_1 > 0$ with $s_2 = 0$, $\mathrm{CI}_2$ has
coverage probability $1$ if $z_{1 - \alpha / 2} \ge 1$ and $0$ if $z_{1 - \alpha / 2} < 1$. -/
theorem measureReal_mem_ci2_of_hasLaw_gaussianLaw_zero_se {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ : Ω → ℝ} {θ s₁ b₂ α : ℝ}
    (hX : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) 0) P)
    (hs₁ : 0 < s₁) (hb₂ : |b₂| = s₁) :
    P.real {ω | θ ∈ ci2 (θHat₂ ω) s₁ α} = if 1 ≤ critVal α then 1 else 0 := by
  simp_rw [ci2_def]
  rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw_zero_se hX, hb₂]
  have hiff : s₁ ≤ critVal α * s₁ ↔ 1 ≤ critVal α := by constructor <;> intro h <;> nlinarith
  by_cases h : 1 ≤ critVal α <;> simp [h, hiff.mpr, mt hiff.mp]

/-- The benchmark confidence interval $\mathrm{CI}_1 = \hat\theta_1 \pm z_{1 - \alpha / 2} s_1$
for $\hat\theta_1 \sim \mathcal{N}(\theta, s_1^2)$ ($s_1 > 0$) has exact coverage probability
$1 - \alpha$. -/
theorem measureReal_mem_ci1_of_hasLaw_gaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₁ : Ω → ℝ} {θ s₁ α : ℝ}
    (hX : ProbabilityTheory.HasLaw θHat₁ (gaussianLaw θ s₁) P)
    (hs₁ : 0 < s₁) (hα : α ∈ Set.Ioo 0 1) :
    P.real {ω | θ ∈ ci1 (θHat₁ ω) s₁ α} = 1 - α := by
  have hX' : ProbabilityTheory.HasLaw θHat₁ (gaussianLaw (θ + 0) s₁) P := by simpa using hX
  simp_rw [ci1_def]
  rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw hX' hs₁.le hs₁ (critVal_pos hα).le,
    coverageProbFormula_def, sub_zero, sub_zero, mul_div_cancel_right₀ _ hs₁.ne',
    mul_div_cancel_right₀ _ hs₁.ne', stdNormalCdf_critVal_sub_neg hα]

/-- The interval $\mathrm{CI}_3 = \hat\theta_1 \pm z_{1 - \alpha / 2} s_2$ always undercovers when
$0 < s_2 < s_1$: its coverage probability for $\theta$ is strictly less than $1 - \alpha$. -/
theorem measureReal_mem_ci3_lt_of_hasLaw_gaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₁ : Ω → ℝ} {θ s₁ s₂ α : ℝ}
    (hX : ProbabilityTheory.HasLaw θHat₁ (gaussianLaw θ s₁) P)
    (hs₂ : 0 < s₂) (hss : s₂ < s₁) (hα : α ∈ Set.Ioo 0 1) :
    P.real {ω | θ ∈ ci3 (θHat₁ ω) s₂ α} < 1 - α := by
  have hs₁ : 0 < s₁ := hs₂.trans hss
  have hz : 0 < critVal α := critVal_pos hα
  have hX' : ProbabilityTheory.HasLaw θHat₁ (gaussianLaw (θ + 0) s₁) P := by simpa using hX
  simp_rw [ci3_def]
  rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw hX' hs₂.le hs₁ hz.le,
    coverageProbFormula_def, sub_zero, sub_zero, ← stdNormalCdf_critVal_sub_neg hα]
  have hlt1 : critVal α * s₂ / s₁ < critVal α :=
    (div_lt_iff₀ hs₁).mpr (mul_lt_mul_of_pos_left hss hz)
  have hlt2 : -critVal α < -critVal α * s₂ / s₁ := (lt_div_iff₀ hs₁).mpr (by nlinarith)
  linarith [strictMono_stdNormalCdf hlt1, strictMono_stdNormalCdf hlt2]

/-- The naive confidence interval $\mathrm{CI}_4 = \hat\theta_2 \pm z_{1 - \alpha / 2} s_2$
covers the biased mean $\mathbb{E}[\hat\theta_2] = \theta + b_2$ with exact probability
$1 - \alpha$. -/
theorem measureReal_add_bias_mem_ci4_of_hasLaw_gaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ : Ω → ℝ} {θ b₂ s₂ α : ℝ}
    (hX : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hs₂ : 0 < s₂) (hα : α ∈ Set.Ioo 0 1) :
    P.real {ω | θ + b₂ ∈ ci4 (θHat₂ ω) s₂ α} = 1 - α :=
  measureReal_mem_ci1_of_hasLaw_gaussianLaw hX hs₂ hα

/-- Whenever the bias $b_2 \ne 0$ is nonzero, the naive confidence interval
$\mathrm{CI}_4 = \hat\theta_2 \pm z_{1 - \alpha / 2} s_2$ strictly undercovers $\theta$:
$P(\theta \in \mathrm{CI}_4) < 1 - \alpha$. -/
theorem measureReal_mem_ci4_lt_of_hasLaw_gaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ : Ω → ℝ} {θ b₂ s₂ α : ℝ}
    (hX : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hs₂ : 0 < s₂) (hb₂ : b₂ ≠ 0) (hα : α ∈ Set.Ioo 0 1) :
    P.real {ω | θ ∈ ci4 (θHat₂ ω) s₂ α} < 1 - α := by
  have hz : 0 < critVal α := critVal_pos hα
  simp_rw [ci4_def]
  rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw hX hs₂.le hs₂ hz.le,
    coverageProbFormula_def, ← stdNormalCdf_critVal_sub_neg hα]
  have habs : |(0 : ℝ)| < |-b₂ / s₂| := by
    rw [abs_zero, abs_div, abs_neg, abs_of_pos hs₂]; exact div_pos (abs_pos.mpr hb₂) hs₂
  have hshift := stdNormalCdf_add_sub_gt_of_abs_lt habs hz
  rw [show (critVal α * s₂ - b₂) / s₂ = -b₂ / s₂ + critVal α by field_simp [hs₂.ne']; ring,
    show (-critVal α * s₂ - b₂) / s₂ = -b₂ / s₂ - critVal α by field_simp [hs₂.ne']; ring]
  simpa [zero_add, zero_sub] using hshift

/-! ### Section 4 Lemma 3: Lower Bias Magnitude Implies Higher Coverage Probability -/

/-- Decreasing the bias magnitude $|b_2| < |b_B|$ while holding $s_1 > 0$, $s_2 > 0$, and $z > 0$
fixed strictly increases the analytic coverage probability. -/
theorem coverageProbFormula_lt_of_abs_lt {s₁ b₂ bB s₂ z : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hz : 0 < z) (hb : |b₂| < |bB|) :
    coverageProbFormula s₁ bB s₂ z < coverageProbFormula s₁ b₂ s₂ z := by
  have hd : 0 < z * s₁ / s₂ := div_pos (mul_pos hz hs₁) hs₂
  have hab : |-b₂ / s₂| < |-bB / s₂| := by
    rw [abs_div, abs_div, abs_neg, abs_neg, abs_of_pos hs₂]; exact div_lt_div_of_pos_right hb hs₂
  rw [coverageProbFormula_def, coverageProbFormula_def,
    show (z * s₁ - bB) / s₂ = -bB / s₂ + z * s₁ / s₂ by ring,
    show (-z * s₁ - bB) / s₂ = -bB / s₂ - z * s₁ / s₂ by ring,
    show (z * s₁ - b₂) / s₂ = -b₂ / s₂ + z * s₁ / s₂ by ring,
    show (-z * s₁ - b₂) / s₂ = -b₂ / s₂ - z * s₁ / s₂ by ring]
  exact stdNormalCdf_add_sub_gt_of_abs_lt hab hd

/-- Weak bias-monotonicity of the analytic coverage probability formula for $|b_2| \le |b_B|$,
$s_1 \ge 0$, $s_2 > 0$, and $z \ge 0$. -/
theorem coverageProbFormula_le_of_abs_le {s₁ b₂ bB s₂ z : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 < s₂) (hz : 0 ≤ z) (hb : |b₂| ≤ |bB|) :
    coverageProbFormula s₁ bB s₂ z ≤ coverageProbFormula s₁ b₂ s₂ z := by
  have hd : 0 ≤ z * s₁ / s₂ := div_nonneg (mul_nonneg hz hs₁) hs₂.le
  have hab : |-b₂ / s₂| ≤ |-bB / s₂| := by
    rw [abs_div, abs_div, abs_neg, abs_neg, abs_of_pos hs₂]
    exact div_le_div_of_nonneg_right hb hs₂.le
  rw [coverageProbFormula_def, coverageProbFormula_def,
    show (z * s₁ - bB) / s₂ = -bB / s₂ + z * s₁ / s₂ by ring,
    show (-z * s₁ - bB) / s₂ = -bB / s₂ - z * s₁ / s₂ by ring,
    show (z * s₁ - b₂) / s₂ = -b₂ / s₂ + z * s₁ / s₂ by ring,
    show (-z * s₁ - b₂) / s₂ = -b₂ / s₂ - z * s₁ / s₂ by ring]
  exact stdNormalCdf_add_sub_ge_of_abs_le hab hd

/-- Strict measure-theoretic bias monotonicity: if $\hat\theta_2 \sim \mathcal{N}(\theta + b_2,
s_2^2)$ and $\hat\theta_B \sim \mathcal{N}(\theta + b_B, s_2^2)$ with $|b_2| < |b_B|$, $s_1 > 0$,
$s_2 > 0$, and $z > 0$, then $\hat\theta_2 \pm z s_1$ has strictly higher coverage probability for
$\theta$ than $\hat\theta_B \pm z s_1$. -/
theorem measureReal_mem_ciSymmetric_gt_of_abs_bias_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ θHatB : Ω → ℝ} {θ s₁ b₂ bB s₂ z : ℝ}
    (h₂ : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hB : ProbabilityTheory.HasLaw θHatB (gaussianLaw (θ + bB) s₂) P)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hz : 0 < z) (hb : |b₂| < |bB|) :
    P.real {ω | θ ∈ ciSymmetric (θHatB ω) s₁ z} <
      P.real {ω | θ ∈ ciSymmetric (θHat₂ ω) s₁ z} := by
  rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw hB hs₁.le hs₂ hz.le,
    measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw h₂ hs₁.le hs₂ hz.le]
  exact coverageProbFormula_lt_of_abs_lt hs₁ hs₂ hz hb

/-- Weak measure-theoretic bias monotonicity (including the $s_2 = 0$ Dirac boundary): if
$\hat\theta_2 \sim \mathcal{N}(\theta + b_2, s_2^2)$ and
$\hat\theta_B \sim \mathcal{N}(\theta + b_B, s_2^2)$ with $|b_2| \le |b_B|$, $s_1 \ge 0$,
$s_2 \ge 0$, and $z \ge 0$, then $\hat\theta_2 \pm z s_1$ has at least the coverage probability of
$\hat\theta_B \pm z s_1$. -/
theorem measureReal_mem_ciSymmetric_ge_of_abs_bias_le {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {θHat₂ θHatB : Ω → ℝ} {θ s₁ b₂ bB s₂ z : ℝ}
    (h₂ : ProbabilityTheory.HasLaw θHat₂ (gaussianLaw (θ + b₂) s₂) P)
    (hB : ProbabilityTheory.HasLaw θHatB (gaussianLaw (θ + bB) s₂) P)
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hz : 0 ≤ z) (hb : |b₂| ≤ |bB|) :
    P.real {ω | θ ∈ ciSymmetric (θHatB ω) s₁ z} ≤
      P.real {ω | θ ∈ ciSymmetric (θHat₂ ω) s₁ z} := by
  rcases eq_or_lt_of_le hs₂ with rfl | hs₂_pos
  · rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw_zero_se hB,
      measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw_zero_se h₂]
    by_cases hB_le : |bB| ≤ z * s₁
    · simp [hB_le, hb.trans hB_le]
    · simp [hB_le]; split_ifs <;> norm_num
  · rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw hB hs₁ hs₂_pos hz,
      measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw h₂ hs₁ hs₂_pos hz]
    exact coverageProbFormula_le_of_abs_le hs₁ hs₂_pos hz hb

/-! ### Section 3 Parameterization and Section 5 Calibrated Critical Value -/

/-- The equal-MSE bias parameterization $b_2(s_1, t) = s_1 \sin t$. -/
def equalMseBias (s₁ t : ℝ) : ℝ := s₁ * Real.sin t

/-- Defining formula for `equalMseBias`. -/
theorem equalMseBias_def (s₁ t : ℝ) : equalMseBias s₁ t = s₁ * Real.sin t := by rfl

/-- The equal-MSE standard-error parameterization $s_2(s_1, t) = s_1 \cos t$. -/
def equalMseSe (s₁ t : ℝ) : ℝ := s₁ * Real.cos t

/-- Defining formula for `equalMseSe`. -/
theorem equalMseSe_def (s₁ t : ℝ) : equalMseSe s₁ t = s₁ * Real.cos t := by rfl

/-- Under $(b_2, s_2) = (s_1 \sin t, s_1 \cos t)$, the parametric MSE $b_2^2 + s_2^2$ equals
$s_1^2$. -/
@[simp, grind =]
theorem mseParam_equalMse (s₁ t : ℝ) :
    mseParam (equalMseBias s₁ t) (equalMseSe s₁ t) = s₁ ^ 2 := by
  rw [mseParam_def, equalMseBias_def, equalMseSe_def]
  linear_combination s₁ ^ 2 * Real.sin_sq_add_cos_sq t

/-- The normalized equal-MSE coverage probability function
$\mathrm{CP}(t, z) = \Phi(z \sec t - \tan t) - \Phi(-z \sec t - \tan t)$. -/
def cp (t z : ℝ) : ℝ :=
  stdNormalCdf (z * (Real.cos t)⁻¹ - Real.tan t) - stdNormalCdf (-z * (Real.cos t)⁻¹ - Real.tan t)

/-- Defining formula for `cp`. -/
theorem cp_def (t z : ℝ) :
    cp t z =
      stdNormalCdf (z * (Real.cos t)⁻¹ - Real.tan t) -
        stdNormalCdf (-z * (Real.cos t)⁻¹ - Real.tan t) := by rfl

/-- Quotient representation $\mathrm{CP}(t, z) = \Phi((z - \sin t) / \cos t) -
\Phi((-z - \sin t) / \cos t)$. -/
theorem cp_eq_div (t z : ℝ) :
    cp t z =
      stdNormalCdf ((z - Real.sin t) / Real.cos t) -
        stdNormalCdf ((-z - Real.sin t) / Real.cos t) := by
  rw [cp_def, Real.tan_eq_sin_div_cos,
    show (z - Real.sin t) / Real.cos t = z * (Real.cos t)⁻¹ - Real.sin t / Real.cos t by ring,
    show (-z - Real.sin t) / Real.cos t = -z * (Real.cos t)⁻¹ - Real.sin t / Real.cos t by ring]

/-- Evenness of $\mathrm{CP}(t, z)$ in the angle parameter $t$:
$\mathrm{CP}(-t, z) = \mathrm{CP}(t, z)$. -/
@[simp, grind =]
theorem cp_neg (t z : ℝ) : cp (-t) z = cp t z := by
  rw [cp_def, cp_def, Real.cos_neg, Real.tan_neg,
    show -z * (Real.cos t)⁻¹ = -(z * (Real.cos t)⁻¹) by ring]
  exact stdNormalCdf_sub_neg_even (Real.tan t) (z * (Real.cos t)⁻¹)

/-- At $t = 0$ (zero bias), $\mathrm{CP}(0, z) = \Phi(z) - \Phi(-z) = 2\Phi(z) - 1$. -/
theorem cp_zero (z : ℝ) : cp 0 z = 2 * stdNormalCdf z - 1 := by
  rw [cp_def, Real.cos_zero, Real.tan_zero, inv_one, mul_one, mul_one, sub_zero, sub_zero,
    stdNormalCdf_neg]
  ring

/-- At $t = 0$ and $z = z_{1 - \alpha / 2}$, the coverage probability equals the nominal level
$1 - \alpha$ for $\alpha \in (0, 1)$. -/
@[simp, grind =]
theorem cp_zero_critVal {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : cp 0 (critVal α) = 1 - α := by
  rw [cp_zero, stdNormalCdf_critVal hα]; ring

/-- At critical value $z = 0$, the interval has zero width and coverage probability
$\mathrm{CP}(t, 0) = 0$. -/
@[simp, grind =]
theorem cp_zero_right (t : ℝ) : cp t 0 = 0 := by simp [cp_def]

/-- For $s_1 > 0$ and $\cos t > 0$, the coverage probability formula under the equal-MSE
parameterization $(b_2, s_2) = (s_1 \sin t, s_1 \cos t)$ reduces to $\mathrm{CP}(t, z)$. -/
theorem coverageProbFormula_equalMse {s₁ t z : ℝ} (hs₁ : 0 < s₁) (ht : 0 < Real.cos t) :
    coverageProbFormula s₁ (equalMseBias s₁ t) (equalMseSe s₁ t) z = cp t z := by
  rw [coverageProbFormula_def, equalMseBias_def, equalMseSe_def, cp_eq_div,
    show (z * s₁ - s₁ * Real.sin t) / (s₁ * Real.cos t) = (z - Real.sin t) / Real.cos t by
      field_simp [hs₁.ne', ht.ne'],
    show (-z * s₁ - s₁ * Real.sin t) / (s₁ * Real.cos t) = (-z - Real.sin t) / Real.cos t by
      field_simp [hs₁.ne', ht.ne']]

/-- Whenever $b_2^2 + s_2^2 = s_1^2$ with $s_1 > 0$ and $s_2 > 0$, the coverage probability formula
equals $\mathrm{CP}(\arccos(s_2 / s_1), z)$. -/
theorem coverageProbFormula_eq_cp_arccos {s₁ b₂ s₂ z : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 = s₁ ^ 2) :
    coverageProbFormula s₁ b₂ s₂ z = cp (Real.arccos (s₂ / s₁)) z := by
  set t : ℝ := Real.arccos (s₂ / s₁)
  have hs₂_le : s₂ ≤ s₁ := by nlinarith [sq_nonneg b₂]
  have hrat_pos : 0 < s₂ / s₁ := div_pos hs₂ hs₁
  have hrat_le : s₂ / s₁ ≤ 1 := (div_le_iff₀ hs₁).mpr (by linarith)
  have hcos : Real.cos t = s₂ / s₁ := Real.cos_arccos (by linarith) hrat_le
  have ht_cos_pos : 0 < Real.cos t := by rwa [hcos]
  have hse : equalMseSe s₁ t = s₂ := by rw [equalMseSe_def, hcos, mul_div_cancel₀ _ hs₁.ne']
  have hbias_sq : (equalMseBias s₁ t) ^ 2 = b₂ ^ 2 := by
    have h1 := mseParam_equalMse s₁ t; rw [mseParam_def, hse] at h1; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hbias_sq.symm with rfl | rfl
  · rw [← hse, coverageProbFormula_equalMse hs₁ ht_cos_pos]
  · rw [coverageProbFormula_neg_bias, ← hse, coverageProbFormula_equalMse hs₁ ht_cos_pos]

/-- Derivative of $z \mapsto \mathrm{CP}(t, z)$ with respect to the critical value $z$. -/
theorem hasDerivAt_cp_z {t : ℝ} (z : ℝ) :
    HasDerivAt (cp t)
      ((Real.cos t)⁻¹ *
        (stdNormalPdf (z * (Real.cos t)⁻¹ - Real.tan t) +
          stdNormalPdf (-z * (Real.cos t)⁻¹ - Real.tan t))) z := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u * (Real.cos t)⁻¹ - Real.tan t) (Real.cos t)⁻¹ z := by
    simpa using ((hasDerivAt_id z).mul_const (Real.cos t)⁻¹).sub_const (Real.tan t)
  have h2 : HasDerivAt (fun u : ℝ ↦ -u * (Real.cos t)⁻¹ - Real.tan t) (-(Real.cos t)⁻¹) z := by
    have hneg : HasDerivAt (fun u : ℝ ↦ -u * (Real.cos t)⁻¹) (-1 * (Real.cos t)⁻¹) z :=
      (hasDerivAt_neg z).mul_const (Real.cos t)⁻¹
    simpa using hneg.sub_const (Real.tan t)
  have hd1 := (hasDerivAt_stdNormalCdf (z * (Real.cos t)⁻¹ - Real.tan t)).comp z h1
  have hd2 := (hasDerivAt_stdNormalCdf (-z * (Real.cos t)⁻¹ - Real.tan t)).comp z h2
  exact (hd1.sub hd2).congr_deriv (by ring)

/-- For $\cos t > 0$, $z \mapsto \mathrm{CP}(t, z)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_cp_z {t : ℝ} (ht : 0 < Real.cos t) : StrictMono (cp t) := by
  refine strictMono_of_hasDerivAt_pos (fun z ↦ hasDerivAt_cp_z z) fun z ↦ ?_
  have hpos1 := stdNormalPdf_pos (z * (Real.cos t)⁻¹ - Real.tan t)
  have hpos2 := stdNormalPdf_pos (-z * (Real.cos t)⁻¹ - Real.tan t)
  positivity

/-- Continuity of $z \mapsto \mathrm{CP}(t, z)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_cp_z (t : ℝ) : Continuous (cp t) :=
  (Differentiable.continuous fun z ↦ (hasDerivAt_cp_z z).differentiableAt)

/-- As $z \to +\infty$ with $\cos t > 0$, $\mathrm{CP}(t, z)$ tends to $1$. -/
theorem tendsto_cp_atTop {t : ℝ} (ht : 0 < Real.cos t) : Tendsto (cp t) atTop (𝓝 1) := by
  have hsec : 0 < (Real.cos t)⁻¹ := inv_pos.mpr ht
  have hlin1 : Tendsto (fun z : ℝ ↦ z * (Real.cos t)⁻¹ - Real.tan t) atTop atTop :=
    Tendsto.atTop_add (Tendsto.atTop_mul_const hsec tendsto_id) tendsto_const_nhds
  have hpos2 : Tendsto (fun z : ℝ ↦ z * (Real.cos t)⁻¹ + Real.tan t) atTop atTop :=
    Tendsto.atTop_add (Tendsto.atTop_mul_const hsec tendsto_id) tendsto_const_nhds
  have hlin2 : Tendsto (fun z : ℝ ↦ -z * (Real.cos t)⁻¹ - Real.tan t) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp hpos2).congr fun z ↦ by dsimp only [Function.comp_apply]; ring
  have hlim := (tendsto_stdNormalCdf_atTop.comp hlin1).sub (tendsto_stdNormalCdf_atBot.comp hlin2)
  rwa [sub_zero] at hlim

/-- For every angle $t$ with $\cos t > 0$ and every target confidence level $c \in (0, 1)$, there
exists a unique positive critical value $z > 0$ solving $\mathrm{CP}(t, z) = c$. -/
theorem existsUnique_cp_eq {t c : ℝ} (ht : 0 < Real.cos t) (hc : c ∈ Set.Ioo 0 1) :
    ∃! z : ℝ, 0 < z ∧ cp t z = c := by
  have hlim := (tendsto_cp_atTop ht).eventually (eventually_gt_nhds hc.2)
  rw [eventually_atTop] at hlim
  obtain ⟨M₀, hM₀⟩ := hlim
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
  have hcpM : c < cp t M := hM₀ M (le_max_left M₀ 1)
  have hmem : c ∈ Set.Icc (cp t 0) (cp t M) := by rw [cp_zero_right]; exact ⟨hc.1.le, hcpM.le⟩
  obtain ⟨z, hz_mem, hcpz⟩ :=
    intermediate_value_Icc hM_pos.le (continuous_cp_z t).continuousOn hmem
  have hz_pos : 0 < z := by
    rcases eq_or_lt_of_le hz_mem.1 with rfl | hpos
    · rw [cp_zero_right] at hcpz; exact False.elim (hc.1.ne hcpz)
    · exact hpos
  exact ⟨z, ⟨hz_pos, hcpz⟩, fun y ⟨_, hcpy⟩ ↦ (strictMono_cp_z ht).injective (hcpy.trans hcpz.symm)⟩

/-- The bias-bound calibrated critical value solving $\mathrm{CP}(t, z) = c$ for $\cos t > 0$ and
$c \in (0, 1)$, totalized to $0$ outside that domain. -/
def calibratedCritVal (t c : ℝ) : ℝ :=
  if h : 0 < Real.cos t ∧ c ∈ Set.Ioo 0 1 then
    Classical.choose (existsUnique_cp_eq h.1 h.2).exists
  else 0

/-- For $\cos t > 0$ and $c \in (0, 1)$, `calibratedCritVal t c` is strictly positive. -/
theorem calibratedCritVal_pos {t c : ℝ} (ht : 0 < Real.cos t) (hc : c ∈ Set.Ioo 0 1) :
    0 < calibratedCritVal t c := by
  simp only [calibratedCritVal, ht, hc, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_cp_eq ht hc).exists).1

/-- For $\cos t > 0$ and $c \in (0, 1)$, `calibratedCritVal t c` solves
$\mathrm{CP}(t, \mathrm{calibratedCritVal}(t, c)) = c$. -/
@[simp, grind =]
theorem cp_calibratedCritVal {t c : ℝ} (ht : 0 < Real.cos t) (hc : c ∈ Set.Ioo 0 1) :
    cp t (calibratedCritVal t c) = c := by
  simp only [calibratedCritVal, ht, hc, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_cp_eq ht hc).exists).2

/-- Uniqueness characterization of `calibratedCritVal t c` for $\cos t > 0$ and $c \in (0, 1)$:
$\mathrm{calibratedCritVal}(t, c) = z \leftrightarrow \mathrm{CP}(t, z) = c$. -/
theorem calibratedCritVal_eq_iff {t c z : ℝ} (ht : 0 < Real.cos t) (hc : c ∈ Set.Ioo 0 1) :
    calibratedCritVal t c = z ↔ cp t z = c :=
  ⟨by rintro rfl; exact cp_calibratedCritVal ht hc,
    fun hz ↦ (strictMono_cp_z ht).injective ((cp_calibratedCritVal ht hc).trans hz.symm)⟩

/-- Strict upper comparison for `calibratedCritVal` when $\cos t > 0$ and $c \in (0, 1)$:
$\mathrm{calibratedCritVal}(t, c) < z \leftrightarrow c < \mathrm{CP}(t, z)$. -/
theorem calibratedCritVal_lt_iff {t c z : ℝ} (ht : 0 < Real.cos t) (hc : c ∈ Set.Ioo 0 1) :
    calibratedCritVal t c < z ↔ c < cp t z := by
  rw [← (strictMono_cp_z ht).lt_iff_lt, cp_calibratedCritVal ht hc]

/-- Weak lower comparison for `calibratedCritVal` when $\cos t > 0$ and $c \in (0, 1)$:
$z \le \mathrm{calibratedCritVal}(t, c) \leftrightarrow \mathrm{CP}(t, z) \le c$. -/
theorem le_calibratedCritVal_iff {t c z : ℝ} (ht : 0 < Real.cos t) (hc : c ∈ Set.Ioo 0 1) :
    z ≤ calibratedCritVal t c ↔ cp t z ≤ c := by
  rw [← (strictMono_cp_z ht).le_iff_le, cp_calibratedCritVal ht hc]

/-- At zero bias ($t = 0$), the calibrated critical value for confidence level $1 - \alpha$
coincides with the standard normal critical value $z_{1 - \alpha / 2}$. -/
@[simp, grind =]
theorem calibratedCritVal_zero {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    calibratedCritVal 0 (1 - α) = critVal α := by
  have hc : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hcos : 0 < Real.cos 0 := by rw [Real.cos_zero]; exact one_pos
  rw [calibratedCritVal_eq_iff hcos hc, cp_zero_critVal hα]

/-- The bias-bound calibrated critical value
$\tilde{z}_{1 - \alpha / 2}(s_1, s_2) = \mathrm{calibratedCritVal}(\arccos(s_2 / s_1), 1 - \alpha)$
solving $1 - \alpha = \mathrm{CP}(\arccos(s_2 / s_1), \tilde{z}_{1 - \alpha / 2})$. -/
def tildeZ (s₁ s₂ α : ℝ) : ℝ := calibratedCritVal (Real.arccos (s₂ / s₁)) (1 - α)

/-- Defining formula for `tildeZ`. -/
theorem tildeZ_def (s₁ s₂ α : ℝ) :
    tildeZ s₁ s₂ α = calibratedCritVal (Real.arccos (s₂ / s₁)) (1 - α) := by rfl

/-- The bias-bound calibrated confidence interval
$\mathrm{CI}_5 = \hat\theta_2 \pm \tilde{z}_{1 - \alpha / 2} s_1$ centered at the intentionally
biased estimator $\hat\theta_2$. -/
def ci5 (θHat₂ s₁ s₂ α : ℝ) : Set ℝ := ciSymmetric θHat₂ s₁ (tildeZ s₁ s₂ α)

/-- Defining formula for `ci5`. -/
theorem ci5_def (θHat₂ s₁ s₂ α : ℝ) :
    ci5 θHat₂ s₁ s₂ α = ciSymmetric θHat₂ s₁ (tildeZ s₁ s₂ α) := by rfl

end Papers.arxiv_2502_00450

end
