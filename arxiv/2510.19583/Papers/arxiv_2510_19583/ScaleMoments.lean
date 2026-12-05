module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhrajyoty Roy, Abhik Ghosh, Ayanendranath
   Basu, "Robust Rank Estimation for Noisy Matrices", arXiv:2510.19583 (v1),
   https://arxiv.org/abs/2510.19583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2510_19583.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Scale Moments, Threshold Ratio $t_\alpha$, and Moment Helpers for Rank-Zero DICMR

Formalizes the scale-score moments $A_\alpha^f$ and $B_\alpha^f$, the rank-zero threshold ratio
$t_\alpha$, the Figure 1 threshold probability expression, their standard Gaussian evaluations,
errata counterexamples for Eq. (18) and line 313, the symmetric Gaussian Chebyshev tail bound
(Appendix A.2, line 605), and analytic/fourth-moment lemmas used in the rank-zero disproof of
Roy, Ghosh, and Basu, *"Robust Rank Estimation for Noisy Matrices"*, arXiv:2510.19583v1, under
standard Lean axioms.

## Main declarations

* `dpdScaleFirstMoment`, `dpdScaleSecondMoment`, `dpdScaleSecondMomentPrinted`: Eqs. (17)–(18)
  ($A_\alpha^f$, repaired $B_\alpha^f$ with $+2$, and literal printed Eq. (18) with $-2$).
* `dicmrZeroThresholdRatio`, `dicmrZeroThresholdRatioLine313`, `dicmrZeroLowerBoundFormula`:
  Eq. (16), the line 313 normal specialization, and the Figure 1 curve formula.
* `dpdScaleFirstMoment_gaussianPDFReal`, `dpdScaleSecondMoment_gaussianPDFReal`,
  `dpdScaleSecondMoment_gaussianPDFReal_ne_printed`, `dicmrZeroThresholdRatio_gaussianPDFReal`,
  `dicmrZeroThresholdRatio_gaussianPDFReal_ne_line313`: exact Gaussian evaluations and errata
  disproofs.
* `gaussianReal_zero_prob_gt_le`: symmetric Gaussian Chebyshev $1/(2t^2)$ tail bound.
* `exp_sub_one_ge_cubic`, `abs_pow_mul_gaussianPDFReal_rpow_le`, `integral_sum_mul_pow_four_le`:
  analytic and fourth-moment tools for the rank-zero asymptotic analysis.

## Source correspondence

* Section 4.1, Eqs. (16)–(18) (`\label{eqn:rank-t-func}`, `\label{eqn:rank-A-alpha-func}`,
  `\label{eqn:rank-B-alpha-func}`), line 313, and Figure 1 (`\label{fig:correct-rank-prob-normal}`)
  $\leftrightarrow$ `dpdScaleFirstMoment`, `dpdScaleSecondMoment`, `dicmrZeroThresholdRatio`,
  `dicmrZeroLowerBoundFormula`.
* Appendix A.2, line 605 $\leftrightarrow$ `gaussianReal_zero_prob_gt_le`.

## Formalization notes

* Section 4.1, Eq. (18) (`\label{eqn:rank-B-alpha-func}`, line 305) prints `- 2` before
  $\int |x| f'(|x|) f^\alpha(|x|)\,dx$ instead of `+ 2`
  (`dpdScaleSecondMoment_gaussianPDFReal_ne_printed`).
* Section 4.1, line 313 omits $(1 + 2\alpha)^{3/2}$ and prints $(1 + \alpha)^{7/2}$ in the
  denominator of $t_\alpha$ instead of $(1 + \alpha)^{1/2}(1 + 2\alpha)^{3/2}$
  (`dicmrZeroThresholdRatio_gaussianPDFReal_ne_line313`).
* Appendix A.2, line 605 mislabels the $1/(2t^2)$ one-sided normal tail bound as the Berry–Esseen
  inequality rather than symmetric Chebyshev's inequality (`gaussianReal_zero_prob_gt_le`).
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2510_19583

/-! ## Section 4.1: Scale Score Moments $A_\alpha^f$, $B_\alpha^f$, and Threshold $t_\alpha$ -/

/-- First scale score moment $A_\alpha^f = \int (f(|x|) + |x| f'(|x|)) f(|x|)^\alpha\,dx$
(Eq. (17) of `arXiv:2510.19583v1`). -/
noncomputable def dpdScaleFirstMoment (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  ∫ x : ℝ, (f |x| + |x| * deriv f |x|) * (f |x|) ^ α

/-- Definitional unfolding of `dpdScaleFirstMoment`. -/
theorem dpdScaleFirstMoment_def (f : ℝ → ℝ) (α : ℝ) :
    dpdScaleFirstMoment f α = ∫ x : ℝ, (f |x| + |x| * deriv f |x|) * (f |x|) ^ α := by rfl

/-- Repaired second scale score moment
$B_\alpha^f = \int f^{1+\alpha}(|x|)\,dx + 2\int |x| f'(|x|) f^\alpha(|x|)\,dx +
\int x^2 (f'(|x|))^2 f^{\alpha-1}(|x|)\,dx$ (expanding $\int (f + |x|f')^2 f^{\alpha-1}$). -/
noncomputable def dpdScaleSecondMoment (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  (∫ x : ℝ, (f |x|) ^ (1 + α)) + 2 * (∫ x : ℝ, |x| * deriv f |x| * (f |x|) ^ α) +
    ∫ x : ℝ, x ^ 2 * (deriv f |x|) ^ 2 * (f |x|) ^ (α - 1)

/-- Definitional unfolding of `dpdScaleSecondMoment`. -/
theorem dpdScaleSecondMoment_def (f : ℝ → ℝ) (α : ℝ) :
    dpdScaleSecondMoment f α = (∫ x : ℝ, (f |x|) ^ (1 + α)) +
      2 * (∫ x : ℝ, |x| * deriv f |x| * (f |x|) ^ α) +
      ∫ x : ℝ, x ^ 2 * (deriv f |x|) ^ 2 * (f |x|) ^ (α - 1) := by rfl

/-- Literal printed Eq. (18) formula of `arXiv:2510.19583v1` (line 305), with `- 2` before the
cross-term integral. -/
noncomputable def dpdScaleSecondMomentPrinted (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  (∫ x : ℝ, (f |x|) ^ (1 + α)) - 2 * (∫ x : ℝ, |x| * deriv f |x| * (f |x|) ^ α) +
    ∫ x : ℝ, x ^ 2 * (deriv f |x|) ^ 2 * (f |x|) ^ (α - 1)

/-- Definitional unfolding of `dpdScaleSecondMomentPrinted`. -/
theorem dpdScaleSecondMomentPrinted_def (f : ℝ → ℝ) (α : ℝ) :
    dpdScaleSecondMomentPrinted f α = (∫ x : ℝ, (f |x|) ^ (1 + α)) -
      2 * (∫ x : ℝ, |x| * deriv f |x| * (f |x|) ^ α) +
      ∫ x : ℝ, x ^ 2 * (deriv f |x|) ^ 2 * (f |x|) ^ (α - 1) := by rfl

/-- Threshold ratio $t_\alpha$ from Eq. (16) of `arXiv:2510.19583v1`
(with repaired $B_\alpha^f$). -/
noncomputable def dicmrZeroThresholdRatio (f : ℝ → ℝ) (α c : ℝ) : ℝ :=
  ((1 + c) / (2 * Real.sqrt c)) *
    (dpdPenaltyConst f (2 * α) / (dpdPenaltyConst f α * densityPowerIntegral f α)) *
    (dpdScaleSecondMoment f α /
      Real.sqrt (dpdScaleSecondMoment f (2 * α) - (dpdScaleFirstMoment f α) ^ 2))

/-- Definitional unfolding of `dicmrZeroThresholdRatio`. -/
theorem dicmrZeroThresholdRatio_def (f : ℝ → ℝ) (α c : ℝ) :
    dicmrZeroThresholdRatio f α c = ((1 + c) / (2 * Real.sqrt c)) *
      (dpdPenaltyConst f (2 * α) / (dpdPenaltyConst f α * densityPowerIntegral f α)) *
      (dpdScaleSecondMoment f α /
        Real.sqrt (dpdScaleSecondMoment f (2 * α) - (dpdScaleFirstMoment f α) ^ 2)) := by rfl

/-- Literal printed normal specialization of $t_\alpha$ from line 313 of `arXiv:2510.19583v1`. -/
noncomputable def dicmrZeroThresholdRatioLine313 (α c : ℝ) : ℝ :=
  ((1 + c) / (2 * Real.sqrt c)) * ((2 + α ^ 2) / (1 + α) ^ ((7 : ℝ) / 2)) *
    (((2 + 4 * α ^ 2) / (1 + 2 * α) ^ ((5 : ℝ) / 2) - α ^ 2 / (1 + α) ^ 3) ^ (-(1 : ℝ) / 2))

/-- Definitional unfolding of `dicmrZeroThresholdRatioLine313`. -/
theorem dicmrZeroThresholdRatioLine313_def (α c : ℝ) :
    dicmrZeroThresholdRatioLine313 α c =
      ((1 + c) / (2 * Real.sqrt c)) * ((2 + α ^ 2) / (1 + α) ^ ((7 : ℝ) / 2)) *
        (((2 + 4 * α ^ 2) / (1 + 2 * α) ^ ((5 : ℝ) / 2) -
          α ^ 2 / (1 + α) ^ 3) ^ (-(1 : ℝ) / 2)) := by rfl

/-- Figure 1 / Theorem 2 lower-bound curve formula
$\frac{1}{2} + \frac{1}{2}\max\{0, 1 - t^{-2}\}$. -/
noncomputable def dicmrZeroLowerBoundFormula (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) + (1 / 2 : ℝ) * max 0 (1 - t ^ (-2 : ℝ))

/-- Definitional unfolding of `dicmrZeroLowerBoundFormula`. -/
theorem dicmrZeroLowerBoundFormula_def (t : ℝ) :
    dicmrZeroLowerBoundFormula t = (1 / 2 : ℝ) + (1 / 2 : ℝ) * max 0 (1 - t ^ (-2 : ℝ)) := by rfl

/-! ## Gaussian Scale Moments and Errata Counterexamples -/

private lemma integral_gauss_cross {α : ℝ} (hα : -1 < α) :
    (∫ x : ℝ, |x| * deriv (gaussianPDFReal 0 1) |x| * (gaussianPDFReal 0 1 |x|) ^ α) =
      -((2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(3 : ℝ) / 2)) := by
  have hcongr :
      (fun x : ℝ ↦ |x| * deriv (gaussianPDFReal 0 1) |x| * (gaussianPDFReal 0 1 |x|) ^ α) =
        fun x : ℝ ↦ -(x ^ 2 * (gaussianPDFReal 0 1 x) ^ (1 + α)) := by
    ext x
    rw [deriv_gaussianPDFReal_zero_one, gaussianPDFReal_zero_one_abs]
    have hpos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_zero_one_pos x
    rw [show |x| * (-|x| * gaussianPDFReal 0 1 x) * (gaussianPDFReal 0 1 x) ^ α =
        -(x ^ 2 * ((gaussianPDFReal 0 1 x) ^ α * gaussianPDFReal 0 1 x)) by
          calc |x| * (-|x| * gaussianPDFReal 0 1 x) * (gaussianPDFReal 0 1 x) ^ α
              = -((|x| ^ 2) * ((gaussianPDFReal 0 1 x) ^ α * gaussianPDFReal 0 1 x)) := by ring
            _ = _ := by rw [sq_abs],
      ← Real.rpow_add_one hpos.ne', add_comm α 1]
  rw [hcongr, integral_neg, integral_sq_mul_gaussianPDFReal_rpow hα]

private lemma integral_gauss_rpow_pow_four {α : ℝ} (hα : -1 < α) :
    (∫ x : ℝ, x ^ 2 * (deriv (gaussianPDFReal 0 1) |x|) ^ 2 *
        (gaussianPDFReal 0 1 |x|) ^ (α - 1)) =
      3 * (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(5 : ℝ) / 2) := by
  have hcongr :
      (fun x : ℝ ↦ x ^ 2 * (deriv (gaussianPDFReal 0 1) |x|) ^ 2 *
          (gaussianPDFReal 0 1 |x|) ^ (α - 1)) =
        fun x : ℝ ↦ x ^ 4 * (gaussianPDFReal 0 1 x) ^ (1 + α) := by
    ext x
    rw [deriv_gaussianPDFReal_zero_one, gaussianPDFReal_zero_one_abs]
    have hpos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_zero_one_pos x
    have hsq : (-|x| * gaussianPDFReal 0 1 x) ^ 2 =
        x ^ 2 * (gaussianPDFReal 0 1 x) ^ (2 : ℝ) := by
      rw [mul_pow, neg_sq, sq_abs, Real.rpow_two]
    rw [hsq, show x ^ 2 * (x ^ 2 * (gaussianPDFReal 0 1 x) ^ (2 : ℝ)) *
        (gaussianPDFReal 0 1 x) ^ (α - 1) =
        x ^ 4 * ((gaussianPDFReal 0 1 x) ^ (2 : ℝ) * (gaussianPDFReal 0 1 x) ^ (α - 1)) by ring,
      ← Real.rpow_add hpos]
    congr 2; ring
  rw [hcongr, integral_pow_four_mul_gaussianPDFReal_rpow hα]

/-- Exact standard normal evaluation of `dpdScaleFirstMoment` for $\alpha > -1$:
$A_\alpha^\phi = (2\pi)^{-\alpha/2} \alpha (1 + \alpha)^{-3/2}$. -/
theorem dpdScaleFirstMoment_gaussianPDFReal {α : ℝ} (hα : -1 < α) :
    dpdScaleFirstMoment (gaussianPDFReal 0 1) α =
      (2 * Real.pi) ^ (-α / 2) * α * (1 + α) ^ (-(3 : ℝ) / 2) := by
  rw [dpdScaleFirstMoment_def]
  have h1a : 0 < 1 + α := by linarith
  have hcongr :
      (fun x : ℝ ↦ (gaussianPDFReal 0 1 |x| + |x| * deriv (gaussianPDFReal 0 1) |x|) *
          (gaussianPDFReal 0 1 |x|) ^ α) =
        fun x : ℝ ↦ (gaussianPDFReal 0 1 x) ^ (1 + α) -
          x ^ 2 * (gaussianPDFReal 0 1 x) ^ (1 + α) := by
    ext x
    rw [deriv_gaussianPDFReal_zero_one, gaussianPDFReal_zero_one_abs]
    have hpos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_zero_one_pos x
    have hrp : gaussianPDFReal 0 1 x * (gaussianPDFReal 0 1 x) ^ α =
        (gaussianPDFReal 0 1 x) ^ (1 + α) := by
      rw [add_comm, Real.rpow_add_one hpos.ne', mul_comm]
    calc (gaussianPDFReal 0 1 x + |x| * (-|x| * gaussianPDFReal 0 1 x)) *
          (gaussianPDFReal 0 1 x) ^ α
        = (gaussianPDFReal 0 1 x * (gaussianPDFReal 0 1 x) ^ α) -
            (|x| ^ 2) * (gaussianPDFReal 0 1 x * (gaussianPDFReal 0 1 x) ^ α) := by ring
      _ = _ := by rw [sq_abs, hrp]
  have hint0 : Integrable (fun x : ℝ ↦ (gaussianPDFReal 0 1 x) ^ (1 + α)) := by
    simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 0 hα
  have hint1 : Integrable (fun x : ℝ ↦ x ^ 2 * (gaussianPDFReal 0 1 x) ^ (1 + α)) := by
    simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 1 hα
  rw [hcongr, integral_sub hint0 hint1, integral_gaussianPDFReal_rpow hα,
    integral_sq_mul_gaussianPDFReal_rpow hα]
  have hrp1 : (1 + α) ^ (-(1 : ℝ) / 2) = (1 + α) * (1 + α) ^ (-(3 : ℝ) / 2) := by
    conv_lhs => rw [show (-(1 : ℝ) / 2 : ℝ) = 1 + (-(3 : ℝ) / 2) by norm_num,
      Real.rpow_one_add' h1a.le (by norm_num)]
  rw [hrp1]; ring

/-- Exact standard normal evaluation of repaired `dpdScaleSecondMoment` for $\alpha > -1$:
$B_\alpha^\phi = (2\pi)^{-\alpha/2} (1 + \alpha)^{-5/2} (2 + \alpha^2)$. -/
theorem dpdScaleSecondMoment_gaussianPDFReal {α : ℝ} (hα : -1 < α) :
    dpdScaleSecondMoment (gaussianPDFReal 0 1) α =
      (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(5 : ℝ) / 2) * (2 + α ^ 2) := by
  have h1a : 0 < 1 + α := by linarith
  rw [dpdScaleSecondMoment_def]
  have h1 : (∫ x : ℝ, (gaussianPDFReal 0 1 |x|) ^ (1 + α)) =
      (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(1 : ℝ) / 2) := by
    simp_rw [gaussianPDFReal_zero_one_abs]
    exact integral_gaussianPDFReal_rpow hα
  rw [h1, integral_gauss_cross hα, integral_gauss_rpow_pow_four hα]
  have hrp1 : (1 + α) ^ (-(1 : ℝ) / 2) = (1 + α) ^ 2 * (1 + α) ^ (-(5 : ℝ) / 2) := by
    conv_lhs => rw [show (-(1 : ℝ) / 2 : ℝ) = 2 + (-(5 : ℝ) / 2) by norm_num,
      Real.rpow_add h1a, Real.rpow_two]
  have hrp2 : (1 + α) ^ (-(3 : ℝ) / 2) = (1 + α) * (1 + α) ^ (-(5 : ℝ) / 2) := by
    conv_lhs => rw [show (-(3 : ℝ) / 2 : ℝ) = 1 + (-(5 : ℝ) / 2) by norm_num,
      Real.rpow_one_add' h1a.le (by norm_num)]
  rw [hrp1, hrp2]; ring

/-- Exact standard normal evaluation of the literal printed Eq. (18) formula for $\alpha > -1$:
$(2\pi)^{-\alpha/2} (1 + \alpha)^{-5/2} (6 + 4\alpha + \alpha^2)$. -/
theorem dpdScaleSecondMomentPrinted_gaussianPDFReal {α : ℝ} (hα : -1 < α) :
    dpdScaleSecondMomentPrinted (gaussianPDFReal 0 1) α =
      (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(5 : ℝ) / 2) * (6 + 4 * α + α ^ 2) := by
  have h1a : 0 < 1 + α := by linarith
  rw [dpdScaleSecondMomentPrinted_def]
  have h1 : (∫ x : ℝ, (gaussianPDFReal 0 1 |x|) ^ (1 + α)) =
      (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(1 : ℝ) / 2) := by
    simp_rw [gaussianPDFReal_zero_one_abs]
    exact integral_gaussianPDFReal_rpow hα
  rw [h1, integral_gauss_cross hα, integral_gauss_rpow_pow_four hα]
  have hrp1 : (1 + α) ^ (-(1 : ℝ) / 2) = (1 + α) ^ 2 * (1 + α) ^ (-(5 : ℝ) / 2) := by
    conv_lhs => rw [show (-(1 : ℝ) / 2 : ℝ) = 2 + (-(5 : ℝ) / 2) by norm_num,
      Real.rpow_add h1a, Real.rpow_two]
  have hrp2 : (1 + α) ^ (-(3 : ℝ) / 2) = (1 + α) * (1 + α) ^ (-(5 : ℝ) / 2) := by
    conv_lhs => rw [show (-(3 : ℝ) / 2 : ℝ) = 1 + (-(5 : ℝ) / 2) by norm_num,
      Real.rpow_one_add' h1a.le (by norm_num)]
  rw [hrp1, hrp2]; ring

/-- Counterexample refuting Eq. (18) (`arXiv:2510.19583v1`, line 305) for every $\alpha > -1$ on
`gaussianPDFReal 0 1`: the printed `- 2` formula exceeds the repaired `+ 2` moment strictly. -/
theorem dpdScaleSecondMoment_gaussianPDFReal_ne_printed {α : ℝ} (hα : -1 < α) :
    dpdScaleSecondMoment (gaussianPDFReal 0 1) α ≠
      dpdScaleSecondMomentPrinted (gaussianPDFReal 0 1) α := by
  rw [dpdScaleSecondMoment_gaussianPDFReal hα, dpdScaleSecondMomentPrinted_gaussianPDFReal hα]
  have h1a : 0 < 1 + α := by linarith
  have hpos : 0 < (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(5 : ℝ) / 2) := by positivity
  exact ne_of_lt (mul_lt_mul_of_pos_left (by linarith) hpos)

/-- Strict positivity of the Gaussian scale variance term
$\frac{2+4\alpha^2}{(1+2\alpha)^{5/2}} - \frac{\alpha^2}{(1+\alpha)^3}$ and of
$B_{2\alpha}^\phi - (A_\alpha^\phi)^2$ for every $\alpha \ge 0$. -/
theorem gaussian_scale_variance_pos {α : ℝ} (hα : 0 ≤ α) :
    0 < (2 + 4 * α ^ 2) / (1 + 2 * α) ^ ((5 : ℝ) / 2) - α ^ 2 / (1 + α) ^ 3 ∧
      0 < dpdScaleSecondMoment (gaussianPDFReal 0 1) (2 * α) -
        (dpdScaleFirstMoment (gaussianPDFReal 0 1) α) ^ 2 := by
  have h1a : 0 < 1 + α := by linarith
  have h12a : 0 < 1 + 2 * α := by linarith
  have hsqrt : Real.sqrt (1 + 2 * α) ≤ 1 + α := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hpow52 : (1 + 2 * α) ^ ((5 : ℝ) / 2) ≤ (1 + 2 * α) ^ 2 * (1 + α) := by
    rw [show ((5 : ℝ) / 2 : ℝ) = 2 + (1 / 2 : ℝ) by norm_num, Real.rpow_add h12a,
      Real.rpow_two, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left hsqrt (sq_nonneg _)
  have hpoly : 0 < (2 + 4 * α ^ 2) * (1 + α) ^ 2 - α ^ 2 * (1 + 2 * α) ^ 2 := by
    have heq : (2 + 4 * α ^ 2) * (1 + α) ^ 2 - α ^ 2 * (1 + 2 * α) ^ 2 =
        2 + 4 * α + 5 * α ^ 2 + 4 * α ^ 3 := by ring
    rw [heq]; positivity
  have hnum : α ^ 2 * (1 + 2 * α) ^ ((5 : ℝ) / 2) < (2 + 4 * α ^ 2) * (1 + α) ^ 3 := by
    have h1 : α ^ 2 * (1 + 2 * α) ^ ((5 : ℝ) / 2) ≤
        α ^ 2 * ((1 + 2 * α) ^ 2 * (1 + α)) := mul_le_mul_of_nonneg_left hpow52 (sq_nonneg _)
    have h2 : α ^ 2 * ((1 + 2 * α) ^ 2 * (1 + α)) < (2 + 4 * α ^ 2) * (1 + α) ^ 3 := by
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hdiff_pos : 0 < (2 + 4 * α ^ 2) / (1 + 2 * α) ^ ((5 : ℝ) / 2) - α ^ 2 / (1 + α) ^ 3 := by
    rw [sub_pos, div_lt_div_iff₀ (pow_pos h1a 3) (Real.rpow_pos_of_pos h12a _)]
    exact hnum
  refine ⟨hdiff_pos, ?_⟩
  rw [dpdScaleSecondMoment_gaussianPDFReal (by linarith),
    dpdScaleFirstMoment_gaussianPDFReal (by linarith)]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpi2 : ((2 * Real.pi) ^ (-α / 2)) ^ 2 = (2 * Real.pi) ^ (-α) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h2pi.le]; congr 1; ring
  have h12a_neg : (1 + 2 * α) ^ (-(5 : ℝ) / 2) = ((1 + 2 * α) ^ ((5 : ℝ) / 2))⁻¹ := by
    rw [show (-(5 : ℝ) / 2 : ℝ) = -((5 : ℝ) / 2) by ring, Real.rpow_neg h12a.le]
  have h1a_neg : ((1 + α) ^ (-(3 : ℝ) / 2)) ^ 2 = ((1 + α) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1a.le,
      show (-(3 : ℝ) / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg h1a.le, Real.rpow_natCast]
  have hfactor :
      (2 * Real.pi) ^ (-(2 * α) / 2) * (1 + 2 * α) ^ (-(5 : ℝ) / 2) * (2 + (2 * α) ^ 2) -
        ((2 * Real.pi) ^ (-α / 2) * α * (1 + α) ^ (-(3 : ℝ) / 2)) ^ 2 =
      (2 * Real.pi) ^ (-α) *
        ((2 + 4 * α ^ 2) / (1 + 2 * α) ^ ((5 : ℝ) / 2) - α ^ 2 / (1 + α) ^ 3) := by
    simp only [mul_pow]
    rw [hpi2, h12a_neg, h1a_neg, show -(2 * α) / 2 = -α by ring]
    ring
  rw [hfactor]
  exact mul_pos (Real.rpow_pos_of_pos h2pi _) hdiff_pos

/-- Exact evaluation of Eq. (16) (`dicmrZeroThresholdRatio`) for `gaussianPDFReal 0 1`
($\alpha \ge 0$): note the denominator $(1 + \alpha)^{1/2} (1 + 2\alpha)^{3/2}$ rather than
$(1 + \alpha)^{7/2}$ printed on line 313. -/
theorem dicmrZeroThresholdRatio_gaussianPDFReal {α : ℝ} (hα : 0 ≤ α) (c : ℝ) :
    dicmrZeroThresholdRatio (gaussianPDFReal 0 1) α c =
      ((1 + c) / (2 * Real.sqrt c)) *
        ((2 + α ^ 2) / ((1 + α) ^ ((1 : ℝ) / 2) * (1 + 2 * α) ^ ((3 : ℝ) / 2))) *
        (((2 + 4 * α ^ 2) / (1 + 2 * α) ^ ((5 : ℝ) / 2) -
          α ^ 2 / (1 + α) ^ 3) ^ (-(1 : ℝ) / 2)) := by
  have h1a : 0 < 1 + α := by linarith
  have h12a : 0 < 1 + 2 * α := by linarith
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [dicmrZeroThresholdRatio_def, dpdPenaltyConst_gaussianPDFReal (by linarith),
    dpdPenaltyConst_gaussianPDFReal (by linarith),
    densityPowerIntegral_gaussianPDFReal (by linarith),
    dpdScaleSecondMoment_gaussianPDFReal (by linarith),
    dpdScaleSecondMoment_gaussianPDFReal (by linarith),
    dpdScaleFirstMoment_gaussianPDFReal (by linarith)]
  have hpi_neg : (2 * Real.pi) ^ (-α) = ((2 * Real.pi) ^ (-α / 2)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h2pi.le]; congr 1; ring
  have h12a_neg : (1 + 2 * α) ^ (-(5 : ℝ) / 2) = ((1 + 2 * α) ^ ((5 : ℝ) / 2))⁻¹ := by
    rw [show (-(5 : ℝ) / 2 : ℝ) = -((5 : ℝ) / 2) by ring, Real.rpow_neg h12a.le]
  have h1a_sq : ((1 + α) ^ (-(3 : ℝ) / 2)) ^ 2 = ((1 + α) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1a.le,
      show (-(3 : ℝ) / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg h1a.le, Real.rpow_natCast]
  have hrad :
      (2 * Real.pi) ^ (-(2 * α) / 2) * (1 + 2 * α) ^ (-(5 : ℝ) / 2) * (2 + (2 * α) ^ 2) -
        ((2 * Real.pi) ^ (-α / 2) * α * (1 + α) ^ (-(3 : ℝ) / 2)) ^ 2 =
      ((2 * Real.pi) ^ (-α / 2)) ^ 2 *
        ((2 + 4 * α ^ 2) / (1 + 2 * α) ^ ((5 : ℝ) / 2) - α ^ 2 / (1 + α) ^ 3) := by
    simp only [mul_pow]
    rw [← hpi_neg, h12a_neg, h1a_sq, show -(2 * α) / 2 = -α by ring]
    ring
  set R := (2 + 4 * α ^ 2) / (1 + 2 * α) ^ ((5 : ℝ) / 2) - α ^ 2 / (1 + α) ^ 3
  have hR : 0 < R := (gaussian_scale_variance_pos hα).1
  have hsqrt_R : Real.sqrt R = R ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow R
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg h2pi.le _), hsqrt_R]
  have hpi_ne : (2 * Real.pi) ^ (-α / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
  have hpi2_ne : (2 * Real.pi) ^ (-(2 * α) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
  have hpi_cancel : (2 * Real.pi) ^ (-(2 * α) / 2) / ((2 * Real.pi) ^ (-α / 2) *
      (2 * Real.pi) ^ (-α / 2)) = 1 := by
    rw [← Real.rpow_add h2pi, show -α / 2 + -α / 2 = -(2 * α) / 2 by ring, div_self hpi2_ne]
  have h1a_comb : (1 + α) ^ (-(5 : ℝ) / 2) / ((1 + α) ^ (-(3 : ℝ) / 2) *
      (1 + α) ^ (-(1 : ℝ) / 2)) = (1 + α) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_add h1a, show -(3 : ℝ) / 2 + -(1 : ℝ) / 2 = -2 by norm_num,
      ← Real.rpow_sub h1a]; congr 1; norm_num
  have hinv_a : (1 + α) ^ (-(1 : ℝ) / 2) = ((1 + α) ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show (-(1 : ℝ) / 2 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg h1a.le]
  have hinv_2a : (1 + 2 * α) ^ (-(3 : ℝ) / 2) = ((1 + 2 * α) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show (-(3 : ℝ) / 2 : ℝ) = -((3 : ℝ) / 2) by ring, Real.rpow_neg h12a.le]
  have hinv_R : R ^ (-(1 : ℝ) / 2) = (R ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show (-(1 : ℝ) / 2 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hR.le]
  rw [hinv_R]
  calc ((1 + c) / (2 * Real.sqrt c)) *
        ((2 * Real.pi) ^ (-(2 * α) / 2) * (1 + 2 * α) ^ (-(3 : ℝ) / 2) /
          ((2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(3 : ℝ) / 2) *
            ((2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(1 : ℝ) / 2)))) *
        ((2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(5 : ℝ) / 2) * (2 + α ^ 2) /
          ((2 * Real.pi) ^ (-α / 2) * R ^ ((1 : ℝ) / 2)))
      = ((1 + c) / (2 * Real.sqrt c)) *
          ((2 * Real.pi) ^ (-(2 * α) / 2) /
            ((2 * Real.pi) ^ (-α / 2) * (2 * Real.pi) ^ (-α / 2))) *
          ((2 * Real.pi) ^ (-α / 2) / (2 * Real.pi) ^ (-α / 2)) *
          ((1 + α) ^ (-(5 : ℝ) / 2) /
            ((1 + α) ^ (-(3 : ℝ) / 2) * (1 + α) ^ (-(1 : ℝ) / 2))) *
          (1 + 2 * α) ^ (-(3 : ℝ) / 2) * (2 + α ^ 2) * (R ^ ((1 : ℝ) / 2))⁻¹ := by ring
    _ = ((1 + c) / (2 * Real.sqrt c)) * 1 * 1 * (1 + α) ^ (-(1 : ℝ) / 2) *
          (1 + 2 * α) ^ (-(3 : ℝ) / 2) * (2 + α ^ 2) * (R ^ ((1 : ℝ) / 2))⁻¹ := by
        rw [hpi_cancel, div_self hpi_ne, h1a_comb]
    _ = ((1 + c) / (2 * Real.sqrt c)) *
          ((2 + α ^ 2) / ((1 + α) ^ ((1 : ℝ) / 2) * (1 + 2 * α) ^ ((3 : ℝ) / 2))) *
          (R ^ ((1 : ℝ) / 2))⁻¹ := by
        rw [hinv_a, hinv_2a]; ring

/-- Counterexample refuting the Gaussian formula on line 313 of `arXiv:2510.19583v1` for every
$\alpha > 0$ and $c > 0$. -/
theorem dicmrZeroThresholdRatio_gaussianPDFReal_ne_line313 {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    dicmrZeroThresholdRatio (gaussianPDFReal 0 1) α c ≠
      dicmrZeroThresholdRatioLine313 α c := by
  rw [dicmrZeroThresholdRatio_gaussianPDFReal hα.le c, dicmrZeroThresholdRatioLine313_def]
  have h1a : 0 < 1 + α := by linarith
  have h12a : 0 < 1 + 2 * α := by linarith
  have hR : 0 < (2 + 4 * α ^ 2) / (1 + 2 * α) ^ ((5 : ℝ) / 2) - α ^ 2 / (1 + α) ^ 3 :=
    (gaussian_scale_variance_pos hα.le).1
  have hlt_base : 1 + 2 * α < (1 + α) ^ 2 := by nlinarith
  have hlt_pow : (1 + 2 * α) ^ ((3 : ℝ) / 2) < ((1 + α) ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow h12a.le hlt_base (by norm_num)
  have h3_eq : ((1 + α) ^ 2) ^ ((3 : ℝ) / 2) = (1 + α) ^ (3 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1a.le]; norm_num
  have h72 : (1 + α) ^ ((7 : ℝ) / 2) = (1 + α) ^ ((1 : ℝ) / 2) * (1 + α) ^ (3 : ℝ) := by
    rw [← Real.rpow_add h1a]; congr 1; norm_num
  have hlt_den :
      (1 + α) ^ ((1 : ℝ) / 2) * (1 + 2 * α) ^ ((3 : ℝ) / 2) < (1 + α) ^ ((7 : ℝ) / 2) := by
    rw [h72]
    exact mul_lt_mul_of_pos_left (h3_eq ▸ hlt_pow) (Real.rpow_pos_of_pos h1a _)
  have hpos_c : 0 < (1 + c) / (2 * Real.sqrt c) := by positivity
  have hpos_R : 0 < ((2 + 4 * α ^ 2) / (1 + 2 * α) ^ ((5 : ℝ) / 2) -
      α ^ 2 / (1 + α) ^ 3) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hR _
  have hpos_num : 0 < 2 + α ^ 2 := by positivity
  have hlt_frac :
      (2 + α ^ 2) / (1 + α) ^ ((7 : ℝ) / 2) <
        (2 + α ^ 2) / ((1 + α) ^ ((1 : ℝ) / 2) * (1 + 2 * α) ^ ((3 : ℝ) / 2)) :=
    div_lt_div_of_pos_left hpos_num (by positivity) hlt_den
  exact ne_of_gt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt_frac hpos_c) hpos_R)

/-- Symmetry of the Figure 1 threshold ratio $t_\alpha(c)$ under $c \mapsto c^{-1}$. -/
theorem dicmrZeroThresholdRatio_inv (f : ℝ → ℝ) (α : ℝ) {c : ℝ} (hc : 0 < c) :
    dicmrZeroThresholdRatio f α c⁻¹ = dicmrZeroThresholdRatio f α c := by
  rw [dicmrZeroThresholdRatio_def, dicmrZeroThresholdRatio_def]
  have hsq : Real.sqrt c⁻¹ = (Real.sqrt c)⁻¹ := Real.sqrt_inv c
  have hc0 : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  rw [show (1 + c⁻¹) / (2 * Real.sqrt c⁻¹) = (1 + c) / (2 * Real.sqrt c) by
    rw [hsq]; field_simp [hc.ne', hc0]; rw [Real.sq_sqrt hc.le]; ring]

/-- Monotonicity of `dicmrZeroLowerBoundFormula` on $t_1 \le t_2$ for $0 < t_1$. -/
theorem dicmrZeroLowerBoundFormula_mono {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h : t₁ ≤ t₂) :
    dicmrZeroLowerBoundFormula t₁ ≤ dicmrZeroLowerBoundFormula t₂ := by
  rw [dicmrZeroLowerBoundFormula_def, dicmrZeroLowerBoundFormula_def]
  have hpow : t₂ ^ (-2 : ℝ) ≤ t₁ ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (ht₁.trans_le h).le,
      Real.rpow_neg ht₁.le, Real.rpow_natCast, Real.rpow_natCast]
    exact inv_anti₀ (sq_pos_of_pos ht₁) (sq_le_sq' (by linarith) h)
  have hmax : max (0 : ℝ) (1 - t₁ ^ (-2 : ℝ)) ≤ max (0 : ℝ) (1 - t₂ ^ (-2 : ℝ)) :=
    max_le_max le_rfl (sub_le_sub_left hpow 1)
  linarith

/-! ## Appendix A.2 (Line 605): Symmetric Gaussian Chebyshev Tail Bound -/

/-- One-sided Chebyshev tail bound for a centered normal random variable $Z \sim \mathcal{N}(0, v)$:
$\mathbb{P}(Z \ge t\sqrt{v}) \le \frac{1}{2 t^2}$ for $v > 0, t > 0$ (correcting line 605 of
`arXiv:2510.19583v1`, which cites Berry–Esseen). -/
theorem gaussianReal_zero_prob_gt_le {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    (gaussianReal 0 v.toNNReal).real {x : ℝ | t * Real.sqrt v ≤ x} ≤ 1 / (2 * t ^ 2) := by
  have hv_ne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  let μ : Measure ℝ := gaussianReal 0 v.toNNReal
  have hμ_def : μ =
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 v.toNNReal x) := by
    rw [show μ = gaussianReal 0 v.toNNReal from rfl, gaussianReal_of_var_ne_zero 0 hv_ne,
      gaussianPDF_def]
  let a : ℝ := t * Real.sqrt v
  have ha : 0 < a := mul_pos ht (Real.sqrt_pos.mpr hv)
  have hp_meas : Measurable (gaussianPDFReal 0 v.toNNReal) :=
    measurable_gaussianPDFReal 0 v.toNNReal
  have hp_even : ∀ x : ℝ, gaussianPDFReal 0 v.toNNReal (-x) = gaussianPDFReal 0 v.toNNReal x :=
    fun x ↦ by simp [gaussianPDFReal_def]
  have hsymm : μ.real (Set.Ici a) = μ.real (Set.Iic (-a)) := by
    rw [← integral_indicator_one (measurableSet_Ici : MeasurableSet (Set.Ici a)),
      ← integral_indicator_one (measurableSet_Iic : MeasurableSet (Set.Iic (-a)))]
    change (∫ x, (Set.Ici a).indicator (1 : ℝ → ℝ) x ∂μ) =
      ∫ x, (Set.Iic (-a)).indicator (1 : ℝ → ℝ) x ∂μ
    rw [hμ_def,
      integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_neg_eq_self (fun x : ℝ ↦
        (ENNReal.ofReal (gaussianPDFReal 0 v.toNNReal x)).toReal •
          (Set.Iic (-a)).indicator (1 : ℝ → ℝ) x) volume]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hind : (Set.Iic (-a)).indicator (1 : ℝ → ℝ) (-x) =
        (Set.Ici a).indicator (1 : ℝ → ℝ) x := by
      simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ici, Pi.one_apply]
      split_ifs with h1 h2 h2 <;> first | rfl | exfalso; linarith
    simp only [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul,
      hp_even x, hind]
  have hdisj : Disjoint (Set.Ici a) (Set.Iic (-a)) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [Set.mem_Ici.mp h1, Set.mem_Iic.mp h2]
  have hunion : Set.Ici a ∪ Set.Iic (-a) = {x : ℝ | a ≤ |x|} := by
    ext x; simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_ofPred_eq, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have h2eq : 2 * μ.real (Set.Ici a) = μ.real {x : ℝ | a ≤ |x|} := by
    rw [two_mul, hsymm]
    conv_lhs => rw [← hsymm]
    rw [← hunion, measureReal_union hdisj measurableSet_Iic, hsymm]
  have hcheb : μ.real {x : ℝ | a ≤ |x|} ≤ v / a ^ 2 := by
    have hmem : MemLp (id : ℝ → ℝ) 2 μ := memLp_id_gaussianReal 2
    have hmean : μ[(id : ℝ → ℝ)] = 0 := integral_id_gaussianReal
    have hvar : Var[id; μ] = v := variance_id_gaussianReal.trans (Real.coe_toNNReal v hv.le)
    have hset : {x : ℝ | a ≤ |x|} = {x : ℝ | a ≤ |id x - μ[(id : ℝ → ℝ)]|} := by
      ext x; simp only [Set.mem_ofPred_eq]; rw [hmean, sub_zero, id_eq]
    rw [hset, Measure.real]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (meas_ge_le_variance_div_sq hmem ha)).trans ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)), hvar]
  have hva : v / a ^ 2 = 1 / t ^ 2 := by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt hv.le]; field_simp [hv.ne', ht.ne']
  rw [hva] at hcheb
  have hhalf : (1 / t ^ 2) / 2 = 1 / (2 * t ^ 2) := by ring
  change μ.real (Set.Ici a) ≤ 1 / (2 * t ^ 2)
  linarith [h2eq, hcheb, hhalf]

/-! ## Analytic Taylor, Gaussian Bound, and Fourth-Moment Tools -/

/-- Universal cubic lower bound for the exponential function:
$1 + t + \frac{t^2}{2} + \frac{t^3}{6} \le e^t$ for every $t \in \mathbb{R}$. -/
theorem exp_sub_one_ge_cubic (t : ℝ) : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
  let h₁ : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2)
  have hd₁ : ∀ u : ℝ, HasDerivAt h₁ (Real.exp u - (1 + u)) u := fun u ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 2) (1 + u) u := by
      have h0 := ((hasDerivAt_id u).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const (2 : ℝ))
      refine h0.congr_deriv ?_
      simp
    exact (Real.hasDerivAt_exp u).sub hp
  have h₁_mono : Monotone h₁ := monotone_of_deriv_nonneg
    (fun u ↦ (hd₁ u).differentiableAt) fun u ↦ by
      rw [(hd₁ u).deriv]; linarith [Real.add_one_le_exp u]
  have h₁_0 : h₁ 0 = 0 := by simp [h₁]
  let h₂ : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)
  have hd₂ : ∀ u : ℝ, HasDerivAt h₂ (h₁ u) u := fun u ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 2 + x ^ 3 / 6)
        (1 + u + u ^ 2 / 2) u := by
      have hp1 : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 2) (1 + u) u := by
        exact (((hasDerivAt_id u).const_add (1 : ℝ)).add
          ((hasDerivAt_pow 2 u).div_const (2 : ℝ))).congr_deriv (by simp)
      have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (u ^ 2 / 2) u :=
        ((hasDerivAt_pow 3 u).div_const (6 : ℝ)).congr_deriv (by push_cast; ring)
      exact hp1.add hp2
    exact (Real.hasDerivAt_exp u).sub hp
  have h₂_anti : AntitoneOn h₂ (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
    (fun u _ ↦ (hd₂ u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hd₂ u).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by
      rw [(hd₂ u).deriv]; rw [interior_Iic] at hu
      exact h₁_0 ▸ h₁_mono (le_of_lt hu)
  have h₂_mono : MonotoneOn h₂ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ ↦ (hd₂ u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hd₂ u).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by
      rw [(hd₂ u).deriv]; rw [interior_Ici] at hu
      exact h₁_0 ▸ h₁_mono (le_of_lt hu)
  have h₂_0 : h₂ 0 = 0 := by simp [h₂]
  have hge : 0 ≤ h₂ t := by
    rcases le_total t 0 with ht | ht
    · exact h₂_0 ▸ h₂_anti ht (Set.mem_Iic.mpr le_rfl) ht
    · exact h₂_0 ▸ h₂_mono (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp [h₂] at hge; linarith

/-- Explicit uniform upper bounds on $|y|^k \phi(y)^\alpha$ ($k = 1, 2, 3, 4$) for $\alpha > 0$. -/
theorem abs_pow_mul_gaussianPDFReal_rpow_le {α : ℝ} (hα : 0 < α) (y : ℝ) :
    y ^ 2 * (gaussianPDFReal 0 1 y) ^ α ≤ (2 / α) * (2 * Real.pi) ^ (-α / 2) ∧
      |y| * (gaussianPDFReal 0 1 y) ^ α ≤ (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2) ∧
      y ^ 4 * (gaussianPDFReal 0 1 y) ^ α ≤ (4 / α) ^ 2 * (2 * Real.pi) ^ (-α / 2) ∧
      |y| ^ 3 * (gaussianPDFReal 0 1 y) ^ α ≤
        (1 + (4 / α) ^ 2) * (2 * Real.pi) ^ (-α / 2) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpi_nn : 0 ≤ (2 * Real.pi) ^ (-α / 2) := Real.rpow_nonneg h2pi.le _
  have hphi_eq : (gaussianPDFReal 0 1 y) ^ α =
      (2 * Real.pi) ^ (-α / 2) * Real.exp (-(α / 2) * y ^ 2) := by
    rw [gaussianPDFReal_zero_one_eq,
      Real.mul_rpow (Real.rpow_nonneg h2pi.le _) (Real.exp_pos _).le,
      ← Real.rpow_mul h2pi.le, ← Real.exp_mul]
    congr 1 <;> congr 1 <;> ring
  have hle1 : Real.exp (-(α / 2) * y ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
  have h2 : y ^ 2 * Real.exp (-(α / 2) * y ^ 2) ≤ 2 / α := by
    have hexp := Real.add_one_le_exp ((α / 2) * y ^ 2)
    have hexp' : (α / 2) * y ^ 2 ≤ Real.exp ((α / 2) * y ^ 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hexp'
      (inv_nonneg.mpr (Real.exp_pos ((α / 2) * y ^ 2)).le)
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne', ← Real.exp_neg, show -((α / 2) * y ^ 2) =
      -(α / 2) * y ^ 2 by ring] at hmul
    exact (le_div_iff₀ hα).mpr (by linarith)
  have h1 : |y| * Real.exp (-(α / 2) * y ^ 2) ≤ 1 + 2 / α := by
    have habs : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y]
    calc |y| * Real.exp (-(α / 2) * y ^ 2) ≤ (1 + y ^ 2) * Real.exp (-(α / 2) * y ^ 2) :=
          mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ = Real.exp (-(α / 2) * y ^ 2) + y ^ 2 * Real.exp (-(α / 2) * y ^ 2) := by ring
      _ ≤ 1 + 2 / α := add_le_add hle1 h2
  have h4 : y ^ 4 * Real.exp (-(α / 2) * y ^ 2) ≤ (4 / α) ^ 2 := by
    have hq : 0 ≤ (α / 4) * y ^ 2 := by positivity
    have hx : (α / 4) * y ^ 2 ≤ Real.exp ((α / 4) * y ^ 2) := by
      linarith [Real.add_one_le_exp ((α / 4) * y ^ 2)]
    have hx2 : ((α / 4) * y ^ 2) ^ 2 ≤ Real.exp (2 * ((α / 4) * y ^ 2)) := by
      calc ((α / 4) * y ^ 2) ^ 2 ≤ (Real.exp ((α / 4) * y ^ 2)) ^ 2 := pow_le_pow_left₀ hq hx 2
        _ = Real.exp ((α / 4) * y ^ 2 + (α / 4) * y ^ 2) := by rw [sq, ← Real.exp_add]
        _ = Real.exp (2 * ((α / 4) * y ^ 2)) := by congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right hx2
      (inv_nonneg.mpr (Real.exp_pos (2 * ((α / 4) * y ^ 2))).le)
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne', ← Real.exp_neg] at hmul
    have hexp_eq : -(2 * ((α / 4) * y ^ 2)) = -(α / 2) * y ^ 2 := by ring
    rw [hexp_eq] at hmul
    have hpos_a : 0 < (α / 4) ^ 2 := by positivity
    calc y ^ 4 * Real.exp (-(α / 2) * y ^ 2)
        = ((α / 4) ^ 2)⁻¹ * (((α / 4) * y ^ 2) ^ 2 * Real.exp (-(α / 2) * y ^ 2)) := by
          field_simp [hα.ne']
      _ ≤ ((α / 4) ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos_a.le)
      _ = (4 / α) ^ 2 := by field_simp [hα.ne']
  have h3 : |y| ^ 3 * Real.exp (-(α / 2) * y ^ 2) ≤ 1 + (4 / α) ^ 2 := by
    have hle_y3 : |y| ^ 3 ≤ 1 + y ^ 4 := by
      rcases le_total |y| 1 with hy | hy
      · have hy4 : 0 ≤ y ^ 4 := by positivity
        linarith [pow_le_one₀ (abs_nonneg y) hy (n := 3)]
      · have hle3 : |y| ^ 3 * 1 ≤ |y| ^ 3 * |y| := mul_le_mul_of_nonneg_left hy (by positivity)
        have h4eq : |y| ^ 3 * |y| = y ^ 4 := by
          calc |y| ^ 3 * |y| = (|y| ^ 2) ^ 2 := by ring
            _ = (y ^ 2) ^ 2 := by rw [sq_abs]
            _ = y ^ 4 := by ring
        linarith
    calc |y| ^ 3 * Real.exp (-(α / 2) * y ^ 2) ≤
          (1 + y ^ 4) * Real.exp (-(α / 2) * y ^ 2) :=
          mul_le_mul_of_nonneg_right hle_y3 (Real.exp_pos _).le
      _ = Real.exp (-(α / 2) * y ^ 2) + y ^ 4 * Real.exp (-(α / 2) * y ^ 2) := by ring
      _ ≤ 1 + (4 / α) ^ 2 := add_le_add hle1 h4
  rw [hphi_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [h2, hpi_nn]
  · nlinarith [h1, hpi_nn]
  · nlinarith [h4, hpi_nn]
  · nlinarith [h3, hpi_nn]

/-- Uniform deterministic sixth-power Gaussian bound
$y^6 \phi(y)^\alpha \le (6 / \alpha)^3 (2\pi)^{-\alpha/2}$ for $\alpha > 0$. -/
theorem pow_six_mul_gaussianPDFReal_rpow_le {α : ℝ} (hα : 0 < α) (y : ℝ) :
    y ^ 6 * (gaussianPDFReal 0 1 y) ^ α ≤ (6 / α) ^ 3 * (2 * Real.pi) ^ (-α / 2) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpi_nn : 0 ≤ (2 * Real.pi) ^ (-α / 2) := Real.rpow_nonneg h2pi.le _
  have hphi_eq : (gaussianPDFReal 0 1 y) ^ α =
      (2 * Real.pi) ^ (-α / 2) * Real.exp (-(α / 2) * y ^ 2) := by
    rw [gaussianPDFReal_zero_one_eq,
      Real.mul_rpow (Real.rpow_nonneg h2pi.le _) (Real.exp_pos _).le,
      ← Real.rpow_mul h2pi.le, ← Real.exp_mul]
    congr 1 <;> congr 1 <;> ring
  have hq : 0 ≤ (α / 6) * y ^ 2 := by positivity
  have hx : (α / 6) * y ^ 2 ≤ Real.exp ((α / 6) * y ^ 2) := by
    linarith [Real.add_one_le_exp ((α / 6) * y ^ 2)]
  have hx3 : ((α / 6) * y ^ 2) ^ 3 ≤ Real.exp ((α / 2) * y ^ 2) := by
    calc ((α / 6) * y ^ 2) ^ 3 ≤ (Real.exp ((α / 6) * y ^ 2)) ^ 3 := pow_le_pow_left₀ hq hx 3
      _ = Real.exp ((α / 6) * y ^ 2 + (α / 6) * y ^ 2) * Real.exp ((α / 6) * y ^ 2) := by
        rw [pow_succ, sq, ← Real.exp_add]
      _ = Real.exp ((α / 2) * y ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_right hx3
    (inv_nonneg.mpr (Real.exp_pos ((α / 2) * y ^ 2)).le)
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne', ← Real.exp_neg,
    show -((α / 2) * y ^ 2) = -(α / 2) * y ^ 2 by ring] at hmul
  have h6 : y ^ 6 * Real.exp (-(α / 2) * y ^ 2) ≤ (6 / α) ^ 3 := by
    have hpos_a : 0 < (α / 6) ^ 3 := by positivity
    calc y ^ 6 * Real.exp (-(α / 2) * y ^ 2)
        = ((α / 6) ^ 3)⁻¹ * (((α / 6) * y ^ 2) ^ 3 * Real.exp (-(α / 2) * y ^ 2)) := by
          field_simp [hα.ne']
      _ ≤ ((α / 6) ^ 3)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos_a.le)
      _ = (6 / α) ^ 3 := by field_simp [hα.ne']
  rw [hphi_eq]
  nlinarith [h6, hpi_nn]

private lemma integrable_finsetSum_fn {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun ω ↦ ∑ i ∈ (∅ : Finset ι), f i ω) = (0 : Ω → ℝ) from
      funext fun _ ↦ Finset.sum_empty]
    exact integrable_zero Ω ℝ P
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum_fn {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum_fn s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- General fourth-moment bound $\mathbb{E}\bigl[(\sum_{j} A_j B_j)^4\bigr] \le 3 M_A^4 S_B^2$ for
centered bounded variables $A_j = \varphi(E_{\mathrm{row}(j)})$ independent of $B$ across disjoint
coordinates of an `iIndepFun` family `E`. -/
theorem integral_sum_mul_pow_four_le
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {E : ι → Ω → ℝ} (hindep : iIndepFun E P) (hE_meas : ∀ t, Measurable (E t))
    (T₀ : Finset ι) {row : Fin p → ι} (hrow_inj : Function.Injective row)
    (hrow_not : ∀ j, row j ∉ T₀) {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M_A : ℝ}
    (hφ_bd : ∀ z : ℝ, |φ z| ≤ M_A) (hmean : ∀ j, ∫ ω, φ (E (row j) ω) ∂P = 0)
    {B : Fin p → Ω → ℝ} (hB_meas : ∀ j, ∃ ψ : (T₀ → ℝ) → ℝ, Measurable ψ ∧
      ∀ ω, B j ω = ψ fun t ↦ E t.1 ω) {S_B : ℝ} (hS_B : 0 ≤ S_B)
    (hB_sum : ∀ ω, ∑ j : Fin p, (B j ω) ^ 2 ≤ S_B) :
    ∫ ω, (∑ j : Fin p, φ (E (row j) ω) * B j ω) ^ 4 ∂P ≤ 3 * M_A ^ 4 * S_B ^ 2 := by
  classical
  have hM_A : 0 ≤ M_A := (abs_nonneg _).trans (hφ_bd 0)
  let A : Fin p → Ω → ℝ := fun j ω ↦ φ (E (row j) ω)
  have hA_meas : ∀ j, Measurable (A j) := fun j ↦ hφ_meas.comp (hE_meas (row j))
  have hB_m : ∀ j, Measurable (B j) := fun j ↦ by
    obtain ⟨ψ, hψ_m, hψ_eq⟩ := hB_meas j
    rw [show B j = fun ω ↦ ψ fun t ↦ E t.1 ω from funext hψ_eq]
    exact hψ_m.comp (Measurable.of_eval fun t ↦ hE_meas t.1)
  have hB_bd : ∀ j ω, |B j ω| ≤ Real.sqrt S_B := fun j ω ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      ((Finset.single_le_sum (f := fun k ↦ (B k ω) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (hB_sum ω))
  let T : Fin p → Fin p → Fin p → Fin p → Ω → ℝ := fun j₁ j₂ j₃ j₄ ω ↦
    A j₁ ω * A j₂ ω * A j₃ ω * A j₄ ω * (B j₁ ω * B j₂ ω * B j₃ ω * B j₄ ω)
  have hT_int (j₁ j₂ j₃ j₄ : Fin p) : Integrable (T j₁ j₂ j₃ j₄) P := by
    refine Integrable.of_bound
      (((((hA_meas j₁).mul (hA_meas j₂)).mul (hA_meas j₃)).mul (hA_meas j₄)).mul
        ((((hB_m j₁).mul (hB_m j₂)).mul (hB_m j₃)).mul (hB_m j₄))).aestronglyMeasurable
      (M_A ^ 4 * (Real.sqrt S_B) ^ 4) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, show T j₁ j₂ j₃ j₄ ω =
      (A j₁ ω * A j₂ ω * A j₃ ω * A j₄ ω) * (B j₁ ω * B j₂ ω * B j₃ ω * B j₄ ω) by rfl,
      abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
    have hA4 : |A j₁ ω| * |A j₂ ω| * |A j₃ ω| * |A j₄ ω| ≤ M_A ^ 4 := by
      have h12 := mul_le_mul (hφ_bd (E (row j₁) ω)) (hφ_bd (E (row j₂) ω)) (abs_nonneg _) hM_A
      have h34 := mul_le_mul (hφ_bd (E (row j₃) ω)) (hφ_bd (E (row j₄) ω)) (abs_nonneg _) hM_A
      calc |A j₁ ω| * |A j₂ ω| * |A j₃ ω| * |A j₄ ω|
          = (|A j₁ ω| * |A j₂ ω|) * (|A j₃ ω| * |A j₄ ω|) := by ring
        _ ≤ (M_A * M_A) * (M_A * M_A) := mul_le_mul h12 h34 (by positivity) (by positivity)
        _ = M_A ^ 4 := by ring
    have hB4 : |B j₁ ω| * |B j₂ ω| * |B j₃ ω| * |B j₄ ω| ≤ (Real.sqrt S_B) ^ 4 := by
      have h12 := mul_le_mul (hB_bd j₁ ω) (hB_bd j₂ ω) (abs_nonneg _) (Real.sqrt_nonneg _)
      have h34 := mul_le_mul (hB_bd j₃ ω) (hB_bd j₄ ω) (abs_nonneg _) (Real.sqrt_nonneg _)
      calc |B j₁ ω| * |B j₂ ω| * |B j₃ ω| * |B j₄ ω|
          = (|B j₁ ω| * |B j₂ ω|) * (|B j₃ ω| * |B j₄ ω|) := by ring
        _ ≤ (Real.sqrt S_B * Real.sqrt S_B) * (Real.sqrt S_B * Real.sqrt S_B) :=
            mul_le_mul h12 h34 (by positivity) (by positivity)
        _ = (Real.sqrt S_B) ^ 4 := by ring
    exact mul_le_mul hA4 hB4 (by positivity) (by positivity)
  have h_iso (a b c d : Fin p) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
      ∫ ω, T a b c d ω ∂P = 0 := by
    obtain ⟨ψa, hψa_m, hψa_eq⟩ := hB_meas a
    obtain ⟨ψb, hψb_m, hψb_eq⟩ := hB_meas b
    obtain ⟨ψc, hψc_m, hψc_eq⟩ := hB_meas c
    obtain ⟨ψd, hψd_m, hψd_eq⟩ := hB_meas d
    let S : Finset ι := {row a}
    let U : Finset ι := T₀ ∪ {row b, row c, row d}
    have hdisj : Disjoint S U := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union, not_or]
      refine ⟨hrow_not a, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hab (hrow_inj h), fun h ↦ hac (hrow_inj h), fun h ↦ had (hrow_inj h)⟩
    have hind := hindep.indepFun_finset S U hdisj hE_meas
    let gL : (S → ℝ) → ℝ := fun f ↦ φ (f ⟨row a, Finset.mem_singleton_self _⟩)
    let gR : (U → ℝ) → ℝ := fun f ↦
      φ (f ⟨row b, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩) *
      φ (f ⟨row c, Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _))⟩) *
      φ (f ⟨row d, Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩) *
      (ψa (fun t ↦ f ⟨t.1, Finset.mem_union_left _ t.2⟩) *
       ψb (fun t ↦ f ⟨t.1, Finset.mem_union_left _ t.2⟩) *
       ψc (fun t ↦ f ⟨t.1, Finset.mem_union_left _ t.2⟩) *
       ψd (fun t ↦ f ⟨t.1, Finset.mem_union_left _ t.2⟩))
    have hgL_m : Measurable gL := hφ_meas.comp (measurable_pi_apply _)
    have hm_sub : Measurable (fun (f : U → ℝ) (t : T₀) ↦
        f ⟨t.1, Finset.mem_union_left _ t.2⟩) :=
      Measurable.of_eval fun t ↦ measurable_pi_apply _
    have hgR_m : Measurable gR :=
      ((((hφ_meas.comp (measurable_pi_apply _)).mul
        (hφ_meas.comp (measurable_pi_apply _))).mul
        (hφ_meas.comp (measurable_pi_apply _))).mul
        ((((hψa_m.comp hm_sub).mul (hψb_m.comp hm_sub)).mul
          (hψc_m.comp hm_sub)).mul (hψd_m.comp hm_sub)))
    have hcomp := hind.comp hgL_m hgR_m
    let rest : Ω → ℝ := gR ∘ fun ω (u : U) ↦ E u.1 ω
    have hR_m : Measurable rest := hgR_m.comp (Measurable.of_eval fun u ↦ hE_meas u.1)
    have h_eq : T a b c d = fun ω ↦ (gL ∘ fun ω (s : S) ↦ E s.1 ω) ω *
        (gR ∘ fun ω (u : U) ↦ E u.1 ω) ω := by
      ext ω; dsimp only [T, Function.comp_def, gL, gR, A]
      rw [hψa_eq ω, hψb_eq ω, hψc_eq ω, hψd_eq ω]; ring
    rw [h_eq, hcomp.integral_fun_mul_eq_mul_integral (hA_meas a).aestronglyMeasurable
      hR_m.aestronglyMeasurable]
    rw [show ∫ ω, (gL ∘ fun ω (s : S) ↦ E s.1 ω) ω ∂P = 0 from hmean a, zero_mul]
  have hpow_eq (ω : Ω) : (∑ j : Fin p, φ (E (row j) ω) * B j ω) ^ 4 =
      ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p, T j₁ j₂ j₃ j₄ ω := by
    rw [show (∑ j : Fin p, φ (E (row j) ω) * B j ω) ^ 4 =
        (∑ j : Fin p, A j ω * B j ω) * (∑ j : Fin p, A j ω * B j ω) *
          (∑ j : Fin p, A j ω * B j ω) * (∑ j : Fin p, A j ω * B j ω) by dsimp [A]; ring]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ ?_
    dsimp only [T]; ring
  rw [show (fun ω ↦ (∑ j : Fin p, φ (E (row j) ω) * B j ω) ^ 4) =
      fun ω ↦ ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p, T j₁ j₂ j₃ j₄ ω from
    funext hpow_eq]
  have hsum_int : ∀ j₁ j₂ j₃, Integrable (fun ω ↦ ∑ j₄ : Fin p, T j₁ j₂ j₃ j₄ ω) P :=
    fun j₁ j₂ j₃ ↦ integrable_finsetSum_fn _ fun j₄ _ ↦ hT_int j₁ j₂ j₃ j₄
  have hsum_int2 : ∀ j₁ j₂, Integrable
      (fun ω ↦ ∑ j₃ : Fin p, ∑ j₄ : Fin p, T j₁ j₂ j₃ j₄ ω) P :=
    fun j₁ j₂ ↦ integrable_finsetSum_fn _ fun j₃ _ ↦ hsum_int j₁ j₂ j₃
  have hsum_int3 : ∀ j₁, Integrable
      (fun ω ↦ ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p, T j₁ j₂ j₃ j₄ ω) P :=
    fun j₁ ↦ integrable_finsetSum_fn _ fun j₂ _ ↦ hsum_int2 j₁ j₂
  rw [integral_finsetSum_fn _ fun j₁ _ ↦ hsum_int3 j₁]
  simp_rw [integral_finsetSum_fn _ fun j₂ _ ↦ hsum_int2 _ j₂,
    integral_finsetSum_fn _ fun j₃ _ ↦ hsum_int _ _ j₃,
    integral_finsetSum_fn _ fun j₄ _ ↦ hT_int _ _ _ j₄]
  let P1 (j₁ j₂ j₃ j₄ : Fin p) : ℝ :=
    if j₁ = j₂ ∧ j₃ = j₄ then M_A ^ 4 * ∫ ω, (B j₁ ω) ^ 2 * (B j₃ ω) ^ 2 ∂P else 0
  let P2 (j₁ j₂ j₃ j₄ : Fin p) : ℝ :=
    if j₁ = j₃ ∧ j₂ = j₄ then M_A ^ 4 * ∫ ω, (B j₁ ω) ^ 2 * (B j₂ ω) ^ 2 ∂P else 0
  let P3 (j₁ j₂ j₃ j₄ : Fin p) : ℝ :=
    if j₁ = j₄ ∧ j₂ = j₃ then M_A ^ 4 * ∫ ω, (B j₁ ω) ^ 2 * (B j₂ ω) ^ 2 ∂P else 0
  have hBsq_int (a b : Fin p) : Integrable (fun ω ↦ (B a ω) ^ 2 * (B b ω) ^ 2) P :=
    Integrable.of_bound (((hB_m a).pow_const 2).mul ((hB_m b).pow_const 2)).aestronglyMeasurable
      (S_B ^ 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have ha : (B a ω) ^ 2 ≤ S_B :=
          (Finset.single_le_sum (f := fun k ↦ (B k ω) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)).trans (hB_sum ω)
        have hb : (B b ω) ^ 2 ≤ S_B :=
          (Finset.single_le_sum (f := fun k ↦ (B k ω) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)).trans (hB_sum ω)
        exact (mul_le_mul ha hb (sq_nonneg _) hS_B).trans_eq (sq S_B).symm)
  have hT_4123 (a b c d : Fin p) : T a b c d = T d a b c := funext fun ω ↦ by dsimp [T]; ring
  have hT_3124 (a b c d : Fin p) : T a b c d = T c a b d := funext fun ω ↦ by dsimp [T]; ring
  have hT_2134 (a b c d : Fin p) : T a b c d = T b a c d := funext fun ω ↦ by dsimp [T]; ring
  have hP_nn (a b : Fin p) : 0 ≤ M_A ^ 4 * ∫ ω, (B a ω) ^ 2 * (B b ω) ^ 2 ∂P :=
    mul_nonneg (pow_nonneg hM_A 4) (integral_nonneg fun _ ↦ by positivity)
  have hterm_le (j₁ j₂ j₃ j₄ : Fin p) :
      (∫ ω, T j₁ j₂ j₃ j₄ ω ∂P) ≤ P1 j₁ j₂ j₃ j₄ + P2 j₁ j₂ j₃ j₄ + P3 j₁ j₂ j₃ j₄ := by
    have hP1_nn : 0 ≤ P1 j₁ j₂ j₃ j₄ := by
      dsimp [P1]; split_ifs; exacts [hP_nn _ _, le_rfl]
    have hP2_nn : 0 ≤ P2 j₁ j₂ j₃ j₄ := by
      dsimp [P2]; split_ifs; exacts [hP_nn _ _, le_rfl]
    have hP3_nn : 0 ≤ P3 j₁ j₂ j₃ j₄ := by
      dsimp [P3]; split_ifs; exacts [hP_nn _ _, le_rfl]
    have hbd_pair (a b : Fin p) (hT_eq : ∀ ω, T j₁ j₂ j₃ j₄ ω =
        (A a ω) ^ 2 * (A b ω) ^ 2 * ((B a ω) ^ 2 * (B b ω) ^ 2)) :
        (∫ ω, T j₁ j₂ j₃ j₄ ω ∂P) ≤ M_A ^ 4 * ∫ ω, (B a ω) ^ 2 * (B b ω) ^ 2 ∂P := by
      have hint_rhs : Integrable (fun ω ↦ M_A ^ 4 * ((B a ω) ^ 2 * (B b ω) ^ 2)) P :=
        (hBsq_int a b).const_mul _
      refine (integral_mono (hT_int j₁ j₂ j₃ j₄) hint_rhs fun ω ↦ ?_).trans_eq
        (integral_const_mul _ _)
      rw [hT_eq ω]
      have ha2 : (A a ω) ^ 2 ≤ M_A ^ 2 := by
        rw [← sq_abs (A a ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd _) 2
      have hb2 : (A b ω) ^ 2 ≤ M_A ^ 2 := by
        rw [← sq_abs (A b ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd _) 2
      have hA4 : (A a ω) ^ 2 * (A b ω) ^ 2 ≤ M_A ^ 4 :=
        (mul_le_mul ha2 hb2 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right hA4 (by positivity)
    by_cases h1 : j₁ = j₂ ∧ j₃ = j₄
    · have hle := hbd_pair j₁ j₃ fun ω ↦ by dsimp [T]; rw [h1.1, h1.2]; ring
      have hP1_eq : P1 j₁ j₂ j₃ j₄ = M_A ^ 4 * ∫ ω, (B j₁ ω) ^ 2 * (B j₃ ω) ^ 2 ∂P := by
        dsimp [P1]; split_ifs; rfl
      linarith
    · by_cases h2 : j₁ = j₃ ∧ j₂ = j₄
      · have hle := hbd_pair j₁ j₂ fun ω ↦ by dsimp [T]; rw [h2.1, h2.2]; ring
        have hP2_eq : P2 j₁ j₂ j₃ j₄ = M_A ^ 4 * ∫ ω, (B j₁ ω) ^ 2 * (B j₂ ω) ^ 2 ∂P := by
          dsimp [P2]; split_ifs; rfl
        linarith
      · by_cases h3 : j₁ = j₄ ∧ j₂ = j₃
        · have hle := hbd_pair j₁ j₂ fun ω ↦ by dsimp [T]; rw [h3.1, h3.2]; ring
          have hP3_eq : P3 j₁ j₂ j₃ j₄ = M_A ^ 4 * ∫ ω, (B j₁ ω) ^ 2 * (B j₂ ω) ^ 2 ∂P := by
            dsimp [P3]; split_ifs; rfl
          linarith
        · have hzero : ∫ ω, T j₁ j₂ j₃ j₄ ω ∂P = 0 := by
            by_cases h12 : j₁ = j₂
            · have h34 : j₃ ≠ j₄ := fun h ↦ h1 ⟨h12, h⟩
              by_cases h31 : j₃ = j₁
              · rw [hT_4123]
                exact h_iso j₄ j₁ j₂ j₃ (by rw [← h31]; exact h34.symm)
                  (by rw [← h12, ← h31]; exact h34.symm) h34.symm
              · by_cases h32 : j₃ = j₂
                · exact absurd (h32.trans h12.symm) h31
                · rw [hT_3124]; exact h_iso j₃ j₁ j₂ j₄ h31 h32 h34
            · by_cases h13 : j₁ = j₃
              · have h24 : j₂ ≠ j₄ := fun h ↦ h2 ⟨h13, h⟩
                by_cases h21 : j₂ = j₁
                · exact absurd h21.symm h12
                · by_cases h23 : j₂ = j₃
                  · exact absurd (h23.trans h13.symm) h21
                  · rw [hT_2134]; exact h_iso j₂ j₁ j₃ j₄ h21 h23 h24
              · by_cases h14 : j₁ = j₄
                · have h23 : j₂ ≠ j₃ := fun h ↦ h3 ⟨h14, h⟩
                  by_cases h21 : j₂ = j₁
                  · exact absurd h21.symm h12
                  · by_cases h24 : j₂ = j₄
                    · exact absurd (h24.trans h14.symm) h21
                    · rw [hT_2134]; exact h_iso j₂ j₁ j₃ j₄ h21 h23 h24
                · exact h_iso j₁ j₂ j₃ j₄ h12 h13 h14
          linarith
  have hsum_le :
      (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p, ∫ ω, T j₁ j₂ j₃ j₄ ω ∂P) ≤
        ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
          (P1 j₁ j₂ j₃ j₄ + P2 j₁ j₂ j₃ j₄ + P3 j₁ j₂ j₃ j₄) :=
    Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦
      Finset.sum_le_sum fun j₃ _ ↦ Finset.sum_le_sum fun j₄ _ ↦ hterm_le j₁ j₂ j₃ j₄
  simp_rw [Finset.sum_add_distrib] at hsum_le
  have hpair_bd : (∑ a : Fin p, ∑ b : Fin p,
      M_A ^ 4 * ∫ ω, (B a ω) ^ 2 * (B b ω) ^ 2 ∂P) ≤ M_A ^ 4 * S_B ^ 2 := by
    conv_lhs => arg 2; ext a; rw [← Finset.mul_sum]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM_A 4)
    have h_inner (a : Fin p) : Integrable (fun ω ↦ ∑ b : Fin p, (B a ω) ^ 2 * (B b ω) ^ 2) P :=
      integrable_finsetSum_fn _ fun b _ ↦ hBsq_int a b
    have h_outer : Integrable
        (fun ω ↦ ∑ a : Fin p, ∑ b : Fin p, (B a ω) ^ 2 * (B b ω) ^ 2) P :=
      integrable_finsetSum_fn _ fun a _ ↦ h_inner a
    simp_rw [← integral_finsetSum_fn _ fun b _ ↦ hBsq_int _ b,
      ← integral_finsetSum_fn _ fun a _ ↦ h_inner a]
    refine (integral_mono h_outer (integrable_const (S_B ^ 2)) fun ω ↦ ?_).trans_eq
      ((integral_const (S_B ^ 2)).trans (by simp [smul_eq_mul]))
    have hsum_sq : (∑ a : Fin p, ∑ b : Fin p, (B a ω) ^ 2 * (B b ω) ^ 2) =
        (∑ a : Fin p, (B a ω) ^ 2) ^ 2 := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum_sq]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hB_sum ω) 2
  have hS1 : (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p, P1 j₁ j₂ j₃ j₄) =
      ∑ a : Fin p, ∑ b : Fin p, M_A ^ 4 * ∫ ω, (B a ω) ^ 2 * (B b ω) ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ Finset.sum_eq_zero fun j₃ _ ↦
        Finset.sum_eq_zero fun j₄ _ ↦ by
          dsimp [P1]; split_ifs with h
          · exact absurd h.1.symm hne
          · rfl)
      (fun h ↦ absurd (Finset.mem_univ j₁) h)]
    refine Finset.sum_congr rfl fun j₃ _ ↦ ?_
    rw [Finset.sum_eq_single j₃ (fun j₄ _ hne ↦ by
        dsimp [P1]; split_ifs with h
        · exact absurd h.2.symm hne
        · rfl)
      (fun h ↦ absurd (Finset.mem_univ j₃) h)]
    dsimp [P1]; split_ifs with h
    · rfl
    · exact absurd ⟨rfl, rfl⟩ h
  have hS2 : (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p, P2 j₁ j₂ j₃ j₄) =
      ∑ a : Fin p, ∑ b : Fin p, M_A ^ 4 * ∫ ω, (B a ω) ^ 2 * (B b ω) ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j₁ (fun j₃ _ hne ↦ Finset.sum_eq_zero fun j₂ _ ↦
        Finset.sum_eq_zero fun j₄ _ ↦ by
          dsimp [P2]; split_ifs with h
          · exact absurd h.1.symm hne
          · rfl)
      (fun h ↦ absurd (Finset.mem_univ j₁) h)]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Finset.sum_eq_single j₂ (fun j₄ _ hne ↦ by
        dsimp [P2]; split_ifs with h
        · exact absurd h.2.symm hne
        · rfl)
      (fun h ↦ absurd (Finset.mem_univ j₂) h)]
    dsimp [P2]; split_ifs with h
    · rfl
    · exact absurd ⟨rfl, rfl⟩ h
  have hS3 : (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p, P3 j₁ j₂ j₃ j₄) =
      ∑ a : Fin p, ∑ b : Fin p, M_A ^ 4 * ∫ ω, (B a ω) ^ 2 * (B b ω) ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    conv_lhs => arg 2; ext j₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j₁ (fun j₄ _ hne ↦ Finset.sum_eq_zero fun j₂ _ ↦
        Finset.sum_eq_zero fun j₃ _ ↦ by
          dsimp [P3]; split_ifs with h
          · exact absurd h.1.symm hne
          · rfl)
      (fun h ↦ absurd (Finset.mem_univ j₁) h)]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Finset.sum_eq_single j₂ (fun j₃ _ hne ↦ by
        dsimp [P3]; split_ifs with h
        · exact absurd h.2.symm hne
        · rfl)
      (fun h ↦ absurd (Finset.mem_univ j₂) h)]
    dsimp [P3]; split_ifs with h
    · rfl
    · exact absurd ⟨rfl, rfl⟩ h
  have hp1 : (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p, P1 j₁ j₂ j₃ j₄) ≤
      M_A ^ 4 * S_B ^ 2 := hS1 ▸ hpair_bd
  have hp2 : (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p, P2 j₁ j₂ j₃ j₄) ≤
      M_A ^ 4 * S_B ^ 2 := hS2 ▸ hpair_bd
  have hp3 : (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p, P3 j₁ j₂ j₃ j₄) ≤
      M_A ^ 4 * S_B ^ 2 := hS3 ▸ hpair_bd
  linarith

end Papers.arxiv_2510_19583
