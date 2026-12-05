module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Solal Martin, Emilie Chouzenoux,
Víctor Elvira, "A novel sequential method for building upper and lower bounds of moments
of distributions", arXiv:2512.01761 (v2), https://arxiv.org/abs/2512.01761. Original paper
copyright (c) 2025-2026 Solal Martin, Emilie Chouzenoux, Víctor Elvira, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.StdNormal.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Closed-Form Monomial Moments of Gaussian and Truncated Gaussian Distributions

This module formalizes Appendix A of Solal Martin, Emilie Chouzenoux, and Víctor Elvira,
*"A novel sequential method for building upper and lower bounds of moments of distributions"*
(`arXiv:2512.01761v2`), under standard Lean axioms.

We establish:
1. **Standard normal density and cumulative distribution function bridges**: building on the
   canonical `ProbabilityTheory.stdNormalPDF` and `ProbabilityTheory.stdNormalCDF` imported from
   `PaperLib.Probability.Distributions.StdNormal.Basic`, positivity of interval increments
   (`stdNormalCDF_sub_pos`) and `⟨σ ^ 2, sq_nonneg σ⟩`-specialized standardization identities
   connecting `gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩` and
   `cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)` to `ProbabilityTheory.stdNormalPDF` and
   `ProbabilityTheory.stdNormalCDF`.
2. **Closed-form monomial moments of Gaussian laws (Appendix A.1)**: vanishing of odd centered
   moments, double-factorial and factorial-ratio formulas for even centered moments, and the finite
   even-binomial expansion of general raw moments `∫ x, x ^ k ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩`,
   alongside their Lebesgue density counterparts.
3. **Conditional monomial moments of truncated Gaussian laws (Appendix A.2)**: the conditional
   expectation `truncGaussMoment μ σ a b k` with respect to
   `(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)[|Set.Icc a b]`, its interval-integral and `Set.Icc`
   set-integral ratio representations, unnormalized interval monomial recurrences on `a..b`,
   Orjebin's two-term moment recurrence (both in integer-indexed form `truncGaussMomentInt` with
   `m_{-1} = 0`, `m_0 = 1` for all `1 ≤ k` and in natural-indexed form for `k + 2`), and the
   explicit first and second truncated moments `m_1` and `m_2`.

## Main declarations

* `gaussianPDFReal_sq_eq_stdNormalPDF`, `mul_gaussianPDFReal_eq_stdNormalPDF`,
  `stdNormalCDF_sub_pos`, `cdf_gaussianReal_sq_eq_stdNormalCDF`,
  `intervalIntegral_gaussianPDFReal_eq_stdNormalCDF_sub`,
  `setIntegral_Icc_gaussianPDFReal_eq_stdNormalCDF_sub`.
* `integral_pow_two_mul_add_one_gaussianReal_zero`,
  `integral_pow_two_mul_add_one_mul_gaussianPDFReal_zero`,
  `doubleFactorial_two_mul_sub_one_eq`, `integral_pow_two_mul_gaussianReal_zero`,
  `integral_pow_two_mul_mul_gaussianPDFReal_zero`,
  `integral_pow_two_mul_gaussianReal_zero_factorial`,
  `integral_pow_two_mul_mul_gaussianPDFReal_zero_factorial`,
  `integral_pow_gaussianReal_eq_sum`, `integral_pow_mul_gaussianPDFReal_eq_sum`.
* `intervalIntegral_mul_gaussianPDFReal`,
  `intervalIntegral_pow_add_two_mul_gaussianPDFReal`,
  `intervalIntegral_sq_mul_gaussianPDFReal`,
  `intervalIntegral_pow_mul_gaussianPDFReal_recurrence`.
* `truncGaussMoment`, `truncGaussMoment_def`, `truncGaussMoment_eq_setIntegral_div`,
  `truncGaussMoment_eq_div`, `truncGaussMoment_zero`, `truncGaussMomentInt`,
  `truncGaussMomentInt_def`, `truncGaussMomentInt_natCast`,
  `truncGaussMomentInt_neg_one`, `truncGaussMomentInt_of_neg`,
  `truncGaussMomentInt_zero`, `truncGaussMoment_one`, `truncGaussMoment_add_two`,
  `truncGaussMoment_recurrence`, `truncGaussMoment_two`.

## Source correspondence

* Appendix A (`\label{app:gaussian_moments}`, `Appendix_truncated_gaussian.tex` of
  `arXiv:2512.01761v2`):
  * Subsection A.1 (`Appendix_truncated_gaussian.tex`, lines 3–17):
    * Centered odd moments vanish (line 8):
      `integral_pow_two_mul_add_one_gaussianReal_zero`,
      `integral_pow_two_mul_add_one_mul_gaussianPDFReal_zero`.
    * Centered even moments via double factorial and factorial quotient (lines 8–11):
      `doubleFactorial_two_mul_sub_one_eq`,
      `integral_pow_two_mul_gaussianReal_zero`,
      `integral_pow_two_mul_mul_gaussianPDFReal_zero`,
      `integral_pow_two_mul_gaussianReal_zero_factorial`,
      `integral_pow_two_mul_mul_gaussianPDFReal_zero_factorial`.
    * General `k`-th raw moment expansion (lines 12–16):
      `integral_pow_gaussianReal_eq_sum`,
      `integral_pow_mul_gaussianPDFReal_eq_sum`.
  * Subsection A.2 (`Appendix_truncated_gaussian.tex`, lines 19–40):
    * Standard normal density `\phi` and cumulative distribution function `\Phi` (line 31):
      canonical `ProbabilityTheory.stdNormalPDF` and `ProbabilityTheory.stdNormalCDF` (imported
      from `PaperLib.Probability.Distributions.StdNormal.Basic`), together with
      `stdNormalCDF_sub_pos`.
    * Conditional `k`-th moment `m_k := \mathbb{E}[X^k \mid a \le X \le b]` (lines 21–24):
      `truncGaussMoment`, `truncGaussMoment_eq_setIntegral_div`, `truncGaussMoment_eq_div`,
      `truncGaussMoment_zero`, `truncGaussMomentInt`, `truncGaussMomentInt_neg_one`,
      `truncGaussMomentInt_natCast`.
    * Orjebin recursive formula for `m_k` and unnormalized interval integrals (lines 25–29):
      `intervalIntegral_mul_gaussianPDFReal`,
      `intervalIntegral_pow_add_two_mul_gaussianPDFReal`,
      `intervalIntegral_pow_mul_gaussianPDFReal_recurrence`,
      `truncGaussMoment_recurrence`, `truncGaussMoment_add_two`.
    * Explicit formulas for `m_1` and `m_2` (lines 33–40):
      `intervalIntegral_sq_mul_gaussianPDFReal`,
      `truncGaussMoment_one`, `truncGaussMoment_two`.
-/

@[expose] public section

namespace Papers.arxiv_2512_01761

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Real

private lemma nnreal_sq_ne_zero_of_ne_zero {σ : ℝ} (hσ : σ ≠ 0) :
    (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
  NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ)

/-! ### 1. Standard Normal PDF and CDF Bridges -/

section StdNormal

/-- Standardization of a Gaussian Lebesgue density with mean `μ` and positive standard deviation
`σ > 0` in terms of `ProbabilityTheory.stdNormalPDF`:
`gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x = stdNormalPDF ((x - μ) / σ) / σ`. -/
theorem gaussianPDFReal_sq_eq_stdNormalPDF {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x = stdNormalPDF ((x - μ) / σ) / σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  change gaussianPDFReal μ v x = stdNormalPDF ((x - μ) / σ) / σ
  rw [gaussianPDFReal_eq_stdNormalPDF μ v x, hv_coe, Real.sqrt_sq hσ.le]

/-- Scaling identity `σ ^ 2 * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
σ * stdNormalPDF ((x - μ) / σ)` for `0 < σ`. -/
theorem mul_gaussianPDFReal_eq_stdNormalPDF {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    σ ^ 2 * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x = σ * stdNormalPDF ((x - μ) / σ) := by
  rw [gaussianPDFReal_sq_eq_stdNormalPDF hσ]
  have hσ_ne : σ ≠ 0 := hσ.ne'
  field_simp [hσ_ne]

/-- For `α < β`, the standard normal cumulative distribution increment `Φ(β) - Φ(α)` is strictly
positive. -/
theorem stdNormalCDF_sub_pos {α β : ℝ} (h : α < β) :
    0 < stdNormalCDF β - stdNormalCDF α :=
  sub_pos.mpr (strictMono_stdNormalCDF h)

/-- Standardization of a Gaussian cumulative distribution function with mean `μ` and positive
standard deviation `σ > 0`:
`cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x = stdNormalCDF ((x - μ) / σ)`. -/
theorem cdf_gaussianReal_sq_eq_stdNormalCDF {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x = stdNormalCDF ((x - μ) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hv : v ≠ 0 := nnreal_sq_ne_zero_of_ne_zero hσ.ne'
  change cdf (gaussianReal μ v) x = stdNormalCDF ((x - μ) / σ)
  rw [cdf_gaussianReal_eq_stdNormalCDF μ hv x, hv_coe, Real.sqrt_sq hσ.le]

private lemma continuous_gaussianPDFReal_all (μ : ℝ) (v : ℝ≥0) :
    Continuous (gaussianPDFReal μ v) := by
  rw [gaussianPDFReal_def]
  fun_prop

/-- Over any oriented interval `a..b`, a Gaussian density with mean `μ` and positive standard
deviation `σ > 0` integrates to `Φ((b - μ) / σ) - Φ((a - μ) / σ)`. -/
theorem intervalIntegral_gaussianPDFReal_eq_stdNormalCDF_sub {μ σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    ∫ x in a..b, gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ stdNormalCDF ((y - μ) / σ))
        (gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ (y - μ) / σ) (1 / σ) x :=
      ((hasDerivAt_id' x).sub_const μ).div_const σ
    have hcomp : HasDerivAt (fun y ↦ stdNormalCDF ((y - μ) / σ))
        (stdNormalPDF ((x - μ) / σ) * (1 / σ)) x :=
      (hasDerivAt_stdNormalCDF ((x - μ) / σ)).comp x hlin
    rwa [← div_eq_mul_one_div, ← gaussianPDFReal_sq_eq_stdNormalPDF hσ x] at hcomp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_gaussianPDFReal_all μ ⟨σ ^ 2, sq_nonneg σ⟩).intervalIntegrable a b)

/-- Over `[a, b]` with `a ≤ b`, a Gaussian density with mean `μ` and positive standard deviation
`σ > 0` integrates to `Φ((b - μ) / σ) - Φ((a - μ) / σ)`. -/
theorem setIntegral_Icc_gaussianPDFReal_eq_stdNormalCDF_sub {μ σ a b : ℝ}
    (hσ : 0 < σ) (hab : a ≤ b) :
    ∫ x in Set.Icc a b, gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral_gaussianPDFReal_eq_stdNormalCDF_sub hσ a b]

end StdNormal

/-! ### 2. Appendix A.1: Closed-Form Monomial Moments of Gaussian Distributions -/

section GaussianMonomialMoments

private lemma integral_mul_gaussianPDFReal_eq_integral_gaussianReal {μ σ : ℝ} (hσ : σ ≠ 0)
    (f : ℝ → ℝ) :
    ∫ x, f x * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      ∫ x, f x ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change (∫ x, f x * gaussianPDFReal μ v x) = ∫ x, f x ∂gaussianReal μ v
  rw [integral_gaussianReal_eq_integral_smul (nnreal_sq_ne_zero_of_ne_zero hσ)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- Every odd raw moment of a centered real Gaussian distribution `gaussianReal 0 v` vanishes. -/
@[scoped simp]
theorem integral_pow_two_mul_add_one_gaussianReal_zero (v : ℝ≥0) (k : ℕ) :
    ∫ x, x ^ (2 * k + 1) ∂gaussianReal 0 v = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v k
  simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero] using h

/-- Lebesgue density form of vanishing odd centered Gaussian moments: for every `σ : ℝ` and
`k : ℕ`, `∫ x, x ^ (2 * k + 1) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x = 0`. -/
@[scoped simp]
theorem integral_pow_two_mul_add_one_mul_gaussianPDFReal_zero (σ : ℝ) (k : ℕ) :
    ∫ x, x ^ (2 * k + 1) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x = 0 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change (∫ x, x ^ (2 * k + 1) * gaussianPDFReal 0 v x) = 0
  rcases eq_or_ne v 0 with hv0 | hv
  · rw [hv0]
    simp
  · have heq : (∫ x, x ^ (2 * k + 1) * gaussianPDFReal 0 v x) =
        ∫ x, x ^ (2 * k + 1) ∂gaussianReal 0 v := by
      rw [integral_gaussianReal_eq_integral_smul hv]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    rw [heq, integral_pow_two_mul_add_one_gaussianReal_zero]

private lemma factorial_two_mul_eq_doubleFactorial :
    ∀ k : ℕ, (2 * k).factorial = (2 * k - 1)‼ * (2 ^ k * k.factorial)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      have ih := factorial_two_mul_eq_doubleFactorial (k + 1)
      have h1 : 2 * (k + 2) = (2 * k + 3) + 1 := by omega
      have h2 : 2 * k + 3 = (2 * (k + 1)) + 1 := by omega
      have h3 : 2 * (k + 2) - 1 = (2 * k + 1) + 2 := by omega
      have h4 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, ih]
      rw [h3, Nat.doubleFactorial_add_two, h4, Nat.factorial_succ (k + 1), pow_succ]
      ring

/-- Double-factorial to factorial-ratio identity `(2k - 1)‼ = (2k)! / (2^k k!)` over `ℝ` for all
`k : ℕ` (including `k = 0`, where both sides equal `1`). -/
theorem doubleFactorial_two_mul_sub_one_eq (k : ℕ) :
    ((2 * k - 1)‼ : ℝ) = ((2 * k).factorial : ℝ) / (2 ^ k * (k.factorial : ℝ)) := by
  have hne : (2 : ℝ) ^ k * (k.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k two_ne_zero) (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  rw [eq_div_iff hne]
  exact_mod_cast (factorial_two_mul_eq_doubleFactorial k).symm

/-- Closed-form even moment of a centered Gaussian distribution in double-factorial form:
`∫ x, x ^ (2 * k) ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ = σ ^ (2 * k) * (2 * k - 1)‼`. -/
theorem integral_pow_two_mul_gaussianReal_zero (σ : ℝ) (k : ℕ) :
    ∫ x, x ^ (2 * k) ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ =
      σ ^ (2 * k) * ((2 * k - 1)‼ : ℝ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  change (∫ x, x ^ (2 * k) ∂gaussianReal 0 v) = σ ^ (2 * k) * ((2 * k - 1)‼ : ℝ)
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v k
  simp only [sub_zero] at h
  rw [h, hv_coe, ← pow_mul]

/-- Lebesgue density form of the even centered Gaussian moment formula in double-factorial form
for `0 < σ`. -/
theorem integral_pow_two_mul_mul_gaussianPDFReal_zero {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∫ x, x ^ (2 * k) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x =
      σ ^ (2 * k) * ((2 * k - 1)‼ : ℝ) := by
  rw [integral_mul_gaussianPDFReal_eq_integral_gaussianReal hσ.ne',
    integral_pow_two_mul_gaussianReal_zero]

/-- Closed-form even moment of a centered Gaussian distribution in factorial-ratio form:
`∫ x, x ^ (2 * k) ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ = σ ^ (2 * k) * ((2 * k)! / (2^k k!))`. -/
theorem integral_pow_two_mul_gaussianReal_zero_factorial (σ : ℝ) (k : ℕ) :
    ∫ x, x ^ (2 * k) ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ =
      σ ^ (2 * k) * (((2 * k).factorial : ℝ) / (2 ^ k * (k.factorial : ℝ))) := by
  rw [integral_pow_two_mul_gaussianReal_zero, doubleFactorial_two_mul_sub_one_eq]

/-- Lebesgue density form of the even centered Gaussian moment formula in factorial-ratio form
for `0 < σ`. -/
theorem integral_pow_two_mul_mul_gaussianPDFReal_zero_factorial {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∫ x, x ^ (2 * k) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x =
      σ ^ (2 * k) * (((2 * k).factorial : ℝ) / (2 ^ k * (k.factorial : ℝ))) := by
  rw [integral_mul_gaussianPDFReal_eq_integral_gaussianReal hσ.ne',
    integral_pow_two_mul_gaussianReal_zero_factorial]

private lemma integrable_sub_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (i : ℕ) :
    Integrable (fun x : ℝ ↦ (x - μ) ^ i) (gaussianReal μ v) := by
  have hg : Integrable (fun y : ℝ ↦ y ^ i) ((gaussianReal μ v).map (fun x ↦ x - μ)) := by
    rw [gaussianReal_map_sub_const, sub_self]
    exact TauCeti.integrable_pow_gaussianReal 0 v i
  exact (integrable_map_measure (continuous_pow i).aestronglyMeasurable
    (by fun_prop : Measurable fun x : ℝ ↦ x - μ).aemeasurable).mp hg

private lemma sum_range_succ_of_odd_eq_zero (f : ℕ → ℝ) (hodd : ∀ m, f (2 * m + 1) = 0) :
    ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), f i = ∑ j ∈ Finset.range (k / 2 + 1), f (2 * j)
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, sum_range_succ_of_odd_eq_zero f hodd k]
      rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hdiv1 : k / 2 + 1 = m := by omega
        have hdiv2 : (k + 1) / 2 = m := by omega
        have h2m : k + 1 = 2 * m := by omega
        rw [hdiv1, hdiv2, h2m, Finset.sum_range_succ]
      · have hdiv : (k + 1) / 2 = k / 2 := by omega
        rw [hdiv, hm, hodd m, add_zero]

/-- Explicit closed-form `k`-th raw moment of `gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩` for general
mean `μ : ℝ`, scale `σ : ℝ`, and order `k : ℕ`:
`E[X^k] = ∑ j ∈ range (k / 2 + 1), (k.choose (2 * j)) * μ ^ (k - 2 * j) * σ ^ (2 * j) *
(2 * j - 1)‼`. -/
theorem integral_pow_gaussianReal_eq_sum (μ σ : ℝ) (k : ℕ) :
    ∫ x, x ^ k ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      ∑ j ∈ Finset.range (k / 2 + 1),
        (k.choose (2 * j) : ℝ) * μ ^ (k - 2 * j) * σ ^ (2 * j) * ((2 * j - 1)‼ : ℝ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hexpand : (fun x : ℝ ↦ x ^ k) =
      fun x ↦ ∑ i ∈ Finset.range (k + 1),
        ((k.choose i : ℝ) * μ ^ (k - i)) * (x - μ) ^ i := by
    ext x
    conv_lhs => rw [← sub_add_cancel x μ, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  change (∫ x, x ^ k ∂gaussianReal μ v) = _
  rw [hexpand, integral_finsetSum _ fun i _ ↦ (integrable_sub_pow_gaussianReal μ v i).const_mul _]
  simp_rw [integral_const_mul]
  rw [sum_range_succ_of_odd_eq_zero
      (fun i ↦ (k.choose i : ℝ) * μ ^ (k - i) * ∫ x, (x - μ) ^ i ∂gaussianReal μ v)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ v j, hv_coe, ← pow_mul]
    ring
  · intro m
    have hcm := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal μ v m
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal] at hcm
    rw [hcm, mul_zero]

/-- Lebesgue density form of the general `k`-th Gaussian raw moment expansion for `0 < σ`. -/
theorem integral_pow_mul_gaussianPDFReal_eq_sum (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∫ x, x ^ k * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      ∑ j ∈ Finset.range (k / 2 + 1),
        (k.choose (2 * j) : ℝ) * μ ^ (k - 2 * j) * σ ^ (2 * j) * ((2 * j - 1)‼ : ℝ) := by
  rw [integral_mul_gaussianPDFReal_eq_integral_gaussianReal hσ.ne',
    integral_pow_gaussianReal_eq_sum]

end GaussianMonomialMoments

/-! ### 3. Appendix A.2: Moments of the Truncated Gaussian Distribution -/

section TruncatedGaussianMoments

private lemma intervalIntegrable_pow_mul_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ x ^ k * gaussianPDFReal μ v x) volume a b :=
  ((continuous_pow k).mul (continuous_gaussianPDFReal_all μ v)).intervalIntegrable a b

/-- Unnormalized first-moment interval identity for a Gaussian density (`0 < σ`, arbitrary
endpoints `a, b : ℝ`):
`∫ x in a..b, x * g(x) = μ * (Φ(β) - Φ(α)) - σ * (φ(β) - φ(α))`. -/
theorem intervalIntegral_mul_gaussianPDFReal {μ σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    ∫ x in a..b, x * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      μ * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) -
        σ * (stdNormalPDF ((b - μ) / σ) - stdNormalPDF ((a - μ) / σ)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ -σ ^ 2 * gaussianPDFReal μ v y)
        ((x - μ) * gaussianPDFReal μ v x) x := by
    intro x _
    convert (TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v x).const_mul (-σ ^ 2) using 1
    rw [hv_coe]
    field_simp [hσ2]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_id.sub continuous_const).mul
      (continuous_gaussianPDFReal_all μ v)).intervalIntegrable a b)
  have hsplit : ∫ x in a..b, (x - μ) * gaussianPDFReal μ v x =
      (∫ x in a..b, x * gaussianPDFReal μ v x) -
        μ * ∫ x in a..b, gaussianPDFReal μ v x := by
    have hfn : (fun x ↦ (x - μ) * gaussianPDFReal μ v x) =
        fun x ↦ x * gaussianPDFReal μ v x - μ * gaussianPDFReal μ v x := by
      ext x; ring
    rw [hfn, intervalIntegral.integral_sub
        (by simpa only [pow_one] using intervalIntegrable_pow_mul_gaussianPDFReal μ v 1 a b)
        ((continuous_gaussianPDFReal_all μ v).intervalIntegrable a b |>.const_mul μ),
      intervalIntegral.integral_const_mul]
  have hb : -σ ^ 2 * gaussianPDFReal μ v b = -σ * stdNormalPDF ((b - μ) / σ) := by
    linarith [mul_gaussianPDFReal_eq_stdNormalPDF (μ := μ) hσ b]
  have ha : -σ ^ 2 * gaussianPDFReal μ v a = -σ * stdNormalPDF ((a - μ) / σ) := by
    linarith [mul_gaussianPDFReal_eq_stdNormalPDF (μ := μ) hσ a]
  rw [hsplit, hb, ha, intervalIntegral_gaussianPDFReal_eq_stdNormalCDF_sub hσ a b] at hftc
  linarith

/-- Unnormalized two-step monomial recurrence on any interval `a..b` for a Gaussian density with
mean `μ` and positive standard deviation `σ > 0`:
`∫ x in a..b, x ^ (k + 2) * g(x) = (k + 1) * σ ^ 2 * (∫ x in a..b, x ^ k * g(x)) +
μ * (∫ x in a..b, x ^ (k + 1) * g(x)) - σ * (b ^ (k + 1) * φ(β) - a ^ (k + 1) * φ(α))`. -/
theorem intervalIntegral_pow_add_two_mul_gaussianPDFReal {μ σ : ℝ} (hσ : 0 < σ)
    (a b : ℝ) (k : ℕ) :
    ∫ x in a..b, x ^ (k + 2) * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      ((k : ℝ) + 1) * σ ^ 2 *
          (∫ x in a..b, x ^ k * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x) +
        μ * (∫ x in a..b, x ^ (k + 1) * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x) -
        σ * (b ^ (k + 1) * stdNormalPDF ((b - μ) / σ) -
          a ^ (k + 1) * stdNormalPDF ((a - μ) / σ)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ (-σ ^ 2 * y ^ (k + 1)) * gaussianPDFReal μ v y)
        (x ^ (k + 2) * gaussianPDFReal μ v x -
          μ * (x ^ (k + 1) * gaussianPDFReal μ v x) -
          ((k : ℝ) + 1) * σ ^ 2 * (x ^ k * gaussianPDFReal μ v x)) x := by
    intro x _
    have hu : HasDerivAt (fun y : ℝ ↦ -σ ^ 2 * y ^ (k + 1))
        (-σ ^ 2 * (((k + 1 : ℕ) : ℝ) * x ^ k)) x := by
      simpa only [Nat.add_sub_cancel] using (hasDerivAt_pow (k + 1) x).const_mul (-σ ^ 2)
    have hg := TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v x
    convert hu.mul hg using 1
    rw [hv_coe]
    push_cast
    field_simp [hσ2]
    ring
  have hi2 := intervalIntegrable_pow_mul_gaussianPDFReal μ v (k + 2) a b
  have hi1 := (intervalIntegrable_pow_mul_gaussianPDFReal μ v (k + 1) a b).const_mul μ
  have hi0 := (intervalIntegrable_pow_mul_gaussianPDFReal μ v k a b).const_mul
    (((k : ℝ) + 1) * σ ^ 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hi2.sub hi1).sub hi0)
  rw [intervalIntegral.integral_sub (hi2.sub hi1) hi0,
    intervalIntegral.integral_sub hi2 hi1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have hb : (-σ ^ 2 * b ^ (k + 1)) * gaussianPDFReal μ v b =
      -σ * (b ^ (k + 1) * stdNormalPDF ((b - μ) / σ)) := by
    calc (-σ ^ 2 * b ^ (k + 1)) * gaussianPDFReal μ v b
        = -b ^ (k + 1) * (σ ^ 2 * gaussianPDFReal μ v b) := by ring
      _ = -b ^ (k + 1) * (σ * stdNormalPDF ((b - μ) / σ)) := by
          rw [mul_gaussianPDFReal_eq_stdNormalPDF hσ b]
      _ = -σ * (b ^ (k + 1) * stdNormalPDF ((b - μ) / σ)) := by ring
  have ha : (-σ ^ 2 * a ^ (k + 1)) * gaussianPDFReal μ v a =
      -σ * (a ^ (k + 1) * stdNormalPDF ((a - μ) / σ)) := by
    calc (-σ ^ 2 * a ^ (k + 1)) * gaussianPDFReal μ v a
        = -a ^ (k + 1) * (σ ^ 2 * gaussianPDFReal μ v a) := by ring
      _ = -a ^ (k + 1) * (σ * stdNormalPDF ((a - μ) / σ)) := by
          rw [mul_gaussianPDFReal_eq_stdNormalPDF hσ a]
      _ = -σ * (a ^ (k + 1) * stdNormalPDF ((a - μ) / σ)) := by ring
  rw [hb, ha] at hftc
  linarith

/-- Unnormalized second-moment interval identity for a Gaussian density (`0 < σ`, arbitrary
endpoints `a, b : ℝ`):
`∫ x in a..b, x ^ 2 * g(x) = (μ ^ 2 + σ ^ 2) * (Φ(β) - Φ(α)) -
σ * ((μ + b) * φ(β) - (μ + a) * φ(α))`. -/
theorem intervalIntegral_sq_mul_gaussianPDFReal {μ σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    ∫ x in a..b, x ^ 2 * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      (μ ^ 2 + σ ^ 2) * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) -
        σ * ((μ + b) * stdNormalPDF ((b - μ) / σ) -
          (μ + a) * stdNormalPDF ((a - μ) / σ)) := by
  have h := intervalIntegral_pow_add_two_mul_gaussianPDFReal (μ := μ) hσ a b 0
  simp only [Nat.zero_add, Nat.cast_zero, pow_zero, one_mul, pow_one] at h
  rw [h, intervalIntegral_gaussianPDFReal_eq_stdNormalCDF_sub hσ a b,
    intervalIntegral_mul_gaussianPDFReal hσ a b]
  ring

/-- Unified unnormalized interval recurrence for `∫ x in a..b, x ^ k * gaussianPDFReal ... x`
valid for all `1 ≤ k`, `0 < σ`, and `a, b : ℝ`. -/
theorem intervalIntegral_pow_mul_gaussianPDFReal_recurrence {μ σ : ℝ} (hσ : 0 < σ)
    (a b : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in a..b, x ^ k * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      (if 2 ≤ k then
          ((k : ℝ) - 1) * σ ^ 2 *
            (∫ x in a..b, x ^ (k - 2) * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x)
        else 0) +
        μ * (∫ x in a..b, x ^ (k - 1) * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x) -
        σ * (b ^ (k - 1) * stdNormalPDF ((b - μ) / σ) -
          a ^ (k - 1) * stdNormalPDF ((a - μ) / σ)) := by
  rcases k with _ | _ | n
  · omega
  · simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, zero_add, Nat.sub_self, pow_zero, one_mul,
      pow_one]
    rw [intervalIntegral_gaussianPDFReal_eq_stdNormalCDF_sub hσ a b,
      intervalIntegral_mul_gaussianPDFReal hσ a b]
  · split_ifs with h2
    · have hsub2 : n + 1 + 1 - 2 = n := by omega
      have hsub1 : n + 1 + 1 - 1 = n + 1 := by omega
      have hadd2 : n + 1 + 1 = n + 2 := rfl
      have hcast : ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
      rw [hsub2, hsub1, hadd2, hcast]
      exact intervalIntegral_pow_add_two_mul_gaussianPDFReal hσ a b n
    · omega

private lemma setIntegral_Icc_pow_mul_gaussianPDFReal_eq_intervalIntegral {μ σ a b : ℝ}
    (hab : a ≤ b) (k : ℕ) :
    ∫ x in Set.Icc a b, x ^ k * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      ∫ x in a..b, x ^ k * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-- The `k`-th conditional raw moment `m_k := E[X^k | a ≤ X ≤ b]` of a Gaussian random variable
`X ∼ N(μ, σ²)` truncated to `[a, b]`, defined via `ProbabilityTheory.cond` on
`gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩`. -/
noncomputable def truncGaussMoment (μ σ a b : ℝ) (k : ℕ) : ℝ :=
  ∫ x, x ^ k ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)[|Set.Icc a b]

/-- Definitional unfolding of `truncGaussMoment`. -/
theorem truncGaussMoment_def (μ σ a b : ℝ) (k : ℕ) :
    truncGaussMoment μ σ a b k =
      ∫ x, x ^ k ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)[|Set.Icc a b] := by
  rw [truncGaussMoment]

/-- Set-integral ratio representation of `truncGaussMoment μ σ a b k` over `Set.Icc a b` for
`0 < σ` and `a < b`. -/
theorem truncGaussMoment_eq_setIntegral_div {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) (k : ℕ) :
    truncGaussMoment μ σ a b k =
      (∫ x in Set.Icc a b, x ^ k * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x) /
        (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hv : v ≠ 0 := nnreal_sq_ne_zero_of_ne_zero hσ.ne'
  rw [truncGaussMoment_def]
  change (∫ x, x ^ k ∂(gaussianReal μ v)[|Set.Icc a b]) =
    (∫ x in Set.Icc a b, x ^ k * gaussianPDFReal μ v x) / _
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, inv_mul_eq_div, ← measureReal_def]
  congr 1
  · rw [gaussianReal_of_var_ne_zero μ hv, restrict_withDensity measurableSet_Icc,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_gaussianPDF μ v) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [toReal_gaussianPDF, smul_eq_mul, mul_comm]
  · rw [measureReal_gaussianReal_eq_stdNormalCDF_sub μ hv hab.le
        Set.Ioo_subset_Icc_self Subset.rfl, hv_coe, Real.sqrt_sq hσ.le]

/-- Explicit interval-integral ratio representation of `truncGaussMoment μ σ a b k` for `0 < σ`
and `a < b`:
`m_k = (∫ x in a..b, x ^ k * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x) / (Φ((b - μ) / σ) -
Φ((a - μ) / σ))`. -/
theorem truncGaussMoment_eq_div {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) (k : ℕ) :
    truncGaussMoment μ σ a b k =
      (∫ x in a..b, x ^ k * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x) /
        (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) := by
  rw [truncGaussMoment_eq_setIntegral_div hσ hab k,
    setIntegral_Icc_pow_mul_gaussianPDFReal_eq_intervalIntegral hab.le k]

private lemma stdNormalCDF_sub_ne_zero_of_lt {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ) ≠ 0 :=
  (stdNormalCDF_sub_pos (div_lt_div_of_pos_right (sub_lt_sub_right hab μ) hσ)).ne'

/-- Zeroth truncated Gaussian moment base case: for `0 < σ` and `a < b`, `m_0 = 1`. -/
theorem truncGaussMoment_zero {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    truncGaussMoment μ σ a b 0 = 1 := by
  rw [truncGaussMoment_eq_div hσ hab 0]
  simp only [pow_zero, one_mul]
  rw [intervalIntegral_gaussianPDFReal_eq_stdNormalCDF_sub hσ a b]
  exact div_self (stdNormalCDF_sub_ne_zero_of_lt hσ hab)

/-- Integer-indexed extension of `truncGaussMoment`, agreeing with `truncGaussMoment μ σ a b k` on
nonnegative integers `(k : ℕ)` and vanishing on negative integers (so that `m_{-1} = 0`). -/
noncomputable def truncGaussMomentInt (μ σ a b : ℝ) : ℤ → ℝ
  | (k : ℕ) => truncGaussMoment μ σ a b k
  | Int.negSucc _ => 0

/-- Explicit conditional expansion of `truncGaussMomentInt`. -/
theorem truncGaussMomentInt_def (μ σ a b : ℝ) (k : ℤ) :
    truncGaussMomentInt μ σ a b k =
      if 0 ≤ k then truncGaussMoment μ σ a b k.toNat else 0 := by
  cases k with
  | ofNat n => simp [truncGaussMomentInt]
  | negSucc n =>
      have hneg : ¬(0 ≤ Int.negSucc n) := by omega
      simp [truncGaussMomentInt, hneg]

/-- On nonnegative integers cast from `ℕ`, `truncGaussMomentInt` agrees with `truncGaussMoment`. -/
@[simp, grind =]
theorem truncGaussMomentInt_natCast (μ σ a b : ℝ) (k : ℕ) :
    truncGaussMomentInt μ σ a b k = truncGaussMoment μ σ a b k := by
  rw [truncGaussMomentInt_def]
  simp

/-- Base value `m_{-1} = 0` of `truncGaussMomentInt`. -/
@[simp, grind =]
theorem truncGaussMomentInt_neg_one (μ σ a b : ℝ) :
    truncGaussMomentInt μ σ a b (-1) = 0 := by
  rw [truncGaussMomentInt_def]
  simp

/-- For any negative integer `k < 0`, `truncGaussMomentInt μ σ a b k = 0`. -/
theorem truncGaussMomentInt_of_neg (μ σ a b : ℝ) {k : ℤ} (hk : k < 0) :
    truncGaussMomentInt μ σ a b k = 0 := by
  rw [truncGaussMomentInt_def]
  split_ifs with h
  · omega
  · rfl

/-- At index `0 : ℤ`, for `0 < σ` and `a < b`, `truncGaussMomentInt μ σ a b 0 = 1`. -/
theorem truncGaussMomentInt_zero {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    truncGaussMomentInt μ σ a b 0 = 1 :=
  truncGaussMoment_zero hσ hab

/-- Explicit first moment of a truncated Gaussian distribution (`0 < σ`, `a < b`):
with `α = (a - μ) / σ` and `β = (b - μ) / σ`,
`m_1 = μ - σ * (φ(β) - φ(α)) / (Φ(β) - Φ(α))`. -/
theorem truncGaussMoment_one {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    truncGaussMoment μ σ a b 1 =
      μ - σ * (stdNormalPDF ((b - μ) / σ) - stdNormalPDF ((a - μ) / σ)) /
        (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) := by
  have hZ := stdNormalCDF_sub_ne_zero_of_lt (μ := μ) hσ hab
  rw [truncGaussMoment_eq_div hσ hab 1]
  simp only [pow_one]
  rw [intervalIntegral_mul_gaussianPDFReal hσ a b]
  field_simp [hZ]

/-- Natural-indexed Orjebin recurrence for truncated Gaussian moments (`0 < σ`, `a < b`, `k : ℕ`):
`m_{k + 2} = (k + 1) * σ ^ 2 * m_k + μ * m_{k + 1} -
σ * (b ^ (k + 1) * φ(β) - a ^ (k + 1) * φ(α)) / (Φ(β) - Φ(α))`. -/
theorem truncGaussMoment_add_two {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) (k : ℕ) :
    truncGaussMoment μ σ a b (k + 2) =
      ((k : ℝ) + 1) * σ ^ 2 * truncGaussMoment μ σ a b k +
        μ * truncGaussMoment μ σ a b (k + 1) -
        σ * (b ^ (k + 1) * stdNormalPDF ((b - μ) / σ) -
          a ^ (k + 1) * stdNormalPDF ((a - μ) / σ)) /
          (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) := by
  have hZ := stdNormalCDF_sub_ne_zero_of_lt (μ := μ) hσ hab
  rw [truncGaussMoment_eq_div hσ hab (k + 2), truncGaussMoment_eq_div hσ hab k,
    truncGaussMoment_eq_div hσ hab (k + 1),
    intervalIntegral_pow_add_two_mul_gaussianPDFReal hσ a b k]
  field_simp [hZ]

/-- Unified Orjebin recurrence for truncated Gaussian moments (`0 < σ`, `a < b`, `1 ≤ k`),
indexed uniformly from `k = 1` via `truncGaussMomentInt` (`m_{-1} = 0`, `m_0 = 1`):
`m_k = (k - 1) * σ ^ 2 * m_{k - 2} + μ * m_{k - 1} -
σ * (b ^ (k - 1) * φ(β) - a ^ (k - 1) * φ(α)) / (Φ(β) - Φ(α))`. -/
theorem truncGaussMoment_recurrence {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a < b)
    {k : ℕ} (hk : 1 ≤ k) :
    truncGaussMoment μ σ a b k =
      ((k : ℝ) - 1) * σ ^ 2 * truncGaussMomentInt μ σ a b ((k : ℤ) - 2) +
        μ * truncGaussMoment μ σ a b (k - 1) -
        σ * (b ^ (k - 1) * stdNormalPDF ((b - μ) / σ) -
          a ^ (k - 1) * stdNormalPDF ((a - μ) / σ)) /
          (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) := by
  rcases k with _ | _ | n
  · omega
  · simp only [Nat.cast_one, sub_self, zero_mul, Int.reduceSub, truncGaussMomentInt_neg_one,
      zero_add, Nat.sub_self, pow_zero, one_mul]
    rw [truncGaussMoment_zero hσ hab, mul_one, truncGaussMoment_one hσ hab]
  · have hadd2 : n + 1 + 1 = n + 2 := rfl
    have hsub1 : n + 1 + 1 - 1 = n + 1 := by omega
    have hcast_r : ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
    have hcast_z : ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) := by omega
    rw [hsub1, hadd2, hcast_r, hcast_z, truncGaussMomentInt_natCast]
    exact truncGaussMoment_add_two hσ hab n

/-- Explicit second moment of a truncated Gaussian distribution (`0 < σ`, `a < b`):
with `α = (a - μ) / σ` and `β = (b - μ) / σ`,
`m_2 = μ ^ 2 + σ ^ 2 - σ * ((μ + b) * φ(β) - (μ + a) * φ(α)) / (Φ(β) - Φ(α))`. -/
theorem truncGaussMoment_two {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    truncGaussMoment μ σ a b 2 =
      μ ^ 2 + σ ^ 2 -
        σ * ((μ + b) * stdNormalPDF ((b - μ) / σ) -
          (μ + a) * stdNormalPDF ((a - μ) / σ)) /
          (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) := by
  have hZ := stdNormalCDF_sub_ne_zero_of_lt (μ := μ) hσ hab
  have h := truncGaussMoment_add_two (μ := μ) hσ hab 0
  simp only [Nat.zero_add, Nat.cast_zero, pow_one] at h
  rw [h, truncGaussMoment_zero hσ hab, truncGaussMoment_one hσ hab]
  field_simp [hZ]
  ring

end TruncatedGaussianMoments

end Papers.arxiv_2512_01761
