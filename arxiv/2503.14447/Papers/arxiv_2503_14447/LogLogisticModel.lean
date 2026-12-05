module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import TauCeti.Probability.Distributions.LogLogistic.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Log-Logistic Parametric Model, Score Derivatives, and Beta-Coordinate Change of Variables

This module develops the parametric log-logistic density infrastructure needed for the minimum
density power divergence (MDPD) estimation theory and robust Wald/Rao test statistics in
`TestWaldLL.tex` (Sections 1 and 2).

## Main declarations

- **Parameter space, median, and DPD moment condition**: `logLogisticParamSpace`,
  `logLogisticParamSpace_def`, `mem_logLogisticParamSpace_iff`,
  `isOpen_logLogisticParamSpace`, `logLogisticParamSpaceE`,
  `logLogisticParamSpaceE_def`, `mem_logLogisticParamSpaceE_iff`,
  `isOpen_logLogisticParamSpaceE`, `cdf_logLogisticMeasure_self`, `dpdMomentCondition`,
  `dpdMomentCondition_def`, `dpdMomentCondition_iff`,
  `dpdMomentCondition_zero`, `dpdMomentCondition_of_one_le`,
  `dpdMomentCondition_of_le`, `one_add_tau_add_tau_div_pos`.
- **Density identities**: `logLogisticPDFReal_eq_paper`, `logLogisticPDFReal_rpow_eq_paper`.
- **Log-likelihood score derivatives & MLE display erratum witness**: `logPdfDerivAlpha`,
  `logPdfDerivAlpha_def`, `logPdfDerivBeta`, `logPdfDerivBeta_def`,
  `hasDerivAt_log_logLogisticPDFReal_alpha`, `hasDerivAt_log_logLogisticPDFReal_beta`,
  `abs_logPdfDerivAlpha_le`, `sum_logPdfDerivAlpha_eq`, `sum_logPdfDerivBeta_eq`,
  `mleScoreAlphaPaper`, `mleScoreBetaPaper`, `mleScoreDisplay_ne_score_witness`.
- **Probability integral transform and change of variables**:
  `llQuantile`, `llQuantile_def`, `llQuantileDeriv`, `llQuantileDeriv_def`,
  `llQuantile_mem_Ioi`, `strictMonoOn_llQuantile`, `injOn_llQuantile`,
  `image_llQuantile_Ioo`, `hasDerivAt_llQuantile`, `hasDerivWithinAt_llQuantile`,
  `llQuantileDeriv_pos`, `logLogisticPDFReal_llQuantile`,
  `llQuantileDeriv_mul_logLogisticPDFReal`, `logPdfDerivAlpha_llQuantile`,
  `logPdfDerivBeta_llQuantile`, `integrableOn_Ioi_mul_logLogisticPDFReal_rpow_iff`,
  `integral_Ioi_mul_logLogisticPDFReal_rpow`, `integrable_logLogisticMeasure_iff`,
  `integral_logLogisticMeasure_eq_setIntegral`, `integrable_logLogisticMeasure_iff_Ioo`,
  `integral_logLogisticMeasure_eq_Ioo`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\ref{sec:1}`,
  eq. `\ref{W1.1}`, median property, parameter space `\Theta`, and MLE score equations):
  log-logistic density, median `cdf = 1 / 2`, parameter space, and maximum likelihood score sums.
* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\ref{sec:2}`):
  substitution `t = (x / \alpha)^\beta / (1 + (x / \alpha)^\beta)` reducing integrals weighted by
  `f_{\alpha,\beta}^{1+\tau}` on `(0, \infty)` to beta-type integrals on `(0, 1)`.

## Formalization Notes

* In `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\ref{sec:1}`,
  displayed MLE system on lines 73–80), the first equation prints
  `\frac{2\beta}{\alpha}\sum \log x_i - 2\sum \log(1 + (x_i/\alpha)^\beta)` instead of
  `\frac{2\beta}{\alpha}\sum (x_i/\alpha)^\beta / (1 + (x_i/\alpha)^\beta)`, and the second prints
  `-n/\beta` instead of `+n/\beta`. Refuted on a genuine positive sample (`n = 1`, `\alpha = 1`,
  `\beta = 1`, `X_1 = 1`) by `mleScoreDisplay_ne_score_witness` and repaired in
  `sum_logPdfDerivAlpha_eq` and `sum_logPdfDerivBeta_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Parameter space and DPD moment condition -/

/-- The open positive quadrant `(0, \infty) \times (0, \infty)` parameterizing the scale and shape
parameters `(α, β)` of the log-logistic family. -/
def logLogisticParamSpace : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}

/-- Definitional unfolding of `logLogisticParamSpace`. -/
theorem logLogisticParamSpace_def :
    logLogisticParamSpace = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by rfl

@[simp, grind =]
theorem mem_logLogisticParamSpace_iff (p : ℝ × ℝ) :
    p ∈ logLogisticParamSpace ↔ 0 < p.1 ∧ 0 < p.2 := by rfl

/-- The log-logistic parameter space in `ℝ × ℝ` is open. -/
theorem isOpen_logLogisticParamSpace : IsOpen logLogisticParamSpace :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)

/-- The open positive quadrant in `EuclideanSpace ℝ (Fin 2)` parameterizing `(α, β)`. -/
def logLogisticParamSpaceE : Set (EuclideanSpace ℝ (Fin 2)) := {θ | 0 < θ 0 ∧ 0 < θ 1}

/-- Definitional unfolding of `logLogisticParamSpaceE`. -/
theorem logLogisticParamSpaceE_def :
    logLogisticParamSpaceE = {θ : EuclideanSpace ℝ (Fin 2) | 0 < θ 0 ∧ 0 < θ 1} := by rfl

@[simp, grind =]
theorem mem_logLogisticParamSpaceE_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ logLogisticParamSpaceE ↔ 0 < θ 0 ∧ 0 < θ 1 := by rfl

/-- The log-logistic parameter space in `EuclideanSpace ℝ (Fin 2)` is open. -/
theorem isOpen_logLogisticParamSpaceE : IsOpen logLogisticParamSpaceE :=
  (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))

/-- Positivity condition `0 < 1 + τ - τ / β` required for convergence of the beta integrals
defining the MDPD objective (`J_τ`, `ξ_τ`, `K_τ` require `dpdMomentCondition β (2 * τ)` or
`dpdMomentCondition β τ`). -/
def dpdMomentCondition (β τ : ℝ) : Prop := 0 < 1 + τ - τ / β

/-- Definitional unfolding of `dpdMomentCondition`. -/
theorem dpdMomentCondition_def (β τ : ℝ) :
    dpdMomentCondition β τ = (0 < 1 + τ - τ / β) := by rfl

@[simp, grind =]
theorem dpdMomentCondition_iff (β τ : ℝ) :
    dpdMomentCondition β τ ↔ 0 < 1 + τ - τ / β := by rfl

/-- At `τ = 0` (the MLE case), `dpdMomentCondition β 0` holds unconditionally. -/
theorem dpdMomentCondition_zero (β : ℝ) : dpdMomentCondition β 0 := by
  simp [dpdMomentCondition]

/-- When `1 ≤ β` and `0 ≤ τ`, `dpdMomentCondition β τ` holds automatically. -/
theorem dpdMomentCondition_of_one_le {β τ : ℝ} (hβ : 1 ≤ β) (hτ : 0 ≤ τ) :
    dpdMomentCondition β τ := by
  rw [dpdMomentCondition_iff]
  have hdiv : τ / β ≤ τ := div_le_self hτ hβ
  linarith

/-- For `0 < β` and `0 ≤ τ₁ ≤ τ₂`, `dpdMomentCondition β τ₂` implies `dpdMomentCondition β τ₁`. -/
theorem dpdMomentCondition_of_le {β τ₁ τ₂ : ℝ} (hβ : 0 < β) (hτ₁ : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂)
    (h : dpdMomentCondition β τ₂) : dpdMomentCondition β τ₁ := by
  rcases le_or_gt 1 β with hβ1 | hβ1
  · exact dpdMomentCondition_of_one_le hβ1 hτ₁
  · rw [dpdMomentCondition_iff] at h ⊢
    have hcoeff : 1 - β⁻¹ < 0 := by
      have : 1 < β⁻¹ := one_lt_inv₀ hβ |>.mpr hβ1
      linarith
    have hmul : τ₂ * (1 - β⁻¹) ≤ τ₁ * (1 - β⁻¹) :=
      mul_le_mul_of_nonpos_right hle hcoeff.le
    have h1 : 1 + τ₁ - τ₁ / β = 1 + τ₁ * (1 - β⁻¹) := by ring
    have h2 : 1 + τ₂ - τ₂ / β = 1 + τ₂ * (1 - β⁻¹) := by ring
    linarith

/-- For `0 < β` and `0 ≤ τ`, the upper beta exponent `1 + τ + τ / β` is strictly positive. -/
theorem one_add_tau_add_tau_div_pos {β τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) :
    0 < 1 + τ + τ / β := by
  have hdiv : 0 ≤ τ / β := div_nonneg hτ hβ.le
  linarith

/-! ### Paper-form density identities -/

/-- Rewrites `TauCeti.Probability.logLogisticPDFReal α β x` in the rational power form
`β * α ^ β * x ^ (β - 1) / (x ^ β + α ^ β) ^ 2` for `α, β, x > 0`. -/
theorem logLogisticPDFReal_eq_paper {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    TauCeti.Probability.logLogisticPDFReal α β x =
      β * α ^ β * x ^ (β - 1) / (x ^ β + α ^ β) ^ 2 := by
  rw [TauCeti.Probability.logLogisticPDFReal_of_pos hα hβ hx,
    Real.div_rpow hx.le hα.le, Real.div_rpow hx.le hα.le, Real.rpow_sub_one hα.ne']
  have hαβ : α ^ β ≠ 0 := (Real.rpow_pos_of_pos hα β).ne'
  have hden : x ^ β + α ^ β ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos hx β) (Real.rpow_pos_of_pos hα β)).ne'
  field_simp
  ring

/-- Rewrites `(TauCeti.Probability.logLogisticPDFReal α β x) ^ τ` for `α, β, x > 0` and any
real power `τ`. -/
theorem logLogisticPDFReal_rpow_eq_paper {α β x τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ =
      β ^ τ * α ^ (τ * β) * x ^ (τ * (β - 1)) / (x ^ β + α ^ β) ^ (2 * τ) := by
  rw [logLogisticPDFReal_eq_paper hα hβ hx]
  have hnum_nn : 0 ≤ β * α ^ β * x ^ (β - 1) := by positivity
  have hden_nn : 0 ≤ (x ^ β + α ^ β) ^ 2 := by positivity
  have hxβ_nn : 0 ≤ x ^ (β - 1) := Real.rpow_nonneg hx.le _
  have hαβ_nn : 0 ≤ α ^ β := Real.rpow_nonneg hα.le _
  have hsum_nn : 0 ≤ x ^ β + α ^ β := by positivity
  rw [Real.div_rpow hnum_nn hden_nn,
    Real.mul_rpow (mul_nonneg hβ.le hαβ_nn) hxβ_nn,
    Real.mul_rpow hβ.le hαβ_nn,
    ← Real.rpow_mul hα.le, ← Real.rpow_mul hx.le,
    ← Real.rpow_natCast (x ^ β + α ^ β) 2, ← Real.rpow_mul hsum_nn]
  simp only [Nat.cast_ofNat, mul_comm β τ, mul_comm (β - 1) τ, mul_comm (2 : ℝ) τ]

/-! ### Log-likelihood partial derivatives and MLE score sums -/

/-- Partial derivative with respect to the scale parameter `α` of `log (logLogisticPDFReal α β x)`
on `(0, \infty)`. -/
def logPdfDerivAlpha (α β x : ℝ) : ℝ :=
  β * (x ^ β - α ^ β) / (α * (x ^ β + α ^ β))

/-- Definitional unfolding of `logPdfDerivAlpha`. -/
theorem logPdfDerivAlpha_def (α β x : ℝ) :
    logPdfDerivAlpha α β x = β * (x ^ β - α ^ β) / (α * (x ^ β + α ^ β)) := by rfl

/-- Partial derivative with respect to the shape parameter `β` of `log (logLogisticPDFReal α β x)`
on `(0, \infty)`. -/
def logPdfDerivBeta (α β x : ℝ) : ℝ :=
  Real.log (x / α) * (α ^ β - x ^ β) / (α ^ β + x ^ β) + 1 / β

/-- Definitional unfolding of `logPdfDerivBeta`. -/
theorem logPdfDerivBeta_def (α β x : ℝ) :
    logPdfDerivBeta α β x = Real.log (x / α) * (α ^ β - x ^ β) / (α ^ β + x ^ β) + 1 / β := by
  rfl

/-- Partial derivative of `a ↦ log (logLogisticPDFReal a β x)` with respect to `a` at `α > 0`
for `β > 0` and `x > 0`. -/
theorem hasDerivAt_log_logLogisticPDFReal_alpha {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 < x) :
    HasDerivAt (fun a ↦ Real.log (TauCeti.Probability.logLogisticPDFReal a β x))
      (logPdfDerivAlpha α β x) α := by
  let g : ℝ → ℝ := fun a ↦
    Real.log β + β * Real.log a + (β - 1) * Real.log x - 2 * Real.log (x ^ β + a ^ β)
  have hev : (fun a ↦ Real.log (TauCeti.Probability.logLogisticPDFReal a β x)) =ᶠ[𝓝 α] g := by
    filter_upwards [Ioi_mem_nhds hα] with a ha
    have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos hx β
    have haβ : 0 < a ^ β := Real.rpow_pos_of_pos ha β
    have hden : 0 < (x ^ β + a ^ β) ^ 2 := sq_pos_of_pos (add_pos hxβ haβ)
    rw [logLogisticPDFReal_eq_paper ha hβ hx,
      Real.log_div (by positivity) hden.ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hx (β - 1)).ne',
      Real.log_mul hβ.ne' haβ.ne',
      Real.log_rpow ha β, Real.log_rpow hx (β - 1),
      Real.log_pow]
    dsimp only [g]
    push_cast
    ring
  have hd_pow : HasDerivAt (fun a : ℝ ↦ x ^ β + a ^ β) (β * α ^ (β - 1)) α := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hα.ne')).const_add (x ^ β)
  have hsum_ne : x ^ β + α ^ β ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos hx β) (Real.rpow_pos_of_pos hα β)).ne'
  have hd_g : HasDerivAt g (β * α⁻¹ - 2 * (β * α ^ (β - 1) / (x ^ β + α ^ β))) α := by
    have h1 := ((hasDerivAt_const α (Real.log β)).fun_add
      ((Real.hasDerivAt_log hα.ne').const_mul β)).fun_add
      (hasDerivAt_const α ((β - 1) * Real.log x))
    have h2 := (hd_pow.log hsum_ne).const_mul 2
    simpa [g] using h1.fun_sub h2
  refine (hd_g.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [logPdfDerivAlpha_def, Real.rpow_sub_one hα.ne']
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp
  ring

/-- Partial derivative of `b ↦ log (logLogisticPDFReal α b x)` with respect to `b` at `β > 0`
for `α > 0` and `x > 0`. -/
theorem hasDerivAt_log_logLogisticPDFReal_beta {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 < x) :
    HasDerivAt (fun b ↦ Real.log (TauCeti.Probability.logLogisticPDFReal α b x))
      (logPdfDerivBeta α β x) β := by
  let g : ℝ → ℝ := fun b ↦
    Real.log b + b * Real.log α + (b - 1) * Real.log x - 2 * Real.log (x ^ b + α ^ b)
  have hev : (fun b ↦ Real.log (TauCeti.Probability.logLogisticPDFReal α b x)) =ᶠ[𝓝 β] g := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    have hxβ : 0 < x ^ b := Real.rpow_pos_of_pos hx b
    have hxβ1 : 0 < x ^ (b - 1) := Real.rpow_pos_of_pos hx (b - 1)
    have hαβ : 0 < α ^ b := Real.rpow_pos_of_pos hα b
    have hnum : 0 < b * α ^ b * x ^ (b - 1) := mul_pos (mul_pos hb hαβ) hxβ1
    have hden : 0 < (x ^ b + α ^ b) ^ 2 := sq_pos_of_pos (add_pos hxβ hαβ)
    rw [logLogisticPDFReal_eq_paper hα hb hx,
      Real.log_div hnum.ne' hden.ne',
      Real.log_mul (mul_pos hb hαβ).ne' hxβ1.ne',
      Real.log_mul hb.ne' hαβ.ne',
      Real.log_rpow hα b, Real.log_rpow hx (b - 1),
      Real.log_pow]
    dsimp only [g]
    push_cast
    ring
  have hd_sum : HasDerivAt (fun b : ℝ ↦ x ^ b + α ^ b)
      (Real.log x * x ^ β + Real.log α * α ^ β) β := by
    have h1 : HasDerivAt (fun b : ℝ ↦ x ^ b) (Real.log x * x ^ β) β :=
      ((hasDerivAt_id β).const_rpow hx).congr_deriv (by simp)
    have h2 : HasDerivAt (fun b : ℝ ↦ α ^ b) (Real.log α * α ^ β) β :=
      ((hasDerivAt_id β).const_rpow hα).congr_deriv (by simp)
    exact h1.fun_add h2
  have hsum_ne : x ^ β + α ^ β ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos hx β) (Real.rpow_pos_of_pos hα β)).ne'
  have hd_g : HasDerivAt g
      (β⁻¹ + Real.log α + Real.log x -
        2 * ((Real.log x * x ^ β + Real.log α * α ^ β) / (x ^ β + α ^ β))) β := by
    have h1 := (Real.hasDerivAt_log hβ.ne').fun_add ((hasDerivAt_id β).mul_const (Real.log α))
    have h2 := ((hasDerivAt_id β).sub_const 1).mul_const (Real.log x)
    have h3 := (hd_sum.log hsum_ne).const_mul 2
    simpa [g] using (h1.fun_add h2).fun_sub h3
  refine (hd_g.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [logPdfDerivBeta_def, Real.log_div hx.ne' hα.ne', one_div]
  have hadd_comm : α ^ β + x ^ β = x ^ β + α ^ β := add_comm _ _
  rw [hadd_comm]
  field_simp
  ring

/-- Uniform bound `|logPdfDerivAlpha α β x| ≤ β / α` for `α, β, x > 0`. -/
theorem abs_logPdfDerivAlpha_le {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    |logPdfDerivAlpha α β x| ≤ β / α := by
  have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos hx β
  have hαβ : 0 < α ^ β := Real.rpow_pos_of_pos hα β
  have hsum : 0 < x ^ β + α ^ β := add_pos hxβ hαβ
  have hden : 0 < α * (x ^ β + α ^ β) := mul_pos hα hsum
  rw [logPdfDerivAlpha_def, abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hden]
  have htri : |x ^ β - α ^ β| ≤ x ^ β + α ^ β := by
    calc
      |x ^ β - α ^ β| ≤ |x ^ β| + |α ^ β| := abs_sub _ _
      _ = x ^ β + α ^ β := by rw [abs_of_pos hxβ, abs_of_pos hαβ]
  rw [div_le_div_iff₀ hden hα]
  nlinarith [mul_le_mul_of_nonneg_right htri (mul_nonneg hα.le hβ.le)]

/-- Exact maximum-likelihood score sum with respect to the scale parameter `α` for positive
observations `X`. -/
theorem sum_logPdfDerivAlpha_eq {n : ℕ} {α β : ℝ} {X : Fin n → ℝ} (hα : 0 < α)
    (hX : ∀ i, 0 < X i) :
    ∑ i : Fin n, logPdfDerivAlpha α β (X i) =
      -(n : ℝ) * β / α + (2 * β / α) * ∑ i : Fin n, (X i / α) ^ β / (1 + (X i / α) ^ β) := by
  have hterm : ∀ i : Fin n, logPdfDerivAlpha α β (X i) =
      -β / α + (2 * β / α) * ((X i / α) ^ β / (1 + (X i / α) ^ β)) := by
    intro i
    have hαβ : α ^ β ≠ 0 := (Real.rpow_pos_of_pos hα β).ne'
    have hden1 : X i ^ β + α ^ β ≠ 0 :=
      (add_pos (Real.rpow_pos_of_pos (hX i) β) (Real.rpow_pos_of_pos hα β)).ne'
    have hden2 : 1 + (X i / α) ^ β ≠ 0 :=
      (add_pos one_pos (Real.rpow_pos_of_pos (div_pos (hX i) hα) β)).ne'
    have hpow : (X i / α) ^ β = X i ^ β / α ^ β := Real.div_rpow (hX i).le hα.le β
    have hden3 : 1 + X i ^ β / α ^ β = (X i ^ β + α ^ β) / α ^ β := by
      field_simp
      ring
    rw [logPdfDerivAlpha_def, hpow, hden3]
    have hα_ne : α ≠ 0 := hα.ne'
    field_simp
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Exact maximum-likelihood score sum with respect to the shape parameter `β` for positive
observations `X`. -/
theorem sum_logPdfDerivBeta_eq {n : ℕ} {α β : ℝ} {X : Fin n → ℝ} (hα : 0 < α)
    (hX : ∀ i, 0 < X i) :
    ∑ i : Fin n, logPdfDerivBeta α β (X i) =
      (n : ℝ) / β - (n : ℝ) * Real.log α + ∑ i : Fin n, Real.log (X i) -
        2 * ∑ i : Fin n, (X i / α) ^ β * Real.log (X i / α) / (1 + (X i / α) ^ β) := by
  have hterm : ∀ i : Fin n, logPdfDerivBeta α β (X i) =
      (1 / β - Real.log α) + Real.log (X i) -
        2 * ((X i / α) ^ β * Real.log (X i / α) / (1 + (X i / α) ^ β)) := by
    intro i
    have hαβ : α ^ β ≠ 0 := (Real.rpow_pos_of_pos hα β).ne'
    have hden1 : α ^ β + X i ^ β ≠ 0 :=
      (add_pos (Real.rpow_pos_of_pos hα β) (Real.rpow_pos_of_pos (hX i) β)).ne'
    have hpow : (X i / α) ^ β = X i ^ β / α ^ β := Real.div_rpow (hX i).le hα.le β
    have hden2 : 1 + X i ^ β / α ^ β = (α ^ β + X i ^ β) / α ^ β := by
      field_simp
    rw [logPdfDerivBeta_def, hpow, hden2, Real.log_div (hX i).ne' hα.ne']
    field_simp
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-! ### Probability integral transform and beta-coordinate change of variables -/

/-- Quantile (inverse CDF) map `t ↦ α * (t / (1 - t)) ^ β⁻¹` sending `(0, 1)` onto `(0, \infty)`.
-/
def llQuantile (α β t : ℝ) : ℝ := α * (t / (1 - t)) ^ β⁻¹

/-- Definitional unfolding of `llQuantile`. -/
theorem llQuantile_def (α β t : ℝ) : llQuantile α β t = α * (t / (1 - t)) ^ β⁻¹ := by rfl

/-- Derivative of `t ↦ llQuantile α β t` on `(0, 1)`. -/
def llQuantileDeriv (α β t : ℝ) : ℝ :=
  (α / β) * t ^ (β⁻¹ - 1) * (1 - t) ^ (-β⁻¹ - 1)

/-- Definitional unfolding of `llQuantileDeriv`. -/
theorem llQuantileDeriv_def (α β t : ℝ) :
    llQuantileDeriv α β t = (α / β) * t ^ (β⁻¹ - 1) * (1 - t) ^ (-β⁻¹ - 1) := by rfl

/-- For `α > 0` and `t ∈ (0, 1)`, `llQuantile α β t` lies in `(0, \infty)`. -/
theorem llQuantile_mem_Ioi {α β t : ℝ} (hα : 0 < α) (ht : t ∈ Set.Ioo 0 1) :
    0 < llQuantile α β t := by
  have hr : 0 < t / (1 - t) := div_pos ht.1 (sub_pos.mpr ht.2)
  exact mul_pos hα (Real.rpow_pos_of_pos hr _)

/-- For `α > 0` and `β > 0`, `llQuantile α β` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_llQuantile {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (llQuantile α β) (Set.Ioo 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1t₁ : 0 < 1 - t₁ := sub_pos.mpr ht₁.2
  have h1t₂ : 0 < 1 - t₂ := sub_pos.mpr ht₂.2
  have hrat : t₁ / (1 - t₁) < t₂ / (1 - t₂) := by
    rw [div_lt_div_iff₀ h1t₁ h1t₂]
    linarith
  have hr1 : 0 ≤ t₁ / (1 - t₁) := div_nonneg ht₁.1.le h1t₁.le
  have hrpow : (t₁ / (1 - t₁)) ^ β⁻¹ < (t₂ / (1 - t₂)) ^ β⁻¹ :=
    Real.rpow_lt_rpow hr1 hrat (inv_pos.mpr hβ)
  exact mul_lt_mul_of_pos_left hrpow hα

/-- For `α > 0` and `β > 0`, `llQuantile α β` is injective on `(0, 1)`. -/
theorem injOn_llQuantile {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Set.InjOn (llQuantile α β) (Set.Ioo 0 1) :=
  (strictMonoOn_llQuantile hα hβ).injOn

/-- For `α > 0` and `β > 0`, the image of `(0, 1)` under `llQuantile α β` is `(0, \infty)`. -/
theorem image_llQuantile_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (llQuantile α β) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi 0 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact llQuantile_mem_Ioi hα ht
  · intro hx
    have hx0 : 0 < x := hx
    set u : ℝ := (x / α) ^ β
    have hu : 0 < u := Real.rpow_pos_of_pos (div_pos hx0 hα) β
    set t : ℝ := u / (1 + u)
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos hu (by linarith), ?_⟩
      rw [div_lt_one (by linarith)]
      linarith
    refine ⟨t, ht_mem, ?_⟩
    have h1t : 1 - t = 1 / (1 + u) := by
      dsimp only [t]
      field_simp
      ring
    have htr : t / (1 - t) = u := by
      rw [h1t]
      dsimp only [t]
      field_simp
    rw [llQuantile_def, htr]
    dsimp only [u]
    rw [← Real.rpow_mul (div_pos hx0 hα).le, mul_inv_cancel₀ hβ.ne', Real.rpow_one]
    field_simp [hα.ne']

/-- Derivative of `llQuantile α β` at every `t ∈ (0, 1)`. -/
theorem hasDerivAt_llQuantile {α β t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (llQuantile α β) (llQuantileDeriv α β t) t := by
  have ht0 : 0 < t := ht.1
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  have hrat_ne : t / (1 - t) ≠ 0 := (div_pos ht0 h1t0).ne'
  have hd_rat : HasDerivAt (fun u : ℝ ↦ u / (1 - u)) (1 / (1 - t) ^ 2) t := by
    have h := (hasDerivAt_id t).fun_div ((hasDerivAt_id t).const_sub 1) h1t0.ne'
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  have hd := (hd_rat.rpow_const (p := β⁻¹) (Or.inl hrat_ne)).const_mul α
  have heq : (fun u ↦ α * (u / (1 - u)) ^ β⁻¹) = llQuantile α β := funext fun u ↦ by
    rw [llQuantile_def]
  rw [heq] at hd
  refine hd.congr_deriv ?_
  rw [llQuantileDeriv_def, Real.div_rpow ht0.le h1t0.le,
    show (-β⁻¹ - 1 : ℝ) = -(β⁻¹ + 1) by ring, Real.rpow_neg h1t0.le]
  have hpow : (1 - t) ^ (β⁻¹ - 1) * (1 - t) ^ 2 = (1 - t) ^ (β⁻¹ + 1) := by
    rw [← Real.rpow_natCast (1 - t) 2, ← Real.rpow_add h1t0]
    congr 1
    push_cast
    ring
  have h1t_pow1 : (1 - t) ^ (β⁻¹ - 1) ≠ 0 := (Real.rpow_pos_of_pos h1t0 _).ne'
  have h1t_pow2 : (1 - t) ^ (β⁻¹ + 1) ≠ 0 := (Real.rpow_pos_of_pos h1t0 _).ne'
  rw [div_eq_mul_inv, div_eq_mul_inv, ← hpow]
  field_simp

/-- Within-`(0, 1)` derivative of `llQuantile α β` at `t ∈ (0, 1)`. -/
theorem hasDerivWithinAt_llQuantile {α β t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivWithinAt (llQuantile α β) (llQuantileDeriv α β t) (Set.Ioo 0 1) t :=
  (hasDerivAt_llQuantile ht).hasDerivWithinAt

/-- Positivity of `llQuantileDeriv α β t` on `(0, 1)` for `α > 0` and `β > 0`. -/
theorem llQuantileDeriv_pos {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : t ∈ Set.Ioo 0 1) :
    0 < llQuantileDeriv α β t := by
  rw [llQuantileDeriv_def]
  have ht0 : 0 < t := ht.1
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  positivity

/-- Log-logistic density evaluated at the beta-coordinate point `llQuantile α β t`. -/
theorem logLogisticPDFReal_llQuantile {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ∈ Set.Ioo 0 1) :
    TauCeti.Probability.logLogisticPDFReal α β (llQuantile α β t) =
      (β / α) * t ^ (1 - β⁻¹) * (1 - t) ^ (1 + β⁻¹) := by
  have ht0 : 0 < t := ht.1
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  have hx : 0 < llQuantile α β t := llQuantile_mem_Ioi hα ht
  rw [TauCeti.Probability.logLogisticPDFReal_of_pos hα hβ hx, llQuantile_def,
    mul_div_cancel_left₀ _ hα.ne',
    ← Real.rpow_mul (div_pos ht0 h1t0).le, ← Real.rpow_mul (div_pos ht0 h1t0).le,
    inv_mul_cancel₀ hβ.ne', Real.rpow_one,
    show β⁻¹ * (β - 1) = 1 - β⁻¹ by field_simp [hβ.ne'],
    Real.div_rpow ht0.le h1t0.le]
  have h1t_sub : (1 - t) ^ (1 - β⁻¹) ≠ 0 := (Real.rpow_pos_of_pos h1t0 _).ne'
  have h1t_2 : (1 + t / (1 - t)) ^ 2 = (1 - t)⁻¹ ^ 2 := by
    congr 1
    field_simp [h1t0.ne']
    ring
  have h1t_sq' : (1 - t) ^ 2 = (1 - t) ^ (1 - β⁻¹) * (1 - t) ^ (1 + β⁻¹) := by
    rw [← Real.rpow_natCast (1 - t) 2, ← Real.rpow_add h1t0]
    congr 1
    push_cast
    ring
  rw [h1t_2, inv_pow, div_eq_mul_inv, div_eq_mul_inv, inv_inv, h1t_sq']
  field_simp

/-- Jacobian cancellation `llQuantileDeriv α β t * logLogisticPDFReal α β (llQuantile α β t) = 1`
on `(0, 1)` for `α > 0` and `β > 0`. -/
theorem llQuantileDeriv_mul_logLogisticPDFReal {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ∈ Set.Ioo 0 1) :
    llQuantileDeriv α β t * TauCeti.Probability.logLogisticPDFReal α β (llQuantile α β t) = 1 := by
  have ht0 : 0 < t := ht.1
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  rw [llQuantileDeriv_def, logLogisticPDFReal_llQuantile hα hβ ht]
  have ht_pow : t ^ (β⁻¹ - 1) * t ^ (1 - β⁻¹) = 1 := by
    rw [← Real.rpow_add ht0]
    simp
  have h1t_pow : (1 - t) ^ (-β⁻¹ - 1) * (1 - t) ^ (1 + β⁻¹) = 1 := by
    rw [← Real.rpow_add h1t0, show (-β⁻¹ - 1) + (1 + β⁻¹) = 0 by ring, Real.rpow_zero]
  calc
    (α / β * t ^ (β⁻¹ - 1) * (1 - t) ^ (-β⁻¹ - 1)) *
        (β / α * t ^ (1 - β⁻¹) * (1 - t) ^ (1 + β⁻¹))
      = (α / β * (β / α)) * (t ^ (β⁻¹ - 1) * t ^ (1 - β⁻¹)) *
          ((1 - t) ^ (-β⁻¹ - 1) * (1 - t) ^ (1 + β⁻¹)) := by ring
    _ = 1 * 1 * 1 := by
        rw [ht_pow, h1t_pow]
        field_simp [hα.ne', hβ.ne']
    _ = 1 := by ring

/-- Scale log-likelihood derivative in the beta coordinate `t ∈ (0, 1)`. -/
theorem logPdfDerivAlpha_llQuantile {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ∈ Set.Ioo 0 1) :
    logPdfDerivAlpha α β (llQuantile α β t) = (β / α) * (2 * t - 1) := by
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  have hxβ : (llQuantile α β t) ^ β = α ^ β * (t / (1 - t)) := by
    rw [llQuantile_def, Real.mul_rpow hα.le (Real.rpow_nonneg (div_pos ht.1 h1t0).le _),
      ← Real.rpow_mul (div_pos ht.1 h1t0).le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  have hαβ : α ^ β ≠ 0 := (Real.rpow_pos_of_pos hα β).ne'
  rw [logPdfDerivAlpha_def, hxβ]
  field_simp [hα.ne', h1t0.ne']
  ring

/-- Shape log-likelihood derivative in the beta coordinate `t ∈ (0, 1)`. -/
theorem logPdfDerivBeta_llQuantile {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ∈ Set.Ioo 0 1) :
    logPdfDerivBeta α β (llQuantile α β t) =
      β⁻¹ * (1 + (1 - 2 * t) * Real.log (t / (1 - t))) := by
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  have hrat : 0 < t / (1 - t) := div_pos ht.1 h1t0
  have hxβ : (llQuantile α β t) ^ β = α ^ β * (t / (1 - t)) := by
    rw [llQuantile_def, Real.mul_rpow hα.le (Real.rpow_nonneg hrat.le _),
      ← Real.rpow_mul hrat.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  have hlog : Real.log (llQuantile α β t / α) = β⁻¹ * Real.log (t / (1 - t)) := by
    rw [llQuantile_def, mul_div_cancel_left₀ _ hα.ne', Real.log_rpow hrat]
  have hαβ : α ^ β ≠ 0 := (Real.rpow_pos_of_pos hα β).ne'
  rw [logPdfDerivBeta_def, hlog, hxβ, one_div]
  field_simp [h1t0.ne']
  ring

private lemma logLogisticPDFReal_rpow_one_add_llQuantile {α β τ t : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (ht : t ∈ Set.Ioo 0 1) :
    |llQuantileDeriv α β t| *
        (TauCeti.Probability.logLogisticPDFReal α β (llQuantile α β t)) ^ (1 + τ) =
      (β / α) ^ τ * t ^ (τ - τ / β) * (1 - t) ^ (τ + τ / β) := by
  have ht0 : 0 < t := ht.1
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  have hf_pos : 0 < TauCeti.Probability.logLogisticPDFReal α β (llQuantile α β t) :=
    TauCeti.Probability.logLogisticPDFReal_pos hα hβ (llQuantile_mem_Ioi hα ht)
  rw [abs_of_pos (llQuantileDeriv_pos hα hβ ht),
    Real.rpow_add hf_pos, Real.rpow_one, ← mul_assoc,
    llQuantileDeriv_mul_logLogisticPDFReal hα hβ ht, one_mul,
    logLogisticPDFReal_llQuantile hα hβ ht]
  have hba_nn : 0 ≤ β / α := (div_pos hβ hα).le
  have ht_nn : 0 ≤ t ^ (1 - β⁻¹) := Real.rpow_nonneg ht0.le _
  have h1t_nn : 0 ≤ (1 - t) ^ (1 + β⁻¹) := Real.rpow_nonneg h1t0.le _
  rw [Real.mul_rpow (mul_nonneg hba_nn ht_nn) h1t_nn,
    Real.mul_rpow hba_nn ht_nn,
    ← Real.rpow_mul ht0.le, ← Real.rpow_mul h1t0.le]
  rw [show (1 - β⁻¹) * τ = τ - τ / β by ring, show (1 + β⁻¹) * τ = τ + τ / β by ring]

/-- Change-of-variables integrability equivalence for integrals on `(0, \infty)` weighted by
`(logLogisticPDFReal α β x) ^ (1 + τ)`. -/
theorem integrableOn_Ioi_mul_logLogisticPDFReal_rpow_iff {α β τ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (g : ℝ → ℝ) :
    MeasureTheory.IntegrableOn
        (fun x ↦ g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ)) (Set.Ioi 0) ↔
      MeasureTheory.IntegrableOn
        (fun t ↦ g (llQuantile α β t) *
          ((β / α) ^ τ * t ^ (τ - τ / β) * (1 - t) ^ (τ + τ / β)))
        (Set.Ioo 0 1) := by
  rw [← image_llQuantile_Ioo hα hβ,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun t ht ↦ hasDerivWithinAt_llQuantile ht) (injOn_llQuantile hα hβ)]
  refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  simp only [smul_eq_mul]
  rw [mul_left_comm, logLogisticPDFReal_rpow_one_add_llQuantile hα hβ ht]

/-- Change-of-variables formula for integrals on `(0, \infty)` weighted by
`(logLogisticPDFReal α β x) ^ (1 + τ)`. -/
theorem integral_Ioi_mul_logLogisticPDFReal_rpow {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (g : ℝ → ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), g x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + τ) =
      (β / α) ^ τ *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          g (llQuantile α β t) * t ^ (τ - τ / β) * (1 - t) ^ (τ + τ / β) := by
  rw [← image_llQuantile_Ioo hα hβ,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht ↦ hasDerivWithinAt_llQuantile ht) (injOn_llQuantile hα hβ),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ ?_)
  simp only [smul_eq_mul]
  calc
    |llQuantileDeriv α β t| *
        (g (llQuantile α β t) *
          (TauCeti.Probability.logLogisticPDFReal α β (llQuantile α β t)) ^ (1 + τ))
      = g (llQuantile α β t) * (|llQuantileDeriv α β t| *
          (TauCeti.Probability.logLogisticPDFReal α β (llQuantile α β t)) ^ (1 + τ)) := by ring
    _ = g (llQuantile α β t) *
          ((β / α) ^ τ * t ^ (τ - τ / β) * (1 - t) ^ (τ + τ / β)) := by
        rw [logLogisticPDFReal_rpow_one_add_llQuantile hα hβ ht]
    _ = (β / α) ^ τ * (g (llQuantile α β t) * t ^ (τ - τ / β) * (1 - t) ^ (τ + τ / β)) := by
        ring

private lemma logLogisticPDFReal_aemeasurable_and_nonneg (α β : ℝ) :
    AEMeasurable (TauCeti.Probability.logLogisticPDFReal α β) volume ∧
      0 ≤ᵐ[volume] TauCeti.Probability.logLogisticPDFReal α β :=
  ⟨(TauCeti.Probability.measurable_logLogisticPDFReal α β).aemeasurable,
    ae_of_all _ (TauCeti.Probability.logLogisticPDFReal_nonneg α β)⟩

private lemma indicator_Ioi_mul_logLogisticPDFReal (α β : ℝ) (h : ℝ → ℝ) :
    (Set.Ioi (0 : ℝ)).indicator (fun x ↦ h x * TauCeti.Probability.logLogisticPDFReal α β x) =
      fun x ↦ h x * TauCeti.Probability.logLogisticPDFReal α β x := by
  ext x
  by_cases hx : x ∈ Set.Ioi (0 : ℝ)
  · simp [hx]
  · simp [hx, TauCeti.Probability.logLogisticPDFReal_of_nonpos (not_lt.mp hx)]

/-- Integrability with respect to `TauCeti.Probability.logLogisticMeasure α β` expressed as
integrability on `(0, \infty)` against `logLogisticPDFReal α β`. -/
theorem integrable_logLogisticMeasure_iff {α β : ℝ} (h : ℝ → ℝ) :
    MeasureTheory.Integrable h (TauCeti.Probability.logLogisticMeasure α β) ↔
      MeasureTheory.IntegrableOn
        (fun x ↦ h x * TauCeti.Probability.logLogisticPDFReal α β x) (Set.Ioi 0) := by
  obtain ⟨hm, hnn⟩ := logLogisticPDFReal_aemeasurable_and_nonneg α β
  have hpdf : TauCeti.Probability.logLogisticPDF α β =
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.logLogisticPDFReal α β x) :=
    funext fun x ↦ TauCeti.Probability.logLogisticPDF_eq_ofReal α β x
  rw [TauCeti.Probability.logLogisticMeasure_eq_withDensity, hpdf,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hm hnn,
    ← integrable_indicator_iff measurableSet_Ioi]
  simp only [smul_eq_mul]
  rw [show (fun x ↦ TauCeti.Probability.logLogisticPDFReal α β x * h x) =
      fun x ↦ h x * TauCeti.Probability.logLogisticPDFReal α β x from funext fun x ↦ mul_comm _ _,
    indicator_Ioi_mul_logLogisticPDFReal α β h]

/-- Integration with respect to `TauCeti.Probability.logLogisticMeasure α β` expressed as a set
integral over `(0, \infty)` against `logLogisticPDFReal α β`. -/
theorem integral_logLogisticMeasure_eq_setIntegral {α β : ℝ} (h : ℝ → ℝ) :
    ∫ x, h x ∂(TauCeti.Probability.logLogisticMeasure α β) =
      ∫ x in Set.Ioi (0 : ℝ), h x * TauCeti.Probability.logLogisticPDFReal α β x := by
  obtain ⟨hm, hnn⟩ := logLogisticPDFReal_aemeasurable_and_nonneg α β
  have hpdf : TauCeti.Probability.logLogisticPDF α β =
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.logLogisticPDFReal α β x) :=
    funext fun x ↦ TauCeti.Probability.logLogisticPDF_eq_ofReal α β x
  rw [TauCeti.Probability.logLogisticMeasure_eq_withDensity, hpdf,
    TauCeti.Probability.integral_withDensity_ofReal hm hnn,
    ← integral_indicator measurableSet_Ioi]
  simp only [smul_eq_mul]
  rw [show (fun x ↦ TauCeti.Probability.logLogisticPDFReal α β x * h x) =
      fun x ↦ h x * TauCeti.Probability.logLogisticPDFReal α β x from funext fun x ↦ mul_comm _ _,
    indicator_Ioi_mul_logLogisticPDFReal α β h]

/-- Integrability with respect to `TauCeti.Probability.logLogisticMeasure α β` in beta coordinates
on `(0, 1)`. -/
theorem integrable_logLogisticMeasure_iff_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : ℝ → ℝ) :
    MeasureTheory.Integrable h (TauCeti.Probability.logLogisticMeasure α β) ↔
      MeasureTheory.IntegrableOn (fun t ↦ h (llQuantile α β t)) (Set.Ioo 0 1) := by
  rw [integrable_logLogisticMeasure_iff,
    show (fun x ↦ h x * TauCeti.Probability.logLogisticPDFReal α β x) =
      fun x ↦ h x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + (0 : ℝ)) from
        funext fun x ↦ by simp,
    integrableOn_Ioi_mul_logLogisticPDFReal_rpow_iff hα hβ]
  simp

/-- Integration with respect to `TauCeti.Probability.logLogisticMeasure α β` in beta coordinates on
`(0, 1)`. -/
theorem integral_logLogisticMeasure_eq_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : ℝ → ℝ) :
    ∫ x, h x ∂(TauCeti.Probability.logLogisticMeasure α β) =
      ∫ t in Set.Ioo (0 : ℝ) 1, h (llQuantile α β t) := by
  rw [integral_logLogisticMeasure_eq_setIntegral,
    show (fun x ↦ h x * TauCeti.Probability.logLogisticPDFReal α β x) =
      fun x ↦ h x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ (1 + (0 : ℝ)) from
        funext fun x ↦ by simp,
    integral_Ioi_mul_logLogisticPDFReal_rpow hα hβ]
  simp

/-- The scale parameter `α` is the median of `TauCeti.Probability.logLogisticMeasure α β`
(`Section 1`, line 57): `cdf (logLogisticMeasure α β) α = 1 / 2`. -/
theorem cdf_logLogisticMeasure_self {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.cdf (TauCeti.Probability.logLogisticMeasure α β) α = 1 / 2 := by
  simp [TauCeti.Probability.cdf_logLogisticMeasure_eq hα hβ α, hα.not_ge, hα.ne']
  norm_num

/-- Literal printed first MLE equation LHS from Section 1 (line 76) of
`TestWaldLL.tex`. -/
def mleScoreAlphaPaper (α β : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  -(n : ℝ) * β / α + (2 * β / α) * ∑ i : Fin n, Real.log (X i) -
    2 * ∑ i : Fin n, Real.log (1 + (X i / α) ^ β)

/-- Definitional unfolding of `mleScoreAlphaPaper`. -/
theorem mleScoreAlphaPaper_def (α β : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    mleScoreAlphaPaper α β X =
      -(n : ℝ) * β / α + (2 * β / α) * ∑ i : Fin n, Real.log (X i) -
        2 * ∑ i : Fin n, Real.log (1 + (X i / α) ^ β) := by rfl

/-- Literal printed second MLE equation LHS from Section 1 (line 77) of
`TestWaldLL.tex` (printing `-n / β` instead of `+n / β`). -/
def mleScoreBetaPaper (α β : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  -(n : ℝ) / β - (n : ℝ) * Real.log α + ∑ i : Fin n, Real.log (X i) -
    2 * ∑ i : Fin n, (X i / α) ^ β * Real.log (X i / α) * (1 + (X i / α) ^ β)⁻¹

/-- Definitional unfolding of `mleScoreBetaPaper`. -/
theorem mleScoreBetaPaper_def (α β : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    mleScoreBetaPaper α β X =
      -(n : ℝ) / β - (n : ℝ) * Real.log α + ∑ i : Fin n, Real.log (X i) -
        2 * ∑ i : Fin n, (X i / α) ^ β * Real.log (X i / α) * (1 + (X i / α) ^ β)⁻¹ := by rfl

/-- Counterexample refuting both equations of the printed MLE display in Section 1 (lines 76–77):
at `n = 1`, `(α, β) = (1, 1)`, and positive sample `X = ![1]`, the true log-likelihood score wrt
`α` vanishes (`0`) whereas `mleScoreAlphaPaper 1 1 ![1] = -1 - 2 * Real.log 2 < 0`, and the true
log-likelihood score wrt `β` equals `1` whereas `mleScoreBetaPaper 1 1 ![1] = -1`. -/
theorem mleScoreDisplay_ne_score_witness :
    let X : Fin 1 → ℝ := fun _ ↦ 1
    (∀ i, 0 < X i) ∧
      (∑ i : Fin 1, logPdfDerivAlpha 1 1 (X i) = 0 ∧ mleScoreAlphaPaper 1 1 X ≠ 0) ∧
      (∑ i : Fin 1, logPdfDerivBeta 1 1 (X i) = 1 ∧ mleScoreBetaPaper 1 1 X = -1 ∧
        mleScoreBetaPaper 1 1 X ≠ ∑ i : Fin 1, logPdfDerivBeta 1 1 (X i)) := by
  intro X
  refine ⟨fun _ ↦ one_pos, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp [X, logPdfDerivAlpha_def]
  · simp only [mleScoreAlphaPaper_def, Fin.sum_univ_one, X, div_one, Real.one_rpow, Real.log_one]
    norm_num
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  · simp [X, logPdfDerivBeta_def]
  · simp only [mleScoreBetaPaper_def, Fin.sum_univ_one, X, div_one, Real.log_one]
    norm_num
  · simp only [mleScoreBetaPaper_def, Fin.sum_univ_one, X, logPdfDerivBeta_def, div_one,
      Real.log_one]
    norm_num

end Papers.arxiv_2503_14447

end
