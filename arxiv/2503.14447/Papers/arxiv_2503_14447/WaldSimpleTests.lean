module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Papers.arxiv_2503_14447.MDPDEAsymptotics
public import Papers.arxiv_2503_14447.MDPDEUnivariateAsymptotics
public import TauCeti.Probability.Distributions.ChiSquared.Quantile

import PaperLib.Statistics.Asymptotic.SalicruTest
import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Log-Logistic Unimodality and MDPDE Wald-Type Tests for Simple Null Hypotheses

This module formalizes the unimodality of the log-logistic density for $\beta > 1$ (Section 1,
line 57) and the MDPDE-based Wald-type test theory for simple null hypotheses (Section 3.1,
lines 343–455) of `TestWaldLL.tex`:
1. **Unimodality on `(0, ∞)` for `β > 1`**: explicit mode `logLogisticMode α β`, strict
   monotonicity on `(0, logLogisticMode α β]` and `[logLogisticMode α β, ∞)`, and unique global
   maximality on `(0, ∞)`.
2. **Simple-null Wald-type statistics & reductions**: joint (`waldSimpleJointStat`) and
   univariate (`waldSimpleAlphaStat`, `waldSimpleBetaStat`) Wald statistics, identification with
   `ProbabilityTheory.waldStat`, classical $\tau = 0$ Fisher-information reductions, and a
   counterexample refuting the literal classical display on line 353 (`waldSimpleJointPaperZero`,
   which writes $I^{-1}(\theta_0)$ in place of $I(\theta_0)$).
3. **Asymptotic $\chi^2$ limits & level calibration (Theorem 1)**: unconditional $\chi^2_2$ and
   $\chi^2_1$ weak limits for both general compact-domain empirical maximizers and concrete
   Borel-measurable MDPDEs, plus asymptotic level-$\alpha$ rejection probability calibration.
4. **Fraser power consistency & line 452 display refutation**: almost-sure divergence
   $W_n \to +\infty$ and rejection probability convergence $\to 1$ under fixed alternatives,
   refuting the literal display $\lim_{n \to \infty} W_n(\alpha_0, \beta_0) = 1$ on line 452.

## Main declarations

- **Unimodality**: `logLogisticMode`, `logLogisticMode_pos`, `strictMonoOn_logLogisticPDFReal_Ioc`,
  `strictAntiOn_logLogisticPDFReal_Ici`, `logLogisticPDFReal_lt_mode`,
  `isMaxOn_logLogisticPDFReal_mode`.
- **Simple-null Wald statistics & reductions**: `waldSimpleJointStat`, `waldSimpleAlphaStat`,
  `waldSimpleBetaStat`, `waldSimpleJointStat_eq_waldStat`,
  `waldSimpleJointStat_zero_eq_classical`, `waldSimpleAlphaStat_zero_eq_classical`,
  `waldSimpleBetaStat_zero_eq_classical`.
- **Asymptotic $\chi^2$ limits & level calibration**:
  `tendstoInDistribution_waldSimpleJointStat_of_isEmpiricalMaximizerOn`,
  `tendstoInDistribution_waldSimpleJointStat_chiSquared_two`,
  `tendstoInDistribution_waldSimpleAlphaStat_of_isEmpiricalMaximizerOn`,
  `tendstoInDistribution_waldSimpleAlphaStat_chiSquared_one`,
  `tendstoInDistribution_waldSimpleBetaStat_of_isEmpiricalMaximizerOn`,
  `tendstoInDistribution_waldSimpleBetaStat_chiSquared_one`,
  `tendsto_measureReal_waldSimpleJointStat_gt_quantile`,
  `tendsto_measureReal_waldSimpleAlphaStat_gt_quantile`,
  `tendsto_measureReal_waldSimpleBetaStat_gt_quantile`.
- **Fraser power consistency & Section 3.1 errata**:
  `ae_tendsto_atTop_waldSimpleJointStat_mdpdeJointOn`,
  `tendsto_measureReal_waldSimpleJointStat_gt_of_ne`,
  `tendsto_measureReal_waldSimpleJointStat_gt_quantile_of_ne`,
  `tendsto_measureReal_waldSimpleAlphaStat_gt_of_ne`,
  `tendsto_measureReal_waldSimpleBetaStat_gt_of_ne`,
  `waldSimpleJointPaperZero`,
  `not_tendstoInDistribution_waldSimpleJointPaperZero_mdpdeJointOn`,
  `not_ae_tendsto_nhds_one_waldSimpleJointStat_mdpdeJointOn`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 1, line 57;
  Section 3.1, lines 343–455, Definition 1, Theorem 1, eqs. `\label{W1.5}`–`\label{W1.10}`):
  unimodality for $\beta > 1$, simple-null Wald statistics, $\chi^2$ limits, and Fraser consistency.

## Formalization Notes

* In `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 3.1,
  line 353), the classical simple-null Wald statistic is printed as
  $n (\widehat{\boldsymbol{\theta}}_0 - \boldsymbol{\theta}_0)^T
  \boldsymbol{I}^{-1}(\boldsymbol{\theta}_0)
  (\widehat{\boldsymbol{\theta}}_0 - \boldsymbol{\theta}_0)$
  with $\boldsymbol{I}^{-1}(\boldsymbol{\theta}_0)$ instead of
  $\boldsymbol{I}(\boldsymbol{\theta}_0)$
  (whereas $\boldsymbol{\Sigma}_0(\boldsymbol{\theta}_0)^{-1} =
  \boldsymbol{I}(\boldsymbol{\theta}_0)$);
  refuted at $(\alpha_0, \beta_0) = (1, 5)$ by
  `not_tendstoInDistribution_waldSimpleJointPaperZero_mdpdeJointOn`.
* In Section 3.1 (line 452), the Fraser consistency display prints
  $\lim_{n \to \infty} W_n(\alpha_0, \beta_0) = 1$, omitting the power operator
  $\beta_{W_n(\alpha_0, \beta_0)}(\alpha^\ast, \beta^\ast)$; under
  $(\alpha^\ast, \beta^\ast) \neq (\alpha_0, \beta_0)$ the statistic diverges
  $W_n \to +\infty$ almost surely (`ae_tendsto_atTop_waldSimpleJointStat_mdpdeJointOn`)
  and does not converge to $1$ (`not_ae_tendsto_nhds_one_waldSimpleJointStat_mdpdeJointOn`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped Topology RealInnerProductSpace Matrix MatrixOrder NNReal

/-! ### 1. Unimodality of the Log-Logistic Density for $\beta > 1$ -/

/-- Mode $\alpha \left(\frac{\beta - 1}{\beta + 1}\right)^{1 / \beta}$ of the unimodal
log-logistic density `logLogisticPDFReal α β` on `(0, ∞)` for `β > 1`. -/
def logLogisticMode (α β : ℝ) : ℝ :=
  α * ((β - 1) / (β + 1)) ^ (1 / β)

/-- Definitional unfolding of `logLogisticMode`. -/
theorem logLogisticMode_def (α β : ℝ) :
    logLogisticMode α β = α * ((β - 1) / (β + 1)) ^ (1 / β) := by rfl

/-- Positivity of `logLogisticMode α β` for `0 < α` and `1 < β`. -/
theorem logLogisticMode_pos {α β : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    0 < logLogisticMode α β := by
  rw [logLogisticMode_def]
  exact mul_pos hα (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hβ) (by linarith)) _)

private lemma logLogisticMode_rpow {α β : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    (logLogisticMode α β) ^ β = α ^ β * ((β - 1) / (β + 1)) := by
  have hq : 0 < (β - 1) / (β + 1) := div_pos (sub_pos.mpr hβ) (by linarith)
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  rw [logLogisticMode_def, Real.mul_rpow hα.le (Real.rpow_nonneg hq.le _),
    ← Real.rpow_mul hq.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]

private lemma hasDerivAt_log_logLogisticPDFReal_point {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 < x) :
    HasDerivAt (fun y ↦ Real.log (logLogisticPDFReal α β y))
      (((β - 1) * α ^ β - (β + 1) * x ^ β) / (x * (x ^ β + α ^ β))) x := by
  let g : ℝ → ℝ := fun y ↦
    Real.log β + β * Real.log α + (β - 1) * Real.log y - 2 * Real.log (y ^ β + α ^ β)
  have hev : (fun y ↦ Real.log (logLogisticPDFReal α β y)) =ᶠ[𝓝 x] g := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hyβ : 0 < y ^ β := Real.rpow_pos_of_pos hy β
    have hyβ1 : 0 < y ^ (β - 1) := Real.rpow_pos_of_pos hy (β - 1)
    have hαβ : 0 < α ^ β := Real.rpow_pos_of_pos hα β
    have hnum : 0 < β * α ^ β * y ^ (β - 1) := mul_pos (mul_pos hβ hαβ) hyβ1
    have hden : 0 < (y ^ β + α ^ β) ^ 2 := sq_pos_of_pos (add_pos hyβ hαβ)
    rw [logLogisticPDFReal_eq_paper hα hβ hy,
      Real.log_div hnum.ne' hden.ne',
      Real.log_mul (mul_pos hβ hαβ).ne' hyβ1.ne',
      Real.log_mul hβ.ne' hαβ.ne',
      Real.log_rpow hα β, Real.log_rpow hy (β - 1),
      Real.log_pow]
    dsimp only [g]
    push_cast
    ring
  have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ β + α ^ β) (β * x ^ (β - 1)) x := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).fun_add (hasDerivAt_const x (α ^ β))
  have hsum_ne : x ^ β + α ^ β ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos hx β) (Real.rpow_pos_of_pos hα β)).ne'
  have hd_g : HasDerivAt g ((β - 1) * x⁻¹ - 2 * (β * x ^ (β - 1) / (x ^ β + α ^ β))) x := by
    have h1 := (hasDerivAt_const x (Real.log β + β * Real.log α)).fun_add
      ((Real.hasDerivAt_log hx.ne').const_mul (β - 1))
    have h2 := (hd_pow.log hsum_ne).const_mul 2
    simpa [g] using h1.fun_sub h2
  refine (hd_g.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne']
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp
  ring

private lemma continuousOn_log_logLogisticPDFReal_Ioi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ContinuousOn (fun x ↦ Real.log (logLogisticPDFReal α β x)) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_log_logLogisticPDFReal_point hα hβ hx).continuousAt.continuousWithinAt

/-- For `0 < α` and `1 < β`, `logLogisticPDFReal α β` is strictly increasing on
`(0, logLogisticMode α β]`. -/
theorem strictMonoOn_logLogisticPDFReal_Ioc {α β : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    StrictMonoOn (logLogisticPDFReal α β) (Ioc 0 (logLogisticMode α β)) := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hL : StrictMonoOn (fun x ↦ Real.log (logLogisticPDFReal α β x))
      (Ioc 0 (logLogisticMode α β)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (logLogisticMode α β))
      ((continuousOn_log_logLogisticPDFReal_Ioi hα hβ_pos).mono Ioc_subset_Ioi_self)
      fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_log_logLogisticPDFReal_point hα hβ_pos hx.1).deriv]
    have hpow : x ^ β < (β - 1) * α ^ β / (β + 1) := by
      have h1 : x ^ β < (logLogisticMode α β) ^ β := Real.rpow_lt_rpow hx.1.le hx.2 hβ_pos
      rw [logLogisticMode_rpow hα hβ] at h1
      linarith [show α ^ β * ((β - 1) / (β + 1)) = (β - 1) * α ^ β / (β + 1) by ring]
    have hnum : 0 < (β - 1) * α ^ β - (β + 1) * x ^ β := by
      have hmul := (lt_div_iff₀ (by linarith : 0 < β + 1)).mp hpow
      linarith
    have hden : 0 < x * (x ^ β + α ^ β) :=
      mul_pos hx.1 (add_pos (Real.rpow_pos_of_pos hx.1 β) (Real.rpow_pos_of_pos hα β))
    exact div_pos hnum hden
  intro x₁ hx₁ x₂ hx₂ h12
  exact (Real.log_lt_log_iff (logLogisticPDFReal_pos hα hβ_pos hx₁.1)
    (logLogisticPDFReal_pos hα hβ_pos hx₂.1)).mp (hL hx₁ hx₂ h12)

/-- For `0 < α` and `1 < β`, `logLogisticPDFReal α β` is strictly decreasing on
`[logLogisticMode α β, ∞)`. -/
theorem strictAntiOn_logLogisticPDFReal_Ici {α β : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    StrictAntiOn (logLogisticPDFReal α β) (Ici (logLogisticMode α β)) := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hm_pos : 0 < logLogisticMode α β := logLogisticMode_pos hα hβ
  have hsub : Ici (logLogisticMode α β) ⊆ Ioi 0 := fun _ hx ↦ hm_pos.trans_le hx
  have hL : StrictAntiOn (fun x ↦ Real.log (logLogisticPDFReal α β x))
      (Ici (logLogisticMode α β)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici (logLogisticMode α β))
      ((continuousOn_log_logLogisticPDFReal_Ioi hα hβ_pos).mono hsub) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hm_pos.trans hx
    rw [(hasDerivAt_log_logLogisticPDFReal_point hα hβ_pos hx_pos).deriv]
    have hpow : (β - 1) * α ^ β / (β + 1) < x ^ β := by
      have h1 : (logLogisticMode α β) ^ β < x ^ β := Real.rpow_lt_rpow hm_pos.le hx hβ_pos
      rw [logLogisticMode_rpow hα hβ] at h1
      linarith [show α ^ β * ((β - 1) / (β + 1)) = (β - 1) * α ^ β / (β + 1) by ring]
    have hnum : (β - 1) * α ^ β - (β + 1) * x ^ β < 0 := by
      have hmul := (div_lt_iff₀ (by linarith : 0 < β + 1)).mp hpow
      linarith
    have hden : 0 < x * (x ^ β + α ^ β) :=
      mul_pos hx_pos (add_pos (Real.rpow_pos_of_pos hx_pos β) (Real.rpow_pos_of_pos hα β))
    exact div_neg_of_neg_of_pos hnum hden
  intro x₁ hx₁ x₂ hx₂ h12
  exact (Real.log_lt_log_iff (logLogisticPDFReal_pos hα hβ_pos (hsub hx₂))
    (logLogisticPDFReal_pos hα hβ_pos (hsub hx₁))).mp (hL hx₁ hx₂ h12)

/-- Strict monotonicity of `logLogisticPDFReal α β` to the left of `logLogisticMode α β`. -/
theorem logLogisticPDFReal_lt_of_lt_le_mode {α β x₁ x₂ : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hx₁ : 0 < x₁) (h12 : x₁ < x₂) (hx₂ : x₂ ≤ logLogisticMode α β) :
    logLogisticPDFReal α β x₁ < logLogisticPDFReal α β x₂ :=
  strictMonoOn_logLogisticPDFReal_Ioc hα hβ ⟨hx₁, h12.le.trans hx₂⟩ ⟨hx₁.trans h12, hx₂⟩ h12

/-- Strict antitonicity of `logLogisticPDFReal α β` to the right of `logLogisticMode α β`. -/
theorem logLogisticPDFReal_lt_of_mode_le_lt {α β x₁ x₂ : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hx₁ : logLogisticMode α β ≤ x₁) (h12 : x₁ < x₂) :
    logLogisticPDFReal α β x₂ < logLogisticPDFReal α β x₁ :=
  strictAntiOn_logLogisticPDFReal_Ici hα hβ hx₁ (hx₁.trans h12.le) h12

/-- Unique strict global maximality of `logLogisticMode α β` on `(0, ∞)` for `0 < α` and `1 < β`. -/
theorem logLogisticPDFReal_lt_mode {α β x : ℝ} (hα : 0 < α) (hβ : 1 < β) (hx : 0 < x)
    (hne : x ≠ logLogisticMode α β) :
    logLogisticPDFReal α β x < logLogisticPDFReal α β (logLogisticMode α β) := by
  rcases lt_trichotomy x (logLogisticMode α β) with hlt | rfl | hgt
  · exact logLogisticPDFReal_lt_of_lt_le_mode hα hβ hx hlt le_rfl
  · exact False.elim (hne rfl)
  · exact logLogisticPDFReal_lt_of_mode_le_lt hα hβ le_rfl hgt

/-- Global maximality (`IsMaxOn`) of `logLogisticMode α β` on `(0, ∞)` for `0 < α` and `1 < β`. -/
theorem isMaxOn_logLogisticPDFReal_mode {α β : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    IsMaxOn (logLogisticPDFReal α β) (Ioi 0) (logLogisticMode α β) := by
  intro x hx
  by_cases hxe : x = logLogisticMode α β
  · simp [hxe]
  · exact (logLogisticPDFReal_lt_mode hα hβ hx hxe).le

/-! ### 2. Simple-Null Wald-Type Statistics, Fisher Reductions, and Line 353 Counterexample -/

/-- Simple-null joint Wald-type test statistic
$W_n(\hat{\theta}_\tau) = n (\hat{\theta}_\tau - \theta_0)^T \Sigma_\tau(\theta_0)^{-1}
(\hat{\theta}_\tau - \theta_0)$ for testing $(\alpha, \beta) = (\alpha_0, \beta_0)$ (Definition 1,
eqs. `W1.6`–`W1.7`). -/
def waldSimpleJointStat (τ α₀ β₀ : ℝ) (n : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (n : ℝ) * mahalanobisForm (sigmaMat τ α₀ β₀) (θ_hat - !₂[α₀, β₀])

/-- Definitional unfolding of `waldSimpleJointStat`. -/
theorem waldSimpleJointStat_def (τ α₀ β₀ : ℝ) (n : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    waldSimpleJointStat τ α₀ β₀ n θ_hat =
      (n : ℝ) * mahalanobisForm (sigmaMat τ α₀ β₀) (θ_hat - !₂[α₀, β₀]) := by rfl

/-- Simple-null scale Wald-type test statistic
$W_n(\hat{\alpha}_\tau) = n (\hat{\alpha}_\tau - \alpha_0)^2 (J_\tau^{11}(\alpha_0, \beta_0)^2 /
K_\tau^{11}(\alpha_0, \beta_0))$ for testing $\alpha = \alpha_0$ with known shape $\beta_0$. -/
def waldSimpleAlphaStat (τ α₀ β₀ : ℝ) (n : ℕ) (α_hat : ℝ) : ℝ :=
  (n : ℝ) * (α_hat - α₀) ^ 2 * ((J11 τ α₀ β₀) ^ 2 / K11 τ α₀ β₀)

/-- Definitional unfolding of `waldSimpleAlphaStat`. -/
theorem waldSimpleAlphaStat_def (τ α₀ β₀ : ℝ) (n : ℕ) (α_hat : ℝ) :
    waldSimpleAlphaStat τ α₀ β₀ n α_hat =
      (n : ℝ) * (α_hat - α₀) ^ 2 * ((J11 τ α₀ β₀) ^ 2 / K11 τ α₀ β₀) := by rfl

/-- Simple-null shape Wald-type test statistic
$W_n(\hat{\beta}_\tau) = n (\hat{\beta}_\tau - \beta_0)^2 (J_\tau^{22}(\alpha_0, \beta_0)^2 /
K_\tau^{22}(\alpha_0, \beta_0))$ for testing $\beta = \beta_0$ with known scale $\alpha_0$. -/
def waldSimpleBetaStat (τ α₀ β₀ : ℝ) (n : ℕ) (β_hat : ℝ) : ℝ :=
  (n : ℝ) * (β_hat - β₀) ^ 2 * ((J22 τ α₀ β₀) ^ 2 / K22 τ α₀ β₀)

/-- Definitional unfolding of `waldSimpleBetaStat`. -/
theorem waldSimpleBetaStat_def (τ α₀ β₀ : ℝ) (n : ℕ) (β_hat : ℝ) :
    waldSimpleBetaStat τ α₀ β₀ n β_hat =
      (n : ℝ) * (β_hat - β₀) ^ 2 * ((J22 τ α₀ β₀) ^ 2 / K22 τ α₀ β₀) := by rfl

/-- `waldSimpleJointStat` matches `ProbabilityTheory.waldStat` evaluated at rate `√n`, null
parameter `!₂[α₀, β₀]`, and precision matrix `(sigmaMat τ α₀ β₀)⁻¹`. -/
theorem waldSimpleJointStat_eq_waldStat {Ω : Type*} (τ α₀ β₀ : ℝ) (n : ℕ)
    (θ_hat : Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    waldSimpleJointStat τ α₀ β₀ n (θ_hat ω) =
      waldStat (√(n : ℝ)) !₂[α₀, β₀] θ_hat (fun _ ↦ (sigmaMat τ α₀ β₀)⁻¹) ω := by
  rw [waldSimpleJointStat_def, waldStat_eq_matrixQuadForm,
    ← mahalanobisForm_eq_matrixQuadForm_inv,
    mahalanobisForm_smul, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- At `τ = 0` with `0 < α₀` and `0 < β₀`, `waldSimpleJointStat 0 α₀ β₀` reduces to the
classical Fisher-information Wald statistic `n * (θ_hat - θ₀)ᵀ I(θ₀) (θ_hat - θ₀)`. -/
theorem waldSimpleJointStat_zero_eq_classical {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (n : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    waldSimpleJointStat 0 α₀ β₀ n θ_hat =
      (n : ℝ) * matrixQuadForm (JMat 0 α₀ β₀) (θ_hat - !₂[α₀, β₀]) := by
  have hu : IsUnit (JMat 0 α₀ β₀).det :=
    isUnit_iff_ne_zero.mpr (posDef_JMat hα₀ hβ₀ le_rfl (dpdMomentCondition_zero β₀)).det_pos.ne'
  rw [waldSimpleJointStat_def, mahalanobisForm_eq_matrixQuadForm_inv,
    sigmaMat_zero hα₀ hβ₀, Matrix.nonsing_inv_nonsing_inv _ hu]

/-- At `τ = 0` with `0 < α₀` and `0 < β₀`, `waldSimpleAlphaStat 0 α₀ β₀` reduces to the
classical Fisher-information scale Wald statistic `n * (α_hat - α₀) ^ 2 * J11 0 α₀ β₀`. -/
theorem waldSimpleAlphaStat_zero_eq_classical {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (n : ℕ) (α_hat : ℝ) :
    waldSimpleAlphaStat 0 α₀ β₀ n α_hat =
      (n : ℝ) * (α_hat - α₀) ^ 2 * J11 0 α₀ β₀ := by
  have hJ := J11_pos hα₀ hβ₀ le_rfl (dpdMomentCondition_zero β₀)
  have hK : K11 0 α₀ β₀ = J11 0 α₀ β₀ := by
    simpa [KMat_zero_zero, JMat_zero_zero] using congrFun (congrFun (KMat_zero α₀ β₀) 0) 0
  rw [waldSimpleAlphaStat_def, hK, sq (J11 0 α₀ β₀), mul_div_cancel_right₀ _ hJ.ne']

/-- At `τ = 0` with `0 < α₀` and `0 < β₀`, `waldSimpleBetaStat 0 α₀ β₀` reduces to the
classical Fisher-information shape Wald statistic `n * (β_hat - β₀) ^ 2 * J22 0 α₀ β₀`. -/
theorem waldSimpleBetaStat_zero_eq_classical {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (n : ℕ) (β_hat : ℝ) :
    waldSimpleBetaStat 0 α₀ β₀ n β_hat =
      (n : ℝ) * (β_hat - β₀) ^ 2 * J22 0 α₀ β₀ := by
  have hJ := J22_pos hα₀ hβ₀ le_rfl (dpdMomentCondition_zero β₀)
  have hK : K22 0 α₀ β₀ = J22 0 α₀ β₀ := by
    simpa [KMat_one_one, JMat_one_one] using congrFun (congrFun (KMat_zero α₀ β₀) 1) 1
  rw [waldSimpleBetaStat_def, hK, sq (J22 0 α₀ β₀), mul_div_cancel_right₀ _ hJ.ne']

/-- Literal displayed formula for the classical simple-null Wald statistic in Section 3.1
(line 353) of `TestWaldLL.tex`, which writes $I^{-1}(\theta_0)$
instead of $I(\theta_0)$ (`= JMat 0 α₀ β₀`). -/
def waldSimpleJointPaperZero (α₀ β₀ : ℝ) (n : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (n : ℝ) * mahalanobisForm (JMat 0 α₀ β₀) (θ_hat - !₂[α₀, β₀])

/-- Definitional unfolding of `waldSimpleJointPaperZero`. -/
theorem waldSimpleJointPaperZero_def (α₀ β₀ : ℝ) (n : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    waldSimpleJointPaperZero α₀ β₀ n θ_hat =
      (n : ℝ) * mahalanobisForm (JMat 0 α₀ β₀) (θ_hat - !₂[α₀, β₀]) := by rfl

private lemma map_mahalanobisForm_JMat_zero_1_5_ne_chiSquared_two :
    (multivariateGaussian 0 (JMat 0 1 5)⁻¹).map (mahalanobisForm (JMat 0 1 5)) ≠
      chiSquaredMeasure 2 := by
  intro heq
  have h1pos : (0 : ℝ) < 1 := one_pos
  have h5pos : (0 : ℝ) < 5 := by norm_num
  have hJ := posDef_JMat h1pos h5pos le_rfl (dpdMomentCondition_zero 5)
  let S : Matrix (Fin 2) (Fin 2) ℝ := (JMat 0 1 5)⁻¹
  have hS : S.PosDef := hJ.inv
  have hJ11 : J11 0 1 5 = 25 / 3 := by rw [J11_zero h1pos h5pos]; norm_num
  have hJ12 : J12 0 1 5 = 0 := J12_zero h1pos h5pos
  have hJ22 : J22 0 1 5 = (3 + Real.pi ^ 2) / 225 := by rw [J22_zero 1 h5pos]; norm_num
  have hJdiag : JMat 0 1 5 = Matrix.diagonal ![25 / 3, (3 + Real.pi ^ 2) / 225] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [JMat_zero_zero, JMat_zero_one, JMat_one_zero,
      JMat_one_one, hJ11, hJ12, hJ22]
  have hSdiag : S = Matrix.diagonal ![3 / 25, 225 / (3 + Real.pi ^ 2)] := by
    apply Matrix.inv_eq_left_inv
    rw [hJdiag, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    ext i; fin_cases i
    · norm_num
    · dsimp
      field_simp
  let t : ℝ := -1
  have ht_chi : t < 2⁻¹ := by dsimp [t]; norm_num
  have hS_psd : S.PosSemidef := hS.posSemidef
  have hB_psd : (CFC.sqrt S * S * CFC.sqrt S).PosSemidef := by
    have hsqrt_symm : (CFC.sqrt S)ᴴ = CFC.sqrt S :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
    have hraw := hS_psd.conjTranspose_mul_mul_same (CFC.sqrt S)
    rwa [hsqrt_symm] at hraw
  have hpencil : (1 - (2 * t) • (CFC.sqrt S * S * CFC.sqrt S)).PosDef := by
    have hrew : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (2 * t) • (CFC.sqrt S * S * CFC.sqrt S) =
        1 + (2 : ℝ) • (CFC.sqrt S * S * CFC.sqrt S) := by
      dsimp [t]; ext i j; simp [sub_eq_add_neg]
    rw [hrew]
    exact Matrix.PosDef.one.add_posSemidef (hB_psd.smul (by norm_num : (0 : ℝ) ≤ 2))
  have hmgf_lhs : mgf (matrixQuadForm S) (multivariateGaussian 0 S) t =
      (1 - (2 * t) • (S * S)).det ^ (-1 / 2 : ℝ) := by
    have heq_f : matrixQuadForm S = fun x ↦ ⟪x, S.toEuclideanLin x⟫ :=
      funext (matrixQuadForm_def _)
    rw [heq_f]
    exact mgf_inner_toEuclideanLin_multivariateGaussian hS_psd hS.isHermitian hpencil
  have hmgf_map : mgf id ((multivariateGaussian 0 S).map (matrixQuadForm S)) t =
      mgf (matrixQuadForm S) (multivariateGaussian 0 S) t := by
    have hmeas : Measurable (matrixQuadForm S) := by
      have h1 : matrixQuadForm S = fun x ↦ ⟪x, S.toEuclideanLin x⟫ :=
        funext (matrixQuadForm_def _)
      rw [h1]; fun_prop
    exact congrFun (mgf_id_map hmeas.aemeasurable) t
  have hmgf_rhs : mgf id (chiSquaredMeasure 2) t = 3⁻¹ := by
    rw [mgf_id_chiSquaredMeasure zero_le_two ht_chi]; dsimp [t]; norm_num
  have hdet_val : (1 - (2 * t) • (S * S)).det =
      (1 + 2 * (3 / 25 : ℝ) ^ 2) * (1 + 2 * (225 / (3 + Real.pi ^ 2)) ^ 2) := by
    rw [hSdiag, Matrix.diagonal_mul_diagonal]
    have hM : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (2 * t) • Matrix.diagonal (fun i ↦ ![3 / 25, 225 / (3 + Real.pi ^ 2)] i *
          ![3 / 25, 225 / (3 + Real.pi ^ 2)] i) =
        Matrix.diagonal ![1 + 2 * (3 / 25 : ℝ) ^ 2,
          1 + 2 * (225 / (3 + Real.pi ^ 2)) ^ 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> dsimp [t] <;> simp <;> ring
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
  have hdet_gt : (9 : ℝ) < (1 - (2 * t) • (S * S)).det := by
    rw [hdet_val]
    have hpi_ub : 3 + Real.pi ^ 2 < 19 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    have hfrac : (11 : ℝ) < 225 / (3 + Real.pi ^ 2) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have h1 : (1 : ℝ) < 1 + 2 * (3 / 25 : ℝ) ^ 2 := by norm_num
    have h2 : (9 : ℝ) < 1 + 2 * (225 / (3 + Real.pi ^ 2)) ^ 2 := by nlinarith
    nlinarith
  have hq_eq : mahalanobisForm (JMat 0 1 5) = matrixQuadForm S := rfl
  have hmgf_eq : ((1 - (2 * t) • (S * S)).det) ^ (-1 / 2 : ℝ) = 3⁻¹ := by
    rw [← hmgf_lhs, ← hmgf_map, ← hq_eq, heq, hmgf_rhs]
  set D : ℝ := (1 - (2 * t) • (S * S)).det
  have hD_pos : 0 < D := by linarith
  have hdet_eq : D = 9 := by
    have h2 : (D ^ (-1 / 2 : ℝ)) ^ (2 : ℕ) = (3⁻¹ : ℝ) ^ (2 : ℕ) :=
      congrArg (fun x : ℝ ↦ x ^ (2 : ℕ)) hmgf_eq
    rw [← Real.rpow_natCast (D ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hD_pos.le] at h2
    have hexp : (-1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
    have hrhs : (3⁻¹ : ℝ) ^ (2 : ℕ) = 9⁻¹ := by norm_num
    rw [hexp, Real.rpow_neg_one, hrhs] at h2
    exact inv_inj.mp h2
  linarith

/-- At `(α₀, β₀) = (1, 5)`, no consistent compact-domain MLE (`τ = 0`) makes the literal Section 3.1
line 353 formula `waldSimpleJointPaperZero 1 5` converge in distribution to `chiSquaredMeasure 2`.
-/
theorem not_tendstoInDistribution_waldSimpleJointPaperZero_of_isEmpiricalMaximizerOn
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1) (hKint : K ∈ 𝓝 (!₂[(1 : ℝ), 5]))
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure 1 5) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective 0 (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω))
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 2) P') :
    ¬ TendstoInDistribution
      (fun (n : ℕ) ω ↦ waldSimpleJointPaperZero 1 5 n (θ_hat n ω))
      atTop W (fun _ ↦ P) P' := by
  intro hconv
  have h1pos : (0 : ℝ) < 1 := one_pos
  have h5pos : (0 : ℝ) < 5 := by norm_num
  have hmom0 : dpdMomentCondition 5 (2 * 0) := by rw [mul_zero]; exact dpdMomentCondition_zero 5
  have hKdom' : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) 0 ∧
      0 < 5 + 0 * (θ 1 - 1) := fun θ hθ ↦
    ⟨(hKdom θ hθ).1, (hKdom θ hθ).2, dpdMomentCondition_zero (θ 1), by norm_num⟩
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (sigmaMat 0 1 5)) (multivariateGaussian 0 (sigmaMat 0 1 5)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := tendstoInDistribution_mdpdeJoint_of_isEmpiricalMaximizerOn h1pos h5pos le_rfl hmom0
    hK hKdom' hKint hindep hX hθ_meas hmax hZ
  have hcont : Continuous (mahalanobisForm (JMat 0 1 5)) := by
    rw [funext (mahalanobisForm_def (JMat 0 1 5))]; fun_prop
  have hlim := hclt.continuous_comp hcont
  have hpt : (fun (n : ℕ) ↦ mahalanobisForm (JMat 0 1 5) ∘
        fun ω ↦ √(n : ℝ) • (θ_hat n ω - !₂[(1 : ℝ), 5])) =
      fun (n : ℕ) ω ↦ waldSimpleJointPaperZero 1 5 n (θ_hat n ω) := by
    ext n ω
    simp only [Function.comp_apply]
    rw [waldSimpleJointPaperZero_def, mahalanobisForm_smul, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hpt] at hlim
  have huniq := tendsto_nhds_unique hlim.tendsto hconv.tendsto
  have hmeas_eq := congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ)) huniq
  simp only [ProbabilityMeasure.coe_mk] at hmeas_eq
  rw [sigmaMat_zero h1pos h5pos, hW.map_eq] at hmeas_eq
  exact map_mahalanobisForm_JMat_zero_1_5_ne_chiSquared_two hmeas_eq

/-- At `(α₀, β₀) = (1, 5)`, the literal Section 3.1 line 353 formula `waldSimpleJointPaperZero 1 5`
evaluated on the concrete MLE `mdpdeJointOn 0 K` does not converge in distribution to
`chiSquaredMeasure 2`. -/
theorem not_tendstoInDistribution_waldSimpleJointPaperZero_mdpdeJointOn
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1) (hKint : K ∈ 𝓝 (!₂[(1 : ℝ), 5]))
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure 1 5) P)
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 2) P') :
    ¬ TendstoInDistribution
      (fun (n : ℕ) ω ↦ waldSimpleJointPaperZero 1 5 n
        (mdpdeJointOn 0 K (fun i : Fin n ↦ X (i : ℕ) ω)))
      atTop W (fun _ ↦ P) P' := by
  have hmem₀ : (!₂[(1 : ℝ), 5] : EuclideanSpace ℝ (Fin 2)) ∈ K := mem_of_mem_nhds hKint
  refine not_tendstoInDistribution_waldSimpleJointPaperZero_of_isEmpiricalMaximizerOn
    hK hKdom hKint hindep hX (fun n ↦ (measurable_mdpdeJointOn le_rfl ⟨_, hmem₀⟩ hK
      (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2, dpdMomentCondition_zero (θ 1)⟩)
      (fun i ↦ hX_meas (i : ℕ))).aemeasurable) ?_ hW
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦ isEmpiricalMaximizerOn_mdpdeJointOn le_rfl ⟨_, hmem₀⟩ hK
    (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2, dpdMomentCondition_zero (θ 1)⟩) (fun i ↦ hpos i)

/-! ### 3. Simple-Null Asymptotic $\chi^2$ Limits (Theorem 1) and Level-$\alpha$ Calibration -/

private lemma hasLaw_sq_div_gaussianReal {v : ℝ} (hv : 0 < v) :
    HasLaw (fun x : ℝ ↦ x ^ 2 / v) (chiSquaredMeasure 1)
      (gaussianReal 0 (NNReal.mk v hv.le)) := by
  have hstd : (gaussianReal 0 (NNReal.mk v hv.le)).map (fun x : ℝ ↦ (√v)⁻¹ * x) =
      gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1; apply NNReal.coe_injective
    simp [inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  have hcomp : (fun x : ℝ ↦ x ^ 2 / v) = (fun y : ℝ ↦ y ^ 2) ∘ (fun x : ℝ ↦ (√v)⁻¹ * x) := by
    funext x; simp only [Function.comp_apply, mul_pow, inv_pow, Real.sq_sqrt hv.le, div_eq_inv_mul]
  refine ⟨by fun_prop, ?_⟩
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hstd, gaussianReal_map_sq]

private lemma tendstoInDistribution_sq_div_of_gaussian {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {v : ℝ} (hv : 0 < v) {Y : ℕ → Ω → ℝ} {W : Ω' → ℝ}
    (hY : TendstoInDistribution Y atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk v hv.le)))
    (hW : HasLaw W (chiSquaredMeasure 1) P') :
    TendstoInDistribution (fun n ω ↦ (Y n ω) ^ 2 / v) atTop W (fun _ ↦ P) P' := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2 / v) := by fun_prop
  have hcomp := hY.continuous_comp hcont
  have hlaw := hasLaw_sq_div_gaussianReal hv
  exact (tendstoInDistribution_congr_target_law hlaw.aemeasurable hW.aemeasurable
    (hlaw.map_eq.trans hW.map_eq.symm)).mp hcomp

private lemma tendstoInDistribution_mahalanobisForm_of_gaussian {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {W : Ω' → ℝ}
    (hY : TendstoInDistribution Y atTop (id : EuclideanSpace ℝ (Fin 2) → _) (fun _ ↦ P)
      (multivariateGaussian 0 S))
    (hW : HasLaw W (chiSquaredMeasure 2) P') :
    TendstoInDistribution (fun n ω ↦ mahalanobisForm S (Y n ω)) atTop W (fun _ ↦ P) P' := by
  have hcont : Continuous (mahalanobisForm S) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]; fun_prop
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → _) (multivariateGaussian 0 S)
      (multivariateGaussian 0 S) := ⟨aemeasurable_id, Measure.map_id⟩
  have hlaw : HasLaw (mahalanobisForm S) (chiSquaredMeasure 2) (multivariateGaussian 0 S) := by
    simpa [Fintype.card_fin] using hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ
  exact (tendstoInDistribution_congr_target_law hlaw.aemeasurable hW.aemeasurable
    (hlaw.map_eq.trans hW.map_eq.symm)).mp (hY.continuous_comp hcont)

/-- **Theorem 1 (joint simple-null Wald limit, general compact-domain MDPDE)**: for any
a.e.-measurable compact-domain empirical maximizer `θ_hat n` with `K ∈ 𝓝 !₂[α₀, β₀]`,
`waldSimpleJointStat τ α₀ β₀ n (θ_hat n ω) →_d χ²_2` under `logLogisticMeasure α₀ β₀`. -/
theorem tendstoInDistribution_waldSimpleJointStat_of_isEmpiricalMaximizerOn {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω))
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 2) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ waldSimpleJointStat τ α₀ β₀ n (θ_hat n ω))
      atTop W (fun _ ↦ P) P' := by
  have hclt := tendstoInDistribution_mdpdeJoint_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK hKdom
    hKint hindep hX hθ_meas hmax (W := id) ⟨aemeasurable_id, Measure.map_id⟩
  have hres := tendstoInDistribution_mahalanobisForm_of_gaussian (posDef_sigmaMat hα₀ hβ₀ hτ hmom)
    hclt hW
  have hpt : (fun (n : ℕ) ω ↦ mahalanobisForm (sigmaMat τ α₀ β₀)
        (√(n : ℝ) • (θ_hat n ω - !₂[α₀, β₀]))) =
      fun (n : ℕ) ω ↦ waldSimpleJointStat τ α₀ β₀ n (θ_hat n ω) := by
    ext n ω
    rw [waldSimpleJointStat_def, mahalanobisForm_smul, Real.sq_sqrt (Nat.cast_nonneg n)]
  simpa only [hpt] using hres

/-- **Theorem 1 (joint simple-null Wald limit, concrete `mdpdeJointOn`)**:
`waldSimpleJointStat τ α₀ β₀ n (mdpdeJointOn τ K X) →_d χ²_2` under `logLogisticMeasure α₀ β₀`.
-/
theorem tendstoInDistribution_waldSimpleJointStat_chiSquared_two {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P)
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 2) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ waldSimpleJointStat τ α₀ β₀ n
        (mdpdeJointOn τ K (fun i : Fin n ↦ X (i : ℕ) ω)))
      atTop W (fun _ ↦ P) P' := by
  have hmem₀ : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ K := mem_of_mem_nhds hKint
  refine tendstoInDistribution_waldSimpleJointStat_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom
    hK hKdom hKint hindep hX (fun n ↦ (measurable_mdpdeJointOn hτ ⟨_, hmem₀⟩ hK
      (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩)
      (fun i ↦ hX_meas (i : ℕ))).aemeasurable) ?_ hW
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦ isEmpiricalMaximizerOn_mdpdeJointOn hτ ⟨_, hmem₀⟩ hK
    (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩) (fun i ↦ hpos i)

/-- **Theorem 1 (scale simple-null Wald limit, general compact-domain MDPDE)**:
`waldSimpleAlphaStat τ α₀ β₀ n (α_hat n ω) →_d χ²_1` under `logLogisticMeasure α₀ β₀`. -/
theorem tendstoInDistribution_waldSimpleAlphaStat_of_isEmpiricalMaximizerOn {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {Kα : Set ℝ} (hK : IsCompact Kα) (hKpos : Kα ⊆ Ioi 0) (hKint : Kα ∈ 𝓝 α₀)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P)
    {α_hat : ℕ → Ω → ℝ} (hα_meas : ∀ n, AEMeasurable (α_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn Kα
        (fun α ↦ llEmpiricalDPDObjective τ α β₀ (fun i : Fin n ↦ X (i : ℕ) ω))
        (α_hat n ω))
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ waldSimpleAlphaStat τ α₀ β₀ n (α_hat n ω))
      atTop W (fun _ ↦ P) P' := by
  have hJ11 := J11_pos hα₀ hβ₀ hτ (dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom)
  have hK11 := K11_pos hα₀ hβ₀ hτ hmom
  let v : ℝ := (J11 τ α₀ β₀)⁻¹ * K11 τ α₀ β₀ * (J11 τ α₀ β₀)⁻¹
  have hv : 0 < v := by dsimp [v]; positivity
  have hclt := tendstoInDistribution_mdpdeAlpha_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom
    hK hKpos hKint hindep hX hα_meas hmax
    (W := (id : ℝ → ℝ)) (P' := gaussianReal 0 (NNReal.mk v hv.le))
    ⟨aemeasurable_id, Measure.map_id⟩
  have hres := tendstoInDistribution_sq_div_of_gaussian hv hclt hW
  have hpt : (fun (n : ℕ) ω ↦ (√(n : ℝ) * (α_hat n ω - α₀)) ^ 2 / v) =
      fun (n : ℕ) ω ↦ waldSimpleAlphaStat τ α₀ β₀ n (α_hat n ω) := by
    ext n ω
    rw [waldSimpleAlphaStat_def, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    dsimp [v]; field_simp [hJ11.ne', hK11.ne']
  simpa only [hpt] using hres

/-- **Theorem 1 (scale simple-null Wald limit, concrete `mdpdeAlphaOn`)**:
`waldSimpleAlphaStat τ α₀ β₀ n (mdpdeAlphaOn τ β₀ Kα X) →_d χ²_1` under `logLogisticMeasure α₀ β₀`.
-/
theorem tendstoInDistribution_waldSimpleAlphaStat_chiSquared_one {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {Kα : Set ℝ} (hK : IsCompact Kα) (hKpos : Kα ⊆ Ioi 0) (hKint : Kα ∈ 𝓝 α₀)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P)
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ waldSimpleAlphaStat τ α₀ β₀ n
        (mdpdeAlphaOn τ β₀ Kα (fun i : Fin n ↦ X (i : ℕ) ω)))
      atTop W (fun _ ↦ P) P' := by
  have hmom1 := dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom
  have hmem₀ : α₀ ∈ Kα := mem_of_mem_nhds hKint
  refine tendstoInDistribution_waldSimpleAlphaStat_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom
    hK hKpos hKint hindep hX (fun n ↦ (measurable_mdpdeAlphaOn hβ₀ hτ hmom1 ⟨_, hmem₀⟩ hK hKpos
      (fun i ↦ hX_meas (i : ℕ))).aemeasurable) ?_ hW
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦
    isEmpiricalMaximizerOn_mdpdeAlphaOn hβ₀ hτ hmom1 ⟨_, hmem₀⟩ hK hKpos (fun i ↦ hpos i)

/-- **Theorem 1 (shape simple-null Wald limit, general compact-domain MDPDE)**:
`waldSimpleBetaStat τ α₀ β₀ n (β_hat n ω) →_d χ²_1` under `logLogisticMeasure α₀ β₀`. -/
theorem tendstoInDistribution_waldSimpleBetaStat_of_isEmpiricalMaximizerOn {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {Kβ : Set ℝ} (hK : IsCompact Kβ)
    (hKdom : ∀ β ∈ Kβ, 0 < β ∧ dpdMomentCondition β τ ∧ 0 < β₀ + τ * (β - 1))
    (hKint : Kβ ∈ 𝓝 β₀)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P)
    {β_hat : ℕ → Ω → ℝ} (hβ_meas : ∀ n, AEMeasurable (β_hat n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn Kβ
        (fun β ↦ llEmpiricalDPDObjective τ α₀ β (fun i : Fin n ↦ X (i : ℕ) ω))
        (β_hat n ω))
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ waldSimpleBetaStat τ α₀ β₀ n (β_hat n ω))
      atTop W (fun _ ↦ P) P' := by
  have hJ22 := J22_pos hα₀ hβ₀ hτ (dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom)
  have hK22 := K22_pos hα₀ hβ₀ hτ hmom
  let v : ℝ := (J22 τ α₀ β₀)⁻¹ * K22 τ α₀ β₀ * (J22 τ α₀ β₀)⁻¹
  have hv : 0 < v := by dsimp [v]; positivity
  have hclt := tendstoInDistribution_mdpdeBeta_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom
    hK hKdom hKint hindep hX hβ_meas hmax
    (W := (id : ℝ → ℝ)) (P' := gaussianReal 0 (NNReal.mk v hv.le))
    ⟨aemeasurable_id, Measure.map_id⟩
  have hres := tendstoInDistribution_sq_div_of_gaussian hv hclt hW
  have hpt : (fun (n : ℕ) ω ↦ (√(n : ℝ) * (β_hat n ω - β₀)) ^ 2 / v) =
      fun (n : ℕ) ω ↦ waldSimpleBetaStat τ α₀ β₀ n (β_hat n ω) := by
    ext n ω
    rw [waldSimpleBetaStat_def, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    dsimp [v]; field_simp [hJ22.ne', hK22.ne']
  simpa only [hpt] using hres

/-- **Theorem 1 (shape simple-null Wald limit, concrete `mdpdeBetaOn`)**:
`waldSimpleBetaStat τ α₀ β₀ n (mdpdeBetaOn τ α₀ Kβ X) →_d χ²_1` under `logLogisticMeasure α₀ β₀`.
-/
theorem tendstoInDistribution_waldSimpleBetaStat_chiSquared_one {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {Kβ : Set ℝ} (hK : IsCompact Kβ)
    (hKdom : ∀ β ∈ Kβ, 0 < β ∧ dpdMomentCondition β τ ∧ 0 < β₀ + τ * (β - 1))
    (hKint : Kβ ∈ 𝓝 β₀)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P)
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ waldSimpleBetaStat τ α₀ β₀ n
        (mdpdeBetaOn τ α₀ Kβ (fun i : Fin n ↦ X (i : ℕ) ω)))
      atTop W (fun _ ↦ P) P' := by
  have hmem₀ : β₀ ∈ Kβ := mem_of_mem_nhds hKint
  refine tendstoInDistribution_waldSimpleBetaStat_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom
    hK hKdom hKint hindep hX (fun n ↦ (measurable_mdpdeBetaOn hα₀ hτ ⟨_, hmem₀⟩ hK
      (fun β hβ ↦ ⟨(hKdom β hβ).1, (hKdom β hβ).2.1⟩) (fun i ↦ hX_meas (i : ℕ))).aemeasurable)
      ?_ hW
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦ isEmpiricalMaximizerOn_mdpdeBetaOn hα₀ hτ ⟨_, hmem₀⟩ hK
    (fun β hβ ↦ ⟨(hKdom β hβ).1, (hKdom β hβ).2.1⟩) (fun i ↦ hpos i)

/-- Asymptotic level-`α_sig` rejection probability calibration for the simple-null joint Wald-type
test `waldSimpleJointStat`. -/
theorem tendsto_measureReal_waldSimpleJointStat_gt_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ α₀ β₀ α_sig : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ)) (hα_sig : α_sig ∈ Ioo (0 : ℝ) 1)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (chiSquaredMeasure 2).quantile (1 - α_sig) <
        waldSimpleJointStat τ α₀ β₀ n (mdpdeJointOn τ K (fun i : Fin n ↦ X (i : ℕ) ω))})
      atTop (𝓝 α_sig) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_two
  have hW : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure 2) (chiSquaredMeasure 2) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_measureReal_gt_chiSquaredQuantile two_pos hα_sig.1 hα_sig.2
    (tendstoInDistribution_waldSimpleJointStat_chiSquared_two hα₀ hβ₀ hτ hmom hK hKdom hKint
      hX_meas hindep hX hW) hW

/-- Asymptotic level-`α_sig` rejection probability calibration for the simple-null scale Wald-type
test `waldSimpleAlphaStat`. -/
theorem tendsto_measureReal_waldSimpleAlphaStat_gt_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ α₀ β₀ α_sig : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ)) (hα_sig : α_sig ∈ Ioo (0 : ℝ) 1)
    {Kα : Set ℝ} (hK : IsCompact Kα) (hKpos : Kα ⊆ Ioi 0) (hKint : Kα ∈ 𝓝 α₀)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (chiSquaredMeasure 1).quantile (1 - α_sig) <
        waldSimpleAlphaStat τ α₀ β₀ n (mdpdeAlphaOn τ β₀ Kα (fun i : Fin n ↦ X (i : ℕ) ω))})
      atTop (𝓝 α_sig) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hW : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure 1) (chiSquaredMeasure 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_measureReal_gt_chiSquaredQuantile zero_lt_one hα_sig.1 hα_sig.2
    (tendstoInDistribution_waldSimpleAlphaStat_chiSquared_one hα₀ hβ₀ hτ hmom hK hKpos hKint
      hX_meas hindep hX hW) hW

/-- Asymptotic level-`α_sig` rejection probability calibration for the simple-null shape Wald-type
test `waldSimpleBetaStat`. -/
theorem tendsto_measureReal_waldSimpleBetaStat_gt_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ α₀ β₀ α_sig : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ)) (hα_sig : α_sig ∈ Ioo (0 : ℝ) 1)
    {Kβ : Set ℝ} (hK : IsCompact Kβ)
    (hKdom : ∀ β ∈ Kβ, 0 < β ∧ dpdMomentCondition β τ ∧ 0 < β₀ + τ * (β - 1))
    (hKint : Kβ ∈ 𝓝 β₀)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ β₀) P) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (chiSquaredMeasure 1).quantile (1 - α_sig) <
        waldSimpleBetaStat τ α₀ β₀ n (mdpdeBetaOn τ α₀ Kβ (fun i : Fin n ↦ X (i : ℕ) ω))})
      atTop (𝓝 α_sig) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hW : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure 1) (chiSquaredMeasure 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_measureReal_gt_chiSquaredQuantile zero_lt_one hα_sig.1 hα_sig.2
    (tendstoInDistribution_waldSimpleBetaStat_chiSquared_one hα₀ hβ₀ hτ hmom hK hKdom hKint
      hX_meas hindep hX hW) hW

/-! ### 4. Fraser Power Consistency Under Fixed Alternatives and Line 452 Refutation -/

private lemma tendsto_measureReal_gt_one_of_ae_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ}
    (hW_meas : ∀ n, AEMeasurable (W n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ W n ω) atTop atTop) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | c < W n ω}) atTop (𝓝 1) := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ max 0 (c + 1 - W n ω)
  have hY_meas : ∀ n, AEStronglyMeasurable (Y n) P := fun n ↦
    ((continuous_const.max (continuous_const.sub continuous_id)).measurable.comp_aemeasurable
      (hW_meas n)).aestronglyMeasurable
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 0) := by
    filter_upwards [hae] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (eventually_ge_atTop (c + 1))] with n hn
    dsimp only [Y]; exact (max_eq_left (by linarith)).symm
  have hY_inm := tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_of_tendsto_ae hY_meas hY_ae) 1 zero_lt_one
  have hle_lim : Tendsto (fun n : ℕ ↦ P.real {ω | W n ω ≤ c}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) hY_inm
    simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    exact (le_max_of_le_right (by linarith : 1 ≤ c + 1 - W n ω)).trans (le_abs_self _)
  have hcompl (n : ℕ) : P.real {ω | c < W n ω} = 1 - P.real {ω | W n ω ≤ c} := by
    let W' : Ω → ℝ := (hW_meas n).mk (W n)
    have hae_eq : W n =ᵐ[P] W' := (hW_meas n).ae_eq_mk
    have hmeas_le : MeasurableSet {ω | W' ω ≤ c} :=
      measurableSet_le (hW_meas n).measurable_mk measurable_const
    have hset_compl : {ω | c < W' ω} = {ω | W' ω ≤ c}ᶜ := by ext ω; simp [not_le]
    have h1 : P.real {ω | c < W n ω} = P.real {ω | c < W' ω} :=
      measureReal_congr (hae_eq.mono fun ω hω ↦ by simp [hω])
    have h2 : P.real {ω | W n ω ≤ c} = P.real {ω | W' ω ≤ c} :=
      measureReal_congr (hae_eq.mono fun ω hω ↦ by simp [hω])
    rw [h1, h2, hset_compl, probReal_compl_eq_one_sub hmeas_le]
  simpa only [hcompl, sub_zero] using tendsto_const_nhds.sub hle_lim

/-- Under a fixed alternative `(αStar, βStar) ≠ (α₀, β₀)`, any consistent compact-domain joint
MDPDE makes `waldSimpleJointStat τ α₀ β₀ n (θ_hat n ω) → +∞` almost surely. -/
theorem ae_tendsto_atTop_waldSimpleJointStat_of_isEmpiricalMaximizerOn {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {τ α₀ β₀ αStar βStar : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom₀ : dpdMomentCondition β₀ (2 * τ))
    (hαS : 0 < αStar) (hβS : 0 < βStar) (hne : (αStar, βStar) ≠ (α₀, β₀))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1))
    (hmemS : (!₂[αStar, βStar] : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure αStar βStar) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn K
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_hat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ waldSimpleJointStat τ α₀ β₀ n (θ_hat n ω)) atTop atTop := by
  have hS := posDef_sigmaMat hα₀ hβ₀ hτ hmom₀
  have hδ_ne : (!₂[αStar, βStar] : EuclideanSpace ℝ (Fin 2)) - !₂[α₀, β₀] ≠ 0 := by
    intro h0; have heq := sub_eq_zero.mp h0; apply hne; ext
    · exact congrFun (congrArg WithLp.ofLp heq) 0
    · exact congrFun (congrArg WithLp.ofLp heq) 1
  have hq_pos : 0 < mahalanobisForm (sigmaMat τ α₀ β₀) (!₂[αStar, βStar] - !₂[α₀, β₀]) :=
    mahalanobisForm_pos_of_ne_zero hS hδ_ne
  have hcont : Continuous (mahalanobisForm (sigmaMat τ α₀ β₀)) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]; fun_prop
  have hae := ae_tendsto_mdpdeJoint_of_isEmpiricalMaximizerOn hαS hβS hτ hK hKdom hmemS
    hindep hX hmax
  filter_upwards [hae] with ω hω
  have hlim_q : Tendsto
      (fun n : ℕ ↦ mahalanobisForm (sigmaMat τ α₀ β₀) (θ_hat n ω - !₂[α₀, β₀]))
      atTop (𝓝 (mahalanobisForm (sigmaMat τ α₀ β₀) (!₂[αStar, βStar] - !₂[α₀, β₀]))) :=
    (hcont.tendsto _).comp (hω.sub_const !₂[α₀, β₀])
  simpa only [waldSimpleJointStat_def] using
    tendsto_natCast_atTop_atTop.atTop_mul_pos hq_pos hlim_q

/-- Under a fixed alternative `(αStar, βStar) ≠ (α₀, β₀)`, the concrete joint MDPDE statistic
`waldSimpleJointStat τ α₀ β₀ n (mdpdeJointOn τ K X) → +∞` almost surely. -/
theorem ae_tendsto_atTop_waldSimpleJointStat_mdpdeJointOn {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {τ α₀ β₀ αStar βStar : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom₀ : dpdMomentCondition β₀ (2 * τ))
    (hαS : 0 < αStar) (hβS : 0 < βStar) (hne : (αStar, βStar) ≠ (α₀, β₀))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1))
    (hmemS : (!₂[αStar, βStar] : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure αStar βStar) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ waldSimpleJointStat τ α₀ β₀ n
        (mdpdeJointOn τ K (fun i : Fin n ↦ X (i : ℕ) ω))) atTop atTop := by
  refine ae_tendsto_atTop_waldSimpleJointStat_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom₀
    hαS hβS hne hK hKdom hmemS hindep hX ?_
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦ isEmpiricalMaximizerOn_mdpdeJointOn hτ ⟨_, hmemS⟩ hK
    (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩) (fun i ↦ hpos i)

/-- **Fraser power consistency (joint test, arbitrary threshold)**: under
`(αStar, βStar) ≠ (α₀, β₀)`, the probability that
`waldSimpleJointStat τ α₀ β₀ n (mdpdeJointOn τ K X)` exceeds any threshold `c` converges to `1`. -/
theorem tendsto_measureReal_waldSimpleJointStat_gt_of_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ α₀ β₀ αStar βStar : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom₀ : dpdMomentCondition β₀ (2 * τ))
    (hαS : 0 < αStar) (hβS : 0 < βStar) (hne : (αStar, βStar) ≠ (α₀, β₀))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1))
    (hmemS : (!₂[αStar, βStar] : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure αStar βStar) P) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | c < waldSimpleJointStat τ α₀ β₀ n
        (mdpdeJointOn τ K (fun i : Fin n ↦ X (i : ℕ) ω))}) atTop (𝓝 1) := by
  have hcont (n : ℕ) : Continuous (waldSimpleJointStat τ α₀ β₀ n) := by
    have hfn : (waldSimpleJointStat τ α₀ β₀ n) = fun v ↦
        (n : ℝ) * ⟪v - !₂[α₀, β₀], (sigmaMat τ α₀ β₀)⁻¹.toEuclideanLin (v - !₂[α₀, β₀])⟫ := rfl
    rw [hfn]; fun_prop
  have hmeas (n : ℕ) : AEMeasurable
      (fun ω ↦ waldSimpleJointStat τ α₀ β₀ n (mdpdeJointOn τ K (fun i : Fin n ↦ X (i : ℕ) ω))) P :=
    (hcont n).measurable.comp_aemeasurable
      (measurable_mdpdeJointOn hτ ⟨_, hmemS⟩ hK
        (fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩)
        (fun i ↦ hX_meas (i : ℕ))).aemeasurable
  exact tendsto_measureReal_gt_one_of_ae_tendsto_atTop hmeas
    (ae_tendsto_atTop_waldSimpleJointStat_mdpdeJointOn hα₀ hβ₀ hτ hmom₀ hαS hβS hne
      hK hKdom hmemS hindep hX) c

/-- **Fraser power consistency (joint test, level-`α_sig` rejection region)**: under
`(αStar, βStar) ≠ (α₀, β₀)`, the rejection probability at level `α_sig` converges to `1`. -/
theorem tendsto_measureReal_waldSimpleJointStat_gt_quantile_of_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ α₀ β₀ αStar βStar α_sig : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom₀ : dpdMomentCondition β₀ (2 * τ))
    (hαS : 0 < αStar) (hβS : 0 < βStar) (hne : (αStar, βStar) ≠ (α₀, β₀))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1))
    (hmemS : (!₂[αStar, βStar] : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure αStar βStar) P) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (chiSquaredMeasure 2).quantile (1 - α_sig) <
        waldSimpleJointStat τ α₀ β₀ n (mdpdeJointOn τ K (fun i : Fin n ↦ X (i : ℕ) ω))})
      atTop (𝓝 1) :=
  tendsto_measureReal_waldSimpleJointStat_gt_of_ne hα₀ hβ₀ hτ hmom₀ hαS hβS hne hK hKdom hmemS
    hX_meas hindep hX _

/-- Refutation of the literal Section 3.1 line 452 display
$\lim_{n \to \infty} W_n(\alpha_0, \beta_0) = 1$: under any fixed alternative
`(αStar, βStar) ≠ (α₀, β₀)` on a probability space, the Wald statistic does not converge to `1`
almost surely. -/
theorem not_ae_tendsto_nhds_one_waldSimpleJointStat_mdpdeJointOn {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {τ α₀ β₀ αStar βStar : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom₀ : dpdMomentCondition β₀ (2 * τ))
    (hαS : 0 < αStar) (hβS : 0 < βStar) (hne : (αStar, βStar) ≠ (α₀, β₀))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < βStar + τ * (θ 1 - 1))
    (hmemS : (!₂[αStar, βStar] : EuclideanSpace ℝ (Fin 2)) ∈ K)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure αStar βStar) P) :
    ¬ (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ waldSimpleJointStat τ α₀ β₀ n
        (mdpdeJointOn τ K (fun i : Fin n ↦ X (i : ℕ) ω))) atTop (𝓝 1)) := by
  intro hae1
  have haeTop := ae_tendsto_atTop_waldSimpleJointStat_mdpdeJointOn hα₀ hβ₀ hτ hmom₀ hαS hβS hne
    hK hKdom hmemS hindep hX
  obtain ⟨ω, htop, h1⟩ := (haeTop.and hae1).exists
  obtain ⟨n, hn1, hn2⟩ :=
    ((htop.eventually (eventually_gt_atTop (2 : ℝ))).and
      (h1.eventually (Iio_mem_nhds one_lt_two))).exists
  linarith

/-- **Fraser power consistency (univariate scale test)**: under `αStar ≠ α₀` with known shape `β₀`,
`waldSimpleAlphaStat τ α₀ β₀ n (mdpdeAlphaOn τ β₀ Kα X) → +∞` almost surely and exceeds any
threshold `c` with probability converging to `1`. -/
theorem tendsto_measureReal_waldSimpleAlphaStat_gt_of_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ α₀ β₀ αStar : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom₀ : dpdMomentCondition β₀ (2 * τ))
    (hαS : 0 < αStar) (hne : αStar ≠ α₀)
    {Kα : Set ℝ} (hK : IsCompact Kα) (hKpos : Kα ⊆ Ioi 0) (hmemS : αStar ∈ Kα)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure αStar β₀) P) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | c < waldSimpleAlphaStat τ α₀ β₀ n
        (mdpdeAlphaOn τ β₀ Kα (fun i : Fin n ↦ X (i : ℕ) ω))}) atTop (𝓝 1) := by
  have hmom1 := dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom₀
  have hJ11 := J11_pos hα₀ hβ₀ hτ hmom1
  have hK11 := K11_pos hα₀ hβ₀ hτ hmom₀
  have hc_pos : 0 < (αStar - α₀) ^ 2 * ((J11 τ α₀ β₀) ^ 2 / K11 τ α₀ β₀) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
  have hae_top : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ waldSimpleAlphaStat τ α₀ β₀ n
      (mdpdeAlphaOn τ β₀ Kα (fun i : Fin n ↦ X (i : ℕ) ω))) atTop atTop := by
    filter_upwards [ae_tendsto_mdpdeAlphaOn hαS hβ₀ hτ hmom1 hK hKpos hmemS hindep hX] with ω hω
    simpa only [waldSimpleAlphaStat_def, mul_assoc] using tendsto_natCast_atTop_atTop.atTop_mul_pos
      hc_pos (((hω.sub_const α₀).pow 2).mul_const _)
  have hcont (n : ℕ) : Continuous (waldSimpleAlphaStat τ α₀ β₀ n) := by
    have hfn : waldSimpleAlphaStat τ α₀ β₀ n =
        fun x ↦ (n : ℝ) * (x - α₀) ^ 2 * ((J11 τ α₀ β₀) ^ 2 / K11 τ α₀ β₀) := rfl
    rw [hfn]; fun_prop
  have hmeas (n : ℕ) : AEMeasurable
      (fun ω ↦ waldSimpleAlphaStat τ α₀ β₀ n
        (mdpdeAlphaOn τ β₀ Kα (fun i : Fin n ↦ X (i : ℕ) ω))) P :=
    (hcont n).measurable.comp_aemeasurable
      (measurable_mdpdeAlphaOn hβ₀ hτ hmom1 ⟨_, hmemS⟩ hK hKpos
        (fun i ↦ hX_meas (i : ℕ))).aemeasurable
  exact tendsto_measureReal_gt_one_of_ae_tendsto_atTop hmeas hae_top c

/-- **Fraser power consistency (univariate shape test)**: under `βStar ≠ β₀` with known scale `α₀`,
`waldSimpleBetaStat τ α₀ β₀ n (mdpdeBetaOn τ α₀ Kβ X) → +∞` almost surely and exceeds any
threshold `c` with probability converging to `1`. -/
theorem tendsto_measureReal_waldSimpleBetaStat_gt_of_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ α₀ β₀ βStar : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom₀ : dpdMomentCondition β₀ (2 * τ))
    (hβS : 0 < βStar) (hne : βStar ≠ β₀)
    {Kβ : Set ℝ} (hK : IsCompact Kβ)
    (hKdom : ∀ β ∈ Kβ, 0 < β ∧ dpdMomentCondition β τ ∧ 0 < βStar + τ * (β - 1))
    (hmemS : βStar ∈ Kβ)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (logLogisticMeasure α₀ βStar) P) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | c < waldSimpleBetaStat τ α₀ β₀ n
        (mdpdeBetaOn τ α₀ Kβ (fun i : Fin n ↦ X (i : ℕ) ω))}) atTop (𝓝 1) := by
  have hmom1 := dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom₀
  have hJ22 := J22_pos hα₀ hβ₀ hτ hmom1
  have hK22 := K22_pos hα₀ hβ₀ hτ hmom₀
  have hc_pos : 0 < (βStar - β₀) ^ 2 * ((J22 τ α₀ β₀) ^ 2 / K22 τ α₀ β₀) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
  have hae_top : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ waldSimpleBetaStat τ α₀ β₀ n
      (mdpdeBetaOn τ α₀ Kβ (fun i : Fin n ↦ X (i : ℕ) ω))) atTop atTop := by
    filter_upwards [ae_tendsto_mdpdeBetaOn hα₀ hβS hτ hK hKdom hmemS hindep hX] with ω hω
    simpa only [waldSimpleBetaStat_def, mul_assoc] using tendsto_natCast_atTop_atTop.atTop_mul_pos
      hc_pos (((hω.sub_const β₀).pow 2).mul_const _)
  have hcont (n : ℕ) : Continuous (waldSimpleBetaStat τ α₀ β₀ n) := by
    have hfn : waldSimpleBetaStat τ α₀ β₀ n =
        fun x ↦ (n : ℝ) * (x - β₀) ^ 2 * ((J22 τ α₀ β₀) ^ 2 / K22 τ α₀ β₀) := rfl
    rw [hfn]; fun_prop
  have hmeas (n : ℕ) : AEMeasurable
      (fun ω ↦ waldSimpleBetaStat τ α₀ β₀ n
        (mdpdeBetaOn τ α₀ Kβ (fun i : Fin n ↦ X (i : ℕ) ω))) P :=
    (hcont n).measurable.comp_aemeasurable
      (measurable_mdpdeBetaOn hα₀ hτ ⟨_, hmemS⟩ hK
        (fun β hβ ↦ ⟨(hKdom β hβ).1, (hKdom β hβ).2.1⟩) (fun i ↦ hX_meas (i : ℕ))).aemeasurable
  exact tendsto_measureReal_gt_one_of_ae_tendsto_atTop hmeas hae_top c

end Papers.arxiv_2503_14447

end
