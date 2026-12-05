module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Jaenada, Juan Manuel Millán, Leandro
   Pardo, "Robust Estimation in Step-Stress Experiments under Exponential Lifetime
   Distributions", arXiv:2506.04445 (v1), https://arxiv.org/abs/2506.04445v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Step-Stress Cumulative Exposure Model, Mixed Distribution, and KL Divergence

Formalizes Section 1 and the mixed distribution and Kullback–Leibler divergence parts of
Section 2 of Jaenada, Millán, and Pardo,
*Robust Estimation in Step-Stress Experiments under Exponential Lifetime Distributions*
(`arXiv:2506.04445v1`):

1. **Exponential cumulative-exposure (CE) step-stress model**: log-linear scale parameter link
   $\lambda_i = \exp(a_0 + a_1 x_i)$ (`ssaltScale`, Eq. (6) `\eqref{eq:funcrelation}`),
   cumulative-exposure time shift $h = \frac{\lambda_2}{\lambda_1}\tau_1 - \tau_1$ (`ceShift`,
   Eq. (3)), continuity of the piecewise exponential distribution at the stress-change time
   $\tau_1$, and the uncensored step-stress cumulative distribution function
   (`ssaltUncensoredCdf`, Eqs. (2), (4); global continuity `ssaltUncensoredCdf_continuous`) and
   density (`ssaltUncensoredPdf`, Eq. (5)).
2. **Type-I censored log-likelihood**: density-based log-likelihood (`ssaltLogLikelihoodDensity`,
   Eq. (7) `\eqref{eq:likelihood}`), expanded parametric log-likelihood (`ssaltLogLikelihood`,
   Eq. (9) `\eqref{eq:log_likelihood}`), and their algebraic equivalence.
3. **Type-I censored mixed distribution**: observable mixed cumulative distribution function
   (`ssaltMixedCdf`, Eq. (10) `\eqref{eq:funF}`), survival point mass at $\tau_2$
   (`ssaltSurvivalMass`), total mass conservation across $(0, \tau_1)$, $(\tau_1, \tau_2)$, and
   $\{\tau_2\}$, and the associated Borel probability measure on $\mathbb{R}$
   (`ssaltMixedMeasure`, `isProbabilityMeasure_ssaltMixedMeasure_of_le`,
   `isProbabilityMeasure_ssaltMixedMeasure`).
4. **Mixed Kullback–Leibler divergence**: mixed Kullback–Leibler divergence (`ssaltMixedKL`,
   Eq. (12) `\eqref{eq:kl_def}`), cross-entropy decomposition (Eq. (13)), and equivalence between
   empirical KL minimization and log-likelihood maximization
   (`ssaltEmpiricalKL`, `ssaltEmpiricalKL_eq_const_sub_ssaltLogLikelihood`, Eqs. (13)–(15) and
   Eq. (16) `\eqref{eq:kl_min}`).

## Main declarations

- `Papers.arxiv_2506_04445.ssaltScale`, `Papers.arxiv_2506_04445.ceShift`,
  `Papers.arxiv_2506_04445.expBranchCdf`, `Papers.arxiv_2506_04445.expBranchPdf`,
  `Papers.arxiv_2506_04445.ssaltUncensoredCdf`, `Papers.arxiv_2506_04445.ssaltUncensoredPdf`,
  `Papers.arxiv_2506_04445.ssaltUncensoredCdf_continuous`
- `Papers.arxiv_2506_04445.ssaltLogLikelihoodDensity`,
  `Papers.arxiv_2506_04445.ssaltLogLikelihood`,
  `Papers.arxiv_2506_04445.ssaltLogLikelihoodDensity_eq_ssaltLogLikelihood`
- `Papers.arxiv_2506_04445.ssaltMixedCdf`, `Papers.arxiv_2506_04445.ssaltSurvivalMass`,
  `Papers.arxiv_2506_04445.ssaltMixedMeasure`,
  `Papers.arxiv_2506_04445.isProbabilityMeasure_ssaltMixedMeasure_of_le`,
  `Papers.arxiv_2506_04445.isProbabilityMeasure_ssaltMixedMeasure`
- `Papers.arxiv_2506_04445.ssaltMixedKL`,
  `Papers.arxiv_2506_04445.ssaltMixedKL_eq_cross_add_const`,
  `Papers.arxiv_2506_04445.ssaltEmpiricalKL`,
  `Papers.arxiv_2506_04445.ssaltEmpiricalKL_eq_const_sub_ssaltLogLikelihood`

## Source correspondence

- Section 1: Eq. (1), Eqs. (2), (4)
  (`ssaltUncensoredCdf`), Eq. (3) (`ceShift`), Eq. (5) (`ssaltUncensoredPdf`), Eq. (6)
  (`\label{eq:funcrelation}`, `ssaltScale`), Eq. (7) (`\label{eq:likelihood}`,
  `ssaltLogLikelihoodDensity`), Eq. (9) (`\label{eq:log_likelihood}`, `ssaltLogLikelihood`).
- Section 2 (`\label{sec:MDPDE}`, mixed distribution and KL divergence): Eq. (10)
  (`\label{eq:funF}`, `ssaltMixedCdf`), Eq. (12) (`\label{eq:kl_def}`, `ssaltMixedKL`), Eq. (13)
  (`ssaltMixedKL_eq_cross_add_const`), Eqs. (13)–(15) (`ssaltEmpiricalKL`,
  `ssaltEmpiricalKL_eq_const_sub_ssaltLogLikelihood`), Eq. (16).
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_04445

/-! ### 1. Exponential Scale Link and Cumulative-Exposure Time Shift -/

/-- Log-linear scale parameter $\lambda(a_0, a_1, x) = \exp(a_0 + a_1 x)$ relating the exponential
mean lifetime scale parameter to the stress level $x$ under regression parameters $(a_0, a_1)$
(Equation (6), `\eqref{eq:funcrelation}`). -/
@[expose] noncomputable def ssaltScale (a₀ a₁ x : ℝ) : ℝ :=
  Real.exp (a₀ + a₁ * x)

/-- Definitional expansion of `ssaltScale`. -/
theorem ssaltScale_def (a₀ a₁ x : ℝ) :
    ssaltScale a₀ a₁ x = Real.exp (a₀ + a₁ * x) := rfl

@[simp]
theorem ssaltScale_pos (a₀ a₁ x : ℝ) : 0 < ssaltScale a₀ a₁ x :=
  Real.exp_pos (a₀ + a₁ * x)

@[simp]
theorem ssaltScale_ne_zero (a₀ a₁ x : ℝ) : ssaltScale a₀ a₁ x ≠ 0 :=
  (ssaltScale_pos a₀ a₁ x).ne'

@[simp]
theorem log_ssaltScale (a₀ a₁ x : ℝ) : Real.log (ssaltScale a₀ a₁ x) = a₀ + a₁ * x :=
  Real.log_exp (a₀ + a₁ * x)

/-- When the stress regression slope satisfies $a_1 < 0$, increasing the stress level strictly
decreases the exponential scale parameter (mean lifetime to failure). -/
theorem ssaltScale_lt_ssaltScale_of_lt {a₀ a₁ x₁ x₂ : ℝ} (ha₁ : a₁ < 0) (hx : x₁ < x₂) :
    ssaltScale a₀ a₁ x₂ < ssaltScale a₀ a₁ x₁ := by
  unfold ssaltScale; exact Real.exp_lt_exp.mpr (by nlinarith)

/-- Cumulative-exposure (CE) shifting time $h = \frac{\lambda_2}{\lambda_1}\tau_1 - \tau_1$
transferring accumulated wear at stress change time $\tau_1$ from scale $\lambda_1$ to scale
$\lambda_2$ (Equation (3)). -/
@[expose] noncomputable def ceShift (lam₁ lam₂ τ₁ : ℝ) : ℝ :=
  (lam₂ / lam₁) * τ₁ - τ₁

/-- Definitional expansion of `ceShift`. -/
theorem ceShift_def (lam₁ lam₂ τ₁ : ℝ) :
    ceShift lam₁ lam₂ τ₁ = (lam₂ / lam₁) * τ₁ - τ₁ := rfl

@[simp]
theorem add_ceShift (lam₁ lam₂ τ₁ : ℝ) :
    τ₁ + ceShift lam₁ lam₂ τ₁ = (lam₂ / lam₁) * τ₁ := by
  unfold ceShift; ring

@[simp]
theorem ceShift_self {lam₁ : ℝ} (hlam₁ : lam₁ ≠ 0) (τ₁ : ℝ) :
    ceShift lam₁ lam₁ τ₁ = 0 := by
  unfold ceShift; rw [div_self hlam₁, one_mul, sub_self]

/-- The shifted stress-change time $\tau_1 + h$ divided by $\lambda_2$ equals
$\tau_1 / \lambda_1$. -/
theorem add_ceShift_div_eq {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) (τ₁ : ℝ) :
    (τ₁ + ceShift lam₁ lam₂ τ₁) / lam₂ = τ₁ / lam₁ := by
  rw [add_ceShift]; field_simp [hlam₁, hlam₂]

/-- For any time $t$, $(t + h) / \lambda_2 = (t - \tau_1) / \lambda_2 + \tau_1 / \lambda_1$. -/
theorem time_add_ceShift_div_eq {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0)
    (τ₁ t : ℝ) :
    (t + ceShift lam₁ lam₂ τ₁) / lam₂ = (t - τ₁) / lam₂ + τ₁ / lam₁ := by
  unfold ceShift; field_simp [hlam₁, hlam₂]; ring

/-- Shifted scale ratio $(\tau_2 + h) / \lambda_2 = \tau_2 / \lambda_2 + \tau_1 / \lambda_1 -
\tau_1 / \lambda_2$. -/
theorem tau2_add_ceShift_div_eq {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0)
    (τ₁ τ₂ : ℝ) :
    (τ₂ + ceShift lam₁ lam₂ τ₁) / lam₂ = τ₂ / lam₂ + τ₁ / lam₁ - τ₁ / lam₂ := by
  unfold ceShift; field_simp [hlam₁, hlam₂]; ring

/-- If $\lambda_1, \lambda_2 > 0$, $0 < \tau_1$, and $\tau_1 \le \tau_2$, then $\tau_2 + h > 0$. -/
theorem tau2_add_ceShift_pos {lam₁ lam₂ τ₁ τ₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) :
    0 < τ₂ + ceShift lam₁ lam₂ τ₁ := by
  have hpos : 0 < (lam₂ / lam₁) * τ₁ := by positivity
  linarith [add_ceShift lam₁ lam₂ τ₁]

/-! ### 2. Uncensored Exponential Cumulative-Exposure Distribution -/

/-- Constant-stress exponential cumulative distribution function $1 - \exp(-t / \lambda)$. -/
@[expose] noncomputable def expBranchCdf (lam t : ℝ) : ℝ :=
  1 - Real.exp (-t / lam)

/-- Definitional expansion of `expBranchCdf`. -/
theorem expBranchCdf_def (lam t : ℝ) :
    expBranchCdf lam t = 1 - Real.exp (-t / lam) := rfl

/-- Constant-stress exponential probability density function
$\frac{1}{\lambda}\exp(-t / \lambda)$. -/
@[expose] noncomputable def expBranchPdf (lam t : ℝ) : ℝ :=
  (1 / lam) * Real.exp (-t / lam)

/-- Definitional expansion of `expBranchPdf`. -/
theorem expBranchPdf_def (lam t : ℝ) :
    expBranchPdf lam t = (1 / lam) * Real.exp (-t / lam) := rfl

theorem expBranchPdf_pos {lam : ℝ} (hlam : 0 < lam) (t : ℝ) : 0 < expBranchPdf lam t := by
  unfold expBranchPdf; positivity

/-- Continuity condition of the cumulative-exposure model at $\tau_1$:
$G_2(\tau_1 + h | \lambda_2) = G_1(\tau_1 | \lambda_1)$. -/
theorem expBranchCdf_add_ceShift {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0)
    (τ₁ : ℝ) :
    expBranchCdf lam₂ (τ₁ + ceShift lam₁ lam₂ τ₁) = expBranchCdf lam₁ τ₁ := by
  unfold expBranchCdf; rw [neg_div, neg_div, add_ceShift_div_eq hlam₁ hlam₂]

/-- The cumulative-exposure shift $h = \frac{\lambda_2}{\lambda_1}\tau_1 - \tau_1$ is the unique
shift $h \in \mathbb{R}$ satisfying $G_1(\tau_1 | \lambda_1) = G_2(\tau_1 + h | \lambda_2)$. -/
theorem expBranchCdf_eq_iff_eq_ceShift {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0)
    (τ₁ h : ℝ) :
    expBranchCdf lam₁ τ₁ = expBranchCdf lam₂ (τ₁ + h) ↔ h = ceShift lam₁ lam₂ τ₁ := by
  unfold expBranchCdf ceShift
  rw [sub_right_inj, Real.exp_eq_exp, neg_div, neg_div, neg_inj]
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]; field_simp [hlam₁, hlam₂]; ring⟩
  field_simp [hlam₁, hlam₂] at heq ⊢; linarith

/-- Uncensored cumulative distribution function $G_T(t | \lambda_1, \lambda_2)$ of the step-stress
cumulative-exposure lifetime model with stress-change time $\tau_1 > 0$ (Equations (2) and (4)). -/
@[expose] noncomputable def ssaltUncensoredCdf (lam₁ lam₂ τ₁ t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t < τ₁ then expBranchCdf lam₁ t
  else expBranchCdf lam₂ (t + ceShift lam₁ lam₂ τ₁)

/-- Definitional expansion of `ssaltUncensoredCdf`. -/
theorem ssaltUncensoredCdf_def (lam₁ lam₂ τ₁ t : ℝ) :
    ssaltUncensoredCdf lam₁ lam₂ τ₁ t =
      if t ≤ 0 then 0
      else if t < τ₁ then expBranchCdf lam₁ t
      else expBranchCdf lam₂ (t + ceShift lam₁ lam₂ τ₁) := rfl

/-- Uncensored probability density function $g_T(t | \lambda_1, \lambda_2)$ of the step-stress
cumulative-exposure lifetime model with stress-change time $\tau_1 > 0$ (Equation (5)). -/
@[expose] noncomputable def ssaltUncensoredPdf (lam₁ lam₂ τ₁ t : ℝ) : ℝ :=
  if t < 0 then 0
  else if t < τ₁ then expBranchPdf lam₁ t
  else expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁)

/-- Definitional expansion of `ssaltUncensoredPdf`. -/
theorem ssaltUncensoredPdf_def (lam₁ lam₂ τ₁ t : ℝ) :
    ssaltUncensoredPdf lam₁ lam₂ τ₁ t =
      if t < 0 then 0
      else if t < τ₁ then expBranchPdf lam₁ t
      else expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁) := rfl

@[simp]
theorem ssaltUncensoredCdf_of_nonpos {lam₁ lam₂ τ₁ t : ℝ} (ht : t ≤ 0) :
    ssaltUncensoredCdf lam₁ lam₂ τ₁ t = 0 := by
  simp [ssaltUncensoredCdf, ht]

theorem ssaltUncensoredCdf_of_mem_Ioo {lam₁ lam₂ τ₁ t : ℝ} (ht0 : 0 < t) (ht1 : t < τ₁) :
    ssaltUncensoredCdf lam₁ lam₂ τ₁ t = expBranchCdf lam₁ t := by
  simp [ssaltUncensoredCdf, not_le.mpr ht0, ht1]

theorem ssaltUncensoredCdf_of_ge {lam₁ lam₂ τ₁ t : ℝ} (hτ₁ : 0 < τ₁) (ht1 : τ₁ ≤ t) :
    ssaltUncensoredCdf lam₁ lam₂ τ₁ t = expBranchCdf lam₂ (t + ceShift lam₁ lam₂ τ₁) := by
  simp [ssaltUncensoredCdf, not_le.mpr (lt_of_lt_of_le hτ₁ ht1), not_lt.mpr ht1]

/-- Derivative of the shifted exponential distribution function $t \mapsto G_2(t + c | \lambda)$. -/
theorem hasDerivAt_expBranchCdf_add_const {lam : ℝ} (hlam : lam ≠ 0) (c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ expBranchCdf lam (x + c)) (expBranchPdf lam (t + c)) t := by
  unfold expBranchCdf expBranchPdf
  refine ((hasDerivAt_const t (1 : ℝ)).sub
    ((((hasDerivAt_id t).add_const c).neg.div_const lam).exp)).congr_deriv ?_
  simp only [Pi.neg_apply, id_eq]
  field_simp [hlam]
  ring

/-- On $(0, \tau_1)$, the derivative of `expBranchCdf lam₁` is `expBranchPdf lam₁`. -/
theorem hasDerivAt_expBranchCdf {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    HasDerivAt (expBranchCdf lam) (expBranchPdf lam t) t := by
  simpa using hasDerivAt_expBranchCdf_add_const hlam 0 t

/-- For any $c \ne 0$, the antiderivative of $t \mapsto \exp(-c t)$ is
$t \mapsto -\frac{1}{c}\exp(-c t)$. -/
theorem hasDerivAt_neg_inv_mul_exp_neg_mul {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(1 / c) * Real.exp (-c * x)) (Real.exp (-c * t)) t := by
  refine (((hasDerivAt_id' t).const_mul (-c)).exp.const_mul (-(1 / c))).congr_deriv ?_
  field_simp [hc]

/-- Fundamental interval integral $\int_a^b \exp(-c t)\,dt = \frac{1}{c}(\exp(-c a) - \exp(-c b))$
for $c \ne 0$. -/
theorem intervalIntegral_exp_neg_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.exp (-c * t)) = (1 / c) * (Real.exp (-c * a) - Real.exp (-c * b)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_neg_inv_mul_exp_neg_mul hc x)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-c * t)).intervalIntegrable a b)]
  ring

/-- Exact integral of the first-stage exponential density on $[0, \tau_1]$. -/
theorem intervalIntegral_expBranchPdf_zero_tau1 {lam₁ : ℝ} (hlam₁ : lam₁ ≠ 0) (τ₁ : ℝ) :
    (∫ t in (0 : ℝ)..τ₁, expBranchPdf lam₁ t) = expBranchCdf lam₁ τ₁ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_expBranchCdf hlam₁ x)
    ((by unfold expBranchPdf; fun_prop : Continuous (expBranchPdf lam₁)).intervalIntegrable 0 τ₁)]
  simp [expBranchCdf]

/-- Exact integral of the shifted second-stage exponential density on $[\tau_1, \tau_2]$. -/
theorem intervalIntegral_expBranchPdf_tau1_tau2 {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0)
    (hlam₂ : lam₂ ≠ 0) (τ₁ τ₂ : ℝ) :
    (∫ t in τ₁..τ₂, expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁)) =
      expBranchCdf lam₂ (τ₂ + ceShift lam₁ lam₂ τ₁) - expBranchCdf lam₁ τ₁ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_expBranchCdf_add_const hlam₂ _ x)
      ((by unfold expBranchPdf; fun_prop :
        Continuous fun t ↦ expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁)).intervalIntegrable τ₁ τ₂),
    expBranchCdf_add_ceShift hlam₁ hlam₂ τ₁]

/-- The uncensored step-stress cumulative-exposure distribution function
`ssaltUncensoredCdf lam₁ lam₂ τ₁` is continuous on $\mathbb{R}$ whenever $\lambda_1 \ne 0$,
$\lambda_2 \ne 0$, and $\tau_1 > 0$. -/
theorem ssaltUncensoredCdf_continuous {lam₁ lam₂ τ₁ : ℝ}
    (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) (hτ₁ : 0 < τ₁) :
    Continuous (ssaltUncensoredCdf lam₁ lam₂ τ₁) := by
  have h1 : ContinuousOn (ssaltUncensoredCdf lam₁ lam₂ τ₁) (Set.Iic 0) :=
    continuousOn_const.congr fun t ht ↦ ssaltUncensoredCdf_of_nonpos ht
  have h2 : ContinuousOn (ssaltUncensoredCdf lam₁ lam₂ τ₁) (Set.Icc 0 τ₁) := by
    have hcont : Continuous (expBranchCdf lam₁) := by unfold expBranchCdf; fun_prop
    refine hcont.continuousOn.congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [expBranchCdf]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [ssaltUncensoredCdf_of_ge hτ₁ le_rfl, expBranchCdf_add_ceShift hlam₁ hlam₂]
      · exact ssaltUncensoredCdf_of_mem_Ioo ht0 ht1
  have h3 : ContinuousOn (ssaltUncensoredCdf lam₁ lam₂ τ₁) (Set.Ici τ₁) := by
    have hcont : Continuous (fun t ↦ expBranchCdf lam₂ (t + ceShift lam₁ lam₂ τ₁)) := by
      unfold expBranchCdf; fun_prop
    exact hcont.continuousOn.congr fun t ht ↦ ssaltUncensoredCdf_of_ge hτ₁ ht
  have huniv : Set.Iic (0 : ℝ) ∪ Set.Icc 0 τ₁ ∪ Set.Ici τ₁ = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    rcases le_or_gt t 0 with ht0 | ht0
    · exact Or.inl (Or.inl ht0)
    · rcases le_or_gt t τ₁ with ht1 | ht1
      · exact Or.inl (Or.inr ⟨ht0.le, ht1⟩)
      · exact Or.inr ht1.le
  rw [← continuousOn_univ, ← huniv]
  exact (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici

/-! ### 3. Observed SSALT Log-Likelihood and Maximum Likelihood Equivalence -/

/-- Density-based log-likelihood of the step-stress cumulative-exposure model under Type-I
censoring at $\tau_2$, corresponding to Equation (7) (`\eqref{eq:likelihood}`):
$$\ell(a_0, a_1) = \log(N!) - \log((N - n_1 - n_2)!) + \sum_{i=1}^{n_1} \log g_1(t_{1,i}|\lambda_1)
+ \sum_{j=1}^{n_2} \log g_2(t_{2,j} + h|\lambda_2)
+ (N - n_1 - n_2)\log(1 - G_2(\tau_2 + h|\lambda_2)).$$ -/
@[expose] noncomputable def ssaltLogLikelihoodDensity (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  Real.log (Nat.factorial N : ℝ) - Real.log (Nat.factorial (N - n₁ - n₂) : ℝ)
    + ∑ i : Fin n₁, Real.log (expBranchPdf lam₁ (t₁ i))
    + ∑ j : Fin n₂, Real.log (expBranchPdf lam₂ (t₂ j + h))
    + ((N : ℝ) - (n₁ : ℝ) - (n₂ : ℝ)) * Real.log (1 - expBranchCdf lam₂ (τ₂ + h))

/-- Definitional expansion of `ssaltLogLikelihoodDensity`. -/
theorem ssaltLogLikelihoodDensity_def (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) :
    ssaltLogLikelihoodDensity a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ =
      Real.log (Nat.factorial N : ℝ) - Real.log (Nat.factorial (N - n₁ - n₂) : ℝ)
        + ∑ i : Fin n₁, Real.log (expBranchPdf (ssaltScale a₀ a₁ x₁) (t₁ i))
        + ∑ j : Fin n₂, Real.log (expBranchPdf (ssaltScale a₀ a₁ x₂)
            (t₂ j + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁))
        + ((N : ℝ) - (n₁ : ℝ) - (n₂ : ℝ)) * Real.log (1 - expBranchCdf (ssaltScale a₀ a₁ x₂)
            (τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁)) := rfl

/-- Explicit expanded observed log-likelihood of the step-stress model under exponential lifetimes,
corresponding to Equation (9) (`\eqref{eq:log_likelihood}`):
$$\ell(a_0, a_1) = \log(N!) - \log((N - n_1 - n_2)!) - n_1 \log \lambda_1 - n_2 \log \lambda_2
- \sum_{i=1}^{n_1} \frac{t_{1,i}}{\lambda_1} - \sum_{j=1}^{n_2} \frac{t_{2,j} + h}{\lambda_2}
- (N - n_1 - n_2)\frac{\tau_2 + h}{\lambda_2}.$$ -/
@[expose] noncomputable def ssaltLogLikelihood (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  Real.log (Nat.factorial N : ℝ) - Real.log (Nat.factorial (N - n₁ - n₂) : ℝ)
    - (n₁ : ℝ) * Real.log lam₁ - (n₂ : ℝ) * Real.log lam₂
    - ∑ i : Fin n₁, t₁ i / lam₁
    - ∑ j : Fin n₂, (t₂ j + h) / lam₂
    - ((N : ℝ) - (n₁ : ℝ) - (n₂ : ℝ)) * ((τ₂ + h) / lam₂)

/-- Definitional expansion of `ssaltLogLikelihood`. -/
theorem ssaltLogLikelihood_def (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) :
    ssaltLogLikelihood a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ =
      Real.log (Nat.factorial N : ℝ) - Real.log (Nat.factorial (N - n₁ - n₂) : ℝ)
        - (n₁ : ℝ) * Real.log (ssaltScale a₀ a₁ x₁) - (n₂ : ℝ) * Real.log (ssaltScale a₀ a₁ x₂)
        - ∑ i : Fin n₁, t₁ i / ssaltScale a₀ a₁ x₁
        - ∑ j : Fin n₂,
            (t₂ j + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) / ssaltScale a₀ a₁ x₂
        - ((N : ℝ) - (n₁ : ℝ) - (n₂ : ℝ)) *
            ((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
              ssaltScale a₀ a₁ x₂) := rfl

/-- Logarithm of the constant-stress exponential density:
$\log g(u | \lambda) = -\log \lambda - u / \lambda$ for $\lambda > 0$. -/
theorem log_expBranchPdf {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    Real.log (expBranchPdf lam u) = -Real.log lam - u / lam := by
  unfold expBranchPdf
  rw [Real.log_mul (one_div_ne_zero hlam.ne') (Real.exp_ne_zero _),
    one_div, Real.log_inv, Real.log_exp]
  ring

/-- The density-based log-likelihood (Equation (7), `\eqref{eq:likelihood}`) equals the explicit
parametric log-likelihood (Equation (9), `\eqref{eq:log_likelihood}`). -/
theorem ssaltLogLikelihoodDensity_eq_ssaltLogLikelihood (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) :
    ssaltLogLikelihoodDensity a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ =
      ssaltLogLikelihood a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ := by
  unfold ssaltLogLikelihoodDensity ssaltLogLikelihood; dsimp only
  have hlam₁ := ssaltScale_pos a₀ a₁ x₁
  have hlam₂ := ssaltScale_pos a₀ a₁ x₂
  have hsurv : Real.log (1 - expBranchCdf (ssaltScale a₀ a₁ x₂)
      (τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁)) =
      -((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) / ssaltScale a₀ a₁ x₂) := by
    unfold expBranchCdf; rw [sub_sub_cancel, Real.log_exp, neg_div]
  rw [hsurv]
  simp_rw [log_expBranchPdf hlam₁, log_expBranchPdf hlam₂, sub_eq_add_neg,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_neg_distrib]
  ring

/-! ### 4. Type-I Censored Observable Mixed Distribution -/

/-- Observable mixed cumulative distribution function $F_T(t | \lambda_1, \lambda_2)$ under Type-I
censoring at $\tau_2$ (Equation (10), `\eqref{eq:funF}`): continuous exponential
cumulative-exposure law on $[0, \tau_2)$ with a jump of size
$1 - F_2(\tau_2 + h | \boldsymbol{\lambda})$ to $1$ at $t = \tau_2$. -/
@[expose] noncomputable def ssaltMixedCdf (lam₁ lam₂ τ₁ τ₂ t : ℝ) : ℝ :=
  if t < 0 then 0
  else if t < τ₁ then expBranchCdf lam₁ t
  else if t < τ₂ then expBranchCdf lam₂ (t + ceShift lam₁ lam₂ τ₁)
  else 1

/-- Definitional expansion of `ssaltMixedCdf`. -/
theorem ssaltMixedCdf_def (lam₁ lam₂ τ₁ τ₂ t : ℝ) :
    ssaltMixedCdf lam₁ lam₂ τ₁ τ₂ t =
      if t < 0 then 0
      else if t < τ₁ then expBranchCdf lam₁ t
      else if t < τ₂ then expBranchCdf lam₂ (t + ceShift lam₁ lam₂ τ₁)
      else 1 := rfl

@[simp]
theorem ssaltMixedCdf_of_lt_zero {lam₁ lam₂ τ₁ τ₂ t : ℝ} (ht : t < 0) :
    ssaltMixedCdf lam₁ lam₂ τ₁ τ₂ t = 0 := by
  simp [ssaltMixedCdf, ht]

theorem ssaltMixedCdf_of_mem_Ico_zero {lam₁ lam₂ τ₁ τ₂ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < τ₁) :
    ssaltMixedCdf lam₁ lam₂ τ₁ τ₂ t = expBranchCdf lam₁ t := by
  simp [ssaltMixedCdf, not_lt.mpr ht0, ht1]

theorem ssaltMixedCdf_of_mem_Ico_tau1 {lam₁ lam₂ τ₁ τ₂ t : ℝ} (hτ₁ : 0 ≤ τ₁) (ht1 : τ₁ ≤ t)
    (ht2 : t < τ₂) :
    ssaltMixedCdf lam₁ lam₂ τ₁ τ₂ t = expBranchCdf lam₂ (t + ceShift lam₁ lam₂ τ₁) := by
  simp [ssaltMixedCdf, not_lt.mpr (le_trans hτ₁ ht1), not_lt.mpr ht1, ht2]

@[simp]
theorem ssaltMixedCdf_of_ge_tau2 {lam₁ lam₂ τ₁ τ₂ t : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : τ₁ ≤ τ₂)
    (ht2 : τ₂ ≤ t) :
    ssaltMixedCdf lam₁ lam₂ τ₁ τ₂ t = 1 := by
  simp [ssaltMixedCdf, not_lt.mpr (le_trans hτ₁ (le_trans hτ₂ ht2)),
    not_lt.mpr (le_trans hτ₂ ht2), not_lt.mpr ht2]

/-- Discrete survival probability mass $1 - F_2(\tau_2 + h | \boldsymbol{\lambda}) =
\exp\left(-\frac{\tau_2 + h}{\lambda_2}\right)$ placed at the censoring endpoint $\tau_2$. -/
@[expose] noncomputable def ssaltSurvivalMass (lam₁ lam₂ τ₁ τ₂ : ℝ) : ℝ :=
  1 - expBranchCdf lam₂ (τ₂ + ceShift lam₁ lam₂ τ₁)

/-- Definitional expansion of `ssaltSurvivalMass`. -/
theorem ssaltSurvivalMass_def (lam₁ lam₂ τ₁ τ₂ : ℝ) :
    ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂ = 1 - expBranchCdf lam₂ (τ₂ + ceShift lam₁ lam₂ τ₁) := rfl

@[simp]
theorem ssaltSurvivalMass_eq_exp (lam₁ lam₂ τ₁ τ₂ : ℝ) :
    ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂ = Real.exp (-(τ₂ + ceShift lam₁ lam₂ τ₁) / lam₂) := by
  unfold ssaltSurvivalMass expBranchCdf; ring

theorem ssaltSurvivalMass_pos (lam₁ lam₂ τ₁ τ₂ : ℝ) : 0 < ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂ := by
  rw [ssaltSurvivalMass_eq_exp]; exact Real.exp_pos _

/-- Total mass conservation for the observable mixed distribution: the integrals of the continuous
component densities on $(0, \tau_1)$ and $(\tau_1, \tau_2)$ plus the discrete survival atom at
$\tau_2$ sum to $1$. -/
theorem ssaltMixed_total_mass {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) (τ₁ τ₂ : ℝ) :
    (∫ t in (0 : ℝ)..τ₁, expBranchPdf lam₁ t) +
      (∫ t in τ₁..τ₂, expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁)) +
      ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂ = 1 := by
  rw [intervalIntegral_expBranchPdf_zero_tau1 hlam₁ τ₁,
    intervalIntegral_expBranchPdf_tau1_tau2 hlam₁ hlam₂ τ₁ τ₂, ssaltSurvivalMass_def]
  ring

/-- Canonical mixed Borel measure on $\mathbb{R}$ representing the Type-I censored step-stress
lifetime distribution: Lebesgue density $f_1(t|\lambda_1)$ on $(0, \tau_1]$, Lebesgue density
$f_2(t+h|\boldsymbol{\lambda})$ on $(\tau_1, \tau_2]$, and a Dirac point mass of weight
$1 - F_2(\tau_2+h|\boldsymbol{\lambda})$ at $\tau_2$. -/
@[expose] noncomputable def ssaltMixedMeasure (lam₁ lam₂ τ₁ τ₂ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc 0 τ₁)).withDensity (fun t ↦ ENNReal.ofReal (expBranchPdf lam₁ t)) +
    (volume.restrict (Set.Ioc τ₁ τ₂)).withDensity
      (fun t ↦ ENNReal.ofReal (expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁))) +
    ENNReal.ofReal (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) • Measure.dirac τ₂

/-- Definitional expansion of `ssaltMixedMeasure`. -/
theorem ssaltMixedMeasure_def (lam₁ lam₂ τ₁ τ₂ : ℝ) :
    ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂ =
      (volume.restrict (Set.Ioc 0 τ₁)).withDensity (fun t ↦ ENNReal.ofReal (expBranchPdf lam₁ t)) +
        (volume.restrict (Set.Ioc τ₁ τ₂)).withDensity
          (fun t ↦ ENNReal.ofReal (expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁))) +
        ENNReal.ofReal (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) • Measure.dirac τ₂ := rfl

/-- For $\lambda_1, \lambda_2 > 0$ and $0 < \tau_1 \le \tau_2$, `ssaltMixedMeasure` is a probability
measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_ssaltMixedMeasure_of_le {lam₁ lam₂ τ₁ τ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ ≤ τ₂) :
    IsProbabilityMeasure (ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂) := by
  refine ⟨?_⟩
  rw [ssaltMixedMeasure_def, add_apply, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint1 : IntegrableOn (expBranchPdf lam₁) (Set.Ioc 0 τ₁) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hτ₁.le]
    exact (by unfold expBranchPdf; fun_prop : Continuous (expBranchPdf lam₁)).intervalIntegrable
      0 τ₁
  have hint2 : IntegrableOn (fun t ↦ expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁))
      (Set.Ioc τ₁ τ₂) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hτ₂]
    exact (by unfold expBranchPdf; fun_prop :
      Continuous fun t ↦ expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁)).intervalIntegrable τ₁ τ₂
  rw [← ofReal_integral_eq_lintegral_ofReal hint1
        (ae_of_all _ fun t ↦ (expBranchPdf_pos hlam₁ t).le),
    ← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun t ↦ (expBranchPdf_pos hlam₂ _).le),
    ← intervalIntegral.integral_of_le hτ₁.le, ← intervalIntegral.integral_of_le hτ₂]
  have h1_nn : 0 ≤ ∫ t in (0 : ℝ)..τ₁, expBranchPdf lam₁ t :=
    intervalIntegral.integral_nonneg hτ₁.le fun t _ ↦ (expBranchPdf_pos hlam₁ t).le
  have h2_nn : 0 ≤ ∫ t in τ₁..τ₂, expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁) :=
    intervalIntegral.integral_nonneg hτ₂ fun t _ ↦ (expBranchPdf_pos hlam₂ _).le
  rw [← ENNReal.ofReal_add h1_nn h2_nn,
    ← ENNReal.ofReal_add (add_nonneg h1_nn h2_nn) (ssaltSurvivalMass_pos lam₁ lam₂ τ₁ τ₂).le,
    ssaltMixed_total_mass hlam₁.ne' hlam₂.ne' τ₁ τ₂, ENNReal.ofReal_one]

/-- For $\lambda_1, \lambda_2 > 0$ and $0 < \tau_1 < \tau_2$, `ssaltMixedMeasure` is a probability
measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_ssaltMixedMeasure {lam₁ lam₂ τ₁ τ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) :
    IsProbabilityMeasure (ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂) :=
  isProbabilityMeasure_ssaltMixedMeasure_of_le hlam₁ hlam₂ hτ₁ hτ₂.le

/-! ### 5. Mixed Kullback–Leibler Divergence and Minimum KL Equivalence -/

/-- Kullback–Leibler divergence $d_{\mathrm{KL}}(G_T, F_T(\cdot|\boldsymbol{\lambda}))$ between a
true mixed lifetime distribution with continuous densities $(g_1, g_2)$ on $(0, \tau_1)$ and
$(\tau_1, \tau_2)$ and survival probability $p_{\mathrm{surv}} = 1 - G_2(\tau_2)$ at $\tau_2$, and
the parametric exponential step-stress mixed distribution $F_T(\cdot|\boldsymbol{\lambda})$
(Equation (12), `\eqref{eq:kl_def}`). -/
@[expose] noncomputable def ssaltMixedKL (g₁ g₂ : ℝ → ℝ) (pSurv lam₁ lam₂ τ₁ τ₂ : ℝ) : ℝ :=
  let h := ceShift lam₁ lam₂ τ₁
  (∫ t in (0 : ℝ)..τ₁, g₁ t * Real.log (g₁ t / expBranchPdf lam₁ t)) +
    (∫ t in τ₁..τ₂, g₂ t * Real.log (g₂ t / expBranchPdf lam₂ (t + h))) +
    pSurv * Real.log (pSurv / ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂)

/-- Definitional expansion of `ssaltMixedKL`. -/
theorem ssaltMixedKL_def (g₁ g₂ : ℝ → ℝ) (pSurv lam₁ lam₂ τ₁ τ₂ : ℝ) :
    ssaltMixedKL g₁ g₂ pSurv lam₁ lam₂ τ₁ τ₂ =
      (∫ t in (0 : ℝ)..τ₁, g₁ t * Real.log (g₁ t / expBranchPdf lam₁ t)) +
        (∫ t in τ₁..τ₂, g₂ t * Real.log (g₂ t / expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁))) +
        pSurv * Real.log (pSurv / ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) := rfl

/-- Parameter-independent entropy constant $K(G_T)$ in the mixed Kullback–Leibler decomposition
(Equation (13)). -/
@[expose] noncomputable def ssaltMixedKLConst (g₁ g₂ : ℝ → ℝ) (pSurv τ₁ τ₂ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..τ₁, g₁ t * Real.log (g₁ t)) +
    (∫ t in τ₁..τ₂, g₂ t * Real.log (g₂ t)) +
    pSurv * Real.log pSurv

/-- Definitional expansion of `ssaltMixedKLConst`. -/
theorem ssaltMixedKLConst_def (g₁ g₂ : ℝ → ℝ) (pSurv τ₁ τ₂ : ℝ) :
    ssaltMixedKLConst g₁ g₂ pSurv τ₁ τ₂ =
      (∫ t in (0 : ℝ)..τ₁, g₁ t * Real.log (g₁ t)) +
        (∫ t in τ₁..τ₂, g₂ t * Real.log (g₂ t)) +
        pSurv * Real.log pSurv := rfl

/-- Cross-entropy decomposition of `ssaltMixedKL` (Equation (13)):
$$d_{\mathrm{KL}}(G_T, F_T(\cdot|\boldsymbol{\lambda})) =
-\int_0^{\tau_1} g_1(t)\log f_1(t|\lambda_1)\,dt
-\int_{\tau_1}^{\tau_2} g_2(t)\log f_2(t+h|\boldsymbol{\lambda})\,dt
-(1 - G_2(\tau_2))\log(1 - F_2(\tau_2+h|\boldsymbol{\lambda})) + K.$$ -/
theorem ssaltMixedKL_eq_cross_add_const {g₁ g₂ : ℝ → ℝ} {pSurv lam₁ lam₂ τ₁ τ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hg₁_pos : ∀ t ∈ Set.uIcc (0 : ℝ) τ₁, 0 < g₁ t)
    (hg₂_pos : ∀ t ∈ Set.uIcc τ₁ τ₂, 0 < g₂ t) (hpSurv : 0 < pSurv)
    (hint₁ : IntervalIntegrable (fun t ↦ g₁ t * Real.log (g₁ t)) volume 0 τ₁)
    (hint₁' : IntervalIntegrable (fun t ↦ g₁ t * Real.log (expBranchPdf lam₁ t)) volume 0 τ₁)
    (hint₂ : IntervalIntegrable (fun t ↦ g₂ t * Real.log (g₂ t)) volume τ₁ τ₂)
    (hint₂' : IntervalIntegrable
      (fun t ↦ g₂ t * Real.log (expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁))) volume τ₁ τ₂) :
    ssaltMixedKL g₁ g₂ pSurv lam₁ lam₂ τ₁ τ₂ =
      -(∫ t in (0 : ℝ)..τ₁, g₁ t * Real.log (expBranchPdf lam₁ t)) -
        (∫ t in τ₁..τ₂, g₂ t * Real.log (expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁))) -
        pSurv * Real.log (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) +
        ssaltMixedKLConst g₁ g₂ pSurv τ₁ τ₂ := by
  unfold ssaltMixedKL ssaltMixedKLConst; dsimp only
  have h1 : (∫ t in (0 : ℝ)..τ₁, g₁ t * Real.log (g₁ t / expBranchPdf lam₁ t)) =
      (∫ t in (0 : ℝ)..τ₁, g₁ t * Real.log (g₁ t)) -
        (∫ t in (0 : ℝ)..τ₁, g₁ t * Real.log (expBranchPdf lam₁ t)) := by
    rw [← intervalIntegral.integral_sub hint₁ hint₁']
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [Real.log_div (hg₁_pos t ht).ne' (expBranchPdf_pos hlam₁ t).ne', mul_sub]
  have h2 : (∫ t in τ₁..τ₂, g₂ t * Real.log (g₂ t / expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁))) =
      (∫ t in τ₁..τ₂, g₂ t * Real.log (g₂ t)) -
        (∫ t in τ₁..τ₂, g₂ t * Real.log (expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁))) := by
    rw [← intervalIntegral.integral_sub hint₂ hint₂']
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [Real.log_div (hg₂_pos t ht).ne' (expBranchPdf_pos hlam₂ _).ne', mul_sub]
  rw [h1, h2, Real.log_div hpSurv.ne' (ssaltSurvivalMass_pos lam₁ lam₂ τ₁ τ₂).ne', mul_sub]
  ring

theorem ssaltMixedKL_self {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (τ₁ τ₂ : ℝ) :
    ssaltMixedKL (expBranchPdf lam₁) (fun t ↦ expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁))
      (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) lam₁ lam₂ τ₁ τ₂ = 0 := by
  unfold ssaltMixedKL
  have h1 (t : ℝ) : expBranchPdf lam₁ t * Real.log (expBranchPdf lam₁ t / expBranchPdf lam₁ t) =
      0 := by
    rw [div_self (expBranchPdf_pos hlam₁ t).ne', Real.log_one, mul_zero]
  have h2 (t : ℝ) : expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁) *
      Real.log (expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁) /
        expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁)) = 0 := by
    rw [div_self (expBranchPdf_pos hlam₂ _).ne', Real.log_one, mul_zero]
  have h3 : ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂ *
      Real.log (ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂ / ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂) = 0 := by
    rw [div_self (ssaltSurvivalMass_pos lam₁ lam₂ τ₁ τ₂).ne', Real.log_one, mul_zero]
  simp_rw [h1, h2, h3, intervalIntegral.integral_zero, add_zero]

/-- Empirical Kullback–Leibler criterion $\hat{d}_{\mathrm{KL}}$ obtained by substituting the
empirical failure times $(t_1, t_2)$ into the cross-entropy decomposition (Equations (13)–(15)). -/
@[expose] noncomputable def ssaltEmpiricalKL (K a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  K - (1 / (N : ℝ)) * (Real.log (Nat.factorial N : ℝ) - Real.log (Nat.factorial (N - n₁ - n₂) : ℝ))
    + ((n₁ : ℝ) / (N : ℝ)) * Real.log lam₁
    + (1 / (N : ℝ)) * (1 / lam₁) * ∑ i : Fin n₁, t₁ i
    + ((n₂ : ℝ) / (N : ℝ)) * Real.log lam₂
    + (1 / (N : ℝ)) * (1 / lam₂) * ∑ j : Fin n₂, (t₂ j + h)
    + (((N : ℝ) - (n₁ : ℝ) - (n₂ : ℝ)) / (N : ℝ)) * ((1 / lam₂) * (τ₂ + h))

/-- Definitional expansion of `ssaltEmpiricalKL`. -/
theorem ssaltEmpiricalKL_def (K a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) :
    ssaltEmpiricalKL K a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ =
      K - (1 / (N : ℝ)) *
          (Real.log (Nat.factorial N : ℝ) - Real.log (Nat.factorial (N - n₁ - n₂) : ℝ))
        + ((n₁ : ℝ) / (N : ℝ)) * Real.log (ssaltScale a₀ a₁ x₁)
        + (1 / (N : ℝ)) * (1 / ssaltScale a₀ a₁ x₁) * ∑ i : Fin n₁, t₁ i
        + ((n₂ : ℝ) / (N : ℝ)) * Real.log (ssaltScale a₀ a₁ x₂)
        + (1 / (N : ℝ)) * (1 / ssaltScale a₀ a₁ x₂) *
            ∑ j : Fin n₂, (t₂ j + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁)
        + (((N : ℝ) - (n₁ : ℝ) - (n₂ : ℝ)) / (N : ℝ)) *
            ((1 / ssaltScale a₀ a₁ x₂) *
              (τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁)) := rfl

/-- Equation (15) (yielding `\eqref{eq:kl_min}`, Equation (16)): the empirical Kullback–Leibler
divergence satisfies $\hat{d}_{\mathrm{KL}} = K - \frac{1}{N} \ell(a_0, a_1)$, so minimizing
$\hat{d}_{\mathrm{KL}}$ is equivalent to maximizing the log-likelihood $\ell(a_0, a_1)$. -/
theorem ssaltEmpiricalKL_eq_const_sub_ssaltLogLikelihood (K a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (N n₁ n₂ : ℕ)
    (t₁ : Fin n₁ → ℝ) (t₂ : Fin n₂ → ℝ) (hN : N ≠ 0) :
    ssaltEmpiricalKL K a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ =
      K - (1 / (N : ℝ)) * ssaltLogLikelihood a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  unfold ssaltEmpiricalKL ssaltLogLikelihood
  dsimp only
  simp_rw [← Finset.sum_div]
  field_simp [hN']
  ring

end Papers.arxiv_2506_04445

end
