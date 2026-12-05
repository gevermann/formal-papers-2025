module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Extending the
   Accelerated Failure Conditionals Model to Location-Scale Families", arXiv:2511.17463 (v1),
   https://arxiv.org/abs/2511.17463. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import PaperLib.Statistics.Survival.Defs
public import PaperLib.Statistics.Survival.HazardAging
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2511_17463.GeneralModel
public import Papers.arxiv_2511_17463.GeneralTheorems
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Cauchy.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Gumbel.Moments
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic
public import TauCeti.Probability.Distributions.Logistic.Moments
public import TauCeti.Probability.Distributions.Weibull.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weibull Location-Scale Accelerated Failure Conditionals Models

This module formalizes Section 2 ("Weibull Marginal") of Jared N. Lakhani, *Extending the
Accelerated Failure Conditionals Model to Location-Scale Families* (`arXiv:2511.17463v1`),
under standard Lean axioms:

1. **Weibull marginal specification and general covariance** (Section 2 intro): survival function,
   density, expectation, variance, hazard rate, hazard ratio $r(x, \tau) = \tau^\lambda$,
   admissibility equivalence $\tau \in [0, 1]$, extremal location functions $\mu^{\pm}(x)$, and
   general covariance $\mathrm{Cov}(X, Y) = s \frac{\beta \tau^\lambda}{\alpha \lambda}
   \Gamma(1 + 1/\lambda)$, together with the universal bound $\rho_{\max}(\lambda) \le 1$.
2. **Weibull-Logistic model** (Section 2.1): survival function, density derivative, quotient
   bounds $c^* = -1, s^* = 1$, marginal moments, closed-form correlation, and range
   $\pm [0, \sqrt{3}/\pi]$.
3. **Weibull-Gumbel model** (Section 2.2): survival function, density derivative, quotient bounds
   $c^* = 0, s^* = 1$, marginal moments, non-negativity of correlation, and range
   $[0, \sqrt{6}/\pi]$.
4. **Weibull-Laplace model** (Section 2.3): survival function, density derivative, quotient
   bounds $c^* = -1, s^* = 1$, marginal moments, closed-form correlation, and range
   $\pm [0, 1/\sqrt{2}]$.
5. **Weibull-Cauchy model** (Section 2.4): survival function, density derivative, quotient bounds
   $c^* = -1, s^* = 1$, and non-existence of moments (`not_integrable_id_cauchyMeasure_pos`).
6. **Weibull-Normal model** (Section 2.5): survival function, density derivative, quotient bounds
   $c^* = s^* = 0$, collapse to constant location $\mu(x) = \gamma$, and independence $X \perp Y$.
-/

public section

namespace Papers.arxiv_2511_17463

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

private lemma gamma_two_eq_one : Real.Gamma 2 = 1 := by
  have h : (2 : ℝ) = 1 + 1 := by norm_num
  rw [h, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]

private lemma gamma_three_eq_two : Real.Gamma 3 = 2 := by
  have h : (3 : ℝ) = 2 + 1 := by norm_num
  rw [h, Real.Gamma_add_one two_ne_zero, gamma_two_eq_one, mul_one]

/-! ## Section 2: Weibull Marginal Specification and General Covariance -/

/-- Marginal survival function $\bar{F}_0(x) = e^{-(\alpha x)^\lambda}$ for $x > 0$ under
`TauCeti.Probability.weibullMeasure lam α⁻¹`. -/
theorem survivalFun_weibullMeasure_inv
    {α lam x : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hx : 0 < x) :
    survivalFun (TauCeti.Probability.weibullMeasure lam α⁻¹) x = Real.exp (-((α * x) ^ lam)) := by
  rw [survivalFun_def, TauCeti.Probability.cdf_weibullMeasure_eq hlam (inv_pos.mpr hα),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hx h))]
  simp [div_inv_eq_mul, mul_comm]

/-- Weibull density $f_X(x) = \alpha \lambda (\alpha x)^{\lambda - 1} e^{-(\alpha x)^\lambda}$
for $x > 0$ under rate $\alpha > 0$ and shape $\lambda > 0$. -/
theorem weibullPDFReal_inv_of_pos
    {α lam x : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hx : 0 < x) :
    TauCeti.Probability.weibullPDFReal lam α⁻¹ x =
      α * lam * (α * x) ^ (lam - 1) * Real.exp (-((α * x) ^ lam)) := by
  rw [TauCeti.Probability.weibullPDFReal_of_pos hlam (inv_pos.mpr hα) hx]
  simp [div_inv_eq_mul, mul_comm]

/-- Mean of the Weibull marginal $E(X) = \frac{1}{\alpha}\Gamma\left(1 + \frac{1}{\lambda}\right)$
for $\alpha, \lambda > 0$. -/
theorem integral_id_weibullMeasure_inv
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∫ x : ℝ, x ∂TauCeti.Probability.weibullMeasure lam α⁻¹ =
      (1 / α) * Real.Gamma (1 + 1 / lam) := by
  rw [TauCeti.Probability.integral_id_weibullMeasure hlam (inv_pos.mpr hα), inv_eq_one_div]

/-- Variance of the Weibull marginal
$\mathrm{Var}(X) = \frac{1}{\alpha^2}\left(\Gamma\left(1 + \frac{2}{\lambda}\right)
- \Gamma\left(1 + \frac{1}{\lambda}\right)^2\right)$ for $\alpha, \lambda > 0$. -/
theorem variance_id_weibullMeasure_inv
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    variance id (TauCeti.Probability.weibullMeasure lam α⁻¹) =
      (1 / α ^ 2) * (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) := by
  rw [TauCeti.Probability.variance_id_weibullMeasure hlam (inv_pos.mpr hα),
    inv_pow, inv_eq_one_div]

/-- Strict positivity of the standardized Weibull variance factor
$\Gamma(1 + 2/\lambda) - \Gamma(1 + 1/\lambda)^2 > 0$ for $\lambda > 0$. -/
theorem gamma_weibull_var_factor_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2 := by
  let μ := TauCeti.Probability.weibullMeasure lam 1
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hlam zero_lt_one
  have hvar_eq : variance id μ = Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2 := by
    simpa [μ] using TauCeti.Probability.variance_id_weibullMeasure hlam zero_lt_one
  rw [← hvar_eq]
  refine lt_of_le_of_ne (variance_nonneg id μ) (Ne.symm ?_)
  intro hzero
  have hint2 : Integrable (fun x : ℝ ↦ (x - μ[id]) ^ 2) μ := by
    have h1 : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
      TauCeti.Probability.integrable_pow_weibullMeasure lam 1 2
    have h2 : Integrable (fun x : ℝ ↦ (2 * μ[id]) * x) μ :=
      ((TauCeti.Probability.integrable_pow_weibullMeasure lam 1 1).const_mul (2 * μ[id])).congr
        (Eventually.of_forall fun x ↦ by simp)
    have h3 : Integrable (fun _ : ℝ ↦ μ[id] ^ 2) μ := integrable_const _
    have hsub : (fun x : ℝ ↦ (x - μ[id]) ^ 2) =
        fun x : ℝ ↦ x ^ 2 - (2 * μ[id]) * x + μ[id] ^ 2 := by ext x; ring
    rw [hsub]
    exact (h1.sub h2).add h3
  rw [variance_eq_integral measurable_id.aemeasurable] at hzero
  change ∫ x : ℝ, (x - μ[id]) ^ 2 ∂μ = 0 at hzero
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint2] at hzero
  let a : ℝ := |μ[id]| + 1
  have ha_pos : 0 < a := by positivity
  have hzero_set : μ.real (Set.Ioi a) = 0 := by
    have hle : ∫ x in Set.Ioi a, (1 : ℝ) ∂μ ≤ ∫ x in Set.Ioi a, (x - μ[id]) ^ 2 ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hint2.integrableOn
        measurableSet_Ioi fun x hx ↦ ?_
      simp only [Set.mem_Ioi] at hx
      have hge1 : 1 ≤ x - μ[id] := by
        have := neg_abs_le (μ[id])
        have := le_abs_self (μ[id])
        dsimp only [a] at hx
        linarith
      nlinarith
    have hrhs : ∫ x in Set.Ioi a, (x - μ[id]) ^ 2 ∂μ = 0 :=
      integral_eq_zero_of_ae (ae_restrict_of_ae hzero)
    simp only [setIntegral_const, smul_eq_mul, mul_one] at hle
    linarith [measureReal_nonneg (μ := μ) (s := Set.Ioi a)]
  have hpos_set : μ.real (Set.Ioi a) = Real.exp (-(a ^ lam)) := by
    simpa [μ] using TauCeti.Probability.measureReal_Ioi_weibullMeasure hlam zero_lt_one ha_pos
  linarith [Real.exp_pos (-(a ^ lam))]

/-- Hazard rate of the Weibull marginal $h_0(x) = \lambda \alpha (\alpha x)^{\lambda - 1}$
for $\alpha, \lambda, x > 0$. -/
theorem hazardRate_weibullMeasure_inv
    {α lam x : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hx : 0 < x) :
    hazardRate (TauCeti.Probability.weibullMeasure lam α⁻¹) x =
      lam * α * (α * x) ^ (lam - 1) := by
  rw [hazardRate_weibullMeasure hlam (inv_pos.mpr hα) hx]
  simp [div_inv_eq_mul, mul_comm]

/-- Scaled hazard ratio for the Weibull marginal: $r(x, \tau) = \tau^\lambda$ for $\tau > 0$. -/
theorem afcHazardRatio_weibull_pos
    {α lam x τ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hx : 0 < x) (hτ : 0 < τ) :
    afcHazardRatio (hazardRate (TauCeti.Probability.weibullMeasure lam α⁻¹)) x τ = τ ^ lam := by
  rw [afcHazardRatio_apply, hazardRate_weibullMeasure_inv hα hlam (mul_pos hτ hx),
    hazardRate_weibullMeasure_inv hα hlam hx]
  have hax : 0 < α * x := mul_pos hα hx
  have hmul : α * (τ * x) = τ * (α * x) := by ring
  rw [hmul, Real.mul_rpow hτ.le hax.le]
  have hcancel :
      (lam * α * (τ ^ (lam - 1) * (α * x) ^ (lam - 1))) / (lam * α * (α * x) ^ (lam - 1)) =
        τ ^ (lam - 1) := by
    have h3 : (α * x) ^ (lam - 1) ≠ 0 := (Real.rpow_pos_of_pos hax _).ne'
    field_simp [hlam.ne', hα.ne', h3]
  rw [hcancel]
  calc τ * τ ^ (lam - 1) = τ ^ (1 : ℝ) * τ ^ (lam - 1) := by rw [Real.rpow_one]
    _ = τ ^ (1 + (lam - 1)) := (Real.rpow_add hτ 1 (lam - 1)).symm
    _ = τ ^ lam := by ring_nf

/-- At $\tau = 0$, the Weibull scaled hazard ratio vanishes: $r(x, 0) = 0$. -/
theorem afcHazardRatio_weibull_zero (α lam x : ℝ) :
    afcHazardRatio (hazardRate (TauCeti.Probability.weibullMeasure lam α⁻¹)) x 0 = 0 := by
  simp [afcHazardRatio_apply]

/-- For $\tau \ge 0$, the Weibull hazard-ratio admissibility condition $0 \le r(x, \tau) \le 1$
for all $x > 0$ holds if and only if $\tau \in [0, 1]$. -/
theorem afcHazardRatio_weibull_bounds_iff
    {α lam τ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hτ : 0 ≤ τ) :
    (∀ x > 0,
      0 ≤ afcHazardRatio (hazardRate (TauCeti.Probability.weibullMeasure lam α⁻¹)) x τ ∧
      afcHazardRatio (hazardRate (TauCeti.Probability.weibullMeasure lam α⁻¹)) x τ ≤ 1) ↔
    τ ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · intro hall
    refine ⟨hτ, ?_⟩
    rcases eq_or_lt_of_le hτ with rfl | hτpos
    · exact zero_le_one
    · have h1 := (hall 1 zero_lt_one).2
      rw [afcHazardRatio_weibull_pos hα hlam zero_lt_one hτpos] at h1
      by_contra hgt
      push Not at hgt
      have hgt' : (1 : ℝ) < τ ^ lam := by simpa using Real.rpow_lt_rpow zero_le_one hgt hlam
      linarith
  · rintro ⟨_, hτ1⟩ x hx
    rcases eq_or_lt_of_le hτ with rfl | hτpos
    · simp
    · rw [afcHazardRatio_weibull_pos hα hlam hx hτpos]
      exact ⟨Real.rpow_nonneg hτpos.le lam, Real.rpow_le_one hτpos.le hτ1 hlam.le⟩

/-- Increasing Weibull extremal location function
$\mu^+(x) = \gamma + \beta (\alpha \tau x)^\lambda$. -/
@[expose] noncomputable def weibullLocationPlus (γ α β lam τ x : ℝ) : ℝ :=
  γ + β * (α * τ * x) ^ lam

/-- Function-level unfolding lemma for `weibullLocationPlus`. -/
theorem weibullLocationPlus_def (γ α β lam τ : ℝ) :
    weibullLocationPlus γ α β lam τ = fun x ↦ γ + β * (α * τ * x) ^ lam := rfl

/-- Pointwise evaluation lemma for `weibullLocationPlus`. -/
@[simp]
theorem weibullLocationPlus_apply (γ α β lam τ x : ℝ) :
    weibullLocationPlus γ α β lam τ x = γ + β * (α * τ * x) ^ lam := rfl

/-- Decreasing Weibull extremal location function
$\mu^-(x) = \gamma - \beta (\alpha \tau x)^\lambda$. -/
@[expose] noncomputable def weibullLocationMinus (γ α β lam τ x : ℝ) : ℝ :=
  γ - β * (α * τ * x) ^ lam

/-- Function-level unfolding lemma for `weibullLocationMinus`. -/
theorem weibullLocationMinus_def (γ α β lam τ : ℝ) :
    weibullLocationMinus γ α β lam τ = fun x ↦ γ - β * (α * τ * x) ^ lam := rfl

/-- Pointwise evaluation lemma for `weibullLocationMinus`. -/
@[simp]
theorem weibullLocationMinus_apply (γ α β lam τ x : ℝ) :
    weibullLocationMinus γ α β lam τ x = γ - β * (α * τ * x) ^ lam := rfl

/-- Signed Weibull location function $\mu(x) = \gamma + s \beta (\alpha \tau x)^\lambda$. -/
@[expose] noncomputable def weibullLocation (s γ α β lam τ x : ℝ) : ℝ :=
  γ + s * β * (α * τ * x) ^ lam

/-- Function-level unfolding lemma for `weibullLocation`. -/
theorem weibullLocation_def (s γ α β lam τ : ℝ) :
    weibullLocation s γ α β lam τ = fun x ↦ γ + s * β * (α * τ * x) ^ lam := rfl

/-- Pointwise evaluation lemma for `weibullLocation`. -/
@[simp]
theorem weibullLocation_apply (s γ α β lam τ x : ℝ) :
    weibullLocation s γ α β lam τ x = γ + s * β * (α * τ * x) ^ lam := rfl

/-- Specialization $s = 1$ recovers $\mu^+(x)$. -/
theorem weibullLocation_one (γ α β lam τ x : ℝ) :
    weibullLocation 1 γ α β lam τ x = weibullLocationPlus γ α β lam τ x := by simp

/-- Specialization $s = -1$ recovers $\mu^-(x)$. -/
theorem weibullLocation_neg_one (γ α β lam τ x : ℝ) :
    weibullLocation (-1) γ α β lam τ x = weibullLocationMinus γ α β lam τ x := by
  simp [sub_eq_add_neg]

/-- Evaluation of `afcScaledLocation` for a Weibull baseline survival function
$\bar{F}_0(x) = e^{-(\alpha x)^\lambda}$. -/
theorem afcScaledLocation_weibull_eq
    {α lam c γ β τ x : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hτ : 0 ≤ τ) (hx : 0 ≤ x) :
    afcScaledLocation (survivalFun (TauCeti.Probability.weibullMeasure lam α⁻¹)) γ β c τ x =
      weibullLocation c γ α β lam τ x := by
  rw [afcScaledLocation_apply, weibullLocation_apply]
  rcases eq_or_lt_of_le (mul_nonneg hτ hx) with h0 | hpos
  · have hS0 : survivalFun (TauCeti.Probability.weibullMeasure lam α⁻¹) 0 = 1 := by
      have : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure lam α⁻¹) :=
        TauCeti.Probability.isProbabilityMeasure_weibullMeasure hlam (inv_pos.mpr hα)
      exact survivalFun_eq_one_of_measure_Iic_eq_zero
        (TauCeti.Probability.weibullMeasure_Iic_zero _ _)
    rw [← h0, hS0, Real.log_one]
    have hzero : α * τ * x = 0 := by
      calc α * τ * x = α * (τ * x) := by ring
        _ = 0 := by rw [← h0, mul_zero]
    rw [hzero, Real.zero_rpow hlam.ne']
    ring
  · rw [survivalFun_weibullMeasure_inv hα hlam hpos, Real.log_exp]
    have hassoc : α * (τ * x) = α * τ * x := by ring
    rw [hassoc]
    ring

/-- Integral evaluation
$\int_0^\infty e^{-(\alpha x)^\lambda} s \beta (\alpha \tau x)^\lambda \, dx
= s \frac{\beta \tau^\lambda}{\alpha \lambda} \Gamma\left(1 + \frac{1}{\lambda}\right)$. -/
theorem integral_Ioi_weibull_survival_mul_location
    {α lam s β τ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hτ : 0 ≤ τ) :
    ∫ x in Set.Ioi (0 : ℝ),
      Real.exp (-((α * x) ^ lam)) * (s * β * (α * τ * x) ^ lam) =
      s * (β * τ ^ lam / (α * lam)) * Real.Gamma (1 + 1 / lam) := by
  let c : ℝ := s * β * τ ^ lam / lam
  have hae : Set.EqOn
      (fun x : ℝ ↦ Real.exp (-((α * x) ^ lam)) * (s * β * (α * τ * x) ^ lam))
      (fun x : ℝ ↦ c * (TauCeti.Probability.weibullPDFReal lam α⁻¹ x • x))
      (Set.Ioi 0) := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    dsimp only
    rw [weibullPDFReal_inv_of_pos hα hlam hx, smul_eq_mul]
    have hax : 0 < α * x := mul_pos hα hx
    have hsplit : (α * τ * x) ^ lam = τ ^ lam * (α * x) ^ lam := by
      have : α * τ * x = τ * (α * x) := by ring
      rw [this, Real.mul_rpow hτ hax.le]
    have hrpow : (α * x) ^ (lam - 1) * x = ((α * x) ^ lam) / α := by
      have h1 : (α * x) ^ (lam - 1) * (α * x) = (α * x) ^ lam := by
        calc (α * x) ^ (lam - 1) * (α * x)
            = (α * x) ^ (lam - 1) * (α * x) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (α * x) ^ (lam - 1 + 1) := (Real.rpow_add hax (lam - 1) 1).symm
          _ = (α * x) ^ lam := by ring_nf
      calc (α * x) ^ (lam - 1) * x
          = ((α * x) ^ (lam - 1) * (α * x)) / α := by field_simp [hα.ne']
        _ = ((α * x) ^ lam) / α := by rw [h1]
    rw [hsplit]
    dsimp only [c]
    calc Real.exp (-((α * x) ^ lam)) * (s * β * (τ ^ lam * (α * x) ^ lam))
        = (s * β * τ ^ lam / lam) *
            (α * lam * (((α * x) ^ (lam - 1) * x) * Real.exp (-((α * x) ^ lam)))) := by
          rw [hrpow]; field_simp [hα.ne', hlam.ne']
      _ = s * β * τ ^ lam / lam *
            (α * lam * (α * x) ^ (lam - 1) * Real.exp (-((α * x) ^ lam)) * x) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hae, integral_const_mul]
  have hzero_Iic :
      ∫ x in Set.Iic (0 : ℝ), TauCeti.Probability.weibullPDFReal lam α⁻¹ x • x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp only [Set.mem_Iic] at hx
    rw [TauCeti.Probability.weibullPDFReal_of_nonpos hx, zero_smul]
  have hint_id : Integrable (fun x : ℝ ↦ TauCeti.Probability.weibullPDFReal lam α⁻¹ x • x) := by
    rw [← TauCeti.Probability.integrable_weibullMeasure_iff]
    exact (TauCeti.Probability.integrable_pow_weibullMeasure lam α⁻¹ 1).congr
      (Eventually.of_forall fun x ↦ by simp)
  have huniv :
      ∫ x in Set.Ioi (0 : ℝ), TauCeti.Probability.weibullPDFReal lam α⁻¹ x • x =
        ∫ x : ℝ, TauCeti.Probability.weibullPDFReal lam α⁻¹ x • x := by
    have h := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint_id
    rw [Set.compl_Iic, hzero_Iic, zero_add] at h
    exact h
  rw [huniv, ← TauCeti.Probability.integral_weibullMeasure_eq,
    integral_id_weibullMeasure_inv hα hlam]
  dsimp only [c]
  field_simp [hα.ne', hlam.ne']

/-- **General Weibull covariance formula**:
$\mathrm{Cov}(X, Y) = s \frac{\beta \tau^\lambda}{\alpha \lambda}\Gamma(1 + 1/\lambda)$. -/
theorem weibull_afc_covariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {α β lam γ s τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 ≤ τ)
    (hjoint : ∀ x > 0, ∀ y,
      P.real {ω | x < X ω ∧ y < Y ω} =
        Real.exp (-((α * x) ^ lam)) *
          survivalFun ν ((y - weibullLocation s γ α β lam τ x) / β))
    (hmargX : ∀ x > 0, survivalFun (P.map X) x = Real.exp (-((α * x) ^ lam)))
    (hmargY : ∀ y, survivalFun (P.map Y) y = survivalFun ν ((y - γ) / β)) :
    cov[X, Y; P] = s * (β * τ ^ lam / (α * lam)) * Real.Gamma (1 + 1 / lam) := by
  rw [hoeffding_covariance_nonneg_real hX hY hX_nonneg]
  have hinner : Set.EqOn
      (fun x : ℝ ↦ ∫ y : ℝ,
        (P.real {ω | x < X ω ∧ y < Y ω} -
          survivalFun (P.map X) x * survivalFun (P.map Y) y))
      (fun x : ℝ ↦ Real.exp (-((α * x) ^ lam)) * (s * β * (α * τ * x) ^ lam))
      (Set.Ioi 0) := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    dsimp only
    have hfun : (fun y : ℝ ↦
        P.real {ω | x < X ω ∧ y < Y ω} -
          survivalFun (P.map X) x * survivalFun (P.map Y) y) =
        fun y : ℝ ↦ Real.exp (-((α * x) ^ lam)) *
          (survivalFun ν ((y - weibullLocation s γ α β lam τ x) / β) -
            survivalFun ν ((y - γ) / β)) := by
      ext y
      rw [hjoint x hx y, hmargX x hx, hmargY y]
      ring
    rw [hfun, integral_const_mul,
      integral_survivalFun_shift_sub ν hβ (weibullLocation s γ α β lam τ x) γ,
      weibullLocation_apply]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner,
    integral_Ioi_weibull_survival_mul_location hα hlam hτ]

/-! ## Universal Weibull Correlation Factor $\rho_{\max}(\lambda) \le 1$ -/

/-- Universal Weibull shape factor
$\frac{1}{\lambda}
\frac{\Gamma(1 + 1/\lambda)}{\sqrt{\Gamma(1 + 2/\lambda) - \Gamma(1 + 1/\lambda)^2}}$. -/
@[expose] noncomputable def weibullCorrFactor (lam : ℝ) : ℝ :=
  (1 / lam) * Real.Gamma (1 + 1 / lam) /
    Real.sqrt (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2)

/-- Function-level unfolding lemma for `weibullCorrFactor`. -/
theorem weibullCorrFactor_def :
    weibullCorrFactor = fun lam ↦
      (1 / lam) * Real.Gamma (1 + 1 / lam) /
        Real.sqrt (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) := rfl

/-- Pointwise evaluation lemma for `weibullCorrFactor`. -/
@[simp]
theorem weibullCorrFactor_apply (lam : ℝ) :
    weibullCorrFactor lam =
      (1 / lam) * Real.Gamma (1 + 1 / lam) /
        Real.sqrt (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) := rfl

/-- Positivity of `weibullCorrFactor lam` for all $\lambda > 0$. -/
theorem weibullCorrFactor_pos {lam : ℝ} (hlam : 0 < lam) : 0 < weibullCorrFactor lam := by
  rw [weibullCorrFactor_apply]
  refine div_pos (mul_pos (one_div_pos.mpr hlam) (Real.Gamma_pos_of_pos (by positivity))) ?_
  exact Real.sqrt_pos.mpr (gamma_weibull_var_factor_pos hlam)

/-- At $\lambda = 1$, `weibullCorrFactor 1 = 1`. -/
theorem weibullCorrFactor_one : weibullCorrFactor 1 = 1 := by
  rw [weibullCorrFactor_apply]
  have hg2 : Real.Gamma (1 + 1 / (1 : ℝ)) = 1 := by norm_num [gamma_two_eq_one]
  have hg3 : Real.Gamma (1 + 2 / (1 : ℝ)) = 2 := by norm_num [gamma_three_eq_two]
  rw [hg2, hg3]
  norm_num

/-- **Universal correlation factor bound**: `weibullCorrFactor lam ≤ 1` for all $\lambda > 0$. -/
theorem weibullCorrFactor_le_one {lam : ℝ} (hlam : 0 < lam) : weibullCorrFactor lam ≤ 1 := by
  let μ := TauCeti.Probability.weibullMeasure lam 1
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hlam zero_lt_one
  let f : ℝ → ℝ := id
  let g : ℝ → ℝ := fun x ↦ x ^ lam
  have hf : MemLp f 2 μ := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    simpa [f, Real.norm_eq_abs, sq_abs] using
      TauCeti.Probability.integrable_pow_weibullMeasure lam 1 2
  have hg_meas : Measurable g := measurable_id.pow_const lam
  have hg_int : Integrable g μ :=
    (TauCeti.Probability.integrable_rpow_weibullMeasure_iff hlam zero_lt_one lam).mpr (by linarith)
  have hg_int2 : Integrable (fun x : ℝ ↦ g x ^ 2) μ := by
    refine ((TauCeti.Probability.integrable_rpow_weibullMeasure_iff hlam zero_lt_one (2 * lam)).mpr
      (by linarith)).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure lam 1] with x hx
    dsimp only [g]
    rw [← Real.rpow_natCast (x ^ lam) 2, ← Real.rpow_mul hx.le]
    ring_nf
  have hg : MemLp g 2 μ := by
    rw [memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable]
    refine hg_int2.congr ?_
    filter_upwards with x
    simp
  have hEf : ∫ x, f x ∂μ = Real.Gamma (1 + 1 / lam) := by
    simpa [μ, f] using TauCeti.Probability.integral_id_weibullMeasure hlam zero_lt_one
  have hEg : ∫ x, g x ∂μ = 1 := by
    have h := TauCeti.Probability.integral_rpow_weibullMeasure hlam zero_lt_one
      (q := lam) (by linarith)
    have hdiv : 1 + lam / lam = 2 := by field_simp [hlam.ne']; ring
    rw [Real.one_rpow, one_mul, hdiv, gamma_two_eq_one] at h
    exact h
  have hEfg : ∫ x, f x * g x ∂μ = (1 + 1 / lam) * Real.Gamma (1 + 1 / lam) := by
    have hae : (fun x : ℝ ↦ f x * g x) =ᵐ[μ] fun x : ℝ ↦ x ^ (lam + 1) := by
      filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure lam 1] with x hx
      dsimp only [f, g, id_eq]
      calc x * x ^ lam = x ^ (1 : ℝ) * x ^ lam := by rw [Real.rpow_one]
        _ = x ^ (1 + lam) := (Real.rpow_add hx 1 lam).symm
        _ = x ^ (lam + 1) := by ring_nf
    rw [integral_congr_ae hae,
      TauCeti.Probability.integral_rpow_weibullMeasure hlam zero_lt_one
        (q := lam + 1) (by linarith),
      Real.one_rpow, one_mul]
    have harg : 1 + (lam + 1) / lam = (1 + 1 / lam) + 1 := by field_simp [hlam.ne']; ring
    rw [harg, Real.Gamma_add_one (by positivity)]
  have hcov : cov[f, g; μ] = (1 / lam) * Real.Gamma (1 + 1 / lam) := by
    rw [ProbabilityTheory.covariance_eq_sub hf hg]
    change (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) = _
    rw [hEfg, hEf, hEg]
    ring
  have hVf : Var[f; μ] = Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2 := by
    simpa [μ, f] using TauCeti.Probability.variance_id_weibullMeasure hlam zero_lt_one
  have hVg : Var[g; μ] = 1 := by
    rw [variance_eq_sub hg]
    have hae : (fun x : ℝ ↦ g x ^ 2) =ᵐ[μ] fun x : ℝ ↦ x ^ (2 * lam) := by
      filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure lam 1] with x hx
      dsimp only [g]
      rw [← Real.rpow_natCast (x ^ lam) 2, ← Real.rpow_mul hx.le]
      ring_nf
    change (∫ x, g x ^ 2 ∂μ) - (∫ x, g x ∂μ) ^ 2 = 1
    rw [integral_congr_ae hae,
      TauCeti.Probability.integral_rpow_weibullMeasure hlam zero_lt_one
        (q := 2 * lam) (by linarith),
      Real.one_rpow, one_mul, hEg]
    have harg : 1 + 2 * lam / lam = 3 := by field_simp [hlam.ne']; ring
    rw [harg, gamma_three_eq_two]
    norm_num
  have hcs := ProbabilityTheory.covariance_sq_le_variance_mul hf hg
  rw [hcov, hVf, hVg, mul_one] at hcs
  have hnum_nn : 0 ≤ (1 / lam) * Real.Gamma (1 + 1 / lam) :=
    mul_nonneg (one_div_nonneg.mpr hlam.le) (Real.Gamma_pos_of_pos (by positivity)).le
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq hnum_nn] at hsqrt
  rw [weibullCorrFactor_apply]
  exact (div_le_one (Real.sqrt_pos.mpr (gamma_weibull_var_factor_pos hlam))).mpr hsqrt

private lemma sqrt_weibull_var_mul_scale
    {α lam : ℝ} (hα : 0 < α) {vY : ℝ} :
    Real.sqrt ((1 / α ^ 2) * (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2)) *
      Real.sqrt vY =
      (1 / α) * Real.sqrt (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) *
        Real.sqrt vY := by
  have hsqX : Real.sqrt ((1 / α ^ 2) * (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2)) =
      (1 / α) * Real.sqrt (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) := by
    rw [Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv, Real.sqrt_sq hα.le,
      (one_div α).symm]
  rw [hsqX]

private lemma corr_bounds_of_const_pos
    {c lam τ : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    1 * c * (τ ^ lam * weibullCorrFactor lam) ∈ Set.Icc 0 c ∧
    (-1) * c * (τ ^ lam * weibullCorrFactor lam) ∈ Set.Icc (-c) 0 := by
  have hfac_pos := weibullCorrFactor_pos hlam
  have hfac_le := weibullCorrFactor_le_one hlam
  have hprod_le : τ ^ lam * weibullCorrFactor lam ≤ 1 := by
    calc τ ^ lam * weibullCorrFactor lam
        ≤ 1 * 1 := mul_le_mul (Real.rpow_le_one hτ.1 hτ.2 hlam.le) hfac_le hfac_pos.le zero_le_one
      _ = 1 := one_mul 1
  have hmul_le : c * (τ ^ lam * weibullCorrFactor lam) ≤ c := by
    calc c * (τ ^ lam * weibullCorrFactor lam) ≤ c * 1 := mul_le_mul_of_nonneg_left hprod_le hc.le
      _ = c := mul_one _
  have hmul_nn : 0 ≤ c * (τ ^ lam * weibullCorrFactor lam) := by
    have := Real.rpow_nonneg hτ.1 lam
    positivity
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ## Subsection 2.1: Weibull-Logistic Model -/

/-- Logistic survival function $\bar{F}_1((y - \gamma)/\beta) = (1 + e^{(y - \gamma)/\beta})^{-1}$
for $\beta > 0$. -/
theorem survivalFun_logisticMeasure_eq {γ β y : ℝ} (hβ : 0 < β) :
    survivalFun (TauCeti.Probability.logisticMeasure γ β) y =
      1 / (1 + Real.exp ((y - γ) / β)) := by
  rw [survivalFun_def, TauCeti.Probability.cdf_logisticMeasure_eq hβ γ y]
  dsimp only [Real.sigmoid]
  rw [Real.exp_neg]
  have hexp : 0 < Real.exp ((y - γ) / β) := Real.exp_pos _
  field_simp [hexp.ne']
  ring

/-- Derivative of the standard logistic density $f_1'(t) = \frac{e^t (1 - e^t)}{(e^t + 1)^3}$. -/
theorem hasDerivAt_logisticPDFReal_zero_one (t : ℝ) :
    HasDerivAt (TauCeti.Probability.logisticPDFReal 0 1)
      (Real.exp t * (1 - Real.exp t) / (Real.exp t + 1) ^ 3) t := by
  have heq : TauCeti.Probability.logisticPDFReal 0 1 =
      fun x : ℝ ↦ Real.exp x / (Real.exp x + 1) ^ 2 := by
    ext x
    rw [TauCeti.Probability.logisticPDFReal_of_pos zero_lt_one, sub_zero, div_one, Real.exp_neg]
    have hexp : 0 < Real.exp x := Real.exp_pos _
    field_simp [hexp.ne']
  rw [heq]
  have hden : Real.exp t + 1 ≠ 0 := by positivity
  have hquot := (Real.hasDerivAt_exp t).div (((Real.hasDerivAt_exp t).add_const 1).pow 2)
    (pow_ne_zero 2 hden)
  convert hquot using 1
  dsimp only [Pi.div_apply, Pi.pow_apply]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hden]
  ring

/-- Negative location quotient $-Q(t) = (e^t + 1) / (e^t - 1)$ for the standard logistic density
at $t \ne 0$. -/
theorem neg_afcLocationQuotient_logistic {t : ℝ} (ht : t ≠ 0) :
    -afcLocationQuotient (TauCeti.Probability.logisticPDFReal 0 1)
      (fun u ↦ Real.exp u * (1 - Real.exp u) / (Real.exp u + 1) ^ 3) t =
      (Real.exp t + 1) / (Real.exp t - 1) := by
  rw [afcLocationQuotient_apply, TauCeti.Probability.logisticPDFReal_of_pos zero_lt_one,
    sub_zero, div_one, Real.exp_neg]
  have hexp : 0 < Real.exp t := Real.exp_pos _
  have hsub : Real.exp t - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ ht ((Real.exp_eq_one_iff (x := t)).mp h))
  have hsub' : 1 - Real.exp t ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ ht ((Real.exp_eq_one_iff (x := t)).mp h.symm))
  have hadd : Real.exp t + 1 ≠ 0 := by positivity
  field_simp [hexp.ne', hsub, hsub', hadd]
  ring

/-- Supremum and infimum bounds $c^* = -1$ and $s^* = 1$ for the logistic location quotient. -/
theorem logistic_location_quotient_sup_inf :
    sSup ((fun t ↦ -afcLocationQuotient (TauCeti.Probability.logisticPDFReal 0 1)
      (fun u ↦ Real.exp u * (1 - Real.exp u) / (Real.exp u + 1) ^ 3) t) ''
      {t : ℝ | 0 < Real.exp t * (1 - Real.exp t) / (Real.exp t + 1) ^ 3}) = -1 ∧
    sInf ((fun t ↦ -afcLocationQuotient (TauCeti.Probability.logisticPDFReal 0 1)
      (fun u ↦ Real.exp u * (1 - Real.exp u) / (Real.exp u + 1) ^ 3) t) ''
      {t : ℝ | Real.exp t * (1 - Real.exp t) / (Real.exp t + 1) ^ 3 < 0}) = 1 := by
  have hpos_set : {t : ℝ | 0 < Real.exp t * (1 - Real.exp t) / (Real.exp t + 1) ^ 3} =
      Set.Iio 0 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    rw [div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left (Real.exp_pos t),
      sub_pos, Real.exp_lt_one_iff]
  have hneg_set : {t : ℝ | Real.exp t * (1 - Real.exp t) / (Real.exp t + 1) ^ 3 < 0} =
      Set.Ioi 0 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    have hden : 0 < (Real.exp t + 1) ^ 3 := by positivity
    rw [div_neg_iff]
    refine ⟨?_, fun ht ↦ Or.inr
      ⟨mul_neg_of_pos_of_neg (Real.exp_pos t) (sub_neg.mpr (Real.one_lt_exp_iff.mpr ht)), hden⟩⟩
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · rcases mul_neg_iff.mp h1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact Real.one_lt_exp_iff.mp (by linarith)
      · linarith [Real.exp_pos t]
  rw [hpos_set, hneg_set]
  refine ⟨?_, ?_⟩
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.nonempty_Iio.image _) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_Iio] at ht
      dsimp only
      rw [neg_afcLocationQuotient_logistic ht.ne,
        div_le_iff_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr ht))]
      linarith [Real.exp_pos t]
    · intro w hw
      let w' : ℝ := (w - 1) / 2
      have h1 : 0 < -1 - w' := by dsimp only [w']; linarith
      have h2 : 0 < -1 - w' + 2 := by dsimp only [w']; linarith
      let e : ℝ := (-1 - w') / (-1 - w' + 2)
      have he_pos : 0 < e := div_pos h1 h2
      have he_lt : e < 1 := (div_lt_one h2).mpr (by linarith)
      refine ⟨_, ⟨Real.log e, Real.log_neg he_pos he_lt, rfl⟩, ?_⟩
      dsimp only
      rw [neg_afcLocationQuotient_logistic (Real.log_neg he_pos he_lt).ne, Real.exp_log he_pos]
      have hval : (e + 1) / (e - 1) = w' := by
        dsimp only [e]
        field_simp [h2.ne']
        ring
      rw [hval]
      dsimp only [w']
      linarith
  · refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (Set.nonempty_Ioi.image _) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_Ioi] at ht
      dsimp only
      rw [neg_afcLocationQuotient_logistic ht.ne',
        le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))]
      linarith
    · intro w hw
      let w' : ℝ := (w + 1) / 2
      have h1 : 0 < w' - 1 := by dsimp only [w']; linarith
      let e : ℝ := (w' + 1) / (w' - 1)
      have he_gt : 1 < e := (one_lt_div h1).mpr (by linarith)
      have he_pos : 0 < e := zero_lt_one.trans he_gt
      refine ⟨_, ⟨Real.log e, Real.log_pos he_gt, rfl⟩, ?_⟩
      dsimp only
      rw [neg_afcLocationQuotient_logistic (Real.log_pos he_gt).ne', Real.exp_log he_pos]
      have hval : (e + 1) / (e - 1) = w' := by
        dsimp only [e]
        field_simp [h1.ne']
        ring
      rw [hval]
      dsimp only [w']
      linarith

/-- Marginal mean $E(Y) = \gamma$ and variance $\mathrm{Var}(Y) = \frac{\beta^2\pi^2}{3}$
for $Y \sim \mathrm{Logistic}(\gamma, \beta)$ with $\beta > 0$. -/
theorem logisticMeasure_mean_and_variance {γ β : ℝ} (hβ : 0 < β) :
    (∫ y : ℝ, y ∂TauCeti.Probability.logisticMeasure γ β = γ) ∧
    variance id (TauCeti.Probability.logisticMeasure γ β) = β ^ 2 * Real.pi ^ 2 / 3 := by
  refine ⟨TauCeti.Probability.integral_id_logisticMeasure hβ γ, ?_⟩
  rw [TauCeti.Probability.variance_id_logisticMeasure hβ γ]
  ring

/-- Closed-form Pearson correlation of the Weibull-Logistic model. -/
@[expose] noncomputable def weibullLogisticCorr (s lam τ : ℝ) : ℝ :=
  s * (Real.sqrt 3 / Real.pi) * (τ ^ lam * weibullCorrFactor lam)

/-- Function-level unfolding lemma for `weibullLogisticCorr`. -/
theorem weibullLogisticCorr_def :
    weibullLogisticCorr = fun s lam τ ↦
      s * (Real.sqrt 3 / Real.pi) * (τ ^ lam * weibullCorrFactor lam) := rfl

/-- Pointwise evaluation lemma for `weibullLogisticCorr`. -/
@[simp]
theorem weibullLogisticCorr_apply (s lam τ : ℝ) :
    weibullLogisticCorr s lam τ =
      s * (Real.sqrt 3 / Real.pi) * (τ ^ lam * weibullCorrFactor lam) := rfl

/-- Closed-form correlation identity for the Weibull-Logistic model (`eq: rho logistic`). -/
theorem weibullLogisticCorr_eq_ratio
    {α β lam s τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) :
    (s * (β * τ ^ lam / (α * lam)) * Real.Gamma (1 + 1 / lam)) /
      (Real.sqrt ((1 / α ^ 2) * (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2)) *
        Real.sqrt (β ^ 2 * Real.pi ^ 2 / 3)) =
      weibullLogisticCorr s lam τ := by
  rw [sqrt_weibull_var_mul_scale hα]
  have hsqY : Real.sqrt (β ^ 2 * Real.pi ^ 2 / 3) = β * Real.pi / Real.sqrt 3 := by
    have heq : β ^ 2 * Real.pi ^ 2 / 3 = (β * Real.pi) ^ 2 / 3 := by ring
    rw [heq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_nonneg hβ.le Real.pi_pos.le)]
  rw [hsqY, weibullLogisticCorr_apply, weibullCorrFactor_apply]
  have hsqrtX : Real.sqrt (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (gamma_weibull_var_factor_pos hlam)).ne'
  have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hα.ne', hβ.ne', hlam.ne', Real.pi_ne_zero, hsqrtX, hsqrt3]

/-- Correlation bounds and signed ranges $\pm [0, \sqrt{3}/\pi]$ for the Weibull-Logistic model. -/
theorem weibullLogisticCorr_bounds
    {lam τ : ℝ} (hlam : 0 < lam) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    weibullLogisticCorr 1 lam τ ∈ Set.Icc 0 (Real.sqrt 3 / Real.pi) ∧
    weibullLogisticCorr (-1) lam τ ∈ Set.Icc (-(Real.sqrt 3 / Real.pi)) 0 ∧
    weibullLogisticCorr 1 1 1 = Real.sqrt 3 / Real.pi ∧
    weibullLogisticCorr (-1) 1 1 = -(Real.sqrt 3 / Real.pi) := by
  have hb := corr_bounds_of_const_pos (by positivity : 0 < Real.sqrt 3 / Real.pi) hlam hτ
  refine ⟨hb.1, hb.2, ?_, ?_⟩
  · rw [weibullLogisticCorr_apply, weibullCorrFactor_one]; norm_num
  · rw [weibullLogisticCorr_apply, weibullCorrFactor_one]; norm_num

/-! ## Subsection 2.2: Weibull-Gumbel Model -/

/-- Gumbel survival function $\bar{F}_1((y - \gamma)/\beta) = 1 - \exp(-e^{-(y - \gamma)/\beta})$
for $\beta > 0$. -/
theorem survivalFun_gumbelMeasure_eq {γ β y : ℝ} (hβ : 0 < β) :
    survivalFun (TauCeti.Probability.gumbelMeasure γ β) y =
      1 - Real.exp (-Real.exp (-((y - γ) / β))) := by
  rw [survivalFun_def, TauCeti.Probability.cdf_gumbelMeasure_eq hβ γ y]

/-- Standard Gumbel density $f_1(t) = \exp(-t - e^{-t})$. -/
@[expose] noncomputable def standardGumbelPDF (t : ℝ) : ℝ :=
  Real.exp (-t - Real.exp (-t))

/-- Function-level unfolding lemma for `standardGumbelPDF`. -/
theorem standardGumbelPDF_def :
    standardGumbelPDF = fun t ↦ Real.exp (-t - Real.exp (-t)) := rfl

/-- Pointwise evaluation lemma for `standardGumbelPDF`. -/
@[simp]
theorem standardGumbelPDF_apply (t : ℝ) :
    standardGumbelPDF t = Real.exp (-t - Real.exp (-t)) := rfl

/-- Derivative of the standard Gumbel density: $f_1'(t) = (1 - e^t) e^{-2t - e^{-t}}$. -/
theorem hasDerivAt_standardGumbelPDF (t : ℝ) :
    HasDerivAt standardGumbelPDF ((1 - Real.exp t) * Real.exp (-2 * t - Real.exp (-t))) t := by
  rw [standardGumbelPDF_def]
  have hd := ((hasDerivAt_neg t).sub (hasDerivAt_neg t).exp).exp
  convert hd using 1
  simp only [Pi.sub_apply, mul_neg, mul_one, sub_neg_eq_add]
  have hexp1 : Real.exp (-t - Real.exp (-t)) * Real.exp (-t) =
      Real.exp (-2 * t - Real.exp (-t)) := by rw [← Real.exp_add]; ring_nf
  have hexp2 : Real.exp t * Real.exp (-2 * t - Real.exp (-t)) =
      Real.exp (-t - Real.exp (-t)) := by rw [← Real.exp_add]; ring_nf
  calc (1 - Real.exp t) * Real.exp (-2 * t - Real.exp (-t))
      = Real.exp (-2 * t - Real.exp (-t)) - Real.exp t * Real.exp (-2 * t - Real.exp (-t)) := by
          ring
    _ = Real.exp (-t - Real.exp (-t)) * Real.exp (-t) - Real.exp (-t - Real.exp (-t)) := by
          rw [hexp1, hexp2]
    _ = Real.exp (-t - Real.exp (-t)) * (-1 + Real.exp (-t)) := by ring

/-- Negative location quotient $-Q(t) = -e^t / (1 - e^t)$ for the standard Gumbel density. -/
theorem neg_afcLocationQuotient_gumbel {t : ℝ} (ht : t ≠ 0) :
    -afcLocationQuotient standardGumbelPDF
      (fun u ↦ (1 - Real.exp u) * Real.exp (-2 * u - Real.exp (-u))) t =
      -(Real.exp t / (1 - Real.exp t)) := by
  rw [afcLocationQuotient_apply, standardGumbelPDF_apply]
  have hsub : 1 - Real.exp t ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ ht ((Real.exp_eq_one_iff (x := t)).mp h.symm))
  have hexp1 : Real.exp (-t - Real.exp (-t)) = Real.exp t * Real.exp (-2 * t - Real.exp (-t)) := by
    rw [← Real.exp_add]; ring_nf
  have hexp2 : Real.exp (-2 * t - Real.exp (-t)) ≠ 0 := (Real.exp_pos _).ne'
  rw [hexp1]
  field_simp [hsub, hexp2]

/-- Supremum and infimum bounds $c^* = 0$ and $s^* = 1$ for the Gumbel location quotient. -/
theorem gumbel_location_quotient_sup_inf :
    sSup ((fun t ↦ -afcLocationQuotient standardGumbelPDF
      (fun u ↦ (1 - Real.exp u) * Real.exp (-2 * u - Real.exp (-u))) t) ''
      {t : ℝ | 0 < (1 - Real.exp t) * Real.exp (-2 * t - Real.exp (-t))}) = 0 ∧
    sInf ((fun t ↦ -afcLocationQuotient standardGumbelPDF
      (fun u ↦ (1 - Real.exp u) * Real.exp (-2 * u - Real.exp (-u))) t) ''
      {t : ℝ | (1 - Real.exp t) * Real.exp (-2 * t - Real.exp (-t)) < 0}) = 1 := by
  have hpos_set : {t : ℝ | 0 < (1 - Real.exp t) * Real.exp (-2 * t - Real.exp (-t))} =
      Set.Iio 0 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    rw [mul_pos_iff_of_pos_right (Real.exp_pos _), sub_pos, Real.exp_lt_one_iff]
  have hneg_set : {t : ℝ | (1 - Real.exp t) * Real.exp (-2 * t - Real.exp (-t)) < 0} =
      Set.Ioi 0 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    rw [mul_neg_iff]
    refine ⟨?_, fun ht ↦ Or.inr ⟨sub_neg.mpr (Real.one_lt_exp_iff.mpr ht), Real.exp_pos _⟩⟩
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith [Real.exp_pos (-2 * t - Real.exp (-t))]
    · exact Real.one_lt_exp_iff.mp (by linarith)
  rw [hpos_set, hneg_set]
  refine ⟨?_, ?_⟩
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.nonempty_Iio.image _) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_Iio] at ht
      dsimp only
      rw [neg_afcLocationQuotient_gumbel ht.ne]
      have hsub : 0 < 1 - Real.exp t := sub_pos.mpr (Real.exp_lt_one_iff.mpr ht)
      linarith [div_nonneg (Real.exp_pos t).le hsub.le]
    · intro w hw
      let w' : ℝ := w / 2
      have h1 : 0 < -w' := by dsimp only [w']; linarith
      have h2 : 0 < 1 - w' := by dsimp only [w']; linarith
      let e : ℝ := (-w') / (1 - w')
      have he_pos : 0 < e := div_pos h1 h2
      have he_lt : e < 1 := (div_lt_one h2).mpr (by linarith)
      refine ⟨_, ⟨Real.log e, Real.log_neg he_pos he_lt, rfl⟩, ?_⟩
      dsimp only
      rw [neg_afcLocationQuotient_gumbel (Real.log_neg he_pos he_lt).ne, Real.exp_log he_pos]
      have hval : -(e / (1 - e)) = w' := by
        dsimp only [e]
        field_simp [h2.ne']
        ring
      rw [hval]
      dsimp only [w']
      linarith
  · refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (Set.nonempty_Ioi.image _) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_Ioi] at ht
      dsimp only
      rw [neg_afcLocationQuotient_gumbel ht.ne']
      have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
      have hneg : 1 - Real.exp t < 0 := sub_neg.mpr hexp
      have heq : -(Real.exp t / (1 - Real.exp t)) = Real.exp t / (Real.exp t - 1) := by
        field_simp [hneg.ne, (sub_pos.mpr hexp).ne']
        ring
      rw [heq, le_div_iff₀ (sub_pos.mpr hexp)]
      linarith
    · intro w hw
      let w' : ℝ := (w + 1) / 2
      have h1 : 0 < w' - 1 := by dsimp only [w']; linarith
      let e : ℝ := w' / (w' - 1)
      have he_gt : 1 < e := (one_lt_div h1).mpr (by linarith)
      have he_pos : 0 < e := zero_lt_one.trans he_gt
      refine ⟨_, ⟨Real.log e, Real.log_pos he_gt, rfl⟩, ?_⟩
      dsimp only
      rw [neg_afcLocationQuotient_gumbel (Real.log_pos he_gt).ne', Real.exp_log he_pos]
      have hval : -(e / (1 - e)) = w' := by
        dsimp only [e]
        field_simp [h1.ne']
        ring
      rw [hval]
      dsimp only [w']
      linarith

/-- Marginal mean $E(Y) = \gamma + \beta\gamma^*$ and variance
$\mathrm{Var}(Y) = \frac{\pi^2}{6}\beta^2$ for $Y \sim \mathrm{Gumbel}(\gamma, \beta)$
with $\beta > 0$. -/
theorem gumbelMeasure_mean_and_variance {γ β : ℝ} (hβ : 0 < β) :
    (∫ y : ℝ, y ∂TauCeti.Probability.gumbelMeasure γ β = γ + β * Real.eulerMascheroniConstant) ∧
    variance id (TauCeti.Probability.gumbelMeasure γ β) = Real.pi ^ 2 / 6 * β ^ 2 := by
  refine ⟨TauCeti.Probability.integral_id_gumbelMeasure hβ γ, ?_⟩
  rw [TauCeti.Probability.variance_id_gumbelMeasure hβ γ]
  ring

/-- Closed-form Pearson correlation of the Weibull-Gumbel model. -/
@[expose] noncomputable def weibullGumbelCorr (lam τ : ℝ) : ℝ :=
  (Real.sqrt 6 / Real.pi) * (τ ^ lam * weibullCorrFactor lam)

/-- Function-level unfolding lemma for `weibullGumbelCorr`. -/
theorem weibullGumbelCorr_def :
    weibullGumbelCorr = fun lam τ ↦
      (Real.sqrt 6 / Real.pi) * (τ ^ lam * weibullCorrFactor lam) := rfl

/-- Pointwise evaluation lemma for `weibullGumbelCorr`. -/
@[simp]
theorem weibullGumbelCorr_apply (lam τ : ℝ) :
    weibullGumbelCorr lam τ =
      (Real.sqrt 6 / Real.pi) * (τ ^ lam * weibullCorrFactor lam) := rfl

/-- Closed-form correlation identity for the Weibull-Gumbel model (`eq: rho gumbel`). -/
theorem weibullGumbelCorr_eq_ratio
    {α β lam τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) :
    (1 * (β * τ ^ lam / (α * lam)) * Real.Gamma (1 + 1 / lam)) /
      (Real.sqrt ((1 / α ^ 2) * (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2)) *
        Real.sqrt (Real.pi ^ 2 / 6 * β ^ 2)) =
      weibullGumbelCorr lam τ := by
  rw [sqrt_weibull_var_mul_scale hα]
  have hsqY : Real.sqrt (Real.pi ^ 2 / 6 * β ^ 2) = Real.pi * β / Real.sqrt 6 := by
    have heq : Real.pi ^ 2 / 6 * β ^ 2 = (Real.pi * β) ^ 2 / 6 := by ring
    rw [heq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_nonneg Real.pi_pos.le hβ.le)]
  rw [hsqY, weibullGumbelCorr_apply, weibullCorrFactor_apply]
  have hsqrtX : Real.sqrt (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (gamma_weibull_var_factor_pos hlam)).ne'
  have hsqrt6 : Real.sqrt 6 ≠ 0 := by positivity
  field_simp [hα.ne', hβ.ne', hlam.ne', Real.pi_ne_zero, hsqrtX, hsqrt6]

/-- Correlation range $[0, \sqrt{6}/\pi]$ for the Weibull-Gumbel model. -/
theorem weibullGumbelCorr_bounds
    {lam τ : ℝ} (hlam : 0 < lam) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    weibullGumbelCorr lam τ ∈ Set.Icc 0 (Real.sqrt 6 / Real.pi) ∧
    weibullGumbelCorr 1 1 = Real.sqrt 6 / Real.pi := by
  have hb := corr_bounds_of_const_pos (by positivity : 0 < Real.sqrt 6 / Real.pi) hlam hτ
  refine ⟨by simpa [weibullGumbelCorr_apply] using hb.1, ?_⟩
  rw [weibullGumbelCorr_apply, weibullCorrFactor_one]
  norm_num

/-! ## Subsection 2.3: Weibull-Laplace Model -/

/-- Laplace survival function
$\bar{F}_1((y - \gamma)/\beta) = \frac{1}{2} - \frac{1}{2}\mathrm{sgn}((y - \gamma)/\beta)
(1 - e^{-|(y - \gamma)/\beta|})$ for $\beta > 0$. -/
theorem survivalFun_laplaceMeasure_eq {γ β y : ℝ} (hβ : 0 < β) :
    survivalFun (TauCeti.Probability.laplaceMeasure γ β) y =
      1 / 2 - (1 / 2) * Real.sign ((y - γ) / β) * (1 - Real.exp (-|(y - γ) / β|)) := by
  rw [survivalFun_def, TauCeti.Probability.cdf_laplaceMeasure_eq hβ γ y]
  split_ifs with hlt
  · have hneg : (y - γ) / β < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) hβ
    rw [Real.sign_of_neg hneg, abs_of_neg hneg, neg_neg]
    ring
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · simp
    · have hpos : 0 < (y - γ) / β := div_pos (sub_pos.mpr hgt) hβ
      rw [Real.sign_of_pos hpos, abs_of_pos hpos]
      ring

/-- Derivative of the standard Laplace density for $t \ne 0$:
$f_1'(t) = -\frac{1}{2}\mathrm{sgn}(t) e^{-|t|}$. -/
theorem hasDerivAt_laplacePDFReal_zero_one {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (TauCeti.Probability.laplacePDFReal 0 1)
      (-(1 / 2) * Real.sign t * Real.exp (-|t|)) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hev : TauCeti.Probability.laplacePDFReal 0 1 =ᶠ[𝓝 t]
        fun u : ℝ ↦ (1 / 2) * Real.exp u := by
      filter_upwards [eventually_lt_nhds hneg] with u hu
      rw [TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one, sub_zero, div_one, abs_of_neg hu,
        neg_neg]
      norm_num
    have hd : HasDerivAt (fun u : ℝ ↦ (1 / 2) * Real.exp u)
        (-(1 / 2) * Real.sign t * Real.exp (-|t|)) t := by
      convert (Real.hasDerivAt_exp t).const_mul (1 / 2) using 1
      rw [Real.sign_of_neg hneg, abs_of_neg hneg, neg_neg]
      ring
    exact hd.congr_of_eventuallyEq hev
  · have hev : TauCeti.Probability.laplacePDFReal 0 1 =ᶠ[𝓝 t]
        fun u : ℝ ↦ (1 / 2) * Real.exp (-u) := by
      filter_upwards [eventually_gt_nhds hpos] with u hu
      rw [TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one, sub_zero, div_one, abs_of_pos hu]
      norm_num
    have hd : HasDerivAt (fun u : ℝ ↦ (1 / 2) * Real.exp (-u))
        (-(1 / 2) * Real.sign t * Real.exp (-|t|)) t := by
      convert ((hasDerivAt_neg t).exp).const_mul (1 / 2) using 1
      rw [Real.sign_of_pos hpos, abs_of_pos hpos]
      ring
    exact hd.congr_of_eventuallyEq hev

/-- Negative location quotient $-Q(t) = \mathrm{sgn}(t)$ for the standard Laplace density. -/
theorem neg_afcLocationQuotient_laplace {t : ℝ} (ht : t ≠ 0) :
    -afcLocationQuotient (TauCeti.Probability.laplacePDFReal 0 1)
      (fun u ↦ -(1 / 2) * Real.sign u * Real.exp (-|u|)) t = Real.sign t := by
  rw [afcLocationQuotient_apply, TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one,
    sub_zero, div_one]
  have hexp : Real.exp (-|t|) ≠ 0 := (Real.exp_pos _).ne'
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [Real.sign_of_neg hneg]; field_simp [hexp]
  · rw [Real.sign_of_pos hpos]; field_simp [hexp]

/-- Supremum and infimum bounds $c^* = -1$ and $s^* = 1$ for the Laplace location quotient. -/
theorem laplace_location_quotient_sup_inf :
    sSup ((fun t ↦ -afcLocationQuotient (TauCeti.Probability.laplacePDFReal 0 1)
      (fun u ↦ -(1 / 2) * Real.sign u * Real.exp (-|u|)) t) ''
      {t : ℝ | 0 < -(1 / 2) * Real.sign t * Real.exp (-|t|)}) = -1 ∧
    sInf ((fun t ↦ -afcLocationQuotient (TauCeti.Probability.laplacePDFReal 0 1)
      (fun u ↦ -(1 / 2) * Real.sign u * Real.exp (-|u|)) t) ''
      {t : ℝ | -(1 / 2) * Real.sign t * Real.exp (-|t|) < 0}) = 1 := by
  have hpos_set : {t : ℝ | 0 < -(1 / 2) * Real.sign t * Real.exp (-|t|)} = Set.Iio 0 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    rw [mul_pos_iff_of_pos_right (Real.exp_pos _)]
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · simp [Real.sign_of_neg hlt, hlt]
    · simp
    · simp [Real.sign_of_pos hgt, not_lt.mpr hgt.le]
  have hneg_set : {t : ℝ | -(1 / 2) * Real.sign t * Real.exp (-|t|) < 0} = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    rw [mul_neg_iff]
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · simp [Real.sign_of_neg hlt, not_lt.mpr hlt.le, (Real.exp_pos _).not_gt]
    · simp
    · simp [Real.sign_of_pos hgt, hgt, Real.exp_pos]
  rw [hpos_set, hneg_set]
  refine ⟨?_, ?_⟩
  · have himg :
        (fun t ↦ -afcLocationQuotient (TauCeti.Probability.laplacePDFReal 0 1)
          (fun u ↦ -(1 / 2) * Real.sign u * Real.exp (-|u|)) t) '' Set.Iio 0 = {-1} := by
      ext y
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, ht, rfl⟩; rw [neg_afcLocationQuotient_laplace ht.ne, Real.sign_of_neg ht]
      · rintro rfl; exact ⟨-1, by norm_num, by rw [neg_afcLocationQuotient_laplace (by norm_num),
          Real.sign_of_neg (by norm_num)]⟩
    rw [himg, csSup_singleton]
  · have himg :
        (fun t ↦ -afcLocationQuotient (TauCeti.Probability.laplacePDFReal 0 1)
          (fun u ↦ -(1 / 2) * Real.sign u * Real.exp (-|u|)) t) '' Set.Ioi 0 = {1} := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, ht, rfl⟩; rw [neg_afcLocationQuotient_laplace ht.ne', Real.sign_of_pos ht]
      · rintro rfl; exact ⟨1, zero_lt_one, by rw [neg_afcLocationQuotient_laplace one_ne_zero,
          Real.sign_of_pos zero_lt_one]⟩
    rw [himg, csInf_singleton]

/-- Marginal mean $E(Y) = \gamma$ and variance $\mathrm{Var}(Y) = 2\beta^2$
for $Y \sim \mathrm{Laplace}(\gamma, \beta)$ with $\beta > 0$. -/
theorem laplaceMeasure_mean_and_variance {γ β : ℝ} (hβ : 0 < β) :
    (∫ y : ℝ, y ∂TauCeti.Probability.laplaceMeasure γ β = γ) ∧
    variance id (TauCeti.Probability.laplaceMeasure γ β) = 2 * β ^ 2 :=
  ⟨TauCeti.Probability.integral_id_laplaceMeasure hβ γ,
   TauCeti.Probability.variance_id_laplaceMeasure hβ γ⟩

/-- Closed-form Pearson correlation of the Weibull-Laplace model. -/
@[expose] noncomputable def weibullLaplaceCorr (s lam τ : ℝ) : ℝ :=
  s * (1 / Real.sqrt 2) * (τ ^ lam * weibullCorrFactor lam)

/-- Function-level unfolding lemma for `weibullLaplaceCorr`. -/
theorem weibullLaplaceCorr_def :
    weibullLaplaceCorr = fun s lam τ ↦
      s * (1 / Real.sqrt 2) * (τ ^ lam * weibullCorrFactor lam) := rfl

/-- Pointwise evaluation lemma for `weibullLaplaceCorr`. -/
@[simp]
theorem weibullLaplaceCorr_apply (s lam τ : ℝ) :
    weibullLaplaceCorr s lam τ =
      s * (1 / Real.sqrt 2) * (τ ^ lam * weibullCorrFactor lam) := rfl

/-- Closed-form correlation identity for the Weibull-Laplace model (`eq: rho laplace`). -/
theorem weibullLaplaceCorr_eq_ratio
    {α β lam s τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) :
    (s * (β * τ ^ lam / (α * lam)) * Real.Gamma (1 + 1 / lam)) /
      (Real.sqrt ((1 / α ^ 2) * (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2)) *
        Real.sqrt (2 * β ^ 2)) =
      weibullLaplaceCorr s lam τ := by
  rw [sqrt_weibull_var_mul_scale hα]
  have hsqY : Real.sqrt (2 * β ^ 2) = Real.sqrt 2 * β := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hβ.le]
  rw [hsqY, weibullLaplaceCorr_apply, weibullCorrFactor_apply]
  have hsqrtX : Real.sqrt (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (gamma_weibull_var_factor_pos hlam)).ne'
  have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hα.ne', hβ.ne', hlam.ne', hsqrtX, hsqrt2]

/-- Signed correlation ranges $\pm [0, 1/\sqrt{2}]$ for the Weibull-Laplace model. -/
theorem weibullLaplaceCorr_bounds
    {lam τ : ℝ} (hlam : 0 < lam) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    weibullLaplaceCorr 1 lam τ ∈ Set.Icc 0 (1 / Real.sqrt 2) ∧
    weibullLaplaceCorr (-1) lam τ ∈ Set.Icc (-(1 / Real.sqrt 2)) 0 ∧
    weibullLaplaceCorr 1 1 1 = 1 / Real.sqrt 2 ∧
    weibullLaplaceCorr (-1) 1 1 = -(1 / Real.sqrt 2) := by
  have hb := corr_bounds_of_const_pos (by positivity : 0 < 1 / Real.sqrt 2) hlam hτ
  refine ⟨hb.1, hb.2, ?_, ?_⟩
  · rw [weibullLaplaceCorr_apply, weibullCorrFactor_one]; norm_num
  · rw [weibullLaplaceCorr_apply, weibullCorrFactor_one]; norm_num

/-! ## Subsection 2.4: Weibull-Cauchy Model -/

/-- Cauchy survival function
$\bar{F}_1((y - \gamma)/\beta) =
\frac{1}{2} - \frac{1}{\pi}\arctan\left(\frac{y - \gamma}{\beta}\right)$
for $\beta > 0$. -/
theorem survivalFun_cauchyMeasure_eq {γ β y : ℝ} (hβ : 0 < β) :
    survivalFun (ProbabilityTheory.cauchyMeasure γ ⟨β, hβ.le⟩) y =
      1 / 2 - (1 / Real.pi) * Real.arctan ((y - γ) / β) := by
  let b : ℝ≥0 := ⟨β, hβ.le⟩
  have hb : b ≠ 0 := ne_of_apply_ne Subtype.val hβ.ne'
  change survivalFun (ProbabilityTheory.cauchyMeasure γ b) y = _
  rw [survivalFun_def, TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero γ hb y]
  have hb_val : (b : ℝ) = β := rfl
  rw [hb_val]
  ring

/-- Derivative of the standard Cauchy density: $f_1'(t) = -\frac{2t}{\pi (t^2 + 1)^2}$. -/
theorem hasDerivAt_cauchyPDFReal_zero_one (t : ℝ) :
    HasDerivAt (ProbabilityTheory.cauchyPDFReal 0 1)
      (-(2 * t) / (Real.pi * (t ^ 2 + 1) ^ 2)) t := by
  have heq : ProbabilityTheory.cauchyPDFReal 0 1 =
      fun u : ℝ ↦ (Real.pi * (u ^ 2 + 1))⁻¹ := by
    ext u
    simp only [ProbabilityTheory.cauchyPDFReal_def, sub_zero, NNReal.coe_one, one_pow]
    have hden : u ^ 2 + 1 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hden]
  rw [heq]
  have hden : Real.pi * (t ^ 2 + 1) ≠ 0 := by positivity
  have hquad : HasDerivAt (fun u : ℝ ↦ Real.pi * (u ^ 2 + 1)) (Real.pi * (2 * t)) t := by
    simpa using (((hasDerivAt_id t).pow 2).add_const (1 : ℝ)).const_mul Real.pi
  convert hquad.inv hden using 1
  field_simp [Real.pi_ne_zero, hden]

/-- Negative location quotient $-Q(t) = (t^2 + 1) / (2t)$ for the standard Cauchy density. -/
theorem neg_afcLocationQuotient_cauchy {t : ℝ} (ht : t ≠ 0) :
    -afcLocationQuotient (ProbabilityTheory.cauchyPDFReal 0 1)
      (fun u ↦ -(2 * u) / (Real.pi * (u ^ 2 + 1) ^ 2)) t =
      (t ^ 2 + 1) / (2 * t) := by
  rw [afcLocationQuotient_apply]
  have hden : t ^ 2 + 1 ≠ 0 := by positivity
  have hpdf : ProbabilityTheory.cauchyPDFReal 0 1 t = (Real.pi * (t ^ 2 + 1))⁻¹ := by
    simp only [ProbabilityTheory.cauchyPDFReal_def, sub_zero, NNReal.coe_one, one_pow]
    field_simp [Real.pi_ne_zero, hden]
  rw [hpdf]
  field_simp [Real.pi_ne_zero, ht, hden]

/-- Global extrema $c^* = -1$ (at $t = -1$) and $s^* = 1$ (at $t = 1$) for the Cauchy quotient. -/
theorem cauchy_location_quotient_sup_inf :
    sSup ((fun t ↦ -afcLocationQuotient (ProbabilityTheory.cauchyPDFReal 0 1)
      (fun u ↦ -(2 * u) / (Real.pi * (u ^ 2 + 1) ^ 2)) t) ''
      {t : ℝ | 0 < -(2 * t) / (Real.pi * (t ^ 2 + 1) ^ 2)}) = -1 ∧
    sInf ((fun t ↦ -afcLocationQuotient (ProbabilityTheory.cauchyPDFReal 0 1)
      (fun u ↦ -(2 * u) / (Real.pi * (u ^ 2 + 1) ^ 2)) t) ''
      {t : ℝ | -(2 * t) / (Real.pi * (t ^ 2 + 1) ^ 2) < 0}) = 1 := by
  have hpos_set : {t : ℝ | 0 < -(2 * t) / (Real.pi * (t ^ 2 + 1) ^ 2)} = Set.Iio 0 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    rw [div_pos_iff_of_pos_right (by positivity)]
    constructor <;> intro h <;> linarith
  have hneg_set : {t : ℝ | -(2 * t) / (Real.pi * (t ^ 2 + 1) ^ 2) < 0} = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    have hden : 0 < Real.pi * (t ^ 2 + 1) ^ 2 := by positivity
    rw [div_neg_iff]
    refine ⟨?_, fun ht ↦ Or.inr ⟨by linarith, hden⟩⟩
    rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
  rw [hpos_set, hneg_set]
  refine ⟨?_, ?_⟩
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.nonempty_Iio.image _) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_Iio] at ht
      dsimp only
      rw [neg_afcLocationQuotient_cauchy ht.ne, div_le_iff_of_neg (by linarith)]
      nlinarith [sq_nonneg (t + 1)]
    · intro w hw
      refine ⟨_, ⟨-1, by norm_num, rfl⟩, ?_⟩
      dsimp only
      rw [neg_afcLocationQuotient_cauchy (by norm_num)]
      linarith
  · refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (Set.nonempty_Ioi.image _) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_Ioi] at ht
      dsimp only
      rw [neg_afcLocationQuotient_cauchy ht.ne', le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (t - 1)]
    · intro w hw
      refine ⟨_, ⟨1, zero_lt_one, rfl⟩, ?_⟩
      dsimp only
      rw [neg_afcLocationQuotient_cauchy one_ne_zero]
      linarith

/-- Non-existence of the first moment for $Y \sim \mathrm{Cauchy}(\gamma, \beta)$
with $\beta > 0$. -/
theorem not_integrable_id_cauchyMeasure_pos {γ β : ℝ} (hβ : 0 < β) :
    ¬ Integrable id (ProbabilityTheory.cauchyMeasure γ ⟨β, hβ.le⟩) :=
  TauCeti.Probability.not_integrable_id_cauchyMeasure γ (ne_of_apply_ne Subtype.val hβ.ne')

/-! ## Subsection 2.5: Weibull-Normal Model -/

/-- Normal survival function
$\bar{F}_1((y - \gamma)/\beta) =
\frac{1}{2}\left(1 - \mathrm{erf}\left(\frac{y - \gamma}{\beta\sqrt{2}}\right)\right)$
for $\beta > 0$. -/
theorem survivalFun_gaussianReal_eq {γ β y : ℝ} (hβ : 0 < β) :
    survivalFun (ProbabilityTheory.gaussianReal γ ⟨β ^ 2, sq_nonneg β⟩) y =
      (1 / 2) * (1 - TauCeti.Real.erf ((y - γ) / (β * Real.sqrt 2))) := by
  let v : ℝ≥0 := ⟨β ^ 2, sq_nonneg β⟩
  have hv : v ≠ 0 := ne_of_apply_ne Subtype.val (sq_pos_of_pos hβ).ne'
  change survivalFun (ProbabilityTheory.gaussianReal γ v) y = _
  rw [survivalFun_def, TauCeti.Probability.cdf_gaussianReal_eq γ hv y]
  have hsqrt : Real.sqrt (2 * β ^ 2) = β * Real.sqrt 2 := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hβ.le, mul_comm]
  have hv_val : (v : ℝ) = β ^ 2 := rfl
  rw [hv_val, hsqrt]
  ring

/-- Derivative of the standard normal density:
$f_1'(t) = -\frac{t e^{-t^2 / 2}}{\sqrt{2\pi}}$. -/
theorem hasDerivAt_gaussianPDFReal_zero_one (t : ℝ) :
    HasDerivAt (ProbabilityTheory.gaussianPDFReal 0 1)
      (-(t * Real.exp (-(t ^ 2 / 2))) / Real.sqrt (2 * Real.pi)) t := by
  have heq : ProbabilityTheory.gaussianPDFReal 0 1 =
      fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by
    ext u
    simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    ring_nf
  rw [heq]
  have hd : HasDerivAt (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)))
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(t ^ 2 / 2)) * -((2 * t) / 2))) t := by
    simpa using (((((hasDerivAt_id t).pow 2).div_const 2).neg).exp).const_mul _
  convert hd using 1
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hsqrt]

/-- Negative location quotient $-Q(t) = 1 / t$ for the standard normal density at $t \ne 0$. -/
theorem neg_afcLocationQuotient_gaussian {t : ℝ} (ht : t ≠ 0) :
    -afcLocationQuotient (ProbabilityTheory.gaussianPDFReal 0 1)
      (fun u ↦ -(u * Real.exp (-(u ^ 2 / 2))) / Real.sqrt (2 * Real.pi)) t = 1 / t := by
  rw [afcLocationQuotient_apply]
  have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 t =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
    simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    ring_nf
  rw [hpdf]
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hexp : Real.exp (-(t ^ 2 / 2)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [ht, hsqrt, hexp]

/-- Supremum and infimum bounds $c^* = 0$ and $s^* = 0$ for the normal location quotient. -/
theorem gaussian_location_quotient_sup_inf :
    sSup ((fun t ↦ -afcLocationQuotient (ProbabilityTheory.gaussianPDFReal 0 1)
      (fun u ↦ -(u * Real.exp (-(u ^ 2 / 2))) / Real.sqrt (2 * Real.pi)) t) ''
      {t : ℝ | 0 < -(t * Real.exp (-(t ^ 2 / 2))) / Real.sqrt (2 * Real.pi)}) = 0 ∧
    sInf ((fun t ↦ -afcLocationQuotient (ProbabilityTheory.gaussianPDFReal 0 1)
      (fun u ↦ -(u * Real.exp (-(u ^ 2 / 2))) / Real.sqrt (2 * Real.pi)) t) ''
      {t : ℝ | -(t * Real.exp (-(t ^ 2 / 2))) / Real.sqrt (2 * Real.pi) < 0}) = 0 := by
  have hpos_set : {t : ℝ | 0 < -(t * Real.exp (-(t ^ 2 / 2))) / Real.sqrt (2 * Real.pi)} =
      Set.Iio 0 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    rw [div_pos_iff_of_pos_right (by positivity), Left.neg_pos_iff, mul_neg_iff]
    refine ⟨?_, fun ht ↦ Or.inr ⟨ht, Real.exp_pos _⟩⟩
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith [Real.exp_pos (-(t ^ 2 / 2))]
    · exact h
  have hneg_set : {t : ℝ | -(t * Real.exp (-(t ^ 2 / 2))) / Real.sqrt (2 * Real.pi) < 0} =
      Set.Ioi 0 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    have hden : 0 < Real.sqrt (2 * Real.pi) := by positivity
    rw [div_neg_iff]
    refine ⟨?_, fun ht ↦ Or.inr ⟨Left.neg_neg_iff.mpr (mul_pos ht (Real.exp_pos _)), hden⟩⟩
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · rw [Left.neg_neg_iff, mul_pos_iff_of_pos_right (Real.exp_pos _)] at h1; exact h1
  rw [hpos_set, hneg_set]
  refine ⟨?_, ?_⟩
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.nonempty_Iio.image _) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_Iio] at ht
      dsimp only
      rw [neg_afcLocationQuotient_gaussian ht.ne]
      exact (div_neg_of_pos_of_neg zero_lt_one ht).le
    · intro w hw
      refine ⟨_, ⟨1 / (w / 2), div_neg_of_pos_of_neg zero_lt_one (by linarith), rfl⟩, ?_⟩
      dsimp only
      rw [neg_afcLocationQuotient_gaussian (div_ne_zero one_ne_zero (by linarith)),
        one_div_one_div]
      linarith
  · refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (Set.nonempty_Ioi.image _) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_Ioi] at ht
      dsimp only
      rw [neg_afcLocationQuotient_gaussian ht.ne']
      exact (div_pos zero_lt_one ht).le
    · intro w hw
      refine ⟨_, ⟨1 / (w / 2), div_pos zero_lt_one (by linarith), rfl⟩, ?_⟩
      dsimp only
      rw [neg_afcLocationQuotient_gaussian (div_ne_zero one_ne_zero (by linarith)),
        one_div_one_div]
      linarith

private lemma scale_sSup_eq_zero_of_le_zero {S : Set ℝ} {c : ℝ}
    (hne : S.Nonempty) (hc : 0 ≤ c) (hle : ∀ z ∈ S, z ≤ 0) (hsup : sSup S = 0) :
    sSup ((fun z : ℝ ↦ z * c) '' S) = 0 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (hne.image _) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact mul_nonpos_of_nonpos_of_nonneg (hle z hz) hc
  · intro w hw
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · obtain ⟨z, hz⟩ := hne
      exact ⟨_, ⟨z, hz, rfl⟩, by simpa using hw⟩
    · obtain ⟨z, hz, hzw⟩ :=
        exists_lt_of_lt_csSup hne (hsup.symm ▸ div_neg_of_neg_of_pos hw hcpos)
      exact ⟨z * c, ⟨z, hz, rfl⟩, (div_lt_iff₀ hcpos).mp hzw⟩

private lemma scale_sInf_eq_zero_of_nonneg {S : Set ℝ} {c : ℝ}
    (hne : S.Nonempty) (hc : 0 ≤ c) (hge : ∀ z ∈ S, 0 ≤ z) (hinf : sInf S = 0) :
    sInf ((fun z : ℝ ↦ z * c) '' S) = 0 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (hne.image _) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact mul_nonneg (hge z hz) hc
  · intro w hw
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · obtain ⟨z, hz⟩ := hne
      exact ⟨_, ⟨z, hz, rfl⟩, by simpa using hw⟩
    · obtain ⟨z, hz, hzw⟩ := exists_lt_of_csInf_lt hne (hinf.symm ▸ div_pos hw hcpos)
      exact ⟨z * c, ⟨z, hz, rfl⟩, (lt_div_iff₀ hcpos).mp hzw⟩

/-- **Weibull-Normal degeneracy**: admissibility of the mixed partial derivative with standard
normal conditional survival forces $0 \le \mu'(x) \le 0$, hence $\mu'(x) = 0$ for all $x > 0$. -/
theorem weibullNormal_deriv_location_eq_zero
    {S₀ f₀ : ℝ → ℝ} {β μ' x : ℝ} (hS₀ : 0 < S₀ x) (hβ : 0 < β)
    (hall : ∀ t : ℝ,
      0 ≤ f₀ x * ProbabilityTheory.gaussianPDFReal 0 1 t / β +
        (S₀ x / β ^ 2) *
          ((-(t * Real.exp (-(t ^ 2 / 2))) / Real.sqrt (2 * Real.pi)) * μ')) :
    μ' = 0 := by
  let f₁' : ℝ → ℝ := fun u ↦ -(u * Real.exp (-(u ^ 2 / 2))) / Real.sqrt (2 * Real.pi)
  let Qneg : ℝ → ℝ := fun t ↦ -afcLocationQuotient (ProbabilityTheory.gaussianPDFReal 0 1) f₁' t
  have hpos_ne : {t : ℝ | 0 < f₁' t}.Nonempty := by
    refine ⟨-1, ?_⟩
    simp only [Set.mem_ofPred_eq]
    dsimp only [f₁']
    simp only [neg_one_mul, neg_neg]
    positivity
  have hneg_ne : {t : ℝ | f₁' t < 0}.Nonempty := by
    refine ⟨1, ?_⟩
    simp only [Set.mem_ofPred_eq]
    dsimp only [f₁']
    rw [neg_div, Left.neg_neg_iff]
    positivity
  have hf₀ : 0 ≤ f₀ x := by
    have h0 := hall 0
    have hpdf0 : 0 < ProbabilityTheory.gaussianPDFReal 0 1 0 := by
      simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      positivity
    simp only [zero_mul, neg_zero, zero_div] at h0
    by_contra hlt
    push Not at hlt
    have : f₀ x * ProbabilityTheory.gaussianPDFReal 0 1 0 / β < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlt hpdf0) hβ
    linarith
  have hfac : 0 ≤ (f₀ x / S₀ x) * β := mul_nonneg (div_nonneg hf₀ hS₀.le) hβ.le
  have hbounds := afc_constScale_sSup_le_and_le_sInf hS₀ hβ hpos_ne hneg_ne hall
  have hsup_le : ∀ z ∈ Qneg '' {t : ℝ | 0 < f₁' t}, z ≤ 0 := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq] at ht
    dsimp only [Qneg, f₁'] at ht ⊢
    rw [div_pos_iff_of_pos_right (by positivity), Left.neg_pos_iff, mul_neg_iff] at ht
    have htneg : t < 0 := ht.elim (fun h ↦ by linarith [Real.exp_pos (-(t ^ 2 / 2))]) (fun h ↦ h.1)
    rw [neg_afcLocationQuotient_gaussian htneg.ne]
    exact (div_neg_of_pos_of_neg zero_lt_one htneg).le
  have hinf_ge : ∀ z ∈ Qneg '' {t : ℝ | f₁' t < 0}, 0 ≤ z := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq] at ht
    dsimp only [Qneg, f₁'] at ht ⊢
    have hden : 0 < Real.sqrt (2 * Real.pi) := by positivity
    rw [div_neg_iff] at ht
    have htpos : 0 < t := by
      rcases ht with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · rw [Left.neg_neg_iff, mul_pos_iff_of_pos_right (Real.exp_pos _)] at h1; exact h1
    rw [neg_afcLocationQuotient_gaussian htpos.ne']
    exact (div_pos zero_lt_one htpos).le
  have himg1 : ((fun t ↦ Qneg t * (f₀ x / S₀ x) * β) '' {t : ℝ | 0 < f₁' t}) =
      (fun z ↦ z * ((f₀ x / S₀ x) * β)) '' (Qneg '' {t : ℝ | 0 < f₁' t}) := by
    ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor <;> rintro ⟨t, ht, rfl⟩ <;> exact ⟨t, ht, by ring⟩
  have himg2 : ((fun t ↦ Qneg t * (f₀ x / S₀ x) * β) '' {t : ℝ | f₁' t < 0}) =
      (fun z ↦ z * ((f₀ x / S₀ x) * β)) '' (Qneg '' {t : ℝ | f₁' t < 0}) := by
    ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor <;> rintro ⟨t, ht, rfl⟩ <;> exact ⟨t, ht, by ring⟩
  have hc : sSup ((fun t ↦ Qneg t * (f₀ x / S₀ x) * β) '' {t : ℝ | 0 < f₁' t}) = 0 := by
    rw [himg1]
    exact scale_sSup_eq_zero_of_le_zero (hpos_ne.image _) hfac hsup_le
      gaussian_location_quotient_sup_inf.1
  have hs : sInf ((fun t ↦ Qneg t * (f₀ x / S₀ x) * β) '' {t : ℝ | f₁' t < 0}) = 0 := by
    rw [himg2]
    exact scale_sInf_eq_zero_of_nonneg (hneg_ne.image _) hfac hinf_ge
      gaussian_location_quotient_sup_inf.2
  have h1 : sSup ((fun t ↦ Qneg t * (f₀ x / S₀ x) * β) '' {t : ℝ | 0 < f₁' t}) ≤ μ' := hbounds.1
  have h2 : μ' ≤ sInf ((fun t ↦ Qneg t * (f₀ x / S₀ x) * β) '' {t : ℝ | f₁' t < 0}) := hbounds.2
  rw [hc] at h1
  rw [hs] at h2
  exact le_antisymm h2 h1

/-- **Weibull-Normal independence theorem**: when $\mu'(x) = 0$ for all $x > 0$ and $\mu$ is
right-continuous at $0$, $\mu(x) = \mu(0)$ is constant on $(0, \infty)$ and $X \perp Y$ with
$\mathrm{Cov}(X, Y) = 0$. -/
theorem weibullNormal_indep_and_covariance_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω)
    {S₀ μ μ' : ℝ → ℝ} {β : ℝ}
    (hjoint : ∀ x > 0, ∀ y,
      P.real {ω | x < X ω ∧ y < Y ω} =
        S₀ x * survivalFun (ProbabilityTheory.gaussianReal 0 1) ((y - μ x) / β))
    (hmargX : ∀ x > 0, survivalFun (P.map X) x = S₀ x)
    (hmargY : ∀ y,
      survivalFun (P.map Y) y = survivalFun (ProbabilityTheory.gaussianReal 0 1) ((y - μ 0) / β))
    (hμ_cont : ContinuousWithinAt μ (Set.Ici 0) 0)
    (hμ_deriv : ∀ x > 0, HasDerivAt μ (μ' x) x)
    (hμ'_zero : ∀ x > 0, μ' x = 0) :
    (∀ x > 0, μ x = μ 0) ∧ X ⟂ᵢ[P] Y ∧ cov[X, Y; P] = 0 := by
  have h_anti : AntitoneOn μ (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ hμ_cont)
        (fun h ↦ (hμ_deriv x h).continuousAt.continuousWithinAt))
      (fun x hx ↦ by
        rw [interior_Ici] at hx; exact (hμ_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [interior_Ici] at hx; rw [(hμ_deriv x hx).deriv, hμ'_zero x hx])
  have h_mono : MonotoneOn μ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ hμ_cont)
        (fun h ↦ (hμ_deriv x h).continuousAt.continuousWithinAt))
      (fun x hx ↦ by
        rw [interior_Ici] at hx; exact (hμ_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [interior_Ici] at hx; rw [(hμ_deriv x hx).deriv, hμ'_zero x hx])
  have hμ_const : ∀ x > 0, μ x = μ 0 := fun x hx ↦
    le_antisymm
      (h_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx.le)
      (h_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx.le)
  exact ⟨hμ_const,
    afc_indep_and_covariance_eq_zero_of_const_location hX hY hX_pos hjoint hmargX hmargY hμ_const⟩

end Papers.arxiv_2511_17463

end
