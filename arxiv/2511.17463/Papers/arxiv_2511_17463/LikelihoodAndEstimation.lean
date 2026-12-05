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

public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_17463.GeneralModel
import Papers.arxiv_2511_17463.GeneralTheorems

/-!
# Joint Densities, Log-Likelihoods, Metropolis-Hastings, and Method of Moments

This module formalizes Appendices B, C, and D of Jared N. Lakhani, *Extending the Accelerated
Failure Conditionals Model to Location-Scale Families* (`arXiv:2511.17463v1`), under standard
Lean axioms:

1. **Appendix B (Joint densities and log-likelihoods)**: closed-form bivariate densities and
   log-likelihoods for the Weibull-Logistic, Weibull-Gumbel, Weibull-Laplace, and Weibull-Cauchy
   accelerated failure conditionals models, verified by mixed partial differentiation of the
   joint survival functions and logarithmic expansion.
2. **Appendix C (Metropolis-Hastings sampler)**: independence proposal kernel, acceptance ratio
   in linear and logarithmic form, Markov transition step, exponential-logarithm equivalence,
   and detailed balance with respect to the target joint density.
3. **Appendix D (Method of moment estimators)**: sample moments and closed-form estimators for
   the dependence scale $\tau$ and conditional location-scale parameters $(\gamma, \beta)$ across
   the Logistic, Gumbel, and Laplace specifications, together with their moment-matching
   identities.
4. **Non-vacuity and source discrepancy witnesses**: joint parameter admissibility at the
   simulation benchmark and counterexamples to two typographical slips in the source manuscript.
-/

public section

namespace Papers.arxiv_2511_17463

/-! ## Survival Functions for the Weibull and Location-Scale Families -/

/-- Weibull survival function $\bar{F}_0(x) = \exp(-(\alpha x)^\lambda)$. -/
@[expose] noncomputable def weibullSurvival (α lam x : ℝ) : ℝ :=
  Real.exp (-((α * x) ^ lam))

/-- Function-level unfolding lemma for `weibullSurvival`. -/
theorem weibullSurvival_def (α lam : ℝ) :
    weibullSurvival α lam = fun x ↦ Real.exp (-((α * x) ^ lam)) :=
  rfl

/-- Pointwise evaluation lemma for `weibullSurvival`. -/
@[simp]
theorem weibullSurvival_apply (α lam x : ℝ) :
    weibullSurvival α lam x = Real.exp (-((α * x) ^ lam)) :=
  rfl

/-- Standard logistic survival function $\bar{F}_1(t) = (1 + e^t)^{-1}$. -/
@[expose] noncomputable def logisticSurvival (t : ℝ) : ℝ :=
  1 / (1 + Real.exp t)

/-- Function-level unfolding lemma for `logisticSurvival`. -/
theorem logisticSurvival_def :
    logisticSurvival = fun t ↦ 1 / (1 + Real.exp t) :=
  rfl

/-- Pointwise evaluation lemma for `logisticSurvival`. -/
@[simp]
theorem logisticSurvival_apply (t : ℝ) :
    logisticSurvival t = 1 / (1 + Real.exp t) :=
  rfl

/-- Standard Gumbel survival function $\bar{F}_1(t) = 1 - \exp(-\exp(-t))$. -/
@[expose] noncomputable def gumbelSurvival (t : ℝ) : ℝ :=
  1 - Real.exp (-Real.exp (-t))

/-- Function-level unfolding lemma for `gumbelSurvival`. -/
theorem gumbelSurvival_def :
    gumbelSurvival = fun t ↦ 1 - Real.exp (-Real.exp (-t)) :=
  rfl

/-- Pointwise evaluation lemma for `gumbelSurvival`. -/
@[simp]
theorem gumbelSurvival_apply (t : ℝ) :
    gumbelSurvival t = 1 - Real.exp (-Real.exp (-t)) :=
  rfl

/-- Standard Laplace survival function
$\bar{F}_1(t) = \frac{1}{2} - \frac{1}{2}\mathrm{sgn}(t)(1 - e^{-|t|})$. -/
@[expose] noncomputable def laplaceSurvival (t : ℝ) : ℝ :=
  1 / 2 - (1 / 2) * Real.sign t * (1 - Real.exp (-|t|))

/-- Function-level unfolding lemma for `laplaceSurvival`. -/
theorem laplaceSurvival_def :
    laplaceSurvival = fun t ↦ 1 / 2 - (1 / 2) * Real.sign t * (1 - Real.exp (-|t|)) :=
  rfl

/-- Pointwise evaluation lemma for `laplaceSurvival`. -/
@[simp]
theorem laplaceSurvival_apply (t : ℝ) :
    laplaceSurvival t = 1 / 2 - (1 / 2) * Real.sign t * (1 - Real.exp (-|t|)) :=
  rfl

/-- Standard Cauchy survival function $\bar{F}_1(t) = \frac{1}{2} - \frac{1}{\pi}\arctan(t)$. -/
@[expose] noncomputable def cauchySurvival (t : ℝ) : ℝ :=
  1 / 2 - (1 / Real.pi) * Real.arctan t

/-- Function-level unfolding lemma for `cauchySurvival`. -/
theorem cauchySurvival_def :
    cauchySurvival = fun t ↦ 1 / 2 - (1 / Real.pi) * Real.arctan t :=
  rfl

/-- Pointwise evaluation lemma for `cauchySurvival`. -/
@[simp]
theorem cauchySurvival_apply (t : ℝ) :
    cauchySurvival t = 1 / 2 - (1 / Real.pi) * Real.arctan t :=
  rfl

private lemma hasDerivAt_weibullSurvival
    {α lam x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (weibullSurvival α lam)
      (-((α ^ lam * lam * x ^ lam) / x) * weibullSurvival α lam x) x := by
  have hlin : HasDerivAt (fun x ↦ α * x) α x := by
    simpa using (hasDerivAt_id x).const_mul α
  have hpow : HasDerivAt (fun x ↦ (α * x) ^ lam) (α * lam * (α * x) ^ (lam - 1)) x :=
    hlin.rpow_const (p := lam) (Or.inl (mul_pos hα hx).ne')
  have hexp : HasDerivAt (fun x ↦ Real.exp (-((α * x) ^ lam)))
      (Real.exp (-((α * x) ^ lam)) * -(α * lam * (α * x) ^ (lam - 1))) x :=
    hpow.neg.exp
  convert hexp using 1
  · rfl
  · have hax : 0 < α * x := mul_pos hα hx
    have hrpow : (α * x) ^ (lam - 1) * (α * x) = α ^ lam * x ^ lam := by
      calc (α * x) ^ (lam - 1) * (α * x)
          = (α * x) ^ (lam - 1) * (α * x) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (α * x) ^ (lam - 1 + 1) := (Real.rpow_add hax (lam - 1) 1).symm
        _ = (α * x) ^ lam := by ring_nf
        _ = α ^ lam * x ^ lam := Real.mul_rpow hα.le hx.le
    rw [weibullSurvival_apply]
    calc -((α ^ lam * lam * x ^ lam) / x) * Real.exp (-((α * x) ^ lam))
        = -(lam * ((α * x) ^ (lam - 1) * (α * x)) / x) * Real.exp (-((α * x) ^ lam)) := by
            rw [hrpow]; ring
      _ = Real.exp (-((α * x) ^ lam)) * -(α * lam * (α * x) ^ (lam - 1)) := by
            field_simp [hx.ne']

/-! ## Appendix B: Joint Densities and Log-Likelihoods -/

/-! ### B.1 Weibull-Logistic -/

/-- Closed-form joint density $f_{X,Y}(x, y)$ of the Weibull-Logistic AFC model. -/
@[expose] noncomputable def weibullLogisticJointDensity
    (α β lam : ℝ) (μ μ' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ((α ^ lam * β * lam * x ^ lam * Real.exp (y / β) +
      α ^ lam * β * lam * x ^ lam * Real.exp (μ x / β) -
      x * Real.exp (y / β) * μ' x +
      x * Real.exp (μ x / β) * μ' x) *
    Real.exp (-α ^ lam * x ^ lam + y / β + μ x / β)) /
  (β ^ 2 * x *
    (Real.exp (3 * y / β) +
      3 * Real.exp ((y + 2 * μ x) / β) +
      3 * Real.exp ((2 * y + μ x) / β) +
      Real.exp (3 * μ x / β)))

/-- Pointwise evaluation lemma for `weibullLogisticJointDensity`. -/
@[simp]
theorem weibullLogisticJointDensity_apply
    (α β lam : ℝ) (μ μ' : ℝ → ℝ) (x y : ℝ) :
    weibullLogisticJointDensity α β lam μ μ' x y =
      ((α ^ lam * β * lam * x ^ lam * Real.exp (y / β) +
          α ^ lam * β * lam * x ^ lam * Real.exp (μ x / β) -
          x * Real.exp (y / β) * μ' x +
          x * Real.exp (μ x / β) * μ' x) *
        Real.exp (-α ^ lam * x ^ lam + y / β + μ x / β)) /
      (β ^ 2 * x *
        (Real.exp (3 * y / β) +
          3 * Real.exp ((y + 2 * μ x) / β) +
          3 * Real.exp ((2 * y + μ x) / β) +
          Real.exp (3 * μ x / β))) :=
  rfl

/-- Log-likelihood $\ell(\alpha, \beta, \gamma, \lambda, \tau)$ of the Weibull-Logistic AFC model
for an $n$-sample $(x_i, y_i)_{i=1}^n$. -/
noncomputable def weibullLogisticLogLik
    (n : ℕ) (x y : Fin n → ℝ) (α β lam : ℝ) (μ μ' : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n,
    (Real.log
        (α ^ lam * β * lam * x i ^ lam * (Real.exp (y i / β) + Real.exp (μ (x i) / β)) +
          x i * μ' (x i) * (-Real.exp (y i / β) + Real.exp (μ (x i) / β))) -
      α ^ lam * x i ^ lam +
      y i / β +
      μ (x i) / β -
      2 * Real.log β -
      Real.log (x i) -
      3 * Real.log (Real.exp (y i / β) + Real.exp (μ (x i) / β)))

private lemma logistic_denom_cube (β y m : ℝ) :
    Real.exp (3 * y / β) +
      3 * Real.exp ((y + 2 * m) / β) +
      3 * Real.exp ((2 * y + m) / β) +
      Real.exp (3 * m / β) =
    (Real.exp (y / β) + Real.exp (m / β)) ^ 3 := by
  have h1 : Real.exp (3 * y / β) = Real.exp (y / β) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp ((y + 2 * m) / β) = Real.exp (y / β) * Real.exp (m / β) ^ 2 := by
    have hsplit : (y + 2 * m) / β = y / β + 2 * (m / β) := by ring
    rw [hsplit, Real.exp_add, ← Real.exp_nat_mul]; congr 2
  have h3 : Real.exp ((2 * y + m) / β) = Real.exp (y / β) ^ 2 * Real.exp (m / β) := by
    have hsplit : (2 * y + m) / β = 2 * (y / β) + m / β := by ring
    rw [hsplit, Real.exp_add, ← Real.exp_nat_mul]; congr 2
  have h4 : Real.exp (3 * m / β) = Real.exp (m / β) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h1, h2, h3, h4]; ring

private lemma logistic_y_deriv_eq (β m y : ℝ) (hβ : β ≠ 0) :
    Real.exp ((y - m) / β) / (β * (1 + Real.exp ((y - m) / β)) ^ 2) =
      Real.exp ((y + m) / β) / (β * (Real.exp (y / β) + Real.exp (m / β)) ^ 2) := by
  have hem : Real.exp (m / β) ≠ 0 := Real.exp_ne_zero _
  have h1 : Real.exp ((y + m) / β) = Real.exp ((y - m) / β) * Real.exp (m / β) ^ 2 := by
    have hs : (y + m) / β = (y - m) / β + 2 * (m / β) := by ring
    rw [hs, Real.exp_add, ← Real.exp_nat_mul]; congr 2
  have h2 : Real.exp (y / β) + Real.exp (m / β) =
      (1 + Real.exp ((y - m) / β)) * Real.exp (m / β) := by
    have hs : y / β = (y - m) / β + m / β := by ring
    rw [hs, Real.exp_add]; ring
  rw [h1, h2]
  field_simp [hβ, hem]

/-- Mixed partial derivative verification for the Weibull-Logistic joint survival function:
differentiating `weibullSurvival α lam x * logisticSurvival ((y - μ x) / β)` with respect to `y`
(negated) and then with respect to `x` (negated) yields `weibullLogisticJointDensity`. -/
theorem hasDerivAt_weibullLogisticJointSurvival_xy
    {α β lam x y : ℝ} {μ μ' : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x)
    (hμ : HasDerivAt μ (μ' x) x) :
    HasDerivAt
      (fun x ↦ -(weibullSurvival α lam x *
        (Real.exp ((y - μ x) / β) / (β * (1 + Real.exp ((y - μ x) / β)) ^ 2))))
      (weibullLogisticJointDensity α β lam μ μ' x y) x := by
  have heq :
      (fun x ↦ -(weibullSurvival α lam x *
        (Real.exp ((y - μ x) / β) / (β * (1 + Real.exp ((y - μ x) / β)) ^ 2)))) =
      fun x ↦ -(weibullSurvival α lam x * Real.exp ((y + μ x) / β) /
        (β * (Real.exp (y / β) + Real.exp (μ x / β)) ^ 2)) := by
    ext z; rw [logistic_y_deriv_eq β (μ z) y hβ.ne']; ring
  rw [heq]
  have hS := hasDerivAt_weibullSurvival (lam := lam) hα hx
  have he1 : HasDerivAt (fun x ↦ Real.exp ((y + μ x) / β))
      (Real.exp ((y + μ x) / β) * (μ' x / β)) x := by
    have hlin : HasDerivAt (fun x ↦ (y + μ x) / β) (μ' x / β) x := by
      convert ((hasDerivAt_const x y).add hμ).div_const β using 1
      simp
    exact hlin.exp
  have he2 : HasDerivAt (fun x ↦ Real.exp (μ x / β))
      (Real.exp (μ x / β) * (μ' x / β)) x :=
    (hμ.div_const β).exp
  have hden : HasDerivAt (fun x ↦ β * (Real.exp (y / β) + Real.exp (μ x / β)) ^ 2)
      (β * (2 * (Real.exp (y / β) + Real.exp (μ x / β)) ^ 1 *
        (Real.exp (μ x / β) * (μ' x / β)))) x := by
    have hsum : HasDerivAt (fun x ↦ Real.exp (y / β) + Real.exp (μ x / β))
        (Real.exp (μ x / β) * (μ' x / β)) x := by
      convert (hasDerivAt_const x (Real.exp (y / β))).add he2 using 1
      simp
    exact (hsum.pow 2).const_mul β
  have hden_ne : β * (Real.exp (y / β) + Real.exp (μ x / β)) ^ 2 ≠ 0 :=
    mul_ne_zero hβ.ne' (pow_ne_zero 2 (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')
  have hquot := ((hS.mul he1).div hden hden_ne).neg
  rw [weibullLogisticJointDensity_apply]
  convert hquot using 1
  dsimp only [Pi.mul_apply]
  rw [logistic_denom_cube, weibullSurvival_apply]
  have hpow : -((α * x) ^ lam) = -α ^ lam * x ^ lam := by
    rw [Real.mul_rpow hα.le hx.le]; ring
  have hexp_prod : Real.exp (-α ^ lam * x ^ lam + y / β + μ x / β) =
      Real.exp (-((α * x) ^ lam)) * Real.exp ((y + μ x) / β) := by
    have hs : -α ^ lam * x ^ lam + y / β + μ x / β = -((α * x) ^ lam) + (y + μ x) / β := by
      rw [hpow]; ring
    rw [hs, Real.exp_add]
  have hexp_split : Real.exp ((y + μ x) / β) = Real.exp (y / β) * Real.exp (μ x / β) := by
    have hs : (y + μ x) / β = y / β + μ x / β := by ring
    rw [hs, Real.exp_add]
  rw [hexp_prod, hexp_split]
  have hsum_ne : Real.exp (y / β) + Real.exp (μ x / β) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  field_simp [hβ.ne', hx.ne', hsum_ne]
  ring

/-- Expansion of the sum of log joint densities into `weibullLogisticLogLik`. -/
theorem weibullLogisticLogLik_eq_sum_log
    {n : ℕ} {x y : Fin n → ℝ} {α β lam : ℝ} {μ μ' : ℝ → ℝ}
    (hβ : 0 < β) (hx : ∀ i, 0 < x i)
    (hpos : ∀ i, 0 < weibullLogisticJointDensity α β lam μ μ' (x i) (y i)) :
    weibullLogisticLogLik n x y α β lam μ μ' =
      ∑ i : Fin n, Real.log (weibullLogisticJointDensity α β lam μ μ' (x i) (y i)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden_pos : 0 < β ^ 2 * x i *
      (Real.exp (3 * y i / β) +
        3 * Real.exp ((y i + 2 * μ (x i)) / β) +
        3 * Real.exp ((2 * y i + μ (x i)) / β) +
        Real.exp (3 * μ (x i) / β)) := by
    rw [logistic_denom_cube]
    exact mul_pos (mul_pos (sq_pos_of_pos hβ) (hx i))
      (pow_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) 3)
  have hnum_pos : 0 < α ^ lam * β * lam * x i ^ lam * Real.exp (y i / β) +
      α ^ lam * β * lam * x i ^ lam * Real.exp (μ (x i) / β) -
      x i * Real.exp (y i / β) * μ' (x i) +
      x i * Real.exp (μ (x i) / β) * μ' (x i) := by
    have h1 := (div_pos_iff_of_pos_right hden_pos).mp (hpos i)
    exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp h1
  have hfac_eq :
      α ^ lam * β * lam * x i ^ lam * Real.exp (y i / β) +
        α ^ lam * β * lam * x i ^ lam * Real.exp (μ (x i) / β) -
        x i * Real.exp (y i / β) * μ' (x i) +
        x i * Real.exp (μ (x i) / β) * μ' (x i) =
      α ^ lam * β * lam * x i ^ lam * (Real.exp (y i / β) + Real.exp (μ (x i) / β)) +
        x i * μ' (x i) * (-Real.exp (y i / β) + Real.exp (μ (x i) / β)) := by ring
  rw [weibullLogisticJointDensity_apply,
    Real.log_div (mul_pos hnum_pos (Real.exp_pos _)).ne' hden_pos.ne',
    Real.log_mul hnum_pos.ne' (Real.exp_ne_zero _), Real.log_exp, logistic_denom_cube,
    Real.log_mul (mul_pos (sq_pos_of_pos hβ) (hx i)).ne'
      (pow_ne_zero 3 (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'),
    Real.log_mul (sq_pos_of_pos hβ).ne' (hx i).ne',
    Real.log_pow, Real.log_pow, hfac_eq]
  push_cast
  ring

/-! ### B.2 Weibull-Gumbel -/

/-- Closed-form joint density $f_{X,Y}(x, y)$ of the Weibull-Gumbel AFC model. -/
@[expose] noncomputable def weibullGumbelJointDensity
    (α β lam : ℝ) (μ μ' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ((α ^ lam * β * lam * x ^ lam * Real.exp (y / β) -
      x * Real.exp (y / β) * μ' x +
      x * Real.exp (μ x / β) * μ' x) *
    Real.exp (-α ^ lam * x ^ lam - Real.exp ((-y + μ x) / β) - 2 * y / β + μ x / β)) /
  (β ^ 2 * x)

/-- Pointwise evaluation lemma for `weibullGumbelJointDensity`. -/
@[simp]
theorem weibullGumbelJointDensity_apply
    (α β lam : ℝ) (μ μ' : ℝ → ℝ) (x y : ℝ) :
    weibullGumbelJointDensity α β lam μ μ' x y =
      ((α ^ lam * β * lam * x ^ lam * Real.exp (y / β) -
          x * Real.exp (y / β) * μ' x +
          x * Real.exp (μ x / β) * μ' x) *
        Real.exp (-α ^ lam * x ^ lam - Real.exp ((-y + μ x) / β) - 2 * y / β + μ x / β)) /
      (β ^ 2 * x) :=
  rfl

/-- Log-likelihood $\ell(\alpha, \beta, \gamma, \lambda, \tau)$ of the Weibull-Gumbel AFC model
for an $n$-sample $(x_i, y_i)_{i=1}^n$. -/
noncomputable def weibullGumbelLogLik
    (n : ℕ) (x y : Fin n → ℝ) (α β lam : ℝ) (μ μ' : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n,
    (Real.log
        (α ^ lam * β * lam * x i ^ lam * Real.exp (y i / β) -
          x i * Real.exp (y i / β) * μ' (x i) +
          x i * Real.exp (μ (x i) / β) * μ' (x i)) -
      α ^ lam * x i ^ lam -
      Real.exp ((-y i + μ (x i)) / β) -
      2 * y i / β +
      μ (x i) / β -
      2 * Real.log β -
      Real.log (x i))

/-- Mixed partial derivative verification for the Weibull-Gumbel joint survival function. -/
theorem hasDerivAt_weibullGumbelJointSurvival_xy
    {α β lam x y : ℝ} {μ μ' : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x)
    (hμ : HasDerivAt μ (μ' x) x) :
    HasDerivAt
      (fun x ↦ -(weibullSurvival α lam x *
        (Real.exp (-((y - μ x) / β) - Real.exp (-((y - μ x) / β))) / β)))
      (weibullGumbelJointDensity α β lam μ μ' x y) x := by
  have hS := hasDerivAt_weibullSurvival (lam := lam) hα hx
  have ht : HasDerivAt (fun x ↦ -((y - μ x) / β)) (μ' x / β) x := by
    convert (((hasDerivAt_const x y).sub hμ).div_const β).neg using 1
    ring
  have hexp : HasDerivAt (fun x ↦ Real.exp (-((y - μ x) / β) - Real.exp (-((y - μ x) / β))))
      (Real.exp (-((y - μ x) / β) - Real.exp (-((y - μ x) / β))) *
        (μ' x / β - Real.exp (-((y - μ x) / β)) * (μ' x / β))) x :=
    (ht.sub ht.exp).exp
  have hprod := ((hS.mul (hexp.div_const β)).neg)
  rw [weibullGumbelJointDensity_apply]
  convert hprod using 1
  rw [weibullSurvival_apply]
  have hpow : -((α * x) ^ lam) = -α ^ lam * x ^ lam := by
    rw [Real.mul_rpow hα.le hx.le]; ring
  have hexp_eq :
      Real.exp (-α ^ lam * x ^ lam - Real.exp ((-y + μ x) / β) - 2 * y / β + μ x / β) =
      Real.exp (-((α * x) ^ lam)) *
        Real.exp (-((y - μ x) / β) - Real.exp (-((y - μ x) / β))) * Real.exp (-(y / β)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have harg : (-y + μ x) / β = -((y - μ x) / β) := by ring
    rw [harg, hpow]; ring
  have hexp_cancel : Real.exp (-(y / β)) * Real.exp (y / β) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_shift : Real.exp (-((y - μ x) / β)) * Real.exp (y / β) = Real.exp (μ x / β) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq]
  calc ((α ^ lam * β * lam * x ^ lam * Real.exp (y / β) -
          x * Real.exp (y / β) * μ' x +
          x * Real.exp (μ x / β) * μ' x) *
        (Real.exp (-((α * x) ^ lam)) *
          Real.exp (-((y - μ x) / β) - Real.exp (-((y - μ x) / β))) *
          Real.exp (-(y / β)))) / (β ^ 2 * x)
      = ((α ^ lam * β * lam * x ^ lam * (Real.exp (-(y / β)) * Real.exp (y / β)) -
          x * (Real.exp (-(y / β)) * Real.exp (y / β)) * μ' x +
          x * Real.exp (-(y / β)) * (Real.exp (-((y - μ x) / β)) * Real.exp (y / β)) * μ' x) *
        Real.exp (-((α * x) ^ lam)) *
        Real.exp (-((y - μ x) / β) - Real.exp (-((y - μ x) / β)))) / (β ^ 2 * x) := by
          rw [hexp_shift]; ring
    _ = -(-((α ^ lam * lam * x ^ lam) / x) * Real.exp (-((α * x) ^ lam)) *
          (Real.exp (-((y - μ x) / β) - Real.exp (-((y - μ x) / β))) / β) +
        Real.exp (-((α * x) ^ lam)) *
          (Real.exp (-((y - μ x) / β) - Real.exp (-((y - μ x) / β))) *
            (μ' x / β - Real.exp (-((y - μ x) / β)) * (μ' x / β)) / β)) := by
          rw [hexp_cancel]
          field_simp [hβ.ne', hx.ne']
          calc α ^ lam * β * lam * x ^ lam - x * μ' x +
                x * μ' x * Real.exp (-(y / β)) * Real.exp (-((y - μ x) / β)) * Real.exp (y / β)
              = α ^ lam * β * lam * x ^ lam - x * μ' x +
                  x * μ' x * (Real.exp (-(y / β)) * Real.exp (y / β)) *
                    Real.exp (-((y - μ x) / β)) := by ring
            _ = -(-(α ^ lam * β * lam * x ^ lam) +
                  x * μ' x * (1 - Real.exp (-((y - μ x) / β)))) := by
                rw [hexp_cancel]; ring

/-- Expansion of the sum of log joint densities into `weibullGumbelLogLik`. -/
theorem weibullGumbelLogLik_eq_sum_log
    {n : ℕ} {x y : Fin n → ℝ} {α β lam : ℝ} {μ μ' : ℝ → ℝ}
    (hβ : 0 < β) (hx : ∀ i, 0 < x i)
    (hpos : ∀ i, 0 < weibullGumbelJointDensity α β lam μ μ' (x i) (y i)) :
    weibullGumbelLogLik n x y α β lam μ μ' =
      ∑ i : Fin n, Real.log (weibullGumbelJointDensity α β lam μ μ' (x i) (y i)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden_pos : 0 < β ^ 2 * x i := mul_pos (sq_pos_of_pos hβ) (hx i)
  have hnum_pos : 0 < α ^ lam * β * lam * x i ^ lam * Real.exp (y i / β) -
      x i * Real.exp (y i / β) * μ' (x i) +
      x i * Real.exp (μ (x i) / β) * μ' (x i) :=
    (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp
      ((div_pos_iff_of_pos_right hden_pos).mp (hpos i))
  rw [weibullGumbelJointDensity_apply,
    Real.log_div (mul_pos hnum_pos (Real.exp_pos _)).ne' hden_pos.ne',
    Real.log_mul hnum_pos.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul (sq_pos_of_pos hβ).ne' (hx i).ne', Real.log_pow]
  push_cast
  ring

/-! ### B.3 Weibull-Laplace -/

/-- Closed-form joint density $f_{X,Y}(x, y)$ of the Weibull-Laplace AFC model. -/
@[expose] noncomputable def weibullLaplaceJointDensity
    (α β lam : ℝ) (μ μ' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ((α ^ lam * β * lam * x ^ lam - Real.sign (y - μ x) * x * μ' x) *
    Real.exp (-α ^ lam * x ^ lam - |y - μ x| / β)) /
  (2 * β ^ 2 * x)

/-- Pointwise evaluation lemma for `weibullLaplaceJointDensity`. -/
@[simp]
theorem weibullLaplaceJointDensity_apply
    (α β lam : ℝ) (μ μ' : ℝ → ℝ) (x y : ℝ) :
    weibullLaplaceJointDensity α β lam μ μ' x y =
      ((α ^ lam * β * lam * x ^ lam - Real.sign (y - μ x) * x * μ' x) *
        Real.exp (-α ^ lam * x ^ lam - |y - μ x| / β)) /
      (2 * β ^ 2 * x) :=
  rfl

/-- Log-likelihood $\ell(\alpha, \beta, \gamma, \lambda, \tau)$ of the Weibull-Laplace AFC model
for an $n$-sample $(x_i, y_i)_{i=1}^n$. -/
noncomputable def weibullLaplaceLogLik
    (n : ℕ) (x y : Fin n → ℝ) (α β lam : ℝ) (μ μ' : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n,
    (Real.log (α ^ lam * β * lam * x i ^ lam - Real.sign (y i - μ (x i)) * x i * μ' (x i)) -
      α ^ lam * x i ^ lam -
      |y i - μ (x i)| / β -
      Real.log 2 -
      2 * Real.log β -
      Real.log (x i))

/-- Mixed partial derivative verification for the Weibull-Laplace joint survival function
off the kink $y = \mu(x)$. -/
theorem hasDerivAt_weibullLaplaceJointSurvival_xy
    {α β lam x y : ℝ} {μ μ' : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x)
    (hy : y ≠ μ x) (hμ : HasDerivAt μ (μ' x) x) :
    HasDerivAt
      (fun x ↦ -(weibullSurvival α lam x *
        (Real.exp (-|y - μ x| / β) / (2 * β))))
      (weibullLaplaceJointDensity α β lam μ μ' x y) x := by
  have hS := hasDerivAt_weibullSurvival (lam := lam) hα hx
  have hpow : -((α * x) ^ lam) = -α ^ lam * x ^ lam := by
    rw [Real.mul_rpow hα.le hx.le]; ring
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hev : ∀ᶠ z in nhds x,
        -(weibullSurvival α lam z * (Real.exp (-|y - μ z| / β) / (2 * β))) =
        -(weibullSurvival α lam z * (Real.exp (-((μ z - y) / β)) / (2 * β))) := by
      filter_upwards [hμ.continuousAt.eventually (Ioi_mem_nhds hlt)] with z hz
      rw [abs_of_neg (sub_neg.mpr hz), neg_neg]
      ring_nf
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hexp : HasDerivAt (fun x ↦ Real.exp (-((μ x - y) / β)))
        (Real.exp (-((μ x - y) / β)) * (-(μ' x / β))) x :=
      (((hμ.sub_const y).div_const β).neg).exp
    rw [weibullLaplaceJointDensity_apply]
    convert ((hS.mul (hexp.div_const (2 * β))).neg) using 1
    rw [weibullSurvival_apply,
      Real.sign_of_neg (sub_neg.mpr hlt), abs_of_neg (sub_neg.mpr hlt)]
    have hexp_eq : Real.exp (-α ^ lam * x ^ lam - -(y - μ x) / β) =
        Real.exp (-((α * x) ^ lam)) * Real.exp (-((μ x - y) / β)) := by
      rw [← Real.exp_add]; congr 1; rw [hpow]; ring
    rw [hexp_eq]
    field_simp [hβ.ne', hx.ne']
    ring
  · have hev : ∀ᶠ z in nhds x,
        -(weibullSurvival α lam z * (Real.exp (-|y - μ z| / β) / (2 * β))) =
        -(weibullSurvival α lam z * (Real.exp (-((y - μ z) / β)) / (2 * β))) := by
      filter_upwards [hμ.continuousAt.eventually (Iio_mem_nhds hgt)] with z hz
      rw [abs_of_pos (sub_pos.mpr hz)]
      ring_nf
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hexp : HasDerivAt (fun x ↦ Real.exp (-((y - μ x) / β)))
        (Real.exp (-((y - μ x) / β)) * (μ' x / β)) x := by
      have hlin : HasDerivAt (fun x ↦ -((y - μ x) / β)) (μ' x / β) x := by
        convert (((hasDerivAt_const x y).sub hμ).div_const β).neg using 1
        ring
      exact hlin.exp
    rw [weibullLaplaceJointDensity_apply]
    convert ((hS.mul (hexp.div_const (2 * β))).neg) using 1
    rw [weibullSurvival_apply,
      Real.sign_of_pos (sub_pos.mpr hgt), abs_of_pos (sub_pos.mpr hgt)]
    have hexp_eq : Real.exp (-α ^ lam * x ^ lam - (y - μ x) / β) =
        Real.exp (-((α * x) ^ lam)) * Real.exp (-((y - μ x) / β)) := by
      rw [← Real.exp_add]; congr 1; rw [hpow]; ring
    rw [hexp_eq]
    field_simp [hβ.ne', hx.ne']
    ring

/-- Expansion of the sum of log joint densities into `weibullLaplaceLogLik`. -/
theorem weibullLaplaceLogLik_eq_sum_log
    {n : ℕ} {x y : Fin n → ℝ} {α β lam : ℝ} {μ μ' : ℝ → ℝ}
    (hβ : 0 < β) (hx : ∀ i, 0 < x i)
    (hpos : ∀ i, 0 < weibullLaplaceJointDensity α β lam μ μ' (x i) (y i)) :
    weibullLaplaceLogLik n x y α β lam μ μ' =
      ∑ i : Fin n, Real.log (weibullLaplaceJointDensity α β lam μ μ' (x i) (y i)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden_pos : 0 < 2 * β ^ 2 * x i := mul_pos (mul_pos two_pos (sq_pos_of_pos hβ)) (hx i)
  have hnum_pos : 0 < α ^ lam * β * lam * x i ^ lam -
      Real.sign (y i - μ (x i)) * x i * μ' (x i) :=
    (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp
      ((div_pos_iff_of_pos_right hden_pos).mp (hpos i))
  rw [weibullLaplaceJointDensity_apply,
    Real.log_div (mul_pos hnum_pos (Real.exp_pos _)).ne' hden_pos.ne',
    Real.log_mul hnum_pos.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul (by positivity) (hx i).ne',
    Real.log_mul two_ne_zero (sq_pos_of_pos hβ).ne', Real.log_pow]
  push_cast
  ring

/-! ### B.4 Weibull-Cauchy -/

/-- Closed-form joint density $f_{X,Y}(x, y)$ of the Weibull-Cauchy AFC model. -/
@[expose] noncomputable def weibullCauchyJointDensity
    (α β lam : ℝ) (μ μ' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (β * (lam * (α * x) ^ lam * (β ^ 2 + (y - μ x) ^ 2) - 2 * x * (y - μ x) * μ' x) *
    Real.exp (-((α * x) ^ lam))) /
  (Real.pi * x * (β ^ 2 + (y - μ x) ^ 2) ^ 2)

/-- Pointwise evaluation lemma for `weibullCauchyJointDensity`. -/
@[simp]
theorem weibullCauchyJointDensity_apply
    (α β lam : ℝ) (μ μ' : ℝ → ℝ) (x y : ℝ) :
    weibullCauchyJointDensity α β lam μ μ' x y =
      (β * (lam * (α * x) ^ lam * (β ^ 2 + (y - μ x) ^ 2) - 2 * x * (y - μ x) * μ' x) *
        Real.exp (-((α * x) ^ lam))) /
      (Real.pi * x * (β ^ 2 + (y - μ x) ^ 2) ^ 2) :=
  rfl

/-- Log-likelihood $\ell(\alpha, \beta, \gamma, \lambda, \tau)$ of the Weibull-Cauchy AFC model
for an $n$-sample $(x_i, y_i)_{i=1}^n$. -/
noncomputable def weibullCauchyLogLik
    (n : ℕ) (x y : Fin n → ℝ) (α β lam : ℝ) (μ μ' : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n,
    (Real.log
        (β * (lam * (α * x i) ^ lam * (β ^ 2 + (y i - μ (x i)) ^ 2) -
          2 * x i * (y i - μ (x i)) * μ' (x i))) -
      (α * x i) ^ lam -
      Real.log Real.pi -
      Real.log (x i) -
      2 * Real.log (β ^ 2 + (y i - μ (x i)) ^ 2))

/-- Mixed partial derivative verification for the Weibull-Cauchy joint survival function. -/
theorem hasDerivAt_weibullCauchyJointSurvival_xy
    {α β lam x y : ℝ} {μ μ' : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x)
    (hμ : HasDerivAt μ (μ' x) x) :
    HasDerivAt
      (fun x ↦ -(weibullSurvival α lam x *
        (β / (Real.pi * (β ^ 2 + (y - μ x) ^ 2)))))
      (weibullCauchyJointDensity α β lam μ μ' x y) x := by
  have hS := hasDerivAt_weibullSurvival (lam := lam) hα hx
  have hden : HasDerivAt (fun x ↦ Real.pi * (β ^ 2 + (y - μ x) ^ 2))
      (Real.pi * (2 * (y - μ x) ^ 1 * (-μ' x))) x := by
    have hsub : HasDerivAt (fun x ↦ y - μ x) (-μ' x) x := by
      convert (hasDerivAt_const x y).sub hμ using 1
      ring
    exact ((hsub.pow 2).const_add (β ^ 2)).const_mul Real.pi
  have hden_ne : Real.pi * (β ^ 2 + (y - μ x) ^ 2) ≠ 0 := by positivity
  have hquot := ((hS.const_mul β).div hden hden_ne).neg
  rw [weibullCauchyJointDensity_apply]
  convert hquot using 1
  · ext z
    simp [mul_div_assoc, mul_comm]
    ring
  · rw [weibullSurvival_apply, Real.mul_rpow hα.le hx.le]
    have hq_ne : β ^ 2 + (y - μ x) ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hx.ne', hq_ne]
    ring

/-- Expansion of the sum of log joint densities into `weibullCauchyLogLik`. -/
theorem weibullCauchyLogLik_eq_sum_log
    {n : ℕ} {x y : Fin n → ℝ} {α β lam : ℝ} {μ μ' : ℝ → ℝ}
    (hβ : 0 < β) (hx : ∀ i, 0 < x i)
    (hpos : ∀ i, 0 < weibullCauchyJointDensity α β lam μ μ' (x i) (y i)) :
    weibullCauchyLogLik n x y α β lam μ μ' =
      ∑ i : Fin n, Real.log (weibullCauchyJointDensity α β lam μ μ' (x i) (y i)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden_pos : 0 < Real.pi * x i * (β ^ 2 + (y i - μ (x i)) ^ 2) ^ 2 := by
    have hpi := Real.pi_pos
    have hxi := hx i
    positivity
  have hnum_pos : 0 < β * (lam * (α * x i) ^ lam * (β ^ 2 + (y i - μ (x i)) ^ 2) -
      2 * x i * (y i - μ (x i)) * μ' (x i)) :=
    (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp
      ((div_pos_iff_of_pos_right hden_pos).mp (hpos i))
  have hq_pos : 0 < β ^ 2 + (y i - μ (x i)) ^ 2 := by positivity
  rw [weibullCauchyJointDensity_apply,
    Real.log_div (mul_pos hnum_pos (Real.exp_pos _)).ne' hden_pos.ne',
    Real.log_mul hnum_pos.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul (mul_pos Real.pi_pos (hx i)).ne' (pow_ne_zero 2 hq_pos.ne'),
    Real.log_mul Real.pi_ne_zero (hx i).ne', Real.log_pow]
  push_cast
  ring

/-! ## Appendix C: Metropolis-Hastings Independence Sampler -/

/-- Independence proposal density $q(x^*, y^* \mid x, y) = f_X(x^*) f_Y(y^*)$. -/
@[expose] def mhIndepProposal (fX fY : ℝ → ℝ) (x y : ℝ) : ℝ :=
  fX x * fY y

/-- Pointwise evaluation lemma for `mhIndepProposal`. -/
@[simp]
theorem mhIndepProposal_apply (fX fY : ℝ → ℝ) (x y : ℝ) :
    mhIndepProposal fX fY x y = fX x * fY y :=
  rfl

/-- Metropolis-Hastings acceptance ratio $\alpha_a$ in linear form. -/
@[expose] noncomputable def mhAcceptanceRatio
    (fXY : ℝ → ℝ → ℝ) (fX fY : ℝ → ℝ) (x y xStar yStar : ℝ) : ℝ :=
  min ((fXY xStar yStar / (fX xStar * fY yStar)) / (fXY x y / (fX x * fY y))) 1

/-- Pointwise evaluation lemma for `mhAcceptanceRatio`. -/
@[simp]
theorem mhAcceptanceRatio_apply
    (fXY : ℝ → ℝ → ℝ) (fX fY : ℝ → ℝ) (x y xStar yStar : ℝ) :
    mhAcceptanceRatio fXY fX fY x y xStar yStar =
      min ((fXY xStar yStar / (fX xStar * fY yStar)) / (fXY x y / (fX x * fY y))) 1 :=
  rfl

/-- Metropolis-Hastings acceptance ratio $\log(\alpha_a)$ in logarithmic form. -/
@[expose] noncomputable def mhLogAcceptanceRatio
    (fXY : ℝ → ℝ → ℝ) (fX fY : ℝ → ℝ) (x y xStar yStar : ℝ) : ℝ :=
  min ((Real.log (fXY xStar yStar) - Real.log (fX xStar) - Real.log (fY yStar)) -
    (Real.log (fXY x y) - Real.log (fX x) - Real.log (fY y))) 0

/-- Pointwise evaluation lemma for `mhLogAcceptanceRatio`. -/
@[simp]
theorem mhLogAcceptanceRatio_apply
    (fXY : ℝ → ℝ → ℝ) (fX fY : ℝ → ℝ) (x y xStar yStar : ℝ) :
    mhLogAcceptanceRatio fXY fX fY x y xStar yStar =
      min ((Real.log (fXY xStar yStar) - Real.log (fX xStar) - Real.log (fY yStar)) -
        (Real.log (fXY x y) - Real.log (fX x) - Real.log (fY y))) 0 :=
  rfl

/-- Single transition step of the Metropolis-Hastings Markov chain given current state `cur`,
candidate `prop`, and uniform draw `u`. -/
noncomputable def mhStep
    (fXY : ℝ → ℝ → ℝ) (fX fY : ℝ → ℝ) (cur prop : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  if u < mhAcceptanceRatio fXY fX fY cur.1 cur.2 prop.1 prop.2 then prop else cur

/-- Equivalence between the logarithmic and linear acceptance ratios on the positive support. -/
theorem exp_mhLogAcceptanceRatio_eq
    {fXY : ℝ → ℝ → ℝ} {fX fY : ℝ → ℝ} {x y xStar yStar : ℝ}
    (hfXY : 0 < fXY x y) (hfXY' : 0 < fXY xStar yStar)
    (hfX : 0 < fX x) (hfY : 0 < fY y) (hfX' : 0 < fX xStar) (hfY' : 0 < fY yStar) :
    Real.exp (mhLogAcceptanceRatio fXY fX fY x y xStar yStar) =
      mhAcceptanceRatio fXY fX fY x y xStar yStar := by
  rw [mhLogAcceptanceRatio_apply, mhAcceptanceRatio_apply, Real.exp_monotone.map_min,
    Real.exp_zero, Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_sub,
    Real.exp_log hfXY', Real.exp_log hfX', Real.exp_log hfY',
    Real.exp_log hfXY, Real.exp_log hfX, Real.exp_log hfY]
  congr 1
  field_simp [hfX.ne', hfY.ne', hfX'.ne', hfY'.ne']

/-- Reversibility (detailed balance) of the independence Metropolis-Hastings kernel with
respect to the joint density `fXY`. -/
theorem mhIndep_detailed_balance
    {fXY : ℝ → ℝ → ℝ} {fX fY : ℝ → ℝ} {x y xStar yStar : ℝ}
    (hfXY : 0 < fXY x y) (hfXY' : 0 < fXY xStar yStar)
    (hfX : 0 < fX x) (hfY : 0 < fY y) (hfX' : 0 < fX xStar) (hfY' : 0 < fY yStar) :
    fXY x y * mhIndepProposal fX fY xStar yStar *
        mhAcceptanceRatio fXY fX fY x y xStar yStar =
      fXY xStar yStar * mhIndepProposal fX fY x y *
        mhAcceptanceRatio fXY fX fY xStar yStar x y := by
  simp only [mhIndepProposal_apply, mhAcceptanceRatio_apply]
  set a : ℝ := fXY x y * (fX xStar * fY yStar)
  set b : ℝ := fXY xStar yStar * (fX x * fY y)
  have ha : 0 < a := mul_pos hfXY (mul_pos hfX' hfY')
  have hb : 0 < b := mul_pos hfXY' (mul_pos hfX hfY)
  have h1 : (fXY xStar yStar / (fX xStar * fY yStar)) / (fXY x y / (fX x * fY y)) = b / a := by
    dsimp only [a, b]; field_simp [hfX.ne', hfY.ne', hfX'.ne', hfY'.ne']
  have h2 : (fXY x y / (fX x * fY y)) / (fXY xStar yStar / (fX xStar * fY yStar)) = a / b := by
    dsimp only [a, b]; field_simp [hfX.ne', hfY.ne', hfX'.ne', hfY'.ne']
  rw [h1, h2, mul_min_of_nonneg _ _ ha.le, mul_min_of_nonneg _ _ hb.le,
    mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', mul_one, mul_one, min_comm]

/-! ## Appendix D: Method of Moment Estimators -/

/-- First-coordinate sample mean $M_1 = \frac{1}{n} \sum_{i=1}^n x_{1i}$. -/
noncomputable def sampleMean1 {n : ℕ} (x₁ : Fin n → ℝ) : ℝ :=
  (∑ i, x₁ i) / n

/-- Second-coordinate sample mean $M_2 = \frac{1}{n} \sum_{i=1}^n x_{2i}$. -/
noncomputable def sampleMean2 {n : ℕ} (x₂ : Fin n → ℝ) : ℝ :=
  (∑ i, x₂ i) / n

/-- Sample covariance $S_{12} = \frac{1}{n} \sum_{i=1}^n (x_{1i} - M_1)(x_{2i} - M_2)$. -/
noncomputable def sampleCov12 {n : ℕ} (x₁ x₂ : Fin n → ℝ) : ℝ :=
  (∑ i, (x₁ i - sampleMean1 x₁) * (x₂ i - sampleMean2 x₂)) / n

/-- First-coordinate sample variance $S_1 = \frac{1}{n} \sum_{i=1}^n (x_{1i} - M_1)^2$. -/
noncomputable def sampleVar1 {n : ℕ} (x₁ : Fin n → ℝ) : ℝ :=
  (∑ i, (x₁ i - sampleMean1 x₁) ^ 2) / n

/-- Second-coordinate sample variance $S_2 = \frac{1}{n} \sum_{i=1}^n (x_{2i} - M_2)^2$. -/
noncomputable def sampleVar2 {n : ℕ} (x₂ : Fin n → ℝ) : ℝ :=
  (∑ i, (x₂ i - sampleMean2 x₂) ^ 2) / n

/-- Method of moments estimator $\tilde{\tau}$ for the dependence parameter $\tau$,
parameterized by sign $s = \mathrm{sgn}(\mu'(x)) \in \{-1, 1\}$. -/
noncomputable def mmeTau (s αHat lamHat βHat s₁₂ : ℝ) : ℝ :=
  (s * αHat * lamHat * s₁₂ / (βHat * Real.Gamma (1 + 1 / lamHat))) ^ (1 / lamHat)

/-- Method of moments location estimator $\tilde{\gamma} = M_2$ for Weibull-Logistic. -/
def mmeLogisticGamma (m₂ : ℝ) : ℝ :=
  m₂

/-- Method of moments scale estimator $\tilde{\beta} = \sqrt{3 S_2 / \pi^2}$ for
Weibull-Logistic. -/
noncomputable def mmeLogisticBeta (s₂ : ℝ) : ℝ :=
  Real.sqrt (3 * s₂ / Real.pi ^ 2)

/-- Method of moments scale estimator $\tilde{\beta} = \sqrt{6 S_2 / \pi^2}$ for
Weibull-Gumbel. -/
noncomputable def mmeGumbelBeta (s₂ : ℝ) : ℝ :=
  Real.sqrt (6 * s₂ / Real.pi ^ 2)

/-- Method of moments location estimator $\tilde{\gamma} = M_2 - \tilde{\beta}\gamma^*$ for
Weibull-Gumbel. -/
noncomputable def mmeGumbelGamma (m₂ s₂ : ℝ) : ℝ :=
  m₂ - mmeGumbelBeta s₂ * Real.eulerMascheroniConstant

/-- Method of moments location estimator $\tilde{\gamma} = M_2$ for Weibull-Laplace. -/
def mmeLaplaceGamma (m₂ : ℝ) : ℝ :=
  m₂

/-- Method of moments scale estimator $\tilde{\beta} = \sqrt{S_2 / 2}$ for Weibull-Laplace. -/
noncomputable def mmeLaplaceBeta (s₂ : ℝ) : ℝ :=
  Real.sqrt (s₂ / 2)

/-- Exact covariance-matching identity for the dependence estimator `mmeTau`. -/
theorem mmeTau_matches_cov
    {s αHat lamHat βHat s₁₂ : ℝ}
    (hα : 0 < αHat) (hlam : 0 < lamHat) (hβ : 0 < βHat)
    (hs : s ∈ ({-1, 1} : Set ℝ)) (hnonneg : 0 ≤ s * s₁₂) :
    s * (βHat * mmeTau s αHat lamHat βHat s₁₂ ^ lamHat / (αHat * lamHat)) *
        Real.Gamma (1 + 1 / lamHat) = s₁₂ := by
  have hgamma : 0 < Real.Gamma (1 + 1 / lamHat) := Real.Gamma_pos_of_pos (by positivity)
  have hbase : 0 ≤ s * αHat * lamHat * s₁₂ / (βHat * Real.Gamma (1 + 1 / lamHat)) := by
    have hnum : 0 ≤ s * αHat * lamHat * s₁₂ := by
      have : s * αHat * lamHat * s₁₂ = (s * s₁₂) * (αHat * lamHat) := by ring
      rw [this]; positivity
    exact div_nonneg hnum (mul_pos hβ hgamma).le
  have hrpow : mmeTau s αHat lamHat βHat s₁₂ ^ lamHat =
      s * αHat * lamHat * s₁₂ / (βHat * Real.Gamma (1 + 1 / lamHat)) := by
    dsimp only [mmeTau]
    rw [← Real.rpow_mul hbase, one_div_mul_cancel hlam.ne', Real.rpow_one]
  rw [hrpow]
  have hs2 : s ^ 2 = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  calc s * (βHat * (s * αHat * lamHat * s₁₂ / (βHat * Real.Gamma (1 + 1 / lamHat))) /
          (αHat * lamHat)) * Real.Gamma (1 + 1 / lamHat)
      = s ^ 2 * s₁₂ := by field_simp [hα.ne', hlam.ne', hβ.ne', hgamma.ne']
    _ = s₁₂ := by rw [hs2, one_mul]

/-- Exact mean- and variance-matching identities for the Weibull-Logistic moment estimators. -/
theorem mmeLogistic_matches_moments {m₂ s₂ : ℝ} (hs₂ : 0 ≤ s₂) :
    mmeLogisticGamma m₂ = m₂ ∧ (mmeLogisticBeta s₂) ^ 2 * Real.pi ^ 2 / 3 = s₂ := by
  refine ⟨rfl, ?_⟩
  dsimp only [mmeLogisticBeta]
  rw [Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero]

/-- Exact mean- and variance-matching identities for the Weibull-Gumbel moment estimators. -/
theorem mmeGumbel_matches_moments {m₂ s₂ : ℝ} (hs₂ : 0 ≤ s₂) :
    mmeGumbelGamma m₂ s₂ + mmeGumbelBeta s₂ * Real.eulerMascheroniConstant = m₂ ∧
      (Real.pi ^ 2 / 6) * (mmeGumbelBeta s₂) ^ 2 = s₂ := by
  refine ⟨by dsimp only [mmeGumbelGamma]; ring, ?_⟩
  dsimp only [mmeGumbelBeta]
  rw [Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero]

/-- Exact mean- and variance-matching identities for the Weibull-Laplace moment estimators. -/
theorem mmeLaplace_matches_moments {m₂ s₂ : ℝ} (hs₂ : 0 ≤ s₂) :
    mmeLaplaceGamma m₂ = m₂ ∧ 2 * (mmeLaplaceBeta s₂) ^ 2 = s₂ := by
  refine ⟨rfl, ?_⟩
  dsimp only [mmeLaplaceBeta]
  rw [Real.sq_sqrt (by positivity)]
  ring

/-! ## Non-Vacuity and Compiled Source Discrepancy Counterexamples -/

/-- Joint admissibility witness at the simulation benchmark parameters
$(\alpha, \beta, \lambda, \gamma, \tau) = (1, 2, 3, -4, 0.5)$ and $(x, y) = (1, -3)$. -/
theorem sim_params_valid :
    0 < (1 : ℝ) ∧ 0 < (2 : ℝ) ∧ 0 < (3 : ℝ) ∧ (0.5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      0 < weibullLogisticJointDensity 1 2 3
        (fun x ↦ -4 + 2 * (0.5 * x) ^ 3) (fun x ↦ 6 * 0.5 ^ 3 * x ^ 2) 1 (-3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [weibullLogisticJointDensity_apply]
  have hden : 0 < (2 : ℝ) ^ 2 * 1 *
      (Real.exp (3 * (-3) / 2) +
        3 * Real.exp ((-3 + 2 * (-4 + 2 * (0.5 * 1) ^ 3)) / 2) +
        3 * Real.exp ((2 * (-3) + (-4 + 2 * (0.5 * 1) ^ 3)) / 2) +
        Real.exp (3 * (-4 + 2 * (0.5 * 1) ^ 3) / 2)) := by
    have := Real.exp_pos
    positivity
  refine div_pos (mul_pos ?_ (Real.exp_pos _)) hden
  have hexp_lt : Real.exp ((-4 + 2 * (0.5 * 1) ^ 3) / 2) < Real.exp ((-3) / 2) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp ((-4 + 2 * (0.5 * 1) ^ 3) / 2) := Real.exp_pos _
  linarith

/-- Counterexample showing that the standard Gumbel measure does not equal the standard
logistic measure, refuting the literal misprint $Y \sim \mathrm{Logistic}(\mu(0), \beta)$ in
the Weibull-Gumbel subsection of the source manuscript. -/
theorem erratum_gumbel_not_logistic :
    TauCeti.Probability.gumbelMeasure 0 1 ≠ TauCeti.Probability.logisticMeasure 0 1 := by
  intro h
  have hs := congrArg (fun m ↦ ProbabilityTheory.survivalFun m 0) h
  rw [ProbabilityTheory.survivalFun_def, ProbabilityTheory.survivalFun_def,
    TauCeti.Probability.cdf_gumbelMeasure_eq zero_lt_one,
    TauCeti.Probability.cdf_logisticMeasure_eq zero_lt_one] at hs
  simp only [sub_zero, div_one, Real.sigmoid_zero, neg_zero, Real.exp_zero] at hs
  have hexp1 : Real.exp (-1) = 1 / 2 := by linarith
  rw [Real.exp_neg] at hexp1
  have hexp : Real.exp 1 = 2 := inv_eq_iff_eq_inv.mp hexp1 |>.trans (by norm_num)
  have hlt : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  linarith

/-- Counterexample showing that $S_1 \ne S_2$ on the two-point sample $x_1 = (1, 1)$,
$x_2 = (0, 2)$, refuting the literal copy-paste formula
$S_1 = \frac{1}{n}\sum_{i=1}^n (x_{2i} - M_2)^2$ in Appendix D of the source manuscript. -/
theorem erratum_sampleVar1_counterexample :
    let x₁ : Fin 2 → ℝ := ![1, 1]
    let x₂ : Fin 2 → ℝ := ![0, 2]
    sampleVar1 x₁ = 0 ∧ sampleVar2 x₂ = 1 ∧ sampleVar1 x₁ ≠ sampleVar2 x₂ := by
  norm_num [sampleVar1, sampleVar2, sampleMean1, sampleMean2, Fin.sum_univ_two]

end Papers.arxiv_2511_17463

end
