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

public import Papers.arxiv_2506_04445.ScoreBridge

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Marginal Asymptotic Distributions of the Minimum Density Power Divergence Estimators

Formalizes the exponential moment integrals, step-stress score functions, and marginal asymptotic
normality results (Theorems 2 and 4, Corollaries 3 and 5, and Appendices B–E) of Section 3 of
Jaenada, Millán, and Pardo,
*Robust Estimation in Step-Stress Experiments under Exponential Lifetime Distributions*
(`arXiv:2506.04445v1`):

1. **Exponential moment integrals and score derivatives**: interval integrals of $t \exp(-c t)$,
   $t^2 \exp(-c t)$, and $(c_0 + c_1 t + c_2 t^2)\exp(-c t)$, parametric score components
   (`score1_*`, `score2_*`, `scoreSurv_*`), shift constants `ssaltScoreShiftL` and
   `ssaltScoreShiftLStar`, and exact log-density partial derivatives (`hasDerivAt_log_*`) matching
   `ssaltScoreVec`.
2. **Marginal $a_0$ asymptotics (Theorem 2 `\label{thm:asympa0}`, Corollary 3, Appendices B–C)**:
   closed-form $J_\beta(a_0)$, $\xi_\beta(a_0)$, $K_\beta(a_0)$, integral-to-closed-form bridges
   (`ssaltXiVecInt_apply_zero_eq_xi_a0`, `ssaltInfoMatrixInt_00_eq_J_a0`,
   `ssaltVarMatrixInt_00_eq_K_a0`), `K_a0_nonneg`, $\beta = 0$ specialization, strict positivity
   `J_a0_pos`, and genuine i.i.d. SSALT MDPDE/MLE asymptotic normality
   (`tendstoInDistribution_mdpde_a0`, `tendstoInDistribution_mle_a0`).
3. **Marginal $a_1$ asymptotics (Theorem 4 `\label{thm:asympa1}`, Corollary 5, Appendices D–E)**:
   closed-form $J_\beta(a_1)$, $\xi_\beta(a_1)$, $K_\beta(a_1)$, integral-to-closed-form bridges
   (`ssaltXiVecInt_apply_one_eq_xi_a1`, `ssaltInfoMatrixInt_11_eq_J_a1`,
   `ssaltVarMatrixInt_11_eq_K_a1`), `K_a1_nonneg`, $\beta = 0$ specialization, strict positivity
   `J_a1_pos` ($x_1 \ne 0 \lor x_2 \ne 0$), and genuine i.i.d. SSALT MDPDE/MLE asymptotic normality
   (`tendstoInDistribution_mdpde_a1`, `tendstoInDistribution_mle_a1`).

## Main declarations

- `Papers.arxiv_2506_04445.ssaltScoreShiftL`, `Papers.arxiv_2506_04445.ssaltScoreShiftLStar`
- `Papers.arxiv_2506_04445.hasDerivAt_log_expBranchPdf_a0`, `hasDerivAt_log_expBranchPdf_a1`,
  `hasDerivAt_log_shifted_expBranchPdf_a0`, `hasDerivAt_log_shifted_expBranchPdf_a1`,
  `hasDerivAt_log_ssaltSurvivalMass_a0`, `hasDerivAt_log_ssaltSurvivalMass_a1`
- `Papers.arxiv_2506_04445.J_a0`, `xi_a0`, `K_a0`, `K_a0_nonneg`, `J_zero_a0`, `J_a0_pos`,
  `J_zero_a0_pos`, `J_a1`, `xi_a1`, `K_a1`, `K_a1_nonneg`, `J_zero_a1`, `J_a1_pos`, `J_zero_a1_pos`
- `Papers.arxiv_2506_04445.ssaltXiVecInt_apply_zero_eq_xi_a0`,
  `ssaltXiVecInt_apply_one_eq_xi_a1`, `ssaltInfoMatrixInt_00_eq_J_a0`,
  `ssaltInfoMatrixInt_11_eq_J_a1`, `ssaltVarMatrixInt_00_eq_K_a0`, `ssaltVarMatrixInt_11_eq_K_a1`
- `Papers.arxiv_2506_04445.tendstoInDistribution_mdpde_a0`, `tendstoInDistribution_mle_a0`,
  `tendstoInDistribution_mdpde_a1`, `tendstoInDistribution_mle_a1`

## Source correspondence

- Section 3: Theorem 2 (`\label{thm:asympa0}`, Appendix B: `J_a0`,
  `xi_a0`, `K_a0`, `K_a0_nonneg`, `ssaltInfoMatrixInt_00_eq_J_a0`, `ssaltVarMatrixInt_00_eq_K_a0`,
  `tendstoInDistribution_mdpde_a0`), Corollary 3 (Appendix C: `J_zero_a0`,
  `J_zero_a0_eq_one_sub_survival`, `tendstoInDistribution_mle_a0`), Theorem 4
  (`\label{thm:asympa1}`, Appendix D: `J_a1`, `xi_a1`, `K_a1`, `K_a1_nonneg`,
  `ssaltInfoMatrixInt_11_eq_J_a1`, `ssaltVarMatrixInt_11_eq_K_a1`,
  `tendstoInDistribution_mdpde_a1`), Corollary 5 (Appendix E: `J_zero_a1`,
  `J_zero_a1_eq_weighted_prob`, `tendstoInDistribution_mle_a1`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2506_04445

/-! ### 1. Exponential Moment Interval Integrals and Step-Stress Score Functions -/

/-- Antiderivative of $t \mapsto t \exp(-c t)$ for $c \ne 0$. -/
theorem hasDerivAt_first_moment_exp_neg_mul {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(1 / c ^ 2) * Real.exp (-c * x) * (c * x + 1))
      (t * Real.exp (-c * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -c * x) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have h2 : HasDerivAt (fun x : ℝ ↦ -(1 / c ^ 2) * Real.exp (-c * x))
      (-(1 / c ^ 2) * (Real.exp (-c * t) * (-c))) t := h1.exp.const_mul (-(1 / c ^ 2))
  have h3 : HasDerivAt (fun x : ℝ ↦ c * x + 1) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const 1
  refine (h2.mul h3).congr_deriv ?_
  field_simp [hc]
  ring

/-- First-moment exponential interval integral for $c \ne 0$:
$$\int_a^b t \exp(-c t)\,dt = \frac{1}{c^2}\left(\exp(-c a)(c a + 1) -
\exp(-c b)(c b + 1)\right).$$ -/
theorem intervalIntegral_mul_exp_neg_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ t in a..b, t * Real.exp (-c * t)) =
      (1 / c ^ 2) * (Real.exp (-c * a) * (c * a + 1) - Real.exp (-c * b) * (c * b + 1)) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -(1 / c ^ 2) * Real.exp (-c * t) * (c * t + 1))
        (x * Real.exp (-c * x)) x :=
    fun x _ ↦ hasDerivAt_first_moment_exp_neg_mul hc x
  have hcont : Continuous (fun t : ℝ ↦ t * Real.exp (-c * t)) := by fun_prop
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * Real.exp (-c * t)) volume a b :=
    hcont.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Antiderivative of $t \mapsto t^2 \exp(-c t)$ for $c \ne 0$. -/
theorem hasDerivAt_second_moment_exp_neg_mul {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(1 / c ^ 3) * Real.exp (-c * x) * ((c * x) ^ 2 + 2 * (c * x) + 2))
      (t ^ 2 * Real.exp (-c * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -c * x) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have h2 : HasDerivAt (fun x : ℝ ↦ -(1 / c ^ 3) * Real.exp (-c * x))
      (-(1 / c ^ 3) * (Real.exp (-c * t) * (-c))) t := h1.exp.const_mul (-(1 / c ^ 3))
  have hcx : HasDerivAt (fun x : ℝ ↦ c * x) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h3 := ((hcx.pow 2).add (hcx.const_mul 2)).add_const 2
  refine (h2.mul h3).congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  field_simp [hc]
  ring

/-- Second-moment exponential interval integral for $c \ne 0$:
$$\int_a^b t^2 \exp(-c t)\,dt = \frac{1}{c^3}\left(\exp(-c a)((c a)^2 + 2 c a + 2) -
\exp(-c b)((c b)^2 + 2 c b + 2)\right).$$ -/
theorem intervalIntegral_sq_mul_exp_neg_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ t in a..b, t ^ 2 * Real.exp (-c * t)) =
      (1 / c ^ 3) * (Real.exp (-c * a) * ((c * a) ^ 2 + 2 * (c * a) + 2) -
        Real.exp (-c * b) * ((c * b) ^ 2 + 2 * (c * b) + 2)) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -(1 / c ^ 3) * Real.exp (-c * t) * ((c * t) ^ 2 + 2 * (c * t) + 2))
        (x ^ 2 * Real.exp (-c * x)) x :=
    fun x _ ↦ hasDerivAt_second_moment_exp_neg_mul hc x
  have hcont : Continuous (fun t : ℝ ↦ t ^ 2 * Real.exp (-c * t)) := by fun_prop
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-c * t)) volume a b :=
    hcont.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Auxiliary score shift $L = -1 - \frac{\tau_1}{\lambda_2} + \frac{\tau_1}{\lambda_1}$ from
Theorems 2 and 6 and Appendices B, C, F, G. -/
@[expose] noncomputable def ssaltScoreShiftL (lam₁ lam₂ τ₁ : ℝ) : ℝ :=
  -1 - τ₁ / lam₂ + τ₁ / lam₁

/-- Definitional expansion of `ssaltScoreShiftL`. -/
theorem ssaltScoreShiftL_def (lam₁ lam₂ τ₁ : ℝ) :
    ssaltScoreShiftL lam₁ lam₂ τ₁ = -1 - τ₁ / lam₂ + τ₁ / lam₁ := rfl

/-- Auxiliary score shift $L^* = -x_2 - \frac{\tau_1}{\lambda_2}x_2 + \frac{\tau_1}{\lambda_1}x_1$
from Theorems 4 and 6 and Appendices D, E, F, G. -/
@[expose] noncomputable def ssaltScoreShiftLStar (lam₁ lam₂ x₁ x₂ τ₁ : ℝ) : ℝ :=
  -x₂ - (τ₁ / lam₂) * x₂ + (τ₁ / lam₁) * x₁

/-- Definitional expansion of `ssaltScoreShiftLStar`. -/
theorem ssaltScoreShiftLStar_def (lam₁ lam₂ x₁ x₂ τ₁ : ℝ) :
    ssaltScoreShiftLStar lam₁ lam₂ x₁ x₂ τ₁ =
      -x₂ - (τ₁ / lam₂) * x₂ + (τ₁ / lam₁) * x₁ := rfl

/-- First-stage score $\frac{\partial \log f_1(t|\lambda_1)}{\partial a_0} =
\frac{t}{\lambda_1} - 1$ on $(0, \tau_1)$ (Appendix B). -/
@[expose] noncomputable def score1_a0 (lam₁ t : ℝ) : ℝ :=
  t / lam₁ - 1

theorem score1_a0_def (lam₁ t : ℝ) : score1_a0 lam₁ t = t / lam₁ - 1 := rfl

/-- First-stage score $\frac{\partial \log f_1(t|\lambda_1)}{\partial a_1} =
x_1\left(\frac{t}{\lambda_1} - 1\right)$ on $(0, \tau_1)$ (Appendix D). -/
@[expose] noncomputable def score1_a1 (lam₁ x₁ t : ℝ) : ℝ :=
  x₁ * (t / lam₁ - 1)

theorem score1_a1_def (lam₁ x₁ t : ℝ) : score1_a1 lam₁ x₁ t = x₁ * (t / lam₁ - 1) := rfl

/-- Second-stage score $\frac{\partial \log f_2(t+h|\boldsymbol{\lambda})}{\partial a_0} =
L + \frac{t}{\lambda_2}$ on $(\tau_1, \tau_2)$ (Appendix B). -/
@[expose] noncomputable def score2_a0 (lam₁ lam₂ τ₁ t : ℝ) : ℝ :=
  ssaltScoreShiftL lam₁ lam₂ τ₁ + t / lam₂

theorem score2_a0_def (lam₁ lam₂ τ₁ t : ℝ) :
    score2_a0 lam₁ lam₂ τ₁ t = ssaltScoreShiftL lam₁ lam₂ τ₁ + t / lam₂ := rfl

/-- Second-stage score $\frac{\partial \log f_2(t+h|\boldsymbol{\lambda})}{\partial a_1} =
L^* + \frac{x_2}{\lambda_2}t$ on $(\tau_1, \tau_2)$ (Appendix D). -/
@[expose] noncomputable def score2_a1 (lam₁ lam₂ x₁ x₂ τ₁ t : ℝ) : ℝ :=
  ssaltScoreShiftLStar lam₁ lam₂ x₁ x₂ τ₁ + (x₂ / lam₂) * t

theorem score2_a1_def (lam₁ lam₂ x₁ x₂ τ₁ t : ℝ) :
    score2_a1 lam₁ lam₂ x₁ x₂ τ₁ t =
      ssaltScoreShiftLStar lam₁ lam₂ x₁ x₂ τ₁ + (x₂ / lam₂) * t := rfl

/-- Censoring-atom score $\frac{\partial \log(1 - F_2(\tau_2+h|\boldsymbol{\lambda}))}{\partial a_0}
= \frac{\tau_2 + h}{\lambda_2}$ at $\tau_2$ (Appendix B). -/
@[expose] noncomputable def scoreSurv_a0 (lam₁ lam₂ τ₁ τ₂ : ℝ) : ℝ :=
  (τ₂ + ceShift lam₁ lam₂ τ₁) / lam₂

theorem scoreSurv_a0_def (lam₁ lam₂ τ₁ τ₂ : ℝ) :
    scoreSurv_a0 lam₁ lam₂ τ₁ τ₂ = (τ₂ + ceShift lam₁ lam₂ τ₁) / lam₂ := rfl

/-- Censoring-atom score $\frac{\partial \log(1 - F_2(\tau_2+h|\boldsymbol{\lambda}))}{\partial a_1}
= \frac{\tau_2}{\lambda_2}x_2 + \frac{\tau_1}{\lambda_1}x_1 - \frac{\tau_1}{\lambda_2}x_2$ at
$\tau_2$ (Appendix D). -/
@[expose] noncomputable def scoreSurv_a1 (lam₁ lam₂ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  (τ₂ / lam₂) * x₂ + (τ₁ / lam₁) * x₁ - (τ₁ / lam₂) * x₂

theorem scoreSurv_a1_def (lam₁ lam₂ x₁ x₂ τ₁ τ₂ : ℝ) :
    scoreSurv_a1 lam₁ lam₂ x₁ x₂ τ₁ τ₂ =
      (τ₂ / lam₂) * x₂ + (τ₁ / lam₁) * x₁ - (τ₁ / lam₂) * x₂ := rfl

/-! ### 2. Master Interval Integrals on $[0, \tau_1]$ and $[\tau_1, \tau_2]$ -/

theorem expBranchPdf_rpow_eq {lam : ℝ} (hlam : 0 < lam) (u β : ℝ) :
    expBranchPdf lam u ^ (β + 1) = (1 / lam ^ (β + 1)) * Real.exp (-((β + 1) / lam) * u) := by
  rw [expBranchPdf_def, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    one_div, Real.inv_rpow hlam.le, ← one_div, ← Real.exp_mul]
  congr 2
  ring

theorem shifted_expBranchPdf_rpow_eq {lam₁ lam₂ : ℝ} (hlam₂ : 0 < lam₂) (τ₁ t β : ℝ) :
    expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁) ^ (β + 1) =
      ((1 / lam₂ ^ (β + 1)) * Real.exp (-(ceShift lam₁ lam₂ τ₁ / lam₂) * (β + 1))) *
        Real.exp (-((β + 1) / lam₂) * t) := by
  rw [expBranchPdf_rpow_eq hlam₂ (t + ceShift lam₁ lam₂ τ₁) β]
  have hexp : Real.exp (-((β + 1) / lam₂) * (t + ceShift lam₁ lam₂ τ₁)) =
      Real.exp (-(ceShift lam₁ lam₂ τ₁ / lam₂) * (β + 1)) * Real.exp (-((β + 1) / lam₂) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Master quadratic-times-exponential interval integral for $c \ne 0$:
$$\begin{aligned}
\int_a^b (c_0 + c_1 t + c_2 t^2) \exp(-c t)\,dt &=
  \frac{c_0}{c}\left(\exp(-c a) - \exp(-c b)\right) \\
&\quad + \frac{c_1}{c^2}\left(\exp(-c a)(c a + 1) - \exp(-c b)(c b + 1)\right) \\
&\quad + \frac{c_2}{c^3}\left(\exp(-c a)((c a)^2 + 2 c a + 2) -
  \exp(-c b)((c b)^2 + 2 c b + 2)\right).
\end{aligned}$$ -/
theorem intervalIntegral_quadratic_mul_exp_neg_mul {c : ℝ} (hc : c ≠ 0) (c₀ c₁ c₂ a b : ℝ) :
    (∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2) * Real.exp (-c * t)) =
      (c₀ / c) * (Real.exp (-c * a) - Real.exp (-c * b)) +
        (c₁ / c ^ 2) * (Real.exp (-c * a) * (c * a + 1) - Real.exp (-c * b) * (c * b + 1)) +
        (c₂ / c ^ 3) * (Real.exp (-c * a) * ((c * a) ^ 2 + 2 * (c * a) + 2) -
          Real.exp (-c * b) * ((c * b) ^ 2 + 2 * (c * b) + 2)) := by
  let F : ℝ → ℝ := fun x ↦
    c₀ * (-(1 / c) * Real.exp (-c * x)) +
      c₁ * (-(1 / c ^ 2) * Real.exp (-c * x) * (c * x + 1)) +
      c₂ * (-(1 / c ^ 3) * Real.exp (-c * x) * ((c * x) ^ 2 + 2 * (c * x) + 2))
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt F ((c₀ + c₁ * x + c₂ * x ^ 2) * Real.exp (-c * x)) x := by
    intro x _
    have h0 := (hasDerivAt_neg_inv_mul_exp_neg_mul hc x).const_mul c₀
    have h1 := (hasDerivAt_first_moment_exp_neg_mul hc x).const_mul c₁
    have h2 := (hasDerivAt_second_moment_exp_neg_mul hc x).const_mul c₂
    refine ((h0.add h1).add h2).congr_deriv ?_
    ring
  have hcont : Continuous (fun t : ℝ ↦ (c₀ + c₁ * t + c₂ * t ^ 2) * Real.exp (-c * t)) := by
    fun_prop
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (c₀ + c₁ * t + c₂ * t ^ 2) * Real.exp (-c * t)) volume a b :=
    hcont.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  ring

/-- Master second-stage interval integral of $(c_0 + c_1 t + c_2 t^2) f_2(t+h)^{\beta+1}$ on
$[\tau_1, \tau_2]$ for $\beta + 1 \ne 0$. -/
theorem intervalIntegral_quadratic_mul_shifted_expBranchPdf_rpow
    (β a₀ a₁ x₁ x₂ τ₁ τ₂ c₀ c₁ c₂ : ℝ) (hβ : β + 1 ≠ 0) :
    (∫ t in τ₁..τ₂, (c₀ + c₁ * t + c₂ * t ^ 2) *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
      let lam₁ := ssaltScale a₀ a₁ x₁
      let lam₂ := ssaltScale a₀ a₁ x₂
      let h := ceShift lam₁ lam₂ τ₁
      c₀ * (1 / (lam₂ ^ β * (β + 1))) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) - Real.exp (-(τ₂ / lam₂) * (β + 1))) +
        (c₁ * lam₂) * (1 / (lam₂ ^ β * (β + 1) ^ 2)) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) * ((τ₁ / lam₂) * (β + 1) + 1) -
            Real.exp (-(τ₂ / lam₂) * (β + 1)) * ((τ₂ / lam₂) * (β + 1) + 1)) +
        (c₂ * lam₂ ^ 2) * (1 / (lam₂ ^ β * (β + 1) ^ 3)) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) *
              (((τ₁ / lam₂) * (β + 1)) ^ 2 + (2 * τ₁ / lam₂) * (β + 1) + 2) -
            Real.exp (-(τ₂ / lam₂) * (β + 1)) *
              (((τ₂ / lam₂) * (β + 1)) ^ 2 + (2 * τ₂ / lam₂) * (β + 1) + 2)) := by
  have hlam₂ : 0 < ssaltScale a₀ a₁ x₂ := ssaltScale_pos a₀ a₁ x₂
  have hc : (β + 1) / ssaltScale a₀ a₁ x₂ ≠ 0 := div_ne_zero hβ hlam₂.ne'
  have hcongr : (fun t : ℝ ↦ (c₀ + c₁ * t + c₂ * t ^ 2) *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
      fun t : ℝ ↦ ((1 / ssaltScale a₀ a₁ x₂ ^ (β + 1)) *
        Real.exp (-(ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ /
          ssaltScale a₀ a₁ x₂) * (β + 1))) *
        ((c₀ + c₁ * t + c₂ * t ^ 2) * Real.exp (-((β + 1) / ssaltScale a₀ a₁ x₂) * t)) := by
    ext t
    rw [shifted_expBranchPdf_rpow_eq hlam₂ τ₁ t β]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral_quadratic_mul_exp_neg_mul hc c₀ c₁ c₂ τ₁ τ₂]
  have he1 : -((β + 1) / ssaltScale a₀ a₁ x₂) * τ₁ =
      -(τ₁ / ssaltScale a₀ a₁ x₂) * (β + 1) := by ring
  have he2 : -((β + 1) / ssaltScale a₀ a₁ x₂) * τ₂ =
      -(τ₂ / ssaltScale a₀ a₁ x₂) * (β + 1) := by ring
  have hp1 : ((β + 1) / ssaltScale a₀ a₁ x₂) * τ₁ =
      (τ₁ / ssaltScale a₀ a₁ x₂) * (β + 1) := by ring
  have hp2 : ((β + 1) / ssaltScale a₀ a₁ x₂) * τ₂ =
      (τ₂ / ssaltScale a₀ a₁ x₂) * (β + 1) := by ring
  rw [he1, he2, hp1, hp2]
  dsimp only
  rw [Real.rpow_add_one hlam₂.ne' β]
  have hpow : ssaltScale a₀ a₁ x₂ ^ β ≠ 0 := (Real.rpow_pos_of_pos hlam₂ β).ne'
  field_simp [hpow, hlam₂.ne', hβ]

/-! ### 3. Theorem 2 (`\label{thm:asympa0}`, Appendix B) and Corollary 3 (Appendix C) -/

/-- Closed-form first-stage component $J_{0, \tau_1}^\beta(a_0)$ from Theorem 2
(`\label{thm:asympa0}` and Appendix B). -/
@[expose] noncomputable def J01_a0 (β a₀ a₁ x₁ τ₁ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  (1 / (lam₁ ^ β * (β + 1))) *
    (Real.exp (-(τ₁ / lam₁) * (β + 1)) *
      (-1 - (1 / (β + 1) ^ 2) *
          (((τ₁ / lam₁) * (β + 1)) ^ 2 + (2 * τ₁ / lam₁) * (β + 1) + 2) +
        (2 / (β + 1)) * ((τ₁ / lam₁) * (β + 1) + 1)) +
      1 + 2 / (β + 1) ^ 2 - 2 / (β + 1))

/-- Definitional expansion of `J01_a0`. -/
theorem J01_a0_def (β a₀ a₁ x₁ τ₁ : ℝ) :
    J01_a0 β a₀ a₁ x₁ τ₁ =
      (1 / (ssaltScale a₀ a₁ x₁ ^ β * (β + 1))) *
        (Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1)) *
          (-1 - (1 / (β + 1) ^ 2) *
              (((τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1)) ^ 2 +
                (2 * τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1) + 2) +
            (2 / (β + 1)) * ((τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1) + 1)) +
          1 + 2 / (β + 1) ^ 2 - 2 / (β + 1)) := rfl

/-- Closed-form second-stage component $J_{\tau_1, \tau_2}^\beta(a_0)$ from Theorem 2
(`\label{thm:asympa0}` and Appendix B). -/
@[expose] noncomputable def J12_a0 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  let L := ssaltScoreShiftL lam₁ lam₂ τ₁
  L ^ 2 * (1 / (lam₂ ^ β * (β + 1))) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) - Real.exp (-(τ₂ / lam₂) * (β + 1))) +
    (1 / (lam₂ ^ β * (β + 1) ^ 3)) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) *
          (((τ₁ / lam₂) * (β + 1)) ^ 2 + (2 * τ₁ / lam₂) * (β + 1) + 2) -
        Real.exp (-(τ₂ / lam₂) * (β + 1)) *
          (((τ₂ / lam₂) * (β + 1)) ^ 2 + (2 * τ₂ / lam₂) * (β + 1) + 2)) +
    (2 * L / (lam₂ ^ β * (β + 1) ^ 2)) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) * ((τ₁ / lam₂) * (β + 1) + 1) -
        Real.exp (-(τ₂ / lam₂) * (β + 1)) * ((τ₂ / lam₂) * (β + 1) + 1))

/-- Definitional expansion of `J12_a0`. -/
theorem J12_a0_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      let lam₁ := ssaltScale a₀ a₁ x₁
      let lam₂ := ssaltScale a₀ a₁ x₂
      let h := ceShift lam₁ lam₂ τ₁
      let L := ssaltScoreShiftL lam₁ lam₂ τ₁
      L ^ 2 * (1 / (lam₂ ^ β * (β + 1))) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) - Real.exp (-(τ₂ / lam₂) * (β + 1))) +
        (1 / (lam₂ ^ β * (β + 1) ^ 3)) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) *
              (((τ₁ / lam₂) * (β + 1)) ^ 2 + (2 * τ₁ / lam₂) * (β + 1) + 2) -
            Real.exp (-(τ₂ / lam₂) * (β + 1)) *
              (((τ₂ / lam₂) * (β + 1)) ^ 2 + (2 * τ₂ / lam₂) * (β + 1) + 2)) +
        (2 * L / (lam₂ ^ β * (β + 1) ^ 2)) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) * ((τ₁ / lam₂) * (β + 1) + 1) -
            Real.exp (-(τ₂ / lam₂) * (β + 1)) * ((τ₂ / lam₂) * (β + 1) + 1)) := rfl

/-- Closed-form censoring-atom component $J_{\tau_2}^\beta(a_0)$ from Theorem 2
(`\label{thm:asympa0}` and Appendix B). -/
@[expose] noncomputable def J2_a0 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  ((τ₂ + h) / lam₂) ^ 2 * Real.exp (-((τ₂ + h) / lam₂) * (β + 1))

/-- Definitional expansion of `J2_a0`. -/
theorem J2_a0_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J2_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      ((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) / ssaltScale a₀ a₁ x₂) ^ 2 *
        Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
          ssaltScale a₀ a₁ x₂) * (β + 1)) := rfl

/-- Total scalar sensitivity $J_\beta(a_0) = J_{0, \tau_1}^\beta(a_0) +
J_{\tau_1, \tau_2}^\beta(a_0) + J_{\tau_2}^\beta(a_0)$ from Theorem 2. -/
@[expose] noncomputable def J_a0 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  J01_a0 β a₀ a₁ x₁ τ₁ + J12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ + J2_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂

/-- Definitional expansion of `J_a0`. -/
theorem J_a0_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      J01_a0 β a₀ a₁ x₁ τ₁ + J12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ + J2_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ := rfl

/-- Closed-form first-stage score mean component $\xi_{0, \tau_1}^\beta(a_0)$ from Theorem 2
(`\label{thm:asympa0}` and Appendix B). -/
@[expose] noncomputable def xi01_a0 (β a₀ a₁ x₁ τ₁ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  (-1 / (lam₁ ^ β * (β + 1))) * (1 - Real.exp (-(τ₁ / lam₁) * (β + 1))) +
    (1 / (lam₁ ^ β * (β + 1) ^ 2)) *
      (1 - Real.exp (-(τ₁ / lam₁) * (β + 1)) * ((τ₁ / lam₁) * (β + 1) + 1))

/-- Definitional expansion of `xi01_a0`. -/
theorem xi01_a0_def (β a₀ a₁ x₁ τ₁ : ℝ) :
    xi01_a0 β a₀ a₁ x₁ τ₁ =
      (-1 / (ssaltScale a₀ a₁ x₁ ^ β * (β + 1))) *
          (1 - Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1))) +
        (1 / (ssaltScale a₀ a₁ x₁ ^ β * (β + 1) ^ 2)) *
          (1 - Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1)) *
            ((τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1) + 1)) := rfl

/-- Closed-form second-stage score mean component $\xi_{\tau_1, \tau_2}^\beta(a_0)$ from Theorem 2
(`\label{thm:asympa0}` and Appendix B). -/
@[expose] noncomputable def xi12_a0 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  let L := ssaltScoreShiftL lam₁ lam₂ τ₁
  (L / (lam₂ ^ β * (β + 1))) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) - Real.exp (-(τ₂ / lam₂) * (β + 1))) +
    (1 / (lam₂ ^ β * (β + 1) ^ 2)) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) * ((τ₁ / lam₂) * (β + 1) + 1) -
        Real.exp (-(τ₂ / lam₂) * (β + 1)) * ((τ₂ / lam₂) * (β + 1) + 1))

/-- Definitional expansion of `xi12_a0`. -/
theorem xi12_a0_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    xi12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      let lam₁ := ssaltScale a₀ a₁ x₁
      let lam₂ := ssaltScale a₀ a₁ x₂
      let h := ceShift lam₁ lam₂ τ₁
      let L := ssaltScoreShiftL lam₁ lam₂ τ₁
      (L / (lam₂ ^ β * (β + 1))) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) - Real.exp (-(τ₂ / lam₂) * (β + 1))) +
        (1 / (lam₂ ^ β * (β + 1) ^ 2)) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) * ((τ₁ / lam₂) * (β + 1) + 1) -
            Real.exp (-(τ₂ / lam₂) * (β + 1)) * ((τ₂ / lam₂) * (β + 1) + 1)) := rfl

/-- Closed-form censoring-atom score mean component $\xi_{\tau_2}^\beta(a_0)$ from Theorem 2
(`\label{thm:asympa0}` and Appendix B). -/
@[expose] noncomputable def xi2_a0 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  ((τ₂ + h) / lam₂) * Real.exp (-((τ₂ + h) / lam₂) * (β + 1))

/-- Definitional expansion of `xi2_a0`. -/
theorem xi2_a0_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    xi2_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      ((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) / ssaltScale a₀ a₁ x₂) *
        Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
          ssaltScale a₀ a₁ x₂) * (β + 1)) := rfl

/-- Total score mean $\xi_\beta(a_0) = \xi_{0, \tau_1}^\beta(a_0) +
\xi_{\tau_1, \tau_2}^\beta(a_0) + \xi_{\tau_2}^\beta(a_0)$ from Theorem 2. -/
@[expose] noncomputable def xi_a0 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  xi01_a0 β a₀ a₁ x₁ τ₁ + xi12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ + xi2_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂

/-- Definitional expansion of `xi_a0`. -/
theorem xi_a0_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    xi_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      xi01_a0 β a₀ a₁ x₁ τ₁ + xi12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ + xi2_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ := rfl

/-- Scalar variability $K_\beta(a_0) = J_{2\beta}(a_0) - \xi_\beta(a_0)^2$ from Theorem 2. -/
@[expose] noncomputable def K_a0 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  J_a0 (2 * β) a₀ a₁ x₁ x₂ τ₁ τ₂ - xi_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ ^ 2

/-- Definitional expansion of `K_a0`. -/
theorem K_a0_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    K_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      J_a0 (2 * β) a₀ a₁ x₁ x₂ τ₁ τ₂ - xi_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ ^ 2 := rfl

/-- Appendix B derivation of $J_{0, \tau_1}^\beta(a_0)$:
$$\int_0^{\tau_1} \left(\frac{t}{\lambda_1} - 1\right)^2 f_1(t|\lambda_1)^{\beta+1}\,dt =
J_{0, \tau_1}^\beta(a_0).$$ -/
theorem integral_score1_a0_sq_mul_rpow_eq_J01_a0 (β a₀ a₁ x₁ τ₁ : ℝ) (hβ : β + 1 ≠ 0) :
    (∫ t in (0 : ℝ)..τ₁, score1_a0 (ssaltScale a₀ a₁ x₁) t ^ 2 *
        expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) =
      J01_a0 β a₀ a₁ x₁ τ₁ := by
  have hlam₁ : 0 < ssaltScale a₀ a₁ x₁ := ssaltScale_pos a₀ a₁ x₁
  have hc : (β + 1) / ssaltScale a₀ a₁ x₁ ≠ 0 := div_ne_zero hβ hlam₁.ne'
  have hcongr : (fun t : ℝ ↦
      score1_a0 (ssaltScale a₀ a₁ x₁) t ^ 2 * expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) =
      fun t : ℝ ↦ (1 / ssaltScale a₀ a₁ x₁ ^ (β + 1)) *
        ((1 + (-2 / ssaltScale a₀ a₁ x₁) * t + (1 / ssaltScale a₀ a₁ x₁ ^ 2) * t ^ 2) *
          Real.exp (-((β + 1) / ssaltScale a₀ a₁ x₁) * t)) := by
    ext t
    rw [expBranchPdf_rpow_eq hlam₁ t β]
    unfold score1_a0
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral_quadratic_mul_exp_neg_mul hc 1 (-2 / ssaltScale a₀ a₁ x₁)
      (1 / ssaltScale a₀ a₁ x₁ ^ 2) 0 τ₁]
  have h0 : -((β + 1) / ssaltScale a₀ a₁ x₁) * 0 = 0 := by ring
  have h1 : -((β + 1) / ssaltScale a₀ a₁ x₁) * τ₁ = -(τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1) := by ring
  have h2 : ((β + 1) / ssaltScale a₀ a₁ x₁) * 0 = 0 := by ring
  have h3 : ((β + 1) / ssaltScale a₀ a₁ x₁) * τ₁ = (τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1) := by ring
  rw [h0, Real.exp_zero, h1, h2, h3, J01_a0_def, Real.rpow_add_one hlam₁.ne' β]
  have hpow : ssaltScale a₀ a₁ x₁ ^ β ≠ 0 := (Real.rpow_pos_of_pos hlam₁ β).ne'
  field_simp [hpow, hlam₁.ne', hβ]
  ring

/-- Appendix B derivation of $J_{\tau_1, \tau_2}^\beta(a_0)$:
$$\int_{\tau_1}^{\tau_2} \left(L + \frac{t}{\lambda_2}\right)^2
f_2(t+h|\boldsymbol{\lambda})^{\beta+1}\,dt = J_{\tau_1, \tau_2}^\beta(a_0).$$ -/
theorem integral_score2_a0_sq_mul_rpow_eq_J12_a0 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (hβ : β + 1 ≠ 0) :
    (∫ t in τ₁..τ₂, score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t ^ 2 *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
      J12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  have hlam₂ : ssaltScale a₀ a₁ x₂ ≠ 0 := ssaltScale_ne_zero a₀ a₁ x₂
  have hcongr : (fun t : ℝ ↦
      score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t ^ 2 *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
      fun t : ℝ ↦
        (ssaltScoreShiftL (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ ^ 2 +
          (2 * ssaltScoreShiftL (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ /
            ssaltScale a₀ a₁ x₂) * t +
          (1 / ssaltScale a₀ a₁ x₂ ^ 2) * t ^ 2) *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1) := by
    ext t; unfold score2_a0; ring
  rw [hcongr, intervalIntegral_quadratic_mul_shifted_expBranchPdf_rpow β a₀ a₁ x₁ x₂ τ₁ τ₂ _ _ _ hβ,
    J12_a0_def]
  dsimp only
  field_simp [hlam₂]
  ring

/-- Appendix B derivation of $J_{\tau_2}^\beta(a_0)$. -/
theorem scoreSurv_a0_sq_mul_rpow_eq_J2_a0 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    scoreSurv_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ 2 *
        ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) =
      J2_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold scoreSurv_a0 J2_a0
  rw [ssaltSurvivalMass_eq_exp, ← Real.exp_mul, neg_div]

/-- Appendix B derivation of $\xi_{0, \tau_1}^\beta(a_0)$:
$$\int_0^{\tau_1} \left(\frac{t}{\lambda_1} - 1\right) f_1(t|\lambda_1)^{\beta+1}\,dt =
\xi_{0, \tau_1}^\beta(a_0).$$ -/
theorem integral_score1_a0_mul_rpow_eq_xi01_a0 (β a₀ a₁ x₁ τ₁ : ℝ) (hβ : β + 1 ≠ 0) :
    (∫ t in (0 : ℝ)..τ₁, score1_a0 (ssaltScale a₀ a₁ x₁) t *
        expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) =
      xi01_a0 β a₀ a₁ x₁ τ₁ := by
  have hlam₁ : 0 < ssaltScale a₀ a₁ x₁ := ssaltScale_pos a₀ a₁ x₁
  have hc : (β + 1) / ssaltScale a₀ a₁ x₁ ≠ 0 := div_ne_zero hβ hlam₁.ne'
  have hcongr : (fun t : ℝ ↦
      score1_a0 (ssaltScale a₀ a₁ x₁) t * expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) =
      fun t : ℝ ↦ (1 / ssaltScale a₀ a₁ x₁ ^ (β + 1)) *
        ((-1 + (1 / ssaltScale a₀ a₁ x₁) * t + 0 * t ^ 2) *
          Real.exp (-((β + 1) / ssaltScale a₀ a₁ x₁) * t)) := by
    ext t
    rw [expBranchPdf_rpow_eq hlam₁ t β]
    unfold score1_a0
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral_quadratic_mul_exp_neg_mul hc (-1) (1 / ssaltScale a₀ a₁ x₁) 0 0 τ₁]
  have h0 : -((β + 1) / ssaltScale a₀ a₁ x₁) * 0 = 0 := by ring
  have h1 : -((β + 1) / ssaltScale a₀ a₁ x₁) * τ₁ = -(τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1) := by ring
  have h2 : ((β + 1) / ssaltScale a₀ a₁ x₁) * 0 = 0 := by ring
  have h3 : ((β + 1) / ssaltScale a₀ a₁ x₁) * τ₁ = (τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1) := by ring
  rw [h0, Real.exp_zero, h1, h2, h3, xi01_a0_def, Real.rpow_add_one hlam₁.ne' β]
  have hpow : ssaltScale a₀ a₁ x₁ ^ β ≠ 0 := (Real.rpow_pos_of_pos hlam₁ β).ne'
  field_simp [hpow, hlam₁.ne', hβ]
  ring

/-- Appendix B derivation of $\xi_{\tau_1, \tau_2}^\beta(a_0)$:
$$\int_{\tau_1}^{\tau_2} \left(L + \frac{t}{\lambda_2}\right)
f_2(t+h|\boldsymbol{\lambda})^{\beta+1}\,dt = \xi_{\tau_1, \tau_2}^\beta(a_0).$$ -/
theorem integral_score2_a0_mul_rpow_eq_xi12_a0 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (hβ : β + 1 ≠ 0) :
    (∫ t in τ₁..τ₂, score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
      xi12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  have hlam₂ : ssaltScale a₀ a₁ x₂ ≠ 0 := ssaltScale_ne_zero a₀ a₁ x₂
  have hcongr : (fun t : ℝ ↦
      score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
      fun t : ℝ ↦
        (ssaltScoreShiftL (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ +
          (1 / ssaltScale a₀ a₁ x₂) * t + 0 * t ^ 2) *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1) := by
    ext t; unfold score2_a0; ring
  rw [hcongr, intervalIntegral_quadratic_mul_shifted_expBranchPdf_rpow β a₀ a₁ x₁ x₂ τ₁ τ₂ _ _ _ hβ,
    xi12_a0_def]
  dsimp only
  field_simp [hlam₂]
  ring

/-- Appendix B derivation of $\xi_{\tau_2}^\beta(a_0)$. -/
theorem scoreSurv_a0_mul_rpow_eq_xi2_a0 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    scoreSurv_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ *
        ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) =
      xi2_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold scoreSurv_a0 xi2_a0
  rw [ssaltSurvivalMass_eq_exp, ← Real.exp_mul, neg_div]

/-- Corollary 3 closed-form first-stage Fisher information component $J_{0, \tau_1}^0(a_0)$
(Appendix C). -/
@[expose] noncomputable def J01_zero_a0 (a₀ a₁ x₁ τ₁ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  1 - Real.exp (-(τ₁ / lam₁)) * (1 + (τ₁ / lam₁) ^ 2)

/-- Corollary 3 closed-form second-stage Fisher information component $J_{\tau_1, \tau_2}^0(a_0)$
(Appendix C). -/
@[expose] noncomputable def J12_zero_a0 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  let L := ssaltScoreShiftL lam₁ lam₂ τ₁
  L ^ 2 * Real.exp (-(h / lam₂)) * (Real.exp (-(τ₁ / lam₂)) - Real.exp (-(τ₂ / lam₂))) +
    Real.exp (-(h / lam₂)) *
      (Real.exp (-(τ₁ / lam₂)) * ((τ₁ / lam₂) ^ 2 + (2 / lam₂) * τ₁ + 2) -
        Real.exp (-(τ₂ / lam₂)) * ((τ₂ / lam₂) ^ 2 + (2 / lam₂) * τ₂ + 2)) +
    2 * L * Real.exp (-(h / lam₂)) *
      (Real.exp (-(τ₁ / lam₂)) * (τ₁ / lam₂ + 1) - Real.exp (-(τ₂ / lam₂)) * (τ₂ / lam₂ + 1))

/-- Corollary 3 closed-form censoring-atom Fisher information component $J_{\tau_2}^0(a_0)$
(Appendix C). -/
@[expose] noncomputable def J2_zero_a0 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  ((τ₂ + h) / lam₂) ^ 2 * Real.exp (-((τ₂ + h) / lam₂))

/-- Corollary 3 total Fisher information $J_0(a_0) = J_{0, \tau_1}^0(a_0) +
J_{\tau_1, \tau_2}^0(a_0) + J_{\tau_2}^0(a_0)$ (Appendix C). -/
@[expose] noncomputable def J_zero_a0 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  J01_zero_a0 a₀ a₁ x₁ τ₁ + J12_zero_a0 a₀ a₁ x₁ x₂ τ₁ τ₂ + J2_zero_a0 a₀ a₁ x₁ x₂ τ₁ τ₂

@[simp]
theorem J01_a0_zero_eq_J01_zero_a0 (a₀ a₁ x₁ τ₁ : ℝ) :
    J01_a0 0 a₀ a₁ x₁ τ₁ = J01_zero_a0 a₀ a₁ x₁ τ₁ := by
  unfold J01_a0 J01_zero_a0
  dsimp only
  simp only [Real.rpow_zero, zero_add, mul_one]
  ring

@[simp]
theorem J12_a0_zero_eq_J12_zero_a0 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J12_a0 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = J12_zero_a0 a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold J12_a0 J12_zero_a0
  dsimp only
  simp only [Real.rpow_zero, zero_add, mul_one]
  ring

@[simp]
theorem J2_a0_zero_eq_J2_zero_a0 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J2_a0 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = J2_zero_a0 a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold J2_a0 J2_zero_a0
  dsimp only
  simp only [zero_add, mul_one]

/-- Corollary 3 / Appendix C: at $\beta = 0$, $J_\beta(a_0)$ reduces to $J_0(a_0)$. -/
@[simp]
theorem J_a0_zero_eq_J_zero_a0 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J_a0 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = J_zero_a0 a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold J_a0 J_zero_a0
  rw [J01_a0_zero_eq_J01_zero_a0, J12_a0_zero_eq_J12_zero_a0, J2_a0_zero_eq_J2_zero_a0]

theorem exp_neg_ceShift_mul_exp_neg_tau1 (a₀ a₁ x₁ x₂ τ₁ : ℝ) :
    Real.exp (-(ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ / ssaltScale a₀ a₁ x₂)) *
        Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₂)) =
      Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁)) := by
  rw [← Real.exp_add]
  congr 1
  have h1 : -(ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ / ssaltScale a₀ a₁ x₂) +
      -(τ₁ / ssaltScale a₀ a₁ x₂) =
      -((τ₁ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) / ssaltScale a₀ a₁ x₂) := by
    ring
  rw [h1, add_ceShift_div_eq (ssaltScale_ne_zero a₀ a₁ x₁) (ssaltScale_ne_zero a₀ a₁ x₂)]

theorem exp_neg_ceShift_mul_exp_neg_tau2 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    Real.exp (-(ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ / ssaltScale a₀ a₁ x₂)) *
        Real.exp (-(τ₂ / ssaltScale a₀ a₁ x₂)) =
      Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
        ssaltScale a₀ a₁ x₂)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Appendix C: at $\beta = 0$, the expected score $\xi_0(a_0)$ vanishes identically. -/
@[simp]
theorem xi_a0_zero_eq_zero (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    xi_a0 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = 0 := by
  unfold xi_a0 xi01_a0 xi12_a0 xi2_a0
  dsimp only
  simp only [Real.rpow_zero, zero_add, mul_one, one_pow]
  have he1 := exp_neg_ceShift_mul_exp_neg_tau1 a₀ a₁ x₁ x₂ τ₁
  have he2 := exp_neg_ceShift_mul_exp_neg_tau2 a₀ a₁ x₁ x₂ τ₁ τ₂
  have htau2 := tau2_add_ceShift_div_eq (ssaltScale_ne_zero a₀ a₁ x₁)
    (ssaltScale_ne_zero a₀ a₁ x₂) τ₁ τ₂
  unfold ssaltScoreShiftL
  linear_combination
    (τ₁ / ssaltScale a₀ a₁ x₁) * he1 -
      (τ₂ / ssaltScale a₀ a₁ x₂ + τ₁ / ssaltScale a₀ a₁ x₁ - τ₁ / ssaltScale a₀ a₁ x₂) * he2 +
      Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
        ssaltScale a₀ a₁ x₂)) * htau2

/-- Corollary 3 / Appendix C: at $\beta = 0$, $K_0(a_0) = J_0(a_0)$. -/
@[simp]
theorem K_a0_zero_eq_J_zero_a0 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    K_a0 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = J_zero_a0 a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold K_a0
  simp [xi_a0_zero_eq_zero, J_a0_zero_eq_J_zero_a0]

/-- Exact telescoping simplification of the marginal Fisher information $J_0(a_0)$:
$$J_0(a_0) = 1 - \exp\left(-\frac{\tau_2 + h}{\lambda_2}\right).$$ -/
theorem J_zero_a0_eq_one_sub_survival (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J_zero_a0 a₀ a₁ x₁ x₂ τ₁ τ₂ =
      1 - Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
        ssaltScale a₀ a₁ x₂)) := by
  unfold J_zero_a0 J01_zero_a0 J12_zero_a0 J2_zero_a0
  dsimp only
  have he1 := exp_neg_ceShift_mul_exp_neg_tau1 a₀ a₁ x₁ x₂ τ₁
  have he2 := exp_neg_ceShift_mul_exp_neg_tau2 a₀ a₁ x₁ x₂ τ₁ τ₂
  have htau2 := tau2_add_ceShift_div_eq (ssaltScale_ne_zero a₀ a₁ x₁)
    (ssaltScale_ne_zero a₀ a₁ x₂) τ₁ τ₂
  have h2m : (2 / ssaltScale a₀ a₁ x₂) * τ₁ = 2 * (τ₁ / ssaltScale a₀ a₁ x₂) := by ring
  have h2m' : (2 / ssaltScale a₀ a₁ x₂) * τ₂ = 2 * (τ₂ / ssaltScale a₀ a₁ x₂) := by ring
  rw [h2m, h2m']
  unfold ssaltScoreShiftL
  linear_combination
    (1 + (τ₁ / ssaltScale a₀ a₁ x₁) ^ 2) * he1 -
      (1 + (τ₂ / ssaltScale a₀ a₁ x₂ + τ₁ / ssaltScale a₀ a₁ x₁ -
        τ₁ / ssaltScale a₀ a₁ x₂) ^ 2) * he2 +
      ((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) / ssaltScale a₀ a₁ x₂ +
        (τ₂ / ssaltScale a₀ a₁ x₂ + τ₁ / ssaltScale a₀ a₁ x₁ - τ₁ / ssaltScale a₀ a₁ x₂)) *
        Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
          ssaltScale a₀ a₁ x₂)) * htau2

/-- For $0 < \tau_1 \le \tau_2$, the marginal Fisher information $J_0(a_0)$ is strictly positive. -/
theorem J_zero_a0_pos {a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ ≤ τ₂) :
    0 < J_zero_a0 a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [J_zero_a0_eq_one_sub_survival]
  have hpos : 0 < (τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
      ssaltScale a₀ a₁ x₂ :=
    div_pos (tau2_add_ceShift_pos (ssaltScale_pos a₀ a₁ x₁) (ssaltScale_pos a₀ a₁ x₂) hτ₁ hτ₂)
      (ssaltScale_pos a₀ a₁ x₂)
  have hexp : Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
      ssaltScale a₀ a₁ x₂)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
  linarith

/-! ### 4. Theorem 4 (`\label{thm:asympa1}`, Appendix D) and Corollary 5 (Appendix E) -/

/-- Closed-form first-stage component $J_{0, \tau_1}^\beta(a_1)$ from Theorem 4
(`\label{thm:asympa1}` and Appendix D). -/
@[expose] noncomputable def J01_a1 (β a₀ a₁ x₁ τ₁ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  (x₁ ^ 2 / (lam₁ ^ β * (β + 1))) *
    (Real.exp (-(τ₁ * (β + 1) / lam₁)) *
      (-1 - (1 / (β + 1) ^ 2) *
          ((τ₁ * (β + 1) / lam₁) ^ 2 + (2 * (β + 1) * τ₁ / lam₁) + 2) +
        (2 / (β + 1)) * (τ₁ * (β + 1) / lam₁ + 1)) +
      1 + 2 / (β + 1) ^ 2 - 2 / (β + 1))

theorem J01_a1_eq_sq_mul_J01_a0 (β a₀ a₁ x₁ τ₁ : ℝ) :
    J01_a1 β a₀ a₁ x₁ τ₁ = x₁ ^ 2 * J01_a0 β a₀ a₁ x₁ τ₁ := by
  unfold J01_a1 J01_a0
  dsimp only
  have he : -(τ₁ * (β + 1) / ssaltScale a₀ a₁ x₁) =
      -(τ₁ / ssaltScale a₀ a₁ x₁) * (β + 1) := by ring
  rw [he]
  ring

/-- Closed-form second-stage component $J_{\tau_1, \tau_2}^\beta(a_1)$ from Theorem 4
(`\label{thm:asympa1}` and Appendix D). -/
@[expose] noncomputable def J12_a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  let LStar := ssaltScoreShiftLStar lam₁ lam₂ x₁ x₂ τ₁
  LStar ^ 2 * (1 / (lam₂ ^ β * (β + 1))) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) - Real.exp (-(τ₂ / lam₂) * (β + 1))) +
    (x₂ ^ 2 / (lam₂ ^ β * (β + 1) ^ 3)) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) *
          (((τ₁ / lam₂) * (β + 1)) ^ 2 + (2 * τ₁ / lam₂) * (β + 1) + 2) -
        Real.exp (-(τ₂ / lam₂) * (β + 1)) *
          (((τ₂ / lam₂) * (β + 1)) ^ 2 + (2 * τ₂ / lam₂) * (β + 1) + 2)) +
    (2 * LStar * x₂ / (lam₂ ^ β * (β + 1) ^ 2)) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) * ((τ₁ / lam₂) * (β + 1) + 1) -
        Real.exp (-(τ₂ / lam₂) * (β + 1)) * ((τ₂ / lam₂) * (β + 1) + 1))

/-- Definitional expansion of `J12_a1`. -/
theorem J12_a1_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      let lam₁ := ssaltScale a₀ a₁ x₁
      let lam₂ := ssaltScale a₀ a₁ x₂
      let h := ceShift lam₁ lam₂ τ₁
      let LStar := ssaltScoreShiftLStar lam₁ lam₂ x₁ x₂ τ₁
      LStar ^ 2 * (1 / (lam₂ ^ β * (β + 1))) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) - Real.exp (-(τ₂ / lam₂) * (β + 1))) +
        (x₂ ^ 2 / (lam₂ ^ β * (β + 1) ^ 3)) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) *
              (((τ₁ / lam₂) * (β + 1)) ^ 2 + (2 * τ₁ / lam₂) * (β + 1) + 2) -
            Real.exp (-(τ₂ / lam₂) * (β + 1)) *
              (((τ₂ / lam₂) * (β + 1)) ^ 2 + (2 * τ₂ / lam₂) * (β + 1) + 2)) +
        (2 * LStar * x₂ / (lam₂ ^ β * (β + 1) ^ 2)) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) * ((τ₁ / lam₂) * (β + 1) + 1) -
            Real.exp (-(τ₂ / lam₂) * (β + 1)) * ((τ₂ / lam₂) * (β + 1) + 1)) := rfl

/-- Closed-form censoring-atom component $J_{\tau_2}^\beta(a_1)$ from Theorem 4
(`\label{thm:asympa1}` and Appendix D). -/
@[expose] noncomputable def J2_a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  ((τ₂ / lam₂) * x₂ + (τ₁ / lam₁) * x₁ - (τ₁ / lam₂) * x₂) ^ 2 *
    Real.exp (-((τ₂ + h) / lam₂) * (β + 1))

/-- Total scalar sensitivity $J_\beta(a_1) = J_{0, \tau_1}^\beta(a_1) +
J_{\tau_1, \tau_2}^\beta(a_1) + J_{\tau_2}^\beta(a_1)$ from Theorem 4. -/
@[expose] noncomputable def J_a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  J01_a1 β a₀ a₁ x₁ τ₁ + J12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ + J2_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂

/-- Definitional expansion of `J_a1`. -/
theorem J_a1_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      J01_a1 β a₀ a₁ x₁ τ₁ + J12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ + J2_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := rfl

/-- Closed-form first-stage score mean component $\xi_{0, \tau_1}^\beta(a_1)$ from Theorem 4
(`\label{thm:asympa1}` and Appendix D). -/
@[expose] noncomputable def xi01_a1 (β a₀ a₁ x₁ τ₁ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  (-x₁ / (lam₁ ^ β * (β + 1))) * (1 - Real.exp (-(τ₁ / lam₁) * (β + 1))) +
    (x₁ / (lam₁ ^ β * (β + 1) ^ 2)) *
      (1 - Real.exp (-(τ₁ / lam₁) * (β + 1)) * ((τ₁ / lam₁) * (β + 1) + 1))

theorem xi01_a1_eq_mul_xi01_a0 (β a₀ a₁ x₁ τ₁ : ℝ) :
    xi01_a1 β a₀ a₁ x₁ τ₁ = x₁ * xi01_a0 β a₀ a₁ x₁ τ₁ := by
  unfold xi01_a1 xi01_a0
  dsimp only
  ring

/-- Closed-form second-stage score mean component $\xi_{\tau_1, \tau_2}^\beta(a_1)$ from Theorem 4
(`\label{thm:asympa1}` and Appendix D). -/
@[expose] noncomputable def xi12_a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  let LStar := ssaltScoreShiftLStar lam₁ lam₂ x₁ x₂ τ₁
  LStar * (1 / (lam₂ ^ β * (β + 1))) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) - Real.exp (-(τ₂ / lam₂) * (β + 1))) +
    (x₂ / (lam₂ ^ β * (β + 1) ^ 2)) * Real.exp (-(h / lam₂) * (β + 1)) *
      (Real.exp (-(τ₁ / lam₂) * (β + 1)) * ((τ₁ / lam₂) * (β + 1) + 1) -
        Real.exp (-(τ₂ * (β + 1) / lam₂)) * ((τ₂ / lam₂) * (β + 1) + 1))

/-- Definitional expansion of `xi12_a1`. -/
theorem xi12_a1_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    xi12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      let lam₁ := ssaltScale a₀ a₁ x₁
      let lam₂ := ssaltScale a₀ a₁ x₂
      let h := ceShift lam₁ lam₂ τ₁
      let LStar := ssaltScoreShiftLStar lam₁ lam₂ x₁ x₂ τ₁
      LStar * (1 / (lam₂ ^ β * (β + 1))) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) - Real.exp (-(τ₂ / lam₂) * (β + 1))) +
        (x₂ / (lam₂ ^ β * (β + 1) ^ 2)) * Real.exp (-(h / lam₂) * (β + 1)) *
          (Real.exp (-(τ₁ / lam₂) * (β + 1)) * ((τ₁ / lam₂) * (β + 1) + 1) -
            Real.exp (-(τ₂ * (β + 1) / lam₂)) * ((τ₂ / lam₂) * (β + 1) + 1)) := rfl

/-- Closed-form censoring-atom score mean component $\xi_{\tau_2}^\beta(a_1)$ from Theorem 4
(`\label{thm:asympa1}` and Appendix D). -/
@[expose] noncomputable def xi2_a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  ((τ₂ / lam₂) * x₂ + (τ₁ / lam₁) * x₁ - (τ₁ / lam₂) * x₂) *
    Real.exp (-((τ₂ + h) / lam₂) * (β + 1))

/-- Total score mean $\xi_\beta(a_1) = \xi_{0, \tau_1}^\beta(a_1) +
\xi_{\tau_1, \tau_2}^\beta(a_1) + \xi_{\tau_2}^\beta(a_1)$ from Theorem 4. -/
@[expose] noncomputable def xi_a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  xi01_a1 β a₀ a₁ x₁ τ₁ + xi12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ + xi2_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂

/-- Scalar variability $K_\beta(a_1) = J_{2\beta}(a_1) - \xi_\beta(a_1)^2$ from Theorem 4. -/
@[expose] noncomputable def K_a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  J_a1 (2 * β) a₀ a₁ x₁ x₂ τ₁ τ₂ - xi_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ ^ 2

/-- Appendix D derivation of $J_{0, \tau_1}^\beta(a_1)$. -/
theorem integral_score1_a1_sq_mul_rpow_eq_J01_a1 (β a₀ a₁ x₁ τ₁ : ℝ) (hβ : β + 1 ≠ 0) :
    (∫ t in (0 : ℝ)..τ₁, score1_a1 (ssaltScale a₀ a₁ x₁) x₁ t ^ 2 *
        expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) =
      J01_a1 β a₀ a₁ x₁ τ₁ := by
  have hcongr : (fun t : ℝ ↦
      score1_a1 (ssaltScale a₀ a₁ x₁) x₁ t ^ 2 * expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) =
      fun t : ℝ ↦ x₁ ^ 2 *
        (score1_a0 (ssaltScale a₀ a₁ x₁) t ^ 2 *
          expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) := by
    ext t; unfold score1_a1 score1_a0; ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_score1_a0_sq_mul_rpow_eq_J01_a0 β a₀ a₁ x₁ τ₁ hβ, J01_a1_eq_sq_mul_J01_a0]

/-- Appendix D derivation of $J_{\tau_1, \tau_2}^\beta(a_1)$. -/
theorem integral_score2_a1_sq_mul_rpow_eq_J12_a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (hβ : β + 1 ≠ 0) :
    (∫ t in τ₁..τ₂, score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t ^ 2 *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
      J12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  have hlam₂ : ssaltScale a₀ a₁ x₂ ≠ 0 := ssaltScale_ne_zero a₀ a₁ x₂
  have hcongr : (fun t : ℝ ↦
      score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t ^ 2 *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
      fun t : ℝ ↦
        (ssaltScoreShiftLStar (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ ^ 2 +
          (2 * ssaltScoreShiftLStar (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ * x₂ /
            ssaltScale a₀ a₁ x₂) * t +
          (x₂ ^ 2 / ssaltScale a₀ a₁ x₂ ^ 2) * t ^ 2) *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1) := by
    ext t; unfold score2_a1; ring
  rw [hcongr, intervalIntegral_quadratic_mul_shifted_expBranchPdf_rpow β a₀ a₁ x₁ x₂ τ₁ τ₂ _ _ _ hβ,
    J12_a1_def]
  dsimp only
  field_simp [hlam₂]
  ring

/-- Appendix D derivation of $J_{\tau_2}^\beta(a_1)$. -/
theorem scoreSurv_a1_sq_mul_rpow_eq_J2_a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    scoreSurv_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ τ₂ ^ 2 *
        ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) =
      J2_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold scoreSurv_a1 J2_a1
  rw [ssaltSurvivalMass_eq_exp, ← Real.exp_mul, neg_div]

/-- Appendix D derivation of $\xi_{0, \tau_1}^\beta(a_1)$. -/
theorem integral_score1_a1_mul_rpow_eq_xi01_a1 (β a₀ a₁ x₁ τ₁ : ℝ) (hβ : β + 1 ≠ 0) :
    (∫ t in (0 : ℝ)..τ₁, score1_a1 (ssaltScale a₀ a₁ x₁) x₁ t *
        expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) =
      xi01_a1 β a₀ a₁ x₁ τ₁ := by
  have hcongr : (fun t : ℝ ↦
      score1_a1 (ssaltScale a₀ a₁ x₁) x₁ t * expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) =
      fun t : ℝ ↦ x₁ *
        (score1_a0 (ssaltScale a₀ a₁ x₁) t * expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) := by
    ext t; unfold score1_a1 score1_a0; ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_score1_a0_mul_rpow_eq_xi01_a0 β a₀ a₁ x₁ τ₁ hβ, xi01_a1_eq_mul_xi01_a0]

/-- Appendix D derivation of $\xi_{\tau_1, \tau_2}^\beta(a_1)$. -/
theorem integral_score2_a1_mul_rpow_eq_xi12_a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (hβ : β + 1 ≠ 0) :
    (∫ t in τ₁..τ₂, score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
      xi12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  have hlam₂ : ssaltScale a₀ a₁ x₂ ≠ 0 := ssaltScale_ne_zero a₀ a₁ x₂
  have hcongr : (fun t : ℝ ↦
      score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) =
      fun t : ℝ ↦
        (ssaltScoreShiftLStar (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ +
          (x₂ / ssaltScale a₀ a₁ x₂) * t + 0 * t ^ 2) *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1) := by
    ext t; unfold score2_a1; ring
  have he2' : -(τ₂ * (β + 1) / ssaltScale a₀ a₁ x₂) =
      -(τ₂ / ssaltScale a₀ a₁ x₂) * (β + 1) := by ring
  rw [hcongr, intervalIntegral_quadratic_mul_shifted_expBranchPdf_rpow β a₀ a₁ x₁ x₂ τ₁ τ₂ _ _ _ hβ,
    xi12_a1_def]
  dsimp only
  rw [he2']
  field_simp [hlam₂]
  ring

/-- Appendix D derivation of $\xi_{\tau_2}^\beta(a_1)$. -/
theorem scoreSurv_a1_mul_rpow_eq_xi2_a1 (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    scoreSurv_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ τ₂ *
        ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) =
      xi2_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold scoreSurv_a1 xi2_a1
  rw [ssaltSurvivalMass_eq_exp, ← Real.exp_mul, neg_div]

/-- Corollary 5 closed-form first-stage Fisher information component $J_{0, \tau_1}^0(a_1)$
(Appendix E). -/
@[expose] noncomputable def J01_zero_a1 (a₀ a₁ x₁ τ₁ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  x₁ ^ 2 * (1 - Real.exp (-(τ₁ / lam₁)) * (1 + (τ₁ / lam₁) ^ 2))

/-- Corollary 5 closed-form second-stage Fisher information component $J_{\tau_1, \tau_2}^0(a_1)$
(Appendix E). -/
@[expose] noncomputable def J12_zero_a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  let LStar := ssaltScoreShiftLStar lam₁ lam₂ x₁ x₂ τ₁
  LStar ^ 2 * Real.exp (-(h / lam₂)) * (Real.exp (-(τ₁ / lam₂)) - Real.exp (-(τ₂ / lam₂))) +
    x₂ ^ 2 * Real.exp (-(h / lam₂)) *
      (Real.exp (-(τ₁ / lam₂)) * ((τ₁ / lam₂) ^ 2 + 2 * τ₁ / lam₂ + 2) -
        Real.exp (-(τ₂ / lam₂)) * ((τ₂ / lam₂) ^ 2 + 2 * τ₂ / lam₂ + 2)) +
    2 * LStar * x₂ * Real.exp (-(h / lam₂)) *
      (Real.exp (-(τ₁ / lam₂)) * (τ₁ / lam₂ + 1) - Real.exp (-(τ₂ / lam₂)) * (τ₂ / lam₂ + 1))

/-- Corollary 5 closed-form censoring-atom Fisher information component $J_{\tau_2}^0(a_1)$
(Appendix E). -/
@[expose] noncomputable def J2_zero_a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  let lam₁ := ssaltScale a₀ a₁ x₁
  let lam₂ := ssaltScale a₀ a₁ x₂
  let h := ceShift lam₁ lam₂ τ₁
  ((τ₂ / lam₂) * x₂ + (τ₁ / lam₁) * x₁ - (τ₁ / lam₂) * x₂) ^ 2 * Real.exp (-((τ₂ + h) / lam₂))

/-- Corollary 5 total Fisher information $J_0(a_1) = J_{0, \tau_1}^0(a_1) +
J_{\tau_1, \tau_2}^0(a_1) + J_{\tau_2}^0(a_1)$ (Appendix E). -/
@[expose] noncomputable def J_zero_a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : ℝ :=
  J01_zero_a1 a₀ a₁ x₁ τ₁ + J12_zero_a1 a₀ a₁ x₁ x₂ τ₁ τ₂ + J2_zero_a1 a₀ a₁ x₁ x₂ τ₁ τ₂

@[simp]
theorem J01_a1_zero_eq_J01_zero_a1 (a₀ a₁ x₁ τ₁ : ℝ) :
    J01_a1 0 a₀ a₁ x₁ τ₁ = J01_zero_a1 a₀ a₁ x₁ τ₁ := by
  rw [J01_a1_eq_sq_mul_J01_a0, J01_a0_zero_eq_J01_zero_a0]
  rfl

@[simp]
theorem J12_a1_zero_eq_J12_zero_a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J12_a1 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = J12_zero_a1 a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold J12_a1 J12_zero_a1
  dsimp only
  simp only [Real.rpow_zero, zero_add, mul_one]
  ring

@[simp]
theorem J2_a1_zero_eq_J2_zero_a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J2_a1 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = J2_zero_a1 a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold J2_a1 J2_zero_a1
  dsimp only
  simp only [zero_add, mul_one]

/-- Corollary 5 / Appendix E: at $\beta = 0$, $J_\beta(a_1)$ reduces to $J_0(a_1)$. -/
@[simp]
theorem J_a1_zero_eq_J_zero_a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J_a1 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = J_zero_a1 a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold J_a1 J_zero_a1
  rw [J01_a1_zero_eq_J01_zero_a1, J12_a1_zero_eq_J12_zero_a1, J2_a1_zero_eq_J2_zero_a1]

/-- Appendix E: at $\beta = 0$, the expected score $\xi_0(a_1)$ vanishes identically. -/
@[simp]
theorem xi_a1_zero_eq_zero (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    xi_a1 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = 0 := by
  unfold xi_a1 xi01_a1 xi12_a1 xi2_a1
  dsimp only
  simp only [Real.rpow_zero, zero_add, mul_one, one_pow]
  have he1 := exp_neg_ceShift_mul_exp_neg_tau1 a₀ a₁ x₁ x₂ τ₁
  have he2 := exp_neg_ceShift_mul_exp_neg_tau2 a₀ a₁ x₁ x₂ τ₁ τ₂
  unfold ssaltScoreShiftLStar
  linear_combination
    (x₁ * (τ₁ / ssaltScale a₀ a₁ x₁)) * he1 -
      ((τ₂ / ssaltScale a₀ a₁ x₂) * x₂ + (τ₁ / ssaltScale a₀ a₁ x₁) * x₁ -
        (τ₁ / ssaltScale a₀ a₁ x₂) * x₂) * he2

/-- Corollary 5 / Appendix E: at $\beta = 0$, $K_0(a_1) = J_0(a_1)$. -/
@[simp]
theorem K_a1_zero_eq_J_zero_a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    K_a1 0 a₀ a₁ x₁ x₂ τ₁ τ₂ = J_zero_a1 a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold K_a1
  simp [xi_a1_zero_eq_zero, J_a1_zero_eq_J_zero_a1]

/-- Exact telescoping simplification of the marginal Fisher information $J_0(a_1)$:
$$J_0(a_1) = x_1^2 \left(1 - \exp\left(-\frac{\tau_1}{\lambda_1}\right)\right) +
x_2^2 \left(\exp\left(-\frac{\tau_1}{\lambda_1}\right) -
\exp\left(-\frac{\tau_2+h}{\lambda_2}\right)\right).$$ -/
theorem J_zero_a1_eq_weighted_prob (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    J_zero_a1 a₀ a₁ x₁ x₂ τ₁ τ₂ =
      x₁ ^ 2 * (1 - Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁))) +
        x₂ ^ 2 * (Real.exp (-(τ₁ / ssaltScale a₀ a₁ x₁)) -
          Real.exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
            ssaltScale a₀ a₁ x₂))) := by
  unfold J_zero_a1 J01_zero_a1 J12_zero_a1 J2_zero_a1
  dsimp only
  have he1 := exp_neg_ceShift_mul_exp_neg_tau1 a₀ a₁ x₁ x₂ τ₁
  have he2 := exp_neg_ceShift_mul_exp_neg_tau2 a₀ a₁ x₁ x₂ τ₁ τ₂
  have h2m : 2 * τ₁ / ssaltScale a₀ a₁ x₂ = 2 * (τ₁ / ssaltScale a₀ a₁ x₂) := by ring
  have h2m' : 2 * τ₂ / ssaltScale a₀ a₁ x₂ = 2 * (τ₂ / ssaltScale a₀ a₁ x₂) := by ring
  rw [h2m, h2m']
  unfold ssaltScoreShiftLStar
  linear_combination
    (x₁ ^ 2 * (τ₁ / ssaltScale a₀ a₁ x₁) ^ 2 + x₂ ^ 2) * he1 -
      (x₂ ^ 2 + ((τ₂ / ssaltScale a₀ a₁ x₂) * x₂ + (τ₁ / ssaltScale a₀ a₁ x₁) * x₁ -
        (τ₁ / ssaltScale a₀ a₁ x₂) * x₂) ^ 2) * he2

/-! ### 5. Positivity of $J_\beta(a_0)$ and $J_\beta(a_1)$ and Marginal Asymptotic Normality -/

/-- For $\tau_1 > 0$ and $\beta + 1 \ne 0$, $J_{0, \tau_1}^\beta(a_0) > 0$. -/
theorem J01_a0_pos {β a₀ a₁ x₁ τ₁ : ℝ} (hβ : β + 1 ≠ 0) (hτ₁ : 0 < τ₁) :
    0 < J01_a0 β a₀ a₁ x₁ τ₁ := by
  rw [← integral_score1_a0_sq_mul_rpow_eq_J01_a0 β a₀ a₁ x₁ τ₁ hβ]
  have hlam₁ : 0 < ssaltScale a₀ a₁ x₁ := ssaltScale_pos a₀ a₁ x₁
  have hcont : Continuous (fun t : ℝ ↦
      score1_a0 (ssaltScale a₀ a₁ x₁) t ^ 2 * expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) := by
    simp_rw [expBranchPdf_rpow_eq hlam₁ _ β]
    unfold score1_a0
    fun_prop
  refine intervalIntegral.integral_pos hτ₁ hcont.continuousOn
    (fun t _ ↦ mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (expBranchPdf_pos hlam₁ t).le _))
    ⟨0, Set.left_mem_Icc.mpr hτ₁.le, ?_⟩
  have hs0 : score1_a0 (ssaltScale a₀ a₁ x₁) 0 ^ 2 = 1 := by
    unfold score1_a0; ring
  rw [hs0, one_mul]
  exact Real.rpow_pos_of_pos (expBranchPdf_pos hlam₁ 0) (β + 1)

/-- For $\tau_1 \le \tau_2$ and $\beta + 1 \ne 0$, $J_{\tau_1, \tau_2}^\beta(a_0) \ge 0$. -/
theorem J12_a0_nonneg {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0) (hτ : τ₁ ≤ τ₂) :
    0 ≤ J12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [← integral_score2_a0_sq_mul_rpow_eq_J12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ hβ]
  have hlam₂ : 0 < ssaltScale a₀ a₁ x₂ := ssaltScale_pos a₀ a₁ x₂
  exact intervalIntegral.integral_nonneg hτ fun t _ ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (expBranchPdf_pos hlam₂ _).le _)

/-- For $0 < \tau_1 \le \tau_2$, $J_{\tau_2}^\beta(a_0) > 0$. -/
theorem J2_a0_pos {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) :
    0 < J2_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold J2_a0
  dsimp only
  have hpos := tau2_add_ceShift_pos (ssaltScale_pos a₀ a₁ x₁) (ssaltScale_pos a₀ a₁ x₂) hτ₁ hτ
  have hdiv : 0 < (τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
      ssaltScale a₀ a₁ x₂ := div_pos hpos (ssaltScale_pos a₀ a₁ x₂)
  positivity

/-- For $0 < \tau_1 \le \tau_2$ and $\beta + 1 \ne 0$, the marginal sensitivity $J_\beta(a_0)$ is
strictly positive. -/
theorem J_a0_pos {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) :
    0 < J_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold J_a0
  linarith [J01_a0_pos (a₀ := a₀) (a₁ := a₁) (x₁ := x₁) hβ hτ₁,
    J12_a0_nonneg (a₀ := a₀) (a₁ := a₁) (x₁ := x₁) (x₂ := x₂) hβ hτ,
    J2_a0_pos (β := β) (a₀ := a₀) (a₁ := a₁) (x₁ := x₁) (x₂ := x₂) hτ₁ hτ]

/-- For $\tau_1 \le \tau_2$ and $\beta + 1 \ne 0$, $J_{\tau_1, \tau_2}^\beta(a_1) \ge 0$. -/
theorem J12_a1_nonneg {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0) (hτ : τ₁ ≤ τ₂) :
    0 ≤ J12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [← integral_score2_a1_sq_mul_rpow_eq_J12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ hβ]
  have hlam₂ : 0 < ssaltScale a₀ a₁ x₂ := ssaltScale_pos a₀ a₁ x₂
  exact intervalIntegral.integral_nonneg hτ fun t _ ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (expBranchPdf_pos hlam₂ _).le _)

/-- For any $\beta, a_0, a_1, x_1, x_2, \tau_1, \tau_2$, $J_{\tau_2}^\beta(a_1) \ge 0$. -/
theorem J2_a1_nonneg (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    0 ≤ J2_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold J2_a1
  dsimp only
  positivity

/-- For $0 < \tau_1 < \tau_2$, $x_1 \ne 0 \lor x_2 \ne 0$, and $\beta + 1 \ne 0$, the marginal
sensitivity $J_\beta(a_1)$ is strictly positive. -/
theorem J_a1_pos {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (hx : x₁ ≠ 0 ∨ x₂ ≠ 0) : 0 < J_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  unfold J_a1
  rw [J01_a1_eq_sq_mul_J01_a0]
  have h12 := J12_a1_nonneg (a₀ := a₀) (a₁ := a₁) (x₁ := x₁) (x₂ := x₂) hβ hτ.le
  by_cases hx₁ : x₁ = 0
  · have hx₂ : x₂ ≠ 0 := hx.resolve_left (not_not.mpr hx₁)
    subst hx₁
    have h01 : (0 : ℝ) ^ 2 * J01_a0 β a₀ a₁ 0 τ₁ = 0 := by simp
    have hlam₂ := ssaltScale_pos a₀ a₁ x₂
    have hdiff : ((τ₂ / ssaltScale a₀ a₁ x₂) * x₂ + (τ₁ / ssaltScale a₀ a₁ 0) * 0 -
        (τ₁ / ssaltScale a₀ a₁ x₂) * x₂) = ((τ₂ - τ₁) / ssaltScale a₀ a₁ x₂) * x₂ := by ring
    have h2 : 0 < J2_a1 β a₀ a₁ 0 x₂ τ₁ τ₂ := by
      unfold J2_a1; dsimp only; rw [hdiff]
      exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero
        (div_ne_zero (sub_ne_zero.mpr hτ.ne') hlam₂.ne') hx₂)) (Real.exp_pos _)
    linarith
  · have h1 : 0 < x₁ ^ 2 * J01_a0 β a₀ a₁ x₁ τ₁ :=
      mul_pos (sq_pos_of_ne_zero hx₁) (J01_a0_pos hβ hτ₁)
    have h3 := J2_a1_nonneg β a₀ a₁ x₁ x₂ τ₁ τ₂
    linarith

/-- For $0 < \tau_1 < \tau_2$ and $x_1 \ne 0 \lor x_2 \ne 0$, $J_0(a_1) > 0$. -/
theorem J_zero_a1_pos {a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (hx : x₁ ≠ 0 ∨ x₂ ≠ 0) : 0 < J_zero_a1 a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [← J_a1_zero_eq_J_zero_a1]; exact J_a1_pos (by norm_num) hτ₁ hτ hx

/-! ### 6. Exact Log-Density Score Derivatives and Integral-to-Closed-Form Bridges -/

private lemma hasDerivAt_comp_fst {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} {a₀ a₁ : ℝ}
    (hf : HasFDerivAt f (innerSL ℝ v) !₂[a₀, a₁]) :
    HasDerivAt (fun b₀ ↦ f !₂[b₀, a₁]) (v 0) a₀ := by
  have hd : HasDerivAt (fun b₀ : ℝ ↦ (!₂[b₀, a₁] : EuclideanSpace ℝ (Fin 2))) !₂[1, 0] a₀ := by
    rw [show (fun b : ℝ ↦ (!₂[b, a₁] : EuclideanSpace ℝ (Fin 2))) =
        fun b ↦ b • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) + !₂[0, a₁] by
      ext b k; fin_cases k <;> simp]
    simpa using ((hasDerivAt_id a₀).smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add_const
      (!₂[0, a₁] : EuclideanSpace ℝ (Fin 2))
  exact (hf.comp_hasDerivAt a₀ hd).congr_deriv (by simp [PiLp.inner_apply, Fin.sum_univ_two])

private lemma hasDerivAt_comp_snd {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} {a₀ a₁ : ℝ}
    (hf : HasFDerivAt f (innerSL ℝ v) !₂[a₀, a₁]) :
    HasDerivAt (fun b₁ ↦ f !₂[a₀, b₁]) (v 1) a₁ := by
  have hd : HasDerivAt (fun b₁ : ℝ ↦ (!₂[a₀, b₁] : EuclideanSpace ℝ (Fin 2))) !₂[0, 1] a₁ := by
    rw [show (fun b : ℝ ↦ (!₂[a₀, b] : EuclideanSpace ℝ (Fin 2))) =
        fun b ↦ b • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) + !₂[a₀, 0] by
      ext b k; fin_cases k <;> simp]
    simpa using ((hasDerivAt_id a₁).smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))).add_const
      (!₂[a₀, 0] : EuclideanSpace ℝ (Fin 2))
  exact (hf.comp_hasDerivAt a₁ hd).congr_deriv (by simp [PiLp.inner_apply, Fin.sum_univ_two])

/-- Exact partial derivative $\partial_{a_0} \log f_1(t \mid \lambda_1) =
\mathrm{score1\_a0}(\lambda_1, t)$. -/
theorem hasDerivAt_log_expBranchPdf_a0 (a₀ a₁ x₁ t : ℝ) :
    HasDerivAt (fun b₀ ↦ Real.log (expBranchPdf (ssaltScale b₀ a₁ x₁) t))
      (score1_a0 (ssaltScale a₀ a₁ x₁) t) a₀ :=
  ((hasDerivAt_comp_fst (hasFDerivAt_log_expBranchPdf x₁ t !₂[a₀, a₁])).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp [score1_a0])

/-- Exact partial derivative $\partial_{a_1} \log f_1(t \mid \lambda_1) =
\mathrm{score1\_a1}(\lambda_1, x_1, t)$. -/
theorem hasDerivAt_log_expBranchPdf_a1 (a₀ a₁ x₁ t : ℝ) :
    HasDerivAt (fun b₁ ↦ Real.log (expBranchPdf (ssaltScale a₀ b₁ x₁) t))
      (score1_a1 (ssaltScale a₀ a₁ x₁) x₁ t) a₁ :=
  ((hasDerivAt_comp_snd (hasFDerivAt_log_expBranchPdf x₁ t !₂[a₀, a₁])).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp [score1_a1])

/-- Exact partial derivative $\partial_{a_0} \log f_2(t + h \mid \lambda_2) =
\mathrm{score2\_a0}(\lambda_1, \lambda_2, \tau_1, t)$. -/
theorem hasDerivAt_log_shifted_expBranchPdf_a0 (a₀ a₁ x₁ x₂ τ₁ t : ℝ) :
    HasDerivAt (fun b₀ ↦ Real.log (expBranchPdf (ssaltScale b₀ a₁ x₂)
        (t + ceShift (ssaltScale b₀ a₁ x₁) (ssaltScale b₀ a₁ x₂) τ₁)))
      (score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t) a₀ :=
  ((hasDerivAt_comp_fst (hasFDerivAt_log_shifted_expBranchPdf x₁ x₂ τ₁ t
    !₂[a₀, a₁])).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
    (by simp [score2_a0, ssaltScoreShiftL])

/-- Exact partial derivative $\partial_{a_1} \log f_2(t + h \mid \lambda_2) =
\mathrm{score2\_a1}(\lambda_1, \lambda_2, x_1, x_2, \tau_1, t)$. -/
theorem hasDerivAt_log_shifted_expBranchPdf_a1 (a₀ a₁ x₁ x₂ τ₁ t : ℝ) :
    HasDerivAt (fun b₁ ↦ Real.log (expBranchPdf (ssaltScale a₀ b₁ x₂)
        (t + ceShift (ssaltScale a₀ b₁ x₁) (ssaltScale a₀ b₁ x₂) τ₁)))
      (score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t) a₁ :=
  ((hasDerivAt_comp_snd (hasFDerivAt_log_shifted_expBranchPdf x₁ x₂ τ₁ t
    !₂[a₀, a₁])).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
    (by simp [score2_a1, ssaltScoreShiftLStar])

/-- Exact partial derivative $\partial_{a_0} \log(1 - F_2(\tau_2 + h \mid \lambda_2)) =
\mathrm{scoreSurv\_a0}(\lambda_1, \lambda_2, \tau_1, \tau_2)$. -/
theorem hasDerivAt_log_ssaltSurvivalMass_a0 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    HasDerivAt (fun b₀ ↦ Real.log (ssaltSurvivalMass (ssaltScale b₀ a₁ x₁)
        (ssaltScale b₀ a₁ x₂) τ₁ τ₂))
      (scoreSurv_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) a₀ :=
  ((hasDerivAt_comp_fst (hasFDerivAt_log_ssaltSurvivalMass x₁ x₂ τ₁ τ₂
    !₂[a₀, a₁])).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
    (by simp [scoreSurv_a0])

/-- Exact partial derivative $\partial_{a_1} \log(1 - F_2(\tau_2 + h \mid \lambda_2)) =
\mathrm{scoreSurv\_a1}(\lambda_1, \lambda_2, x_1, x_2, \tau_1, \tau_2)$. -/
theorem hasDerivAt_log_ssaltSurvivalMass_a1 (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    HasDerivAt (fun b₁ ↦ Real.log (ssaltSurvivalMass (ssaltScale a₀ b₁ x₁)
        (ssaltScale a₀ b₁ x₂) τ₁ τ₂))
      (scoreSurv_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ τ₂) a₁ :=
  ((hasDerivAt_comp_snd (hasFDerivAt_log_ssaltSurvivalMass x₁ x₂ τ₁ τ₂
    !₂[a₀, a₁])).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
    (by simp [scoreSurv_a1])

/-- On $(0, \tau_1)$, `ssaltScoreVec` equals `!₂[score1_a0, score1_a1]`. -/
theorem ssaltScoreVec_of_mem_Ioo_eq {a₀ a₁ x₁ x₂ τ₁ τ₂ t : ℝ} (ht0 : 0 < t) (ht1 : t < τ₁) :
    ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] =
      !₂[score1_a0 (ssaltScale a₀ a₁ x₁) t, score1_a1 (ssaltScale a₀ a₁ x₁) x₁ t] := by
  rw [ssaltScoreVec_of_mem_Ioo ht0 ht1]; simp [score1_a0, score1_a1]

/-- On $[\tau_1, \tau_2)$, `ssaltScoreVec` equals `!₂[score2_a0, score2_a1]`. -/
theorem ssaltScoreVec_of_mem_Ico_eq {a₀ a₁ x₁ x₂ τ₁ τ₂ t : ℝ} (ht0 : 0 < t) (ht1 : τ₁ ≤ t)
    (ht2 : t < τ₂) :
    ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] =
      !₂[score2_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ t,
        score2_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ t] := by
  rw [ssaltScoreVec_of_mem_Ico ht0 ht1 ht2]
  simp [score2_a0, score2_a1, ssaltScoreShiftL, ssaltScoreShiftLStar]

/-- On $[\tau_2, \infty)$ ($t > 0, \tau_1 \le t$), `ssaltScoreVec` equals
`!₂[scoreSurv_a0, scoreSurv_a1]`. -/
theorem ssaltScoreVec_of_ge_tau2_eq {a₀ a₁ x₁ x₂ τ₁ τ₂ t : ℝ} (ht0 : 0 < t) (ht1 : τ₁ ≤ t)
    (ht2 : τ₂ ≤ t) :
    ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] =
      !₂[scoreSurv_a0 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂,
        scoreSurv_a1 (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) x₁ x₂ τ₁ τ₂] := by
  rw [ssaltScoreVec_of_ge_tau2 ht0 ht1 ht2]; simp [scoreSurv_a0, scoreSurv_a1]

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ t, a < t → t < b → f t = g t) : (∫ t in a..b, f t) = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr_ae <| by
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ b by rw [ae_iff]; simp] with t ht hm
    rw [uIoc_of_le hab] at hm; exact h t hm.1 (lt_of_le_of_ne hm.2 ht)

/-- Coordinate 0 of `ssaltXiVecInt` equals the closed-form score mean `xi_a0`. -/
theorem ssaltXiVecInt_apply_zero_eq_xi_a0 {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    ssaltXiVecInt β x₁ x₂ τ₁ τ₂ !₂[a₀, a₁] 0 = xi_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [ssaltXiVecInt_eq_sum_integrals hβ hτ₁ hτ 0,
    intervalIntegral_congr_Ioo hτ₁.le (fun t h0 h1 ↦ by rw [ssaltScoreVec_of_mem_Ioo_eq h0 h1]),
    intervalIntegral_congr_Ioo hτ.le (fun t h1 h2 ↦ by
      rw [ssaltScoreVec_of_mem_Ico_eq (hτ₁.trans h1) h1.le h2]),
    ssaltScoreVec_of_ge_tau2_eq (hτ₁.trans hτ) hτ.le le_rfl]
  simp only [Matrix.cons_val_zero]
  rw [integral_score1_a0_mul_rpow_eq_xi01_a0 β a₀ a₁ x₁ τ₁ hβ,
    integral_score2_a0_mul_rpow_eq_xi12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ hβ,
    scoreSurv_a0_mul_rpow_eq_xi2_a0, xi_a0_def]

/-- Coordinate 1 of `ssaltXiVecInt` equals the closed-form score mean `xi_a1`. -/
theorem ssaltXiVecInt_apply_one_eq_xi_a1 {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    ssaltXiVecInt β x₁ x₂ τ₁ τ₂ !₂[a₀, a₁] 1 = xi_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [ssaltXiVecInt_eq_sum_integrals hβ hτ₁ hτ 1,
    intervalIntegral_congr_Ioo hτ₁.le (fun t h0 h1 ↦ by rw [ssaltScoreVec_of_mem_Ioo_eq h0 h1]),
    intervalIntegral_congr_Ioo hτ.le (fun t h1 h2 ↦ by
      rw [ssaltScoreVec_of_mem_Ico_eq (hτ₁.trans h1) h1.le h2]),
    ssaltScoreVec_of_ge_tau2_eq (hτ₁.trans hτ) hτ.le le_rfl]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [integral_score1_a1_mul_rpow_eq_xi01_a1 β a₀ a₁ x₁ τ₁ hβ,
    integral_score2_a1_mul_rpow_eq_xi12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ hβ,
    scoreSurv_a1_mul_rpow_eq_xi2_a1]; rfl

/-- Diagonal `(0, 0)` entry of `ssaltInfoMatrixInt` equals the closed-form `J_a0`. -/
theorem ssaltInfoMatrixInt_00_eq_J_a0 {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 0 0 = J_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [ssaltInfoMatrixInt_apply_eq_sum_integrals hτ₁ hτ 0 0,
    intervalIntegral_congr_Ioo hτ₁.le (fun t h0 h1 ↦ by rw [ssaltScoreVec_of_mem_Ioo_eq h0 h1]),
    intervalIntegral_congr_Ioo hτ.le (fun t h1 h2 ↦ by
      rw [ssaltScoreVec_of_mem_Ico_eq (hτ₁.trans h1) h1.le h2]),
    ssaltScoreVec_of_ge_tau2_eq (hτ₁.trans hτ) hτ.le le_rfl]
  simp only [Matrix.cons_val_zero, ← sq]
  rw [integral_score1_a0_sq_mul_rpow_eq_J01_a0 β a₀ a₁ x₁ τ₁ hβ,
    integral_score2_a0_sq_mul_rpow_eq_J12_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ hβ,
    scoreSurv_a0_sq_mul_rpow_eq_J2_a0, J_a0_def]

/-- Diagonal `(1, 1)` entry of `ssaltInfoMatrixInt` equals the closed-form `J_a1`. -/
theorem ssaltInfoMatrixInt_11_eq_J_a1 {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 1 1 = J_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [ssaltInfoMatrixInt_apply_eq_sum_integrals hτ₁ hτ 1 1,
    intervalIntegral_congr_Ioo hτ₁.le (fun t h0 h1 ↦ by rw [ssaltScoreVec_of_mem_Ioo_eq h0 h1]),
    intervalIntegral_congr_Ioo hτ.le (fun t h1 h2 ↦ by
      rw [ssaltScoreVec_of_mem_Ico_eq (hτ₁.trans h1) h1.le h2]),
    ssaltScoreVec_of_ge_tau2_eq (hτ₁.trans hτ) hτ.le le_rfl]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← sq]
  rw [integral_score1_a1_sq_mul_rpow_eq_J01_a1 β a₀ a₁ x₁ τ₁ hβ,
    integral_score2_a1_sq_mul_rpow_eq_J12_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ hβ,
    scoreSurv_a1_sq_mul_rpow_eq_J2_a1, J_a1_def]

/-- Diagonal `(0, 0)` entry of `ssaltVarMatrixInt` equals the closed-form `K_a0`. -/
theorem ssaltVarMatrixInt_00_eq_K_a0 {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0)
    (h2β : 2 * β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 0 0 = K_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [ssaltVarMatrixInt_def, Matrix.sub_apply, Matrix.vecMulVec_apply,
    ssaltInfoMatrixInt_00_eq_J_a0 h2β hτ₁ hτ, ssaltXiVecInt_apply_zero_eq_xi_a0 hβ hτ₁ hτ,
    K_a0_def, sq]

/-- Diagonal `(1, 1)` entry of `ssaltVarMatrixInt` equals the closed-form `K_a1`. -/
theorem ssaltVarMatrixInt_11_eq_K_a1 {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0)
    (h2β : 2 * β + 1 ≠ 0) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 1 1 = K_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [ssaltVarMatrixInt_def, Matrix.sub_apply, Matrix.vecMulVec_apply,
    ssaltInfoMatrixInt_11_eq_J_a1 h2β hτ₁ hτ, ssaltXiVecInt_apply_one_eq_xi_a1 hβ hτ₁ hτ,
    K_a1, sq]

/-- Nonnegativity of the closed-form marginal variability $K_\beta(a_0)$. -/
theorem K_a0_nonneg {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0) (h2β : 2 * β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) : 0 ≤ K_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [← ssaltVarMatrixInt_00_eq_K_a0 hβ h2β hτ₁ hτ]; exact ssaltVarMatrixInt_diag_nonneg hβ hτ₁ hτ 0

/-- Nonnegativity of the closed-form marginal variability $K_\beta(a_1)$. -/
theorem K_a1_nonneg {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β + 1 ≠ 0) (h2β : 2 * β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) : 0 ≤ K_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  rw [← ssaltVarMatrixInt_11_eq_K_a1 hβ h2β hτ₁ hτ]; exact ssaltVarMatrixInt_diag_nonneg hβ hτ₁ hτ 1

/-! ### 7. Marginal Asymptotic Distributions (Theorems 2 and 4, Corollaries 3 and 5) -/

/-- **Theorem 2 (`\label{thm:asympa0}`, Appendix B)**: asymptotic distribution of the marginal
MDPDE $\hat{a}_0^\beta$ of $a_0$ ($\beta \ge 0$, $0 < \tau_1 < \tau_2$). -/
theorem tendstoInDistribution_mdpde_a0 {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {D₀ : Set ℝ} {T : ℕ → Ω → ℝ} {a0_hat : ℕ → Ω → ℝ} {W : Ω'' → ℝ}
    (hβ : 0 ≤ β) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hD₀ : IsCompact D₀) (ha₀_int : a₀ ∈ interior D₀)
    (hindep : iIndepFun T P) (hlaw : ∀ k, HasLaw (T k) (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁)
      (ssaltScale a₀ a₁ x₂) τ₁ τ₂) P) (ha0_meas : ∀ N, AEMeasurable (a0_hat N) P)
    (ha0_in : ∀ N ω, a0_hat N ω ∈ D₀) (ha0_min : ∀ (N : ℕ) ω, IsMinOn (fun b₀ ↦ (N : ℝ)⁻¹ *
      ∑ k ∈ Finset.range N, ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (T k ω) !₂[b₀, a₁]) D₀
      (a0_hat N ω))
    (hW : HasLaw W (gaussianReal 0 (Real.toNNReal ((J_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹ *
      K_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂ * (J_a0 β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹))) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (a0_hat N ω - a₀)) atTop W
      (fun _ ↦ P) P'' := by
  have hβ1 : β + 1 ≠ 0 := by linarith
  have h2β : 2 * β + 1 ≠ 0 := by linarith
  have hJ : 0 < ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 0 0 := by
    rw [ssaltInfoMatrixInt_00_eq_J_a0 hβ1 hτ₁ hτ]; exact J_a0_pos hβ1 hτ₁ hτ.le
  rw [← ssaltInfoMatrixInt_00_eq_J_a0 hβ1 hτ₁ hτ,
    ← ssaltVarMatrixInt_00_eq_K_a0 hβ1 h2β hτ₁ hτ] at hW
  exact tendstoInDistribution_ssaltDPDE_a0_int hβ hτ₁ hτ hJ hD₀ ha₀_int hindep hlaw
    ha0_meas ha0_in ha0_min hW

/-- **Corollary 3 (Appendix C)**: asymptotic distribution of the marginal MLE $\hat{a}_0^0$ of $a_0$
at $\beta = 0$ ($0 < \tau_1 < \tau_2$). -/
theorem tendstoInDistribution_mle_a0 {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {D₀ : Set ℝ} {T : ℕ → Ω → ℝ} {a0_hat : ℕ → Ω → ℝ} {W : Ω'' → ℝ}
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hD₀ : IsCompact D₀) (ha₀_int : a₀ ∈ interior D₀)
    (hindep : iIndepFun T P) (hlaw : ∀ k, HasLaw (T k) (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁)
      (ssaltScale a₀ a₁ x₂) τ₁ τ₂) P) (ha0_meas : ∀ N, AEMeasurable (a0_hat N) P)
    (ha0_in : ∀ N ω, a0_hat N ω ∈ D₀) (ha0_min : ∀ (N : ℕ) ω, IsMinOn (fun b₀ ↦ (N : ℝ)⁻¹ *
      ∑ k ∈ Finset.range N, ssaltDPDCriterionSingle 0 x₁ x₂ τ₁ τ₂ (T k ω) !₂[b₀, a₁]) D₀
      (a0_hat N ω))
    (hW : HasLaw W (gaussianReal 0 (Real.toNNReal (J_zero_a0 a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹)) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (a0_hat N ω - a₀)) atTop W
      (fun _ ↦ P) P'' := by
  have hJ := J_zero_a0_pos (a₀ := a₀) (a₁ := a₁) (x₁ := x₁) (x₂ := x₂) hτ₁ hτ.le
  have hW' : HasLaw W (gaussianReal 0 (Real.toNNReal ((J_a0 0 a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹ *
      K_a0 0 a₀ a₁ x₁ x₂ τ₁ τ₂ * (J_a0 0 a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹))) P'' := by
    rwa [J_a0_zero_eq_J_zero_a0, K_a0_zero_eq_J_zero_a0, inv_mul_cancel₀ hJ.ne', one_mul]
  exact tendstoInDistribution_mdpde_a0 le_rfl hτ₁ hτ hD₀ ha₀_int hindep hlaw
    ha0_meas ha0_in ha0_min hW'

/-- **Theorem 4 (`\label{thm:asympa1}`, Appendix D)**: asymptotic distribution of the marginal
MDPDE $\hat{a}_1^\beta$ of $a_1$ ($\beta \ge 0$, $0 < \tau_1 < \tau_2$,
$x_1 \ne 0 \lor x_2 \ne 0$). -/
theorem tendstoInDistribution_mdpde_a1 {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {D₁ : Set ℝ} {T : ℕ → Ω → ℝ} {a1_hat : ℕ → Ω → ℝ} {W : Ω'' → ℝ}
    (hβ : 0 ≤ β) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ 0 ∨ x₂ ≠ 0) (hD₁ : IsCompact D₁)
    (ha₁_int : a₁ ∈ interior D₁) (hindep : iIndepFun T P) (hlaw : ∀ k, HasLaw (T k)
      (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) P)
    (ha1_meas : ∀ N, AEMeasurable (a1_hat N) P) (ha1_in : ∀ N ω, a1_hat N ω ∈ D₁)
    (ha1_min : ∀ (N : ℕ) ω, IsMinOn (fun b₁ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (T k ω) !₂[a₀, b₁]) D₁ (a1_hat N ω))
    (hW : HasLaw W (gaussianReal 0 (Real.toNNReal ((J_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹ *
      K_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂ * (J_a1 β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹))) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (a1_hat N ω - a₁)) atTop W
      (fun _ ↦ P) P'' := by
  have hβ1 : β + 1 ≠ 0 := by linarith
  have h2β : 2 * β + 1 ≠ 0 := by linarith
  have hJ : 0 < ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 1 1 := by
    rw [ssaltInfoMatrixInt_11_eq_J_a1 hβ1 hτ₁ hτ]; exact J_a1_pos hβ1 hτ₁ hτ hx
  rw [← ssaltInfoMatrixInt_11_eq_J_a1 hβ1 hτ₁ hτ,
    ← ssaltVarMatrixInt_11_eq_K_a1 hβ1 h2β hτ₁ hτ] at hW
  exact tendstoInDistribution_ssaltDPDE_a1_int hβ hτ₁ hτ hx hJ hD₁ ha₁_int hindep hlaw
    ha1_meas ha1_in ha1_min hW

/-- **Corollary 5 (Appendix E)**: asymptotic distribution of the marginal MLE $\hat{a}_1^0$ of $a_1$
at $\beta = 0$ ($0 < \tau_1 < \tau_2$, $x_1 \ne 0 \lor x_2 \ne 0$). -/
theorem tendstoInDistribution_mle_a1 {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {D₁ : Set ℝ} {T : ℕ → Ω → ℝ} {a1_hat : ℕ → Ω → ℝ} {W : Ω'' → ℝ}
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) (hx : x₁ ≠ 0 ∨ x₂ ≠ 0) (hD₁ : IsCompact D₁)
    (ha₁_int : a₁ ∈ interior D₁) (hindep : iIndepFun T P) (hlaw : ∀ k, HasLaw (T k)
      (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) P)
    (ha1_meas : ∀ N, AEMeasurable (a1_hat N) P) (ha1_in : ∀ N ω, a1_hat N ω ∈ D₁)
    (ha1_min : ∀ (N : ℕ) ω, IsMinOn (fun b₁ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ssaltDPDCriterionSingle 0 x₁ x₂ τ₁ τ₂ (T k ω) !₂[a₀, b₁]) D₁ (a1_hat N ω))
    (hW : HasLaw W (gaussianReal 0 (Real.toNNReal (J_zero_a1 a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹)) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (a1_hat N ω - a₁)) atTop W
      (fun _ ↦ P) P'' := by
  have hJ := J_zero_a1_pos (a₀ := a₀) (a₁ := a₁) hτ₁ hτ hx
  have hW' : HasLaw W (gaussianReal 0 (Real.toNNReal ((J_a1 0 a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹ *
      K_a1 0 a₀ a₁ x₁ x₂ τ₁ τ₂ * (J_a1 0 a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹))) P'' := by
    rwa [J_a1_zero_eq_J_zero_a1, K_a1_zero_eq_J_zero_a1, inv_mul_cancel₀ hJ.ne', one_mul]
  exact tendstoInDistribution_mdpde_a1 le_rfl hτ₁ hτ hx hD₁ ha₁_int hindep hlaw
    ha1_meas ha1_in ha1_min hW'

end Papers.arxiv_2506_04445

end
