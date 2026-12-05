module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Gagnon,
   "Simple proof of robustness for Bayesian heavy-tailed linear regression models",
   arXiv:2501.06349, https://arxiv.org/abs/2501.06349.
   Original paper copyright (c) 2025 Philippe Gagnon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.NormalInverseGamma
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2501_06349.LinearRegressionRobustness

import Papers.arxiv_2501_06349.NormalConjugacy
import TauCeti.Analysis.Calculus.Gradient

/-!
# Student-$t$ HMC Log-Posterior and Exact Gradients (`arXiv:2501.06349`)

Formalization of the Student-$t$ Hamiltonian Monte Carlo (HMC) log-posterior and its exact
gradient formulas in Appendix A (`\label{sec:numerical}`) of Philippe Gagnon,
*Simple proof of robustness for Bayesian heavy-tailed linear regression models*
(`arXiv:2501.06349`), together with the log-variance Jacobian bridge to the Section 2--3
linear-regression posterior (`\label{ass:prior}`, `\label{prop:Student}`, `\label{eqn:post}`,
`\label{eqn:constant}`):

1. **Log-variance Jacobian bridge ($\gamma = \log \tau = \log(\sigma^2)$)**: under $\sigma =
   \mathrm{e}^{\gamma / 2}$ with Jacobian $\mathrm{d}\sigma / \mathrm{d}\gamma =
   \frac{1}{2}\mathrm{e}^{\gamma / 2}$, proves that the logarithm of the transformed unnormalized
   posterior density from Section 3 (`linRegUnnormIntegrand (normalInvGammaPriorPDF a b)
   (studentTPDFReal ν)`) equals `studentTLogPosterior a b ν X y β γ`, and that the logarithm of
   the transformed normalized posterior density (`linRegPosteriorDensity`) equals
   `studentTLogPosterior a b ν X y β γ - Real.log (linRegMarginal ...)`.
2. **Exact HMC gradients (`\label{sec:numerical}`)**: proves `HasGradientAt`, `gradient`, and
   coordinate `HasDerivAt` with respect to $\beta$, as well as `HasDerivAt` with respect to
   $\gamma = \log \tau$, both for `studentTLogPosterior` and directly for the Jacobian-transformed
   `linRegPosteriorDensity`.

## Main declarations

* Student-$t$ HMC log-posterior & closed-form score expressions:
  `ProbabilityTheory.studentTLogPosterior`,
  `ProbabilityTheory.studentTLogPosteriorGradBeta`,
  `ProbabilityTheory.studentTLogPosteriorDerivGamma`.
* Section 3 posterior Jacobian bridge ($\sigma = \mathrm{e}^{\gamma / 2}$):
  `ProbabilityTheory.log_jacobian_linRegUnnormIntegrand_studentT_eq`,
  `ProbabilityTheory.log_jacobian_linRegPosteriorDensity_studentT_eq`.
* Exact Euclidean gradients and coordinate / $\gamma$ derivatives:
  `ProbabilityTheory.hasGradientAt_studentTLogPosterior_beta`,
  `ProbabilityTheory.gradient_studentTLogPosterior_beta`,
  `ProbabilityTheory.hasDerivAt_studentTLogPosterior_coord`,
  `ProbabilityTheory.hasDerivAt_studentTLogPosterior_gamma`,
  `ProbabilityTheory.hasGradientAt_log_jacobian_linRegPosteriorDensity_studentT_beta`,
  `ProbabilityTheory.hasDerivAt_log_jacobian_linRegPosteriorDensity_studentT_gamma`.

## Source correspondence

* Appendix A (`\label{sec:numerical}`), Student-$t$ HMC log-posterior and partial derivatives,
  bridged to Sections 2--3 (`\label{ass:prior}`, `\label{prop:Student}`, `\label{eqn:post}`,
  `\label{eqn:constant}`).

-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_06349

/-! ### Student-$t$ HMC log-posterior, Section 3 Jacobian bridge, and exact gradients -/

section StudentTHMCGradient

variable {n p : ℕ}

private lemma norm_sq_eq_dotProduct (β : EuclideanSpace ℝ (Fin p)) :
    ‖β‖ ^ 2 = β.ofLp ⬝ᵥ β.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]

/-- Unnormalized Student-$t$ HMC log-posterior $\log \pi_\omega(\beta, \gamma \mid y)$ under the
log-variance parameterization $\gamma = \log \tau$:
$\log \pi(\mathrm{e}^\gamma) + \log \pi(\beta \mid \mathrm{e}^\gamma) - (n/2 - 1)\gamma +
\sum_{i=1}^n \log f\bigl((y_i - x_i^\top \beta) / \mathrm{e}^{\gamma/2}\bigr)$,
where $f$ is the Student-$t$ density with $\nu$ degrees of freedom. -/
def studentTLogPosterior (a b ν : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) : ℝ :=
  Real.log (inverseGammaPDFReal a b (Real.exp γ)) +
    Real.log (multivariateGaussianPDFReal 0 (Real.exp γ • 1) β) -
    ((n : ℝ) / 2 - 1) * γ +
    ∑ i : Fin n,
      Real.log (studentTPDFReal ν ((y i - (X *ᵥ β.ofLp) i) / Real.exp (γ / 2)))

/-- Unfolding equation for `ProbabilityTheory.studentTLogPosterior`. -/
lemma studentTLogPosterior_def (a b ν : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) :
    studentTLogPosterior a b ν X y β γ =
      Real.log (inverseGammaPDFReal a b (Real.exp γ)) +
        Real.log (multivariateGaussianPDFReal 0 (Real.exp γ • 1) β) -
        ((n : ℝ) / 2 - 1) * γ +
        ∑ i : Fin n,
          Real.log (studentTPDFReal ν ((y i - (X *ᵥ β.ofLp) i) / Real.exp (γ / 2))) := by rfl

/-- Gradient of `ProbabilityTheory.studentTLogPosterior` with respect to $\beta$:
$-\mathrm{e}^{-\gamma}\beta + \mathrm{e}^{-\gamma}\frac{\nu + 1}{\nu}\sum_{i=1}^n
\bigl(1 + (y_i - x_i^\top \beta)^2 / (\mathrm{e}^\gamma \nu)\bigr)^{-1}
(y_i - x_i^\top \beta) x_i$. -/
def studentTLogPosteriorGradBeta (ν : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) : EuclideanSpace ℝ (Fin p) :=
  -(Real.exp (-γ)) • β +
    (Real.exp (-γ) * ((ν + 1) / ν)) •
      ∑ i : Fin n,
        ((1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν))⁻¹ *
            (y i - (X *ᵥ β.ofLp) i)) •
          WithLp.toLp 2 (X i)

/-- Unfolding equation for `ProbabilityTheory.studentTLogPosteriorGradBeta`. -/
lemma studentTLogPosteriorGradBeta_def (ν : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) :
    studentTLogPosteriorGradBeta ν X y β γ =
      -(Real.exp (-γ)) • β +
        (Real.exp (-γ) * ((ν + 1) / ν)) •
          ∑ i : Fin n,
            ((1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν))⁻¹ *
                (y i - (X *ᵥ β.ofLp) i)) •
              WithLp.toLp 2 (X i) := by rfl

/-- Derivative of `ProbabilityTheory.studentTLogPosterior` with respect to $\gamma$:
$-(a + 1) + b\mathrm{e}^{-\gamma} + \frac{\mathrm{e}^{-\gamma}}{2}\beta^\top \beta -
(n/2 + p/2 - 1) + \frac{\nu + 1}{2\nu}\mathrm{e}^{-\gamma} \sum_{i=1}^n
\bigl(1 + (y_i - x_i^\top \beta)^2 / (\mathrm{e}^\gamma \nu)\bigr)^{-1}
(y_i - x_i^\top \beta)^2$. -/
def studentTLogPosteriorDerivGamma (a b ν : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) : ℝ :=
  -(a + 1) + b * Real.exp (-γ) + (Real.exp (-γ) / 2) * (β.ofLp ⬝ᵥ β.ofLp) -
    ((n : ℝ) / 2 + (p : ℝ) / 2 - 1) +
    ((ν + 1) / (2 * ν)) * Real.exp (-γ) *
      ∑ i : Fin n,
        (1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν))⁻¹ *
          (y i - (X *ᵥ β.ofLp) i) ^ 2

/-- Unfolding equation for `ProbabilityTheory.studentTLogPosteriorDerivGamma`. -/
lemma studentTLogPosteriorDerivGamma_def (a b ν : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) :
    studentTLogPosteriorDerivGamma a b ν X y β γ =
      -(a + 1) + b * Real.exp (-γ) + (Real.exp (-γ) / 2) * (β.ofLp ⬝ᵥ β.ofLp) -
        ((n : ℝ) / 2 + (p : ℝ) / 2 - 1) +
        ((ν + 1) / (2 * ν)) * Real.exp (-γ) *
          ∑ i : Fin n,
            (1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν))⁻¹ *
              (y i - (X *ᵥ β.ofLp) i) ^ 2 := by rfl

/-- Under the log-variance reparameterization $\sigma = \mathrm{e}^{\gamma / 2}$ with Jacobian
$\mathrm{d}\sigma / \mathrm{d}\gamma = \frac{1}{2}\mathrm{e}^{\gamma / 2}$, the logarithm of the
transformed unnormalized posterior integrand `linRegUnnormIntegrand` for Normal--Inverse-Gamma
priors (`a, b > 0`) and Student-$t$ errors (`ν > 0`) equals `studentTLogPosterior a b ν X y β γ`.
-/
theorem log_jacobian_linRegUnnormIntegrand_studentT_eq {a b ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) :
    Real.log ((1 / 2) * Real.exp (γ / 2) *
        linRegUnnormIntegrand (normalInvGammaPriorPDF a b) (studentTPDFReal ν)
          (fun i j ↦ X i j) y (β.ofLp, Real.exp (γ / 2))) =
      studentTLogPosterior a b ν X y β γ := by
  set σ := Real.exp (γ / 2)
  have hσ : 0 < σ := Real.exp_pos (γ / 2)
  have hσ_sq : σ ^ 2 = Real.exp γ := by
    simp only [σ, sq, ← Real.exp_add, add_halves]
  have hIG_pos : 0 < inverseGammaPDFReal a b (Real.exp γ) := by
    rw [inverseGammaPDFReal_of_pos ha hb (Real.exp_pos γ)]
    have hb_pos : 0 < b ^ a := Real.rpow_pos_of_pos hb a
    have hg_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    have hr_pos : 0 < (Real.exp γ) ^ (-a - 1) := Real.rpow_pos_of_pos (Real.exp_pos γ) _
    positivity
  have hG_pos :
      0 < multivariateGaussianPDFReal 0 (Real.exp γ • (1 : Matrix (Fin p) (Fin p) ℝ)) β := by
    rw [multivariateGaussianPDFReal_smul_one 0 (Real.exp_pos γ) β]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hT_pos : ∀ i : Fin n, 0 < studentTPDFReal ν ((y i - (X *ᵥ β.ofLp) i) / σ) :=
    fun i ↦ (isHeavyTailedErrorPDF_studentTPDFReal hν).pos _
  have hprod_pos : 0 < ∏ i : Fin n, studentTPDFReal ν ((y i - (X *ᵥ β.ofLp) i) / σ) :=
    Finset.prod_pos fun i _ ↦ hT_pos i
  rw [linRegUnnormIntegrand_of_pos _ _ _ _ hσ, normalInvGammaPriorPDF_def,
    sigmaInvGammaPDFReal_of_pos a b hσ,
    condIsoNormalPDFReal_eq_multivariateGaussianPDFReal hσ β.ofLp,
    WithLp.toLp_ofLp, hσ_sq, linRegLikelihood_def]
  have hrow : ∀ i : Fin n, (fun i j ↦ X i j) i ⬝ᵥ β.ofLp = (X *ᵥ β.ofLp) i := fun _ ↦ rfl
  simp_rw [hrow]
  have hjac : (1 / 2) * σ * (2 * σ * inverseGammaPDFReal a b (Real.exp γ) *
      multivariateGaussianPDFReal 0 (Real.exp γ • 1) β *
      ∏ i : Fin n, σ⁻¹ * studentTPDFReal ν ((y i - (X *ᵥ β.ofLp) i) / σ)) =
      inverseGammaPDFReal a b (Real.exp γ) *
        multivariateGaussianPDFReal 0 (Real.exp γ • 1) β *
        (σ ^ 2 * (σ⁻¹) ^ n) *
        ∏ i : Fin n, studentTPDFReal ν ((y i - (X *ᵥ β.ofLp) i) / σ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    ring
  have hscale_exp : σ ^ 2 * (σ⁻¹) ^ n = Real.exp (-(((n : ℝ) / 2 - 1) * γ)) := by
    have hinv_pow : (σ⁻¹) ^ n = Real.exp (-(n : ℝ) * (γ / 2)) := by
      simp only [σ, ← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hσ_sq, hinv_pow, ← Real.exp_add]
    congr 1; ring
  rw [hjac, hscale_exp,
    Real.log_mul (mul_pos (mul_pos hIG_pos hG_pos) (Real.exp_pos _)).ne' hprod_pos.ne',
    Real.log_mul (mul_pos hIG_pos hG_pos).ne' (Real.exp_pos _).ne',
    Real.log_mul hIG_pos.ne' hG_pos.ne',
    Real.log_exp,
    Real.log_prod (fun i _ ↦ (hT_pos i).ne'),
    studentTLogPosterior_def]
  ring

/-- Under $\sigma = \mathrm{e}^{\gamma / 2}$ with Jacobian $\frac{1}{2}\mathrm{e}^{\gamma / 2}$,
the logarithm of the transformed normalized posterior density `linRegPosteriorDensity` for
Normal--Inverse-Gamma priors (`a, b > 0`) and Student-$t$ errors (`ν > 0`) equals
`studentTLogPosterior a b ν X y β γ` minus the log-marginal constant
`Real.log (linRegMarginal ...)`. -/
theorem log_jacobian_linRegPosteriorDensity_studentT_eq {a b ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) :
    Real.log ((1 / 2) * Real.exp (γ / 2) *
        linRegPosteriorDensity (normalInvGammaPriorPDF a b) (studentTPDFReal ν)
          (fun i j ↦ X i j) y (β.ofLp, Real.exp (γ / 2))) =
      studentTLogPosterior a b ν X y β γ -
        Real.log (linRegMarginal (normalInvGammaPriorPDF a b) (studentTPDFReal ν)
          (fun i j ↦ X i j) y) := by
  have hm_pos : 0 < linRegMarginal (normalInvGammaPriorPDF a b) (studentTPDFReal ν)
      (fun i j ↦ X i j) y :=
    linRegMarginal_pos (hasLinRegPrior_normalInvGammaPriorPDF ha hb)
      (isHeavyTailedErrorPDF_studentTPDFReal hν) (fun i j ↦ X i j) y
  have hσ : 0 < Real.exp (γ / 2) := Real.exp_pos (γ / 2)
  have hu_pos : 0 < linRegUnnormIntegrand (normalInvGammaPriorPDF a b) (studentTPDFReal ν)
      (fun i j ↦ X i j) y (β.ofLp, Real.exp (γ / 2)) := by
    rw [linRegUnnormIntegrand_of_pos _ _ _ _ hσ, normalInvGammaPriorPDF_def,
      sigmaInvGammaPDFReal_of_pos a b hσ,
      condIsoNormalPDFReal_eq_multivariateGaussianPDFReal hσ β.ofLp,
      linRegLikelihood_def]
    have hIG : 0 < inverseGammaPDFReal a b (Real.exp (γ / 2) ^ 2) := by
      rw [inverseGammaPDFReal_of_pos ha hb (sq_pos_of_pos hσ)]
      have hb_pos : 0 < b ^ a := Real.rpow_pos_of_pos hb a
      have hg_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
      have hr_pos : 0 < (Real.exp (γ / 2) ^ 2) ^ (-a - 1) :=
        Real.rpow_pos_of_pos (sq_pos_of_pos hσ) _
      positivity
    have hG : 0 < multivariateGaussianPDFReal 0
        (Real.exp (γ / 2) ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) (WithLp.toLp 2 β.ofLp) := by
      rw [multivariateGaussianPDFReal_smul_one 0 (sq_pos_of_pos hσ)]
      exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
    have hlik : 0 < ∏ i : Fin n,
        (Real.exp (γ / 2))⁻¹ *
          studentTPDFReal ν ((y i - (fun i j ↦ X i j) i ⬝ᵥ β.ofLp) / Real.exp (γ / 2)) :=
      Finset.prod_pos fun i _ ↦
        mul_pos (inv_pos.mpr hσ) ((isHeavyTailedErrorPDF_studentTPDFReal hν).pos _)
    positivity
  rw [linRegPosteriorDensity_def (normalInvGammaPriorPDF a b) (studentTPDFReal ν)
      (fun i j ↦ X i j) y (β.ofLp, Real.exp (γ / 2)),
    ← mul_div_assoc, Real.log_div (mul_pos (by positivity) hu_pos).ne' hm_pos.ne',
    log_jacobian_linRegUnnormIntegrand_studentT_eq ha hb hν X y β γ]

private lemma studentTLogPosterior_eq {a b ν : ℝ} (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) :
    studentTLogPosterior a b ν X y β γ =
      Real.log (b ^ a / Real.Gamma a) - (a + 1) * γ - b * Real.exp (-γ) -
        ((p : ℝ) / 2) * Real.log (2 * Real.pi) - ((p : ℝ) / 2) * γ -
        (‖β‖ ^ 2 / 2) * Real.exp (-γ) - ((n : ℝ) / 2 - 1) * γ +
        (n : ℝ) * Real.log (Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2))) -
        ((ν + 1) / 2) *
          ∑ i : Fin n, Real.log (1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν)) := by
  have hIG :
      Real.log (inverseGammaPDFReal a b (Real.exp γ)) =
        Real.log (b ^ a / Real.Gamma a) - (a + 1) * γ - b * Real.exp (-γ) := by
    rw [inverseGammaPDFReal_of_pos ha hb (Real.exp_pos γ)]
    have hpow : (Real.exp γ) ^ (-a - 1) = Real.exp (-(a + 1) * γ) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos γ), Real.log_exp]; ring_nf
    have hexp_neg : -b / Real.exp γ = -b * Real.exp (-γ) := by rw [Real.exp_neg]; ring
    rw [hpow, hexp_neg, mul_assoc (b ^ a / Real.Gamma a), ← Real.exp_add,
      Real.log_mul (div_pos (Real.rpow_pos_of_pos hb a) (Real.Gamma_pos_of_pos ha)).ne'
        (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hGauss :
      Real.log (multivariateGaussianPDFReal 0 (Real.exp γ • (1 : Matrix (Fin p) (Fin p) ℝ)) β) =
        -((p : ℝ) / 2) * Real.log (2 * Real.pi) - ((p : ℝ) / 2) * γ -
          (‖β‖ ^ 2 / 2) * Real.exp (-γ) := by
    rw [multivariateGaussianPDFReal_smul_one 0 (Real.exp_pos γ) β, Fintype.card_fin, sub_zero,
      Real.mul_rpow (by positivity) (Real.exp_pos γ).le,
      Real.log_mul (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos (Real.exp_pos γ) _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
        (Real.rpow_pos_of_pos (Real.exp_pos γ) _).ne',
      Real.log_rpow (by positivity), Real.log_rpow (Real.exp_pos γ), Real.log_exp, Real.log_exp,
      Real.exp_neg]
    ring
  set C := Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2))
  have hC : 0 < C := studentT_const_pos hν
  have hT :
      ∑ i : Fin n,
          Real.log (studentTPDFReal ν ((y i - (X *ᵥ β.ofLp) i) / Real.exp (γ / 2))) =
        (n : ℝ) * Real.log C -
          ((ν + 1) / 2) *
            ∑ i : Fin n, Real.log (1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν)) := by
    have hterm : ∀ i : Fin n,
        Real.log (studentTPDFReal ν ((y i - (X *ᵥ β.ofLp) i) / Real.exp (γ / 2))) =
          Real.log C -
            ((ν + 1) / 2) * Real.log (1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν)) := by
      intro i
      rw [studentTPDFReal_of_pos hν]
      have hsq : ((y i - (X *ᵥ β.ofLp) i) / Real.exp (γ / 2)) ^ 2 / ν =
          (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν) := by
        rw [div_pow, sq (Real.exp (γ / 2)), ← Real.exp_add, add_halves, div_div]
      rw [hsq, Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_rpow (by positivity)]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  rw [studentTLogPosterior_def, hIG, hGauss, hT]; ring

private lemma hasGradientAt_add_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun v ↦ f v + g v) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_const_mul_fun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f' x : E} (c : ℝ)
    (hf : HasGradientAt f f' x) :
    HasGradientAt (fun v ↦ c * f v) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.hasFDerivAt.const_smul c

private lemma hasGradientAt_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (s : Finset ι)
    (f : ι → E → ℝ) (f' : ι → E) (x : E)
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [Finset.sum_empty, map_zero] using hasFDerivAt_const (0 : ℝ) x
  | insert i t hi ih =>
    simpa only [Finset.sum_insert hi] using hasGradientAt_add_fun
      (hf i (Finset.mem_insert_self i t)) (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma inner_row_eq_mulVec (X : Matrix (Fin n) (Fin p) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    ⟪WithLp.toLp 2 (X i), β⟫ = (X *ᵥ β.ofLp) i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp, dotProduct_comm]
  rfl

/-- **Exact gradient of the Student-$t$ HMC log-posterior with respect to $\beta$**, valid for all
`a > 0`, `b > 0`, `ν > 0`. -/
theorem hasGradientAt_studentTLogPosterior_beta {a b ν : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hν : 0 < ν) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) :
    HasGradientAt (fun β' ↦ studentTLogPosterior a b ν X y β' γ)
      (studentTLogPosteriorGradBeta ν X y β γ) β := by
  set c₀ : ℝ :=
    Real.log (b ^ a / Real.Gamma a) - (a + 1) * γ - b * Real.exp (-γ) -
      ((p : ℝ) / 2) * Real.log (2 * Real.pi) - ((p : ℝ) / 2) * γ - ((n : ℝ) / 2 - 1) * γ +
      (n : ℝ) * Real.log (Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2)))
  have heq :
      (fun β' : EuclideanSpace ℝ (Fin p) ↦ studentTLogPosterior a b ν X y β' γ) =
        fun β' ↦ (-Real.exp (-γ) / 2 * ‖β'‖ ^ 2 + c₀) + (-((ν + 1) / 2)) * ∑ i : Fin n,
          Real.log (1 + (y i - ⟪WithLp.toLp 2 (X i), β'⟫) ^ 2 / (Real.exp γ * ν)) := by
    funext β'
    rw [studentTLogPosterior_eq ha hb hν X y β' γ]
    simp_rw [inner_row_eq_mulVec X β', c₀]; ring
  rw [heq]
  have hquad := TauCeti.hasGradientAt_mul_norm_sq_add (-Real.exp (-γ)) c₀ β
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasGradientAt
        (fun β' : EuclideanSpace ℝ (Fin p) ↦
          Real.log (1 + (y i - ⟪WithLp.toLp 2 (X i), β'⟫) ^ 2 / (Real.exp γ * ν)))
        ((-2 / (Real.exp γ * ν) *
            ((1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν))⁻¹ *
              (y i - (X *ᵥ β.ofLp) i))) • WithLp.toLp 2 (X i)) β := by
    intro i _
    set x_i : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (X i)
    have hlin : HasGradientAt (fun β' : EuclideanSpace ℝ (Fin p) ↦ y i - ⟪x_i, β'⟫) (-x_i) β := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      refine ((hasFDerivAt_const (y i) β).sub (innerSL ℝ x_i).hasFDerivAt).congr_fderiv ?_
      ext v; simp
    have hu : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2 / (Real.exp γ * ν))
        (2 * (y i - (X *ᵥ β.ofLp) i) / (Real.exp γ * ν)) (y i - ⟪x_i, β⟫) := by
      rw [inner_row_eq_mulVec X β i]
      simpa using (((hasDerivAt_pow 2 (y i - (X *ᵥ β.ofLp) i)).div_const
        (Real.exp γ * ν)).const_add 1)
    have hcomp := (hu.log (by positivity :
        0 < 1 + (y i - ⟪x_i, β⟫) ^ 2 / (Real.exp γ * ν)).ne').comp_hasGradientAt
      (g := fun β' : EuclideanSpace ℝ (Fin p) ↦ y i - ⟪x_i, β'⟫) hlin
    have hcoeff :
        (2 * (y i - (X *ᵥ β.ofLp) i) / (Real.exp γ * ν) /
            (1 + (y i - ⟪x_i, β⟫) ^ 2 / (Real.exp γ * ν))) • (-x_i) =
          (-2 / (Real.exp γ * ν) * ((1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν))⁻¹ *
            (y i - (X *ᵥ β.ofLp) i))) • x_i := by
      rw [inner_row_eq_mulVec X β i, smul_neg, ← neg_smul]; congr 1; ring
    rwa [hcoeff] at hcomp
  have hcomb := hasGradientAt_add_fun hquad
    (hasGradientAt_const_mul_fun (-((ν + 1) / 2))
      (hasGradientAt_finset_sum Finset.univ _ _ β hterm))
  have hgrad_eq :
      -(Real.exp (-γ)) • β + (-((ν + 1) / 2)) • ∑ i : Fin n,
          (-2 / (Real.exp γ * ν) * ((1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν))⁻¹ *
            (y i - (X *ᵥ β.ofLp) i))) • WithLp.toLp 2 (X i) =
        studentTLogPosteriorGradBeta ν X y β γ := by
    rw [studentTLogPosteriorGradBeta_def, Finset.smul_sum, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, Real.exp_neg]; congr 1; field_simp [hν.ne', (Real.exp_pos γ).ne']
  rwa [hgrad_eq] at hcomb

/-- Exact `gradient` identity for `ProbabilityTheory.studentTLogPosterior` with respect to
$\beta$. -/
theorem gradient_studentTLogPosterior_beta {a b ν : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hν : 0 < ν) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) :
    gradient (fun β' ↦ studentTLogPosterior a b ν X y β' γ) β =
      studentTLogPosteriorGradBeta ν X y β γ :=
  (hasGradientAt_studentTLogPosterior_beta ha hb hν X y β γ).gradient

/-- **Exact coordinate partial derivative of the Student-$t$ HMC log-posterior with respect to
$\beta_j$**, obtained from the Euclidean gradient along the $j$-th standard basis direction. -/
theorem hasDerivAt_studentTLogPosterior_coord {a b ν : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hν : 0 < ν) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) (j : Fin p) :
    HasDerivAt
      (fun t : ℝ ↦
        studentTLogPosterior a b ν X y (WithLp.toLp 2 (Function.update β.ofLp j t)) γ)
      (-Real.exp (-γ) * β j +
        Real.exp (-γ) * ((ν + 1) / ν) *
          ∑ i : Fin n,
            (1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν))⁻¹ *
              (y i - (X *ᵥ β.ofLp) i) * X i j)
      (β j) := by
  have hpt : ∀ t : ℝ, WithLp.toLp 2 (Function.update β.ofLp j t) =
      β + (t - β j) • EuclideanSpace.single j (1 : ℝ) := fun t ↦ by
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      Function.update_apply]
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have hline : HasDerivAt (fun t : ℝ ↦ β + (t - β j) • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) (β j) := by
    have hs : HasDerivAt (fun t : ℝ ↦ (t - β j) • EuclideanSpace.single j (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) (β j) :=
      ((hasDerivAt_id (β j)).sub_const (β j)).smul_const (EuclideanSpace.single j (1 : ℝ))
    simpa only [one_smul] using hs.const_add β
  have hgrad' :
      HasFDerivAt (fun β' ↦ studentTLogPosterior a b ν X y β' γ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          (studentTLogPosteriorGradBeta ν X y β γ))
        (β + (β j - β j) • EuclideanSpace.single j (1 : ℝ)) := by
    simpa only [sub_self, zero_smul, add_zero] using
      (hasGradientAt_studentTLogPosterior_beta ha hb hν X y β γ).hasFDerivAt
  have hcomp := hgrad'.comp_hasDerivAt (β j) hline
  have hfun_eq :
      (fun t : ℝ ↦
        studentTLogPosterior a b ν X y (WithLp.toLp 2 (Function.update β.ofLp j t)) γ) =
      (fun β' ↦ studentTLogPosterior a b ν X y β' γ) ∘
        (fun t : ℝ ↦ β + (t - β j) • EuclideanSpace.single j (1 : ℝ)) := by
    funext t; dsimp only [Function.comp_apply]; rw [hpt t]
  rw [hfun_eq]
  have hval :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          (studentTLogPosteriorGradBeta ν X y β γ)) (EuclideanSpace.single j (1 : ℝ)) =
        -Real.exp (-γ) * β j + Real.exp (-γ) * ((ν + 1) / ν) *
          ∑ i : Fin n,
            (1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν))⁻¹ *
              (y i - (X *ᵥ β.ofLp) i) * X i j := by
    have hsum_apply :
        ∀ f : Fin n → EuclideanSpace ℝ (Fin p), (∑ i : Fin n, f i) j = ∑ i : Fin n, f i j :=
      fun f ↦ by simp
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
      EuclideanSpace.inner_single_left, map_one, one_mul, studentTLogPosteriorGradBeta_def,
      PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hsum_apply]
    congr 2
  rwa [hval] at hcomp

/-- **Exact derivative of the Student-$t$ HMC log-posterior with respect to $\gamma = \log \tau$**,
valid for all `a > 0`, `b > 0`, `ν > 0`. -/
theorem hasDerivAt_studentTLogPosterior_gamma {a b ν : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hν : 0 < ν) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) :
    HasDerivAt (fun γ' ↦ studentTLogPosterior a b ν X y β γ')
      (studentTLogPosteriorDerivGamma a b ν X y β γ) γ := by
  set c₀ : ℝ :=
    Real.log (b ^ a / Real.Gamma a) +
      ((n : ℝ) * Real.log (Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2))) -
        ((p : ℝ) / 2) * Real.log (2 * Real.pi))
  set c₁ : ℝ := -(a + 1) - (p : ℝ) / 2 - ((n : ℝ) / 2 - 1)
  have heq :
      (fun γ' : ℝ ↦ studentTLogPosterior a b ν X y β γ') =
        fun γ' ↦ c₀ + c₁ * γ' + (-(b + ‖β‖ ^ 2 / 2)) * Real.exp (-γ') + (-((ν + 1) / 2)) *
          ∑ i : Fin n, Real.log (1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ' * ν)) := by
    funext γ'; rw [studentTLogPosterior_eq ha hb hν X y β γ']; simp only [c₀, c₁]; ring
  rw [heq]
  have hlin : HasDerivAt (fun γ' : ℝ ↦ c₀ + c₁ * γ') c₁ γ := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id γ).const_mul c₁).const_add c₀
  have hexp_neg : HasDerivAt (fun γ' : ℝ ↦ Real.exp (-γ')) (-Real.exp (-γ)) γ := by
    simpa using (hasDerivAt_neg γ).exp
  have hexp_term : HasDerivAt (fun γ' : ℝ ↦ (-(b + ‖β‖ ^ 2 / 2)) * Real.exp (-γ'))
      ((b + ‖β‖ ^ 2 / 2) * Real.exp (-γ)) γ := by
    convert hexp_neg.const_mul (-(b + ‖β‖ ^ 2 / 2)) using 1; ring
  have hlog_term : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun γ' : ℝ ↦ Real.log (1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ' * ν)))
        (-((y i - (X *ᵥ β.ofLp) i) ^ 2 / ν) * Real.exp (-γ) /
          (1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν))) γ := by
    intro i _
    have hfun : (fun γ' : ℝ ↦ 1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ' * ν)) =
        fun γ' : ℝ ↦ 1 + ((y i - (X *ᵥ β.ofLp) i) ^ 2 / ν) * Real.exp (-γ') := by
      funext γ'; rw [Real.exp_neg]; ring
    have hu : HasDerivAt (fun γ' : ℝ ↦ 1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ' * ν))
        (-((y i - (X *ᵥ β.ofLp) i) ^ 2 / ν) * Real.exp (-γ)) γ := by
      rw [hfun]
      convert ((hexp_neg.const_mul ((y i - (X *ᵥ β.ofLp) i) ^ 2 / ν)).const_add 1) using 1; ring
    exact hu.log (by positivity : 0 < 1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν)).ne'
  convert ((hlin.add hexp_term).add ((HasDerivAt.fun_sum hlog_term).const_mul (-((ν + 1) / 2))))
    using 1
  rw [studentTLogPosteriorDerivGamma_def, ← norm_sq_eq_dotProduct, Finset.mul_sum, Finset.mul_sum]
  have hsplit : c₁ + (b + ‖β‖ ^ 2 / 2) * Real.exp (-γ) =
      -(a + 1) + b * Real.exp (-γ) + Real.exp (-γ) / 2 * ‖β‖ ^ 2 -
        ((n : ℝ) / 2 + (p : ℝ) / 2 - 1) := by simp only [c₁]; ring
  rw [add_assoc, hsplit, ← add_assoc]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden_ne : 1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν) ≠ 0 :=
    (by positivity : 0 < 1 + (y i - (X *ᵥ β.ofLp) i) ^ 2 / (Real.exp γ * ν)).ne'
  field_simp [hν.ne', hden_ne]

/-- **Euclidean gradient in $\beta$ of the Jacobian-transformed normalized posterior density**:
for `a, b, ν > 0`, differentiating `log ((1/2) * exp(γ/2) * linRegPosteriorDensity ...)` with
respect to $\beta$ gives `studentTLogPosteriorGradBeta ν X y β γ`. -/
theorem hasGradientAt_log_jacobian_linRegPosteriorDensity_studentT_beta {a b ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) :
    HasGradientAt
      (fun β' : EuclideanSpace ℝ (Fin p) ↦
        Real.log ((1 / 2) * Real.exp (γ / 2) *
          linRegPosteriorDensity (normalInvGammaPriorPDF a b) (studentTPDFReal ν)
            (fun i j ↦ X i j) y (β'.ofLp, Real.exp (γ / 2))))
      (studentTLogPosteriorGradBeta ν X y β γ) β := by
  have heq :
      (fun β' : EuclideanSpace ℝ (Fin p) ↦
        Real.log ((1 / 2) * Real.exp (γ / 2) *
          linRegPosteriorDensity (normalInvGammaPriorPDF a b) (studentTPDFReal ν)
            (fun i j ↦ X i j) y (β'.ofLp, Real.exp (γ / 2)))) =
      fun β' ↦ studentTLogPosterior a b ν X y β' γ -
        Real.log (linRegMarginal (normalInvGammaPriorPDF a b) (studentTPDFReal ν)
          (fun i j ↦ X i j) y) :=
    funext fun β' ↦ log_jacobian_linRegPosteriorDensity_studentT_eq ha hb hν X y β' γ
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  exact (hasGradientAt_studentTLogPosterior_beta ha hb hν X y β γ).hasFDerivAt.sub_const _

/-- **Log-variance derivative in $\gamma$ of the Jacobian-transformed normalized posterior
density**: for `a, b, ν > 0`, differentiating `log ((1/2) * exp(γ/2) * linRegPosteriorDensity ...)`
with respect to $\gamma$ gives `studentTLogPosteriorDerivGamma a b ν X y β γ`. -/
theorem hasDerivAt_log_jacobian_linRegPosteriorDensity_studentT_gamma {a b ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ) :
    HasDerivAt
      (fun γ' : ℝ ↦
        Real.log ((1 / 2) * Real.exp (γ' / 2) *
          linRegPosteriorDensity (normalInvGammaPriorPDF a b) (studentTPDFReal ν)
            (fun i j ↦ X i j) y (β.ofLp, Real.exp (γ' / 2))))
      (studentTLogPosteriorDerivGamma a b ν X y β γ) γ := by
  have heq :
      (fun γ' : ℝ ↦
        Real.log ((1 / 2) * Real.exp (γ' / 2) *
          linRegPosteriorDensity (normalInvGammaPriorPDF a b) (studentTPDFReal ν)
            (fun i j ↦ X i j) y (β.ofLp, Real.exp (γ' / 2)))) =
      fun γ' ↦ studentTLogPosterior a b ν X y β γ' -
        Real.log (linRegMarginal (normalInvGammaPriorPDF a b) (studentTPDFReal ν)
          (fun i j ↦ X i j) y) :=
    funext fun γ' ↦ log_jacobian_linRegPosteriorDensity_studentT_eq ha hb hν X y β γ'
  rw [heq]
  exact (hasDerivAt_studentTLogPosterior_gamma ha hb hν X y β γ).sub_const _

end StudentTHMCGradient

end Papers.arxiv_2501_06349

end
