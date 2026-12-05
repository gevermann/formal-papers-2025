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
public import PaperLib.Statistics.Bayesian.RidgePrecision
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Papers.arxiv_2501_06349.LinearRegressionRobustness

import TauCeti.Probability.Distributions.InverseGamma.Moments
import TauCeti.Probability.Distributions.MultivariateT.Moments

/-!
# Normal Conjugate Posterior for Bayesian Linear Regression (`arXiv:2501.06349`)

Formalization of Proposition 5 in Appendix A (`\label{sec:numerical}`, `\label{prop:post_norm}`) of
Philippe Gagnon, *Simple proof of robustness for Bayesian heavy-tailed linear regression models*
(`arXiv:2501.06349`), together with the exact bridge to the Section 2--3 linear-regression
posterior under Normal--Inverse-Gamma priors (`\label{ass:prior}`, `\label{eqn:post}`,
`\label{eqn:constant}`):

1. **Conjugate normal linear regression posterior (`\label{prop:post_norm}`)**: under the
   conjugate prior $\tau = \sigma^2 \sim \mathrm{InvGamma}(a, b)$ and
   $\beta \mid \tau \sim \mathcal{N}(0, \tau I_p)$ with standard normal errors, defines the
   posterior precision $X^\top X + I_p$, mean $\hat{\beta} = (X^\top X + I_p)^{-1} X^\top y$,
   shape $(2a + n)/2$, and scale $(2b + y^\top y - \hat{\beta}^\top (X^\top X + I_p)\hat{\beta})/2$;
   proves completion of the square, the unnormalized joint density factorization with explicit
   positive normalizing constant, full normalization to a probability measure on $(\beta, \tau)$,
   the $\mathrm{InvGamma}$ marginal and moments of $\tau = \sigma^2$, the multivariate Gaussian
   conditional law and density of $\beta \mid \tau$, the multivariate Student-$t$ marginal of
   $\beta$, and the posterior expectation $\mathbb{E}[\beta \mid y] = \hat{\beta}$ whenever
   $1 < 2a + n$ (in particular for all $n > 0$).
2. **Parameterization and Section 3 posterior bridges**: proves the Jacobian-$2\sigma$ bridge
   between $(\beta, \tau)$ and $(\beta, \sigma)$ on `EuclideanSpace ℝ (Fin p) × ℝ`, and identifies
   `linRegUnnormIntegrand`, `linRegMarginal`, `linRegPosteriorDensity`, and
   `linRegPosteriorMeasure` specialized to `normalInvGammaPriorPDF a b` and `gaussianPDFReal 0 1`
   directly with `normalRegUnnormPosteriorSigma`, `normalRegNormConst`,
   `normalRegPosteriorDensitySigma`, and `normalRegPosteriorMeasureSigma`, yielding
   $\mathbb{E}[\beta \mid y] = (X^\top X + I_p)^{-1} X^\top y$ under `linRegPosteriorMeasure`.

## Main declarations

* Conjugate parameters & completion of the square: `ProbabilityTheory.normalRegPrecision`,
  `ProbabilityTheory.normalRegBetaHat`, `ProbabilityTheory.normalRegPostShape`,
  `ProbabilityTheory.normalRegPostScale`, `ProbabilityTheory.posDef_normalRegPrecision`,
  `ProbabilityTheory.normalRegPostScale_pos`, `ProbabilityTheory.normalReg_completion_of_square`.
* Joint posterior density, factorization & measure: `ProbabilityTheory.normalRegUnnormPosteriorTau`,
  `ProbabilityTheory.normalRegNormConst`,
  `ProbabilityTheory.normalRegUnnormPosteriorTau_eq_const_mul`,
  `ProbabilityTheory.normalRegPosteriorDensityTau`,
  `ProbabilityTheory.normalRegPosteriorMeasureTau`,
  `ProbabilityTheory.normalRegPosteriorBetaKernel`,
  `ProbabilityTheory.isProbabilityMeasure_normalRegPosteriorMeasureTau`.
* Marginals, conditional $\beta \mid \tau$ & posterior mean:
  `ProbabilityTheory.map_snd_normalRegPosteriorMeasureTau`,
  `ProbabilityTheory.map_fst_normalRegPosteriorMeasureTau`,
  `ProbabilityTheory.isCondKernel_map_swap_normalRegPosteriorMeasureTau`,
  `ProbabilityTheory.condKernel_map_swap_normalRegPosteriorMeasureTau`,
  `ProbabilityTheory.integrable_fst_normalRegPosteriorMeasureTau`,
  `ProbabilityTheory.integral_fst_normalRegPosteriorMeasureTau`,
  `ProbabilityTheory.integral_fst_normalRegPosteriorMeasureTau_of_pos`.
* $(\beta, \sigma)$ bridge (`τ = σ^2`) & Section 3 `linReg*` specialization:
  `ProbabilityTheory.normalRegUnnormPosteriorSigma`,
  `ProbabilityTheory.normalRegPosteriorDensitySigma`,
  `ProbabilityTheory.normalRegPosteriorMeasureSigma`,
  `ProbabilityTheory.map_sq_normalRegPosteriorMeasureSigma`,
  `ProbabilityTheory.integral_fst_normalRegPosteriorMeasureSigma`,
  `ProbabilityTheory.integral_fst_normalRegPosteriorMeasureSigma_of_pos`,
  `ProbabilityTheory.condIsoNormalPDFReal_eq_multivariateGaussianPDFReal`,
  `ProbabilityTheory.linRegUnnormIntegrand_normalInvGammaPrior_gaussian_eq`,
  `ProbabilityTheory.linRegMarginal_normalInvGammaPrior_gaussian_eq`,
  `ProbabilityTheory.linRegPosteriorDensity_normalInvGammaPrior_gaussian_eq`,
  `ProbabilityTheory.linRegPosteriorDensity_normalInvGammaPrior_gaussian_eq_of_pos`,
  `ProbabilityTheory.map_toLp_linRegPosteriorMeasure_normalInvGammaPrior_gaussian`,
  `ProbabilityTheory.integral_fst_linRegPosteriorMeasure_normalInvGammaPrior_gaussian`,
  `ProbabilityTheory.integral_fst_linRegPosteriorMeasure_normalInvGammaPrior_gaussian_of_pos`.

## Source correspondence

* Appendix A (`\label{sec:numerical}`), Proposition 5 (`\label{prop:post_norm}`), specialized from
  Sections 2--3 (`\label{ass:prior}`, `\label{eqn:post}`, `\label{eqn:constant}`).

-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_06349

/-! ### Conjugate parameters and completion of the square -/

section ConjugateParameters

variable {n p : ℕ}

/-- Conjugate posterior precision matrix $A = X^\top X + I_p$ for Bayesian normal linear
regression with standard normal coefficient prior $\beta \mid \tau \sim \mathcal{N}(0, \tau I_p)$.
-/
def normalRegPrecision (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Xᵀ * X + 1

/-- Unfolding equation for `ProbabilityTheory.normalRegPrecision`. -/
lemma normalRegPrecision_def (X : Matrix (Fin n) (Fin p) ℝ) :
    normalRegPrecision X = Xᵀ * X + 1 := by rfl

/-- `ProbabilityTheory.normalRegPrecision` coincides with `ProbabilityTheory.ridgePrecision X 1`.
-/
theorem normalRegPrecision_eq_ridgePrecision (X : Matrix (Fin n) (Fin p) ℝ) :
    normalRegPrecision X = ridgePrecision X 1 := by
  rw [normalRegPrecision_def, ridgePrecision_def, Pi.one_def, Matrix.diagonal_one]

/-- The conjugate posterior precision matrix $X^\top X + I_p$ is symmetric. -/
theorem isSymm_normalRegPrecision (X : Matrix (Fin n) (Fin p) ℝ) :
    (normalRegPrecision X).IsSymm := by
  rw [normalRegPrecision_eq_ridgePrecision]
  exact isSymm_ridgePrecision X 1

/-- The conjugate posterior precision matrix $X^\top X + I_p$ is positive definite for every
design matrix $X$. -/
theorem posDef_normalRegPrecision (X : Matrix (Fin n) (Fin p) ℝ) :
    (normalRegPrecision X).PosDef := by
  rw [normalRegPrecision_eq_ridgePrecision]
  exact posDef_ridgePrecision X fun _ ↦ zero_lt_one

/-- The determinant of $X^\top X + I_p$ is strictly positive. -/
theorem det_normalRegPrecision_pos (X : Matrix (Fin n) (Fin p) ℝ) :
    0 < (normalRegPrecision X).det :=
  (posDef_normalRegPrecision X).det_pos

/-- The inverse precision matrix $(X^\top X + I_p)^{-1}$ is positive definite. -/
theorem posDef_inv_normalRegPrecision (X : Matrix (Fin n) (Fin p) ℝ) :
    (normalRegPrecision X)⁻¹.PosDef :=
  (posDef_normalRegPrecision X).inv

/-- Conjugate posterior mean $\hat{\beta} = (X^\top X + I_p)^{-1} X^\top y$ in
`EuclideanSpace ℝ (Fin p)`. -/
def normalRegBetaHat (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 ((Xᵀ * X + 1)⁻¹ *ᵥ (Xᵀ *ᵥ y))

/-- Unfolding equation for `ProbabilityTheory.normalRegBetaHat`. -/
lemma normalRegBetaHat_def (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    normalRegBetaHat X y = WithLp.toLp 2 ((Xᵀ * X + 1)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := by rfl

/-- In coordinates, `ProbabilityTheory.normalRegBetaHat` agrees with
`ProbabilityTheory.ridgeMean X 1 y`. -/
theorem normalRegBetaHat_ofLp_eq_ridgeMean (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    (normalRegBetaHat X y).ofLp = ridgeMean X 1 y := by
  rw [normalRegBetaHat_def, WithLp.ofLp_toLp, ridgeMean_def, ← normalRegPrecision_eq_ridgePrecision,
    normalRegPrecision_def]

/-- Multiplying the posterior mean $\hat{\beta}$ by $X^\top X + I_p$ recovers $X^\top y$. -/
theorem normalRegPrecision_mulVec_normalRegBetaHat (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    normalRegPrecision X *ᵥ (normalRegBetaHat X y).ofLp = Xᵀ *ᵥ y := by
  have hunit : IsUnit (normalRegPrecision X).det :=
    isUnit_iff_ne_zero.mpr (det_normalRegPrecision_pos X).ne'
  rw [normalRegBetaHat_def, WithLp.ofLp_toLp, ← normalRegPrecision_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Conjugate posterior Inverse-Gamma shape parameter $(2a + n)/2$. -/
def normalRegPostShape (n : ℕ) (a : ℝ) : ℝ :=
  (2 * a + (n : ℝ)) / 2

/-- Unfolding equation for `ProbabilityTheory.normalRegPostShape`. -/
lemma normalRegPostShape_def (n : ℕ) (a : ℝ) :
    normalRegPostShape n a = (2 * a + (n : ℝ)) / 2 := by rfl

/-- Positivity of `ProbabilityTheory.normalRegPostShape` for `a > 0`. -/
theorem normalRegPostShape_pos (n : ℕ) {a : ℝ} (ha : 0 < a) : 0 < normalRegPostShape n a := by
  rw [normalRegPostShape_def]; positivity

/-- Conjugate posterior Inverse-Gamma scale parameter
$(2b + y^\top y - \hat{\beta}^\top (X^\top X + I_p) \hat{\beta}) / 2$. -/
def normalRegPostScale (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b : ℝ) : ℝ :=
  (2 * b + y ⬝ᵥ y -
      (normalRegBetaHat X y).ofLp ⬝ᵥ ((Xᵀ * X + 1) *ᵥ (normalRegBetaHat X y).ofLp)) / 2

/-- Unfolding equation for `ProbabilityTheory.normalRegPostScale`. -/
lemma normalRegPostScale_def (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b : ℝ) :
    normalRegPostScale X y b =
      (2 * b + y ⬝ᵥ y -
        (normalRegBetaHat X y).ofLp ⬝ᵥ ((Xᵀ * X + 1) *ᵥ (normalRegBetaHat X y).ofLp)) / 2 := by
  rfl

/-- `ProbabilityTheory.normalRegPostScale` coincides with `ProbabilityTheory.ridgeScale X 1 y b`.
-/
theorem normalRegPostScale_eq_ridgeScale (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b : ℝ) :
    normalRegPostScale X y b = ridgeScale X 1 y b := by
  have hdot :
      (normalRegBetaHat X y).ofLp ⬝ᵥ ((Xᵀ * X + 1) *ᵥ (normalRegBetaHat X y).ofLp) =
        y ⬝ᵥ (X *ᵥ ridgeMean X 1 y) := by
    rw [← normalRegPrecision_def, normalRegPrecision_mulVec_normalRegBetaHat,
      normalRegBetaHat_ofLp_eq_ridgeMean, dotProduct_comm, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [normalRegPostScale_def, hdot, ridgeScale_def, ridgeRss_def]
  ring

/-- The posterior scale parameter dominates the prior scale $b$. -/
theorem le_normalRegPostScale (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b : ℝ) :
    b ≤ normalRegPostScale X y b := by
  rw [normalRegPostScale_eq_ridgeScale]
  exact le_ridgeScale X (fun _ ↦ zero_lt_one) y b

/-- Strict positivity of `ProbabilityTheory.normalRegPostScale` for `b > 0`. -/
theorem normalRegPostScale_pos (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {b : ℝ}
    (hb : 0 < b) : 0 < normalRegPostScale X y b :=
  hb.trans_le (le_normalRegPostScale X y b)

/-- **Exact completion-of-square identity** for Bayesian normal linear regression with isotropic
standard-normal coefficient prior:
$(y - X\beta)^\top (y - X\beta) + \beta^\top \beta =
y^\top y + (\beta - \hat{\beta})^\top (X^\top X + I_p) (\beta - \hat{\beta}) -
\hat{\beta}^\top (X^\top X + I_p) \hat{\beta}$. -/
theorem normalReg_completion_of_square (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    (y - X *ᵥ β.ofLp) ⬝ᵥ (y - X *ᵥ β.ofLp) + β.ofLp ⬝ᵥ β.ofLp =
      y ⬝ᵥ y +
        (β.ofLp - (normalRegBetaHat X y).ofLp) ⬝ᵥ
          ((Xᵀ * X + 1) *ᵥ (β.ofLp - (normalRegBetaHat X y).ofLp)) -
        (normalRegBetaHat X y).ofLp ⬝ᵥ
          ((Xᵀ * X + 1) *ᵥ (normalRegBetaHat X y).ofLp) := by
  have hridge := ridge_completion_of_square X (ψ := 1) (fun _ ↦ zero_lt_one) y β.ofLp
  rw [← normalRegPrecision_eq_ridgePrecision, normalRegPrecision_def,
    ← normalRegBetaHat_ofLp_eq_ridgeMean, ridgeRss_def,
    ← normalRegBetaHat_ofLp_eq_ridgeMean, Pi.one_def, Matrix.diagonal_one,
    Matrix.one_mulVec] at hridge
  have hdot : y ⬝ᵥ (X *ᵥ (normalRegBetaHat X y).ofLp) =
      (normalRegBetaHat X y).ofLp ⬝ᵥ ((Xᵀ * X + 1) *ᵥ (normalRegBetaHat X y).ofLp) := by
    rw [← normalRegPrecision_def, normalRegPrecision_mulVec_normalRegBetaHat,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  linarith

end ConjugateParameters

/-! ### Unnormalized joint posterior density and factorization -/

section PosteriorFactorization

variable {n p : ℕ}

private lemma inner_toEuclideanLin_eq_dotProduct {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k ℝ) (u v : EuclideanSpace ℝ k) :
    ⟪u, M.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    star_trivial, dotProduct_comm]

private lemma norm_sq_eq_dotProduct (β : EuclideanSpace ℝ (Fin p)) :
    ‖β‖ ^ 2 = β.ofLp ⬝ᵥ β.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]

/-- Unnormalized joint posterior density on $(\beta, \tau)$ ($\tau = \sigma^2$) for Bayesian normal
linear regression with $\tau \sim \mathrm{InvGamma}(a, b)$,
$\beta \mid \tau \sim \mathcal{N}(0, \tau I_p)$, and i.i.d. standard normal errors
$Y_i = x_i^\top \beta + \sqrt{\tau} \varepsilon_i$. -/
def normalRegUnnormPosteriorTau (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (τ : ℝ) : ℝ :=
  inverseGammaPDFReal a b τ * multivariateGaussianPDFReal 0 (τ • 1) β *
    ∏ i : Fin n, (Real.sqrt τ)⁻¹ * gaussianPDFReal 0 1 ((y i - (X *ᵥ β.ofLp) i) / Real.sqrt τ)

/-- Unfolding equation for `ProbabilityTheory.normalRegUnnormPosteriorTau`. -/
lemma normalRegUnnormPosteriorTau_def (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (τ : ℝ) :
    normalRegUnnormPosteriorTau a b X y β τ =
      inverseGammaPDFReal a b τ * multivariateGaussianPDFReal 0 (τ • 1) β *
        ∏ i : Fin n,
          (Real.sqrt τ)⁻¹ * gaussianPDFReal 0 1 ((y i - (X *ᵥ β.ofLp) i) / Real.sqrt τ) := by
  rfl

/-- Nonnegativity of `ProbabilityTheory.normalRegUnnormPosteriorTau` at all arguments. -/
theorem normalRegUnnormPosteriorTau_nonneg (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (τ : ℝ) :
    0 ≤ normalRegUnnormPosteriorTau a b X y β τ := by
  rw [normalRegUnnormPosteriorTau_def]
  refine mul_nonneg (mul_nonneg (inverseGammaPDFReal_nonneg a b τ)
    (multivariateGaussianPDFReal_nonneg 0 (τ • 1) β)) ?_
  exact Finset.prod_nonneg fun i _ ↦
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg τ)) (gaussianPDFReal_nonneg 0 1 _)

/-- `ProbabilityTheory.normalRegUnnormPosteriorTau` vanishes for nonpositive $\tau$. -/
@[simp]
theorem normalRegUnnormPosteriorTau_of_nonpos (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) {τ : ℝ} (hτ : τ ≤ 0) :
    normalRegUnnormPosteriorTau a b X y β τ = 0 := by
  rw [normalRegUnnormPosteriorTau_def, inverseGammaPDFReal_of_nonpos hτ, zero_mul, zero_mul]

/-- Joint measurability of `ProbabilityTheory.normalRegUnnormPosteriorTau` in $(\beta, \tau)$. -/
@[fun_prop]
theorem measurable_normalRegUnnormPosteriorTau (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    Measurable fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
      normalRegUnnormPosteriorTau a b X y q.1 q.2 := by
  have heq :
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        normalRegUnnormPosteriorTau a b X y q.1 q.2) =
      fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        if 0 < q.2 then
          inverseGammaPDFReal a b q.2 *
            ((2 * Real.pi * q.2) ^ (-(p : ℝ) / 2) * Real.exp (-‖q.1‖ ^ 2 / (2 * q.2))) *
            ∏ i : Fin n,
              (Real.sqrt q.2)⁻¹ *
                gaussianPDFReal 0 1 ((y i - (X *ᵥ q.1.ofLp) i) / Real.sqrt q.2)
        else 0 := by
    funext q
    rcases le_or_gt q.2 0 with hq | hq
    · rw [normalRegUnnormPosteriorTau_of_nonpos a b X y q.1 hq, ite_eq_right (not_lt.mpr hq)]
    · rw [ite_eq_left hq, normalRegUnnormPosteriorTau_def,
        multivariateGaussianPDFReal_smul_one 0 hq q.1, Fintype.card_fin, sub_zero]
  rw [heq]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  have hcoord : ∀ i : Fin n,
      Measurable fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ (X *ᵥ q.1.ofLp) i := fun i ↦ by
    simp_rw [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp measurable_fst)
  have h1 : Measurable fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ inverseGammaPDFReal a b q.2 :=
    (measurable_inverseGammaPDFReal a b).comp measurable_snd
  have h2 : Measurable fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
      (2 * Real.pi * q.2) ^ (-(p : ℝ) / 2) * Real.exp (-‖q.1‖ ^ 2 / (2 * q.2)) := by fun_prop
  have h3 : Measurable fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
      ∏ i : Fin n,
        (Real.sqrt q.2)⁻¹ * gaussianPDFReal 0 1 ((y i - (X *ᵥ q.1.ofLp) i) / Real.sqrt q.2) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (by fun_prop : Measurable
      fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ (Real.sqrt q.2)⁻¹).mul
        ((measurable_gaussianPDFReal 0 1).comp ((measurable_const.sub (hcoord i)).div
          (by fun_prop)))
  exact (h1.mul h2).mul h3

/-- Explicit normalizing constant (marginal likelihood) for the conjugate normal linear regression
posterior. -/
def normalRegNormConst (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) *
    (b ^ a * Real.Gamma (normalRegPostShape n a) /
      (Real.Gamma a * (normalRegPostScale X y b) ^ (normalRegPostShape n a))) /
    Real.sqrt (normalRegPrecision X).det

/-- Unfolding equation for `ProbabilityTheory.normalRegNormConst`. -/
lemma normalRegNormConst_def (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    normalRegNormConst a b X y =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (b ^ a * Real.Gamma (normalRegPostShape n a) /
          (Real.Gamma a * (normalRegPostScale X y b) ^ (normalRegPostShape n a))) /
        Real.sqrt (normalRegPrecision X).det := by rfl

/-- Positivity of `ProbabilityTheory.normalRegNormConst` for positive prior parameters `a > 0`
and `b > 0`. -/
theorem normalRegNormConst_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    0 < normalRegNormConst a b X y := by
  rw [normalRegNormConst_def]
  have ha' := normalRegPostShape_pos n ha
  have hb' := normalRegPostScale_pos X y hb
  have hdet := det_normalRegPrecision_pos X
  have hg1 : 0 < Real.Gamma (normalRegPostShape n a) := Real.Gamma_pos_of_pos ha'
  have hg2 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  positivity

/-- **Exact joint posterior density factorization**: for `a > 0` and `b > 0`, the unnormalized
joint density of $(\beta, \tau)$ equals `normalRegNormConst a b X y` times the product of the
$\mathrm{InvGamma}((2a+n)/2, b_{\mathrm{post}})$ density in $\tau$ and the
$\mathcal{N}(\hat{\beta}, \tau (X^\top X + I_p)^{-1})$ density in $\beta$. Holds for all $\beta$
and $\tau$ (both sides vanish for $\tau \le 0$). -/
theorem normalRegUnnormPosteriorTau_eq_const_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (τ : ℝ) :
    normalRegUnnormPosteriorTau a b X y β τ =
      normalRegNormConst a b X y *
        (inverseGammaPDFReal (normalRegPostShape n a) (normalRegPostScale X y b) τ *
          multivariateGaussianPDFReal (normalRegBetaHat X y) (τ • (Xᵀ * X + 1)⁻¹) β) := by
  rcases le_or_gt τ 0 with hτ | hτ
  · rw [normalRegUnnormPosteriorTau_of_nonpos a b X y β hτ,
      inverseGammaPDFReal_of_nonpos hτ, zero_mul, mul_zero]
  set A := normalRegPrecision X
  set βhat := normalRegBetaHat X y
  set a' := normalRegPostShape n a
  set b' := normalRegPostScale X y b
  have ha' : 0 < a' := normalRegPostShape_pos n ha
  have hb' : 0 < b' := normalRegPostScale_pos X y hb
  have hdetA : 0 < A.det := det_normalRegPrecision_pos X
  have hinvA : A⁻¹.PosDef := posDef_inv_normalRegPrecision X
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlik :
      (∏ i : Fin n,
          (Real.sqrt τ)⁻¹ * gaussianPDFReal 0 1 ((y i - (X *ᵥ β.ofLp) i) / Real.sqrt τ)) =
        (2 * Real.pi) ^ (-(n : ℝ) / 2) * τ ^ (-(n : ℝ) / 2) *
          Real.exp (-((y - X *ᵥ β.ofLp) ⬝ᵥ (y - X *ᵥ β.ofLp)) / (2 * τ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      prod_gaussianPDFReal_zero_one, Fintype.card_fin]
    have hpow_sqrt : ((Real.sqrt τ)⁻¹) ^ n = τ ^ (-(n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le, ← Real.rpow_natCast _ n,
        ← Real.rpow_mul hτ.le]
      congr 1; ring
    have hsum_sq :
        ∑ i : Fin n, ((y i - (X *ᵥ β.ofLp) i) / Real.sqrt τ) ^ 2 =
          ((y - X *ᵥ β.ofLp) ⬝ᵥ (y - X *ᵥ β.ofLp)) / τ := by
      simp_rw [div_pow, Real.sq_sqrt hτ.le, ← Finset.sum_div]
      congr 1
      simp only [dotProduct, Pi.sub_apply, sq]
    rw [hpow_sqrt, hsum_sq, show -(((y - X *ᵥ β.ofLp) ⬝ᵥ (y - X *ᵥ β.ofLp)) / τ) / 2 =
      -((y - X *ᵥ β.ofLp) ⬝ᵥ (y - X *ᵥ β.ofLp)) / (2 * τ) by ring]
    ring
  have hprior_beta :
      multivariateGaussianPDFReal 0 (τ • (1 : Matrix (Fin p) (Fin p) ℝ)) β =
        (2 * Real.pi) ^ (-(p : ℝ) / 2) * τ ^ (-(p : ℝ) / 2) *
          Real.exp (-(β.ofLp ⬝ᵥ β.ofLp) / (2 * τ)) := by
    rw [multivariateGaussianPDFReal_smul_one 0 hτ β, Fintype.card_fin, sub_zero,
      norm_sq_eq_dotProduct, Real.mul_rpow hpi.le hτ.le]
  have hinv_smul : (τ • A⁻¹)⁻¹ = τ⁻¹ • A := by
    have h1 : (τ • A⁻¹)⁻¹ = τ⁻¹ • (A⁻¹)⁻¹ := by
      simpa [Units.smul_def] using
        Matrix.inv_smul' A⁻¹ (Units.mk0 τ hτ.ne') hinvA.det_pos.ne'.isUnit
    rw [h1, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetA.ne')]
  have hdet_smul : (τ • A⁻¹).det ^ (-(1 : ℝ) / 2) = τ ^ (-(p : ℝ) / 2) * Real.sqrt A.det := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Real.mul_rpow (pow_nonneg hτ.le p) (inv_nonneg.mpr hdetA.le),
      ← Real.rpow_natCast τ p, ← Real.rpow_mul hτ.le,
      Real.inv_rpow hdetA.le, ← Real.rpow_neg hdetA.le, Real.sqrt_eq_rpow]
    congr 2 <;> ring
  have hpost_beta :
      multivariateGaussianPDFReal βhat (τ • (Xᵀ * X + 1)⁻¹) β =
        (2 * Real.pi) ^ (-(p : ℝ) / 2) * τ ^ (-(p : ℝ) / 2) * Real.sqrt A.det *
          Real.exp (-((β.ofLp - βhat.ofLp) ⬝ᵥ (A *ᵥ (β.ofLp - βhat.ofLp))) / (2 * τ)) := by
    rw [multivariateGaussianPDFReal_def]; dsimp only
    rw [Fintype.card_fin, ← normalRegPrecision_def, hinv_smul, hdet_smul, map_smul,
      LinearMap.smul_apply, inner_smul_right, inner_toEuclideanLin_eq_dotProduct, WithLp.ofLp_sub]
    congr 1
    · ring
    · congr 1; field_simp [hτ.ne']
  have hexp :
      Real.exp (-b / τ) * Real.exp (-(β.ofLp ⬝ᵥ β.ofLp) / (2 * τ)) *
          Real.exp (-((y - X *ᵥ β.ofLp) ⬝ᵥ (y - X *ᵥ β.ofLp)) / (2 * τ)) =
        Real.exp (-b' / τ) *
          Real.exp (-((β.ofLp - βhat.ofLp) ⬝ᵥ (A *ᵥ (β.ofLp - βhat.ofLp))) / (2 * τ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hcomp := normalReg_completion_of_square X y β
    have hb'_eq : 2 * b' = 2 * b + y ⬝ᵥ y - βhat.ofLp ⬝ᵥ (A *ᵥ βhat.ofLp) := by
      simp only [b', normalRegPostScale_def, A, normalRegPrecision_def, βhat]; ring
    rw [← normalRegPrecision_def] at hcomp
    field_simp [hτ.ne']
    linarith
  have hτ_pow : τ ^ (-a - 1) * τ ^ (-(p : ℝ) / 2) * τ ^ (-(n : ℝ) / 2) =
      τ ^ (-a' - 1) * τ ^ (-(p : ℝ) / 2) := by
    rw [← Real.rpow_add hτ, ← Real.rpow_add hτ, ← Real.rpow_add hτ]
    congr 1; simp only [a', normalRegPostShape_def]; ring
  have hΓa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hΓa' : Real.Gamma a' ≠ 0 := (Real.Gamma_pos_of_pos ha').ne'
  have hb'pow : b' ^ a' ≠ 0 := (Real.rpow_pos_of_pos hb' a').ne'
  have hsqrtA : Real.sqrt A.det ≠ 0 := (Real.sqrt_pos.mpr hdetA).ne'
  rw [normalRegUnnormPosteriorTau_def, inverseGammaPDFReal_of_pos ha hb hτ, hprior_beta, hlik,
    normalRegNormConst_def, inverseGammaPDFReal_of_pos ha' hb' hτ, hpost_beta]
  calc (b ^ a / Real.Gamma a * τ ^ (-a - 1) * Real.exp (-b / τ)) *
        ((2 * Real.pi) ^ (-(p : ℝ) / 2) * τ ^ (-(p : ℝ) / 2) *
          Real.exp (-(β.ofLp ⬝ᵥ β.ofLp) / (2 * τ))) *
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) * τ ^ (-(n : ℝ) / 2) *
          Real.exp (-((y - X *ᵥ β.ofLp) ⬝ᵥ (y - X *ᵥ β.ofLp)) / (2 * τ)))
      = (b ^ a / Real.Gamma a) * (2 * Real.pi) ^ (-(p : ℝ) / 2) *
          (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (τ ^ (-a - 1) * τ ^ (-(p : ℝ) / 2) * τ ^ (-(n : ℝ) / 2)) *
          (Real.exp (-b / τ) * Real.exp (-(β.ofLp ⬝ᵥ β.ofLp) / (2 * τ)) *
            Real.exp (-((y - X *ᵥ β.ofLp) ⬝ᵥ (y - X *ᵥ β.ofLp)) / (2 * τ))) := by ring
    _ = _ := by
        rw [hτ_pow, hexp]
        change _ = (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            (b ^ a * Real.Gamma a' / (Real.Gamma a * b' ^ a')) / Real.sqrt A.det *
            (b' ^ a' / Real.Gamma a' * τ ^ (-a' - 1) * Real.exp (-b' / τ) *
              ((2 * Real.pi) ^ (-(p : ℝ) / 2) * τ ^ (-(p : ℝ) / 2) * Real.sqrt A.det *
                Real.exp (-((β.ofLp - βhat.ofLp) ⬝ᵥ (A *ᵥ (β.ofLp - βhat.ofLp))) / (2 * τ))))
        field_simp [hΓa, hΓa', hb'pow, hsqrtA]

end PosteriorFactorization

/-! ### Normalized posterior density, probability measure, marginals, and posterior mean -/

section PosteriorMeasureTau

variable {n p : ℕ}

/-- Normalized joint posterior density on $(\beta, \tau)$ obtained by dividing
`ProbabilityTheory.normalRegUnnormPosteriorTau` by `ProbabilityTheory.normalRegNormConst`. -/
def normalRegPosteriorDensityTau (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (τ : ℝ) : ℝ :=
  normalRegUnnormPosteriorTau a b X y β τ / normalRegNormConst a b X y

/-- Unfolding equation for `ProbabilityTheory.normalRegPosteriorDensityTau`. -/
lemma normalRegPosteriorDensityTau_def (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (τ : ℝ) :
    normalRegPosteriorDensityTau a b X y β τ =
      normalRegUnnormPosteriorTau a b X y β τ / normalRegNormConst a b X y := by rfl

/-- Nonnegativity of `ProbabilityTheory.normalRegPosteriorDensityTau`. -/
theorem normalRegPosteriorDensityTau_nonneg (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (τ : ℝ) :
    0 ≤ normalRegPosteriorDensityTau a b X y β τ := by
  rw [normalRegPosteriorDensityTau_def]
  by_cases h : 0 < a ∧ 0 < b
  · exact div_nonneg (normalRegUnnormPosteriorTau_nonneg a b X y β τ)
      (normalRegNormConst_pos h.1 h.2 X y).le
  · have h0 : inverseGammaPDFReal a b τ = 0 := inverseGammaPDFReal_of_not_pos h τ
    rw [normalRegUnnormPosteriorTau_def, h0, zero_mul, zero_mul, zero_div]

/-- `ProbabilityTheory.normalRegPosteriorDensityTau` vanishes for nonpositive $\tau$. -/
@[simp]
theorem normalRegPosteriorDensityTau_of_nonpos (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) {τ : ℝ} (hτ : τ ≤ 0) :
    normalRegPosteriorDensityTau a b X y β τ = 0 := by
  rw [normalRegPosteriorDensityTau_def, normalRegUnnormPosteriorTau_of_nonpos a b X y β hτ,
    zero_div]

/-- Joint measurability of `ProbabilityTheory.normalRegPosteriorDensityTau` in $(\beta, \tau)$. -/
@[fun_prop]
theorem measurable_normalRegPosteriorDensityTau (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    Measurable fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
      normalRegPosteriorDensityTau a b X y q.1 q.2 := by
  simp_rw [normalRegPosteriorDensityTau_def]
  exact (measurable_normalRegUnnormPosteriorTau a b X y).div_const _

/-- **Closed-form normalized posterior density**: for `a > 0` and `b > 0`,
`normalRegPosteriorDensityTau a b X y β τ` equals the product of the posterior Inverse-Gamma density
for $\tau$ and the conditional multivariate Gaussian density for $\beta \mid \tau$. -/
theorem normalRegPosteriorDensityTau_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (τ : ℝ) :
    normalRegPosteriorDensityTau a b X y β τ =
      inverseGammaPDFReal (normalRegPostShape n a) (normalRegPostScale X y b) τ *
        multivariateGaussianPDFReal (normalRegBetaHat X y) (τ • (Xᵀ * X + 1)⁻¹) β := by
  rw [normalRegPosteriorDensityTau_def, normalRegUnnormPosteriorTau_eq_const_mul ha hb X y β τ,
    mul_div_cancel_left₀ _ (normalRegNormConst_pos ha hb X y).ne']

/-- Joint posterior probability measure on $(\beta, \tau) \in \mathbb{R}^p \times \mathbb{R}$,
defined as Lebesgue product measure weighted by `ProbabilityTheory.normalRegPosteriorDensityTau`.
-/
def normalRegPosteriorMeasureTau (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    Measure (EuclideanSpace ℝ (Fin p) × ℝ) :=
  volume.withDensity fun q ↦ ENNReal.ofReal (normalRegPosteriorDensityTau a b X y q.1 q.2)

/-- Unfolding equation for `ProbabilityTheory.normalRegPosteriorMeasureTau`. -/
lemma normalRegPosteriorMeasureTau_def (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    normalRegPosteriorMeasureTau a b X y =
      volume.withDensity fun q ↦ ENNReal.ofReal (normalRegPosteriorDensityTau a b X y q.1 q.2) := by
  rfl

/-- Conditional Markov kernel sending $\tau$ to the conjugate normal posterior law
$\mathcal{N}(\hat{\beta}, \tau (X^\top X + I_p)^{-1})$ of $\beta \mid \tau$. -/
def normalRegPosteriorBetaKernel (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    Kernel ℝ (EuclideanSpace ℝ (Fin p)) :=
  ⟨fun τ ↦ multivariateGaussian (normalRegBetaHat X y) (τ • (Xᵀ * X + 1)⁻¹),
    measurable_multivariateGaussian.comp (measurable_const.prodMk (by fun_prop))⟩

/-- Evaluation equation for `ProbabilityTheory.normalRegPosteriorBetaKernel`. -/
@[simp]
lemma normalRegPosteriorBetaKernel_apply (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (τ : ℝ) :
    normalRegPosteriorBetaKernel X y τ =
      multivariateGaussian (normalRegBetaHat X y) (τ • (Xᵀ * X + 1)⁻¹) := by rfl

/-- `ProbabilityTheory.normalRegPosteriorBetaKernel` is a Markov kernel. -/
instance instIsMarkovKernelNormalRegPosteriorBetaKernel (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) : IsMarkovKernel (normalRegPosteriorBetaKernel X y) :=
  ⟨fun τ ↦ by rw [normalRegPosteriorBetaKernel_apply]; infer_instance⟩

private lemma posDef_inv_add_one (X : Matrix (Fin n) (Fin p) ℝ) : (Xᵀ * X + 1)⁻¹.PosDef := by
  rw [← normalRegPrecision_def]; exact posDef_inv_normalRegPrecision X

/-- **Composition-product disintegration of `normalRegPosteriorMeasureTau`**: after swapping
coordinates $(\beta, \tau) \mapsto (\tau, \beta)$, the joint posterior measure equals the
composition-product of the Inverse-Gamma posterior marginal for $\tau$ with the conditional
Gaussian kernel `normalRegPosteriorBetaKernel X y`. -/
theorem map_swap_normalRegPosteriorMeasureTau {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    (normalRegPosteriorMeasureTau a b X y).map Prod.swap =
      inverseGammaMeasure (normalRegPostShape n a) (normalRegPostScale X y b) ⊗ₘ
        normalRegPosteriorBetaKernel X y := by
  set a' := normalRegPostShape n a
  set b' := normalRegPostScale X y b
  have ha' : 0 < a' := normalRegPostShape_pos n ha
  have hb' : 0 < b' := normalRegPostScale_pos X y hb
  have := isProbabilityMeasure_inverseGammaMeasure ha' hb'
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  rw [lintegral_map hF measurable_swap, normalRegPosteriorMeasureTau_def,
    show (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ F q.swap) = F ∘ Prod.swap from rfl,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_normalRegPosteriorDensityTau a b X y).ennreal_ofReal
      (hF.comp measurable_swap),
    Measure.volume_eq_prod, lintegral_prod_symm _ (by fun_prop),
    Measure.lintegral_compProd hF, inverseGammaMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_inverseGammaPDF a' b')
      (hF.lintegral_kernel_prod_right' (κ := normalRegPosteriorBetaKernel X y))]
  refine lintegral_congr fun τ ↦ ?_
  dsimp only [Pi.mul_apply, Function.comp_apply, Prod.swap_prod_mk]
  rcases le_or_gt τ 0 with hτ | hτ
  · simp [inverseGammaPDF_of_nonpos hτ, normalRegPosteriorDensityTau_of_nonpos a b X y _ hτ]
  · have hFτ : Measurable (fun β : EuclideanSpace ℝ (Fin p) ↦ F (τ, β)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [normalRegPosteriorBetaKernel_apply,
      multivariateGaussian_eq_withDensity ((posDef_inv_add_one X).smul hτ),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF _ _) hFτ,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun β ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [← mul_assoc, normalRegPosteriorDensityTau_eq ha hb X y β τ,
      ENNReal.ofReal_mul (inverseGammaPDFReal_nonneg a' b' τ),
      inverseGammaPDF_eq_ofReal, multivariateGaussianPDF_def]

/-- Integrating out $\beta$ from `normalRegPosteriorDensityTau` recovers the posterior Inverse-Gamma
density in $\tau$. -/
theorem integral_normalRegPosteriorDensityTau_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (τ : ℝ) :
    ∫ β : EuclideanSpace ℝ (Fin p), normalRegPosteriorDensityTau a b X y β τ =
      inverseGammaPDFReal (normalRegPostShape n a) (normalRegPostScale X y b) τ := by
  simp_rw [normalRegPosteriorDensityTau_eq ha hb X y _ τ, integral_const_mul]
  rcases le_or_gt τ 0 with hτ | hτ
  · rw [inverseGammaPDFReal_of_nonpos hτ, zero_mul]
  have hlint :
      ∫⁻ β, multivariateGaussianPDF (normalRegBetaHat X y) (τ • (Xᵀ * X + 1)⁻¹) β = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← multivariateGaussian_eq_withDensity ((posDef_inv_add_one X).smul hτ), measure_univ]
  have hint :
      ∫ β, multivariateGaussianPDFReal (normalRegBetaHat X y) (τ • (Xᵀ * X + 1)⁻¹) β = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall (multivariateGaussianPDFReal_nonneg _ _))
      (measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable]
    simp_rw [← multivariateGaussianPDF_def]
    rw [hlint, ENNReal.toReal_one]
  rw [hint, mul_one]

/-- Iterated integral of `normalRegPosteriorDensityTau` equals `1` (first integrating out $\beta$,
then $\tau$). -/
theorem integral_tau_integral_beta_normalRegPosteriorDensityTau {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    ∫ τ : ℝ, ∫ β : EuclideanSpace ℝ (Fin p), normalRegPosteriorDensityTau a b X y β τ = 1 := by
  simp_rw [integral_normalRegPosteriorDensityTau_beta ha hb X y]
  exact integral_inverseGammaPDFReal_eq_one (normalRegPostShape_pos n ha)
    (normalRegPostScale_pos X y hb)

/-- **Properness of the conjugate normal posterior**: `normalRegPosteriorMeasureTau a b X y` is a
probability measure for every `a > 0` and `b > 0`. -/
theorem isProbabilityMeasure_normalRegPosteriorMeasureTau {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    IsProbabilityMeasure (normalRegPosteriorMeasureTau a b X y) := by
  have := isProbabilityMeasure_inverseGammaMeasure (normalRegPostShape_pos n ha)
    (normalRegPostScale_pos X y hb)
  constructor
  have hswap_univ :
      (normalRegPosteriorMeasureTau a b X y) Set.univ =
        ((normalRegPosteriorMeasureTau a b X y).map Prod.swap) Set.univ := by
    rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ]
  rw [hswap_univ, map_swap_normalRegPosteriorMeasureTau ha hb X y, measure_univ]

/-- The normalized joint posterior density integrates to `1` over $(\beta, \tau)$. -/
theorem integral_normalRegPosteriorDensityTau_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, normalRegPosteriorDensityTau a b X y q.1 q.2 = 1 := by
  have hprob := isProbabilityMeasure_normalRegPosteriorMeasureTau ha hb X y
  have hnn : 0 ≤ᵐ[volume]
      fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ normalRegPosteriorDensityTau a b X y q.1 q.2 :=
    ae_of_all _ fun q ↦ normalRegPosteriorDensityTau_nonneg a b X y q.1 q.2
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (measurable_normalRegPosteriorDensityTau a b X y).aestronglyMeasurable]
  have huniv : (normalRegPosteriorMeasureTau a b X y) Set.univ = 1 := measure_univ
  rw [normalRegPosteriorMeasureTau_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  change (∫⁻ q : EuclideanSpace ℝ (Fin p) × ℝ,
    ENNReal.ofReal (normalRegPosteriorDensityTau a b X y q.1 q.2)).toReal = 1
  rw [huniv, ENNReal.toReal_one]

/-- The normalizing constant `normalRegNormConst a b X y` equals the total integral of the
unnormalized joint density `normalRegUnnormPosteriorTau a b X y`. -/
theorem integral_normalRegUnnormPosteriorTau_eq_normConst {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, normalRegUnnormPosteriorTau a b X y q.1 q.2 =
      normalRegNormConst a b X y := by
  have h1 := integral_normalRegPosteriorDensityTau_eq_one ha hb X y
  simp_rw [normalRegPosteriorDensityTau_def, div_eq_inv_mul, integral_const_mul] at h1
  have hc := (normalRegNormConst_pos ha hb X y).ne'
  calc ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, normalRegUnnormPosteriorTau a b X y q.1 q.2
      = normalRegNormConst a b X y *
          ((normalRegNormConst a b X y)⁻¹ *
            ∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
              normalRegUnnormPosteriorTau a b X y q.1 q.2) := by field_simp [hc]
    _ = normalRegNormConst a b X y := by rw [h1, mul_one]

/-- **Posterior marginal law of $\tau = \sigma^2$**: the second marginal of
`normalRegPosteriorMeasureTau a b X y` is `inverseGammaMeasure (normalRegPostShape n a)
(normalRegPostScale X y b)`. -/
theorem map_snd_normalRegPosteriorMeasureTau {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    (normalRegPosteriorMeasureTau a b X y).map Prod.snd =
      inverseGammaMeasure (normalRegPostShape n a) (normalRegPostScale X y b) := by
  have := isProbabilityMeasure_inverseGammaMeasure (normalRegPostShape_pos n ha)
    (normalRegPostScale_pos X y hb)
  have hswap : (Prod.snd : EuclideanSpace ℝ (Fin p) × ℝ → ℝ) = Prod.fst ∘ Prod.swap := rfl
  rw [hswap, ← Measure.map_map measurable_fst measurable_swap,
    map_swap_normalRegPosteriorMeasureTau ha hb X y]
  change (inverseGammaMeasure (normalRegPostShape n a) (normalRegPostScale X y b) ⊗ₘ
    normalRegPosteriorBetaKernel X y).fst = _
  rw [Measure.fst_compProd]

/-- Posterior moments of $\tau = \sigma^2$ exist iff `q < normalRegPostShape n a`. -/
theorem integrable_rpow_snd_normalRegPosteriorMeasureTau_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (q : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin p) × ℝ ↦ z.2 ^ q)
        (normalRegPosteriorMeasureTau a b X y) ↔ q < normalRegPostShape n a := by
  rw [← integrable_rpow_inverseGammaMeasure_iff (normalRegPostShape_pos n ha)
      (normalRegPostScale_pos X y hb) q,
    ← map_snd_normalRegPosteriorMeasureTau ha hb X y,
    integrable_map_measure (by fun_prop) measurable_snd.aemeasurable]
  rfl

/-- Closed-form posterior $q$-th moment of $\tau = \sigma^2$ for `q < normalRegPostShape n a`. -/
theorem integral_rpow_snd_normalRegPosteriorMeasureTau {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {q : ℝ} (hq : q < normalRegPostShape n a) :
    ∫ z : EuclideanSpace ℝ (Fin p) × ℝ, z.2 ^ q ∂normalRegPosteriorMeasureTau a b X y =
      (normalRegPostScale X y b) ^ q * Real.Gamma (normalRegPostShape n a - q) /
        Real.Gamma (normalRegPostShape n a) := by
  rw [← integral_rpow_inverseGammaMeasure (normalRegPostShape_pos n ha)
      (normalRegPostScale_pos X y hb) hq,
    ← map_snd_normalRegPosteriorMeasureTau ha hb X y,
    integral_map measurable_snd.aemeasurable (by fun_prop)]

/-- **Posterior marginal law of $\beta$**: the first marginal of `normalRegPosteriorMeasureTau`
is the multivariate Student-$t$ distribution with location $\hat{\beta}$, scale
$(b_{\mathrm{post}} / a_{\mathrm{post}})(X^\top X + I_p)^{-1}$, and $2a + n$ degrees of freedom.
-/
theorem map_fst_normalRegPosteriorMeasureTau {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    (normalRegPosteriorMeasureTau a b X y).map Prod.fst =
      multivariateTMeasure (normalRegBetaHat X y)
        ((normalRegPostScale X y b / normalRegPostShape n a) • (Xᵀ * X + 1)⁻¹)
        (2 * normalRegPostShape n a) := by
  have ha' := normalRegPostShape_pos n ha
  have hb' := normalRegPostScale_pos X y hb
  have := isProbabilityMeasure_inverseGammaMeasure ha' hb'
  have hswap : (Prod.fst : EuclideanSpace ℝ (Fin p) × ℝ → EuclideanSpace ℝ (Fin p)) =
      Prod.snd ∘ Prod.swap := rfl
  rw [hswap, ← Measure.map_map measurable_snd measurable_swap,
    map_swap_normalRegPosteriorMeasureTau ha hb X y]
  change (inverseGammaMeasure (normalRegPostShape n a) (normalRegPostScale X y b) ⊗ₘ
    normalRegPosteriorBetaKernel X y).snd = _
  rw [Measure.snd_compProd, Measure.comp_eq_comp_const_apply]
  exact bind_inverseGammaMeasure_multivariateGaussian (normalRegBetaHat X y)
    (posDef_inv_add_one X).posSemidef ha' hb'

/-- **Conditional disintegration predicate for $\beta \mid \tau$**:
`normalRegPosteriorBetaKernel X y` disintegrates the swapped joint posterior measure
`(normalRegPosteriorMeasureTau a b X y).map Prod.swap`. -/
theorem isCondKernel_map_swap_normalRegPosteriorMeasureTau {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    ((normalRegPosteriorMeasureTau a b X y).map Prod.swap).IsCondKernel
      (normalRegPosteriorBetaKernel X y) := by
  have := isProbabilityMeasure_inverseGammaMeasure (normalRegPostShape_pos n ha)
    (normalRegPostScale_pos X y hb)
  refine ⟨?_⟩
  rw [map_swap_normalRegPosteriorMeasureTau ha hb X y, Measure.fst_compProd]

/-- **Conditional law of $\beta \mid \tau$**: under any finite-measure instance on the swapped
posterior measure, its `Measure.condKernel` is almost everywhere equal to
`normalRegPosteriorBetaKernel X y`. -/
theorem condKernel_map_swap_normalRegPosteriorMeasureTau {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    [IsFiniteMeasure ((normalRegPosteriorMeasureTau a b X y).map Prod.swap)] :
    ((normalRegPosteriorMeasureTau a b X y).map Prod.swap).condKernel =ᵐ[
        inverseGammaMeasure (normalRegPostShape n a) (normalRegPostScale X y b)]
      normalRegPosteriorBetaKernel X y := by
  have := isProbabilityMeasure_inverseGammaMeasure (normalRegPostShape_pos n ha)
    (normalRegPostScale_pos X y hb)
  have hdis := (isCondKernel_map_swap_normalRegPosteriorMeasureTau ha hb X y).disintegrate
  have hfst : ((normalRegPosteriorMeasureTau a b X y).map Prod.swap).fst =
      inverseGammaMeasure (normalRegPostShape n a) (normalRegPostScale X y b) := by
    rw [map_swap_normalRegPosteriorMeasureTau ha hb X y, Measure.fst_compProd]
  rw [← hfst]
  exact Filter.EventuallyEq.symm
    (eq_condKernel_of_measure_eq_compProd (normalRegPosteriorBetaKernel X y) hdis.symm)

/-- **Conditional density of $\beta \mid \tau$ (measure-theoretic Radon--Nikodym form, for
$\tau > 0$)**: the conditional kernel `normalRegPosteriorBetaKernel X y τ` has density
`multivariateGaussianPDF (normalRegBetaHat X y) (τ • (Xᵀ * X + 1)⁻¹)` with respect to Lebesgue
measure. -/
theorem normalRegPosteriorBetaKernel_eq_withDensity (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    normalRegPosteriorBetaKernel X y τ =
      volume.withDensity
        (multivariateGaussianPDF (normalRegBetaHat X y) (τ • (Xᵀ * X + 1)⁻¹)) := by
  rw [normalRegPosteriorBetaKernel_apply,
    multivariateGaussian_eq_withDensity ((posDef_inv_add_one X).smul hτ)]

/-- **Conditional density of $\beta \mid \tau$ (pointwise ratio form)**: for $\tau > 0$, dividing
the joint posterior density by the marginal $\tau$ density gives
`multivariateGaussianPDFReal (normalRegBetaHat X y) (τ • (Xᵀ * X + 1)⁻¹) β`. -/
theorem normalRegPosteriorDensityTau_div_marginal_tau {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    {τ : ℝ} (hτ : 0 < τ) :
    normalRegPosteriorDensityTau a b X y β τ /
        inverseGammaPDFReal (normalRegPostShape n a) (normalRegPostScale X y b) τ =
      multivariateGaussianPDFReal (normalRegBetaHat X y) (τ • (Xᵀ * X + 1)⁻¹) β := by
  have ha' := normalRegPostShape_pos n ha
  have hb' := normalRegPostScale_pos X y hb
  have hig_pos :
      0 < inverseGammaPDFReal (normalRegPostShape n a) (normalRegPostScale X y b) τ := by
    rw [inverseGammaPDFReal_of_pos ha' hb' hτ]
    have hgam : 0 < Real.Gamma (normalRegPostShape n a) := Real.Gamma_pos_of_pos ha'
    positivity
  rw [normalRegPosteriorDensityTau_eq ha hb X y β τ, mul_div_cancel_left₀ _ hig_pos.ne']

/-- Conditional expectation of $\beta$ given $\tau$ is $\hat{\beta}$. -/
theorem integral_normalRegPosteriorBetaKernel (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (τ : ℝ) :
    ∫ β : EuclideanSpace ℝ (Fin p), β ∂normalRegPosteriorBetaKernel X y τ =
      normalRegBetaHat X y := by
  rw [normalRegPosteriorBetaKernel_apply]
  exact integral_of_hasLaw_multivariateGaussian (HasLaw.id (μ := _))

/-- **Integrability of the posterior regression vector $\beta$**: when $1 < 2a + n$, `Prod.fst` is
integrable under `normalRegPosteriorMeasureTau a b X y`. -/
theorem integrable_fst_normalRegPosteriorMeasureTau {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hshape : 1 < 2 * a + (n : ℝ)) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    Integrable Prod.fst (normalRegPosteriorMeasureTau a b X y) := by
  have ha' := normalRegPostShape_pos n ha
  have hb' := normalRegPostScale_pos X y hb
  have hν : 1 < 2 * normalRegPostShape n a := by rw [normalRegPostShape_def]; linarith
  have hint_t : Integrable id (multivariateTMeasure (normalRegBetaHat X y)
      ((normalRegPostScale X y b / normalRegPostShape n a) • (Xᵀ * X + 1)⁻¹)
      (2 * normalRegPostShape n a)) :=
    (integrable_id_multivariateTMeasure_iff (lt_trans zero_lt_one hν)
      ((posDef_inv_add_one X).posSemidef.smul (div_pos hb' ha').le)).2 (Or.inr hν)
  rw [← map_fst_normalRegPosteriorMeasureTau ha hb X y] at hint_t
  exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp hint_t

/-- **Posterior expectation of $\beta$**: when $1 < 2a + n$, the posterior mean of $\beta$ under
`normalRegPosteriorMeasureTau a b X y` equals $\hat{\beta}$. -/
theorem integral_fst_normalRegPosteriorMeasureTau {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hshape : 1 < 2 * a + (n : ℝ)) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, q.1 ∂normalRegPosteriorMeasureTau a b X y =
      normalRegBetaHat X y := by
  have := isProbabilityMeasure_inverseGammaMeasure (normalRegPostShape_pos n ha)
    (normalRegPostScale_pos X y hb)
  have hint : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin p) ↦ z.2)
      (inverseGammaMeasure (normalRegPostShape n a) (normalRegPostScale X y b) ⊗ₘ
        normalRegPosteriorBetaKernel X y) := by
    rw [← map_swap_normalRegPosteriorMeasureTau ha hb X y]
    exact (integrable_map_measure (by fun_prop) measurable_swap.aemeasurable).mpr
      (integrable_fst_normalRegPosteriorMeasureTau ha hb hshape X y)
  calc ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, q.1 ∂normalRegPosteriorMeasureTau a b X y
      = ∫ z : ℝ × EuclideanSpace ℝ (Fin p), z.2
          ∂((normalRegPosteriorMeasureTau a b X y).map Prod.swap) := by
        rw [integral_map measurable_swap.aemeasurable (by fun_prop)]; rfl
    _ = ∫ τ, ∫ β, β ∂normalRegPosteriorBetaKernel X y τ
          ∂inverseGammaMeasure (normalRegPostShape n a) (normalRegPostScale X y b) := by
        rw [map_swap_normalRegPosteriorMeasureTau ha hb X y, Measure.integral_compProd hint]
    _ = normalRegBetaHat X y := by
        simp only [integral_normalRegPosteriorBetaKernel, integral_const, probReal_univ, one_smul]

/-- **Integrability of $\beta$ for nonempty sample size (`0 < n`)**: whenever $0 < n$ and
$a, b > 0$, $1 < 2a + n$ holds automatically so `Prod.fst` is posterior integrable. -/
theorem integrable_fst_normalRegPosteriorMeasureTau_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    Integrable Prod.fst (normalRegPosteriorMeasureTau a b X y) :=
  integrable_fst_normalRegPosteriorMeasureTau ha hb (by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith) X y

/-- **Posterior expectation of $\beta$ for nonempty sample size (`0 < n`)**: whenever $0 < n$ and
$a, b > 0$, the posterior expectation of $\beta$ equals $\hat{\beta}$. -/
theorem integral_fst_normalRegPosteriorMeasureTau_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, q.1 ∂normalRegPosteriorMeasureTau a b X y =
      normalRegBetaHat X y :=
  integral_fst_normalRegPosteriorMeasureTau ha hb (by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith) X y

end PosteriorMeasureTau

/-! ### Bridge to the $(\beta, \sigma)$ parameterization (`τ = σ^2`) -/

section SigmaBridge

variable {n p : ℕ}

/-- Unnormalized joint posterior density in the $(\beta, \sigma)$ parameterization ($\sigma > 0$,
$\tau = \sigma^2$) with Jacobian $2\sigma$ from the inverse-gamma prior on $\sigma^2$, vanishing
for $\sigma \le 0$. -/
def normalRegUnnormPosteriorSigma (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (σ : ℝ) : ℝ :=
  (if 0 < σ then 2 * σ else 0) *
    inverseGammaPDFReal a b (σ ^ 2) *
    multivariateGaussianPDFReal 0 (σ ^ 2 • 1) β *
    ∏ i : Fin n, σ⁻¹ * gaussianPDFReal 0 1 ((y i - (X *ᵥ β.ofLp) i) / σ)

/-- Unfolding equation for `ProbabilityTheory.normalRegUnnormPosteriorSigma`. -/
lemma normalRegUnnormPosteriorSigma_def (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (σ : ℝ) :
    normalRegUnnormPosteriorSigma a b X y β σ =
      (if 0 < σ then 2 * σ else 0) *
        inverseGammaPDFReal a b (σ ^ 2) *
        multivariateGaussianPDFReal 0 (σ ^ 2 • 1) β *
        ∏ i : Fin n, σ⁻¹ * gaussianPDFReal 0 1 ((y i - (X *ᵥ β.ofLp) i) / σ) := by rfl

/-- For $\sigma > 0$, `normalRegUnnormPosteriorSigma` equals `2 * σ` times
`normalRegUnnormPosteriorTau` evaluated at $\tau = \sigma^2$. -/
theorem normalRegUnnormPosteriorSigma_of_pos (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) {σ : ℝ} (hσ : 0 < σ) :
    normalRegUnnormPosteriorSigma a b X y β σ =
      (2 * σ) * normalRegUnnormPosteriorTau a b X y β (σ ^ 2) := by
  rw [normalRegUnnormPosteriorSigma_def, normalRegUnnormPosteriorTau_def, ite_eq_left hσ,
    Real.sqrt_sq hσ.le]
  ring

/-- For $\sigma \le 0$, `normalRegUnnormPosteriorSigma` vanishes. -/
@[simp]
theorem normalRegUnnormPosteriorSigma_of_nonpos (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) {σ : ℝ} (hσ : σ ≤ 0) :
    normalRegUnnormPosteriorSigma a b X y β σ = 0 := by
  rw [normalRegUnnormPosteriorSigma_def, ite_eq_right (not_lt.mpr hσ), zero_mul, zero_mul,
    zero_mul]

/-- Normalized joint posterior density in the $(\beta, \sigma)$ parameterization. -/
def normalRegPosteriorDensitySigma (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (σ : ℝ) : ℝ :=
  normalRegUnnormPosteriorSigma a b X y β σ / normalRegNormConst a b X y

/-- Unfolding equation for `ProbabilityTheory.normalRegPosteriorDensitySigma`. -/
lemma normalRegPosteriorDensitySigma_def (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (σ : ℝ) :
    normalRegPosteriorDensitySigma a b X y β σ =
      normalRegUnnormPosteriorSigma a b X y β σ / normalRegNormConst a b X y := by rfl

/-- For $\sigma > 0$, `normalRegPosteriorDensitySigma` equals `2 * σ` times
`normalRegPosteriorDensityTau` evaluated at $\tau = \sigma^2$. -/
theorem normalRegPosteriorDensitySigma_of_pos (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) {σ : ℝ} (hσ : 0 < σ) :
    normalRegPosteriorDensitySigma a b X y β σ =
      (2 * σ) * normalRegPosteriorDensityTau a b X y β (σ ^ 2) := by
  rw [normalRegPosteriorDensitySigma_def, normalRegUnnormPosteriorSigma_of_pos a b X y β hσ,
    normalRegPosteriorDensityTau_def]
  ring

/-- For $\sigma \le 0$, `normalRegPosteriorDensitySigma` vanishes. -/
@[simp]
theorem normalRegPosteriorDensitySigma_of_nonpos (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) {σ : ℝ} (hσ : σ ≤ 0) :
    normalRegPosteriorDensitySigma a b X y β σ = 0 := by
  rw [normalRegPosteriorDensitySigma_def, normalRegUnnormPosteriorSigma_of_nonpos a b X y β hσ,
    zero_div]

/-- **Closed-form $(\beta, \sigma)$ posterior density**: for `a > 0`, `b > 0`, and `σ > 0`,
`normalRegPosteriorDensitySigma` factors into the transformed Inverse-Gamma density of
$\sigma = \sqrt{\tau}$ and the conditional normal density of $\beta \mid \sigma$. -/
theorem normalRegPosteriorDensitySigma_eq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    {σ : ℝ} (hσ : 0 < σ) :
    normalRegPosteriorDensitySigma a b X y β σ =
      (2 * σ * inverseGammaPDFReal (normalRegPostShape n a) (normalRegPostScale X y b) (σ ^ 2)) *
        multivariateGaussianPDFReal (normalRegBetaHat X y) (σ ^ 2 • (Xᵀ * X + 1)⁻¹) β := by
  rw [normalRegPosteriorDensitySigma_of_pos a b X y β hσ,
    normalRegPosteriorDensityTau_eq ha hb X y β (σ ^ 2)]
  ring

/-- Joint measurability of `ProbabilityTheory.normalRegPosteriorDensitySigma` in $(\beta, \sigma)$.
-/
@[fun_prop]
theorem measurable_normalRegPosteriorDensitySigma (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    Measurable fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
      normalRegPosteriorDensitySigma a b X y q.1 q.2 := by
  have heq :
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        normalRegPosteriorDensitySigma a b X y q.1 q.2) =
      fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        (if 0 < q.2 then 2 * q.2 else 0) *
          normalRegPosteriorDensityTau a b X y q.1 (q.2 ^ 2) := by
    funext q
    rcases le_or_gt q.2 0 with hq | hq
    · rw [normalRegPosteriorDensitySigma_of_nonpos a b X y q.1 hq, ite_eq_right (not_lt.mpr hq),
        zero_mul]
    · rw [normalRegPosteriorDensitySigma_of_pos a b X y q.1 hq, ite_eq_left hq]
  rw [heq]
  exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (measurable_const.mul measurable_snd) measurable_const).mul
    ((measurable_normalRegPosteriorDensityTau a b X y).comp
      (measurable_fst.prodMk (measurable_snd.pow_const 2)))

/-- Joint posterior measure in the $(\beta, \sigma)$ parameterization on
`EuclideanSpace ℝ (Fin p) × ℝ`. -/
def normalRegPosteriorMeasureSigma (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    Measure (EuclideanSpace ℝ (Fin p) × ℝ) :=
  volume.withDensity fun q ↦ ENNReal.ofReal (normalRegPosteriorDensitySigma a b X y q.1 q.2)

/-- Unfolding equation for `ProbabilityTheory.normalRegPosteriorMeasureSigma`. -/
lemma normalRegPosteriorMeasureSigma_def (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    normalRegPosteriorMeasureSigma a b X y =
      volume.withDensity fun q ↦ ENNReal.ofReal (normalRegPosteriorDensitySigma a b X y q.1 q.2) :=
  by rfl

/-- Under `normalRegPosteriorMeasureSigma`, $\sigma > 0$ holds almost everywhere. -/
theorem ae_pos_snd_normalRegPosteriorMeasureSigma (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    ∀ᵐ q ∂normalRegPosteriorMeasureSigma a b X y, 0 < q.2 := by
  rw [normalRegPosteriorMeasureSigma_def, ae_withDensity_iff
    (measurable_normalRegPosteriorDensitySigma a b X y).ennreal_ofReal]
  refine ae_of_all _ fun q hq ↦ ?_
  by_contra hle
  rw [not_lt] at hle
  exact hq (by simp [normalRegPosteriorDensitySigma_of_nonpos a b X y q.1 hle])

private lemma measurable_prod_sq (p : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ (q.1, q.2 ^ 2)) :=
  measurable_fst.prodMk (measurable_snd.pow_const 2)

/-- **Parameterization bridge from $(\beta, \sigma)$ to $(\beta, \tau)$**: pushing
`normalRegPosteriorMeasureSigma` forward by $(\beta, \sigma) \mapsto (\beta, \sigma^2)$ gives
`normalRegPosteriorMeasureTau`. -/
theorem map_sq_normalRegPosteriorMeasureSigma (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    (normalRegPosteriorMeasureSigma a b X y).map (fun q ↦ (q.1, q.2 ^ 2)) =
      normalRegPosteriorMeasureTau a b X y := by
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  rw [lintegral_map hF (measurable_prod_sq p), normalRegPosteriorMeasureSigma_def,
    show (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ F (q.1, q.2 ^ 2)) =
      F ∘ fun q ↦ (q.1, q.2 ^ 2) from rfl,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_normalRegPosteriorDensitySigma a b X y).ennreal_ofReal
      (hF.comp (measurable_prod_sq p)),
    normalRegPosteriorMeasureTau_def,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_normalRegPosteriorDensityTau a b X y).ennreal_ofReal hF,
    Measure.volume_eq_prod, lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun β ↦ ?_
  dsimp only [Pi.mul_apply, Function.comp_apply]
  let g : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal (normalRegPosteriorDensityTau a b X y β τ)
  let hJac : ℝ → ℝ≥0∞ := fun σ ↦ ENNReal.ofReal (2 * σ) * g (σ ^ 2)
  have hσ_eq :
      (fun σ : ℝ ↦ ENNReal.ofReal (normalRegPosteriorDensitySigma a b X y β σ) * F (β, σ ^ 2)) =
        (Ioi (0 : ℝ)).indicator (fun σ ↦ hJac σ * F (β, σ ^ 2)) := by
    funext σ
    rcases le_or_gt σ 0 with hσ | hσ
    · simp [normalRegPosteriorDensitySigma_of_nonpos a b X y β hσ, Set.mem_Ioi, not_lt.mpr hσ]
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hσ),
        normalRegPosteriorDensitySigma_of_pos a b X y β hσ, ENNReal.ofReal_mul (by positivity)]
  have hτ_eq :
      (fun τ : ℝ ↦ g τ * F (β, τ)) = (Ioi (0 : ℝ)).indicator (fun τ ↦ g τ * F (β, τ)) := by
    funext τ
    rcases le_or_gt τ 0 with hτ | hτ
    · simp [g, normalRegPosteriorDensityTau_of_nonpos a b X y β hτ, Set.mem_Ioi, not_lt.mpr hτ]
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hτ)]
  have hg_meas : Measurable g :=
    ((measurable_normalRegPosteriorDensityTau a b X y).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hJac_meas : Measurable hJac :=
    (measurable_const.mul measurable_id).ennreal_ofReal.mul
      (hg_meas.comp (measurable_id.pow_const 2))
  have hFβ_meas : Measurable (fun τ : ℝ ↦ F (β, τ)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hFβ_sq_meas : Measurable (fun σ : ℝ ↦ F (β, σ ^ 2)) :=
    hFβ_meas.comp (measurable_id.pow_const 2)
  have hlhs :
      ∫⁻ σ in Ioi (0 : ℝ), hJac σ * F (β, σ ^ 2) =
        ∫⁻ τ, F (β, τ) ∂((volume.restrict (Ioi 0)).withDensity hJac).map (fun σ ↦ σ ^ 2) := by
    rw [lintegral_map hFβ_meas (by fun_prop : Measurable fun σ : ℝ ↦ σ ^ 2),
      lintegral_withDensity_eq_lintegral_mul _ hJac_meas hFβ_sq_meas]
    simp only [Pi.mul_apply]
  have hrhs : ∫⁻ τ in Ioi (0 : ℝ), g τ * F (β, τ) = ∫⁻ τ, g τ * F (β, τ) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hτ_eq]
  rw [hσ_eq, lintegral_indicator measurableSet_Ioi, hlhs,
    TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi g,
    lintegral_withDensity_eq_lintegral_mul _ hg_meas hFβ_meas]
  simpa only [Pi.mul_apply] using hrhs

/-- **Inverse parameterization bridge from $(\beta, \tau)$ to $(\beta, \sigma)$**: pushing
`normalRegPosteriorMeasureTau` forward by $(\beta, \tau) \mapsto (\beta, \sqrt{\tau})$ gives
`normalRegPosteriorMeasureSigma`. -/
theorem map_sqrt_normalRegPosteriorMeasureTau (a b : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    (normalRegPosteriorMeasureTau a b X y).map (fun q ↦ (q.1, Real.sqrt q.2)) =
      normalRegPosteriorMeasureSigma a b X y := by
  have hsqrt_meas : Measurable (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ (q.1, Real.sqrt q.2)) :=
    measurable_fst.prodMk (by fun_prop)
  rw [← map_sq_normalRegPosteriorMeasureSigma a b X y,
    Measure.map_map hsqrt_meas (measurable_prod_sq p)]
  have hid :
      ((fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ (q.1, Real.sqrt q.2)) ∘
        fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ (q.1, q.2 ^ 2)) =ᵐ[
          normalRegPosteriorMeasureSigma a b X y] id := by
    filter_upwards [ae_pos_snd_normalRegPosteriorMeasureSigma a b X y] with q hq
    simp [Function.comp_apply, Real.sqrt_sq hq.le]
  rw [Measure.map_congr hid, Measure.map_id]

/-- `normalRegPosteriorMeasureSigma a b X y` is a probability measure for `a > 0` and `b > 0`. -/
theorem isProbabilityMeasure_normalRegPosteriorMeasureSigma {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    IsProbabilityMeasure (normalRegPosteriorMeasureSigma a b X y) := by
  have := isProbabilityMeasure_normalRegPosteriorMeasureTau ha hb X y
  constructor
  have hmap_univ :
      (normalRegPosteriorMeasureSigma a b X y) Set.univ =
        ((normalRegPosteriorMeasureSigma a b X y).map (fun q ↦ (q.1, q.2 ^ 2))) Set.univ := by
    rw [Measure.map_apply (measurable_prod_sq p) MeasurableSet.univ, Set.preimage_univ]
  rw [hmap_univ, map_sq_normalRegPosteriorMeasureSigma a b X y, measure_univ]

/-- Under `normalRegPosteriorMeasureSigma`, $\sigma^2$ has the posterior Inverse-Gamma law. -/
theorem map_sq_snd_normalRegPosteriorMeasureSigma {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    (normalRegPosteriorMeasureSigma a b X y).map (fun q ↦ q.2 ^ 2) =
      inverseGammaMeasure (normalRegPostShape n a) (normalRegPostScale X y b) := by
  rw [show (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ q.2 ^ 2) =
      Prod.snd ∘ fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ (q.1, q.2 ^ 2) from rfl,
    ← Measure.map_map measurable_snd (measurable_prod_sq p),
    map_sq_normalRegPosteriorMeasureSigma a b X y, map_snd_normalRegPosteriorMeasureTau ha hb X y]

/-- Under `normalRegPosteriorMeasureSigma`, `Prod.fst` is integrable and has expectation
$\hat{\beta}$ whenever `1 < 2 * a + n`. -/
theorem integral_fst_normalRegPosteriorMeasureSigma {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hshape : 1 < 2 * a + (n : ℝ)) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    Integrable Prod.fst (normalRegPosteriorMeasureSigma a b X y) ∧
      ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, q.1 ∂normalRegPosteriorMeasureSigma a b X y =
        normalRegBetaHat X y := by
  have hint_tau := integrable_fst_normalRegPosteriorMeasureTau ha hb hshape X y
  rw [← map_sq_normalRegPosteriorMeasureSigma a b X y] at hint_tau
  refine ⟨(integrable_map_measure (by fun_prop) (measurable_prod_sq p).aemeasurable).mp hint_tau,
    ?_⟩
  rw [← integral_fst_normalRegPosteriorMeasureTau ha hb hshape X y,
    ← map_sq_normalRegPosteriorMeasureSigma a b X y,
    integral_map (measurable_prod_sq p).aemeasurable (by fun_prop)]

/-- Under `normalRegPosteriorMeasureSigma`, whenever `0 < n` and `a, b > 0`, `Prod.fst` is
integrable and has expectation $\hat{\beta}$. -/
theorem integral_fst_normalRegPosteriorMeasureSigma_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    Integrable Prod.fst (normalRegPosteriorMeasureSigma a b X y) ∧
      ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, q.1 ∂normalRegPosteriorMeasureSigma a b X y =
        normalRegBetaHat X y :=
  integral_fst_normalRegPosteriorMeasureSigma ha hb
    (by have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith) X y

end SigmaBridge

/-! ### Direct bridge from Section 3 `linReg*` definitions to Proposition 5 -/

section LinRegSection3Bridge

variable {n p : ℕ}

/-- For $\sigma > 0$, the coordinate-product isotropic normal prior density
`ProbabilityTheory.condIsoNormalPDFReal` coincides with the multivariate Gaussian density
`multivariateGaussianPDFReal 0 (σ ^ 2 • 1)` on `EuclideanSpace ℝ (Fin p)`. -/
theorem condIsoNormalPDFReal_eq_multivariateGaussianPDFReal {σ : ℝ} (hσ : 0 < σ)
    (β : Fin p → ℝ) :
    condIsoNormalPDFReal σ β =
      multivariateGaussianPDFReal 0 (σ ^ 2 • 1) (WithLp.toLp 2 β) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hterm : ∀ j : Fin p,
      gaussianPDFReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) (β j) =
        σ⁻¹ * gaussianPDFReal 0 1 (β j / σ) := by
    intro j
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    change gaussianPDFReal 0 v (β j) = σ⁻¹ * gaussianPDFReal 0 1 (β j / σ)
    rw [gaussianPDFReal_def 0 v, gaussianPDFReal_def 0 1]
    dsimp only
    have hv : (v : ℝ) = σ ^ 2 := rfl
    rw [hv, NNReal.coe_one, mul_one, sub_zero, sub_zero,
      show 2 * Real.pi * σ ^ 2 = (2 * Real.pi) * σ ^ 2 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hσ.le, mul_inv,
      div_pow, show -(β j ^ 2 / σ ^ 2) / (2 * 1) = -β j ^ 2 / (2 * σ ^ 2) by ring]
    ring
  rw [condIsoNormalPDFReal_def]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    prod_gaussianPDFReal_zero_one, Fintype.card_fin,
    multivariateGaussianPDFReal_smul_one 0 hσ2 (WithLp.toLp 2 β), Fintype.card_fin, sub_zero]
  have hnorm : ‖WithLp.toLp 2 β‖ ^ 2 = ∑ i : Fin p, β i ^ 2 :=
    EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 β)
  rw [hnorm]
  have hpow : (σ⁻¹) ^ p * (2 * Real.pi) ^ (-(p : ℝ) / 2) =
      (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) hσ2.le, mul_comm]
    congr 1
    rw [← Real.rpow_natCast σ⁻¹ p, Real.inv_rpow hσ.le, ← Real.rpow_neg hσ.le,
      ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
    congr 1; ring
  have hsum : (-∑ i : Fin p, (β i / σ) ^ 2) / 2 =
      -(∑ i : Fin p, β i ^ 2) / (2 * σ ^ 2) := by
    simp_rw [div_pow, ← Finset.sum_div]
    ring
  rw [← mul_assoc, hpow, hsum]

/-- Specializing `ProbabilityTheory.linRegUnnormIntegrand` to `normalInvGammaPriorPDF a b` and
standard normal errors `gaussianPDFReal 0 1` yields `normalRegUnnormPosteriorSigma` at
`(WithLp.toLp 2 β, σ)`. -/
theorem linRegUnnormIntegrand_normalInvGammaPrior_gaussian_eq (a b : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) (σ : ℝ) :
    linRegUnnormIntegrand (normalInvGammaPriorPDF a b) (gaussianPDFReal 0 1)
        (fun i j ↦ X i j) y (β, σ) =
      normalRegUnnormPosteriorSigma a b X y (WithLp.toLp 2 β) σ := by
  rcases le_or_gt σ 0 with hσ | hσ
  · rw [linRegUnnormIntegrand_of_nonpos _ _ _ _ hσ,
      normalRegUnnormPosteriorSigma_of_nonpos a b X y (WithLp.toLp 2 β) hσ]
  · rw [linRegUnnormIntegrand_of_pos _ _ _ _ hσ, normalInvGammaPriorPDF_def,
      sigmaInvGammaPDFReal_of_pos a b hσ,
      condIsoNormalPDFReal_eq_multivariateGaussianPDFReal hσ β,
      linRegLikelihood_def, normalRegUnnormPosteriorSigma_def, ite_eq_left hσ]
    rfl

private lemma measurePreserving_toLp_prod (p : ℕ) :
    MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin p → ℝ)).prodCongr (MeasurableEquiv.refl ℝ))
      volume volume := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (PiLp.volume_preserving_toLp (Fin p)).prod (MeasurePreserving.id volume)

/-- For `a > 0` and `b > 0`, the marginal normalizing constant `ProbabilityTheory.linRegMarginal`
under `normalInvGammaPriorPDF a b` and `gaussianPDFReal 0 1` equals `normalRegNormConst a b X y`. -/
theorem linRegMarginal_normalInvGammaPrior_gaussian_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    linRegMarginal (normalInvGammaPriorPDF a b) (gaussianPDFReal 0 1) (fun i j ↦ X i j) y =
      normalRegNormConst a b X y := by
  let e : ((Fin p → ℝ) × ℝ) ≃ᵐ (EuclideanSpace ℝ (Fin p) × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin p → ℝ)).prodCongr (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e volume volume := measurePreserving_toLp_prod p
  have hcomp := hmp.integral_comp e.measurableEmbedding
    (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ normalRegUnnormPosteriorSigma a b X y q.1 q.2)
  rw [linRegMarginal_def]
  have heq : (fun θ : (Fin p → ℝ) × ℝ ↦
      linRegUnnormIntegrand (normalInvGammaPriorPDF a b) (gaussianPDFReal 0 1)
        (fun i j ↦ X i j) y θ) =
      fun θ ↦ normalRegUnnormPosteriorSigma a b X y (e θ).1 (e θ).2 :=
    funext fun θ ↦ linRegUnnormIntegrand_normalInvGammaPrior_gaussian_eq a b X y θ.1 θ.2
  rw [heq, hcomp]
  have hprob := isProbabilityMeasure_normalRegPosteriorMeasureSigma ha hb X y
  have hnc := normalRegNormConst_pos ha hb X y
  have hnn : ∀ q : EuclideanSpace ℝ (Fin p) × ℝ,
      0 ≤ normalRegPosteriorDensitySigma a b X y q.1 q.2 := fun q ↦ by
    rcases le_or_gt q.2 0 with hq | hq
    · rw [normalRegPosteriorDensitySigma_of_nonpos a b X y q.1 hq]
    · rw [normalRegPosteriorDensitySigma_of_pos a b X y q.1 hq, normalRegPosteriorDensityTau_def]
      exact mul_nonneg (by positivity)
        (div_nonneg (normalRegUnnormPosteriorTau_nonneg a b X y q.1 (q.2 ^ 2)) hnc.le)
  have hlint : ∫⁻ q : EuclideanSpace ℝ (Fin p) × ℝ,
      ENNReal.ofReal (normalRegPosteriorDensitySigma a b X y q.1 q.2) = 1 := by
    have hu := @measure_univ _ _ (normalRegPosteriorMeasureSigma a b X y) hprob
    rwa [normalRegPosteriorMeasureSigma_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hu
  have hint_dens : Integrable (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
      normalRegPosteriorDensitySigma a b X y q.1 q.2) :=
    ⟨(measurable_normalRegPosteriorDensitySigma a b X y).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mpr (hlint.symm ▸ ENNReal.one_lt_top)⟩
  have hint_one : ∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
      normalRegPosteriorDensitySigma a b X y q.1 q.2 = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hint_dens.aestronglyMeasurable,
      hlint, ENNReal.toReal_one]
  have hunnorm_eq : (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
      normalRegUnnormPosteriorSigma a b X y q.1 q.2) =
      fun q ↦ normalRegNormConst a b X y * normalRegPosteriorDensitySigma a b X y q.1 q.2 := by
    funext q
    rw [normalRegPosteriorDensitySigma_def, mul_div_cancel₀ _ hnc.ne']
  rw [hunnorm_eq, integral_const_mul, hint_one, mul_one]

/-- For `a > 0` and `b > 0`, specializing `ProbabilityTheory.linRegPosteriorDensity` to
`normalInvGammaPriorPDF a b` and `gaussianPDFReal 0 1` yields `normalRegPosteriorDensitySigma` at
`(WithLp.toLp 2 β, σ)`. -/
theorem linRegPosteriorDensity_normalInvGammaPrior_gaussian_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) (σ : ℝ) :
    linRegPosteriorDensity (normalInvGammaPriorPDF a b) (gaussianPDFReal 0 1)
        (fun i j ↦ X i j) y (β, σ) =
      normalRegPosteriorDensitySigma a b X y (WithLp.toLp 2 β) σ := by
  rw [linRegPosteriorDensity_def,
    linRegUnnormIntegrand_normalInvGammaPrior_gaussian_eq a b X y β σ,
    linRegMarginal_normalInvGammaPrior_gaussian_eq ha hb X y,
    normalRegPosteriorDensitySigma_def]

/-- For `a > 0`, `b > 0`, and `σ > 0`, `linRegPosteriorDensity` under `normalInvGammaPriorPDF a b`
and `gaussianPDFReal 0 1` factors into the transformed Inverse-Gamma density
`sigmaInvGammaPDFReal (normalRegPostShape n a) (normalRegPostScale X y b) σ` and the conditional
Gaussian density `multivariateGaussianPDFReal (normalRegBetaHat X y) (σ ^ 2 • (Xᵀ * X + 1)⁻¹)`. -/
theorem linRegPosteriorDensity_normalInvGammaPrior_gaussian_eq_of_pos {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    linRegPosteriorDensity (normalInvGammaPriorPDF a b) (gaussianPDFReal 0 1)
        (fun i j ↦ X i j) y (β, σ) =
      sigmaInvGammaPDFReal (normalRegPostShape n a) (normalRegPostScale X y b) σ *
        multivariateGaussianPDFReal (normalRegBetaHat X y) (σ ^ 2 • (Xᵀ * X + 1)⁻¹)
          (WithLp.toLp 2 β) := by
  rw [linRegPosteriorDensity_normalInvGammaPrior_gaussian_eq ha hb X y β σ,
    normalRegPosteriorDensitySigma_eq_of_pos ha hb X y (WithLp.toLp 2 β) hσ,
    sigmaInvGammaPDFReal_of_pos _ _ hσ]

/-- Pushing `linRegPosteriorMeasure (normalInvGammaPriorPDF a b) (gaussianPDFReal 0 1)` forward
along `(β, σ) ↦ (WithLp.toLp 2 β, σ)` gives `normalRegPosteriorMeasureSigma a b X y`. -/
theorem map_toLp_linRegPosteriorMeasure_normalInvGammaPrior_gaussian {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    (linRegPosteriorMeasure (normalInvGammaPriorPDF a b) (gaussianPDFReal 0 1)
        (fun i j ↦ X i j) y).map (fun θ ↦ (WithLp.toLp 2 θ.1, θ.2)) =
      normalRegPosteriorMeasureSigma a b X y := by
  let e : ((Fin p → ℝ) × ℝ) ≃ᵐ (EuclideanSpace ℝ (Fin p) × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin p → ℝ)).prodCongr (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e volume volume := measurePreserving_toLp_prod p
  let dens : EuclideanSpace ℝ (Fin p) × ℝ → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (normalRegPosteriorDensitySigma a b X y q.1 q.2)
  have hm_dens : Measurable dens :=
    (measurable_normalRegPosteriorDensitySigma a b X y).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  have hmap_fn : (fun θ : (Fin p → ℝ) × ℝ ↦ (WithLp.toLp 2 θ.1, θ.2)) = e := rfl
  rw [hmap_fn, lintegral_map hF e.measurable, linRegPosteriorMeasure_def]
  have hd_eq : (fun θ : (Fin p → ℝ) × ℝ ↦
      ENNReal.ofReal (linRegPosteriorDensity (normalInvGammaPriorPDF a b) (gaussianPDFReal 0 1)
        (fun i j ↦ X i j) y θ)) = dens ∘ e :=
    funext fun θ ↦ congrArg ENNReal.ofReal
      (linRegPosteriorDensity_normalInvGammaPrior_gaussian_eq ha hb X y θ.1 θ.2)
  have hF_eq : (fun a : (Fin p → ℝ) × ℝ ↦ F (e a)) = F ∘ e := rfl
  rw [hd_eq, hF_eq, lintegral_withDensity_eq_lintegral_mul _ (hm_dens.comp e.measurable)
      (hF.comp e.measurable),
    normalRegPosteriorMeasureSigma_def,
    show (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
      ENNReal.ofReal (normalRegPosteriorDensitySigma a b X y q.1 q.2)) = dens from rfl,
    lintegral_withDensity_eq_lintegral_mul _ hm_dens hF]
  simpa only [Pi.mul_apply, Function.comp_apply] using hmp.lintegral_comp (hm_dens.mul hF)

/-- For `a > 0` and `b > 0`, `linRegPosteriorMeasure` under `normalInvGammaPriorPDF a b` and
`gaussianPDFReal 0 1` is a probability measure. -/
theorem isProbabilityMeasure_linRegPosteriorMeasure_normalInvGammaPrior_gaussian {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    IsProbabilityMeasure (linRegPosteriorMeasure (normalInvGammaPriorPDF a b)
      (gaussianPDFReal 0 1) (fun i j ↦ X i j) y) := by
  have := isProbabilityMeasure_normalRegPosteriorMeasureSigma ha hb X y
  constructor
  have hm : Measurable (fun θ : (Fin p → ℝ) × ℝ ↦ (WithLp.toLp 2 θ.1, θ.2)) :=
    ((MeasurableEquiv.toLp 2 (Fin p → ℝ)).measurable.comp measurable_fst).prodMk measurable_snd
  have huniv :
      (linRegPosteriorMeasure (normalInvGammaPriorPDF a b) (gaussianPDFReal 0 1)
        (fun i j ↦ X i j) y) Set.univ =
        ((linRegPosteriorMeasure (normalInvGammaPriorPDF a b) (gaussianPDFReal 0 1)
          (fun i j ↦ X i j) y).map (fun θ ↦ (WithLp.toLp 2 θ.1, θ.2))) Set.univ := by
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
  rw [huniv, map_toLp_linRegPosteriorMeasure_normalInvGammaPrior_gaussian ha hb X y, measure_univ]

/-- Under `linRegPosteriorMeasure (normalInvGammaPriorPDF a b) (gaussianPDFReal 0 1)`, the
regression vector `Prod.fst` is integrable and has expectation `(Xᵀ * X + 1)⁻¹ *ᵥ (Xᵀ *ᵥ y)`
whenever `1 < 2 * a + n`. -/
theorem integral_fst_linRegPosteriorMeasure_normalInvGammaPrior_gaussian {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hshape : 1 < 2 * a + (n : ℝ))
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    Integrable Prod.fst (linRegPosteriorMeasure (normalInvGammaPriorPDF a b)
        (gaussianPDFReal 0 1) (fun i j ↦ X i j) y) ∧
      ∫ θ : (Fin p → ℝ) × ℝ, θ.1 ∂linRegPosteriorMeasure (normalInvGammaPriorPDF a b)
          (gaussianPDFReal 0 1) (fun i j ↦ X i j) y =
        (Xᵀ * X + 1)⁻¹ *ᵥ (Xᵀ *ᵥ y) := by
  let μ := linRegPosteriorMeasure (normalInvGammaPriorPDF a b) (gaussianPDFReal 0 1)
    (fun i j ↦ X i j) y
  obtain ⟨hint_sig, hmean_sig⟩ := integral_fst_normalRegPosteriorMeasureSigma ha hb hshape X y
  rw [← map_toLp_linRegPosteriorMeasure_normalInvGammaPrior_gaussian ha hb X y]
    at hint_sig hmean_sig
  have hm : Measurable (fun θ : (Fin p → ℝ) × ℝ ↦ (WithLp.toLp 2 θ.1, θ.2)) :=
    ((MeasurableEquiv.toLp 2 (Fin p → ℝ)).measurable.comp measurable_fst).prodMk measurable_snd
  have hint_toLp : Integrable (fun θ : (Fin p → ℝ) × ℝ ↦ WithLp.toLp 2 θ.1) μ :=
    (integrable_map_measure (by fun_prop) hm.aemeasurable).mp hint_sig
  let L : EuclideanSpace ℝ (Fin p) →L[ℝ] (Fin p → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap
  have hint_fst : Integrable Prod.fst μ := L.integrable_comp hint_toLp
  refine ⟨hint_fst, ?_⟩
  rw [integral_map hm.aemeasurable (by fun_prop)] at hmean_sig
  have hL : ∫ θ : (Fin p → ℝ) × ℝ, L (WithLp.toLp 2 θ.1) ∂μ =
      L (∫ θ : (Fin p → ℝ) × ℝ, WithLp.toLp 2 θ.1 ∂μ) := L.integral_comp_comm hint_toLp
  have hL_lhs : (fun θ : (Fin p → ℝ) × ℝ ↦ L (WithLp.toLp 2 θ.1)) = Prod.fst := rfl
  rw [← hL_lhs, hL, hmean_sig, normalRegBetaHat_def]
  rfl

/-- Under `linRegPosteriorMeasure (normalInvGammaPriorPDF a b) (gaussianPDFReal 0 1)`, whenever
`0 < n` and `a, b > 0`, `Prod.fst` is integrable and has expectation
`(Xᵀ * X + 1)⁻¹ *ᵥ (Xᵀ *ᵥ y)`. -/
theorem integral_fst_linRegPosteriorMeasure_normalInvGammaPrior_gaussian_of_pos {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    Integrable Prod.fst (linRegPosteriorMeasure (normalInvGammaPriorPDF a b)
        (gaussianPDFReal 0 1) (fun i j ↦ X i j) y) ∧
      ∫ θ : (Fin p → ℝ) × ℝ, θ.1 ∂linRegPosteriorMeasure (normalInvGammaPriorPDF a b)
          (gaussianPDFReal 0 1) (fun i j ↦ X i j) y =
        (Xᵀ * X + 1)⁻¹ *ᵥ (Xᵀ *ᵥ y) :=
  integral_fst_linRegPosteriorMeasure_normalInvGammaPrior_gaussian ha hb
    (by have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith) X y

end LinRegSection3Bridge

end Papers.arxiv_2501_06349

end
