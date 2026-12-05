module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Assunção, Flávio Figueiredo,
   Francisco N. Tinoco Júnior, Léo M. de Sá-Freire, Fábio Silva, "An Interpretable Measure for
   Quantifying Predictive Dependence between Continuous Random Variables -- Extended Version",
   arXiv:2501.10815 (v1), https://arxiv.org/abs/2501.10815. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.Kernel.ConditionalDensity
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2501_10815.Defs

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Bivariate Gaussian Density, Conditional Factorization, and PREDEP Formulas

Analytical bivariate Gaussian formulas from Renato Assunção, Flávio Figueiredo, Francisco N.
Tinoco Júnior, Léo M. de Sá-Freire, and Fábio Silva, *An Interpretable Measure for Quantifying
Predictive Dependence between Continuous Random Variables -- Extended Version*
(`arXiv:2501.10815v1`, https://arxiv.org/abs/2501.10815), together with their bridge to
`ProbabilityTheory.multivariateGaussian` on `EuclideanSpace ℝ (Fin 2)`.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `bivariateGaussianPDFReal`, `bivariateGaussianPDFReal_def`, `bivariateGaussianPDFReal_apply`,
  `bivariateGaussianPDFReal_symm`: closed-form bivariate Gaussian joint density and
  coordinate-swap symmetry.
- `bivariateGaussianPDFReal_eq_mul_cond`: exact factorization into the marginal Gaussian density
  of $X$ and the conditional Gaussian density of $Y \mid X = x$.
- `integral_bivariateGaussianPDFReal_right`, `integral_bivariateGaussianPDFReal_left`,
  `condPDF_bivariateGaussianPDFReal`: marginal densities and normalized conditional density
  `ProbabilityTheory.condPDF`.
- `integrable_gaussianPDFReal_sq`, `integral_gaussianPDFReal_sq`,
  `marginalPredRateY_bivariateGaussianPDFReal`, `marginalPredRateX_bivariateGaussianPDFReal`,
  `condPredRate_eq_bivariateGaussianPDFReal`, `predep_bivariateGaussianPDFReal`,
  `predepSwap_bivariateGaussianPDFReal`, `predepSwap_eq_predep_bivariateGaussianPDFReal`,
  `predepENN_bivariateGaussianPDFReal`: closed-form $L^2$ prediction rates
  $S_Y = (2 \sigma_Y \sqrt{\pi})^{-1}$, $S_{Y \mid X} = (2 \sigma_Y \sqrt{\pi (1 - \rho^2)})^{-1}$,
  symmetric PREDEP $\alpha_{Y \mid X} = \alpha_{X \mid Y} = 1 - \sqrt{1 - \rho^2}$, and
  extended-real `predepENN` agreement.
- `bivariateGaussianMean`, `bivariateGaussianCov`, `posDef_bivariateGaussianCov`,
  `hasBivariatePDF_multivariateGaussian`, `pearsonCorr_bivariateGaussian`,
  `mutualInfoRV_bivariateGaussian`, `mutualInfoRV_bivariateGaussian_eq_neg_log_one_sub_predep`:
  positive definiteness, planar joint density `ProbabilityTheory.HasBivariatePDF`, Pearson
  correlation $\rho$, and mutual information
  $I(X, Y) = -\frac{1}{2} \log(1 - \rho^2) = -\log(1 - \alpha)$ for random vectors distributed as
  `ProbabilityTheory.multivariateGaussian`.

## Source correspondence

- Compiled source `main.tex`, Section 4 (`\label{sec:properties}`,
  "Some analytical case") and Appendix Section C ("Properties of $\alpha$: proofs and details",
  "Some analytical cases").
-/

public section

namespace Papers.arxiv_2501_10815

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Bivariate Gaussian Joint Density and Symmetry -/

/-- The joint Lebesgue probability density of a bivariate Gaussian vector $(X, Y)$ with means
`μX`, `μY`, standard deviations `σX`, `σY`, and correlation `ρ`. -/
noncomputable def bivariateGaussianPDFReal (μX μY σX σY ρ : ℝ) (x y : ℝ) : ℝ :=
  (2 * π * σX * σY * √(1 - ρ ^ 2))⁻¹ *
    Real.exp
      (-(((x - μX) / σX) ^ 2 - 2 * ρ * ((x - μX) / σX) * ((y - μY) / σY) +
        ((y - μY) / σY) ^ 2) / (2 * (1 - ρ ^ 2)))

/-- Definitional unfolding of `bivariateGaussianPDFReal`. -/
theorem bivariateGaussianPDFReal_def (μX μY σX σY ρ : ℝ) :
    bivariateGaussianPDFReal μX μY σX σY ρ = fun x y ↦
      (2 * π * σX * σY * √(1 - ρ ^ 2))⁻¹ *
        Real.exp
          (-(((x - μX) / σX) ^ 2 - 2 * ρ * ((x - μX) / σX) * ((y - μY) / σY) +
            ((y - μY) / σY) ^ 2) / (2 * (1 - ρ ^ 2))) := by
  rfl

/-- Pointwise evaluation of `bivariateGaussianPDFReal`. -/
@[simp, grind =]
theorem bivariateGaussianPDFReal_apply (μX μY σX σY ρ x y : ℝ) :
    bivariateGaussianPDFReal μX μY σX σY ρ x y =
      (2 * π * σX * σY * √(1 - ρ ^ 2))⁻¹ *
        Real.exp
          (-(((x - μX) / σX) ^ 2 - 2 * ρ * ((x - μX) / σX) * ((y - μY) / σY) +
            ((y - μY) / σY) ^ 2) / (2 * (1 - ρ ^ 2))) := by
  rfl

/-- Coordinate-swap symmetry of `bivariateGaussianPDFReal`. -/
theorem bivariateGaussianPDFReal_symm (μX μY σX σY ρ x y : ℝ) :
    bivariateGaussianPDFReal μX μY σX σY ρ x y =
      bivariateGaussianPDFReal μY μX σY σX ρ y x := by
  simp only [bivariateGaussianPDFReal_apply]
  congr 2
  · ring
  · ring

private lemma bivariateGaussianPDFReal_nonneg {μX μY σX σY ρ : ℝ}
    (hσX : 0 ≤ σX) (hσY : 0 ≤ σY) (x y : ℝ) :
    0 ≤ bivariateGaussianPDFReal μX μY σX σY ρ x y := by
  rw [bivariateGaussianPDFReal_apply]
  positivity

private lemma measurable_bivariateGaussianPDFReal (μX μY σX σY ρ : ℝ) :
    Measurable (Function.uncurry (bivariateGaussianPDFReal μX μY σX σY ρ)) := by
  have heq : Function.uncurry (bivariateGaussianPDFReal μX μY σX σY ρ) = fun p : ℝ × ℝ ↦
      (2 * π * σX * σY * √(1 - ρ ^ 2))⁻¹ *
        Real.exp
          (-(((p.1 - μX) / σX) ^ 2 - 2 * ρ * ((p.1 - μX) / σX) * ((p.2 - μY) / σY) +
            ((p.2 - μY) / σY) ^ 2) / (2 * (1 - ρ ^ 2))) :=
    funext fun ⟨x, y⟩ ↦ bivariateGaussianPDFReal_apply μX μY σX σY ρ x y
  rw [heq]
  fun_prop

/-! ### 2. Conditional Gaussian Factorization -/

/-- Exact conditional factorization of the nondegenerate bivariate Gaussian density into the
marginal Gaussian density of $X$ and the conditional Gaussian density of $Y \mid X = x$. -/
theorem bivariateGaussianPDFReal_eq_mul_cond (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (x y : ℝ) :
    bivariateGaussianPDFReal μX μY σX σY ρ x y =
      gaussianPDFReal μX (σX ^ 2).toNNReal x *
        gaussianPDFReal (μY + ρ * (σY / σX) * (x - μX))
          (σY ^ 2 * (1 - ρ ^ 2)).toNNReal y := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hvX : ((σX ^ 2).toNNReal : ℝ) = σX ^ 2 := Real.coe_toNNReal _ (sq_nonneg σX)
  have hvY : ((σY ^ 2 * (1 - ρ ^ 2)).toNNReal : ℝ) = σY ^ 2 * (1 - ρ ^ 2) :=
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σY) h1ρ.le)
  rw [bivariateGaussianPDFReal_apply, gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  rw [hvX, hvY]
  have hsqrtX : √(2 * π * σX ^ 2) = √(2 * π) * σX := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσX.le]
  have hsqrtY : √(2 * π * (σY ^ 2 * (1 - ρ ^ 2))) = √(2 * π) * σY * √(1 - ρ ^ 2) := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hσY.le]
  have hpref : (√(2 * π * σX ^ 2))⁻¹ *
      (√(2 * π * (σY ^ 2 * (1 - ρ ^ 2))))⁻¹ =
      (2 * π * σX * σY * √(1 - ρ ^ 2))⁻¹ := by
    rw [hsqrtX, hsqrtY, ← mul_inv]
    congr 1
    calc
      (√(2 * π) * σX) * (√(2 * π) * σY * √(1 - ρ ^ 2))
          = (√(2 * π) * √(2 * π)) * σX * σY * √(1 - ρ ^ 2) := by ring
      _ = 2 * π * σX * σY * √(1 - ρ ^ 2) := by
        rw [Real.mul_self_sqrt (by positivity)]
  have hexp : -(x - μX) ^ 2 / (2 * σX ^ 2) +
      -(y - (μY + ρ * (σY / σX) * (x - μX))) ^ 2 / (2 * (σY ^ 2 * (1 - ρ ^ 2))) =
      -(((x - μX) / σX) ^ 2 - 2 * ρ * ((x - μX) / σX) * ((y - μY) / σY) +
        ((y - μY) / σY) ^ 2) / (2 * (1 - ρ ^ 2)) := by
    field_simp [hσX.ne', hσY.ne', h1ρ.ne']
    ring
  calc
    (2 * π * σX * σY * √(1 - ρ ^ 2))⁻¹ *
        Real.exp
          (-(((x - μX) / σX) ^ 2 - 2 * ρ * ((x - μX) / σX) * ((y - μY) / σY) +
            ((y - μY) / σY) ^ 2) / (2 * (1 - ρ ^ 2)))
        = ((√(2 * π * σX ^ 2))⁻¹ * (√(2 * π * (σY ^ 2 * (1 - ρ ^ 2))))⁻¹) *
            (Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2)) *
              Real.exp (-(y - (μY + ρ * (σY / σX) * (x - μX))) ^ 2 /
                (2 * (σY ^ 2 * (1 - ρ ^ 2))))) := by
          rw [hpref, ← Real.exp_add, hexp]
    _ = ((√(2 * π * σX ^ 2))⁻¹ * Real.exp (-(x - μX) ^ 2 / (2 * σX ^ 2))) *
          ((√(2 * π * (σY ^ 2 * (1 - ρ ^ 2))))⁻¹ *
            Real.exp (-(y - (μY + ρ * (σY / σX) * (x - μX))) ^ 2 /
              (2 * (σY ^ 2 * (1 - ρ ^ 2))))) := by
          ring

/-! ### 3. Marginal Integrals, Conditional Density, and Squared-Density Integrals -/

private lemma toNNReal_sq_pos {σ : ℝ} (hσ : 0 < σ) : 0 < (σ ^ 2).toNNReal :=
  Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)

private lemma toNNReal_condVar_pos {σY ρ : ℝ} (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    0 < (σY ^ 2 * (1 - ρ ^ 2)).toNNReal :=
  Real.toNNReal_pos.mpr (mul_pos (sq_pos_of_pos hσY) (by nlinarith))

/-- Integrating `bivariateGaussianPDFReal` over $y$ yields the marginal Gaussian density of $X$. -/
theorem integral_bivariateGaussianPDFReal_right (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (x : ℝ) :
    ∫ y, bivariateGaussianPDFReal μX μY σX σY ρ x y =
      gaussianPDFReal μX (σX ^ 2).toNNReal x := by
  simp_rw [bivariateGaussianPDFReal_eq_mul_cond μX μY hσX hσY hρ1 hρ2 x]
  rw [integral_const_mul,
    integral_gaussianPDFReal_eq_one _ (toNNReal_condVar_pos hσY hρ1 hρ2).ne', mul_one]

/-- Integrating `bivariateGaussianPDFReal` over $x$ yields the marginal Gaussian density of $Y$. -/
theorem integral_bivariateGaussianPDFReal_left (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (y : ℝ) :
    ∫ x, bivariateGaussianPDFReal μX μY σX σY ρ x y =
      gaussianPDFReal μY (σY ^ 2).toNNReal y := by
  simp_rw [bivariateGaussianPDFReal_symm μX μY σX σY ρ _ y]
  exact integral_bivariateGaussianPDFReal_right μY μX hσY hσX hρ1 hρ2 y

/-- The normalized conditional density `ProbabilityTheory.condPDF` of the nondegenerate bivariate
Gaussian density is the conditional Gaussian density of $Y \mid X = x$. -/
theorem condPDF_bivariateGaussianPDFReal (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (x y : ℝ) :
    condPDF (bivariateGaussianPDFReal μX μY σX σY ρ) x y =
      gaussianPDFReal (μY + ρ * (σY / σX) * (x - μX))
        (σY ^ 2 * (1 - ρ ^ 2)).toNNReal y := by
  have hint : Integrable (bivariateGaussianPDFReal μX μY σX σY ρ x) volume := by
    have hfun : bivariateGaussianPDFReal μX μY σX σY ρ x = fun t ↦
        gaussianPDFReal μX (σX ^ 2).toNNReal x *
          gaussianPDFReal (μY + ρ * (σY / σX) * (x - μX))
            (σY ^ 2 * (1 - ρ ^ 2)).toNNReal t :=
      funext (bivariateGaussianPDFReal_eq_mul_cond μX μY hσX hσY hρ1 hρ2 x)
    rw [hfun]
    exact (integrable_gaussianPDFReal _ _).const_mul _
  have hint_eq : ∫ t, bivariateGaussianPDFReal μX μY σX σY ρ x t =
      gaussianPDFReal μX (σX ^ 2).toNNReal x :=
    integral_bivariateGaussianPDFReal_right μX μY hσX hσY hρ1 hρ2 x
  have hne : ∫ t, bivariateGaussianPDFReal μX μY σX σY ρ x t ≠ 0 := by
    rw [hint_eq]
    exact (gaussianPDFReal_pos _ _ x (toNNReal_sq_pos hσX).ne').ne'
  rw [condPDF_of_integrable_of_integral_ne_zero hint hne, hint_eq,
    bivariateGaussianPDFReal_eq_mul_cond μX μY hσX hσY hρ1 hρ2 x y,
    mul_div_cancel_left₀ _ (gaussianPDFReal_pos _ _ x (toNNReal_sq_pos hσX).ne').ne']

private lemma gaussianPDFReal_sq_eq (m : ℝ) {v : ℝ≥0} (hv : 0 < v) (y : ℝ) :
    gaussianPDFReal m v y ^ 2 = (2 * √(π * v))⁻¹ * gaussianPDFReal m (v / 2) y := by
  have hw_coe : ((v / 2 : ℝ≥0) : ℝ) = (v : ℝ) / 2 := NNReal.coe_div v 2
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  rw [hw_coe, mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have hsqrt_eq : √(2 * π * ((v : ℝ) / 2)) = √(π * v) := by congr 1; ring
  have hexp_eq : (2 : ℕ) * (-(y - m) ^ 2 / (2 * (v : ℝ))) =
      -(y - m) ^ 2 / (2 * ((v : ℝ) / 2)) := by
    push_cast; field_simp [hv_pos.ne']
  rw [hsqrt_eq, hexp_eq]
  calc
    (2 * π * (v : ℝ))⁻¹ * Real.exp (-(y - m) ^ 2 / (2 * ((v : ℝ) / 2)))
        = ((2 * (√(π * v) * √(π * v)))⁻¹) *
            Real.exp (-(y - m) ^ 2 / (2 * ((v : ℝ) / 2))) := by
          rw [Real.mul_self_sqrt (by positivity)]; congr 2; ring
    _ = (2 * √(π * v))⁻¹ * ((√(π * v))⁻¹ *
            Real.exp (-(y - m) ^ 2 / (2 * ((v : ℝ) / 2)))) := by
          rw [← mul_assoc (2 : ℝ), mul_inv, mul_assoc]

/-- The squared univariate Gaussian density with mean `m` and positive variance `v` is Lebesgue
integrable on $\mathbb{R}$. -/
theorem integrable_gaussianPDFReal_sq (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    Integrable (fun y ↦ gaussianPDFReal m v y ^ 2) volume := by
  have hfun : (fun y ↦ gaussianPDFReal m v y ^ 2) =
      fun y ↦ (2 * √(π * v))⁻¹ * gaussianPDFReal m (v / 2) y :=
    funext (gaussianPDFReal_sq_eq m hv)
  rw [hfun]
  exact (integrable_gaussianPDFReal m (v / 2)).const_mul _

/-- The $L^2$ integral of a univariate Gaussian density with mean `m` and positive variance `v`
equals `(2 * √(π * v))⁻¹`. -/
theorem integral_gaussianPDFReal_sq (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    ∫ y, gaussianPDFReal m v y ^ 2 = (2 * √(π * v))⁻¹ := by
  simp_rw [gaussianPDFReal_sq_eq m hv]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one m (half_pos hv).ne', mul_one]

/-- Expected conditional squared-density rate
$S_{Y \mid X} = \int \bigl(\int f_{Y \mid X}(y \mid x)^2\,dy\bigr) f_X(x)\,dx$
for the nondegenerate bivariate Gaussian density. -/
theorem condPredRate_bivariateGaussianPDFReal (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    ∫ x, (∫ y, condPDF (bivariateGaussianPDFReal μX μY σX σY ρ) x y ^ 2) *
        (∫ y, bivariateGaussianPDFReal μX μY σX σY ρ x y) =
      (2 * σY * √(π * (1 - ρ ^ 2)))⁻¹ := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hvY_pos : 0 < (σY ^ 2 * (1 - ρ ^ 2)).toNNReal := toNNReal_condVar_pos hσY hρ1 hρ2
  have hvY_coe : ((σY ^ 2 * (1 - ρ ^ 2)).toNNReal : ℝ) = σY ^ 2 * (1 - ρ ^ 2) :=
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σY) h1ρ.le)
  have hinner : ∀ x : ℝ, (∫ y, condPDF (bivariateGaussianPDFReal μX μY σX σY ρ) x y ^ 2) =
      (2 * σY * √(π * (1 - ρ ^ 2)))⁻¹ := fun x ↦ by
    simp_rw [condPDF_bivariateGaussianPDFReal μX μY hσX hσY hρ1 hρ2 x]
    rw [integral_gaussianPDFReal_sq _ hvY_pos, hvY_coe]
    have hsq : √(π * (σY ^ 2 * (1 - ρ ^ 2))) = σY * √(π * (1 - ρ ^ 2)) := by
      rw [show π * (σY ^ 2 * (1 - ρ ^ 2)) = σY ^ 2 * (π * (1 - ρ ^ 2)) by ring,
        Real.sqrt_mul (sq_nonneg σY), Real.sqrt_sq hσY.le]
    rw [hsq, mul_assoc]
  simp_rw [hinner, integral_bivariateGaussianPDFReal_right μX μY hσX hσY hρ1 hρ2]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one μX (toNNReal_sq_pos hσX).ne', mul_one]

/-- Marginal squared-density rate $S_Y = \int f_Y(y)^2\,dy$ for the nondegenerate bivariate
Gaussian density. -/
theorem marginalPredRate_bivariateGaussianPDFReal (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    ∫ y, (∫ x, bivariateGaussianPDFReal μX μY σX σY ρ x y) ^ 2 = (2 * σY * √π)⁻¹ := by
  simp_rw [integral_bivariateGaussianPDFReal_left μX μY hσX hσY hρ1 hρ2]
  rw [integral_gaussianPDFReal_sq μY (toNNReal_sq_pos hσY),
    Real.coe_toNNReal _ (sq_nonneg σY), Real.sqrt_mul pi_pos.le, Real.sqrt_sq hσY.le]
  ring_nf

/-- Marginal prediction rate `marginalPredRateY` of the nondegenerate bivariate Gaussian density
equals `(2 * σY * √π)⁻¹`. -/
theorem marginalPredRateY_bivariateGaussianPDFReal (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    marginalPredRateY (bivariateGaussianPDFReal μX μY σX σY ρ) = (2 * σY * √π)⁻¹ := by
  rw [marginalPredRateY_eq_integral]
  exact marginalPredRate_bivariateGaussianPDFReal μX μY hσX hσY hρ1 hρ2

/-- First-coordinate marginal prediction rate `marginalPredRateX` of the nondegenerate bivariate
Gaussian density equals `(2 * σX * √π)⁻¹`. -/
theorem marginalPredRateX_bivariateGaussianPDFReal (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    marginalPredRateX (bivariateGaussianPDFReal μX μY σX σY ρ) = (2 * σX * √π)⁻¹ := by
  rw [← marginalPredRateY_swap]
  have hswap : (fun y x ↦ bivariateGaussianPDFReal μX μY σX σY ρ x y) =
      bivariateGaussianPDFReal μY μX σY σX ρ := by
    ext y x; exact bivariateGaussianPDFReal_symm μX μY σX σY ρ x y
  rw [hswap]
  exact marginalPredRateY_bivariateGaussianPDFReal μY μX hσY hσX hρ1 hρ2

/-- Conditional prediction rate `condPredRate` of the nondegenerate bivariate Gaussian density
equals `(2 * σY * √(π * (1 - ρ ^ 2)))⁻¹`. -/
theorem condPredRate_eq_bivariateGaussianPDFReal (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    condPredRate (bivariateGaussianPDFReal μX μY σX σY ρ) =
      (2 * σY * √(π * (1 - ρ ^ 2)))⁻¹ := by
  rw [condPredRate_eq_integral]
  exact condPredRate_bivariateGaussianPDFReal μX μY hσX hσY hρ1 hρ2

/-- Predictive dependence `predep` of the nondegenerate bivariate Gaussian density equals
`1 - √(1 - ρ ^ 2)`. -/
theorem predep_bivariateGaussianPDFReal (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    predep (bivariateGaussianPDFReal μX μY σX σY ρ) = 1 - √(1 - ρ ^ 2) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hc_eq := condPredRate_eq_bivariateGaussianPDFReal μX μY hσX hσY hρ1 hρ2
  have hc_pos : 0 < condPredRate (bivariateGaussianPDFReal μX μY σX σY ρ) := by
    rw [hc_eq]; positivity
  rw [predep_eq_one_sub hc_pos.ne', hc_eq,
    marginalPredRateY_bivariateGaussianPDFReal μX μY hσX hσY hρ1 hρ2,
    Real.sqrt_mul pi_pos.le]
  have hden : 2 * σY * √π ≠ 0 := by positivity
  have hrt : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1ρ).ne'
  congr 1
  field_simp [hden, hrt]

/-- Swapped predictive dependence `predepSwap` of the nondegenerate bivariate Gaussian density
also equals `1 - √(1 - ρ ^ 2)`. -/
theorem predepSwap_bivariateGaussianPDFReal (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    predepSwap (bivariateGaussianPDFReal μX μY σX σY ρ) = 1 - √(1 - ρ ^ 2) := by
  rw [predepSwap_def]
  have hswap : (fun y x ↦ bivariateGaussianPDFReal μX μY σX σY ρ x y) =
      bivariateGaussianPDFReal μY μX σY σX ρ := by
    ext y x; exact bivariateGaussianPDFReal_symm μX μY σX σY ρ x y
  rw [hswap]
  exact predep_bivariateGaussianPDFReal μY μX hσY hσX hρ1 hρ2

/-- Symmetry of predictive dependence for the nondegenerate bivariate Gaussian density:
`predepSwap = predep`. -/
theorem predepSwap_eq_predep_bivariateGaussianPDFReal (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    predepSwap (bivariateGaussianPDFReal μX μY σX σY ρ) =
      predep (bivariateGaussianPDFReal μX μY σX σY ρ) := by
  rw [predepSwap_bivariateGaussianPDFReal μX μY hσX hσY hρ1 hρ2,
    predep_bivariateGaussianPDFReal μX μY hσX hσY hρ1 hρ2]

/-- Extended-real predictive dependence `predepENN` of the nondegenerate bivariate Gaussian
density equals `ENNReal.ofReal (1 - √(1 - ρ ^ 2))`. -/
theorem predepENN_bivariateGaussianPDFReal (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    predepENN (bivariateGaussianPDFReal μX μY σX σY ρ) =
      ENNReal.ofReal (1 - √(1 - ρ ^ 2)) := by
  set f := bivariateGaussianPDFReal μX μY σX σY ρ
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hint_ym : Integrable (fun y ↦ marginalDensityY f y ^ 2) volume := by
    have hfun : (fun y ↦ marginalDensityY f y ^ 2) =
        fun y ↦ gaussianPDFReal μY (σY ^ 2).toNNReal y ^ 2 := by
      ext y
      rw [marginalDensityY_apply,
        integral_bivariateGaussianPDFReal_left μX μY hσX hσY hρ1 hρ2]
    rw [hfun]
    exact integrable_gaussianPDFReal_sq μY (toNNReal_sq_pos hσY)
  have hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume := fun x ↦ by
    have hfun : (fun y ↦ condPDF f x y ^ 2) =
        fun y ↦ gaussianPDFReal (μY + ρ * (σY / σX) * (x - μX))
          (σY ^ 2 * (1 - ρ ^ 2)).toNNReal y ^ 2 := by
      ext y; rw [condPDF_bivariateGaussianPDFReal μX μY hσX hσY hρ1 hρ2]
    rw [hfun]
    exact integrable_gaussianPDFReal_sq _ (toNNReal_condVar_pos hσY hρ1 hρ2)
  have hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume := by
    have hfun : (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) =
        fun x ↦ (2 * σY * √(π * (1 - ρ ^ 2)))⁻¹ *
          gaussianPDFReal μX (σX ^ 2).toNNReal x := by
      ext x
      dsimp only [f]
      simp_rw [condPDF_bivariateGaussianPDFReal μX μY hσX hσY hρ1 hρ2 x]
      rw [marginalDensityX_apply,
        integral_bivariateGaussianPDFReal_right μX μY hσX hσY hρ1 hρ2,
        integral_gaussianPDFReal_sq _ (toNNReal_condVar_pos hσY hρ1 hρ2),
        Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σY) h1ρ.le)]
      have hsq : √(π * (σY ^ 2 * (1 - ρ ^ 2))) = σY * √(π * (1 - ρ ^ 2)) := by
        rw [show π * (σY ^ 2 * (1 - ρ ^ 2)) = σY ^ 2 * (π * (1 - ρ ^ 2)) by ring,
          Real.sqrt_mul (sq_nonneg σY), Real.sqrt_sq hσY.le]
      rw [hsq, mul_assoc]
    rw [hfun]
    exact (integrable_gaussianPDFReal μX (σX ^ 2).toNNReal).const_mul _
  have hc_pos : 0 < condPredRate f := by
    rw [condPredRate_eq_bivariateGaussianPDFReal μX μY hσX hσY hρ1 hρ2]; positivity
  rw [predepENN_eq_ofReal_predep (bivariateGaussianPDFReal_nonneg hσX.le hσY.le)
      hint_ym hint_y hint_x hc_pos,
    predep_bivariateGaussianPDFReal μX μY hσX hσY hρ1 hρ2]

/-! ### 4. Bridge to Multivariate Gaussian Laws -/

/-- Mean vector `(μX, μY)` in `EuclideanSpace ℝ (Fin 2)` for a bivariate Gaussian law. -/
noncomputable def bivariateGaussianMean (μX μY : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![μX, μY]

/-- Definitional unfolding of `bivariateGaussianMean`. -/
theorem bivariateGaussianMean_def (μX μY : ℝ) :
    bivariateGaussianMean μX μY = WithLp.toLp 2 ![μX, μY] := by
  rfl

/-- Coordinate evaluation of `bivariateGaussianMean`. -/
@[simp, grind =]
theorem bivariateGaussianMean_apply (μX μY : ℝ) (i : Fin 2) :
    bivariateGaussianMean μX μY i = ![μX, μY] i := by
  rfl

/-- Covariance matrix `[[σX ^ 2, ρ * σX * σY], [ρ * σX * σY, σY ^ 2]]` on `Fin 2`. -/
noncomputable def bivariateGaussianCov (σX σY ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![σX ^ 2, ρ * σX * σY], ![ρ * σX * σY, σY ^ 2]]

/-- Definitional unfolding of `bivariateGaussianCov`. -/
theorem bivariateGaussianCov_def (σX σY ρ : ℝ) :
    bivariateGaussianCov σX σY ρ =
      Matrix.of ![![σX ^ 2, ρ * σX * σY], ![ρ * σX * σY, σY ^ 2]] := by
  rfl

/-- Entry evaluation of `bivariateGaussianCov`. -/
@[simp, grind =]
theorem bivariateGaussianCov_apply (σX σY ρ : ℝ) (i j : Fin 2) :
    bivariateGaussianCov σX σY ρ i j =
      (![![σX ^ 2, ρ * σX * σY], ![ρ * σX * σY, σY ^ 2]]) i j := by
  rfl

private lemma bivariateGaussianCov_eq_diagonal_mul_equicorr (σX σY ρ : ℝ) :
    bivariateGaussianCov σX σY ρ =
      Matrix.diagonal ![σX, σY] * Matrix.equicorr (Fin 2) ρ * Matrix.diagonal ![σX, σY] := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp_rw [Fin.forall_fin_two]
  simp only [bivariateGaussianCov_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.diagonal_apply, Matrix.equicorr_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_ne_zero, zero_ne_one, ↓reduceIte]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

private lemma ne_zero_fin_two_vec {σX σY : ℝ} (hσX : 0 < σX) (hσY : 0 < σY) :
    ∀ i : Fin 2, (![σX, σY] : Fin 2 → ℝ) i ≠ 0 := fun i ↦ by
  fin_cases i
  · exact hσX.ne'
  · exact hσY.ne'

private lemma posDef_equicorr_fin_two {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    (Matrix.equicorr (Fin 2) ρ).PosDef := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have hρ : ρ ∈ Set.Ioo (-1 / ((Fintype.card (Fin 2) : ℝ) - 1)) 1 := by
    rw [Fintype.card_fin]
    norm_num
    exact ⟨hρ1, hρ2⟩
  exact Matrix.posDef_equicorr_of_mem_Ioo hcard hρ

/-- For `0 < σX`, `0 < σY`, and `-1 < ρ < 1`, `bivariateGaussianCov σX σY ρ`
is positive definite. -/
theorem posDef_bivariateGaussianCov {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    (bivariateGaussianCov σX σY ρ).PosDef := by
  rw [bivariateGaussianCov_eq_diagonal_mul_equicorr]
  exact (Matrix.posDef_diagonal_mul_mul_diagonal_iff (ne_zero_fin_two_vec hσX hσY)).mpr
    (posDef_equicorr_fin_two hρ1 hρ2)

private noncomputable def euclideanFinTwoMeasurableEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_euclideanFinTwoMeasurableEquiv :
    MeasurePreserving euclideanFinTwoMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_toLp (Fin 2)).symm

private lemma det_bivariateGaussianCov (σX σY ρ : ℝ) :
    (bivariateGaussianCov σX σY ρ).det = σX ^ 2 * σY ^ 2 * (1 - ρ ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [bivariateGaussianCov_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma inv_bivariateGaussianCov {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    (bivariateGaussianCov σX σY ρ)⁻¹ =
      (σX ^ 2 * σY ^ 2 * (1 - ρ ^ 2))⁻¹ •
        Matrix.of ![![σY ^ 2, -(ρ * σX * σY)], ![-(ρ * σX * σY), σX ^ 2]] := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hσX.ne', hσY.ne', h1ρ] <;> ring

private lemma multivariateGaussianPDFReal_bivariateGaussian (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Probability.multivariateGaussianPDFReal
        (bivariateGaussianMean μX μY) (bivariateGaussianCov σX σY ρ) x =
      bivariateGaussianPDFReal μX μY σX σY ρ (x 0) (x 1) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hdet : (bivariateGaussianCov σX σY ρ).det = σX ^ 2 * σY ^ 2 * (1 - ρ ^ 2) :=
    det_bivariateGaussianCov σX σY ρ
  have hdet_pos : 0 < (bivariateGaussianCov σX σY ρ).det := by rw [hdet]; positivity
  have hpref1 : (2 * π) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * π)⁻¹ := by
    rw [show -(Fintype.card (Fin 2) : ℝ) / 2 = (-1 : ℝ) by simp]
    exact Real.rpow_neg_one (2 * π)
  have hpref2 : (bivariateGaussianCov σX σY ρ).det ^ (-(1 : ℝ) / 2) =
      (σX * σY * √(1 - ρ ^ 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hdet_pos.le,
      ← Real.sqrt_eq_rpow, hdet, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg σX),
      Real.sqrt_sq hσX.le, Real.sqrt_sq hσY.le]
  have hinv_lin : ∀ z : EuclideanSpace ℝ (Fin 2),
      ((bivariateGaussianCov σX σY ρ)⁻¹.toEuclideanLin z).ofLp =
        (bivariateGaussianCov σX σY ρ)⁻¹.mulVec z.ofLp := fun z ↦ by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (bivariateGaussianCov σX σY ρ)⁻¹ z
  set dx : ℝ := x 0 - μX
  set dy : ℝ := x 1 - μY
  have hquad : ⟪x - bivariateGaussianMean μX μY,
      (bivariateGaussianCov σX σY ρ)⁻¹.toEuclideanLin (x - bivariateGaussianMean μX μY)⟫ =
      ((dx / σX) ^ 2 - 2 * ρ * (dx / σX) * (dy / σY) + (dy / σY) ^ 2) / (1 - ρ ^ 2) := by
    rw [PiLp.inner_apply]
    change ∑ i : Fin 2,
      ((bivariateGaussianCov σX σY ρ)⁻¹.toEuclideanLin (x - bivariateGaussianMean μX μY)).ofLp i *
        (x - bivariateGaussianMean μX μY).ofLp i = _
    rw [hinv_lin, Fin.sum_univ_two, inv_bivariateGaussianCov hσX hσY hρ1 hρ2]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, PiLp.sub_apply, bivariateGaussianMean_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdx : x.ofLp 0 - μX = dx := rfl
    have hdy : x.ofLp 1 - μY = dy := rfl
    rw [hdx, hdy]
    field_simp [hσX.ne', hσY.ne', h1ρ.ne']
    ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, bivariateGaussianPDFReal_apply]
  dsimp only
  rw [hpref1, hpref2, hquad]
  congr 1
  · rw [← mul_inv]
    congr 1
    ring
  · congr 1
    change -(((dx / σX) ^ 2 - 2 * ρ * (dx / σX) * (dy / σY) + (dy / σY) ^ 2) / (1 - ρ ^ 2)) / 2 =
      -(((dx / σX) ^ 2 - 2 * ρ * (dx / σX) * (dy / σY) + (dy / σY) ^ 2)) / (2 * (1 - ρ ^ 2))
    field_simp [h1ρ.ne']

/-- A measurable random vector `Z : Ω → EuclideanSpace ℝ (Fin 2)` distributed as
`multivariateGaussian (bivariateGaussianMean μX μY) (bivariateGaussianCov σX σY ρ)` has planar
joint Lebesgue density `bivariateGaussianPDFReal μX μY σX σY ρ`. -/
theorem hasBivariatePDF_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1)
    (hZm : Measurable Z)
    (hZ : HasLaw Z
      (multivariateGaussian (bivariateGaussianMean μX μY) (bivariateGaussianCov σX σY ρ)) P) :
    HasBivariatePDF (fun ω ↦ Z ω 0) (fun ω ↦ Z ω 1) P
      (bivariateGaussianPDFReal μX μY σX σY ρ) := by
  have hZ0 : Measurable (fun ω ↦ Z ω 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp hZm
  have hZ1 : Measurable (fun ω ↦ Z ω 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp hZm
  refine ⟨hZ0, hZ1, measurable_bivariateGaussianPDFReal μX μY σX σY ρ,
    bivariateGaussianPDFReal_nonneg hσX.le hσY.le, ?_⟩
  set e := euclideanFinTwoMeasurableEquiv
  have hcomp : (fun ω ↦ (Z ω 0, Z ω 1)) = e ∘ Z := rfl
  have hpd := posDef_bivariateGaussianCov hσX hσY hρ1 hρ2
  rw [hcomp, ← Measure.map_map e.measurable hZm, hZ.map_eq,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hpd,
    e.map_withDensity, volume_preserving_euclideanFinTwoMeasurableEquiv.map_eq]
  refine withDensity_congr_ae (.of_forall fun p ↦ ?_)
  simp only [TauCeti.Probability.multivariateGaussianPDF_def]
  congr 1
  rw [multivariateGaussianPDFReal_bivariateGaussian μX μY hσX hσY hρ1 hρ2]
  rfl

/-- The Pearson linear correlation `ProbabilityTheory.pearsonCorr` between the two coordinates of
a nondegenerate bivariate Gaussian random vector equals `ρ`. -/
theorem pearsonCorr_bivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1)
    (hZ : HasLaw Z
      (multivariateGaussian (bivariateGaussianMean μX μY) (bivariateGaussianCov σX σY ρ)) P) :
    pearsonCorr (fun ω ↦ Z ω 0) (fun ω ↦ Z ω 1) P = ρ := by
  have hS := (posDef_bivariateGaussianCov hσX hσY hρ1 hρ2).posSemidef
  have hZ0 : AEMeasurable (fun ω ↦ Z ω 0) P :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp_aemeasurable hZ.aemeasurable
  have hZ1 : AEMeasurable (fun ω ↦ Z ω 1) P :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp_aemeasurable hZ.aemeasurable
  have hcov : cov[fun ω ↦ Z ω 0, fun ω ↦ Z ω 1; P] = ρ * σX * σY := by
    rw [hZ.covariance_fun_comp (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (by fun_prop) (by fun_prop),
      covariance_eval_multivariateGaussian hS 0 1]
    simp
  have hvar0 : Var[fun ω ↦ Z ω 0; P] = σX ^ 2 := by
    rw [← covariance_self hZ0,
      hZ.covariance_fun_comp (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (by fun_prop) (by fun_prop),
      covariance_eval_multivariateGaussian hS 0 0]
    simp
  have hvar1 : Var[fun ω ↦ Z ω 1; P] = σY ^ 2 := by
    rw [← covariance_self hZ1,
      hZ.covariance_fun_comp (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
        (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (by fun_prop) (by fun_prop),
      covariance_eval_multivariateGaussian hS 1 1]
    simp
  rw [pearsonCorr_def, hcov, hvar0, hvar1, Real.sqrt_sq hσX.le, Real.sqrt_sq hσY.le]
  field_simp [hσX.ne', hσY.ne']

/-- The mutual information `InformationTheory.mutualInfoRV` between the two coordinates of a
nondegenerate bivariate Gaussian random vector equals
`ENNReal.ofReal (-(1 / 2 : ℝ) * log (1 - ρ ^ 2))`. -/
theorem mutualInfoRV_bivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1)
    (hZ : HasLaw Z
      (multivariateGaussian (bivariateGaussianMean μX μY) (bivariateGaussianCov σX σY ρ)) P) :
    InformationTheory.mutualInfoRV (fun ω ↦ Z ω 0) (fun ω ↦ Z ω 1) P =
      ENNReal.ofReal (-(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2)) := by
  set m := bivariateGaussianMean μX μY
  set S := bivariateGaussianCov σX σY ρ
  set e := euclideanFinTwoMeasurableEquiv
  have hpd := posDef_bivariateGaussianCov hσX hσY hρ1 hρ2
  have hjoint : P.map (fun ω ↦ (Z ω 0, Z ω 1)) = (multivariateGaussian m S).map e := by
    have hcomp : (fun ω ↦ (Z ω 0, Z ω 1)) = e ∘ Z := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hZ.aemeasurable,
      hZ.map_eq]
  have hfst : ((multivariateGaussian m S).map e).fst =
      gaussianReal μX (σX ^ 2).toNNReal := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    exact (measurePreserving_eval_multivariateGaussian hpd.posSemidef (i := 0)).map_eq
  have hsnd : ((multivariateGaussian m S).map e).snd =
      gaussianReal μY (σY ^ 2).toNNReal := by
    rw [Measure.snd, Measure.map_map measurable_snd e.measurable]
    exact (measurePreserving_eval_multivariateGaussian hpd.posSemidef (i := 1)).map_eq
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![σX, σY]
  have hprod_eq : (gaussianReal μX (σX ^ 2).toNNReal).prod (gaussianReal μY (σY ^ 2).toNNReal) =
      (multivariateGaussian m (D * 1 * D)).map e := by
    have hD_cov : D * 1 * D = D * 1 * D.transpose := by
      rw [Matrix.diagonal_transpose]
    have hD_map : multivariateGaussian m (D * 1 * D) =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
          (fun x ↦ D.toEuclideanLin x + m) := by
      rw [hD_cov]
      have h := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one D m
      rw [map_zero, zero_add] at h
      exact h.symm
    have hpi_map : (multivariateGaussian m (D * 1 * D)).map e =
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map
          (fun u : Fin 2 → ℝ ↦ (μX + σX * u 0, μY + σY * u 1)) := by
      rw [hD_map, Measure.map_map e.measurable (by fun_prop),
        TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
        Measure.map_map (by fun_prop) (by fun_prop)]
      refine congrArg (fun f ↦ (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map f) ?_
      funext u
      have hlin : ∀ i : Fin 2, (D.toEuclideanLin (WithLp.toLp 2 u)) i = (![σX, σY] i) * u i := by
        intro i
        have hmul : (D.toEuclideanLin (WithLp.toLp 2 u)).ofLp = D.mulVec u := by
          simpa only [Matrix.toLin'_apply] using
            Matrix.ofLp_toLpLin (p := 2) (q := 2) D (WithLp.toLp 2 u)
        change (D.toEuclideanLin (WithLp.toLp 2 u)).ofLp i = _
        rw [hmul, Matrix.mulVec, dotProduct]
        fin_cases i <;> simp [D, Matrix.diagonal_apply]
      ext
      · change (D.toEuclideanLin (WithLp.toLp 2 u) + m) 0 = μX + σX * u 0
        rw [PiLp.add_apply, hlin 0]
        simp [m, add_comm]
      · change (D.toEuclideanLin (WithLp.toLp 2 u) + m) 1 = μY + σY * u 1
        rw [PiLp.add_apply, hlin 1]
        simp [m, add_comm]
    have hpi_prod : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map
        (fun u : Fin 2 → ℝ ↦ (μX + σX * u 0, μY + σY * u 1)) =
        (gaussianReal μX (σX ^ 2).toNNReal).prod (gaussianReal μY (σY ^ 2).toNNReal) := by
      have hcomp_prod : (fun u : Fin 2 → ℝ ↦ (μX + σX * u 0, μY + σY * u 1)) =
          Prod.map (fun t ↦ μX + σX * t) (fun t ↦ μY + σY * t) ∘
            (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) → ℝ × ℝ) := rfl
      rw [hcomp_prod, ← Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.measurable,
        (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq,
        ← Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
          (by fun_prop : Measurable fun t ↦ μX + σX * t)
          (by fun_prop : Measurable fun t ↦ μY + σY * t),
        TauCeti.Probability.gaussianReal_map_const_add_const_mul,
        TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      simp only [mul_zero, add_zero, mul_one]
      congr 2 <;> ext <;> simp [Real.coe_toNNReal _ (sq_nonneg _)]
    exact (hpi_map.trans hpi_prod).symm
  have hkl_equiv : InformationTheory.klDiv ((multivariateGaussian m S).map e)
      ((multivariateGaussian m (D * 1 * D)).map e) =
      InformationTheory.klDiv (multivariateGaussian m S) (multivariateGaussian m (D * 1 * D)) := by
    refine le_antisymm
      (InformationTheory.klDiv_map_le _ _ e.measurable) ?_
    have h := InformationTheory.klDiv_map_le
      ((multivariateGaussian m S).map e) ((multivariateGaussian m (D * 1 * D)).map e)
      e.symm.measurable
    rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h
  have hR_pd : (Matrix.equicorr (Fin 2) ρ).PosDef := posDef_equicorr_fin_two hρ1 hρ2
  rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def, hjoint, hfst, hsnd,
    hprod_eq, hkl_equiv]
  have hS_eq : S = D * Matrix.equicorr (Fin 2) ρ * D :=
    bivariateGaussianCov_eq_diagonal_mul_equicorr σX σY ρ
  rw [hS_eq, InformationTheory.klDiv_multivariateGaussian_diagonal_congruence m
    (ne_zero_fin_two_vec hσX hσY) hR_pd Matrix.PosDef.one, ← ENNReal.ofReal_toReal
    (InformationTheory.klDiv_multivariateGaussian_ne_top hR_pd Matrix.PosDef.one),
    InformationTheory.toReal_klDiv_multivariateGaussian_equicorr_fin_two ⟨hρ1, hρ2⟩]
  congr 1
  ring

/-- Exact identity expressing mutual information in terms of predictive dependence `predep` for a
nondegenerate bivariate Gaussian random vector:
$I(X, Y) = -\log(1 - \alpha)$. -/
theorem mutualInfoRV_bivariateGaussian_eq_neg_log_one_sub_predep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ1 : -1 < ρ) (hρ2 : ρ < 1)
    (hZ : HasLaw Z
      (multivariateGaussian (bivariateGaussianMean μX μY) (bivariateGaussianCov σX σY ρ)) P) :
    InformationTheory.mutualInfoRV (fun ω ↦ Z ω 0) (fun ω ↦ Z ω 1) P =
      ENNReal.ofReal (-Real.log (1 - predep (bivariateGaussianPDFReal μX μY σX σY ρ))) := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  rw [mutualInfoRV_bivariateGaussian hσX hσY hρ1 hρ2 hZ,
    predep_bivariateGaussianPDFReal μX μY hσX hσY hρ1 hρ2,
    sub_sub_cancel, Real.log_sqrt h1ρ]
  congr 1
  ring

end Papers.arxiv_2501_10815

end
