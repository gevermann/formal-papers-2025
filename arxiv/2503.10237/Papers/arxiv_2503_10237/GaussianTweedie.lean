module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji Li, Chao Wang, "Efficient Diffusion
   Posterior Sampling for Noisy Inverse Problems", arXiv:2503.10237 (v1),
   https://arxiv.org/abs/2503.10237. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreHessian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Forward Diffusion Schedules and Multivariate Tweedie Identities

This module formalizes the forward diffusion noise schedules, Gaussian transition kernel, posterior
disintegration, and multivariate Tweedie mean and covariance identities under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_10237.sdeAlpha`, `Papers.arxiv_2503_10237.sdeSigmaSq`: continuous forward
  SDE mean-scaling and noise-variance schedules, together with VE (`ve_alpha_eq_one`,
  `ve_sigmaSq_eq_sub`) and VP (`vp_alpha_sq_add_sigmaSq_eq_one`,
  `vpDiscreteAlpha_sq_add_sigmaSq_eq_one`) specializations.
* `Papers.arxiv_2503_10237.forwardGaussianKernel`,
  `Papers.arxiv_2503_10237.gaussianMarginalDensity`,
  `Papers.arxiv_2503_10237.gaussianPosteriorMeasure`,
  `Papers.arxiv_2503_10237.gaussianPosteriorKernel`: isotropic Gaussian transition law, marginal
  Lebesgue density, posterior distribution, and `condDistrib` disintegration
  (`condDistrib_fst_forwardGaussian_ae_eq`).
* `Papers.arxiv_2503_10237.tweedie_mean_eq`,
  `Papers.arxiv_2503_10237.tweedie_condDistrib_mean_ae_eq`,
  `Papers.arxiv_2503_10237.tweedie_covarianceBilin_eq`,
  `Papers.arxiv_2503_10237.tweedie_covMatrix_eq`: multivariate Tweedie posterior mean and
  covariance formulas, plus `exists_gaussianPosterior_tweedie_witness_fin2`.

## Source correspondence

* `score_cg_siam_acc.tex`, Section 3 (`sec:back`, `arXiv:2503.10237v1`, lines 165–235):
  forward SDE transition (`eq:for` eq. `(3.1)`, `eq:trans` eq. `(3.2)`, eq. `(3.3)`), Tweedie
  posterior mean and covariance lemma (`lem:1`, Lemma 3.2, `eq:twee` eq. `(3.8)`), and
  continuous/discrete VE and VP schedules (Section 3.4, lines 231–234).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10237

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal Gradient RealInnerProductSpace MatrixOrder

section Schedules

/-- Forward SDE mean-scaling schedule $\alpha_t = \exp(\int_0^t f(\tau)\,\mathrm{d}\tau)$. -/
def sdeAlpha (f : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (∫ τ in (0 : ℝ)..t, f τ)

/-- Defining equation for `sdeAlpha`. -/
theorem sdeAlpha_def (f : ℝ → ℝ) :
    sdeAlpha f = fun t ↦ Real.exp (∫ τ in (0 : ℝ)..t, f τ) := by unfold sdeAlpha; rfl

/-- At `t = 0`, `sdeAlpha f 0 = 1`. -/
@[simp]
theorem sdeAlpha_zero (f : ℝ → ℝ) : sdeAlpha f 0 = 1 := by simp [sdeAlpha]

/-- Forward SDE noise-variance schedule
$\sigma_t^2 = \int_0^t \exp(\int_\tau^t 2 f(s)\,\mathrm{d}s)\,g(\tau)^2\,\mathrm{d}\tau$. -/
def sdeSigmaSq (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, Real.exp (∫ s in τ..t, 2 * f s) * (g τ) ^ 2

/-- Defining equation for `sdeSigmaSq`. -/
theorem sdeSigmaSq_def (f g : ℝ → ℝ) :
    sdeSigmaSq f g = fun t ↦
      ∫ τ in (0 : ℝ)..t, Real.exp (∫ s in τ..t, 2 * f s) * (g τ) ^ 2 := by
  unfold sdeSigmaSq; rfl

/-- At `t = 0`, `sdeSigmaSq f g 0 = 0`. -/
@[simp]
theorem sdeSigmaSq_zero (f g : ℝ → ℝ) : sdeSigmaSq f g 0 = 0 := by simp [sdeSigmaSq]

/-- For the Variance Exploding (VE) SDE (`f = 0`), $\alpha_t = 1$ for all $t$. -/
@[simp]
theorem ve_alpha_eq_one (t : ℝ) : sdeAlpha (fun _ ↦ 0) t = 1 := by simp [sdeAlpha]

/-- For the VE SDE with $f = 0$ and $g(\tau) = \sqrt{(\sigma^2)'(\tau)}$,
$\sigma_t^2 = \sigma(t)^2 - \sigma(0)^2$. -/
theorem ve_sigmaSq_eq_sub {σ : ℝ → ℝ} {t : ℝ}
    (hσ : ∀ τ ∈ Set.uIcc (0 : ℝ) t, DifferentiableAt ℝ σ τ)
    (hnonneg : ∀ τ ∈ Set.uIcc (0 : ℝ) t, 0 ≤ deriv (fun s ↦ (σ s) ^ 2) τ)
    (hint : IntervalIntegrable (deriv (fun s ↦ (σ s) ^ 2)) volume 0 t) :
    sdeSigmaSq (fun _ ↦ 0) (fun τ ↦ √(deriv (fun s ↦ (σ s) ^ 2) τ)) t =
      (σ t) ^ 2 - (σ 0) ^ 2 := by
  have hcongr : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      Real.exp (∫ s in τ..t, 2 * (0 : ℝ)) * (√(deriv (fun s ↦ (σ s) ^ 2) τ)) ^ 2 =
        deriv (fun s ↦ (σ s) ^ 2) τ := fun τ hτ ↦ by
    simp [Real.sq_sqrt (hnonneg τ hτ)]
  rw [sdeSigmaSq, intervalIntegral.integral_congr hcongr]
  exact intervalIntegral.integral_deriv_eq_sub (fun τ hτ ↦ (hσ τ hτ).pow 2) hint

/-- For the VP SDE with $f(\tau) = -\frac{1}{2}\beta(\tau)$ and $g(\tau) = \sqrt{\beta(\tau)}$
($\beta \ge 0$ continuous), $\alpha_t^2 + \sigma_t^2 = 1$. -/
theorem vp_alpha_sq_add_sigmaSq_eq_one {β : ℝ → ℝ} (hβ : Continuous β)
    (hβ_nn : ∀ τ, 0 ≤ β τ) (t : ℝ) :
    (sdeAlpha (fun τ ↦ -(1 / 2 : ℝ) * β τ) t) ^ 2 +
      sdeSigmaSq (fun τ ↦ -(1 / 2 : ℝ) * β τ) (fun τ ↦ √(β τ)) t = 1 := by
  let B : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, β s
  have hB : ∀ u, HasDerivAt B (β u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hβ.intervalIntegrable 0 u)
      hβ.stronglyMeasurable.stronglyMeasurableAtFilter hβ.continuousAt
  have hα : (sdeAlpha (fun τ ↦ -(1 / 2 : ℝ) * β τ) t) ^ 2 = Real.exp (-B t) := by
    rw [sdeAlpha, intervalIntegral.integral_const_mul, ← Real.exp_nat_mul]; congr 1; ring
  have h_in : ∀ τ, (∫ s in τ..t, 2 * (-(1 / 2 : ℝ) * β s)) = B τ - B t := fun τ ↦ by
    rw [show (fun s ↦ 2 * (-(1 / 2 : ℝ) * β s)) = fun s ↦ -β s by ext s; ring,
      intervalIntegral.integral_neg]
    have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hβ.intervalIntegrable 0 τ) (hβ.intervalIntegrable τ t)
    dsimp only [B] at *; linarith
  have h_int : (fun τ ↦ Real.exp (∫ s in τ..t, 2 * (-(1 / 2 : ℝ) * β s)) * (√(β τ)) ^ 2) =
      fun τ ↦ Real.exp (-B t) * (Real.exp (B τ) * β τ) := by
    ext τ; rw [h_in τ, Real.sq_sqrt (hβ_nn τ), sub_eq_neg_add, Real.exp_add]; ring
  have h_ftc : (∫ τ in (0 : ℝ)..t, Real.exp (B τ) * β τ) = Real.exp (B t) - 1 := by
    have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u ↦ Real.exp (B u)) (Real.exp (B τ) * β τ) τ := fun τ _ ↦
      (Real.hasDerivAt_exp (B τ)).comp τ (hB τ)
    have hint : IntervalIntegrable (fun τ ↦ Real.exp (B τ) * β τ) volume 0 t :=
      ((continuous_exp.comp (continuous_iff_continuousAt.mpr fun u ↦
        (hB u).continuousAt)).mul hβ).intervalIntegrable 0 t
    simpa [B] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [hα, sdeSigmaSq, h_int, intervalIntegral.integral_const_mul, h_ftc, mul_sub, mul_one,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring

/-- Discrete VP cumulative product $\overline{\alpha}_i = \prod_{j=1}^{i} (1 - \beta_j)$. -/
def vpDiscreteAlphaBar (β : ℕ → ℝ) (i : ℕ) : ℝ := ∏ j ∈ Finset.Icc 1 i, (1 - β j)

/-- Defining equation for `vpDiscreteAlphaBar`. -/
theorem vpDiscreteAlphaBar_def (β : ℕ → ℝ) :
    vpDiscreteAlphaBar β = fun i ↦ ∏ j ∈ Finset.Icc 1 i, (1 - β j) := by
  unfold vpDiscreteAlphaBar; rfl

/-- At `i = 0`, `vpDiscreteAlphaBar β 0 = 1`. -/
@[simp]
theorem vpDiscreteAlphaBar_zero (β : ℕ → ℝ) : vpDiscreteAlphaBar β 0 = 1 := by
  simp [vpDiscreteAlphaBar]

/-- Nonnegativity of `vpDiscreteAlphaBar β i` when `β j ≤ 1` for all `j ∈ Finset.Icc 1 i`. -/
theorem vpDiscreteAlphaBar_nonneg {β : ℕ → ℝ} {i : ℕ} (hβ : ∀ j ∈ Finset.Icc 1 i, β j ≤ 1) :
    0 ≤ vpDiscreteAlphaBar β i :=
  Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hβ j hj)

/-- Discrete VP signal scale $\alpha_i = \sqrt{\overline{\alpha}_i}$. -/
def vpDiscreteAlpha (β : ℕ → ℝ) (i : ℕ) : ℝ := √(vpDiscreteAlphaBar β i)

/-- Defining equation for `vpDiscreteAlpha`. -/
theorem vpDiscreteAlpha_def (β : ℕ → ℝ) :
    vpDiscreteAlpha β = fun i ↦ √(vpDiscreteAlphaBar β i) := by unfold vpDiscreteAlpha; rfl

/-- At `i = 0`, `vpDiscreteAlpha β 0 = 1`. -/
@[simp]
theorem vpDiscreteAlpha_zero (β : ℕ → ℝ) : vpDiscreteAlpha β 0 = 1 := by simp [vpDiscreteAlpha]

/-- Discrete VP noise variance $\sigma_i^2 = 1 - \overline{\alpha}_i$. -/
def vpDiscreteSigmaSq (β : ℕ → ℝ) (i : ℕ) : ℝ := 1 - vpDiscreteAlphaBar β i

/-- Defining equation for `vpDiscreteSigmaSq`. -/
theorem vpDiscreteSigmaSq_def (β : ℕ → ℝ) :
    vpDiscreteSigmaSq β = fun i ↦ 1 - vpDiscreteAlphaBar β i := by
  unfold vpDiscreteSigmaSq; rfl

/-- At `i = 0`, `vpDiscreteSigmaSq β 0 = 0`. -/
@[simp]
theorem vpDiscreteSigmaSq_zero (β : ℕ → ℝ) : vpDiscreteSigmaSq β 0 = 0 := by
  simp [vpDiscreteSigmaSq]

/-- Discrete VP identity $\alpha_i^2 + \sigma_i^2 = 1$ whenever $\beta_j \le 1$ for
$1 \le j \le i$. -/
theorem vpDiscreteAlpha_sq_add_sigmaSq_eq_one {β : ℕ → ℝ} {i : ℕ}
    (hβ : ∀ j ∈ Finset.Icc 1 i, β j ≤ 1) :
    (vpDiscreteAlpha β i) ^ 2 + vpDiscreteSigmaSq β i = 1 := by
  rw [vpDiscreteAlpha, vpDiscreteSigmaSq, Real.sq_sqrt (vpDiscreteAlphaBar_nonneg hβ)]; ring

end Schedules

section GaussianKernelAndPosterior

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Forward Gaussian transition law $q(\bm{x}_t \mid \bm{x}_0) =
\mathcal{N}(\alpha \bm{x}_0, \sigma^2 \bm{I})$ on `EuclideanSpace ℝ ι`. -/
def forwardGaussianKernel (α σ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (α • x₀) (σ ^ 2 • (1 : Matrix ι ι ℝ))

/-- Defining equation for `forwardGaussianKernel`. -/
theorem forwardGaussianKernel_def (α σ : ℝ) :
    forwardGaussianKernel (ι := ι) α σ =
      fun x₀ ↦ multivariateGaussian (α • x₀) (σ ^ 2 • (1 : Matrix ι ι ℝ)) := by
  unfold forwardGaussianKernel; rfl

/-- `forwardGaussianKernel α σ x₀` is always a probability measure. -/
instance isProbabilityMeasure_forwardGaussianKernel (α σ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (forwardGaussianKernel α σ x₀) := by
  rw [forwardGaussianKernel]; infer_instance

/-- Markov kernel packaging `forwardGaussianKernel α σ`. -/
def forwardGaussianKernelK (α σ : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun := forwardGaussianKernel α σ
  measurable' := measurable_multivariateGaussian.comp
    ((measurable_const_smul α).prodMk measurable_const)

/-- Pointwise evaluation of `forwardGaussianKernelK`. -/
@[simp]
theorem forwardGaussianKernelK_apply (α σ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    forwardGaussianKernelK α σ x₀ = forwardGaussianKernel α σ x₀ := by
  unfold forwardGaussianKernelK; rfl

/-- `forwardGaussianKernelK α σ` is a Markov kernel. -/
instance isMarkovKernel_forwardGaussianKernelK (α σ : ℝ) :
    IsMarkovKernel (forwardGaussianKernelK (ι := ι) α σ) :=
  ⟨fun x₀ ↦ isProbabilityMeasure_forwardGaussianKernel α σ x₀⟩

/-- Real-valued Lebesgue transition density of `forwardGaussianKernel α σ x₀` at `x`. -/
def gaussianKernelPDF (α σ : ℝ) (x x₀ : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (α • x₀) (σ ^ 2 • (1 : Matrix ι ι ℝ)) x

/-- Defining equation for `gaussianKernelPDF`. -/
theorem gaussianKernelPDF_def (α σ : ℝ) :
    gaussianKernelPDF (ι := ι) α σ = fun x x₀ ↦
      TauCeti.Probability.multivariateGaussianPDFReal
        (α • x₀) (σ ^ 2 • (1 : Matrix ι ι ℝ)) x := by unfold gaussianKernelPDF; rfl

private lemma inv_sq_smul_one {σ : ℝ} (hσ : σ ≠ 0) :
    (σ ^ 2 • (1 : Matrix ι ι ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hσ]

/-- Explicit isotropic Gaussian density formula for `gaussianKernelPDF α σ x x₀` when `σ ≠ 0`. -/
theorem gaussianKernelPDF_eq_of_ne_zero (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (x x₀ : EuclideanSpace ℝ ι) :
    gaussianKernelPDF α σ x x₀ =
      (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-‖x - α • x₀‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianKernelPDF, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hdet : ((σ ^ 2 • (1 : Matrix ι ι ℝ)).det) ^ (-(1 : ℝ) / 2) =
      (σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [show (σ ^ 2 • (1 : Matrix ι ι ℝ)).det = (σ ^ 2) ^ Fintype.card ι by simp,
      ← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg σ)]; congr 1; ring
  have hinner :
      ⟪x - α • x₀, (σ ^ 2 • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - α • x₀)⟫_ℝ =
        ‖x - α • x₀‖ ^ 2 / σ ^ 2 := by
    rw [inv_sq_smul_one hσ]
    simp only [Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
    change ⟪x - α • x₀, (σ ^ 2)⁻¹ • (x - α • x₀)⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div]
  rw [hdet, ← Real.mul_rpow (by positivity) (by positivity), hinner]; congr 2; ring

/-- Nonnegativity of `gaussianKernelPDF`. -/
theorem gaussianKernelPDF_nonneg (α σ : ℝ) (x x₀ : EuclideanSpace ℝ ι) :
    0 ≤ gaussianKernelPDF α σ x x₀ :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

/-- Strict positivity of `gaussianKernelPDF` when `σ ≠ 0`. -/
theorem gaussianKernelPDF_pos (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x x₀ : EuclideanSpace ℝ ι) :
    0 < gaussianKernelPDF α σ x x₀ := by
  rw [gaussianKernelPDF_eq_of_ne_zero α hσ]; positivity

/-- Uniform upper bound on `gaussianKernelPDF` when `σ ≠ 0`. -/
theorem gaussianKernelPDF_le (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x x₀ : EuclideanSpace ℝ ι) :
    gaussianKernelPDF α σ x x₀ ≤ (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) := by
  rw [gaussianKernelPDF_eq_of_ne_zero α hσ]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Joint continuity of `(x, x₀) ↦ gaussianKernelPDF α σ x x₀`. -/
@[fun_prop]
theorem continuous_gaussianKernelPDF_uncurry (α σ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      gaussianKernelPDF α σ p.1 p.2) := by
  by_cases hσ : σ = 0
  · subst hσ
    have h0 : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        gaussianKernelPDF α 0 p.1 p.2) = fun p ↦
        (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * ((0 : Matrix ι ι ℝ).det) ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪p.1 - α • p.2,
            (0 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (p.1 - α • p.2)⟫_ℝ / 2) := by
      ext p; rw [gaussianKernelPDF, TauCeti.Probability.multivariateGaussianPDFReal_def]; simp
    rw [h0]; fun_prop
  · simp_rw [gaussianKernelPDF_eq_of_ne_zero α hσ]; fun_prop

/-- Continuity of `x ↦ gaussianKernelPDF α σ x x₀`. -/
@[fun_prop]
theorem continuous_gaussianKernelPDF_left (α σ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    Continuous (fun x ↦ gaussianKernelPDF α σ x x₀) :=
  (continuous_gaussianKernelPDF_uncurry α σ).comp (continuous_id.prodMk continuous_const)

/-- Continuity of `x₀ ↦ gaussianKernelPDF α σ x x₀`. -/
@[fun_prop]
theorem continuous_gaussianKernelPDF_right (α σ : ℝ) (x : EuclideanSpace ℝ ι) :
    Continuous (fun x₀ ↦ gaussianKernelPDF α σ x x₀) :=
  (continuous_gaussianKernelPDF_uncurry α σ).comp (continuous_const.prodMk continuous_id)

/-- Joint measurability of `(x, x₀) ↦ gaussianKernelPDF α σ x x₀`. -/
@[fun_prop]
theorem measurable_gaussianKernelPDF_uncurry (α σ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      gaussianKernelPDF α σ p.1 p.2) :=
  (continuous_gaussianKernelPDF_uncurry α σ).measurable

private lemma integrable_gaussianKernelPDF_right (μ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    Integrable (fun x₀ ↦ gaussianKernelPDF α σ x x₀) μ := by
  refine (integrable_const ((2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2))).mono'
    (continuous_gaussianKernelPDF_right α σ x).aestronglyMeasurable
    (ae_of_all μ fun x₀ ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianKernelPDF_nonneg α σ x x₀)]
  exact gaussianKernelPDF_le α hσ x x₀

/-- Lebesgue density presentation of `forwardGaussianKernel α σ x₀` for `σ ≠ 0`. -/
theorem forwardGaussianKernel_eq_withDensity (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (x₀ : EuclideanSpace ℝ ι) :
    forwardGaussianKernel α σ x₀ =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianKernelPDF α σ x x₀) := by
  have hpd : (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosDef :=
    (Matrix.PosDef.one (R := ℝ) (n := ι)).smul (sq_pos_of_ne_zero hσ)
  rw [forwardGaussianKernel, TauCeti.Probability.multivariateGaussian_eq_withDensity hpd]
  simp only [TauCeti.Probability.multivariateGaussianPDF_def, gaussianKernelPDF]

/-- Marginal density $p(\bm{x}) = \int q(\bm{x} \mid \bm{x}_0)\,\mathrm{d}\mu(\bm{x}_0)$
under prior $\mu$. -/
def gaussianMarginalDensity (μ : Measure (EuclideanSpace ℝ ι)) (α σ : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x₀, gaussianKernelPDF α σ x x₀ ∂μ

/-- Defining equation for `gaussianMarginalDensity`. -/
theorem gaussianMarginalDensity_def (μ : Measure (EuclideanSpace ℝ ι)) (α σ : ℝ) :
    gaussianMarginalDensity μ α σ = fun x ↦ ∫ x₀, gaussianKernelPDF α σ x x₀ ∂μ := by
  unfold gaussianMarginalDensity; rfl

/-- Nonnegativity of `gaussianMarginalDensity`. -/
theorem gaussianMarginalDensity_nonneg (μ : Measure (EuclideanSpace ℝ ι)) (α σ : ℝ)
    (x : EuclideanSpace ℝ ι) : 0 ≤ gaussianMarginalDensity μ α σ x :=
  integral_nonneg fun x₀ ↦ gaussianKernelPDF_nonneg α σ x x₀

/-- Strict positivity of `gaussianMarginalDensity μ α σ x` for all `x` whenever `μ` is a
probability measure and `σ ≠ 0`. -/
theorem gaussianMarginalDensity_pos (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    0 < gaussianMarginalDensity μ α σ x := by
  let g : EuclideanSpace ℝ ι → ℝ := fun x₀ ↦ -‖x - α • x₀‖ ^ 2 / (2 * σ ^ 2)
  have hint : Integrable (fun x₀ ↦ Real.exp (g x₀)) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (by dsimp only [g]; fun_prop : Continuous fun x₀ ↦ Real.exp (g x₀)).aestronglyMeasurable
      (ae_of_all μ fun x₀ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  rw [gaussianMarginalDensity, show (fun x₀ ↦ gaussianKernelPDF α σ x x₀) =
      fun x₀ ↦ (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (g x₀) from
    funext fun x₀ ↦ gaussianKernelPDF_eq_of_ne_zero α hσ x x₀, integral_const_mul]
  exact mul_pos (by positivity) (MeasureTheory.integral_exp_pos hint)

/-- Uniform upper bound on `gaussianMarginalDensity` when `μ` is a probability measure
and `σ ≠ 0`. -/
theorem gaussianMarginalDensity_le (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    gaussianMarginalDensity μ α σ x ≤ (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) := by
  let c : ℝ := (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2)
  calc gaussianMarginalDensity μ α σ x
      ≤ ∫ _x₀, c ∂μ := integral_mono (integrable_gaussianKernelPDF_right μ α hσ x)
          (integrable_const c) fun x₀ ↦ gaussianKernelPDF_le α hσ x x₀
    _ = c := by simp

/-- Continuity of `gaussianMarginalDensity μ α σ` when `μ` is a probability measure
and `σ ≠ 0`. -/
@[fun_prop]
theorem continuous_gaussianMarginalDensity (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    Continuous (gaussianMarginalDensity μ α σ) := by
  let c : ℝ := (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2)
  refine continuous_of_dominated (F := fun x x₀ ↦ gaussianKernelPDF α σ x x₀) (bound := fun _ ↦ c)
    (fun x ↦ (continuous_gaussianKernelPDF_right α σ x).aestronglyMeasurable)
    (fun x ↦ ae_of_all μ fun x₀ ↦ ?_) (integrable_const c)
    (ae_of_all μ fun x₀ ↦ continuous_gaussianKernelPDF_left α σ x₀)
  rw [Real.norm_of_nonneg (gaussianKernelPDF_nonneg α σ x x₀)]
  exact gaussianKernelPDF_le α hσ x x₀

/-- Measurability of `gaussianMarginalDensity μ α σ`. -/
@[fun_prop]
theorem measurable_gaussianMarginalDensity (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    Measurable (gaussianMarginalDensity μ α σ) :=
  (continuous_gaussianMarginalDensity μ α hσ).measurable

private lemma measurable_forwardGaussianKernel (α σ : ℝ) :
    Measurable (forwardGaussianKernel (ι := ι) α σ) := by
  rw [forwardGaussianKernel_def]
  exact measurable_multivariateGaussian.comp ((measurable_const_smul α).prodMk measurable_const)

/-- Marginal law `μ.bind (forwardGaussianKernel α σ)` has Lebesgue density
`gaussianMarginalDensity μ α σ`. -/
theorem bind_forwardGaussianKernel_eq_withDensity (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    μ.bind (forwardGaussianKernel α σ) =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianMarginalDensity μ α σ x) := by
  have hm : Measurable (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (gaussianKernelPDF α σ q.1 q.2)) :=
    (measurable_gaussianKernelPDF_uncurry α σ).ennreal_ofReal
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.bind_apply hA (measurable_forwardGaussianKernel α σ).aemeasurable,
    withDensity_apply _ hA, ← lintegral_indicator hA]
  have hinner : (fun x₀ ↦ (forwardGaussianKernel α σ x₀) A) = fun x₀ ↦
      ∫⁻ x, A.indicator (fun y ↦ ENNReal.ofReal (gaussianKernelPDF α σ y x₀)) x ∂volume := by
    ext x₀; rw [forwardGaussianKernel_eq_withDensity α hσ x₀, withDensity_apply _ hA,
      ← lintegral_indicator hA]
  have hm_cur : Measurable (Function.uncurry fun x₀ x ↦
      A.indicator (fun y ↦ ENNReal.ofReal (gaussianKernelPDF α σ y x₀)) x) := by
    have hfun : (Function.uncurry fun x₀ x ↦
        A.indicator (fun y ↦ ENNReal.ofReal (gaussianKernelPDF α σ y x₀)) x) =
        (Set.univ ×ˢ A).indicator fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ENNReal.ofReal (gaussianKernelPDF α σ p.2 p.1) := by
      ext ⟨x₀, x⟩; by_cases hx : x ∈ A <;> simp [hx]
    rw [hfun]; exact (hm.comp measurable_swap).indicator (MeasurableSet.univ.prod hA)
  rw [hinner, lintegral_lintegral_swap hm_cur.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianKernelPDF_right μ α hσ x)
      (ae_of_all μ fun x₀ ↦ gaussianKernelPDF_nonneg α σ x x₀), gaussianMarginalDensity]
  · simp [Set.indicator_of_notMem hx]

/-- Posterior distribution $p(\bm{x}_0 \mid \bm{x})$ of $\bm{x}_0$ given $\bm{x}$ under prior
$\mu$ and Gaussian forward channel $\mathcal{N}(\alpha \bm{x}_0, \sigma^2 \bm{I})$. -/
def gaussianPosteriorMeasure (μ : Measure (EuclideanSpace ℝ ι)) (α σ : ℝ)
    (x : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  (ENNReal.ofReal (gaussianMarginalDensity μ α σ x))⁻¹ •
    μ.withDensity fun x₀ ↦ ENNReal.ofReal (gaussianKernelPDF α σ x x₀)

/-- Defining equation for `gaussianPosteriorMeasure`. -/
theorem gaussianPosteriorMeasure_def (μ : Measure (EuclideanSpace ℝ ι)) (α σ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    gaussianPosteriorMeasure μ α σ x =
      (ENNReal.ofReal (gaussianMarginalDensity μ α σ x))⁻¹ •
        μ.withDensity fun x₀ ↦ ENNReal.ofReal (gaussianKernelPDF α σ x x₀) := by
  unfold gaussianPosteriorMeasure; rfl

/-- Radon–Nikodym presentation of `gaussianPosteriorMeasure μ α σ x` with respect to `μ`. -/
theorem gaussianPosteriorMeasure_eq_withDensity (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    gaussianPosteriorMeasure μ α σ x =
      μ.withDensity fun x₀ ↦
        ENNReal.ofReal ((gaussianMarginalDensity μ α σ x)⁻¹ * gaussianKernelPDF α σ x x₀) := by
  have hp : 0 < gaussianMarginalDensity μ α σ x := gaussianMarginalDensity_pos μ α hσ x
  refine Measure.ext fun A hA ↦ ?_
  rw [gaussianPosteriorMeasure, smul_apply, withDensity_apply _ hA, withDensity_apply _ hA,
    smul_eq_mul, ← lintegral_const_mul _
      (continuous_gaussianKernelPDF_right α σ x).measurable.ennreal_ofReal]
  exact lintegral_congr fun x₀ ↦ by
    rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]

/-- `gaussianPosteriorMeasure μ α σ x` is a probability measure whenever `μ` is a probability
measure and `σ ≠ 0`. -/
theorem isProbabilityMeasure_gaussianPosteriorMeasure (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (gaussianPosteriorMeasure μ α σ x) := by
  refine ⟨?_⟩
  have hp : 0 < gaussianMarginalDensity μ α σ x := gaussianMarginalDensity_pos μ α hσ x
  rw [gaussianPosteriorMeasure, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianKernelPDF_right μ α hσ x)
      (ae_of_all μ fun x₀ ↦ gaussianKernelPDF_nonneg α σ x x₀),
    ← gaussianMarginalDensity, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

/-- Expectation under `gaussianPosteriorMeasure μ α σ x` expressed as a normalized ratio of
`μ`-integrals. -/
theorem integral_gaussianPosteriorMeasure_eq_div (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → F) :
    ∫ x₀, f x₀ ∂(gaussianPosteriorMeasure μ α σ x) =
      (gaussianMarginalDensity μ α σ x)⁻¹ •
        ∫ x₀, gaussianKernelPDF α σ x x₀ • f x₀ ∂μ := by
  have hp := gaussianMarginalDensity_pos μ α hσ x
  rw [gaussianPosteriorMeasure_eq_withDensity μ α hσ x,
    TauCeti.Probability.integral_withDensity_ofReal
      ((continuous_gaussianKernelPDF_right α σ x).measurable.const_mul _).aemeasurable
      (ae_of_all μ fun x₀ ↦ mul_nonneg (inv_nonneg.mpr hp.le)
        (gaussianKernelPDF_nonneg α σ x x₀))]
  simp_rw [mul_smul, integral_smul]

/-- Integrability equivalence for `gaussianPosteriorMeasure μ α σ x`. -/
theorem integrable_gaussianPosteriorMeasure_iff (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → F) :
    Integrable f (gaussianPosteriorMeasure μ α σ x) ↔
      Integrable (fun x₀ ↦ gaussianKernelPDF α σ x x₀ • f x₀) μ := by
  have hp := gaussianMarginalDensity_pos μ α hσ x
  rw [gaussianPosteriorMeasure_eq_withDensity μ α hσ x,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      ((continuous_gaussianKernelPDF_right α σ x).measurable.const_mul _).aemeasurable
      (ae_of_all μ fun x₀ ↦ mul_nonneg (inv_nonneg.mpr hp.le)
        (gaussianKernelPDF_nonneg α σ x x₀))]
  simp_rw [mul_smul]; exact integrable_smul_iff (inv_ne_zero hp.ne') _

private lemma r_pow_mul_exp_neg_sq_div_two_le (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ m * Real.exp (-r ^ 2 / 2) ≤ 1 + (2 : ℝ) ^ m * (m.factorial : ℝ) := by
  have hpow : r ^ m ≤ 1 + (r ^ 2) ^ m := by
    rcases le_or_gt r 1 with hr1 | hr1
    · linarith [pow_le_one₀ (n := m) hr hr1, pow_nonneg (sq_nonneg r) m]
    · exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_left₀ hr (by nlinarith) m)
  have hfac := Real.pow_div_factorial_le_exp (r ^ 2 / 2) (by positivity) m
  rw [div_pow, div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos), div_le_iff₀ (by positivity)] at hfac
  have hcomb : r ^ m ≤ (1 + (2 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp (r ^ 2 / 2) := by
    have h1 : 1 ≤ Real.exp (r ^ 2 / 2) := Real.one_le_exp (by positivity)
    linarith
  calc r ^ m * Real.exp (-r ^ 2 / 2)
      ≤ ((1 + (2 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp (r ^ 2 / 2)) * Real.exp (-r ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
    _ = 1 + (2 : ℝ) ^ m * (m.factorial : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, show r ^ 2 / 2 + -r ^ 2 / 2 = 0 by ring,
          Real.exp_zero, mul_one]

/-- Every polynomial moment `‖x₀‖ ^ k` is integrable under `gaussianPosteriorMeasure μ α σ x`
whenever `α ≠ 0` and `σ ≠ 0`. -/
theorem integrable_norm_pow_gaussianPosteriorMeasure (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ ι) (k : ℕ) :
    Integrable (fun x₀ ↦ ‖x₀‖ ^ k) (gaussianPosteriorMeasure μ α σ x) := by
  rw [integrable_gaussianPosteriorMeasure_iff μ α hσ x]
  let c : ℝ := (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2)
  let M : ℝ := c * (|α|⁻¹ * (2 * ‖x‖ + |σ|)) ^ k *
    ((2 : ℝ) ^ k * (1 + (2 : ℝ) ^ k * (k.factorial : ℝ)))
  refine (integrable_const M).mono'
    ((continuous_gaussianKernelPDF_right α σ x).smul (continuous_norm.pow k)).aestronglyMeasurable
    (ae_of_all μ fun x₀ ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg
    (mul_nonneg (gaussianKernelPDF_nonneg α σ x x₀) (pow_nonneg (norm_nonneg x₀) k))]
  let r : ℝ := ‖x - α • x₀‖ / |σ|
  have hr_nn : 0 ≤ r := div_nonneg (norm_nonneg _) (abs_nonneg σ)
  have hx₀_le : ‖x₀‖ ≤ |α|⁻¹ * (2 * ‖x‖ + |σ|) * (1 + r) := by
    have htri : |α| * ‖x₀‖ ≤ ‖x‖ + ‖x - α • x₀‖ := by
      rw [← Real.norm_eq_abs, ← norm_smul]
      calc ‖α • x₀‖ = ‖x - (x - α • x₀)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - α • x₀‖ := norm_sub_le _ _
    have hnorm : ‖x - α • x₀‖ = |σ| * r := by simp only [r]; field_simp [abs_ne_zero.mpr hσ]
    have h1 : ‖x‖ + |σ| * r ≤ (2 * ‖x‖ + |σ|) * (1 + r) := by
      nlinarith [norm_nonneg x, abs_nonneg σ]
    have h2 : |α| * ‖x₀‖ ≤ (2 * ‖x‖ + |σ|) * (1 + r) := by linarith
    calc ‖x₀‖ = |α|⁻¹ * (|α| * ‖x₀‖) := by field_simp [abs_ne_zero.mpr hα]
      _ ≤ |α|⁻¹ * ((2 * ‖x‖ + |σ|) * (1 + r)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = |α|⁻¹ * (2 * ‖x‖ + |σ|) * (1 + r) := by ring
  have hpow : ‖x₀‖ ^ k ≤ (|α|⁻¹ * (2 * ‖x‖ + |σ|)) ^ k * (1 + r) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg x₀) hx₀_le k
  have h1r : (1 + r) ^ k * Real.exp (-r ^ 2 / 2) ≤
      (2 : ℝ) ^ k * (1 + (2 : ℝ) ^ k * (k.factorial : ℝ)) := by
    rcases le_or_gt r 1 with hr1 | hr1
    · have hexp1 : Real.exp (-r ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r)) (by positivity))
      calc (1 + r) ^ k * Real.exp (-r ^ 2 / 2)
          ≤ (2 : ℝ) ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k)
              hexp1 (Real.exp_pos _).le (by positivity)
        _ ≤ (2 : ℝ) ^ k * (1 + (2 : ℝ) ^ k * (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · have h1r2 : (1 + r) ^ k ≤ (2 : ℝ) ^ k * r ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
      calc (1 + r) ^ k * Real.exp (-r ^ 2 / 2)
          ≤ (2 : ℝ) ^ k * (r ^ k * Real.exp (-r ^ 2 / 2)) := by
            nlinarith [Real.exp_pos (-r ^ 2 / 2)]
        _ ≤ (2 : ℝ) ^ k * (1 + (2 : ℝ) ^ k * (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (r_pow_mul_exp_neg_sq_div_two_le k hr_nn) (by positivity)
  rw [gaussianKernelPDF_eq_of_ne_zero α hσ, show -‖x - α • x₀‖ ^ 2 / (2 * σ ^ 2) = -r ^ 2 / 2 by
    simp only [r, div_pow, sq_abs]; ring]
  calc c * Real.exp (-r ^ 2 / 2) * ‖x₀‖ ^ k
      ≤ c * Real.exp (-r ^ 2 / 2) * ((|α|⁻¹ * (2 * ‖x‖ + |σ|)) ^ k * (1 + r) ^ k) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = c * (|α|⁻¹ * (2 * ‖x‖ + |σ|)) ^ k * ((1 + r) ^ k * Real.exp (-r ^ 2 / 2)) := by ring
    _ ≤ M := mul_le_mul_of_nonneg_left h1r (by positivity)

/-- The identity map is `L²`-integrable under `gaussianPosteriorMeasure μ α σ x`
for `α ≠ 0` and `σ ≠ 0`. -/
theorem memLp_two_id_gaussianPosteriorMeasure (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
      (gaussianPosteriorMeasure μ α σ x) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  exact integrable_norm_pow_gaussianPosteriorMeasure μ hα hσ x 2

/-- Posterior Markov kernel sending `x` to `gaussianPosteriorMeasure μ α σ x` when `σ ≠ 0`
and `Kernel.id` when `σ = 0`. -/
def gaussianPosteriorKernel (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (α σ : ℝ) : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  if hσ : σ = 0 then Kernel.id
  else
    ⟨gaussianPosteriorMeasure μ α σ, by
      have hm_k : Measurable (Function.uncurry fun x x₀ : EuclideanSpace ℝ ι ↦
          ENNReal.ofReal (gaussianKernelPDF α σ x x₀)) :=
        (measurable_gaussianKernelPDF_uncurry α σ).ennreal_ofReal
      have heq : (fun x ↦ ENNReal.ofReal (gaussianMarginalDensity μ α σ x)) =
          fun x ↦ ∫⁻ x₀, ENNReal.ofReal (gaussianKernelPDF α σ x x₀) ∂μ := by
        ext x; rw [gaussianMarginalDensity, ofReal_integral_eq_lintegral_ofReal
          (integrable_gaussianKernelPDF_right μ α hσ x)
          (ae_of_all μ fun x₀ ↦ gaussianKernelPDF_nonneg α σ x x₀)]
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have hcoe : (fun x ↦ (gaussianPosteriorMeasure μ α σ x) s) = fun x ↦
          (ENNReal.ofReal (gaussianMarginalDensity μ α σ x))⁻¹ *
            ∫⁻ x₀, ENNReal.ofReal (gaussianKernelPDF α σ x x₀) ∂(μ.restrict s) := by
        ext x; rw [gaussianPosteriorMeasure, smul_apply, withDensity_apply _ hs, smul_eq_mul]
      rw [hcoe]; exact (heq ▸ hm_k.lintegral_prod_right').inv.mul hm_k.lintegral_prod_right'⟩

/-- Evaluation of `gaussianPosteriorKernel` when `σ ≠ 0`. -/
@[simp]
theorem gaussianPosteriorKernel_apply_of_ne_zero (μ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    gaussianPosteriorKernel μ α σ x = gaussianPosteriorMeasure μ α σ x := by
  simp [gaussianPosteriorKernel, hσ]

/-- `gaussianPosteriorKernel μ α σ` is a Markov kernel whenever `μ` is a probability measure. -/
instance isMarkovKernel_gaussianPosteriorKernel (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α σ : ℝ) :
    IsMarkovKernel (gaussianPosteriorKernel μ α σ) := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [show gaussianPosteriorKernel μ α 0 = Kernel.id by simp [gaussianPosteriorKernel]]
    infer_instance
  · refine ⟨fun x ↦ ?_⟩
    rw [gaussianPosteriorKernel_apply_of_ne_zero μ α hσ x]
    exact isProbabilityMeasure_gaussianPosteriorMeasure μ α hσ x

/-- Disintegration identity
`(μ.bind (forwardGaussianKernel α σ)) ⊗ₘ gaussianPosteriorKernel μ α σ =
(μ ⊗ₘ forwardGaussianKernelK α σ).map Prod.swap` for `σ ≠ 0`. -/
theorem compProd_bind_forwardGaussianKernel_eq (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (μ.bind (forwardGaussianKernel α σ)) ⊗ₘ (gaussianPosteriorKernel μ α σ) =
      (μ ⊗ₘ forwardGaussianKernelK α σ).map Prod.swap := by
  have hsnd : (μ ⊗ₘ forwardGaussianKernelK α σ).snd = μ.bind (forwardGaussianKernel α σ) := by
    rw [Measure.snd_compProd]; rfl
  have _ : IsProbabilityMeasure (μ.bind (forwardGaussianKernel α σ)) := by
    rw [← hsnd]; infer_instance
  refine Measure.ext fun A hA ↦ ?_
  have hm_k : Measurable (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (gaussianKernelPDF α σ q.1 q.2)) :=
    (measurable_gaussianKernelPDF_uncurry α σ).ennreal_ofReal
  have hm_d : Measurable (fun x : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (gaussianMarginalDensity μ α σ x)) :=
    (measurable_gaussianMarginalDensity μ α hσ).ennreal_ofReal
  have hlhs :
      ((μ.bind (forwardGaussianKernel α σ)) ⊗ₘ (gaussianPosteriorKernel μ α σ)) A =
        ∫⁻ q, A.indicator (fun q ↦ ENNReal.ofReal (gaussianKernelPDF α σ q.1 q.2)) q
          ∂(volume.prod μ) := by
    rw [Measure.compProd_apply hA, bind_forwardGaussianKernel_eq_withDensity μ α hσ,
      lintegral_withDensity_eq_lintegral_mul _ hm_d (Kernel.measurable_kernel_prodMk_left hA),
      lintegral_prod _ (hm_k.indicator hA).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hsl : MeasurableSet (Prod.mk x ⁻¹' A) :=
      hA.preimage (measurable_const.prodMk measurable_id)
    dsimp only [Pi.mul_apply]
    rw [gaussianPosteriorKernel_apply_of_ne_zero μ α hσ x,
      gaussianPosteriorMeasure_eq_withDensity μ α hσ x, withDensity_apply _ hsl,
      ← lintegral_indicator hsl, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun x₀ ↦ ?_
    by_cases hmem : (x, x₀) ∈ A
    · have hx₀ : x₀ ∈ Prod.mk x ⁻¹' A := hmem
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hx₀,
        ← ENNReal.ofReal_mul (gaussianMarginalDensity_nonneg μ α σ x)]
      congr 1; field_simp [(gaussianMarginalDensity_pos μ α hσ x).ne']
    · have hx₀ : x₀ ∉ Prod.mk x ⁻¹' A := hmem
      simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hx₀]
  have hrhs :
      ((μ ⊗ₘ forwardGaussianKernelK α σ).map Prod.swap) A =
        ∫⁻ q, A.indicator (fun q ↦ ENNReal.ofReal (gaussianKernelPDF α σ q.1 q.2)) q
          ∂(volume.prod μ) := by
    rw [Measure.map_apply measurable_swap hA, Measure.compProd_apply (hA.preimage measurable_swap),
      lintegral_prod_symm' _ (hm_k.indicator hA)]
    refine lintegral_congr fun x₀ ↦ ?_
    let B : Set (EuclideanSpace ℝ ι) := (fun x ↦ (x, x₀)) ⁻¹' A
    have hB : MeasurableSet B := hA.preimage (measurable_id.prodMk measurable_const)
    rw [show Prod.mk x₀ ⁻¹' (Prod.swap ⁻¹' A) = B from rfl, forwardGaussianKernelK_apply,
      forwardGaussianKernel_eq_withDensity α hσ x₀, withDensity_apply _ hB,
      ← lintegral_indicator hB]
    refine lintegral_congr fun x ↦ ?_
    by_cases hmem : (x, x₀) ∈ A
    · have hx : x ∈ B := hmem; simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hx]
    · have hx : x ∉ B := hmem; simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hx]
  exact hlhs.trans hrhs.symm

/-- Regular conditional distribution identification: `condDistrib Prod.fst Prod.snd` under
`μ ⊗ₘ forwardGaussianKernelK α σ` agrees almost everywhere under
`μ.bind (forwardGaussianKernel α σ)` with `gaussianPosteriorKernel μ α σ`. -/
theorem condDistrib_fst_forwardGaussian_ae_eq (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    condDistrib Prod.fst Prod.snd (μ ⊗ₘ forwardGaussianKernelK α σ) =ᵐ[
      μ.bind (forwardGaussianKernel α σ)] gaussianPosteriorKernel μ α σ := by
  have hsnd : (μ ⊗ₘ forwardGaussianKernelK α σ).map Prod.snd =
      μ.bind (forwardGaussianKernel α σ) := by
    change (μ ⊗ₘ forwardGaussianKernelK α σ).snd = _
    rw [Measure.snd_compProd]; rfl
  rw [← hsnd]
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := μ ⊗ₘ forwardGaussianKernelK α σ) measurable_snd measurable_fst ?_
  change (μ ⊗ₘ forwardGaussianKernelK α σ).map Prod.swap = _
  rw [hsnd]; exact (compProd_bind_forwardGaussianKernel_eq μ α hσ).symm

end GaussianKernelAndPosterior

section TweedieIdentities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma neg_inv_sq_smul_sub (α σ : ℝ) (x x₀ : EuclideanSpace ℝ ι) :
    -(σ ^ 2)⁻¹ • (x - α • x₀) = -(σ ^ 2)⁻¹ • x + (α / σ ^ 2) • x₀ := by
  rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul, show -(-(σ ^ 2)⁻¹ * α) = α / σ ^ 2 by ring]

private lemma continuous_kernelGrad (α σ : ℝ) (x : EuclideanSpace ℝ ι) :
    Continuous fun x₀ : EuclideanSpace ℝ ι ↦
      gaussianKernelPDF α σ x x₀ • (-(σ ^ 2)⁻¹ • (x - α • x₀)) := by
  have hk := continuous_gaussianKernelPDF_right (ι := ι) α σ x
  fun_prop

/-- Pointwise spatial gradient of `y ↦ gaussianKernelPDF α σ y x₀` for `σ ≠ 0`. -/
theorem hasGradientAt_gaussianKernelPDF_left (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (x x₀ : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ gaussianKernelPDF α σ y x₀)
      (gaussianKernelPDF α σ x x₀ • (-(σ ^ 2)⁻¹ • (x - α • x₀))) x := by
  let c : ℝ := (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2)
  let q : EuclideanSpace ℝ ι → ℝ := fun y ↦ -(2 * σ ^ 2)⁻¹ * ‖y - α • x₀‖ ^ 2
  have hnorm := (TauCeti.hasGradientAt_norm_sq_sub (α • x₀) x).hasFDerivAt
  have hq : HasGradientAt q (-(σ ^ 2)⁻¹ • (x - α • x₀)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hnorm.const_mul (-(2 * σ ^ 2)⁻¹)).congr_fderiv ?_
    ext z; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, toDual_apply_apply,
      real_inner_smul_left]; field_simp [hσ]
  have hexp := ((Real.hasDerivAt_exp (q x)).comp_hasGradientAt hq).hasFDerivAt
  have hscaled : HasGradientAt (fun y ↦ c * Real.exp (q y))
      (gaussianKernelPDF α σ x x₀ • (-(σ ^ 2)⁻¹ • (x - α • x₀))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hexp.const_mul c).congr_fderiv ?_
    ext z; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, toDual_apply_apply,
      real_inner_smul_left, gaussianKernelPDF_eq_of_ne_zero α hσ, q, c, neg_mul,
      ← div_eq_inv_mul, neg_div]; ring
  rw [show (fun y ↦ gaussianKernelPDF α σ y x₀) = fun y ↦ c * Real.exp (q y) by
    ext y; rw [gaussianKernelPDF_eq_of_ne_zero α hσ]; simp only [c, q, neg_mul, ← div_eq_inv_mul,
      neg_div]]
  exact hscaled

/-- Uniform global norm bound on the spatial gradient of `gaussianKernelPDF α σ · x₀`
for `σ ≠ 0`. -/
theorem norm_gaussianKernelPDF_gradient_le (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (y x₀ : EuclideanSpace ℝ ι) :
    ‖gaussianKernelPDF α σ y x₀ • (-(σ ^ 2)⁻¹ • (y - α • x₀))‖ ≤
      (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) * |σ|⁻¹ := by
  let r : ℝ := ‖y - α • x₀‖ / |σ|
  have hr_exp : r * Real.exp (-r ^ 2 / 2) ≤ 1 := by
    have hpoly : r ≤ 1 + r ^ 2 / 2 := by nlinarith [sq_nonneg (r - 1)]
    calc r * Real.exp (-r ^ 2 / 2)
        ≤ Real.exp (r ^ 2 / 2) * Real.exp (-r ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (hpoly.trans (by linarith [Real.add_one_le_exp (r ^ 2 / 2)]))
            (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show r ^ 2 / 2 + -r ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hnorm :
      ‖gaussianKernelPDF α σ y x₀ • (-(σ ^ 2)⁻¹ • (y - α • x₀))‖ =
        (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) * |σ|⁻¹ * (r * Real.exp (-r ^ 2 / 2)) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (gaussianKernelPDF_nonneg α σ y x₀), norm_neg,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg σ)), gaussianKernelPDF_eq_of_ne_zero α hσ,
      show -‖y - α • x₀‖ ^ 2 / (2 * σ ^ 2) = -r ^ 2 / 2 by simp only [r, div_pow, sq_abs]; ring]
    simp only [r]; rw [← sq_abs σ]; field_simp [abs_ne_zero.mpr hσ]
  rw [hnorm]; exact mul_le_of_le_one_right (by positivity) hr_exp

/-- Differentiability under the integral sign for `gaussianMarginalDensity μ α σ` (`σ ≠ 0`),
with no moment assumptions on the prior `μ`. -/
theorem hasGradientAt_gaussianMarginalDensity (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (gaussianMarginalDensity μ α σ)
      (∫ x₀, gaussianKernelPDF α σ x x₀ • (-(σ ^ 2)⁻¹ • (x - α • x₀)) ∂μ) x := by
  let E := EuclideanSpace ℝ ι
  let L : E →L[ℝ] StrongDual ℝ E := (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  let v : E → E → E := fun y x₀ ↦ gaussianKernelPDF α σ y x₀ • (-(σ ^ 2)⁻¹ • (y - α • x₀))
  let C : ℝ := (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) * |σ|⁻¹
  have hv_int : Integrable (fun x₀ ↦ v x x₀) μ :=
    (integrable_const C).mono' (continuous_kernelGrad α σ x).aestronglyMeasurable
      (ae_of_all μ fun x₀ ↦ norm_gaussianKernelPDF_gradient_le α hσ x x₀)
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Filter.Eventually.of_forall fun y ↦
      (continuous_gaussianKernelPDF_right α σ y).aestronglyMeasurable)
    (integrable_gaussianKernelPDF_right μ α hσ x)
    (L.continuous.comp (continuous_kernelGrad α σ x)).aestronglyMeasurable
    (ae_of_all μ fun x₀ y _ ↦ by
      change ‖(toDual ℝ E) (v y x₀)‖ ≤ C; rw [LinearIsometryEquiv.norm_map]
      exact norm_gaussianKernelPDF_gradient_le α hσ y x₀)
    (integrable_const C)
    (ae_of_all μ fun x₀ y _ ↦ (hasGradientAt_gaussianKernelPDF_left α hσ y x₀).hasFDerivAt)
  rw [hasGradientAt_iff_hasFDerivAt,
    show (toDual ℝ E) (∫ x₀, v x x₀ ∂μ) = ∫ x₀, L (v x x₀) ∂μ from
      (L.integral_comp_comm hv_int).symm]
  exact hfderiv

/-- Log-density differentiability for `gaussianMarginalDensity μ α σ` at every `x` for `σ ≠ 0`. -/
theorem hasGradientAt_log_gaussianMarginalDensity (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ Real.log (gaussianMarginalDensity μ α σ y))
      ((gaussianMarginalDensity μ α σ x)⁻¹ •
        ∫ x₀, gaussianKernelPDF α σ x x₀ • (-(σ ^ 2)⁻¹ • (x - α • x₀)) ∂μ) x :=
  (Real.hasDerivAt_log (gaussianMarginalDensity_pos μ α hσ x).ne').comp_hasGradientAt
    (hasGradientAt_gaussianMarginalDensity μ α hσ x)

/-- Bochner integrability of the identity under `gaussianPosteriorMeasure μ α σ x`
for `α ≠ 0` and `σ ≠ 0`. -/
theorem integrable_id_gaussianPosteriorMeasure (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    Integrable (fun x₀ : EuclideanSpace ℝ ι ↦ x₀) (gaussianPosteriorMeasure μ α σ x) := by
  refine (integrable_norm_pow_gaussianPosteriorMeasure μ hα hσ x 1).mono'
    measurable_id.aestronglyMeasurable ?_
  filter_upwards with x₀; simp

/-- **Tweedie's formula for the posterior mean**:
$\mathbb{E}[\bm{x}_0 \mid \bm{x}] =
\alpha^{-1}(\bm{x} + \sigma^2 \nabla_{\bm{x}} \log p(\bm{x}))$. -/
theorem tweedie_mean_eq (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x) =
      α⁻¹ • (x + σ ^ 2 • ∇ (fun y ↦ Real.log (gaussianMarginalDensity μ α σ y)) x) := by
  let ν := gaussianPosteriorMeasure μ α σ x
  have hprob := isProbabilityMeasure_gaussianPosteriorMeasure μ α hσ x
  have hint := integrable_id_gaussianPosteriorMeasure μ hα hσ x
  have hsmul : Integrable (fun x₀ : EuclideanSpace ℝ ι ↦ (α / σ ^ 2) • x₀) ν :=
    hint.smul (α / σ ^ 2)
  have hscore : ∇ (fun y ↦ Real.log (gaussianMarginalDensity μ α σ y)) x =
      -(σ ^ 2)⁻¹ • x + (α / σ ^ 2) • ∫ x₀, x₀ ∂ν := by
    rw [(hasGradientAt_log_gaussianMarginalDensity μ α hσ x).gradient,
      ← integral_gaussianPosteriorMeasure_eq_div μ α hσ x,
      show (fun x₀ : EuclideanSpace ℝ ι ↦ -(σ ^ 2)⁻¹ • (x - α • x₀)) =
        fun x₀ ↦ -(σ ^ 2)⁻¹ • x + (α / σ ^ 2) • x₀ from
        funext fun x₀ ↦ neg_inv_sq_smul_sub α σ x x₀,
      integral_add (integrable_const (-(σ ^ 2)⁻¹ • x)) hsmul,
      integral_const, probReal_univ, one_smul, integral_smul]
  rw [hscore, smul_add, smul_smul, smul_add, smul_smul, smul_smul,
    show α⁻¹ * σ ^ 2 * -(σ ^ 2)⁻¹ = -(α⁻¹) by field_simp [hα, hσ],
    show α⁻¹ * σ ^ 2 * (α / σ ^ 2) = 1 by field_simp [hα, hσ],
    neg_smul, one_smul, add_neg_cancel_left]

/-- Almost-everywhere Tweedie posterior mean formula in terms of Mathlib's `condDistrib`. -/
theorem tweedie_condDistrib_mean_ae_eq (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0) :
    (fun x ↦ ∫ x₀, x₀ ∂(condDistrib Prod.fst Prod.snd
        (μ ⊗ₘ forwardGaussianKernelK α σ) x)) =ᵐ[μ.bind (forwardGaussianKernel α σ)]
      fun x ↦ α⁻¹ • (x + σ ^ 2 • ∇ (fun y ↦ Real.log (gaussianMarginalDensity μ α σ y)) x) := by
  filter_upwards [condDistrib_fst_forwardGaussian_ae_eq μ α hσ] with x hx
  rw [hx, gaussianPosteriorKernel_apply_of_ne_zero μ α hσ x, tweedie_mean_eq μ hα hσ x]

/-- Pointwise Hessian integrand of `y ↦ gaussianKernelPDF α σ y x₀`. -/
def gaussianKernelHessian (α σ : ℝ) (y x₀ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  let v₁ : EuclideanSpace ℝ ι := -(σ ^ 2)⁻¹ • (y - α • x₀)
  (-(σ ^ 2)⁻¹ * gaussianKernelPDF α σ y x₀) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
    (innerSL ℝ (gaussianKernelPDF α σ y x₀ • v₁)).smulRight v₁

/-- Defining equation for `gaussianKernelHessian`. -/
theorem gaussianKernelHessian_def (α σ : ℝ) (y x₀ : EuclideanSpace ℝ ι) :
    gaussianKernelHessian α σ y x₀ =
      (-(σ ^ 2)⁻¹ * gaussianKernelPDF α σ y x₀) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
        (innerSL ℝ (gaussianKernelPDF α σ y x₀ • (-(σ ^ 2)⁻¹ • (y - α • x₀)))).smulRight
          (-(σ ^ 2)⁻¹ • (y - α • x₀)) := by unfold gaussianKernelHessian; rfl

private lemma hasFDerivAt_gaussianKernelPDF_gradient (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (x x₀ : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y ↦ gaussianKernelPDF α σ y x₀ • (-(σ ^ 2)⁻¹ • (y - α • x₀)))
      (gaussianKernelHessian α σ x x₀) x := by
  let E := EuclideanSpace ℝ ι
  let v₁ : E → E := fun y ↦ -(σ ^ 2)⁻¹ • (y - α • x₀)
  have hk : HasFDerivAt (fun y ↦ gaussianKernelPDF α σ y x₀)
      (innerSL ℝ (gaussianKernelPDF α σ x x₀ • v₁ x)) x :=
    (hasGradientAt_gaussianKernelPDF_left α hσ x x₀).hasFDerivAt.congr_fderiv (by ext z; simp [v₁])
  have hv : HasFDerivAt v₁ (-(σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E) x := by
    have hfun : v₁ = fun y : E ↦ -(σ ^ 2)⁻¹ • y + (σ ^ 2)⁻¹ • (α • x₀) := by
      funext y; dsimp only [v₁]; rw [smul_sub, sub_eq_add_neg, neg_smul, neg_smul, neg_neg]
    rw [hfun]; exact ((hasFDerivAt_id x).const_smul (-(σ ^ 2)⁻¹)).add_const _
  refine (hk.smul hv).congr_fderiv ?_
  ext1 z; dsimp only [E]
  simp only [gaussianKernelHessian_def, v₁, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_smul, mul_comm]

private lemma norm_gaussianKernelHessian_le (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (y x₀ : EuclideanSpace ℝ ι) :
    ‖gaussianKernelHessian α σ y x₀‖ ≤
      10 * (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) * (σ ^ 2)⁻¹ := by
  let E := EuclideanSpace ℝ ι
  let c : ℝ := (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2)
  let v₁ : E := -(σ ^ 2)⁻¹ • (y - α • x₀)
  let g₁ : E := gaussianKernelPDF α σ y x₀ • v₁
  let r : ℝ := ‖y - α • x₀‖ / |σ|
  have hr_nn : 0 ≤ r := div_nonneg (norm_nonneg (y - α • x₀)) (abs_nonneg σ)
  have h1 : ‖(-(σ ^ 2)⁻¹ * gaussianKernelPDF α σ y x₀) • ContinuousLinearMap.id ℝ E‖ ≤
      c * (σ ^ 2)⁻¹ := by
    refine (norm_smul_le _ _).trans ?_
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg σ)),
      Real.norm_of_nonneg (gaussianKernelPDF_nonneg α σ y x₀)]
    calc (σ ^ 2)⁻¹ * gaussianKernelPDF α σ y x₀ * ‖ContinuousLinearMap.id ℝ E‖
        ≤ ((σ ^ 2)⁻¹ * c) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
            (gaussianKernelPDF_le α hσ y x₀) (by positivity))
            ContinuousLinearMap.norm_id_le (norm_nonneg _) (by positivity)
      _ = c * (σ ^ 2)⁻¹ := by ring
  have h2 : ‖(innerSL ℝ g₁).smulRight v₁‖ ≤ 9 * c * (σ ^ 2)⁻¹ := by
    have hsmul_r : ‖(innerSL ℝ g₁).smulRight v₁‖ ≤ ‖g₁‖ * ‖v₁‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, innerSL_apply_apply]
        calc ‖⟪g₁, w⟫_ℝ‖ * ‖v₁‖ ≤ (‖g₁‖ * ‖w‖) * ‖v₁‖ :=
              mul_le_mul_of_nonneg_right (norm_inner_le_norm g₁ w) (norm_nonneg v₁)
          _ = ‖g₁‖ * ‖v₁‖ * ‖w‖ := by ring
    have hv : ‖v₁‖ = |σ|⁻¹ * r := by
      simp only [v₁, r, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg σ))]
      rw [← sq_abs σ]; field_simp [abs_ne_zero.mpr hσ]
    have hgv : ‖g₁‖ * ‖v₁‖ = c * (σ ^ 2)⁻¹ * (r ^ 2 * Real.exp (-r ^ 2 / 2)) := by
      rw [norm_smul, Real.norm_of_nonneg (gaussianKernelPDF_nonneg α σ y x₀),
        gaussianKernelPDF_eq_of_ne_zero α hσ, hv,
        show -‖y - α • x₀‖ ^ 2 / (2 * σ ^ 2) = -r ^ 2 / 2 by simp only [r, div_pow, sq_abs]; ring,
        show c * Real.exp (-r ^ 2 / 2) * (|σ|⁻¹ * r) * (|σ|⁻¹ * r) =
          c * (|σ|⁻¹ * |σ|⁻¹) * (r ^ 2 * Real.exp (-r ^ 2 / 2)) by ring,
        show |σ|⁻¹ * |σ|⁻¹ = (σ ^ 2)⁻¹ by rw [← sq_abs σ]; field_simp [abs_ne_zero.mpr hσ]]
    have hr2 := r_pow_mul_exp_neg_sq_div_two_le 2 hr_nn
    norm_num at hr2
    rw [hgv] at hsmul_r
    linarith [mul_le_mul_of_nonneg_left hr2 (show 0 ≤ c * (σ ^ 2)⁻¹ by positivity)]
  rw [gaussianKernelHessian_def]
  exact (norm_add_le _ _).trans (by linarith)

/-- Fréchet differentiability of `∇ (gaussianMarginalDensity μ α σ)` for `σ ≠ 0`. -/
theorem hasFDerivAt_gradient_gaussianMarginalDensity (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (∇ (gaussianMarginalDensity μ α σ))
      (∫ x₀, gaussianKernelHessian α σ x x₀ ∂μ) x := by
  let C : ℝ := 10 * (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) * (σ ^ 2)⁻¹
  have hk := continuous_gaussianKernelPDF_right (ι := ι) α σ x
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Filter.Eventually.of_forall fun y ↦ (continuous_kernelGrad α σ y).aestronglyMeasurable)
    ((integrable_const ((2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) * |σ|⁻¹)).mono'
      (continuous_kernelGrad α σ x).aestronglyMeasurable
      (ae_of_all μ fun x₀ ↦ norm_gaussianKernelPDF_gradient_le α hσ x x₀))
    (by simp_rw [gaussianKernelHessian_def]; fun_prop :
      Continuous fun x₀ ↦ gaussianKernelHessian α σ x x₀).aestronglyMeasurable
    (ae_of_all μ fun x₀ y _ ↦ norm_gaussianKernelHessian_le α hσ y x₀)
    (integrable_const C)
    (ae_of_all μ fun x₀ y _ ↦ hasFDerivAt_gaussianKernelPDF_gradient α hσ y x₀)
  rw [show ∇ (gaussianMarginalDensity μ α σ) =
      fun y ↦ ∫ x₀, gaussianKernelPDF α σ y x₀ • (-(σ ^ 2)⁻¹ • (y - α • x₀)) ∂μ from
    funext fun y ↦ (hasGradientAt_gaussianMarginalDensity μ α hσ y).gradient]
  exact hfderiv

/-- Fréchet differentiability of `y ↦ ∇ (Real.log ∘ gaussianMarginalDensity μ α σ) y`
for `σ ≠ 0`. -/
theorem hasFDerivAt_gradient_log_gaussianMarginalDensity (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y ↦ ∇ (fun z ↦ Real.log (gaussianMarginalDensity μ α σ z)) y)
      ((gaussianMarginalDensity μ α σ x)⁻¹ • (∫ x₀, gaussianKernelHessian α σ x x₀ ∂μ) +
        (-(gaussianMarginalDensity μ α σ x ^ 2)⁻¹ •
          innerSL ℝ (∇ (gaussianMarginalDensity μ α σ) x)).smulRight
            (∇ (gaussianMarginalDensity μ α σ) x)) x := by
  let p := gaussianMarginalDensity μ α σ
  have hp : HasFDerivAt p (innerSL ℝ (∇ p x)) x := by
    have hg := (hasGradientAt_gaussianMarginalDensity μ α hσ x).hasFDerivAt
    rw [← (hasGradientAt_gaussianMarginalDensity μ α hσ x).gradient] at hg
    exact hg.congr_fderiv (by ext z; simp [p])
  have hinv : HasFDerivAt (fun y ↦ (p y)⁻¹) (-(p x ^ 2)⁻¹ • innerSL ℝ (∇ p x)) x :=
    (hasDerivAt_inv (gaussianMarginalDensity_pos μ α hσ x).ne').comp_hasFDerivAt x hp
  rw [show (fun y ↦ ∇ (fun z ↦ Real.log (p z)) y) = fun y ↦ (p y)⁻¹ • ∇ p y from
    funext fun y ↦ by rw [(hasGradientAt_log_gaussianMarginalDensity μ α hσ y).gradient,
      (hasGradientAt_gaussianMarginalDensity μ α hσ y).gradient]]
  exact hinv.smul (hasFDerivAt_gradient_gaussianMarginalDensity μ α hσ x)

private lemma inner_gaussianKernelHessian (α σ : ℝ) (x x₀ u v : EuclideanSpace ℝ ι) :
    ⟪u, gaussianKernelHessian α σ x x₀ v⟫_ℝ = gaussianKernelPDF α σ x x₀ *
      (-(σ ^ 2)⁻¹ * ⟪u, v⟫_ℝ +
        ⟪u, -(σ ^ 2)⁻¹ • (x - α • x₀)⟫_ℝ * ⟪v, -(σ ^ 2)⁻¹ • (x - α • x₀)⟫_ℝ) := by
  rw [gaussianKernelHessian_def]
  simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Pi.smul_apply,
    inner_add_right, inner_smul_right, real_inner_smul_left, real_inner_comm (x - α • x₀) v]
  ring

private lemma inner_hessian_integral_eq (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x u v : EuclideanSpace ℝ ι) :
    (gaussianMarginalDensity μ α σ x)⁻¹ * ⟪u, (∫ x₀, gaussianKernelHessian α σ x x₀ ∂μ) v⟫_ℝ =
      -(σ ^ 2)⁻¹ * ⟪u, v⟫_ℝ +
        ∫ x₀, ⟪u, -(σ ^ 2)⁻¹ • (x - α • x₀)⟫_ℝ * ⟪v, -(σ ^ 2)⁻¹ • (x - α • x₀)⟫_ℝ
          ∂(gaussianPosteriorMeasure μ α σ x) := by
  let E := EuclideanSpace ℝ ι
  let ν := gaussianPosteriorMeasure μ α σ x
  let w : E → E := fun x₀ ↦ -(σ ^ 2)⁻¹ • (x - α • x₀)
  have hprob := isProbabilityMeasure_gaussianPosteriorMeasure μ α hσ x
  have hk := continuous_gaussianKernelPDF_right (ι := ι) α σ x
  have hint_hess : Integrable (fun x₀ ↦ gaussianKernelHessian α σ x x₀) μ :=
    (integrable_const (10 * (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2) * (σ ^ 2)⁻¹)).mono'
      (by simp_rw [gaussianKernelHessian_def]; fun_prop :
        Continuous fun x₀ ↦ gaussianKernelHessian α σ x x₀).aestronglyMeasurable
      (ae_of_all μ fun x₀ ↦ norm_gaussianKernelHessian_le α hσ x x₀)
  have happ : (∫ x₀, gaussianKernelHessian α σ x x₀ ∂μ) v =
      ∫ x₀, gaussianKernelHessian α σ x x₀ v ∂μ :=
    ((ContinuousLinearMap.apply ℝ E v).integral_comp_comm hint_hess).symm
  have hint_v : Integrable (fun x₀ ↦ gaussianKernelHessian α σ x x₀ v) μ :=
    (ContinuousLinearMap.apply ℝ E v).integrable_comp hint_hess
  have hinn : ⟪u, ∫ x₀, gaussianKernelHessian α σ x x₀ v ∂μ⟫_ℝ =
      ∫ x₀, ⟪u, gaussianKernelHessian α σ x x₀ v⟫_ℝ ∂μ :=
    ((innerSL ℝ u).integral_comp_comm hint_v).symm
  have hint_fn : (fun x₀ ↦ ⟪u, gaussianKernelHessian α σ x x₀ v⟫_ℝ) =
      fun x₀ ↦ gaussianKernelPDF α σ x x₀ •
        (-(σ ^ 2)⁻¹ * ⟪u, v⟫_ℝ +
          ⟪u, -(σ ^ 2)⁻¹ • (x - α • x₀)⟫_ℝ * ⟪v, -(σ ^ 2)⁻¹ • (x - α • x₀)⟫_ℝ) := by
    ext x₀; rw [inner_gaussianKernelHessian, smul_eq_mul]
  rw [happ, hinn, hint_fn, ← smul_eq_mul, ← integral_gaussianPosteriorMeasure_eq_div μ α hσ x]
  have hprod : Integrable (fun x₀ ↦ ⟪u, w x₀⟫_ℝ * ⟪v, w x₀⟫_ℝ) ν := by
    by_cases hα : α = 0
    · subst hα; rw [show w = fun _ ↦ -(σ ^ 2)⁻¹ • x by ext; simp [w]]; exact integrable_const _
    · have hmem_id : MemLp (fun x₀ : E ↦ x₀) 2 ν :=
        memLp_two_id_gaussianPosteriorMeasure μ hα hσ x
      have hw : MemLp w 2 ν := by
        rw [show w = fun x₀ ↦ -(σ ^ 2)⁻¹ • x + (α / σ ^ 2) • x₀ from
          funext fun x₀ ↦ neg_inv_sq_smul_sub α σ x x₀]
        exact (memLp_const (-(σ ^ 2)⁻¹ • x)).add (hmem_id.const_smul (α / σ ^ 2))
      exact ((innerSL ℝ u).comp_memLp' hw).integrable_mul ((innerSL ℝ v).comp_memLp' hw)
  rw [integral_add (integrable_const (-(σ ^ 2)⁻¹ * ⟪u, v⟫_ℝ)) hprod, integral_const,
    probReal_univ, one_smul]

/-- **Tweedie's formula for the posterior covariance bilinear form**:
`covarianceBilin (gaussianPosteriorMeasure μ α σ x) u v` equals `(σ ^ 2 / α ^ 2)` times
`⟪u, v⟫_ℝ + σ ^ 2 * ⟪u, TauCeti.hessianOperator (log ∘ gaussianMarginalDensity μ α σ) x v⟫_ℝ`. -/
theorem tweedie_covarianceBilin_eq (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0)
    (x u v : EuclideanSpace ℝ ι) :
    covarianceBilin (gaussianPosteriorMeasure μ α σ x) u v =
      (σ ^ 2 / α ^ 2) * (⟪u, v⟫_ℝ +
        σ ^ 2 * ⟪u, TauCeti.hessianOperator
          (fun z ↦ Real.log (gaussianMarginalDensity μ α σ z)) x v⟫_ℝ) := by
  let E := EuclideanSpace ℝ ι
  let ν := gaussianPosteriorMeasure μ α σ x
  let p := gaussianMarginalDensity μ α σ
  let f : E → ℝ := fun z ↦ Real.log (p z)
  let s : E := ∇ f x
  let m : E := ∫ x₀, x₀ ∂ν
  let w : E → E := fun x₀ ↦ -(σ ^ 2)⁻¹ • (x - α • x₀)
  have hprob := isProbabilityMeasure_gaussianPosteriorMeasure μ α hσ x
  have hint_id := integrable_id_gaussianPosteriorMeasure μ hα hσ x
  have hmem_id := memLp_two_id_gaussianPosteriorMeasure μ hα hσ x
  have hs_eq : s = (p x)⁻¹ • ∇ p x := by
    simp only [s, f]; rw [(hasGradientAt_log_gaussianMarginalDensity μ α hσ x).gradient,
      (hasGradientAt_gaussianMarginalDensity μ α hσ x).gradient]
  have hH_eq : TauCeti.hessianOperator f x =
      (p x)⁻¹ • (∫ x₀, gaussianKernelHessian α σ x x₀ ∂μ) +
        (-(p x ^ 2)⁻¹ • innerSL ℝ (∇ p x)).smulRight (∇ p x) :=
    (TauCeti.fderiv_gradient f x).symm.trans
      (hasFDerivAt_gradient_log_gaussianMarginalDensity μ α hσ x).fderiv
  have hH_inner : ⟪u, TauCeti.hessianOperator f x v⟫_ℝ = -(σ ^ 2)⁻¹ * ⟪u, v⟫_ℝ +
      (∫ x₀, ⟪u, w x₀⟫_ℝ * ⟪v, w x₀⟫_ℝ ∂ν - ⟪u, s⟫_ℝ * ⟪v, s⟫_ℝ) := by
    rw [hH_eq]
    simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, Pi.smul_apply, smul_eq_mul, inner_add_right, inner_smul_right]
    have ht2 : (-(p x ^ 2)⁻¹ * ⟪∇ p x, v⟫_ℝ) * ⟪u, ∇ p x⟫_ℝ = -(⟪u, s⟫_ℝ * ⟪v, s⟫_ℝ) := by
      rw [hs_eq, inner_smul_right, inner_smul_right, real_inner_comm (∇ p x) v]; ring
    rw [ht2, inner_hessian_integral_eq μ α hσ x u v]; ring
  have hw_sub : ∀ x₀, w x₀ = (α / σ ^ 2) • (x₀ - m) + s := fun x₀ ↦ by
    have hs_m : s = -(σ ^ 2)⁻¹ • x + (α / σ ^ 2) • m := by
      rw [show m = α⁻¹ • (x + σ ^ 2 • s) from tweedie_mean_eq μ hα hσ x, smul_smul,
        show (α / σ ^ 2) * α⁻¹ = (σ ^ 2)⁻¹ by field_simp [hα], smul_add, smul_smul,
        show (σ ^ 2)⁻¹ * σ ^ 2 = 1 by field_simp [hσ], one_smul]; module
    dsimp only [w]
    rw [neg_inv_sq_smul_sub α σ x x₀, hs_m, smul_sub]; abel
  have hcov_diff : ∫ x₀, ⟪u, w x₀⟫_ℝ * ⟪v, w x₀⟫_ℝ ∂ν - ⟪u, s⟫_ℝ * ⟪v, s⟫_ℝ =
      (α ^ 2 / σ ^ 4) * covarianceBilin ν u v := by
    have hsub : Integrable (fun x₀ : E ↦ x₀ - m) ν := hint_id.sub (integrable_const m)
    have hu_mem := (innerSL ℝ u).comp_memLp' (hmem_id.sub (memLp_const m))
    have hv_mem := (innerSL ℝ v).comp_memLp' (hmem_id.sub (memLp_const m))
    have hzm : ∫ x₀, x₀ - m ∂ν = 0 := by
      rw [integral_sub hint_id (integrable_const m), integral_const, probReal_univ,
        one_smul, sub_self]
    have hz : ∀ y : E, ∫ x₀, ⟪y, x₀ - m⟫_ℝ ∂ν = 0 := fun y ↦ by
      have h1 := (innerSL ℝ y).integral_comp_comm hsub
      simp only [innerSL_apply_apply] at h1; rw [h1, hzm, inner_zero_right]
    let f₁ : E → ℝ := fun x₀ ↦ (α / σ ^ 2) ^ 2 * (⟪u, x₀ - m⟫_ℝ * ⟪v, x₀ - m⟫_ℝ)
    let f₂ : E → ℝ := fun x₀ ↦ ((α / σ ^ 2) * ⟪v, s⟫_ℝ) * ⟪u, x₀ - m⟫_ℝ
    let f₃ : E → ℝ := fun x₀ ↦ ((α / σ ^ 2) * ⟪u, s⟫_ℝ) * ⟪v, x₀ - m⟫_ℝ
    let f₄ : E → ℝ := fun _ ↦ ⟪u, s⟫_ℝ * ⟪v, s⟫_ℝ
    have hf₁ : Integrable f₁ ν := (hu_mem.integrable_mul hv_mem).const_mul _
    have hf₂ : Integrable f₂ ν := (hu_mem.integrable one_le_two).const_mul _
    have hf₃ : Integrable f₃ ν := (hv_mem.integrable one_le_two).const_mul _
    have hf12 : Integrable (fun x₀ ↦ f₁ x₀ + f₂ x₀) ν := hf₁.add hf₂
    have hf123 : Integrable (fun x₀ ↦ (f₁ x₀ + f₂ x₀) + f₃ x₀) ν := hf12.add hf₃
    have hexpand : (fun x₀ ↦ ⟪u, w x₀⟫_ℝ * ⟪v, w x₀⟫_ℝ) =
        fun x₀ ↦ ((f₁ x₀ + f₂ x₀) + f₃ x₀) + f₄ x₀ := by
      funext x₀; dsimp only [f₁, f₂, f₃, f₄]
      rw [show ⟪u, w x₀⟫_ℝ = (α / σ ^ 2) * ⟪u, x₀ - m⟫_ℝ + ⟪u, s⟫_ℝ by
            rw [hw_sub x₀, inner_add_right, inner_smul_right],
          show ⟪v, w x₀⟫_ℝ = (α / σ ^ 2) * ⟪v, x₀ - m⟫_ℝ + ⟪v, s⟫_ℝ by
            rw [hw_sub x₀, inner_add_right, inner_smul_right]]
      ring
    rw [hexpand, integral_add hf123 (integrable_const _),
      integral_add hf12 hf₃, integral_add hf₁ hf₂]
    dsimp only [f₁, f₂, f₃, f₄]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul, hz u, hz v, mul_zero, mul_zero, add_zero, add_zero,
      add_sub_cancel_right, covarianceBilin_apply hmem_id u v]
    simp only [m, id_eq]; ring
  change covarianceBilin ν u v =
    (σ ^ 2 / α ^ 2) * (⟪u, v⟫_ℝ + σ ^ 2 * ⟪u, TauCeti.hessianOperator f x v⟫_ℝ)
  rw [hH_inner, hcov_diff]; field_simp [hα, hσ]; ring

/-- **Tweedie's formula for the posterior covariance matrix**:
$\mathbb{V}[\bm{x}_0 \mid \bm{x}] = \frac{\sigma^2}{\alpha^2}\left(\bm{I} + \sigma^2
\nabla_{\bm{x}}^2 \log p(\bm{x})\right)$. -/
theorem tweedie_covMatrix_eq (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (gaussianPosteriorMeasure μ α σ x) =
      (σ ^ 2 / α ^ 2) • (1 + σ ^ 2 •
        TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ)
          (fun z ↦ Real.log (gaussianMarginalDensity μ α σ z)) x) := by
  let ν := gaussianPosteriorMeasure μ α σ x
  let b := EuclideanSpace.basisFun ι ℝ
  let f := fun z ↦ Real.log (gaussianMarginalDensity μ α σ z)
  have hprob := isProbabilityMeasure_gaussianPosteriorMeasure μ α hσ x
  have hmem := memLp_two_id_gaussianPosteriorMeasure μ hα hσ x
  ext i j
  have hlhs : covarianceBilin ν (b i) (b j) = TauCeti.covMatrix ν i j := by
    rw [TauCeti.covarianceBilin_eq_covMatrix ν hmem (b i) (b j)]
    simp [b, PiLp.inner_apply, Matrix.toLpLin_apply]
  have hhess : TauCeti.hessianMatrix b f x i j =
      ⟪b i, TauCeti.hessianOperator f x (b j)⟫_ℝ := by
    rw [TauCeti.hessianMatrix_def, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
      b.repr_apply_apply, b.coe_toBasis]
    rfl
  rw [← hlhs, tweedie_covarianceBilin_eq μ hα hσ x (b i) (b j), Matrix.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, hhess]
  by_cases hij : i = j <;> simp [b, f, Matrix.one_apply, PiLp.inner_apply, hij, eq_comm]

/-- Non-degenerate `Fin 2` witness for Tweedie's posterior mean and covariance identities
using a symmetric two-point mixture prior `μ = (1/2) δ_{e₀} + (1/2) δ_{e₁}` at `x = 0, α = 1,
σ = 1`, exhibiting an explicit non-diagonal rank-one posterior covariance matrix. -/
theorem exists_gaussianPosterior_tweedie_witness_fin2 :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure μ),
      (∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ 1 1 0)) =
        (1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          (1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 1 ∧
      TauCeti.covMatrix (gaussianPosteriorMeasure μ 1 1 0) 0 1 = -(1 / 4 : ℝ) ∧
      TauCeti.covMatrix (gaussianPosteriorMeasure μ 1 1 0) =
        1 + TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ)
          (fun z ↦ Real.log (gaussianMarginalDensity μ 1 1 z)) 0 := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let e₀ : E₂ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ : E₂ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let μ : Measure E₂ := (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac e₁
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hint_half : ∀ {F : Type} [NormedAddCommGroup F] (a : E₂) (g : E₂ → F),
      Continuous g → Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := fun a g hg ↦
    ⟨hg.stronglyMeasurable.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_smul_measure, lintegral_dirac]
      exact ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top⟩
  have hk_eq : gaussianKernelPDF 1 1 0 e₀ = gaussianKernelPDF 1 1 0 e₁ := by
    have h0 : ‖(0 : E₂) - (1 : ℝ) • e₀‖ = 1 := by
      rw [one_smul, zero_sub, norm_neg]; exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
    have h1 : ‖(0 : E₂) - (1 : ℝ) • e₁‖ = 1 := by
      rw [one_smul, zero_sub, norm_neg]; exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1
    rw [gaussianKernelPDF_eq_of_ne_zero 1 one_ne_zero,
      gaussianKernelPDF_eq_of_ne_zero 1 one_ne_zero, h0, h1]
  set p₀ := gaussianKernelPDF 1 1 0 e₀
  have hp₀_pos : 0 < p₀ := gaussianKernelPDF_pos 1 one_ne_zero 0 e₀
  have hmarg : gaussianMarginalDensity μ 1 1 0 = p₀ := by
    rw [gaussianMarginalDensity]
    dsimp only [μ]
    rw [integral_add_measure
        (hint_half e₀ _ (continuous_gaussianKernelPDF_right 1 1 0))
        (hint_half e₁ _ (continuous_gaussianKernelPDF_right 1 1 0)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ← hk_eq]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]; ring
  have hpost : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : E₂ → F), Continuous f → ∫ y, f y ∂(gaussianPosteriorMeasure μ 1 1 0) =
        (1 / 2 : ℝ) • f e₀ + (1 / 2 : ℝ) • f e₁ := fun f hf ↦ by
    rw [integral_gaussianPosteriorMeasure_eq_div μ 1 one_ne_zero 0, hmarg]
    dsimp only [μ]
    rw [integral_add_measure
        (hint_half e₀ (fun x₀ ↦ gaussianKernelPDF 1 1 0 x₀ • f x₀)
          ((continuous_gaussianKernelPDF_right 1 1 0).smul hf))
        (hint_half e₁ (fun x₀ ↦ gaussianKernelPDF 1 1 0 x₀ • f x₀)
          ((continuous_gaussianKernelPDF_right 1 1 0).smul hf)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ← hk_eq]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_add, smul_smul]
    rw [show gaussianKernelPDF 1 1 0 e₀ = p₀ from rfl,
      show p₀⁻¹ * (1 / 2 * p₀) = 1 / 2 by field_simp [hp₀_pos.ne']]
  refine ⟨μ, hprob, hpost id continuous_id, ?_, ?_⟩
  · rw [TauCeti.covMatrix_apply, covariance,
      hpost (fun y : E₂ ↦ y 0) (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous,
      hpost (fun y : E₂ ↦ y 1) (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous,
      hpost (fun y : E₂ ↦ (y 0 - ((1 / 2 : ℝ) • e₀ 0 + (1 / 2 : ℝ) • e₁ 0)) *
        (y 1 - ((1 / 2 : ℝ) • e₀ 1 + (1 / 2 : ℝ) • e₁ 1)))
        (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.sub continuous_const))]
    simp only [e₀, e₁, EuclideanSpace.basisFun_apply, smul_eq_mul]; norm_num
  · simpa using tweedie_covMatrix_eq μ one_ne_zero one_ne_zero 0

end TweedieIdentities

end Papers.arxiv_2503_10237
