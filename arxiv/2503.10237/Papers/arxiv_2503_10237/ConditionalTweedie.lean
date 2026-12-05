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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2503_10237.GaussianTweedie
public import Papers.arxiv_2503_10237.LinearMapGuidance
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Conditional Tweedie Identity and Gaussian Likelihood Approximations

This module formalizes the three-variable conditionally independent Bayesian diffusion inverse
model, the Bayes conditional-score decomposition, the Conditional Tweedie posterior mean formula,
the linear Gaussian measurement model with regular conditional distribution disintegration, and
the exact Gaussian likelihood marginalizations and log-likelihood gradients for DPS, $\Pi$GDM,
and DMPS under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_10237.jointDiffusionInverseMeasure`,
  `Papers.arxiv_2503_10237.posteriorPriorGivenObs`,
  `Papers.arxiv_2503_10237.noisyLikelihoodDensity`,
  `Papers.arxiv_2503_10237.conditionalPosteriorMeasure`: conditionally independent joint law
  $p(\bm{x}_0, \bm{y}, \bm{x}_t) = p(\bm{x}_0) p(\bm{y} \mid \bm{x}_0) p(\bm{x}_t \mid \bm{x}_0)$,
  observation-conditioned prior, noisy likelihood integral
  $\int p(\bm{y} \mid \bm{x}_0)\,p(\bm{x}_0 \mid \bm{x}_t)\,\mathrm{d}\bm{x}_0$, and conditional
  posterior law $p(\bm{x}_0 \mid \bm{x}_t, \bm{y})$.
* `Papers.arxiv_2503_10237.noisyLikelihoodDensity_eq_ratio`,
  `Papers.arxiv_2503_10237.conditionalPosteriorMeasure_eq_withDensity_posterior`,
  `Papers.arxiv_2503_10237.gradient_log_posteriorPrior_marginal_eq`,
  `Papers.arxiv_2503_10237.conditional_tweedie_mean_eq`: Bayes ratio and Radon–Nikodym
  factorizations, conditional score decomposition, and Conditional Tweedie posterior mean
  identity.
* `Papers.arxiv_2503_10237.linearGaussianLikelihoodKernel`,
  `Papers.arxiv_2503_10237.linearGaussianLikelihoodPDF`,
  `Papers.arxiv_2503_10237.linearGaussianConditionalPosteriorKernel`,
  `Papers.arxiv_2503_10237.condDistrib_jointDiffusionInverseMeasure_ae_eq`,
  `Papers.arxiv_2503_10237.conditional_tweedie_mean_linearGaussian_eq`: linear Gaussian
  forward channel, regular conditional distribution disintegration over $(\bm{y}, \bm{x}_t)$, and
  specialized Conditional Tweedie identity.
* `Papers.arxiv_2503_10237.tweediePlugInDenoiser`,
  `Papers.arxiv_2503_10237.bind_multivariateGaussian_linearGaussianLikelihoodKernel`,
  `Papers.arxiv_2503_10237.dps_approxLikelihood_eq`,
  `Papers.arxiv_2503_10237.pgdm_approxLikelihood_eq`,
  `Papers.arxiv_2503_10237.dmps_approxLikelihood_eq`: plug-in Tweedie denoiser and Gaussian
  linear marginalizations for DPS, $\Pi$GDM, and DMPS.
* `Papers.arxiv_2503_10237.pgdmCovMatrix`,
  `Papers.arxiv_2503_10237.hasGradientAt_log_pgdmGaussianPDF`,
  `Papers.arxiv_2503_10237.dmps_log_gradient_eq_mapGuidance`,
  `Papers.arxiv_2503_10237.dmps_posteriorMeanProxy_eq_mapClosedFormSol`,
  `Papers.arxiv_2503_10237.exists_pgdm_neg_log_grad_sign_discrepancy`,
  `Papers.arxiv_2503_10237.exists_conditional_tweedie_witness_fin2`: $\Pi$GDM covariance matrix
  and score gradient, DMPS/MAP equivalence at zero score, sign-discrepancy witness, and
  joint `Fin 2` non-vacuity witness.

## Source correspondence

* `score_cg_siam_acc.tex`, Section 1 (`arXiv:2503.10237v1`, lines 110–118): linear Gaussian
  measurement model (`eq:prob` eq. `(1.1)`).
* `score_cg_siam_acc.tex`, Section 3 (`arXiv:2503.10237v1`, lines 198–208, 245–266): conditional
  reverse SDE Bayes score identity (`eq:uncond` eq. `(3.6)`, `eq:cond_sde` eq. `(3.7)`), Section
  3.4.1 (`sec:ex`, line 247) noisy likelihood factorization, plug-in Tweedie denoiser (`eq:uncs`
  eq. `(3.10)`), and DPS, $\Pi$GDM, and DMPS approximate likelihoods (eqs. `(3.11)`–`(3.12)`,
  `eq:dmps` eq. `(3.13)`).
* `score_cg_siam_acc.tex`, Section 4 (`arXiv:2503.10237v1`, lines 291–303, 359–385): Section 4.1
  Conditional Tweedie Theorem (Theorem 4.1 `thm:1`, `eq:res` eqs. `(4.3)`–`(4.4)`), and Section
  4.2 $\Pi$GDM gradient (`eq:full` eq. `(4.14)`) and DMPS gradient and matrix commutation
  comparison (`eq:meng` eq. `(4.15)`, lines 373–385).
* `score_cg_siam_acc.tex`, Section 5.1, Remark 5.1 (`arXiv:2503.10237v1`, eqs. `(5.4)`–`(5.5)`,
  lines 707–717): comparison of the DMPS clean-image update at zero score with the denoised MAP
  update.

## Formalization notes

* Displayed equations `eq:full` (Section 4.2, eq. `(4.14)`, line 367) and `eq:meng` (Section 4.2,
  eq. `(4.15)`, line 376) in `arXiv:2503.10237v1` write the residual factor as
  $(\bm{A}\hat{\bm{x}}_0(\bm{x}_t) - \bm{y})$ and $(\bm{A}(\bm{x}_t / \alpha_t) - \bm{y})$, which
  equals the gradient of the negative log-density $-\log p(\bm{y} \mid \bm{x}_t)$ rather than
  $\log p(\bm{y} \mid \bm{x}_t)$ (whose residual factor is
  $(\bm{y} - \bm{A}\hat{\bm{x}}_0(\bm{x}_t))$, matching `eq:ours`, Section 4.1, eq. `(4.11)`,
  line 345). We prove both exact formulas (`hasGradientAt_log_pgdmGaussianPDF` and
  `hasGradientAt_neg_log_pgdmGaussianPDF`) and exhibit a concrete non-degenerate witness of the
  sign discrepancy in `exists_pgdm_neg_log_grad_sign_discrepancy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10237

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal Gradient RealInnerProductSpace Matrix MatrixOrder

/-! ### 1. Conditionally Independent Joint Law, Bayes Factorization, and Conditional Tweedie -/

section JointLaw

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Joint probability law of `(x₀, y)` and `x_t` under conditional independence of measurement `y`
and noisy state `x_t` given clean signal `x₀`, factoring as
`p(x₀, y, x_t) = p(x₀) p(y | x₀) p(x_t | x₀)`. -/
def jointDiffusionInverseMeasure (μ : Measure (EuclideanSpace ℝ ι))
    (K_y : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) (α σ : ℝ) :
    Measure ((EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) × EuclideanSpace ℝ ι) :=
  (μ ⊗ₘ K_y) ⊗ₘ (forwardGaussianKernelK α σ).comap Prod.fst measurable_fst

/-- Defining equation for `jointDiffusionInverseMeasure`. -/
theorem jointDiffusionInverseMeasure_def :
    jointDiffusionInverseMeasure (ι := ι) (κ := κ) = fun μ K_y α σ ↦
      (μ ⊗ₘ K_y) ⊗ₘ (forwardGaussianKernelK α σ).comap Prod.fst measurable_fst := by
  unfold jointDiffusionInverseMeasure; rfl

/-- Evaluation formula for `jointDiffusionInverseMeasure`. -/
@[simp, grind =]
theorem jointDiffusionInverseMeasure_apply (μ : Measure (EuclideanSpace ℝ ι))
    (K_y : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) (α σ : ℝ) :
    jointDiffusionInverseMeasure μ K_y α σ =
      (μ ⊗ₘ K_y) ⊗ₘ (forwardGaussianKernelK α σ).comap Prod.fst measurable_fst := by
  unfold jointDiffusionInverseMeasure; rfl

/-- `jointDiffusionInverseMeasure μ K_y α σ` is a probability measure whenever `μ` is a
probability measure and `K_y` is a Markov kernel. -/
instance isProbabilityMeasure_jointDiffusionInverseMeasure (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (K_y : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ))
    [IsMarkovKernel K_y] (α σ : ℝ) :
    IsProbabilityMeasure (jointDiffusionInverseMeasure μ K_y α σ) := by
  rw [jointDiffusionInverseMeasure_apply]; infer_instance

/-- Marginal distribution of `(x₀, y)` under `jointDiffusionInverseMeasure μ K_y α σ`. -/
theorem fst_jointDiffusionInverseMeasure (μ : Measure (EuclideanSpace ℝ ι))
    (K_y : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) (α σ : ℝ) :
    (jointDiffusionInverseMeasure μ K_y α σ).fst = μ ⊗ₘ K_y := by
  rw [jointDiffusionInverseMeasure_apply, Measure.fst_compProd]

/-- Marginal distribution of `(x₀, x_t)` under `jointDiffusionInverseMeasure μ K_y α σ`. -/
theorem map_fst_snd_jointDiffusionInverseMeasure (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (K_y : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ))
    [IsMarkovKernel K_y] (α σ : ℝ) :
    (jointDiffusionInverseMeasure μ K_y α σ).map (fun ω ↦ (ω.1.1, ω.2)) =
      μ ⊗ₘ forwardGaussianKernelK α σ := by
  have hm : Measurable (fun ω : (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) × EuclideanSpace ℝ ι ↦
      (ω.1.1, ω.2)) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hfst_m : Measurable (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ →
      EuclideanSpace ℝ ι) := measurable_fst
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply hm hE, jointDiffusionInverseMeasure_apply,
    Measure.compProd_apply (hE.preimage hm), Measure.compProd_apply hE]
  have hfn : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      ((forwardGaussianKernelK α σ).comap Prod.fst hfst_m) p
        (Prod.mk p ⁻¹' (fun ω ↦ (ω.1.1, ω.2)) ⁻¹' E)) =
      fun p ↦ forwardGaussianKernelK α σ p.1 (Prod.mk p.1 ⁻¹' E) := by ext p; rfl
  rw [hfn, ← lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hfst_m]
  have hfst : (μ ⊗ₘ K_y).map Prod.fst = μ := Measure.fst_compProd μ K_y
  rw [hfst]

/-- Marginal distribution of `x_t` under `jointDiffusionInverseMeasure μ K_y α σ`. -/
theorem snd_jointDiffusionInverseMeasure (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (K_y : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ))
    [IsMarkovKernel K_y] (α σ : ℝ) :
    (jointDiffusionInverseMeasure μ K_y α σ).snd = μ.bind (forwardGaussianKernel α σ) := by
  have hm : Measurable (fun ω : (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) × EuclideanSpace ℝ ι ↦
      (ω.1.1, ω.2)) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h := congrArg (Measure.map Prod.snd) (map_fst_snd_jointDiffusionInverseMeasure μ K_y α σ)
  rw [Measure.map_map measurable_snd hm] at h
  change (jointDiffusionInverseMeasure μ K_y α σ).snd = (μ ⊗ₘ forwardGaussianKernelK α σ).snd at h
  rw [h, Measure.snd_compProd]
  exact congrArg μ.bind (funext (forwardGaussianKernelK_apply α σ))

end JointLaw

section PosteriorPrior

variable {ι : Type*}

/-- Observation-conditioned prior distribution
$p(\bm{x}_0 \mid \bm{y}) = (\int L_y(\bm{z})\,\mathrm{d}\mu(\bm{z}))^{-1} L_y(\bm{x}_0)\,\mu$
associated with prior `μ` and nonnegative integrable likelihood `L_y`. -/
def posteriorPriorGivenObs (μ : Measure (EuclideanSpace ℝ ι))
    (L_y : EuclideanSpace ℝ ι → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (ENNReal.ofReal (∫ x₀, L_y x₀ ∂μ))⁻¹ • μ.withDensity (fun x₀ ↦ ENNReal.ofReal (L_y x₀))

/-- Defining equation for `posteriorPriorGivenObs`. -/
theorem posteriorPriorGivenObs_def : posteriorPriorGivenObs (ι := ι) = fun μ L_y ↦
    (ENNReal.ofReal (∫ x₀, L_y x₀ ∂μ))⁻¹ • μ.withDensity (fun x₀ ↦ ENNReal.ofReal (L_y x₀)) := by
  unfold posteriorPriorGivenObs; rfl

/-- Evaluation formula for `posteriorPriorGivenObs`. -/
@[simp, grind =]
theorem posteriorPriorGivenObs_apply (μ : Measure (EuclideanSpace ℝ ι))
    (L_y : EuclideanSpace ℝ ι → ℝ) : posteriorPriorGivenObs μ L_y =
    (ENNReal.ofReal (∫ x₀, L_y x₀ ∂μ))⁻¹ • μ.withDensity (fun x₀ ↦ ENNReal.ofReal (L_y x₀)) := by
  unfold posteriorPriorGivenObs; rfl

/-- `posteriorPriorGivenObs μ L_y` is a probability measure whenever `L_y` is nonnegative,
`μ`-integrable, and has strictly positive prior expectation. -/
theorem isProbabilityMeasure_posteriorPriorGivenObs (μ : Measure (EuclideanSpace ℝ ι))
    {L_y : EuclideanSpace ℝ ι → ℝ} (hL_nn : ∀ x₀, 0 ≤ L_y x₀) (hL_int : Integrable L_y μ)
    (hL_pos : 0 < ∫ x₀, L_y x₀ ∂μ) : IsProbabilityMeasure (posteriorPriorGivenObs μ L_y) := by
  refine ⟨?_⟩
  rw [posteriorPriorGivenObs_apply, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hL_int (ae_of_all μ hL_nn),
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hL_pos).ne' ENNReal.ofReal_ne_top

private lemma integral_posteriorPriorGivenObs (μ : Measure (EuclideanSpace ℝ ι))
    {L_y : EuclideanSpace ℝ ι → ℝ} (hL_nn : ∀ x₀, 0 ≤ L_y x₀) (hL_int : Integrable L_y μ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : EuclideanSpace ℝ ι → F) :
    ∫ x₀, g x₀ ∂(posteriorPriorGivenObs μ L_y) =
      (∫ z, L_y z ∂μ)⁻¹ • ∫ x₀, L_y x₀ • g x₀ ∂μ := by
  rw [posteriorPriorGivenObs_apply, integral_smul_measure,
    TauCeti.Probability.integral_withDensity_ofReal hL_int.aestronglyMeasurable.aemeasurable
      (ae_of_all μ hL_nn),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (integral_nonneg hL_nn)]

private lemma inv_smul_withDensity_ofReal {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f g : X → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) ν)
    (hg : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) ν) :
    (ENNReal.ofReal a)⁻¹ •
        ((ENNReal.ofReal b)⁻¹ • ν.withDensity (fun x ↦ ENNReal.ofReal (f x))).withDensity
          (fun x ↦ ENNReal.ofReal (g x)) =
      ν.withDensity fun x ↦ ENNReal.ofReal (a⁻¹ * b⁻¹ * (f x * g x)) := by
  have hsmul : ∀ (c : ℝ≥0∞) (m : Measure X) (h : X → ℝ≥0∞),
      (c • m).withDensity h = c • m.withDensity h := fun c m h ↦
    Measure.ext fun _ hA ↦ by
      rw [withDensity_apply _ hA, smul_apply, withDensity_apply _ hA,
        Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  rw [hsmul, smul_smul, ← withDensity_mul₀ hf hg]
  refine Measure.ext fun A hA ↦ ?_
  rw [smul_apply, withDensity_apply _ hA, withDensity_apply _ hA, smul_eq_mul,
    ← lintegral_const_mul'' _ (hf.mul hg).restrict]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), ← ENNReal.ofReal_mul (hf_nn x),
    ← ENNReal.ofReal_mul (by positivity)]

end PosteriorPrior

section ConditionalTweedie

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Noisy likelihood marginal density
$p(\bm{y} \mid \bm{x}_t) = \int L_y(\bm{x}_0)\,p(\bm{x}_0 \mid \bm{x}_t)\,\mathrm{d}\bm{x}_0$
obtained by integrating the clean-signal likelihood `L_y` against `gaussianPosteriorMeasure`. -/
def noisyLikelihoodDensity (μ : Measure (EuclideanSpace ℝ ι))
    (L_y : EuclideanSpace ℝ ι → ℝ) (α σ : ℝ) (x_t : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x₀, L_y x₀ ∂(gaussianPosteriorMeasure μ α σ x_t)

/-- Defining equation for `noisyLikelihoodDensity`. -/
theorem noisyLikelihoodDensity_def : noisyLikelihoodDensity (ι := ι) = fun μ L_y α σ x_t ↦
    ∫ x₀, L_y x₀ ∂(gaussianPosteriorMeasure μ α σ x_t) := by
  unfold noisyLikelihoodDensity; rfl

/-- Evaluation formula for `noisyLikelihoodDensity`. -/
@[simp, grind =]
theorem noisyLikelihoodDensity_apply (μ : Measure (EuclideanSpace ℝ ι))
    (L_y : EuclideanSpace ℝ ι → ℝ) (α σ : ℝ) (x_t : EuclideanSpace ℝ ι) :
    noisyLikelihoodDensity μ L_y α σ x_t = ∫ x₀, L_y x₀ ∂(gaussianPosteriorMeasure μ α σ x_t) := by
  unfold noisyLikelihoodDensity; rfl

/-- Conditional posterior distribution $p(\bm{x}_0 \mid \bm{x}_t, \bm{y})$ obtained as the
forward-diffusion posterior under the observation-conditioned prior `posteriorPriorGivenObs`. -/
def conditionalPosteriorMeasure (μ : Measure (EuclideanSpace ℝ ι))
    (L_y : EuclideanSpace ℝ ι → ℝ) (α σ : ℝ) (x_t : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  gaussianPosteriorMeasure (posteriorPriorGivenObs μ L_y) α σ x_t

/-- Defining equation for `conditionalPosteriorMeasure`. -/
theorem conditionalPosteriorMeasure_def :
    conditionalPosteriorMeasure (ι := ι) = fun μ L_y α σ x_t ↦
      gaussianPosteriorMeasure (posteriorPriorGivenObs μ L_y) α σ x_t := by
  unfold conditionalPosteriorMeasure; rfl

/-- Evaluation formula for `conditionalPosteriorMeasure`. -/
@[simp, grind =]
theorem conditionalPosteriorMeasure_apply (μ : Measure (EuclideanSpace ℝ ι))
    (L_y : EuclideanSpace ℝ ι → ℝ) (α σ : ℝ) (x_t : EuclideanSpace ℝ ι) :
    conditionalPosteriorMeasure μ L_y α σ x_t =
      gaussianPosteriorMeasure (posteriorPriorGivenObs μ L_y) α σ x_t := by
  unfold conditionalPosteriorMeasure; rfl

/-- `conditionalPosteriorMeasure μ L_y α σ x_t` is a probability measure whenever `L_y` is
nonnegative, `μ`-integrable, has positive prior integral, and `σ ≠ 0`. -/
theorem isProbabilityMeasure_conditionalPosteriorMeasure (μ : Measure (EuclideanSpace ℝ ι))
    {L_y : EuclideanSpace ℝ ι → ℝ} (hL_nn : ∀ x₀, 0 ≤ L_y x₀) (hL_int : Integrable L_y μ)
    (hL_pos : 0 < ∫ x₀, L_y x₀ ∂μ) (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x_t : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (conditionalPosteriorMeasure μ L_y α σ x_t) := by
  have _ := isProbabilityMeasure_posteriorPriorGivenObs μ hL_nn hL_int hL_pos
  rw [conditionalPosteriorMeasure_apply]
  exact isProbabilityMeasure_gaussianPosteriorMeasure (posteriorPriorGivenObs μ L_y) α hσ x_t

/-- Bayes ratio identity expressing `noisyLikelihoodDensity μ L_y α σ x_t` as
`(∫ L_y dμ) * gaussianMarginalDensity (posteriorPriorGivenObs μ L_y) α σ x_t /
gaussianMarginalDensity μ α σ x_t`. -/
theorem noisyLikelihoodDensity_eq_ratio (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {L_y : EuclideanSpace ℝ ι → ℝ} (hL_nn : ∀ x₀, 0 ≤ L_y x₀)
    (hL_int : Integrable L_y μ) (hL_pos : 0 < ∫ x₀, L_y x₀ ∂μ)
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x_t : EuclideanSpace ℝ ι) :
    noisyLikelihoodDensity μ L_y α σ x_t =
      (∫ x₀, L_y x₀ ∂μ) * gaussianMarginalDensity (posteriorPriorGivenObs μ L_y) α σ x_t /
        gaussianMarginalDensity μ α σ x_t := by
  rw [noisyLikelihoodDensity_apply, integral_gaussianPosteriorMeasure_eq_div μ α hσ x_t L_y]
  have hm : gaussianMarginalDensity (posteriorPriorGivenObs μ L_y) α σ x_t =
      (∫ z, L_y z ∂μ)⁻¹ * ∫ x₀, gaussianKernelPDF α σ x_t x₀ * L_y x₀ ∂μ := by
    rw [gaussianMarginalDensity_def]; dsimp only
    rw [integral_posteriorPriorGivenObs μ hL_nn hL_int]
    simp_rw [smul_eq_mul, mul_comm (L_y _)]
  rw [hm]; simp only [smul_eq_mul]
  field_simp [hL_pos.ne', (gaussianMarginalDensity_pos μ α hσ x_t).ne']

/-- Strict positivity of `noisyLikelihoodDensity μ L_y α σ x_t` for `σ ≠ 0`. -/
theorem noisyLikelihoodDensity_pos (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {L_y : EuclideanSpace ℝ ι → ℝ} (hL_nn : ∀ x₀, 0 ≤ L_y x₀)
    (hL_int : Integrable L_y μ) (hL_pos : 0 < ∫ x₀, L_y x₀ ∂μ)
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x_t : EuclideanSpace ℝ ι) :
    0 < noisyLikelihoodDensity μ L_y α σ x_t := by
  have _ := isProbabilityMeasure_posteriorPriorGivenObs μ hL_nn hL_int hL_pos
  rw [noisyLikelihoodDensity_eq_ratio μ hL_nn hL_int hL_pos α hσ x_t]
  exact div_pos
    (mul_pos hL_pos (gaussianMarginalDensity_pos (posteriorPriorGivenObs μ L_y) α hσ x_t))
    (gaussianMarginalDensity_pos μ α hσ x_t)

/-- Bayes Radon–Nikodym factorization of `conditionalPosteriorMeasure`: reweighting the
unconditional posterior `gaussianPosteriorMeasure μ α σ x_t` by `L_y` and normalizing by
`noisyLikelihoodDensity μ L_y α σ x_t` yields `conditionalPosteriorMeasure μ L_y α σ x_t`. -/
theorem conditionalPosteriorMeasure_eq_withDensity_posterior (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {L_y : EuclideanSpace ℝ ι → ℝ} (hL_nn : ∀ x₀, 0 ≤ L_y x₀)
    (hL_int : Integrable L_y μ) (hL_pos : 0 < ∫ x₀, L_y x₀ ∂μ)
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x_t : EuclideanSpace ℝ ι) :
    conditionalPosteriorMeasure μ L_y α σ x_t =
      (ENNReal.ofReal (noisyLikelihoodDensity μ L_y α σ x_t))⁻¹ •
        (gaussianPosteriorMeasure μ α σ x_t).withDensity (fun x₀ ↦ ENNReal.ofReal (L_y x₀)) := by
  let μ_y := posteriorPriorGivenObs μ L_y
  have _ : IsProbabilityMeasure μ_y :=
    isProbabilityMeasure_posteriorPriorGivenObs μ hL_nn hL_int hL_pos
  have hp_y := gaussianMarginalDensity_pos μ_y α hσ x_t
  have hp := gaussianMarginalDensity_pos μ α hσ x_t
  have hnl := noisyLikelihoodDensity_pos μ hL_nn hL_int hL_pos α hσ x_t
  have hmL := hL_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmk : AEMeasurable (fun x₀ ↦ ENNReal.ofReal (gaussianKernelPDF α σ x_t x₀)) μ :=
    (continuous_gaussianKernelPDF_right α σ x_t).measurable.ennreal_ofReal.aemeasurable
  rw [conditionalPosteriorMeasure_apply, gaussianPosteriorMeasure_def, gaussianPosteriorMeasure_def]
  change (ENNReal.ofReal (gaussianMarginalDensity μ_y α σ x_t))⁻¹ •
      (posteriorPriorGivenObs μ L_y).withDensity
        (fun x₀ ↦ ENNReal.ofReal (gaussianKernelPDF α σ x_t x₀)) = _
  rw [posteriorPriorGivenObs_apply, inv_smul_withDensity_ofReal μ hp_y hL_pos hL_nn hmL hmk,
    inv_smul_withDensity_ofReal μ hnl hp (gaussianKernelPDF_nonneg α σ x_t) hmk hmL]
  congr 1; ext x₀; congr 1
  have hrat : noisyLikelihoodDensity μ L_y α σ x_t =
      (∫ z, L_y z ∂μ) * gaussianMarginalDensity μ_y α σ x_t / gaussianMarginalDensity μ α σ x_t :=
    noisyLikelihoodDensity_eq_ratio μ hL_nn hL_int hL_pos α hσ x_t
  rw [hrat]; field_simp [hL_pos.ne', hp_y.ne', hp.ne']

/-- Spatial gradient of `z ↦ Real.log (noisyLikelihoodDensity μ L_y α σ z)` as the difference
between the conditional and unconditional marginal scores for `σ ≠ 0`. -/
theorem hasGradientAt_log_noisyLikelihoodDensity (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {L_y : EuclideanSpace ℝ ι → ℝ} (hL_nn : ∀ x₀, 0 ≤ L_y x₀)
    (hL_int : Integrable L_y μ) (hL_pos : 0 < ∫ x₀, L_y x₀ ∂μ)
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x_t : EuclideanSpace ℝ ι) :
    HasGradientAt (fun z ↦ Real.log (noisyLikelihoodDensity μ L_y α σ z))
      (∇ (fun z ↦ Real.log (gaussianMarginalDensity (posteriorPriorGivenObs μ L_y) α σ z)) x_t -
        ∇ (fun z ↦ Real.log (gaussianMarginalDensity μ α σ z)) x_t) x_t := by
  have _ := isProbabilityMeasure_posteriorPriorGivenObs μ hL_nn hL_int hL_pos
  have hg_cond := hasGradientAt_log_gaussianMarginalDensity (posteriorPriorGivenObs μ L_y) α hσ x_t
  have hg_uncond := hasGradientAt_log_gaussianMarginalDensity μ α hσ x_t
  rw [← hg_cond.gradient] at hg_cond; rw [← hg_uncond.gradient] at hg_uncond
  have hlog : (fun z ↦ Real.log (noisyLikelihoodDensity μ L_y α σ z)) = fun z ↦
      Real.log (∫ x₀, L_y x₀ ∂μ) +
        (Real.log (gaussianMarginalDensity (posteriorPriorGivenObs μ L_y) α σ z) -
          Real.log (gaussianMarginalDensity μ α σ z)) := by
    ext z
    have hp_y := gaussianMarginalDensity_pos (posteriorPriorGivenObs μ L_y) α hσ z
    have hp := gaussianMarginalDensity_pos μ α hσ z
    rw [noisyLikelihoodDensity_eq_ratio μ hL_nn hL_int hL_pos α hσ z,
      Real.log_div (mul_pos hL_pos hp_y).ne' hp.ne',
      Real.log_mul hL_pos.ne' hp_y.ne', add_sub_assoc]
  rw [hlog, hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_const (Real.log (∫ x₀, L_y x₀ ∂μ)) x_t).add
    (hg_cond.hasFDerivAt.sub hg_uncond.hasFDerivAt)).congr_fderiv ?_
  ext v; simp only [sub_apply, toDual_apply_apply, inner_sub_left, zero_add]

/-- Bayes conditional-score decomposition: the score of the observation-conditioned noisy
marginal splits as the unconditional score plus the noisy log-likelihood gradient. -/
theorem gradient_log_posteriorPrior_marginal_eq (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {L_y : EuclideanSpace ℝ ι → ℝ} (hL_nn : ∀ x₀, 0 ≤ L_y x₀)
    (hL_int : Integrable L_y μ) (hL_pos : 0 < ∫ x₀, L_y x₀ ∂μ)
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x_t : EuclideanSpace ℝ ι) :
    ∇ (fun z ↦ Real.log (gaussianMarginalDensity (posteriorPriorGivenObs μ L_y) α σ z)) x_t =
      ∇ (fun z ↦ Real.log (gaussianMarginalDensity μ α σ z)) x_t +
        ∇ (fun z ↦ Real.log (noisyLikelihoodDensity μ L_y α σ z)) x_t := by
  rw [(hasGradientAt_log_noisyLikelihoodDensity μ hL_nn hL_int hL_pos α hσ x_t).gradient,
    add_sub_cancel]

/-- **Conditional Tweedie formula**: under conditional independence of the measurement and
forward Gaussian noise given the clean signal, the conditional posterior mean equals the
unconditional posterior mean plus `(σ ^ 2 / α) • ∇_{x_t} log p(y | x_t)`. -/
theorem conditional_tweedie_mean_eq (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {L_y : EuclideanSpace ℝ ι → ℝ} (hL_nn : ∀ x₀, 0 ≤ L_y x₀)
    (hL_int : Integrable L_y μ) (hL_pos : 0 < ∫ x₀, L_y x₀ ∂μ)
    {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0) (x_t : EuclideanSpace ℝ ι) :
    ∫ x₀, x₀ ∂(conditionalPosteriorMeasure μ L_y α σ x_t) =
      ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t) +
        (σ ^ 2 / α) • ∇ (fun z ↦ Real.log (noisyLikelihoodDensity μ L_y α σ z)) x_t := by
  have _ := isProbabilityMeasure_posteriorPriorGivenObs μ hL_nn hL_int hL_pos
  rw [conditionalPosteriorMeasure_apply,
    tweedie_mean_eq (posteriorPriorGivenObs μ L_y) hα hσ x_t,
    gradient_log_posteriorPrior_marginal_eq μ hL_nn hL_int hL_pos α hσ x_t,
    tweedie_mean_eq μ hα hσ x_t]
  simp only [smul_add, smul_smul, inv_mul_eq_div, add_assoc]

end ConditionalTweedie

/-! ### 2. Linear Gaussian Forward Model and Disintegration -/

section LinearGaussianModel

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Markov kernel of the linear Gaussian measurement model
$p(\bm{y} \mid \bm{x}_0) = \mathcal{N}(\bm{A}\bm{x}_0, \sigma_y^2 \bm{I})$. -/
def linearGaussianLikelihoodKernel (A : Matrix κ ι ℝ) (σ_y : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) where
  toFun x₀ := multivariateGaussian (A.toEuclideanLin x₀) (σ_y ^ 2 • (1 : Matrix κ κ ℝ))
  measurable' := measurable_multivariateGaussian.comp
    (A.toEuclideanLin.toContinuousLinearMap.continuous.measurable.prodMk measurable_const)

/-- Evaluation formula for `linearGaussianLikelihoodKernel`. -/
@[simp, grind =]
theorem linearGaussianLikelihoodKernel_apply (A : Matrix κ ι ℝ) (σ_y : ℝ)
    (x₀ : EuclideanSpace ℝ ι) : linearGaussianLikelihoodKernel A σ_y x₀ =
    multivariateGaussian (A.toEuclideanLin x₀) (σ_y ^ 2 • (1 : Matrix κ κ ℝ)) := by
  unfold linearGaussianLikelihoodKernel; rfl

/-- `linearGaussianLikelihoodKernel A σ_y` is a Markov kernel. -/
instance isMarkovKernel_linearGaussianLikelihoodKernel (A : Matrix κ ι ℝ) (σ_y : ℝ) :
    IsMarkovKernel (linearGaussianLikelihoodKernel A σ_y) :=
  ⟨fun x₀ ↦ by rw [linearGaussianLikelihoodKernel_apply]; infer_instance⟩

/-- Real-valued Lebesgue density of `linearGaussianLikelihoodKernel A σ_y x₀` at `y`. -/
def linearGaussianLikelihoodPDF (A : Matrix κ ι ℝ) (σ_y : ℝ)
    (y : EuclideanSpace ℝ κ) (x₀ : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal
    (A.toEuclideanLin x₀) (σ_y ^ 2 • (1 : Matrix κ κ ℝ)) y

/-- Defining equation for `linearGaussianLikelihoodPDF`. -/
theorem linearGaussianLikelihoodPDF_def :
    linearGaussianLikelihoodPDF (ι := ι) (κ := κ) = fun A σ_y y x₀ ↦
      TauCeti.Probability.multivariateGaussianPDFReal
        (A.toEuclideanLin x₀) (σ_y ^ 2 • (1 : Matrix κ κ ℝ)) y := by
  unfold linearGaussianLikelihoodPDF; rfl

/-- Evaluation formula for `linearGaussianLikelihoodPDF`. -/
@[simp, grind =]
theorem linearGaussianLikelihoodPDF_apply (A : Matrix κ ι ℝ) (σ_y : ℝ)
    (y : EuclideanSpace ℝ κ) (x₀ : EuclideanSpace ℝ ι) :
    linearGaussianLikelihoodPDF A σ_y y x₀ =
      TauCeti.Probability.multivariateGaussianPDFReal
        (A.toEuclideanLin x₀) (σ_y ^ 2 • (1 : Matrix κ κ ℝ)) y := by
  unfold linearGaussianLikelihoodPDF; rfl

private lemma linearGaussianLikelihoodPDF_eq_gaussianKernelPDF (A : Matrix κ ι ℝ) (σ_y : ℝ)
    (y : EuclideanSpace ℝ κ) (x₀ : EuclideanSpace ℝ ι) :
    linearGaussianLikelihoodPDF A σ_y y x₀ =
      gaussianKernelPDF 1 σ_y y (A.toEuclideanLin x₀) := by
  rw [linearGaussianLikelihoodPDF_apply, gaussianKernelPDF_def]; dsimp only; rw [one_smul]

/-- Explicit isotropic Gaussian density formula for `linearGaussianLikelihoodPDF` (`σ_y ≠ 0`). -/
theorem linearGaussianLikelihoodPDF_eq_of_ne_zero (A : Matrix κ ι ℝ) {σ_y : ℝ} (hσy : σ_y ≠ 0)
    (y : EuclideanSpace ℝ κ) (x₀ : EuclideanSpace ℝ ι) :
    linearGaussianLikelihoodPDF A σ_y y x₀ =
      (2 * π * σ_y ^ 2) ^ (-(Fintype.card κ : ℝ) / 2) *
        Real.exp (-‖y - A.toEuclideanLin x₀‖ ^ 2 / (2 * σ_y ^ 2)) := by
  rw [linearGaussianLikelihoodPDF_eq_gaussianKernelPDF,
    gaussianKernelPDF_eq_of_ne_zero 1 hσy y (A.toEuclideanLin x₀), one_smul]

/-- Nonnegativity of `linearGaussianLikelihoodPDF`. -/
theorem linearGaussianLikelihoodPDF_nonneg (A : Matrix κ ι ℝ) (σ_y : ℝ)
    (y : EuclideanSpace ℝ κ) (x₀ : EuclideanSpace ℝ ι) :
    0 ≤ linearGaussianLikelihoodPDF A σ_y y x₀ := by
  rw [linearGaussianLikelihoodPDF_eq_gaussianKernelPDF]; exact gaussianKernelPDF_nonneg 1 σ_y y _

/-- Strict positivity of `linearGaussianLikelihoodPDF` when `σ_y ≠ 0`. -/
theorem linearGaussianLikelihoodPDF_pos (A : Matrix κ ι ℝ) {σ_y : ℝ} (hσy : σ_y ≠ 0)
    (y : EuclideanSpace ℝ κ) (x₀ : EuclideanSpace ℝ ι) :
    0 < linearGaussianLikelihoodPDF A σ_y y x₀ := by
  rw [linearGaussianLikelihoodPDF_eq_gaussianKernelPDF]; exact gaussianKernelPDF_pos 1 hσy y _

/-- Uniform upper bound on `linearGaussianLikelihoodPDF` when `σ_y ≠ 0`. -/
theorem linearGaussianLikelihoodPDF_le (A : Matrix κ ι ℝ) {σ_y : ℝ} (hσy : σ_y ≠ 0)
    (y : EuclideanSpace ℝ κ) (x₀ : EuclideanSpace ℝ ι) :
    linearGaussianLikelihoodPDF A σ_y y x₀ ≤ (2 * π * σ_y ^ 2) ^ (-(Fintype.card κ : ℝ) / 2) := by
  rw [linearGaussianLikelihoodPDF_eq_gaussianKernelPDF]; exact gaussianKernelPDF_le 1 hσy y _

/-- Joint continuity of `(y, x₀) ↦ linearGaussianLikelihoodPDF A σ_y y x₀`. -/
@[fun_prop]
theorem continuous_linearGaussianLikelihoodPDF_uncurry (A : Matrix κ ι ℝ) (σ_y : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
      linearGaussianLikelihoodPDF A σ_y p.1 p.2) := by
  simp_rw [linearGaussianLikelihoodPDF_eq_gaussianKernelPDF]
  exact (continuous_gaussianKernelPDF_uncurry 1 σ_y).comp
    (continuous_fst.prodMk (A.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd))

/-- Continuity of `x₀ ↦ linearGaussianLikelihoodPDF A σ_y y x₀`. -/
@[fun_prop]
theorem continuous_linearGaussianLikelihoodPDF (A : Matrix κ ι ℝ) (σ_y : ℝ)
    (y : EuclideanSpace ℝ κ) : Continuous (linearGaussianLikelihoodPDF A σ_y y) :=
  (continuous_linearGaussianLikelihoodPDF_uncurry A σ_y).comp
    (continuous_const.prodMk continuous_id)

/-- Lebesgue density presentation of `linearGaussianLikelihoodKernel A σ_y x₀` when `σ_y ≠ 0`. -/
theorem linearGaussianLikelihoodKernel_eq_withDensity (A : Matrix κ ι ℝ) {σ_y : ℝ}
    (hσy : σ_y ≠ 0) (x₀ : EuclideanSpace ℝ ι) :
    linearGaussianLikelihoodKernel A σ_y x₀ =
      volume.withDensity fun y ↦ ENNReal.ofReal (linearGaussianLikelihoodPDF A σ_y y x₀) := by
  have hfk := forwardGaussianKernel_eq_withDensity 1 hσy (A.toEuclideanLin x₀)
  rw [forwardGaussianKernel_def] at hfk; dsimp only at hfk; rw [one_smul] at hfk
  rw [linearGaussianLikelihoodKernel_apply, hfk]
  simp_rw [linearGaussianLikelihoodPDF_eq_gaussianKernelPDF]

/-- Bochner integrability of `linearGaussianLikelihoodPDF A σ_y y` under any finite measure `μ`
when `σ_y ≠ 0`. -/
theorem integrable_linearGaussianLikelihoodPDF (μ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ] (A : Matrix κ ι ℝ) {σ_y : ℝ} (hσy : σ_y ≠ 0) (y : EuclideanSpace ℝ κ) :
    Integrable (linearGaussianLikelihoodPDF A σ_y y) μ := by
  refine (integrable_const ((2 * π * σ_y ^ 2) ^ (-(Fintype.card κ : ℝ) / 2))).mono'
    (continuous_linearGaussianLikelihoodPDF A σ_y y).aestronglyMeasurable (ae_of_all μ fun x₀ ↦ ?_)
  rw [Real.norm_of_nonneg (linearGaussianLikelihoodPDF_nonneg A σ_y y x₀)]
  exact linearGaussianLikelihoodPDF_le A hσy y x₀

/-- Strict positivity of the prior marginal likelihood
`∫ x₀, linearGaussianLikelihoodPDF A σ_y y x₀ ∂μ` for any probability measure `μ` and `σ_y ≠ 0`. -/
theorem integral_linearGaussianLikelihoodPDF_pos (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (A : Matrix κ ι ℝ) {σ_y : ℝ} (hσy : σ_y ≠ 0)
    (y : EuclideanSpace ℝ κ) : 0 < ∫ x₀, linearGaussianLikelihoodPDF A σ_y y x₀ ∂μ := by
  let g : EuclideanSpace ℝ ι → ℝ := fun x₀ ↦ -‖y - A.toEuclideanLin x₀‖ ^ 2 / (2 * σ_y ^ 2)
  have hg_cont : Continuous fun x₀ ↦ Real.exp (g x₀) :=
    Real.continuous_exp.comp (((continuous_norm.comp
      (continuous_const.sub A.toEuclideanLin.toContinuousLinearMap.continuous)).pow 2).neg.div_const
      _)
  have hint : Integrable (fun x₀ ↦ Real.exp (g x₀)) μ :=
    (integrable_const (1 : ℝ)).mono' hg_cont.aestronglyMeasurable (ae_of_all μ fun x₀ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [show linearGaussianLikelihoodPDF A σ_y y =
      fun x₀ ↦ (2 * π * σ_y ^ 2) ^ (-(Fintype.card κ : ℝ) / 2) * Real.exp (g x₀) from
    funext fun x₀ ↦ linearGaussianLikelihoodPDF_eq_of_ne_zero A hσy y x₀, integral_const_mul]
  exact mul_pos (by positivity) (MeasureTheory.integral_exp_pos hint)

/-- **Conditional Tweedie formula for the linear Gaussian inverse model**: requires only that `μ`
is a probability measure and `α ≠ 0`, `σ ≠ 0`, `σ_y ≠ 0`, with no moment assumptions on `μ`. -/
theorem conditional_tweedie_mean_linearGaussian_eq (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (A : Matrix κ ι ℝ) {α σ σ_y : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0)
    (hσy : σ_y ≠ 0) (y : EuclideanSpace ℝ κ) (x_t : EuclideanSpace ℝ ι) :
    ∫ x₀, x₀ ∂(conditionalPosteriorMeasure μ (linearGaussianLikelihoodPDF A σ_y y) α σ x_t) =
      ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t) +
        (σ ^ 2 / α) • ∇ (fun z ↦ Real.log
          (noisyLikelihoodDensity μ (linearGaussianLikelihoodPDF A σ_y y) α σ z)) x_t :=
  conditional_tweedie_mean_eq μ (linearGaussianLikelihoodPDF_nonneg A σ_y y)
    (integrable_linearGaussianLikelihoodPDF μ A hσy y)
    (integral_linearGaussianLikelihoodPDF_pos μ A hσy y) hα hσ x_t

private def jointObsMarginalDensity (μ : Measure (EuclideanSpace ℝ ι))
    (A : Matrix κ ι ℝ) (α σ σ_y : ℝ) (yx : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) : ℝ :=
  ∫ x₀, linearGaussianLikelihoodPDF A σ_y yx.1 x₀ * gaussianKernelPDF α σ yx.2 x₀ ∂μ

private lemma continuous_jointLikelihoodKernelProd (A : Matrix κ ι ℝ) (α σ σ_y : ℝ) :
    Continuous fun q : (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
      linearGaussianLikelihoodPDF A σ_y q.1.1 q.2 * gaussianKernelPDF α σ q.1.2 q.2 :=
  ((continuous_linearGaussianLikelihoodPDF_uncurry A σ_y).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
    ((continuous_gaussianKernelPDF_uncurry α σ).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

private lemma integrable_jointLikelihoodKernelProd (μ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ] (A : Matrix κ ι ℝ) (α : ℝ) {σ σ_y : ℝ} (hσ : σ ≠ 0) (hσy : σ_y ≠ 0)
    (yx : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) :
    Integrable (fun x₀ ↦
      linearGaussianLikelihoodPDF A σ_y yx.1 x₀ * gaussianKernelPDF α σ yx.2 x₀) μ := by
  let M : ℝ := (2 * π * σ_y ^ 2) ^ (-(Fintype.card κ : ℝ) / 2) *
    (2 * π * σ ^ 2) ^ (-(Fintype.card ι : ℝ) / 2)
  refine (integrable_const M).mono'
    ((continuous_linearGaussianLikelihoodPDF A σ_y yx.1).mul
      (continuous_gaussianKernelPDF_right α σ yx.2)).aestronglyMeasurable (ae_of_all μ fun x₀ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (linearGaussianLikelihoodPDF_nonneg A σ_y yx.1 x₀)
    (gaussianKernelPDF_nonneg α σ yx.2 x₀))]
  exact mul_le_mul (linearGaussianLikelihoodPDF_le A hσy yx.1 x₀)
    (gaussianKernelPDF_le α hσ yx.2 x₀) (gaussianKernelPDF_nonneg α σ yx.2 x₀) (by positivity)

private lemma jointObsMarginalDensity_eq_mul (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (A : Matrix κ ι ℝ) (α σ_y : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (yx : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) :
    jointObsMarginalDensity μ A α σ σ_y yx =
      noisyLikelihoodDensity μ (linearGaussianLikelihoodPDF A σ_y yx.1) α σ yx.2 *
        gaussianMarginalDensity μ α σ yx.2 := by
  rw [noisyLikelihoodDensity_apply,
    integral_gaussianPosteriorMeasure_eq_div μ α hσ yx.2 (linearGaussianLikelihoodPDF A σ_y yx.1),
    smul_eq_mul, inv_mul_eq_div,
    div_mul_cancel₀ _ (gaussianMarginalDensity_pos μ α hσ yx.2).ne']
  simp_rw [jointObsMarginalDensity, smul_eq_mul, mul_comm (gaussianKernelPDF _ _ _ _)]

private lemma jointObsMarginalDensity_pos (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (A : Matrix κ ι ℝ) (α : ℝ) {σ σ_y : ℝ}
    (hσ : σ ≠ 0) (hσy : σ_y ≠ 0) (yx : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) :
    0 < jointObsMarginalDensity μ A α σ σ_y yx := by
  rw [jointObsMarginalDensity_eq_mul μ A α σ_y hσ yx]
  exact mul_pos
    (noisyLikelihoodDensity_pos μ (linearGaussianLikelihoodPDF_nonneg A σ_y yx.1)
      (integrable_linearGaussianLikelihoodPDF μ A hσy yx.1)
      (integral_linearGaussianLikelihoodPDF_pos μ A hσy yx.1) α hσ yx.2)
    (gaussianMarginalDensity_pos μ α hσ yx.2)

private lemma measurable_jointObsMarginalDensity (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (A : Matrix κ ι ℝ) (α : ℝ) {σ σ_y : ℝ} (hσ : σ ≠ 0) (hσy : σ_y ≠ 0) :
    Measurable fun yx ↦ ENNReal.ofReal (jointObsMarginalDensity μ A α σ σ_y yx) := by
  have hm_prod : Measurable
      (Function.uncurry fun (yx : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) x₀ ↦
        ENNReal.ofReal
          (linearGaussianLikelihoodPDF A σ_y yx.1 x₀ * gaussianKernelPDF α σ yx.2 x₀)) :=
    (continuous_jointLikelihoodKernelProd A α σ σ_y).measurable.ennreal_ofReal
  have heq : (fun yx ↦ ENNReal.ofReal (jointObsMarginalDensity μ A α σ σ_y yx)) =
      fun yx ↦ ∫⁻ x₀, ENNReal.ofReal
        (linearGaussianLikelihoodPDF A σ_y yx.1 x₀ * gaussianKernelPDF α σ yx.2 x₀) ∂μ := by
    ext yx; rw [jointObsMarginalDensity, ofReal_integral_eq_lintegral_ofReal
      (integrable_jointLikelihoodKernelProd μ A α hσ hσy yx)
      (ae_of_all μ fun x₀ ↦ mul_nonneg (linearGaussianLikelihoodPDF_nonneg A σ_y yx.1 x₀)
        (gaussianKernelPDF_nonneg α σ yx.2 x₀))]
  rw [heq]; exact hm_prod.lintegral_prod_right'

private lemma conditionalPosteriorMeasure_linearGaussian_eq_withDensity
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (A : Matrix κ ι ℝ) (α : ℝ) {σ σ_y : ℝ} (hσ : σ ≠ 0) (hσy : σ_y ≠ 0)
    (yx : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) :
    conditionalPosteriorMeasure μ (linearGaussianLikelihoodPDF A σ_y yx.1) α σ yx.2 =
      μ.withDensity fun x₀ ↦ ENNReal.ofReal
        ((jointObsMarginalDensity μ A α σ σ_y yx)⁻¹ *
          (linearGaussianLikelihoodPDF A σ_y yx.1 x₀ * gaussianKernelPDF α σ yx.2 x₀)) := by
  have hL_nn := linearGaussianLikelihoodPDF_nonneg A σ_y yx.1
  have hL_int := integrable_linearGaussianLikelihoodPDF μ A hσy yx.1
  have hL_pos := integral_linearGaussianLikelihoodPDF_pos μ A hσy yx.1
  have hnl := noisyLikelihoodDensity_pos μ hL_nn hL_int hL_pos α hσ yx.2
  have hp := gaussianMarginalDensity_pos μ α hσ yx.2
  have hmL := (continuous_linearGaussianLikelihoodPDF A σ_y yx.1).measurable.ennreal_ofReal
  have hmk := (continuous_gaussianKernelPDF_right α σ yx.2).measurable.ennreal_ofReal
  rw [conditionalPosteriorMeasure_eq_withDensity_posterior μ hL_nn hL_int hL_pos α hσ yx.2,
    gaussianPosteriorMeasure_def,
    inv_smul_withDensity_ofReal μ hnl hp (gaussianKernelPDF_nonneg α σ yx.2)
      hmk.aemeasurable hmL.aemeasurable]
  congr 1; ext x₀; congr 1
  rw [jointObsMarginalDensity_eq_mul μ A α σ_y hσ yx, mul_inv]; ring

/-- Regular conditional posterior Markov kernel sending `(y, x_t)` to
`conditionalPosteriorMeasure μ (linearGaussianLikelihoodPDF A σ_y y) α σ x_t` when `σ ≠ 0` and
`σ_y ≠ 0`, and to `Kernel.const _ μ` on the degenerate boundary. -/
def linearGaussianConditionalPosteriorKernel (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (A : Matrix κ ι ℝ) (α σ σ_y : ℝ) :
    Kernel (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  if h : σ ≠ 0 ∧ σ_y ≠ 0 then
    ⟨fun yx ↦ conditionalPosteriorMeasure μ (linearGaussianLikelihoodPDF A σ_y yx.1) α σ yx.2, by
      rcases h with ⟨hσ, hσy⟩
      have hm_prod : Measurable
          (Function.uncurry fun (yx : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) x₀ ↦
            ENNReal.ofReal
              (linearGaussianLikelihoodPDF A σ_y yx.1 x₀ * gaussianKernelPDF α σ yx.2 x₀)) :=
        (continuous_jointLikelihoodKernelProd A α σ σ_y).measurable.ennreal_ofReal
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have hcoe : (fun yx ↦
          (conditionalPosteriorMeasure μ (linearGaussianLikelihoodPDF A σ_y yx.1) α σ yx.2) s) =
          fun yx ↦ (ENNReal.ofReal (jointObsMarginalDensity μ A α σ σ_y yx))⁻¹ *
            ∫⁻ x₀, ENNReal.ofReal
              (linearGaussianLikelihoodPDF A σ_y yx.1 x₀ * gaussianKernelPDF α σ yx.2 x₀)
              ∂(μ.restrict s) := by
        ext yx
        have hpos := jointObsMarginalDensity_pos μ A α hσ hσy yx
        have hm_yx : Measurable fun x₀ ↦ ENNReal.ofReal
            (linearGaussianLikelihoodPDF A σ_y yx.1 x₀ * gaussianKernelPDF α σ yx.2 x₀) :=
          (measurable_mul.comp
            ((continuous_linearGaussianLikelihoodPDF A σ_y yx.1).measurable.prodMk
              (continuous_gaussianKernelPDF_right α σ yx.2).measurable)).ennreal_ofReal
        rw [conditionalPosteriorMeasure_linearGaussian_eq_withDensity μ A α hσ hσy yx,
          withDensity_apply _ hs, ← ENNReal.ofReal_inv_of_pos hpos, ← lintegral_const_mul _ hm_yx]
        exact lintegral_congr fun _ ↦ ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)
      rw [hcoe]
      exact (measurable_jointObsMarginalDensity μ A α hσ hσy).inv.mul hm_prod.lintegral_prod_right'⟩
  else Kernel.const _ μ

/-- Evaluation of `linearGaussianConditionalPosteriorKernel` when `σ ≠ 0` and `σ_y ≠ 0`. -/
@[simp]
theorem linearGaussianConditionalPosteriorKernel_apply_of_ne_zero
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] (A : Matrix κ ι ℝ) (α : ℝ)
    {σ σ_y : ℝ} (hσ : σ ≠ 0) (hσy : σ_y ≠ 0) (yx : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) :
    linearGaussianConditionalPosteriorKernel μ A α σ σ_y yx =
      conditionalPosteriorMeasure μ (linearGaussianLikelihoodPDF A σ_y yx.1) α σ yx.2 := by
  simp [linearGaussianConditionalPosteriorKernel, hσ, hσy]

/-- `linearGaussianConditionalPosteriorKernel μ A α σ σ_y` is a Markov kernel. -/
instance isMarkovKernel_linearGaussianConditionalPosteriorKernel
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] (A : Matrix κ ι ℝ)
    (α σ σ_y : ℝ) : IsMarkovKernel (linearGaussianConditionalPosteriorKernel μ A α σ σ_y) := by
  by_cases h : σ ≠ 0 ∧ σ_y ≠ 0
  · rcases h with ⟨hσ, hσy⟩; refine ⟨fun yx ↦ ?_⟩
    rw [linearGaussianConditionalPosteriorKernel_apply_of_ne_zero μ A α hσ hσy yx]
    exact isProbabilityMeasure_conditionalPosteriorMeasure μ
      (linearGaussianLikelihoodPDF_nonneg A σ_y yx.1)
      (integrable_linearGaussianLikelihoodPDF μ A hσy yx.1)
      (integral_linearGaussianLikelihoodPDF_pos μ A hσy yx.1) α hσ yx.2
  · rw [show linearGaussianConditionalPosteriorKernel μ A α σ σ_y = Kernel.const _ μ by
      simp [linearGaussianConditionalPosteriorKernel, h]]; infer_instance

private lemma lintegral_jointDiffusionInverseMeasure_linearGaussian
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (A : Matrix κ ι ℝ) (α : ℝ) {σ σ_y : ℝ} (hσ : σ ≠ 0) (hσy : σ_y ≠ 0)
    (f : (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) × EuclideanSpace ℝ ι → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(jointDiffusionInverseMeasure μ (linearGaussianLikelihoodKernel A σ_y) α σ) =
      ∫⁻ x₀, ∫⁻ yx : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι,
        f ((x₀, yx.1), yx.2) * ENNReal.ofReal
          (linearGaussianLikelihoodPDF A σ_y yx.1 x₀ * gaussianKernelPDF α σ yx.2 x₀)
        ∂volume ∂μ := by
  have hfst_m : Measurable (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ →
      EuclideanSpace ℝ ι) := measurable_fst
  let K_x : Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι) :=
    (forwardGaussianKernelK α σ).comap Prod.fst hfst_m
  have h1 : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      ∫⁻ x_t, f (p, x_t) ∂(K_x p)) :=
    (show Measurable (Function.uncurry fun p x_t ↦ f (p, x_t)) from hf).lintegral_kernel_prod_right
  rw [jointDiffusionInverseMeasure_apply, Measure.lintegral_compProd hf,
    Measure.lintegral_compProd h1]
  refine lintegral_congr fun x₀ ↦ ?_
  have hm_ly : Measurable fun y ↦ ENNReal.ofReal (linearGaussianLikelihoodPDF A σ_y y x₀) :=
    ((continuous_linearGaussianLikelihoodPDF_uncurry A σ_y).comp
      (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal
  have hm_kx : Measurable fun x_t ↦ ENNReal.ofReal (gaussianKernelPDF α σ x_t x₀) :=
    (continuous_gaussianKernelPDF_left α σ x₀).measurable.ennreal_ofReal
  have hm_f0 : Measurable fun yx : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
      f ((x₀, yx.1), yx.2) :=
    hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hm_d0 : Measurable fun yx : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (linearGaussianLikelihoodPDF A σ_y yx.1 x₀ * gaussianKernelPDF α σ yx.2 x₀) :=
    ((continuous_jointLikelihoodKernelProd A α σ σ_y).comp
      (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal
  have hm_h1 : Measurable fun b : EuclideanSpace ℝ κ ↦ ∫⁻ x_t, f ((x₀, b), x_t) ∂(K_x (x₀, b)) :=
    h1.comp (measurable_const.prodMk measurable_id)
  rw [linearGaussianLikelihoodKernel_eq_withDensity A hσy x₀,
    lintegral_withDensity_eq_lintegral_mul _ hm_ly hm_h1,
    Measure.volume_eq_prod (EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι),
    lintegral_prod (fun yx ↦ f ((x₀, yx.1), yx.2) *
      ENNReal.ofReal (linearGaussianLikelihoodPDF A σ_y yx.1 x₀ * gaussianKernelPDF α σ yx.2 x₀))
      (measurable_mul.comp (hm_f0.prodMk hm_d0)).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  have hm_fy : Measurable fun x_t : EuclideanSpace ℝ ι ↦ f ((x₀, y), x_t) :=
    hf.comp (measurable_const.prodMk measurable_id)
  dsimp only [Pi.mul_apply, K_x]
  rw [Kernel.comap_apply, forwardGaussianKernelK_apply,
    forwardGaussianKernel_eq_withDensity α hσ x₀,
    lintegral_withDensity_eq_lintegral_mul _ hm_kx hm_fy,
    ← lintegral_const_mul _ (hm_kx.mul hm_fy)]
  refine lintegral_congr fun x_t ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (linearGaussianLikelihoodPDF_nonneg A σ_y y x₀)]; ring

private lemma map_obs_jointDiffusionInverseMeasure_eq_withDensity
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (A : Matrix κ ι ℝ) (α : ℝ) {σ σ_y : ℝ} (hσ : σ ≠ 0) (hσy : σ_y ≠ 0) :
    (jointDiffusionInverseMeasure μ (linearGaussianLikelihoodKernel A σ_y) α σ).map
        (fun ω ↦ (ω.1.2, ω.2)) =
      volume.withDensity fun yx ↦ ENNReal.ofReal (jointObsMarginalDensity μ A α σ σ_y yx) := by
  let proj : (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) × EuclideanSpace ℝ ι →
      EuclideanSpace ℝ κ × EuclideanSpace ℝ ι := fun ω ↦ (ω.1.2, ω.2)
  have hproj : Measurable proj := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hm_prod := (continuous_jointLikelihoodKernelProd A α σ σ_y).measurable.ennreal_ofReal
  refine Measure.ext fun E hE ↦ ?_
  rw [← lintegral_indicator_one hE,
    lintegral_map (f := fun z ↦ E.indicator 1 z) (measurable_const.indicator hE) hproj,
    lintegral_jointDiffusionInverseMeasure_linearGaussian μ A α hσ hσy
      (fun ω ↦ E.indicator 1 (proj ω)) ((measurable_const.indicator hE).comp hproj),
    withDensity_apply _ hE, ← lintegral_indicator hE]
  have hm_cur : Measurable (Function.uncurry fun x₀ (yx : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) ↦
      E.indicator 1 yx * ENNReal.ofReal
        (linearGaussianLikelihoodPDF A σ_y yx.1 x₀ * gaussianKernelPDF α σ yx.2 x₀)) :=
    measurable_mul.comp
      (((measurable_const.indicator hE).comp measurable_snd).prodMk (hm_prod.comp measurable_swap))
  rw [lintegral_lintegral_swap hm_cur.aemeasurable]
  refine lintegral_congr fun yx ↦ ?_
  by_cases hyx : yx ∈ E
  · simp only [Set.indicator_of_mem hyx, Pi.one_apply, one_mul]
    rw [jointObsMarginalDensity, ofReal_integral_eq_lintegral_ofReal
      (integrable_jointLikelihoodKernelProd μ A α hσ hσy yx)
      (ae_of_all μ fun x₀ ↦ mul_nonneg (linearGaussianLikelihoodPDF_nonneg A σ_y yx.1 x₀)
        (gaussianKernelPDF_nonneg α σ yx.2 x₀))]
  · simp [Set.indicator_of_notMem hyx]

/-- Disintegration identity for the joint observation-signal distribution under
`jointDiffusionInverseMeasure μ (linearGaussianLikelihoodKernel A σ_y) α σ` (`σ ≠ 0`, `σ_y ≠ 0`). -/
theorem compProd_map_obs_jointDiffusionInverseMeasure_eq
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (A : Matrix κ ι ℝ) (α : ℝ) {σ σ_y : ℝ} (hσ : σ ≠ 0) (hσy : σ_y ≠ 0) :
    ((jointDiffusionInverseMeasure μ (linearGaussianLikelihoodKernel A σ_y) α σ).map
        (fun ω ↦ (ω.1.2, ω.2))) ⊗ₘ
      linearGaussianConditionalPosteriorKernel μ A α σ σ_y =
      (jointDiffusionInverseMeasure μ (linearGaussianLikelihoodKernel A σ_y) α σ).map
        (fun ω ↦ ((ω.1.2, ω.2), ω.1.1)) := by
  let P := jointDiffusionInverseMeasure μ (linearGaussianLikelihoodKernel A σ_y) α σ
  let projObs : (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) × EuclideanSpace ℝ ι →
      EuclideanSpace ℝ κ × EuclideanSpace ℝ ι := fun ω ↦ (ω.1.2, ω.2)
  let projAll : (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) × EuclideanSpace ℝ ι →
      (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι :=
    fun ω ↦ ((ω.1.2, ω.2), ω.1.1)
  have hprojObs : Measurable projObs := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hprojAll : Measurable projAll := hprojObs.prodMk (measurable_fst.comp measurable_fst)
  have _ : IsProbabilityMeasure (P.map projObs) :=
    ⟨by rw [Measure.map_apply hprojObs MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hm_prod := (continuous_jointLikelihoodKernelProd A α σ σ_y).measurable.ennreal_ofReal
  refine Measure.ext fun B hB ↦ ?_
  have hlhs : ((P.map projObs) ⊗ₘ linearGaussianConditionalPosteriorKernel μ A α σ σ_y) B =
      ∫⁻ q, B.indicator (fun q ↦ ENNReal.ofReal
        (linearGaussianLikelihoodPDF A σ_y q.1.1 q.2 * gaussianKernelPDF α σ q.1.2 q.2)) q
        ∂(volume.prod μ) := by
    rw [Measure.compProd_apply hB,
      map_obs_jointDiffusionInverseMeasure_eq_withDensity μ A α hσ hσy,
      lintegral_withDensity_eq_lintegral_mul _
        (measurable_jointObsMarginalDensity μ A α hσ hσy) (Kernel.measurable_kernel_prodMk_left hB),
      lintegral_prod _ (hm_prod.indicator hB).aemeasurable]
    refine lintegral_congr fun yx ↦ ?_
    have hsl : MeasurableSet (Prod.mk yx ⁻¹' B) :=
      hB.preimage (measurable_const.prodMk measurable_id)
    have hm_yx : Measurable fun x₀ ↦ ENNReal.ofReal
        ((jointObsMarginalDensity μ A α σ σ_y yx)⁻¹ *
          (linearGaussianLikelihoodPDF A σ_y yx.1 x₀ * gaussianKernelPDF α σ yx.2 x₀)) :=
      ((measurable_mul.comp
        ((continuous_linearGaussianLikelihoodPDF A σ_y yx.1).measurable.prodMk
          (continuous_gaussianKernelPDF_right α σ yx.2).measurable)).const_mul
        (jointObsMarginalDensity μ A α σ σ_y yx)⁻¹).ennreal_ofReal
    dsimp only [Pi.mul_apply]
    rw [linearGaussianConditionalPosteriorKernel_apply_of_ne_zero μ A α hσ hσy yx,
      conditionalPosteriorMeasure_linearGaussian_eq_withDensity μ A α hσ hσy yx,
      withDensity_apply _ hsl, ← lintegral_indicator hsl,
      ← lintegral_const_mul _ (hm_yx.indicator hsl)]
    refine lintegral_congr fun x₀ ↦ ?_
    have hpos := jointObsMarginalDensity_pos μ A α hσ hσy yx
    by_cases hmem : (yx, x₀) ∈ B
    · have hx₀ : x₀ ∈ Prod.mk yx ⁻¹' B := hmem
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hx₀, ← ENNReal.ofReal_mul hpos.le]
      congr 1; field_simp [hpos.ne']
    · have hx₀ : x₀ ∉ Prod.mk yx ⁻¹' B := hmem
      simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hx₀]
  have hrhs : (P.map projAll) B =
      ∫⁻ q, B.indicator (fun q ↦ ENNReal.ofReal
        (linearGaussianLikelihoodPDF A σ_y q.1.1 q.2 * gaussianKernelPDF α σ q.1.2 q.2)) q
        ∂(volume.prod μ) := by
    rw [← lintegral_indicator_one hB,
      lintegral_map (f := fun z ↦ B.indicator 1 z) (measurable_const.indicator hB) hprojAll,
      lintegral_jointDiffusionInverseMeasure_linearGaussian μ A α hσ hσy
        (fun ω ↦ B.indicator 1 (projAll ω)) ((measurable_const.indicator hB).comp hprojAll),
      lintegral_prod_symm _ (hm_prod.indicator hB).aemeasurable]
    refine lintegral_congr fun x₀ ↦ lintegral_congr fun yx ↦ ?_
    by_cases hmem : (yx, x₀) ∈ B <;> simp [projAll, hmem]
  exact hlhs.trans hrhs.symm

/-- Regular conditional distribution identification: under `jointDiffusionInverseMeasure` with
linear Gaussian likelihood, `condDistrib` of `x₀` given `(y, x_t)` agrees almost everywhere with
`linearGaussianConditionalPosteriorKernel μ A α σ σ_y`. -/
theorem condDistrib_jointDiffusionInverseMeasure_ae_eq (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (A : Matrix κ ι ℝ) (α : ℝ) {σ σ_y : ℝ} (hσ : σ ≠ 0) (hσy : σ_y ≠ 0) :
    condDistrib (fun ω ↦ ω.1.1) (fun ω ↦ (ω.1.2, ω.2))
        (jointDiffusionInverseMeasure μ (linearGaussianLikelihoodKernel A σ_y) α σ) =ᵐ[
      (jointDiffusionInverseMeasure μ (linearGaussianLikelihoodKernel A σ_y) α σ).map
        (fun ω ↦ (ω.1.2, ω.2))]
      linearGaussianConditionalPosteriorKernel μ A α σ σ_y :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    (measurable_fst.comp measurable_fst)
    (compProd_map_obs_jointDiffusionInverseMeasure_eq μ A α hσ hσy).symm

/-- Almost-everywhere Conditional Tweedie mean formula for Mathlib's `condDistrib` on
`jointDiffusionInverseMeasure μ (linearGaussianLikelihoodKernel A σ_y) α σ`. -/
theorem conditional_tweedie_condDistrib_mean_ae_eq (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (A : Matrix κ ι ℝ) {α σ σ_y : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0)
    (hσy : σ_y ≠ 0) :
    (fun yx ↦ ∫ x₀, x₀ ∂(condDistrib (fun ω ↦ ω.1.1) (fun ω ↦ (ω.1.2, ω.2))
        (jointDiffusionInverseMeasure μ (linearGaussianLikelihoodKernel A σ_y) α σ) yx)) =ᵐ[
      (jointDiffusionInverseMeasure μ (linearGaussianLikelihoodKernel A σ_y) α σ).map
        (fun ω ↦ (ω.1.2, ω.2))]
      fun yx ↦ ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ yx.2) +
        (σ ^ 2 / α) • ∇ (fun z ↦ Real.log
          (noisyLikelihoodDensity μ (linearGaussianLikelihoodPDF A σ_y yx.1) α σ z)) yx.2 := by
  filter_upwards [condDistrib_jointDiffusionInverseMeasure_ae_eq μ A α hσ hσy] with yx hyx
  rw [hyx, linearGaussianConditionalPosteriorKernel_apply_of_ne_zero μ A α hσ hσy yx,
    conditional_tweedie_mean_linearGaussian_eq μ A hα hσ hσy yx.1 yx.2]

end LinearGaussianModel

/-! ### 3. Plug-In Denoiser and Gaussian Likelihood Approximations (DPS, ΠGDM, DMPS) -/

section PlugInDenoiser

variable {ι : Type*}

/-- Plug-in Tweedie clean-signal estimator
$\hat{\bm{x}}_0(\bm{x}_t) = \alpha^{-1}(\bm{x}_t + \sigma^2 \bm{s})$ associated with score `s`. -/
def tweediePlugInDenoiser (α σ : ℝ) (x_t s : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  α⁻¹ • (x_t + σ ^ 2 • s)

/-- Defining equation for `tweediePlugInDenoiser`. -/
theorem tweediePlugInDenoiser_def :
    tweediePlugInDenoiser (ι := ι) = fun α σ x_t s ↦ α⁻¹ • (x_t + σ ^ 2 • s) := by
  unfold tweediePlugInDenoiser; rfl

/-- Evaluation formula for `tweediePlugInDenoiser`. -/
@[simp, grind =]
theorem tweediePlugInDenoiser_apply (α σ : ℝ) (x_t s : EuclideanSpace ℝ ι) :
    tweediePlugInDenoiser α σ x_t s = α⁻¹ • (x_t + σ ^ 2 • s) := by
  unfold tweediePlugInDenoiser; rfl

/-- Evaluating `tweediePlugInDenoiser` at the exact marginal score recovers the posterior mean
`∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t)` when `α ≠ 0` and `σ ≠ 0`. -/
theorem tweediePlugInDenoiser_eq_posteriorMean [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0)
    (hσ : σ ≠ 0) (x_t : EuclideanSpace ℝ ι) :
    tweediePlugInDenoiser α σ x_t
        (∇ (fun z ↦ Real.log (gaussianMarginalDensity μ α σ z)) x_t) =
      ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t) := by
  rw [tweediePlugInDenoiser_apply, tweedie_mean_eq μ hα hσ x_t]

end PlugInDenoiser

section PGDMCovMatrix

/-- $\Pi$GDM measurement-space covariance matrix
$\sigma_y^2 \bm{I} + r_t^2 \bm{A}\bm{A}^{\mathsf{T}}$. -/
def pgdmCovMatrix {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (σ_y r_t : ℝ) : Matrix κ κ ℝ :=
  σ_y ^ 2 • (1 : Matrix κ κ ℝ) + r_t ^ 2 • (A * Aᵀ)

/-- Defining equation for `pgdmCovMatrix`. -/
theorem pgdmCovMatrix_def {ι κ : Type*} [Fintype ι] [DecidableEq κ] :
    pgdmCovMatrix (ι := ι) (κ := κ) = fun A σ_y r_t ↦
      σ_y ^ 2 • (1 : Matrix κ κ ℝ) + r_t ^ 2 • (A * Aᵀ) := by
  unfold pgdmCovMatrix; rfl

/-- Evaluation formula for `pgdmCovMatrix`. -/
@[simp, grind =]
theorem pgdmCovMatrix_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (σ_y r_t : ℝ) :
    pgdmCovMatrix A σ_y r_t = σ_y ^ 2 • (1 : Matrix κ κ ℝ) + r_t ^ 2 • (A * Aᵀ) := by
  unfold pgdmCovMatrix; rfl

/-- `pgdmCovMatrix A σ_y r_t` is positive semidefinite for all `σ_y` and `r_t`. -/
theorem posSemidef_pgdmCovMatrix {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (σ_y r_t : ℝ) : (pgdmCovMatrix A σ_y r_t).PosSemidef := by
  cases nonempty_fintype κ; rw [pgdmCovMatrix_apply]
  have hAA : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  exact (Matrix.PosSemidef.one.smul (by positivity)).add (hAA.smul (by positivity))

/-- `pgdmCovMatrix A σ_y r_t` is positive definite whenever `σ_y ≠ 0`. -/
theorem posDef_pgdmCovMatrix {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) {σ_y : ℝ} (hσy : σ_y ≠ 0) (r_t : ℝ) :
    (pgdmCovMatrix A σ_y r_t).PosDef := by
  cases nonempty_fintype κ; rw [pgdmCovMatrix_apply]
  have hAA : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  exact (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσy)).add_posSemidef (hAA.smul (by positivity))

/-- `pgdmCovMatrix A σ_y r_t` is invertible whenever `σ_y ≠ 0`. -/
theorem isUnit_pgdmCovMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) {σ_y : ℝ} (hσy : σ_y ≠ 0) (r_t : ℝ) : IsUnit (pgdmCovMatrix A σ_y r_t) :=
  (posDef_pgdmCovMatrix A hσy r_t).isUnit

end PGDMCovMatrix

section GaussianMarginalization

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma inner_toEuclideanLin_transpose_local (A : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  simpa only [← h, real_inner_comm] using (LinearMap.adjoint_inner_left A.toEuclideanLin v u).symm

/-- Exact Gaussian linear marginalization: pushing a Gaussian surrogate posterior
`multivariateGaussian m C` (`C.PosSemidef`) through `linearGaussianLikelihoodKernel A σ_y` yields
`multivariateGaussian (A.toEuclideanLin m) (σ_y ^ 2 • 1 + A * C * Aᵀ)`. -/
theorem bind_multivariateGaussian_linearGaussianLikelihoodKernel (m : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (A : Matrix κ ι ℝ) (σ_y : ℝ) :
    (multivariateGaussian m C).bind (linearGaussianLikelihoodKernel A σ_y) =
      multivariateGaussian (A.toEuclideanLin m) (σ_y ^ 2 • (1 : Matrix κ κ ℝ) + A * C * Aᵀ) := by
  let ρ := multivariateGaussian m C
  let K := linearGaussianLikelihoodKernel A σ_y
  have _ : IsProbabilityMeasure (ρ.bind K) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ K.measurable.aemeasurable]; simp [K, ρ]⟩
  have hS_noise : (σ_y ^ 2 • (1 : Matrix κ κ ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ_y)
  have hACA : (A * C * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC.mul_mul_conjTranspose_same A
  have hS_out : (σ_y ^ 2 • (1 : Matrix κ κ ℝ) + A * C * Aᵀ).PosSemidef := hS_noise.add hACA
  apply Measure.ext_of_charFun; funext t
  rw [Measure.charFun_bind ρ K.measurable.aemeasurable t, charFun_multivariateGaussian hS_out t]
  have hint_fn : (fun x₀ : EuclideanSpace ℝ ι ↦ charFun (K x₀) t) = fun x₀ ↦
      Complex.exp (-((t.ofLp ⬝ᵥ (σ_y ^ 2 • (1 : Matrix κ κ ℝ)) *ᵥ t.ofLp : ℝ) : ℂ) / 2) *
        Complex.exp ((⟪x₀, Aᵀ.toEuclideanLin t⟫_ℝ : ℂ) * Complex.I) := by
    ext x₀; dsimp only [K]
    rw [linearGaussianLikelihoodKernel_apply, charFun_multivariateGaussian hS_noise t,
      inner_toEuclideanLin_transpose_local A t x₀, real_inner_comm _ x₀,
      sub_eq_neg_add, neg_div, Complex.exp_add]
  rw [hint_fn, integral_const_mul, ← charFun_apply, charFun_multivariateGaussian hC,
    ← Complex.exp_add]
  congr 1
  have hmean : ⟪Aᵀ.toEuclideanLin t, m⟫_ℝ = ⟪t, A.toEuclideanLin m⟫_ℝ :=
    (inner_toEuclideanLin_transpose_local A t m).symm
  have hquad : (Aᵀ.toEuclideanLin t).ofLp ⬝ᵥ C *ᵥ (Aᵀ.toEuclideanLin t).ofLp =
      t.ofLp ⬝ᵥ (A * C * Aᵀ) *ᵥ t.ofLp := by
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec t.ofLp (A * C * Aᵀ), ← Matrix.vecMul_vecMul t.ofLp (A * C) Aᵀ,
      ← Matrix.dotProduct_mulVec (t.ofLp ᵥ* (A * C)) Aᵀ t.ofLp, Matrix.mulVec_transpose]
  rw [hmean, hquad]
  simp only [Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]; ring

/-- **DPS approximate noisy likelihood**: integrating `linearGaussianLikelihoodKernel A σ_y`
against `Measure.dirac x₀_hat` yields
`multivariateGaussian (A.toEuclideanLin x₀_hat) (σ_y ^ 2 • 1)`. -/
theorem dps_approxLikelihood_eq (A : Matrix κ ι ℝ) (σ_y : ℝ) (x₀_hat : EuclideanSpace ℝ ι) :
    (Measure.dirac x₀_hat).bind (linearGaussianLikelihoodKernel A σ_y) =
      multivariateGaussian (A.toEuclideanLin x₀_hat) (σ_y ^ 2 • (1 : Matrix κ κ ℝ)) := by
  rw [← TauCeti.Probability.multivariateGaussian_zero_right x₀_hat,
    bind_multivariateGaussian_linearGaussianLikelihoodKernel x₀_hat Matrix.PosSemidef.zero A σ_y]
  simp

/-- **$\Pi$GDM approximate noisy likelihood**: integrating `linearGaussianLikelihoodKernel A σ_y`
against `multivariateGaussian x₀_hat (r_t ^ 2 • 1)` yields
`multivariateGaussian (A.toEuclideanLin x₀_hat) (σ_y ^ 2 • 1 + r_t ^ 2 • (A * Aᵀ))`. -/
theorem pgdm_approxLikelihood_eq (A : Matrix κ ι ℝ) (σ_y r_t : ℝ) (x₀_hat : EuclideanSpace ℝ ι) :
    (multivariateGaussian x₀_hat (r_t ^ 2 • (1 : Matrix ι ι ℝ))).bind
        (linearGaussianLikelihoodKernel A σ_y) =
      multivariateGaussian (A.toEuclideanLin x₀_hat)
        (σ_y ^ 2 • (1 : Matrix κ κ ℝ) + r_t ^ 2 • (A * Aᵀ)) := by
  rw [bind_multivariateGaussian_linearGaussianLikelihoodKernel x₀_hat
    (Matrix.PosSemidef.one.smul (sq_nonneg r_t)) A σ_y]
  simp [Matrix.mul_smul, Matrix.smul_mul]

/-- **DMPS approximate noisy likelihood**: integrating `linearGaussianLikelihoodKernel A σ_y`
against `multivariateGaussian (α_t⁻¹ • x_t) ((σ_t ^ 2 / α_t ^ 2) • 1)` yields
`multivariateGaussian (α_t⁻¹ • A.toEuclideanLin x_t)
  (σ_y ^ 2 • 1 + (σ_t ^ 2 / α_t ^ 2) • (A * Aᵀ))`. -/
theorem dmps_approxLikelihood_eq (A : Matrix κ ι ℝ) (σ_y α_t σ_t : ℝ) (x_t : EuclideanSpace ℝ ι) :
    (multivariateGaussian (α_t⁻¹ • x_t) ((σ_t ^ 2 / α_t ^ 2) • (1 : Matrix ι ι ℝ))).bind
        (linearGaussianLikelihoodKernel A σ_y) =
      multivariateGaussian (α_t⁻¹ • A.toEuclideanLin x_t)
        (σ_y ^ 2 • (1 : Matrix κ κ ℝ) + (σ_t ^ 2 / α_t ^ 2) • (A * Aᵀ)) := by
  rw [bind_multivariateGaussian_linearGaussianLikelihoodKernel (α_t⁻¹ • x_t)
    (Matrix.PosSemidef.one.smul (by positivity)) A σ_y]
  simp [map_smul, Matrix.mul_smul, Matrix.smul_mul]

end GaussianMarginalization

/-! ### 4. ΠGDM and DMPS Score-Gradient Formulas and DMPS/MAP Equivalence -/

section PGDMAndDMPSGradients

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma hasFDerivAt_log_multivariateGaussianPDFReal_mean
    {S : Matrix κ κ ℝ} (hS : S.PosDef) (y m₀ : EuclideanSpace ℝ κ) :
    HasFDerivAt (fun m ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S y))
      (innerSL ℝ (S⁻¹.toEuclideanLin (y - m₀))) m₀ := by
  let M : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ := S⁻¹.toEuclideanLin.toContinuousLinearMap
  have hSt : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hSinv_t : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
  have hsymm : ∀ u v : EuclideanSpace ℝ κ, ⟪u, M v⟫_ℝ = ⟪M u, v⟫_ℝ := fun u v ↦ by
    change ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ = ⟪S⁻¹.toEuclideanLin u, v⟫_ℝ
    rw [inner_toEuclideanLin_transpose_local S⁻¹ u v, hSinv_t]
  let c : ℝ := (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hc_pos : 0 < c := by have := hS.det_pos; positivity
  have hlog : (fun m ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S y)) =
      fun m ↦ Real.log c + -(1 / 2 : ℝ) * ⟪y - m, M (y - m)⟫_ℝ := by
    ext m; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [c, M, LinearMap.coe_toContinuousLinearMap']
    rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hu : HasFDerivAt (fun m : EuclideanSpace ℝ κ ↦ y - m)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) m₀ :=
    ((hasFDerivAt_const y m₀).sub (hasFDerivAt_id m₀)).congr_fderiv (by ext h; simp)
  have hv : HasFDerivAt (fun m : EuclideanSpace ℝ κ ↦ M (y - m)) (-M) m₀ :=
    (M.hasFDerivAt.comp m₀ hu).congr_fderiv (by ext h; simp)
  have hquad : HasFDerivAt (fun m : EuclideanSpace ℝ κ ↦ ⟪y - m, M (y - m)⟫_ℝ)
      (-(2 : ℝ) • innerSL ℝ (M (y - m₀))) m₀ := by
    refine (hu.inner ℝ hv).congr_fderiv ?_; ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, neg_apply, ContinuousLinearMap.id_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, inner_neg_left, inner_neg_right]
    rw [hsymm (y - m₀) h, real_inner_comm h (M (y - m₀))]; ring
  rw [hlog]
  refine ((hasFDerivAt_const (Real.log c) m₀).add (hquad.const_mul (-(1 / 2 : ℝ)))).congr_fderiv ?_
  ext h
  simp only [add_apply, zero_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, M,
    LinearMap.coe_toContinuousLinearMap']
  ring

private lemma inv_smul_matrix_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) {c : ℝ} (hc : c ≠ 0) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv M hdet]

omit [DecidableEq ι] [Fintype κ] in
private lemma regularizedNormalMatrix_transpose_eq_smul_pgdmCovMatrix
    (A : Matrix κ ι ℝ) {α_t : ℝ} (hα : α_t ≠ 0) (σ_y σ_t : ℝ) :
    regularizedNormalMatrix Aᵀ α_t σ_y σ_t = α_t ^ 2 • pgdmCovMatrix A σ_y (σ_t / α_t) := by
  simp only [regularizedNormalMatrix_apply, pgdmCovMatrix_apply, Matrix.transpose_transpose,
    div_pow, smul_add, smul_smul, mul_div_cancel₀ _ (pow_ne_zero 2 hα)]

/-- **$\Pi$GDM noisy log-likelihood gradient**: for any differentiable score field `s` with
Fréchet derivative `Ds` at `x_t` and plug-in denoiser
`x₀_hat z = tweediePlugInDenoiser α_t σ_t z (s z)` (`α_t ≠ 0`, `σ_y ≠ 0`), the spatial gradient
of `z ↦ Real.log (multivariateGaussianPDFReal (A (x₀_hat z)) (pgdmCovMatrix A σ_y (σ_t / α_t)) y)`
at `x_t` has residual factor `y - A (x₀_hat x_t)` pulled back through `(pgdmCovMatrix ...)⁻¹`,
`Aᵀ`, and `α_t⁻¹ • (id + σ_t ^ 2 • adjoint Ds)`. -/
theorem hasGradientAt_log_pgdmGaussianPDF
    (A : Matrix κ ι ℝ) {α_t σ_y : ℝ} (hα : α_t ≠ 0) (hσy : σ_y ≠ 0) (σ_t : ℝ)
    {s : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {Ds : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    {x_t : EuclideanSpace ℝ ι} (hs : HasFDerivAt s Ds x_t) (y : EuclideanSpace ℝ κ) :
    let x₀_hat := fun z ↦ tweediePlugInDenoiser α_t σ_t z (s z)
    HasGradientAt
      (fun z ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (A.toEuclideanLin (x₀_hat z)) (pgdmCovMatrix A σ_y (σ_t / α_t)) y))
      (α_t⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
          σ_t ^ 2 • ContinuousLinearMap.adjoint Ds)
        (Aᵀ.toEuclideanLin ((pgdmCovMatrix A σ_y (σ_t / α_t))⁻¹.toEuclideanLin
          (y - A.toEuclideanLin (x₀_hat x_t))))) x_t := by
  intro x₀_hat
  let A_clm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ := A.toEuclideanLin.toContinuousLinearMap
  have hS : (pgdmCovMatrix A σ_y (σ_t / α_t)).PosDef := by
    have hreg := (posDef_regularizedNormalMatrix Aᵀ hα hσy σ_t).smul
      (inv_pos.mpr (sq_pos_of_ne_zero hα))
    rw [regularizedNormalMatrix_transpose_eq_smul_pgdmCovMatrix A hα σ_y σ_t, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hα), one_smul] at hreg; exact hreg
  have hx₀ : HasFDerivAt x₀_hat
      (α_t⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) + σ_t ^ 2 • Ds)) x_t := by
    change HasFDerivAt (fun z ↦ α_t⁻¹ • (z + σ_t ^ 2 • s z)) _ x_t
    exact ((hasFDerivAt_id x_t).add (hs.const_smul (σ_t ^ 2))).const_smul α_t⁻¹
  have hlog := (hasFDerivAt_log_multivariateGaussianPDFReal_mean hS y
    (A.toEuclideanLin (x₀_hat x_t))).comp x_t (A_clm.hasFDerivAt.comp x_t hx₀)
  rw [hasGradientAt_iff_hasFDerivAt]; refine hlog.congr_fderiv ?_; ext h
  set r := (pgdmCovMatrix A σ_y (σ_t / α_t))⁻¹.toEuclideanLin
    (y - A.toEuclideanLin (x₀_hat x_t))
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, toDual_apply_apply, A_clm,
    LinearMap.coe_toContinuousLinearMap']
  rw [inner_toEuclideanLin_transpose_local A r _, inner_smul_right, inner_add_right,
    inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left Ds h (Aᵀ.toEuclideanLin r),
    inner_smul_left, inner_add_left, inner_smul_left]
  simp only [conj_trivial]

/-- **$\Pi$GDM negative log-likelihood gradient**: differentiating `-Real.log p(y | x_t)` flips
the residual to `A (x₀_hat x_t) - y`. -/
theorem hasGradientAt_neg_log_pgdmGaussianPDF
    (A : Matrix κ ι ℝ) {α_t σ_y : ℝ} (hα : α_t ≠ 0) (hσy : σ_y ≠ 0) (σ_t : ℝ)
    {s : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {Ds : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    {x_t : EuclideanSpace ℝ ι} (hs : HasFDerivAt s Ds x_t) (y : EuclideanSpace ℝ κ) :
    let x₀_hat := fun z ↦ tweediePlugInDenoiser α_t σ_t z (s z)
    HasGradientAt
      (fun z ↦ -Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (A.toEuclideanLin (x₀_hat z)) (pgdmCovMatrix A σ_y (σ_t / α_t)) y))
      (α_t⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
          σ_t ^ 2 • ContinuousLinearMap.adjoint Ds)
        (Aᵀ.toEuclideanLin ((pgdmCovMatrix A σ_y (σ_t / α_t))⁻¹.toEuclideanLin
          (A.toEuclideanLin (x₀_hat x_t) - y)))) x_t := by
  intro x₀_hat
  have hg := (hasGradientAt_log_pgdmGaussianPDF A hα hσy σ_t hs y).hasFDerivAt.neg
  rw [hasGradientAt_iff_hasFDerivAt]; refine hg.congr_fderiv ?_; ext h
  simp only [neg_apply, toDual_apply_apply]
  rw [← neg_sub y (A.toEuclideanLin (x₀_hat x_t)), map_neg, map_neg, map_neg, smul_neg,
    inner_neg_left]

/-- **DMPS noisy log-likelihood gradient**: specializing $\Pi$GDM to zero score `s = 0` yields
gradient `α_t⁻¹ • Aᵀ ((pgdmCovMatrix A σ_y (σ_t / α_t))⁻¹ (y - α_t⁻¹ • A x_t))`. -/
theorem hasGradientAt_log_dmpsGaussianPDF (A : Matrix κ ι ℝ) {α_t σ_y : ℝ} (hα : α_t ≠ 0)
    (hσy : σ_y ≠ 0) (σ_t : ℝ) (x_t : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    HasGradientAt
      (fun z ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (α_t⁻¹ • A.toEuclideanLin z) (pgdmCovMatrix A σ_y (σ_t / α_t)) y))
      (α_t⁻¹ • Aᵀ.toEuclideanLin ((pgdmCovMatrix A σ_y (σ_t / α_t))⁻¹.toEuclideanLin
        (y - α_t⁻¹ • A.toEuclideanLin x_t))) x_t := by
  simpa [tweediePlugInDenoiser_apply, map_smul] using
    hasGradientAt_log_pgdmGaussianPDF A hα hσy σ_t
      (hasFDerivAt_const (0 : EuclideanSpace ℝ ι) x_t) y

/-- **DMPS negative log-likelihood gradient**: differentiating `-Real.log p(y | x_t)` under the
DMPS surrogate yields residual `α_t⁻¹ • A x_t - y`. -/
theorem hasGradientAt_neg_log_dmpsGaussianPDF (A : Matrix κ ι ℝ) {α_t σ_y : ℝ} (hα : α_t ≠ 0)
    (hσy : σ_y ≠ 0) (σ_t : ℝ) (x_t : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    HasGradientAt
      (fun z ↦ -Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (α_t⁻¹ • A.toEuclideanLin z) (pgdmCovMatrix A σ_y (σ_t / α_t)) y))
      (α_t⁻¹ • Aᵀ.toEuclideanLin ((pgdmCovMatrix A σ_y (σ_t / α_t))⁻¹.toEuclideanLin
        (α_t⁻¹ • A.toEuclideanLin x_t - y))) x_t := by
  simpa [tweediePlugInDenoiser_apply, map_smul] using
    hasGradientAt_neg_log_pgdmGaussianPDF A hα hσy σ_t
      (hasFDerivAt_const (0 : EuclideanSpace ℝ ι) x_t) y

private lemma inv_mapNormalMatrix_mul_transpose_eq_mul_inv_pgdmCovMatrix
    (A : Matrix κ ι ℝ) {α_t σ_y : ℝ} (hα : α_t ≠ 0) (hσy : σ_y ≠ 0) (σ_t : ℝ) :
    (mapNormalMatrix A σ_y σ_t α_t)⁻¹ * Aᵀ = Aᵀ * (pgdmCovMatrix A σ_y (σ_t / α_t))⁻¹ := by
  have hcomm := inv_regularizedNormal_mul_transpose A hα hσy σ_t
  rw [regularizedNormalMatrix_eq_smul_mapNormalMatrix A hα σ_y σ_t,
    regularizedNormalMatrix_transpose_eq_smul_pgdmCovMatrix A hα σ_y σ_t,
    inv_smul_matrix_of_isUnit (isUnit_mapNormalMatrix A hσy σ_t α_t) (pow_ne_zero 2 hα),
    inv_smul_matrix_of_isUnit (isUnit_pgdmCovMatrix A hσy (σ_t / α_t)) (pow_ne_zero 2 hα),
    Matrix.smul_mul, Matrix.mul_smul] at hcomm
  have hscaled := congrArg (fun M ↦ α_t ^ 2 • M) hcomm
  rw [smul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hα), one_smul, one_smul] at hscaled
  exact hscaled

/-- **DMPS and MAP score-proxy equivalence at zero score**: via
`inv_regularizedNormal_mul_transpose`, the exact DMPS noisy log-likelihood gradient equals the MAP
score proxy evaluated at the zero-score baseline `x₀_hat = α_t⁻¹ • x_t`. -/
theorem dmps_log_gradient_eq_mapGuidance (A : Matrix κ ι ℝ) {α_t σ_y : ℝ} (hα : α_t ≠ 0)
    (hσy : σ_y ≠ 0) (σ_t : ℝ) (x_t : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ∇ (fun z ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (α_t⁻¹ • A.toEuclideanLin z) (pgdmCovMatrix A σ_y (σ_t / α_t)) y)) x_t =
      α_t⁻¹ • (mapNormalMatrix A σ_y σ_t α_t)⁻¹.toEuclideanLin
        (Aᵀ.toEuclideanLin (y - A.toEuclideanLin (α_t⁻¹ • x_t))) := by
  rw [(hasGradientAt_log_dmpsGaussianPDF A hα hσy σ_t x_t y).gradient, map_smul,
    ← LinearMap.comp_apply Aᵀ.toEuclideanLin, ← Matrix.toLpLin_mul_same,
    ← inv_mapNormalMatrix_mul_transpose_eq_mul_inv_pgdmCovMatrix A hα hσy σ_t,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- **DMPS clean-signal update equals `mapClosedFormSol` at zero score**: combining the
zero-score baseline `α_t⁻¹ • x_t` with `(σ_t ^ 2 / α_t)` times the DMPS log-likelihood gradient
recovers `mapClosedFormSol A y (tweediePlugInDenoiser α_t σ_t x_t 0) σ_y α_t σ_t`. -/
theorem dmps_posteriorMeanProxy_eq_mapClosedFormSol (A : Matrix κ ι ℝ) {α_t σ_y : ℝ}
    (hα : α_t ≠ 0) (hσy : σ_y ≠ 0) (σ_t : ℝ) (x_t : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) :
    (α_t⁻¹ • x_t) + (σ_t ^ 2 / α_t) •
        ∇ (fun z ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
          (α_t⁻¹ • A.toEuclideanLin z) (pgdmCovMatrix A σ_y (σ_t / α_t)) y)) x_t =
      mapClosedFormSol A y (tweediePlugInDenoiser α_t σ_t x_t 0) σ_y α_t σ_t := by
  rw [dmps_log_gradient_eq_mapGuidance A hα hσy σ_t x_t y, tweediePlugInDenoiser_apply,
    smul_zero, add_zero, smul_smul, show (σ_t ^ 2 / α_t) * α_t⁻¹ = σ_t ^ 2 / α_t ^ 2 by
      field_simp [hα]]
  have hsub := mapClosedFormSol_sub_hat_eq_mapNormal A y (α_t⁻¹ • x_t) hσy α_t σ_t
  rw [sub_eq_iff_eq_add'] at hsub; exact hsub.symm

/-- On masked null-space directions `w` (`A w = 0`), the DMPS clean-signal update retains only the
unregularized noisy coordinate `⟪w, α_t⁻¹ • x_t⟫_ℝ`, whereas the score-guided MAP update retains
the denoised coordinate `⟪w, tweediePlugInDenoiser α_t σ_t x_t s⟫_ℝ`. -/
theorem dmps_vs_map_inner_of_mem_ker (A : Matrix κ ι ℝ) (y : EuclideanSpace ℝ κ) {σ_y : ℝ}
    (hσy : σ_y ≠ 0) (α_t σ_t : ℝ) (x_t s : EuclideanSpace ℝ ι) {w : EuclideanSpace ℝ ι}
    (hw : A.toEuclideanLin w = 0) :
    ⟪w, mapClosedFormSol A y (tweediePlugInDenoiser α_t σ_t x_t 0) σ_y α_t σ_t⟫_ℝ =
        ⟪w, α_t⁻¹ • x_t⟫_ℝ ∧
      ⟪w, mapClosedFormSol A y (tweediePlugInDenoiser α_t σ_t x_t s) σ_y α_t σ_t⟫_ℝ =
        ⟪w, tweediePlugInDenoiser α_t σ_t x_t s⟫_ℝ :=
  ⟨by simpa [tweediePlugInDenoiser_apply] using
      mapClosedFormSol_inner_eq_of_mem_ker A y (tweediePlugInDenoiser α_t σ_t x_t 0) hσy α_t σ_t hw,
    mapClosedFormSol_inner_eq_of_mem_ker A y _ hσy α_t σ_t hw⟩

end PGDMAndDMPSGradients

/-! ### 5. Sign-Discrepancy Erratum Witness and Joint `Fin 2` Non-Vacuity Witness -/

section Witnesses

/-- Concrete `Fin 2` witness under all standing hypotheses (`α_t ≠ 0`, `σ_t ≠ 0`, `σ_y ≠ 0`,
`HasFDerivAt s Ds x_t`) demonstrating that the true gradient `g_pos` of
`z ↦ Real.log (multivariateGaussianPDFReal (A (x₀_hat z)) (pgdmCovMatrix A σ_y (σ_t / α_t)) y)`
is nonzero and strictly unequal to the negated-residual formula `g_paper` with `A (x₀_hat x_t) - y`
(which instead equals `∇ (-Real.log ...) x_t = -g_pos`). -/
theorem exists_pgdm_neg_log_grad_sign_discrepancy :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (α_t σ_t σ_y : ℝ)
      (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Ds : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x_t y : EuclideanSpace ℝ (Fin 2)),
      α_t ≠ 0 ∧ σ_t ≠ 0 ∧ σ_y ≠ 0 ∧ HasFDerivAt s Ds x_t ∧
      let x₀_hat := fun z ↦ tweediePlugInDenoiser α_t σ_t z (s z)
      let g_pos := ∇ (fun z ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (A.toEuclideanLin (x₀_hat z)) (pgdmCovMatrix A σ_y (σ_t / α_t)) y)) x_t
      let g_paper := α_t⁻¹ •
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
          σ_t ^ 2 • ContinuousLinearMap.adjoint Ds)
          (Aᵀ.toEuclideanLin ((pgdmCovMatrix A σ_y (σ_t / α_t))⁻¹.toEuclideanLin
            (A.toEuclideanLin (x₀_hat x_t) - y)))
      g_pos ≠ 0 ∧ g_pos ≠ g_paper ∧ g_paper = -g_pos := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let e₀ : E₂ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, one_pow]
  refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), 1, 1, 1, fun _ ↦ 0, 0, 0, e₀,
    one_ne_zero, one_ne_zero, one_ne_zero, hasFDerivAt_const (0 : E₂) (0 : E₂), ?_⟩
  dsimp only
  have hcov_inv : (pgdmCovMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 1))⁻¹ =
      (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hcov : pgdmCovMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 1) =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [pgdmCovMatrix_apply, div_self one_ne_zero, one_pow, Matrix.transpose_one, mul_one,
        one_smul, ← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    rw [hcov, inv_smul_matrix_of_isUnit Matrix.PosDef.one.isUnit two_ne_zero, inv_one]
  have hg_pos : ∇ (fun z ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (tweediePlugInDenoiser 1 1 z 0))
      (pgdmCovMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 1)) e₀)) 0 = (2 : ℝ)⁻¹ • e₀ := by
    rw [(hasGradientAt_log_pgdmGaussianPDF (1 : Matrix (Fin 2) (Fin 2) ℝ)
      one_ne_zero one_ne_zero 1 (hasFDerivAt_const (0 : E₂) (0 : E₂)) e₀).gradient, hcov_inv]
    simp [tweediePlugInDenoiser_apply]
  have hg_paper : (1 : ℝ)⁻¹ •
      (ContinuousLinearMap.id ℝ E₂ + (1 : ℝ) ^ 2 • ContinuousLinearMap.adjoint (0 : E₂ →L[ℝ] E₂))
        ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.toEuclideanLin
          ((pgdmCovMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 1))⁻¹.toEuclideanLin
            ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (tweediePlugInDenoiser 1 1 0 0) -
              e₀))) = -((2 : ℝ)⁻¹ • e₀) := by
    rw [hcov_inv]; simp [tweediePlugInDenoiser_apply]
  rw [hg_pos, hg_paper]
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_, rfl⟩
  · have hc := congrArg (fun v : E₂ ↦ ⟪e₀, v⟫_ℝ) h0
    simp only [inner_smul_right, he₀_inner, inner_zero_right] at hc; norm_num at hc
  · have hc := congrArg (fun v : E₂ ↦ ⟪e₀, v⟫_ℝ) heq
    simp only [inner_neg_right, inner_smul_right, he₀_inner] at hc; norm_num at hc

/-- Non-degenerate `Fin 2` non-vacuity witness for `conditional_tweedie_mean_linearGaussian_eq`
using a multimodal two-point mixture prior `μ = (1/2) δ_{e₀} + (1/2) δ_{e₁}` and rank-deficient
`1 × 2` forward operator `A = ![![1, 0]]`, where the conditional posterior mean strictly differs
from the unconditional posterior mean and the noisy log-likelihood gradient is nonzero. -/
theorem exists_conditional_tweedie_witness_fin2 :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure μ)
      (A : Matrix (Fin 1) (Fin 2) ℝ) (α σ σ_y : ℝ)
      (y : EuclideanSpace ℝ (Fin 1)) (x_t : EuclideanSpace ℝ (Fin 2)),
      α ≠ 0 ∧ σ ≠ 0 ∧ σ_y ≠ 0 ∧ y ≠ 0 ∧
      ∫ x₀, x₀ ∂(conditionalPosteriorMeasure μ (linearGaussianLikelihoodPDF A σ_y y) α σ x_t) ≠
        ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t) ∧
      ∇ (fun z ↦ Real.log
        (noisyLikelihoodDensity μ (linearGaussianLikelihoodPDF A σ_y y) α σ z)) x_t ≠ 0 ∧
      ∫ x₀, x₀ ∂(conditionalPosteriorMeasure μ (linearGaussianLikelihoodPDF A σ_y y) α σ x_t) =
        ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t) +
          (σ ^ 2 / α) • ∇ (fun z ↦ Real.log
            (noisyLikelihoodDensity μ (linearGaussianLikelihoodPDF A σ_y y) α σ z)) x_t := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let b₂ := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ : E₂ := b₂ 0
  let e₁ : E₂ := b₂ 1
  let y₀ : E₁ := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have hy_norm : ‖y₀‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0
  have hy_ne : y₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy_norm; norm_num at hy_norm
  have he₀₀ : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b₂.orthonormal.1 0, one_pow]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := b₂.orthonormal.2 (by decide)
  let μ : Measure E₂ := (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac e₁
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  have hint_half : ∀ {F : Type} [NormedAddCommGroup F] (a : E₂) (g : E₂ → F),
      Continuous g → Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := fun a g hg ↦
    ⟨hg.stronglyMeasurable.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_smul_measure, lintegral_dirac]
      exact ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top⟩
  have hk_eq : gaussianKernelPDF 1 1 0 e₀ = gaussianKernelPDF 1 1 0 e₁ := by
    have h0 : ‖(0 : E₂) - (1 : ℝ) • e₀‖ = 1 := by
      rw [one_smul, zero_sub, norm_neg]; exact b₂.orthonormal.1 0
    have h1 : ‖(0 : E₂) - (1 : ℝ) • e₁‖ = 1 := by
      rw [one_smul, zero_sub, norm_neg]; exact b₂.orthonormal.1 1
    rw [gaussianKernelPDF_eq_of_ne_zero 1 one_ne_zero,
      gaussianKernelPDF_eq_of_ne_zero 1 one_ne_zero, h0, h1]
  set p₀ := gaussianKernelPDF 1 1 0 e₀
  have hp₀_pos : 0 < p₀ := gaussianKernelPDF_pos 1 one_ne_zero 0 e₀
  have hmarg : gaussianMarginalDensity μ 1 1 0 = p₀ := by
    rw [gaussianMarginalDensity_def]; dsimp only [μ]
    rw [integral_add_measure (hint_half e₀ _ (continuous_gaussianKernelPDF_right 1 1 0))
        (hint_half e₁ _ (continuous_gaussianKernelPDF_right 1 1 0)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ← hk_eq]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]; ring
  have hpost : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : E₂ → F), Continuous f → ∫ x₀, f x₀ ∂(gaussianPosteriorMeasure μ 1 1 0) =
        (1 / 2 : ℝ) • f e₀ + (1 / 2 : ℝ) • f e₁ := fun f hf ↦ by
    rw [integral_gaussianPosteriorMeasure_eq_div μ 1 one_ne_zero 0, hmarg]; dsimp only [μ]
    rw [integral_add_measure
        (hint_half e₀ (fun x₀ ↦ gaussianKernelPDF 1 1 0 x₀ • f x₀)
          ((continuous_gaussianKernelPDF_right 1 1 0).smul hf))
        (hint_half e₁ (fun x₀ ↦ gaussianKernelPDF 1 1 0 x₀ • f x₀)
          ((continuous_gaussianKernelPDF_right 1 1 0).smul hf)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ← hk_eq]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_add, smul_smul]
    rw [show gaussianKernelPDF 1 1 0 e₀ = p₀ from rfl,
      show p₀⁻¹ * (1 / 2 * p₀) = 1 / 2 by field_simp [hp₀_pos.ne']]
  let L_y := linearGaussianLikelihoodPDF A 1 y₀
  have hAe₀ : A.toEuclideanLin e₀ = y₀ := by
    ext i; fin_cases i; simp [A, e₀, b₂, y₀, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  have hAe₁ : A.toEuclideanLin e₁ = 0 := by
    ext i; fin_cases i; simp [A, e₁, b₂, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  have hL_lt : L_y e₁ < L_y e₀ := by
    rw [show L_y e₁ = linearGaussianLikelihoodPDF A 1 y₀ e₁ from rfl,
      show L_y e₀ = linearGaussianLikelihoodPDF A 1 y₀ e₀ from rfl,
      linearGaussianLikelihoodPDF_eq_of_ne_zero A one_ne_zero y₀ e₁,
      linearGaussianLikelihoodPDF_eq_of_ne_zero A one_ne_zero y₀ e₀,
      hAe₁, sub_zero, hy_norm, hAe₀, sub_self, norm_zero]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) (by positivity)
  have hL_pos_e₁ : 0 < L_y e₁ := linearGaussianLikelihoodPDF_pos A one_ne_zero y₀ e₁
  have hL_pos_e₀ : 0 < L_y e₀ := linearGaussianLikelihoodPDF_pos A one_ne_zero y₀ e₀
  have hnl_eq : noisyLikelihoodDensity μ L_y 1 1 0 = (1 / 2 : ℝ) * (L_y e₀ + L_y e₁) := by
    rw [noisyLikelihoodDensity_apply, hpost L_y (continuous_linearGaussianLikelihoodPDF A 1 y₀)]
    simp only [smul_eq_mul]; ring
  have hcond_inner :
      ⟪e₀, ∫ x₀, x₀ ∂(conditionalPosteriorMeasure μ L_y 1 1 0)⟫_ℝ =
        L_y e₀ / (L_y e₀ + L_y e₁) := by
    have hL_nn := linearGaussianLikelihoodPDF_nonneg A 1 y₀
    have hL_int := integrable_linearGaussianLikelihoodPDF μ A one_ne_zero y₀
    have hL_pos := integral_linearGaussianLikelihoodPDF_pos μ A one_ne_zero y₀
    have hint_id : Integrable (fun x₀ : E₂ ↦ x₀) (conditionalPosteriorMeasure μ L_y 1 1 0) := by
      have _ := isProbabilityMeasure_posteriorPriorGivenObs μ hL_nn hL_int hL_pos
      rw [conditionalPosteriorMeasure_apply]
      exact integrable_id_gaussianPosteriorMeasure (posteriorPriorGivenObs μ L_y)
        one_ne_zero one_ne_zero 0
    have hinn := ((innerSL ℝ e₀).integral_comp_comm hint_id).symm
    simp only [innerSL_apply_apply] at hinn
    rw [hinn,
      conditionalPosteriorMeasure_eq_withDensity_posterior μ hL_nn hL_int hL_pos 1 one_ne_zero 0,
      integral_smul_measure,
      TauCeti.Probability.integral_withDensity_ofReal
        (continuous_linearGaussianLikelihoodPDF A 1 y₀).measurable.aemeasurable (ae_of_all _ hL_nn),
      hpost (fun x₀ : E₂ ↦ L_y x₀ • ⟪e₀, x₀⟫_ℝ)
        ((continuous_linearGaussianLikelihoodPDF A 1 y₀).smul (innerSL ℝ e₀).continuous),
      ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (noisyLikelihoodDensity_pos μ hL_nn hL_int hL_pos 1 one_ne_zero 0).le,
      hnl_eq, he₀₀, he₀₁]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
    field_simp [(add_pos hL_pos_e₀ hL_pos_e₁).ne']
  have huncond_inner : ⟪e₀, ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ 1 1 0)⟫_ℝ = 1 / 2 := by
    rw [hpost (fun x₀ ↦ x₀) continuous_id, inner_add_right, inner_smul_right, inner_smul_right,
      he₀₀, he₀₁]; ring
  have htweedie := conditional_tweedie_mean_linearGaussian_eq μ A
    one_ne_zero one_ne_zero one_ne_zero y₀ 0
  have hne_mean : ∫ x₀, x₀ ∂(conditionalPosteriorMeasure μ L_y 1 1 0) ≠
      ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ 1 1 0) := fun heq ↦ by
    have hc := congrArg (fun v : E₂ ↦ ⟪e₀, v⟫_ℝ) heq
    rw [hcond_inner, huncond_inner, div_eq_iff (add_pos hL_pos_e₀ hL_pos_e₁).ne'] at hc
    linarith
  have hne_grad : ∇ (fun z ↦ Real.log (noisyLikelihoodDensity μ L_y 1 1 z)) 0 ≠ 0 := fun hg0 ↦ by
    have ht : ∫ x₀, x₀ ∂(conditionalPosteriorMeasure μ L_y 1 1 0) =
        ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ 1 1 0) +
          ((1 : ℝ) ^ 2 / 1) • ∇ (fun z ↦ Real.log (noisyLikelihoodDensity μ L_y 1 1 z)) 0 :=
      htweedie
    rw [hg0, smul_zero, add_zero] at ht; exact hne_mean ht
  exact ⟨μ, hprob, A, 1, 1, 1, y₀, 0, one_ne_zero, one_ne_zero, one_ne_zero, hy_ne,
    hne_mean, hne_grad, htweedie⟩

end Witnesses

end Papers.arxiv_2503_10237
