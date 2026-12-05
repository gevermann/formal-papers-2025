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

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2503_10237.GaussianTVBound
public import Papers.arxiv_2503_10237.GaussianTweedie
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.Probability.Filtering.BoltzmannGibbs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Posterior Approximation Error and Noisy Likelihood Bounds

This module formalizes total-variation expectation bounds for nonnegative bounded observables, the
moment-matched mean-field Gaussian approximation to the diffusion posterior
$p(\bm{x}_0 \mid \bm{x}_t)$, the posterior total-variation and noisy likelihood approximation
error bounds, genuine-carrier counterexamples to the literal Lebesgue-integral factor in the
published statement, and a joint non-Gaussian intended-domain witness, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_10237.abs_integral_sub_le_mul_probTvDist_of_nonneg`: bounded-observable
  expectation difference bound `|∫ g ∂ν₁ - ∫ g ∂ν₂| ≤ M * probTvDist ν₁ ν₂` for measurable
  `[0, M]`-valued functions under probability measures.
* `Papers.arxiv_2503_10237.meanFieldPosteriorGaussian`: moment-matched Gaussian approximation
  $\mathcal{N}(\mathbb{E}[\bm{x}_0 \mid \bm{x}_t], \mathbb{V}[\bm{x}_0 \mid \bm{x}_t])$ to
  `gaussianPosteriorMeasure μ α σ x_t`.
* `Papers.arxiv_2503_10237.probTvDist_approx_meanFieldPosterior_le`: upper bound on the
  total-variation distance between $\mathcal{N}(\bm{\mu}, \bm{\Sigma})$ and
  `meanFieldPosteriorGaussian` under the `1 / 600` threshold (deriving positive definiteness of
  the posterior covariance internally).
* `Papers.arxiv_2503_10237.abs_approx_likelihood_sub_le`,
  `Papers.arxiv_2503_10237.abs_approx_likelihood_sub_le_two_mul`,
  `Papers.arxiv_2503_10237.abs_approx_likelihood_sub_le_sSup`,
  `Papers.arxiv_2503_10237.abs_approx_gaussianLikelihood_sub_le`, and
  `Papers.arxiv_2503_10237.abs_approx_gaussianLikelihood_sub_le_two_mul`: repaired noisy
  likelihood approximation error bounds replacing the $\bm{x}_0$-integral factor by a uniform
  likelihood upper bound $M$ (and explicit Gaussian peak bound $(2\pi \sigma_y^2)^{-m/2}$).
* `Papers.arxiv_2503_10237.not_integrable_gaussianLikelihood_underdetermined_fin2` and
  `Papers.arxiv_2503_10237.exists_thm2_literal_integral_bound_counterexample_fin2`:
  counterexamples on `EuclideanSpace ℝ (Fin 2)` showing (1) divergence of
  $\int p(\bm{y} \mid \bm{x}_0)\,\mathrm{d}\bm{x}_0$ for underdetermined
  $\bm{A} \in \mathbb{R}^{1 \times 2}$ and (2) strict failure of the literal inequality even when
  $m = n = 2$ and $\bm{A} = 100 \bm{I}_2$ is invertible with strictly positive finite Lebesgue
  integral $\int p(\bm{y} \mid \bm{x}_0)\,\mathrm{d}\bm{x}_0 = 10^{-4}$ and positive noise scales
  $0 < \alpha, \sigma, \sigma_y$.
* `Papers.arxiv_2503_10237.exists_posteriorError_thm2_witness_fin2`: joint intended-domain
  witness on `EuclideanSpace ℝ (Fin 2)` with a genuinely non-Gaussian posterior, positive-definite
  covariances, `0 < probTvDist ≤ 1 / 600`, and an underdetermined `1 × 2` linear operator.

## Source correspondence

* `score_cg_siam_acc.tex`, Section 4.4 (`arXiv:2503.10237v1`, lines 426–477): Theorem 4.3
  (`thm:2`, eqs. `(4.21)`–`(4.22)`, lines 434–443), Lemma 4.4 (`lem:2`, eqs. `(4.23)`–`(4.24)`,
  lines 446–455), noisy likelihood marginalization (`eq:decomp`, eq. `(4.25)`, line 461), and the
  triangle-inequality proof of Theorem 4.3 (`arXiv:2503.10237v1`, lines 457–474).

## Formalization notes

* In `score_cg_siam_acc.tex`, Theorem 4.3 (`thm:2`, eq. `(4.22)`, `arXiv:2503.10237v1`, line 441)
  and the last step of its proof (`arXiv:2503.10237v1`, line 470), bounding
  $\int p(\bm{y} \mid \bm{x}_0)\,|p(\bm{x}_0 \mid \bm{x}_t) - q(\bm{x}_0 \mid \bm{x}_t)|\,
  \mathrm{d}\bm{x}_0$
  by Hölder's inequality on $L^\infty \times L^1$ requires $\sup_{\bm{x}_0} p(\bm{y} \mid \bm{x}_0)$
  rather than $\int p(\bm{y} \mid \bm{x}_0)\,\mathrm{d}\bm{x}_0$:
  1. For underdetermined linear forward models $m < n$ (standing setup `eq:prob`),
     $p(\bm{y} \mid \bm{x}_0) = \mathcal{N}(\bm{y}; \bm{A}\bm{x}_0, \sigma_y^2 \bm{I}_m)$ is
     constant along $\ker(\bm{A}) \neq \{\bm{0}\}$ and not Lebesgue-integrable over $\mathbb{R}^n$
     (`not_integrable_gaussianLikelihood_underdetermined_fin2`).
  2. Even when $m = n = 2$ and $\bm{A} = 100 \bm{I}_2$ is invertible so
     $\int_{\mathbb{R}^2} p(\bm{y} \mid \bm{x}_0)\,\mathrm{d}\bm{x}_0 = 10^{-4} \in (0, \infty)$,
     scaling $\bm{A}$ shrinks $\int p(\bm{y} \mid \bm{x}_0)\,\mathrm{d}\bm{x}_0$ as
     $\|\bm{A}\|^{-2}$ while keeping $\sup_{\bm{x}_0} p(\bm{y} \mid \bm{x}_0) =
     (2\pi \sigma_y^2)^{-1}$ fixed, causing the literal right-hand side of eq. `(4.22)` to strictly
     underestimate $|p^{\mathrm{app}}(\bm{y} \mid \bm{x}_t) - p(\bm{y} \mid \bm{x}_t)|$
     (`exists_thm2_literal_integral_bound_counterexample_fin2`).
  Replacing $\int p(\bm{y} \mid \bm{x}_0)\,\mathrm{d}\bm{x}_0$ by any uniform upper bound
  $M \ge \sup_{\bm{x}_0} p(\bm{y} \mid \bm{x}_0)$ restores truth (`abs_approx_likelihood_sub_le`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2503_10237

/-! ### 1. Nonnegative Bounded-Function Integral Difference via `probTvDist` -/

section BoundedIntegralTV

variable {α : Type*} [MeasurableSpace α]

/-- Sharper expectation difference bound `|∫ g ∂ν₁ - ∫ g ∂ν₂| ≤ M * probTvDist ν₁ ν₂` for
measurable `[0, M]`-valued functions under probability measures `ν₁` and `ν₂`, obtained by
centering `g` around `M / 2`. -/
theorem abs_integral_sub_le_mul_probTvDist_of_nonneg (ν₁ ν₂ : Measure α)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {g : α → ℝ} (hg : Measurable g)
    {M : ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ M) :
    |∫ x, g x ∂ν₁ - ∫ x, g x ∂ν₂| ≤ M * probTvDist ν₁ ν₂ := by
  have hM_nn : 0 ≤ M := by
    by_contra! hlt
    have huniv : (univ : Set α) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x _ ↦ not_le_of_gt hlt ((hg_nn x).trans (hg_le x))
    have h1 : ν₁ univ = 1 := measure_univ
    rw [huniv, measure_empty] at h1
    exact zero_ne_one h1
  have hg_int₁ : Integrable g ν₁ :=
    (integrable_const M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hg_nn x)]; exact hg_le x)
  have hg_int₂ : Integrable g ν₂ :=
    (integrable_const M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hg_nn x)]; exact hg_le x)
  have hshift : ∫ x, (g x - M / 2) ∂ν₁ - ∫ x, (g x - M / 2) ∂ν₂ =
      ∫ x, g x ∂ν₁ - ∫ x, g x ∂ν₂ := by
    rw [integral_sub hg_int₁ (integrable_const (M / 2)),
      integral_sub hg_int₂ (integrable_const (M / 2)),
      integral_const, integral_const, probReal_univ, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hbnd : ∀ x, |g x - M / 2| ≤ M / 2 := fun x ↦
    abs_le.mpr ⟨by linarith [hg_nn x], by linarith [hg_le x]⟩
  have hcentered := abs_integral_sub_integral_le_two_mul_probTvDist ν₁ ν₂
    (h := fun x ↦ g x - M / 2) (Measurable.sub hg measurable_const) (by positivity)
    (Filter.Eventually.of_forall hbnd) (Filter.Eventually.of_forall hbnd)
  rw [hshift] at hcentered
  linarith

end BoundedIntegralTV

/-! ### 2. Mean-Field Moment-Matched Posterior Gaussian and Repaired Likelihood Bounds -/

section MeanFieldAndLikelihoodBound

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Moment-matched Gaussian approximation
$\mathcal{N}(\mathbb{E}[\bm{x}_0 \mid \bm{x}_t], \mathbb{V}[\bm{x}_0 \mid \bm{x}_t])$ to the exact
diffusion posterior `gaussianPosteriorMeasure μ α σ x_t`. -/
def meanFieldPosteriorGaussian (μ : Measure (EuclideanSpace ℝ ι)) (α σ : ℝ)
    (x_t : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t))
    (TauCeti.covMatrix (gaussianPosteriorMeasure μ α σ x_t))

/-- Definitional equation for `meanFieldPosteriorGaussian`. -/
theorem meanFieldPosteriorGaussian_def (μ : Measure (EuclideanSpace ℝ ι)) (α σ : ℝ)
    (x_t : EuclideanSpace ℝ ι) :
    meanFieldPosteriorGaussian μ α σ x_t =
      multivariateGaussian (∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t))
        (TauCeti.covMatrix (gaussianPosteriorMeasure μ α σ x_t)) := (rfl)

/-- `meanFieldPosteriorGaussian μ α σ x_t` is always a probability measure. -/
instance isProbabilityMeasure_meanFieldPosteriorGaussian
    (μ : Measure (EuclideanSpace ℝ ι)) (α σ : ℝ) (x_t : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (meanFieldPosteriorGaussian μ α σ x_t) := by
  rw [meanFieldPosteriorGaussian_def]
  infer_instance

/-- The mean of `meanFieldPosteriorGaussian μ α σ x_t` matches the mean of
`gaussianPosteriorMeasure μ α σ x_t`. -/
@[simp]
theorem integral_id_meanFieldPosteriorGaussian (μ : Measure (EuclideanSpace ℝ ι)) (α σ : ℝ)
    (x_t : EuclideanSpace ℝ ι) :
    ∫ x₀, x₀ ∂(meanFieldPosteriorGaussian μ α σ x_t) =
      ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t) := by
  rw [meanFieldPosteriorGaussian_def, integral_id_multivariateGaussian]

/-- The covariance matrix of `meanFieldPosteriorGaussian μ α σ x_t` matches the covariance matrix
of `gaussianPosteriorMeasure μ α σ x_t` whenever `μ` is a probability measure and `α, σ ≠ 0`. -/
theorem covMatrix_meanFieldPosteriorGaussian (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0)
    (x_t : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (meanFieldPosteriorGaussian μ α σ x_t) =
      TauCeti.covMatrix (gaussianPosteriorMeasure μ α σ x_t) := by
  have hprob := isProbabilityMeasure_gaussianPosteriorMeasure μ α hσ x_t
  have hpsd := TauCeti.posSemidef_covMatrix (gaussianPosteriorMeasure μ α σ x_t)
    (memLp_two_id_gaussianPosteriorMeasure μ hα hσ x_t)
  rw [meanFieldPosteriorGaussian_def,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hpsd]

section FrobeniusPosteriorBounds

open scoped Matrix.Norms.Frobenius

/-- Upper bound on the total-variation distance between an approximate Gaussian posterior
`multivariateGaussian μ_app S_app` and the moment-matched Gaussian posterior
`meanFieldPosteriorGaussian μ α σ x_t` whenever their `probTvDist` is at most `1 / 600`. -/
theorem probTvDist_approx_meanFieldPosterior_le (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0)
    (x_t μ_app : EuclideanSpace ℝ ι) {S_app : Matrix ι ι ℝ} (hS : S_app.PosDef)
    (htv : probTvDist (multivariateGaussian μ_app S_app)
      (meanFieldPosteriorGaussian μ α σ x_t) ≤ 1 / 600) :
    probTvDist (multivariateGaussian μ_app S_app) (meanFieldPosteriorGaussian μ α σ x_t) ≤
      (Real.sqrt 2)⁻¹ *
        (‖Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app *
            TauCeti.covMatrix (gaussianPosteriorMeasure μ α σ x_t) *
            Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app - 1‖ +
          ‖(Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app).toEuclideanLin
            (μ_app - ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t))‖) := by
  have _ : IsProbabilityMeasure (gaussianPosteriorMeasure μ α σ x_t) :=
    isProbabilityMeasure_gaussianPosteriorMeasure μ α hσ x_t
  have hV_psd : (TauCeti.covMatrix (gaussianPosteriorMeasure μ α σ x_t)).PosSemidef :=
    TauCeti.posSemidef_covMatrix (gaussianPosteriorMeasure μ α σ x_t)
      (memLp_two_id_gaussianPosteriorMeasure μ hα hσ x_t)
  rw [meanFieldPosteriorGaussian_def] at htv ⊢
  have hV : (TauCeti.covMatrix (gaussianPosteriorMeasure μ α σ x_t)).PosDef :=
    posDef_right_of_probTvDist_multivariateGaussian_le μ_app _ hS hV_psd htv
  exact probTvDist_multivariateGaussian_le μ_app _ hS hV htv

/-- Sharp noisy-likelihood approximation bound: for any measurable likelihood `g_y` satisfying
`0 ≤ g_y x₀ ≤ M`, decomposing through `meanFieldPosteriorGaussian` bounds the marginal likelihood
discrepancy by `(ε_MF + (Real.sqrt 2)⁻¹ * (‖W * V * W - 1‖ + ‖W (μ_app - m_post)‖)) * M`. -/
theorem abs_approx_likelihood_sub_le (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0) (x_t μ_app : EuclideanSpace ℝ ι)
    {S_app : Matrix ι ι ℝ} (hS : S_app.PosDef)
    {ε_MF : ℝ}
    (hMF : probTvDist (meanFieldPosteriorGaussian μ α σ x_t)
      (gaussianPosteriorMeasure μ α σ x_t) ≤ ε_MF)
    (htv : probTvDist (multivariateGaussian μ_app S_app)
      (meanFieldPosteriorGaussian μ α σ x_t) ≤ 1 / 600)
    {g_y : EuclideanSpace ℝ ι → ℝ} (hg_meas : Measurable g_y)
    {M : ℝ} (hg_nn : ∀ x₀, 0 ≤ g_y x₀) (hg_le : ∀ x₀, g_y x₀ ≤ M) :
    |∫ x₀, g_y x₀ ∂(multivariateGaussian μ_app S_app) -
        ∫ x₀, g_y x₀ ∂(gaussianPosteriorMeasure μ α σ x_t)| ≤
      (ε_MF + (Real.sqrt 2)⁻¹ *
        (‖Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app *
            TauCeti.covMatrix (gaussianPosteriorMeasure μ α σ x_t) *
            Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app - 1‖ +
          ‖(Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app).toEuclideanLin
            (μ_app - ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t))‖)) * M := by
  let p_post := gaussianPosteriorMeasure μ α σ x_t
  let p_mid := meanFieldPosteriorGaussian μ α σ x_t
  let p_app := multivariateGaussian μ_app S_app
  have _ : IsProbabilityMeasure p_post := isProbabilityMeasure_gaussianPosteriorMeasure μ α hσ x_t
  have hM_nn : 0 ≤ M := (hg_nn 0).trans (hg_le 0)
  have h1 := abs_integral_sub_le_mul_probTvDist_of_nonneg p_app p_mid hg_meas hg_nn hg_le
  have h2 := abs_integral_sub_le_mul_probTvDist_of_nonneg p_mid p_post hg_meas hg_nn hg_le
  have hpart1 := probTvDist_approx_meanFieldPosterior_le μ hα hσ x_t μ_app hS htv
  have htri : |∫ x₀, g_y x₀ ∂p_app - ∫ x₀, g_y x₀ ∂p_post| ≤
      |∫ x₀, g_y x₀ ∂p_app - ∫ x₀, g_y x₀ ∂p_mid| +
        |∫ x₀, g_y x₀ ∂p_mid - ∫ x₀, g_y x₀ ∂p_post| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      (∫ x₀, g_y x₀ ∂p_app - ∫ x₀, g_y x₀ ∂p_mid)
      (∫ x₀, g_y x₀ ∂p_mid - ∫ x₀, g_y x₀ ∂p_post)
  calc |∫ x₀, g_y x₀ ∂p_app - ∫ x₀, g_y x₀ ∂p_post|
      ≤ M * probTvDist p_app p_mid + M * probTvDist p_mid p_post :=
        htri.trans (add_le_add h1 h2)
    _ = (probTvDist p_mid p_post + probTvDist p_app p_mid) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add hMF hpart1) hM_nn

/-- Factor-2 and unparenthesized corollary of `abs_approx_likelihood_sub_le`, matching the
displayed algebraic prefactor `2 * (ε_MF + (√2)⁻¹ * ‖W * V * W - 1‖ + ‖W (μ_app - m_post)‖) * M`. -/
theorem abs_approx_likelihood_sub_le_two_mul (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0) (x_t μ_app : EuclideanSpace ℝ ι)
    {S_app : Matrix ι ι ℝ} (hS : S_app.PosDef)
    {ε_MF : ℝ}
    (hMF : probTvDist (meanFieldPosteriorGaussian μ α σ x_t)
      (gaussianPosteriorMeasure μ α σ x_t) ≤ ε_MF)
    (htv : probTvDist (multivariateGaussian μ_app S_app)
      (meanFieldPosteriorGaussian μ α σ x_t) ≤ 1 / 600)
    {g_y : EuclideanSpace ℝ ι → ℝ} (hg_meas : Measurable g_y)
    {M : ℝ} (hg_nn : ∀ x₀, 0 ≤ g_y x₀) (hg_le : ∀ x₀, g_y x₀ ≤ M) :
    |∫ x₀, g_y x₀ ∂(multivariateGaussian μ_app S_app) -
        ∫ x₀, g_y x₀ ∂(gaussianPosteriorMeasure μ α σ x_t)| ≤
      2 * (ε_MF +
        (Real.sqrt 2)⁻¹ *
          ‖Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app *
            TauCeti.covMatrix (gaussianPosteriorMeasure μ α σ x_t) *
            Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app - 1‖ +
        ‖(Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app).toEuclideanLin
          (μ_app - ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t))‖) * M := by
  have hsharp := abs_approx_likelihood_sub_le μ hα hσ x_t μ_app hS hMF htv hg_meas hg_nn hg_le
  have hM_nn : 0 ≤ M := (hg_nn 0).trans (hg_le 0)
  have hε_nn : 0 ≤ ε_MF := (probTvDist_nonneg _ _).trans hMF
  have hinv_le_one : (Real.sqrt 2)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  set A := ‖Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app *
      TauCeti.covMatrix (gaussianPosteriorMeasure μ α σ x_t) *
      Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app - 1‖
  set B := ‖(Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app).toEuclideanLin
      (μ_app - ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t))‖
  have hA_nn : 0 ≤ A := norm_nonneg _
  have hB_nn : 0 ≤ B := norm_nonneg _
  have hB_scale : (Real.sqrt 2)⁻¹ * B ≤ B := by
    nlinarith
  have hinner : ε_MF + (Real.sqrt 2)⁻¹ * (A + B) ≤
      2 * (ε_MF + (Real.sqrt 2)⁻¹ * A + B) := by
    have hpos : 0 ≤ (Real.sqrt 2)⁻¹ * A := by positivity
    linarith
  exact hsharp.trans (mul_le_mul_of_nonneg_right hinner hM_nn)

/-- Supremum specialization of `abs_approx_likelihood_sub_le` using `sSup (Set.range g_y)` for a
bounded-above nonnegative measurable likelihood `g_y`. -/
theorem abs_approx_likelihood_sub_le_sSup (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0) (x_t μ_app : EuclideanSpace ℝ ι)
    {S_app : Matrix ι ι ℝ} (hS : S_app.PosDef)
    {ε_MF : ℝ}
    (hMF : probTvDist (meanFieldPosteriorGaussian μ α σ x_t)
      (gaussianPosteriorMeasure μ α σ x_t) ≤ ε_MF)
    (htv : probTvDist (multivariateGaussian μ_app S_app)
      (meanFieldPosteriorGaussian μ α σ x_t) ≤ 1 / 600)
    {g_y : EuclideanSpace ℝ ι → ℝ} (hg_meas : Measurable g_y)
    (hg_nn : ∀ x₀, 0 ≤ g_y x₀) (hbdd : BddAbove (range g_y)) :
    |∫ x₀, g_y x₀ ∂(multivariateGaussian μ_app S_app) -
        ∫ x₀, g_y x₀ ∂(gaussianPosteriorMeasure μ α σ x_t)| ≤
      (ε_MF + (Real.sqrt 2)⁻¹ *
        (‖Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app *
            TauCeti.covMatrix (gaussianPosteriorMeasure μ α σ x_t) *
            Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app - 1‖ +
          ‖(Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app).toEuclideanLin
            (μ_app - ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t))‖)) *
        sSup (range g_y) :=
  abs_approx_likelihood_sub_le μ hα hσ x_t μ_app hS hMF htv hg_meas hg_nn
    fun x₀ ↦ le_csSup hbdd (mem_range_self x₀)

private lemma gaussianMeasurementLikelihood_eq_kernelPDF (A : Matrix κ ι ℝ) (σ_y : ℝ)
    (y : EuclideanSpace ℝ κ) (x₀ : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x₀)
        (σ_y ^ 2 • (1 : Matrix κ κ ℝ)) y =
      gaussianKernelPDF 1 σ_y y (A.toEuclideanLin x₀) := by
  rw [gaussianKernelPDF_def]
  simp only [one_smul]

private lemma measurable_gaussianMeasurementLikelihood (A : Matrix κ ι ℝ) (σ_y : ℝ)
    (y : EuclideanSpace ℝ κ) :
    Measurable fun x₀ : EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x₀)
        (σ_y ^ 2 • (1 : Matrix κ κ ℝ)) y := by
  simp_rw [gaussianMeasurementLikelihood_eq_kernelPDF]
  exact ((continuous_gaussianKernelPDF_right 1 σ_y y).comp
    A.toEuclideanLin.continuous_of_finiteDimensional).measurable

/-- Specialization of `abs_approx_likelihood_sub_le` to the linear Gaussian measurement likelihood
`p(y | x₀) = N(y; A x₀, σ_y² I_κ)` for an arbitrary matrix `A : Matrix κ ι ℝ` (including
underdetermined `card κ < card ι`), with uniform peak bound `(2 * π * σ_y ^ 2) ^ (-card κ / 2)`. -/
theorem abs_approx_gaussianLikelihood_sub_le (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0) (x_t μ_app : EuclideanSpace ℝ ι)
    {S_app : Matrix ι ι ℝ} (hS : S_app.PosDef)
    {ε_MF : ℝ}
    (hMF : probTvDist (meanFieldPosteriorGaussian μ α σ x_t)
      (gaussianPosteriorMeasure μ α σ x_t) ≤ ε_MF)
    (htv : probTvDist (multivariateGaussian μ_app S_app)
      (meanFieldPosteriorGaussian μ α σ x_t) ≤ 1 / 600)
    (A : Matrix κ ι ℝ) {σ_y : ℝ} (hσy : σ_y ≠ 0) (y : EuclideanSpace ℝ κ) :
    |∫ x₀, TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x₀)
          (σ_y ^ 2 • (1 : Matrix κ κ ℝ)) y ∂(multivariateGaussian μ_app S_app) -
        ∫ x₀, TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x₀)
          (σ_y ^ 2 • (1 : Matrix κ κ ℝ)) y ∂(gaussianPosteriorMeasure μ α σ x_t)| ≤
      (ε_MF + (Real.sqrt 2)⁻¹ *
        (‖Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app *
            TauCeti.covMatrix (gaussianPosteriorMeasure μ α σ x_t) *
            Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app - 1‖ +
          ‖(Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app).toEuclideanLin
            (μ_app - ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t))‖)) *
        (2 * Real.pi * σ_y ^ 2) ^ (-(Fintype.card κ : ℝ) / 2) := by
  refine abs_approx_likelihood_sub_le μ hα hσ x_t μ_app hS hMF htv
    (measurable_gaussianMeasurementLikelihood A σ_y y)
    (fun x₀ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) fun x₀ ↦ ?_
  rw [gaussianMeasurementLikelihood_eq_kernelPDF]
  exact gaussianKernelPDF_le 1 hσy y (A.toEuclideanLin x₀)

/-- Factor-2 specialization of `abs_approx_likelihood_sub_le_two_mul` to the linear Gaussian
measurement likelihood `p(y | x₀) = N(y; A x₀, σ_y² I_κ)` for arbitrary `A : Matrix κ ι ℝ`. -/
theorem abs_approx_gaussianLikelihood_sub_le_two_mul (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {α σ : ℝ} (hα : α ≠ 0) (hσ : σ ≠ 0) (x_t μ_app : EuclideanSpace ℝ ι)
    {S_app : Matrix ι ι ℝ} (hS : S_app.PosDef)
    {ε_MF : ℝ}
    (hMF : probTvDist (meanFieldPosteriorGaussian μ α σ x_t)
      (gaussianPosteriorMeasure μ α σ x_t) ≤ ε_MF)
    (htv : probTvDist (multivariateGaussian μ_app S_app)
      (meanFieldPosteriorGaussian μ α σ x_t) ≤ 1 / 600)
    (A : Matrix κ ι ℝ) {σ_y : ℝ} (hσy : σ_y ≠ 0) (y : EuclideanSpace ℝ κ) :
    |∫ x₀, TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x₀)
          (σ_y ^ 2 • (1 : Matrix κ κ ℝ)) y ∂(multivariateGaussian μ_app S_app) -
        ∫ x₀, TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x₀)
          (σ_y ^ 2 • (1 : Matrix κ κ ℝ)) y ∂(gaussianPosteriorMeasure μ α σ x_t)| ≤
      2 * (ε_MF +
        (Real.sqrt 2)⁻¹ *
          ‖Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app *
            TauCeti.covMatrix (gaussianPosteriorMeasure μ α σ x_t) *
            Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app - 1‖ +
        ‖(Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app).toEuclideanLin
          (μ_app - ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ α σ x_t))‖) *
        (2 * Real.pi * σ_y ^ 2) ^ (-(Fintype.card κ : ℝ) / 2) := by
  refine abs_approx_likelihood_sub_le_two_mul μ hα hσ x_t μ_app hS hMF htv
    (measurable_gaussianMeasurementLikelihood A σ_y y)
    (fun x₀ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) fun x₀ ↦ ?_
  rw [gaussianMeasurementLikelihood_eq_kernelPDF]
  exact gaussianKernelPDF_le 1 hσy y (A.toEuclideanLin x₀)

end FrobeniusPosteriorBounds

end MeanFieldAndLikelihoodBound

/-! ### 3. Counterexamples to the Literal Lebesgue-Integral Factor -/

section Counterexamples

/-- Underdetermined `1 × 2` linear Gaussian counterexample: for `A = Matrix.of ![![1, 0]]`,
`σ_y = 1`, and `y = 0`, the likelihood `x₀ ↦ p(y | x₀)` on `EuclideanSpace ℝ (Fin 2)` is invariant
along the second coordinate, so its `ENNReal` Lebesgue integral is `⊤` and it is not
Lebesgue-integrable. -/
theorem not_integrable_gaussianLikelihood_underdetermined_fin2 :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let g_y : EuclideanSpace ℝ (Fin 2) → ℝ := fun x₀ ↦
      TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x₀)
        ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
    (∫⁻ x₀, ENNReal.ofReal (g_y x₀) ∂volume = ⊤) ∧ ¬ Integrable g_y volume := by
  intro A g_y
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hgy_eq : ∀ x₀ : EuclideanSpace ℝ (Fin 2),
      g_y x₀ = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x₀ 0) ^ 2 / 2) := fun x₀ ↦ by
    dsimp only [g_y]
    rw [gaussianMeasurementLikelihood_eq_kernelPDF,
      gaussianKernelPDF_eq_of_ne_zero 1 one_ne_zero 0 (A.toEuclideanLin x₀), Fintype.card_fin]
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 1)) - (1 : ℝ) • A.toEuclideanLin x₀‖ ^ 2 =
        (x₀ 0) ^ 2 := by
      rw [one_smul, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq]
      simp [A, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    congr 1 <;> ring_nf
  let c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-1 / 2)
  have hc_pos : 0 < c := by positivity
  let S : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hS_vol : (volume : Measure (ℝ × ℝ)) S = ⊤ := by
    dsimp only [S]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_univ]
    norm_num
  have hge_on_S : ∀ p ∈ S, ENNReal.ofReal c ≤ ENNReal.ofReal (g_y (e.symm p)) := by
    intro p hp
    refine ENNReal.ofReal_le_ofReal ?_
    have hp0 : (e.symm p) 0 = p.1 := rfl
    have hsq : p.1 ^ 2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2]
    rw [hgy_eq (e.symm p), hp0]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hlint_top : ∫⁻ x₀, ENNReal.ofReal (g_y x₀) ∂volume = ⊤ := by
    rw [← he_mp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞)
        = ENNReal.ofReal c * (volume : Measure (ℝ × ℝ)) S := by
          rw [hS_vol, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
      _ = ∫⁻ _p in S, ENNReal.ofReal c ∂volume := (setLIntegral_const S _).symm
      _ ≤ ∫⁻ p in S, ENNReal.ofReal (g_y (e.symm p)) ∂volume :=
          setLIntegral_mono' hS_meas hge_on_S
      _ ≤ ∫⁻ p, ENNReal.ofReal (g_y (e.symm p)) ∂volume := setLIntegral_le_lintegral S _
  refine ⟨hlint_top, fun hint ↦ ?_⟩
  have hfin := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun x₀ ↦
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)).mp hint.hasFiniteIntegral
  exact hfin.ne hlint_top

private lemma isotropic_gaussianKernelPDF_fin2 {β : ℝ} (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianKernelPDF 1 (Real.sqrt β)⁻¹ x 0 =
      (β / (2 * Real.pi)) * Real.exp (-β * ‖x‖ ^ 2 / 2) := by
  have hσ : (Real.sqrt β)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hβ).ne'
  have hσ_sq : ((Real.sqrt β)⁻¹) ^ 2 = β⁻¹ := by rw [inv_pow, Real.sq_sqrt hβ.le]
  rw [gaussianKernelPDF_eq_of_ne_zero 1 hσ x 0, Fintype.card_fin, hσ_sq]
  have h1 : (2 * Real.pi * β⁻¹) ^ (-((2 : ℕ) : ℝ) / 2) = β / (2 * Real.pi) := by
    rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    field_simp [Real.pi_ne_zero, hβ.ne']
  have h2 : -‖x - (1 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * β⁻¹) =
      -β * ‖x‖ ^ 2 / 2 := by
    rw [smul_zero, sub_zero]
    field_simp [hβ.ne']
  rw [h1, h2]

private lemma multivariateGaussian_inv_smul_one_eq_withDensity_fin2 {β : ℝ} (hβ : 0 < β) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (β⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      volume.withDensity fun x ↦
        ENNReal.ofReal ((β / (2 * Real.pi)) * Real.exp (-β * ‖x‖ ^ 2 / 2)) := by
  have hσ : (Real.sqrt β)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hβ).ne'
  have hσ_sq : ((Real.sqrt β)⁻¹) ^ 2 = β⁻¹ := by rw [inv_pow, Real.sq_sqrt hβ.le]
  have hfg := forwardGaussianKernel_eq_withDensity (ι := Fin 2) 1 hσ 0
  rw [forwardGaussianKernel_def] at hfg
  dsimp only at hfg
  rw [smul_zero, hσ_sq] at hfg
  rw [hfg]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [isotropic_gaussianKernelPDF_fin2 hβ x]

private lemma integrable_and_integral_exp_neg_mul_norm_sq_fin2 {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-β * ‖x‖ ^ 2 / 2)) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-β * ‖x‖ ^ 2 / 2) ∂volume) =
        2 * Real.pi / β := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (β / (2 * Real.pi)) * Real.exp (-β * ‖x‖ ^ 2 / 2)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by dsimp only [f]; positivity
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂volume = 1 := by
    have hwd := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ν univ)
      (multivariateGaussian_inv_smul_one_eq_withDensity_fin2 hβ)
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hwd
    exact hwd.symm
  have hf_int : Integrable f volume := by
    refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nn), hlint]
    exact ENNReal.one_lt_top
  have hf_val : ∫ x, f x ∂volume = 1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nn)
    rw [hlint] at hof
    have htr := congrArg ENNReal.toReal hof
    simpa [ENNReal.toReal_ofReal (integral_nonneg hf_nn)] using htr
  have hexp_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-β * ‖x‖ ^ 2 / 2)) =
      fun x ↦ (2 * Real.pi / β) * f x := by
    ext x; dsimp only [f]; field_simp [Real.pi_ne_zero, hβ.ne']
  rw [hexp_eq]
  exact ⟨hf_int.const_mul _, by rw [integral_const_mul, hf_val, mul_one]⟩

section FrobeniusCounterexample

open scoped Matrix.Norms.Frobenius

/-- Invertible `2 × 2` counterexample on `EuclideanSpace ℝ (Fin 2)`: even when `A = 100 • 1` is
invertible so `g_y x₀ = p(y | x₀)` is strictly positive and Lebesgue-integrable with
`0 < ∫ g_y ∂volume = 1 / 10000`, there exist a Gaussian prior `μ₀` (giving exact Gaussian posterior
with `ε_MF = 0`), positive noise scales `0 < α, σ, σ_y`, positive-definite covariances, and an
approximate Gaussian posterior satisfying `0 < probTvDist < 1 / 600` for which the literal
Lebesgue-integral bound is strictly violated. -/
theorem exists_thm2_literal_integral_bound_counterexample_fin2 :
    ∃ (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure μ₀)
      (α σ : ℝ) (x_t μ_app : EuclideanSpace ℝ (Fin 2))
      (S_app : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (σ_y : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      let g_y : EuclideanSpace ℝ (Fin 2) → ℝ := fun x₀ ↦
        TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x₀)
          (σ_y ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) y
      let p_post := gaussianPosteriorMeasure μ₀ α σ x_t
      let p_mid := meanFieldPosteriorGaussian μ₀ α σ x_t
      let p_app := multivariateGaussian μ_app S_app
      let V := TauCeti.covMatrix p_post
      let m_post := ∫ x₀, x₀ ∂p_post
      let W := Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app
      0 < α ∧
      0 < σ ∧
      0 < σ_y ∧
      A.det ≠ 0 ∧
      Integrable g_y volume ∧
      0 < ∫ x₀, g_y x₀ ∂volume ∧
      S_app.PosDef ∧
      V.PosDef ∧
      probTvDist p_mid p_post = 0 ∧
      0 < probTvDist p_app p_mid ∧
      probTvDist p_app p_mid < 1 / 600 ∧
      2 * (0 + (Real.sqrt 2)⁻¹ * ‖W * V * W - 1‖ + ‖W.toEuclideanLin (μ_app - m_post)‖) *
          (∫ x₀, g_y x₀ ∂volume) <
        |∫ x₀, g_y x₀ ∂p_app - ∫ x₀, g_y x₀ ∂p_post| := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let a : ℝ := 100
  let δ : ℝ := 1 / 10000
  have ha_pos : 0 < a := by norm_num [a]
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hδ_pos : 0 < δ := by norm_num [δ]
  let A : Matrix (Fin 2) (Fin 2) ℝ := a • 1
  let μ₀ : Measure E₂ := multivariateGaussian 0 ((a ^ 2)⁻¹ • 1)
  let V₀ : Matrix (Fin 2) (Fin 2) ℝ := (2 * a ^ 2)⁻¹ • 1
  let S_app : Matrix (Fin 2) (Fin 2) ℝ := ((1 + δ) / (2 * a ^ 2)) • 1
  have hV₀_pd : V₀.PosDef := Matrix.PosDef.one.smul (by positivity)
  have hS_pd : S_app.PosDef := Matrix.PosDef.one.smul (by positivity)
  have hA_det : A.det ≠ 0 := by simp [A, ha_ne]
  let g_y : E₂ → ℝ := fun x₀ ↦
    TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x₀)
      ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
  have hgy_eq : ∀ x₀ : E₂, g_y x₀ = (2 * Real.pi)⁻¹ * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2) :=
    fun x₀ ↦ by
      dsimp only [g_y]
      rw [gaussianMeasurementLikelihood_eq_kernelPDF,
        gaussianKernelPDF_eq_of_ne_zero 1 one_ne_zero 0 (A.toEuclideanLin x₀), Fintype.card_fin]
      have hAx : A.toEuclideanLin x₀ = a • x₀ := by
        ext i; simp [A]; rfl
      have hnorm : ‖(0 : E₂) - (1 : ℝ) • A.toEuclideanLin x₀‖ ^ 2 = a ^ 2 * ‖x₀‖ ^ 2 := by
        rw [one_smul, zero_sub, norm_neg, hAx, norm_smul, Real.norm_of_nonneg ha_pos.le, mul_pow]
      have hpre : (2 * Real.pi * (1 : ℝ) ^ 2) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
        rw [one_pow, mul_one, show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
      rw [hnorm, hpre]
      congr 2; ring
  obtain ⟨hexp_int, hexp_val⟩ :=
    integrable_and_integral_exp_neg_mul_norm_sq_fin2 (show 0 < a ^ 2 by positivity)
  have hgy_int : Integrable g_y volume :=
    (hexp_int.const_mul (2 * Real.pi)⁻¹).congr
      (Filter.Eventually.of_forall fun x₀ ↦ (hgy_eq x₀).symm)
  have hgy_vol : ∫ x₀, g_y x₀ ∂volume = (a ^ 2)⁻¹ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hgy_eq), integral_const_mul, hexp_val]
    field_simp [Real.pi_ne_zero, ha_ne]
  have hgy_vol_pos : 0 < ∫ x₀, g_y x₀ ∂volume := by rw [hgy_vol]; positivity
  have hk_eq : ∀ x₀ : E₂, gaussianKernelPDF 1 a⁻¹ 0 x₀ =
      (a ^ 2 / (2 * Real.pi)) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2) := fun x₀ ↦ by
    rw [gaussianKernelPDF_eq_of_ne_zero 1 (inv_ne_zero ha_ne) 0 x₀, Fintype.card_fin]
    have hpre : (2 * Real.pi * (a⁻¹) ^ 2) ^ (-((2 : ℕ) : ℝ) / 2) = a ^ 2 / (2 * Real.pi) := by
      rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, inv_pow]
      field_simp [Real.pi_ne_zero, ha_ne]
    have hexp : -‖(0 : E₂) - (1 : ℝ) • x₀‖ ^ 2 / (2 * (a⁻¹) ^ 2) =
        -a ^ 2 * ‖x₀‖ ^ 2 / 2 := by
      rw [one_smul, zero_sub, norm_neg, inv_pow]
      field_simp [ha_ne]
    rw [hpre, hexp]
  have hμ₀_wd : μ₀ = volume.withDensity fun x₀ ↦
      ENNReal.ofReal ((a ^ 2 / (2 * Real.pi)) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2)) :=
    multivariateGaussian_inv_smul_one_eq_withDensity_fin2 (by positivity)
  obtain ⟨hexp2_int, hexp2_val⟩ :=
    integrable_and_integral_exp_neg_mul_norm_sq_fin2 (show 0 < 2 * a ^ 2 by positivity)
  have hmarg : gaussianMarginalDensity μ₀ 1 a⁻¹ 0 = a ^ 2 / (4 * Real.pi) := by
    rw [gaussianMarginalDensity_def]
    dsimp only
    rw [hμ₀_wd, TauCeti.Probability.integral_withDensity_ofReal
      (by fun_prop) (Filter.Eventually.of_forall fun x₀ ↦ by positivity)]
    have hprod : (fun x₀ : E₂ ↦
        ((a ^ 2 / (2 * Real.pi)) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2)) •
          gaussianKernelPDF 1 a⁻¹ 0 x₀) =
        fun x₀ ↦ (a ^ 2 / (2 * Real.pi)) ^ 2 * Real.exp (-(2 * a ^ 2) * ‖x₀‖ ^ 2 / 2) := by
      ext x₀
      rw [smul_eq_mul, hk_eq x₀]
      have hexp_add : Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2) =
          Real.exp (-(2 * a ^ 2) * ‖x₀‖ ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ((a ^ 2 / (2 * Real.pi)) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2)) *
              ((a ^ 2 / (2 * Real.pi)) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2))
          = (a ^ 2 / (2 * Real.pi)) ^ 2 *
              (Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2)) := by ring
        _ = _ := by rw [hexp_add]
    rw [hprod, integral_const_mul, hexp2_val]
    field_simp [Real.pi_ne_zero, ha_ne]; ring
  have hpost_eq : gaussianPosteriorMeasure μ₀ 1 a⁻¹ 0 = multivariateGaussian 0 V₀ := by
    have hmeas1 : Measurable fun x₀ : E₂ ↦
        ENNReal.ofReal ((a ^ 2 / (2 * Real.pi)) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2)) := by
      fun_prop
    have hmeas2 : Measurable fun x₀ : E₂ ↦
        ENNReal.ofReal ((a ^ 2 / (4 * Real.pi))⁻¹ * gaussianKernelPDF 1 a⁻¹ 0 x₀) :=
      ((continuous_gaussianKernelPDF_right 1 a⁻¹ 0).measurable.const_mul _).ennreal_ofReal
    rw [gaussianPosteriorMeasure_eq_withDensity μ₀ 1 (inv_ne_zero ha_ne) 0, hmarg, hμ₀_wd,
      ← withDensity_mul volume hmeas1 hmeas2,
      multivariateGaussian_inv_smul_one_eq_withDensity_fin2 (show 0 < 2 * a ^ 2 by positivity)]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (by positivity), hk_eq x₀]
    congr 1
    have hexp_add : Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2) =
        Real.exp (-(2 * a ^ 2) * ‖x₀‖ ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ((a ^ 2 / (2 * Real.pi)) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2)) *
            ((a ^ 2 / (4 * Real.pi))⁻¹ *
              ((a ^ 2 / (2 * Real.pi)) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2)))
        = ((a ^ 2 / (2 * Real.pi)) * (a ^ 2 / (4 * Real.pi))⁻¹ * (a ^ 2 / (2 * Real.pi))) *
            (Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2)) := by ring
      _ = (2 * a ^ 2 / (2 * Real.pi)) * Real.exp (-(2 * a ^ 2) * ‖x₀‖ ^ 2 / 2) := by
          rw [hexp_add]; congr 1; field_simp [Real.pi_ne_zero, ha_ne]; ring
  have hm_post : (∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ₀ 1 a⁻¹ 0)) = 0 := by
    rw [hpost_eq, integral_id_multivariateGaussian]
  have hV_post : TauCeti.covMatrix (gaussianPosteriorMeasure μ₀ 1 a⁻¹ 0) = V₀ := by
    rw [hpost_eq, TauCeti.Probability.covMatrix_multivariateGaussian 0 hV₀_pd.posSemidef]
  have hmid_eq : meanFieldPosteriorGaussian μ₀ 1 a⁻¹ 0 =
      gaussianPosteriorMeasure μ₀ 1 a⁻¹ 0 := by
    rw [meanFieldPosteriorGaussian_def, hm_post, hV_post, hpost_eq]
  have htv_mf : probTvDist (meanFieldPosteriorGaussian μ₀ 1 a⁻¹ 0)
      (gaussianPosteriorMeasure μ₀ 1 a⁻¹ 0) = 0 := by
    rw [hmid_eq, probTvDist_self]
  have hint_gauss : ∀ {β : ℝ} (hβ : 0 < β),
      ∫ x₀, g_y x₀ ∂(multivariateGaussian (0 : E₂) (β⁻¹ • 1)) =
        β / (2 * Real.pi * (β + a ^ 2)) := fun {β} hβ ↦ by
    obtain ⟨_, hexp_ba⟩ :=
      integrable_and_integral_exp_neg_mul_norm_sq_fin2 (show 0 < β + a ^ 2 by positivity)
    rw [multivariateGaussian_inv_smul_one_eq_withDensity_fin2 hβ,
      TauCeti.Probability.integral_withDensity_ofReal (by fun_prop)
        (Filter.Eventually.of_forall fun x₀ ↦ by positivity)]
    have hprod : (fun x₀ : E₂ ↦
        ((β / (2 * Real.pi)) * Real.exp (-β * ‖x₀‖ ^ 2 / 2)) • g_y x₀) =
        fun x₀ ↦ (β / (2 * Real.pi) ^ 2) * Real.exp (-(β + a ^ 2) * ‖x₀‖ ^ 2 / 2) := by
      ext x₀
      rw [smul_eq_mul, hgy_eq x₀]
      have hexp_add : Real.exp (-β * ‖x₀‖ ^ 2 / 2) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2) =
          Real.exp (-(β + a ^ 2) * ‖x₀‖ ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ((β / (2 * Real.pi)) * Real.exp (-β * ‖x₀‖ ^ 2 / 2)) *
              ((2 * Real.pi)⁻¹ * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2))
          = (β / (2 * Real.pi) ^ 2) *
              (Real.exp (-β * ‖x₀‖ ^ 2 / 2) * Real.exp (-a ^ 2 * ‖x₀‖ ^ 2 / 2)) := by
            field_simp [Real.pi_ne_zero]
        _ = _ := by rw [hexp_add]
    rw [hprod, integral_const_mul, hexp_ba]
    have hba : β + a ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hba]
  have hint_post : ∫ x₀, g_y x₀ ∂(gaussianPosteriorMeasure μ₀ 1 a⁻¹ 0) = (3 * Real.pi)⁻¹ := by
    rw [hpost_eq, hint_gauss (show 0 < 2 * a ^ 2 by positivity)]
    field_simp [Real.pi_ne_zero, ha_ne]; ring
  have hS_inv_form : S_app = ((2 * a ^ 2 / (1 + δ))⁻¹) • 1 := by
    simp only [S_app, inv_div]
  have hint_app : ∫ x₀, g_y x₀ ∂(multivariateGaussian 0 S_app) = ((3 + δ) * Real.pi)⁻¹ := by
    rw [hS_inv_form, hint_gauss (show 0 < 2 * a ^ 2 / (1 + δ) by positivity)]
    have h1d : 1 + δ ≠ 0 := by positivity
    have h3d : 3 + δ ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, ha_ne, h1d, h3d]; ring
  have htv_pos : 0 < probTvDist (multivariateGaussian 0 S_app)
      (meanFieldPosteriorGaussian μ₀ 1 a⁻¹ 0) := by
    rw [hmid_eq, hpost_eq]
    refine lt_of_le_of_ne (probTvDist_nonneg _ _) fun h0 ↦ ?_
    have heq := probTvDist_eq_zero_iff.mp h0.symm
    have hcov := congrArg TauCeti.covMatrix heq
    rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hS_pd.posSemidef,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hV₀_pd.posSemidef] at hcov
    have h00 := congrFun (congrFun hcov 0) 0
    simp only [S_app, V₀, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one] at h00
    norm_num [a, δ] at h00
  have htv_lt : probTvDist (multivariateGaussian 0 S_app)
      (meanFieldPosteriorGaussian μ₀ 1 a⁻¹ 0) < 1 / 600 := by
    rw [hmid_eq, hpost_eq, probTvDist_comm]
    have hdet_ratio : S_app.det / V₀.det = (1 + δ) ^ 2 := by
      simp only [S_app, V₀, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      field_simp [ha_ne]
    have h1d_ne : 1 + δ ≠ 0 := by positivity
    have hS_inv : S_app⁻¹ = ((2 * a ^ 2) / (1 + δ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      by_cases hij : i = j <;> simp [S_app, Matrix.one_apply, hij]; field_simp [ha_ne, h1d_ne]
    have htr : (S_app⁻¹ * V₀).trace = 2 / (1 + δ) := by
      rw [hS_inv]
      simp only [V₀, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
      field_simp [ha_ne, h1d_ne]
    have hlog_le : Real.log (S_app.det / V₀.det) ≤ 2 * δ + δ ^ 2 := by
      rw [hdet_ratio]
      calc Real.log ((1 + δ) ^ 2)
          ≤ (1 + δ) ^ 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 2 * δ + δ ^ 2 := by ring
    have hkl_lt : (klDiv (multivariateGaussian (0 : E₂) V₀)
        (multivariateGaussian 0 S_app)).toReal < 1 / 10000000 := by
      rw [toReal_klDiv_multivariateGaussian_same_mean 0 hV₀_pd hS_pd, Fintype.card_fin, htr]
      have hcard : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hcard]
      have hnum : 2⁻¹ * ((2 * δ + δ ^ 2) - 2 + 2 / (1 + δ)) < 1 / 10000000 := by norm_num [δ]
      linarith
    have hpv := probTvDist_le_sqrt_half_klDiv
      (klDiv_multivariateGaussian_ne_top (m₁ := (0 : E₂)) (m₂ := 0) hV₀_pd hS_pd)
    have hsqrt_lt :
        √((klDiv (multivariateGaussian (0 : E₂) V₀) (multivariateGaussian 0 S_app)).toReal / 2) <
          1 / 600 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    exact hpv.trans_lt hsqrt_lt
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app
  have hWSW : W * S_app * W = 1 := by
    calc W * S_app * W
        = Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app * Matrix.posSemidefRpow 1 S_app *
            Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app := by
          rw [Matrix.posSemidefRpow_one hS_pd.isHermitian]
      _ = Matrix.posSemidefRpow (-(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) S_app := by
          rw [Matrix.posSemidefRpow_mul_posSemidefRpow hS_pd.posSemidef,
            Matrix.posSemidefRpow_mul_posSemidefRpow hS_pd.posSemidef]
      _ = Matrix.posSemidefRpow 0 S_app := by norm_num
      _ = 1 := Matrix.posSemidefRpow_zero_of_posDef hS_pd
  have hV₀_smul : V₀ = (1 + δ)⁻¹ • S_app := by
    ext i j
    simp only [V₀, S_app, Matrix.smul_apply, smul_eq_mul]
    field_simp [ha_ne, show 1 + δ ≠ 0 by positivity]
  have hWVW_norm : (Real.sqrt 2)⁻¹ * ‖W * V₀ * W - 1‖ = δ / (1 + δ) := by
    have hsub : W * V₀ * W - 1 = ((1 + δ)⁻¹ - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hV₀_smul, Matrix.mul_smul, Matrix.smul_mul, hWSW, sub_smul, one_smul]
    rw [hsub, Matrix.frobenius_norm_smul_one, Fintype.card_fin]
    have hcard : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcard, Real.norm_eq_abs,
      show (1 + δ)⁻¹ - 1 = -(δ / (1 + δ)) by field_simp [show 1 + δ ≠ 0 by positivity]; ring,
      abs_neg, abs_of_pos (by positivity)]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hrhs_val : 2 * (0 + (Real.sqrt 2)⁻¹ * ‖W * V₀ * W - 1‖ +
      ‖W.toEuclideanLin ((0 : E₂) - 0)‖) * (∫ x₀, g_y x₀ ∂volume) =
      2 * (δ / (1 + δ)) * (a ^ 2)⁻¹ := by
    rw [sub_self, map_zero, norm_zero, zero_add, add_zero, hWVW_norm, hgy_vol]
  have hlhs_gt : 2 * (δ / (1 + δ)) * (a ^ 2)⁻¹ <
      |∫ x₀, g_y x₀ ∂(multivariateGaussian 0 S_app) -
        ∫ x₀, g_y x₀ ∂(gaussianPosteriorMeasure μ₀ 1 a⁻¹ 0)| := by
    rw [hint_app, hint_post]
    have hdiff : ((3 + δ) * Real.pi)⁻¹ - (3 * Real.pi)⁻¹ =
        -(δ / (3 * (3 + δ) * Real.pi)) := by
      have h3d : 3 + δ ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, h3d]; ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hdenom_pos : 0 < 3 * (3 + δ) * Real.pi := by positivity
    have hdenom_lt : 3 * (3 + δ) * Real.pi < 3 * (3 + δ) * 4 := by nlinarith
    calc 2 * (δ / (1 + δ)) * (a ^ 2)⁻¹
        < δ / (3 * (3 + δ) * 4) := by norm_num [a, δ]
      _ < δ / (3 * (3 + δ) * Real.pi) :=
          div_lt_div_of_pos_left hδ_pos hdenom_pos hdenom_lt
  refine ⟨μ₀, inferInstance, 1, a⁻¹, 0, 0, S_app, A, 1, 0,
    zero_lt_one, inv_pos.mpr ha_pos, zero_lt_one,
    hA_det, hgy_int, hgy_vol_pos, hS_pd, ?_, htv_mf, htv_pos, htv_lt, ?_⟩
  · rw [hV_post]; exact hV₀_pd
  · dsimp only
    rw [hV_post, hm_post, hrhs_val]
    exact hlhs_gt

end FrobeniusCounterexample

end Counterexamples

/-! ### 4. Joint Non-Gaussian Intended-Domain Witness -/

section NonVacuityWitness

open scoped Matrix.Norms.Frobenius

/-- Joint intended-domain witness on `EuclideanSpace ℝ (Fin 2)` exhibiting a genuinely non-Gaussian
posterior (`0 < probTvDist p_mid p_post`) from a symmetric four-point prior at `α = 1, σ = 1,
x_t = 0`, full-rank positive-definite covariances `V ≠ S_app`, distinct means `μ_app ≠ m_post`,
`0 < probTvDist p_app p_mid ≤ 1 / 600`, and an underdetermined `1 × 2` linear Gaussian model for
which both conclusions of the repaired posterior error theorem hold simultaneously. -/
theorem exists_posteriorError_thm2_witness_fin2 :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure μ)
      (μ_app : EuclideanSpace ℝ (Fin 2)) (S_app : Matrix (Fin 2) (Fin 2) ℝ)
      (A : Matrix (Fin 1) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      let p_post := gaussianPosteriorMeasure μ 1 1 0
      let p_mid := meanFieldPosteriorGaussian μ 1 1 0
      let p_app := multivariateGaussian μ_app S_app
      let V := TauCeti.covMatrix p_post
      let m_post := ∫ x₀, x₀ ∂p_post
      let W := Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S_app
      let ε_MF := probTvDist p_mid p_post
      let g_y : EuclideanSpace ℝ (Fin 2) → ℝ := fun x₀ ↦
        TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x₀)
          ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) y
      0 < ε_MF ∧
      V.PosDef ∧
      S_app.PosDef ∧
      μ_app ≠ m_post ∧
      S_app ≠ V ∧
      0 < probTvDist p_app p_mid ∧
      probTvDist p_app p_mid ≤ 1 / 600 ∧
      probTvDist p_app p_mid ≤
        (Real.sqrt 2)⁻¹ * (‖W * V * W - 1‖ + ‖W.toEuclideanLin (μ_app - m_post)‖) ∧
      |∫ x₀, g_y x₀ ∂p_app - ∫ x₀, g_y x₀ ∂p_post| ≤
        (ε_MF + (Real.sqrt 2)⁻¹ * (‖W * V * W - 1‖ + ‖W.toEuclideanLin (μ_app - m_post)‖)) *
          (2 * Real.pi * (1 : ℝ) ^ 2) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let e₀ : E₂ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ : E₂ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let w : ℝ≥0∞ := 1 / 4
  let μ : Measure E₂ :=
    w • Measure.dirac e₀ + w • Measure.dirac (-e₀) +
      w • Measure.dirac e₁ + w • Measure.dirac (-e₁)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, w, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [show (1 / 4 : ℝ≥0∞) + 1 / 4 + 1 / 4 + 1 / 4 =
      ((1 / 4 : ℝ≥0∞) + 1 / 4) + ((1 / 4 : ℝ≥0∞) + 1 / 4) by ac_rfl]
    have hquarter : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 := by
      have h := congrArg (fun x : ℝ≥0∞ ↦ (1 / 2 : ℝ≥0∞) * x) ENNReal.inv_two_add_inv_two
      simp only [one_div, mul_add,
        ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_one] at h
      norm_num at h ⊢
      exact h
    rw [hquarter, one_div, ENNReal.inv_two_add_inv_two]
  have hint_w : ∀ {F : Type} [NormedAddCommGroup F] (a : E₂) (g : E₂ → F),
      Continuous g → Integrable g (w • Measure.dirac a) := fun a g hg ↦
    ⟨hg.stronglyMeasurable.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_smul_measure, lintegral_dirac]
      exact ENNReal.mul_lt_top (by norm_num [w]) ENNReal.coe_lt_top⟩
  have hnorm_e₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  have hnorm_e₁ : ‖e₁‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1
  set p₀ := gaussianKernelPDF 1 1 0 e₀
  have hp₀_pos : 0 < p₀ := gaussianKernelPDF_pos 1 one_ne_zero 0 e₀
  have hk_eq_all : gaussianKernelPDF 1 1 0 (-e₀) = p₀ ∧
      gaussianKernelPDF 1 1 0 e₁ = p₀ ∧ gaussianKernelPDF 1 1 0 (-e₁) = p₀ := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · dsimp only [p₀]
        rw [gaussianKernelPDF_eq_of_ne_zero 1 one_ne_zero,
          gaussianKernelPDF_eq_of_ne_zero 1 one_ne_zero]
        simp [one_smul, norm_neg, hnorm_e₀, hnorm_e₁]
  have hμ_int : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (g : E₂ → F), Continuous g →
        ∫ y, g y ∂μ = (1 / 4 : ℝ) • g e₀ + (1 / 4 : ℝ) • g (-e₀) +
          (1 / 4 : ℝ) • g e₁ + (1 / 4 : ℝ) • g (-e₁) := fun g hg ↦ by
    have h1 := hint_w e₀ g hg
    have h2 := hint_w (-e₀) g hg
    have h3 := hint_w e₁ g hg
    have h4 := hint_w (-e₁) g hg
    dsimp only [μ]
    rw [integral_add_measure ((h1.add_measure h2).add_measure h3) h4,
      integral_add_measure (h1.add_measure h2) h3,
      integral_add_measure h1 h2,
      integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
    simp [w]
  have hmarg : gaussianMarginalDensity μ 1 1 0 = p₀ := by
    rw [gaussianMarginalDensity_def]
    dsimp only
    rw [hμ_int _ (continuous_gaussianKernelPDF_right 1 1 0),
      hk_eq_all.1, hk_eq_all.2.1, hk_eq_all.2.2]
    simp only [smul_eq_mul, show gaussianKernelPDF 1 1 0 e₀ = p₀ from rfl]; ring
  have hpost_int : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : E₂ → F), Continuous f → ∫ y, f y ∂(gaussianPosteriorMeasure μ 1 1 0) =
        (1 / 4 : ℝ) • f e₀ + (1 / 4 : ℝ) • f (-e₀) +
          (1 / 4 : ℝ) • f e₁ + (1 / 4 : ℝ) • f (-e₁) := fun f hf ↦ by
    rw [integral_gaussianPosteriorMeasure_eq_div μ 1 one_ne_zero 0, hmarg,
      hμ_int (fun x₀ ↦ gaussianKernelPDF 1 1 0 x₀ • f x₀)
        (Continuous.smul (continuous_gaussianKernelPDF_right 1 1 0) hf),
      hk_eq_all.1, hk_eq_all.2.1, hk_eq_all.2.2,
      show gaussianKernelPDF 1 1 0 e₀ = p₀ from rfl]
    simp only [smul_add, smul_smul]
    have hp_cancel : p₀⁻¹ * (1 / 4 * p₀) = 1 / 4 := by field_simp [hp₀_pos.ne']
    rw [hp_cancel]
  have hm_post : ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ 1 1 0) = 0 := by
    rw [hpost_int (fun y ↦ y) continuous_id]
    ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.basisFun_apply]
  let V₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have hV₀_pd : V₀.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hneg_apply : ∀ (v : E₂) (k : Fin 2), (-v) k = -(v k) := fun _ _ ↦ rfl
  have hV_post : TauCeti.covMatrix (gaussianPosteriorMeasure μ 1 1 0) = V₀ := by
    have _ : IsProbabilityMeasure (gaussianPosteriorMeasure μ 1 1 0) :=
      isProbabilityMeasure_gaussianPosteriorMeasure μ 1 one_ne_zero 0
    ext i j
    rw [TauCeti.covMatrix_apply, covariance,
      hpost_int (fun y : E₂ ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i).continuous,
      hpost_int (fun y : E₂ ↦ y j) (EuclideanSpace.proj (𝕜 := ℝ) j).continuous,
      hpost_int (fun y : E₂ ↦
        (y i - ((1 / 4 : ℝ) • e₀ i + (1 / 4 : ℝ) • (-e₀) i +
          (1 / 4 : ℝ) • e₁ i + (1 / 4 : ℝ) • (-e₁) i)) *
        (y j - ((1 / 4 : ℝ) • e₀ j + (1 / 4 : ℝ) • (-e₀) j +
          (1 / 4 : ℝ) • e₁ j + (1 / 4 : ℝ) • (-e₁) j)))
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const))]
    fin_cases i <;> fin_cases j <;>
      simp [V₀, hneg_apply, e₀, e₁, EuclideanSpace.basisFun_apply, smul_eq_mul] <;> norm_num
  have hmid_eq : meanFieldPosteriorGaussian μ 1 1 0 = multivariateGaussian 0 V₀ := by
    rw [meanFieldPosteriorGaussian_def, hm_post, hV_post]
  have hmf_pos : 0 < probTvDist (meanFieldPosteriorGaussian μ 1 1 0)
      (gaussianPosteriorMeasure μ 1 1 0) := by
    have _ : IsProbabilityMeasure (gaussianPosteriorMeasure μ 1 1 0) :=
      isProbabilityMeasure_gaussianPosteriorMeasure μ 1 one_ne_zero 0
    refine lt_of_le_of_ne (probTvDist_nonneg _ _) fun h0 ↦ ?_
    have heq := probTvDist_eq_zero_iff.mp h0.symm
    have hmid_sing : (meanFieldPosteriorGaussian μ 1 1 0) {e₀} = 0 := by
      rw [hmid_eq]
      exact InformationTheory.multivariateGaussian_absolutelyContinuous_volume 0 hV₀_pd
        (measure_singleton e₀)
    have hpost_sing : (gaussianPosteriorMeasure μ 1 1 0) {e₀} ≠ 0 := by
      rw [gaussianPosteriorMeasure_eq_withDensity μ 1 one_ne_zero 0, hmarg,
        withDensity_apply _ (measurableSet_singleton e₀)]
      have hle : w • Measure.dirac e₀ ≤ μ :=
        ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).trans
          (Measure.le_add_right le_rfl)
      have hge : (1 / 4 : ℝ≥0∞) ≤
          ∫⁻ x₀ in ({e₀} : Set E₂), ENNReal.ofReal (p₀⁻¹ * gaussianKernelPDF 1 1 0 x₀) ∂μ := by
        calc (1 / 4 : ℝ≥0∞)
            = w * ENNReal.ofReal (p₀⁻¹ * gaussianKernelPDF 1 1 0 e₀) := by
              rw [show gaussianKernelPDF 1 1 0 e₀ = p₀ from rfl, inv_mul_cancel₀ hp₀_pos.ne',
                ENNReal.ofReal_one, mul_one]
          _ = ∫⁻ x₀ in ({e₀} : Set E₂),
                ENNReal.ofReal (p₀⁻¹ * gaussianKernelPDF 1 1 0 x₀) ∂(w • Measure.dirac e₀) := by
              rw [← lintegral_indicator (measurableSet_singleton e₀), lintegral_smul_measure,
                lintegral_dirac, indicator_of_mem (mem_singleton e₀), smul_eq_mul]
          _ ≤ _ := lintegral_mono' (Measure.restrict_mono subset_rfl hle) le_rfl
      exact ne_of_gt ((show (0 : ℝ≥0∞) < 1 / 4 by norm_num).trans_le hge)
    exact hpost_sing (heq ▸ hmid_sing)
  let ε : ℝ := 1 / 1000000
  let μ_app : E₂ := EuclideanSpace.single 0 ε
  let S_app : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 + ε) • 1
  have hS_pd : S_app.PosDef := Matrix.PosDef.one.smul (by norm_num [ε])
  have hμ_ne : μ_app ≠ ∫ x₀, x₀ ∂(gaussianPosteriorMeasure μ 1 1 0) := by
    rw [hm_post]
    intro h
    have h0 := congrArg (fun v : E₂ ↦ v 0) h
    simp [μ_app, ε] at h0
  have hS_ne : S_app ≠ TauCeti.covMatrix (gaussianPosteriorMeasure μ 1 1 0) := by
    rw [hV_post]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [S_app, V₀, ε] at h00
  have htv_app_pos : 0 < probTvDist (multivariateGaussian μ_app S_app)
      (meanFieldPosteriorGaussian μ 1 1 0) := by
    refine lt_of_le_of_ne (probTvDist_nonneg _ _) fun h0 ↦ hμ_ne ?_
    have heq := probTvDist_eq_zero_iff.mp h0.symm
    have hm_eq := congrArg (fun ν : Measure E₂ ↦ ∫ x₀, x₀ ∂ν) heq
    rw [integral_id_multivariateGaussian, integral_id_meanFieldPosteriorGaussian] at hm_eq
    exact hm_eq
  have htv_app_le : probTvDist (multivariateGaussian μ_app S_app)
      (meanFieldPosteriorGaussian μ 1 1 0) ≤ 1 / 600 := by
    rw [hmid_eq]
    have hV₀_inv : V₀⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; by_cases hij : i = j <;> simp [V₀, Matrix.one_apply, hij]
    have hdet_ratio : V₀.det / S_app.det = (1 / 2 : ℝ) ^ 2 / (1 / 2 + ε) ^ 2 := by
      simp [V₀, S_app]
    have hlog_le : Real.log (V₀.det / S_app.det) ≤ 0 := by
      rw [hdet_ratio]
      exact Real.log_nonpos (by positivity) (div_le_one_of_le₀ (by norm_num [ε]) (by positivity))
    have htr : (V₀⁻¹ * S_app).trace = 2 + 4 * ε := by
      rw [hV₀_inv]
      simp only [S_app, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      norm_num [ε]
    have hquad : ⟪(0 : E₂) - μ_app, V₀⁻¹.toEuclideanLin (0 - μ_app)⟫ = 2 * ε ^ 2 := by
      rw [hV₀_inv, zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      simp [μ_app, dotProduct, Matrix.mulVec, EuclideanSpace.single, sq]
      ring
    have hkl_le : (klDiv (multivariateGaussian μ_app S_app)
        (multivariateGaussian 0 V₀)).toReal ≤ 3 * ε := by
      rw [toReal_klDiv_multivariateGaussian μ_app 0 hS_pd hV₀_pd, Fintype.card_fin, htr, hquad]
      have hcard : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hcard]
      nlinarith [show ε = 1 / 1000000 from rfl]
    have hpv := probTvDist_le_sqrt_half_klDiv
      (klDiv_multivariateGaussian_ne_top (m₁ := μ_app) (m₂ := 0) hS_pd hV₀_pd)
    have hsqrt_le :
        √((klDiv (multivariateGaussian μ_app S_app) (multivariateGaussian 0 V₀)).toReal / 2) ≤
          1 / 600 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num,
        (div_le_div_of_nonneg_right hkl_le (by norm_num)).trans (by norm_num [ε])⟩
    exact hpv.trans hsqrt_le
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2]]
  have hV_pd' : (TauCeti.covMatrix (gaussianPosteriorMeasure μ 1 1 0)).PosDef := by
    rw [hV_post]; exact hV₀_pd
  refine ⟨μ, hprob, μ_app, S_app, A, 0, hmf_pos, hV_pd', hS_pd, hμ_ne, hS_ne,
    htv_app_pos, htv_app_le,
    probTvDist_approx_meanFieldPosterior_le μ one_ne_zero one_ne_zero 0 μ_app hS_pd htv_app_le,
    abs_approx_gaussianLikelihood_sub_le μ one_ne_zero one_ne_zero 0 μ_app hS_pd le_rfl
      htv_app_le A one_ne_zero 0⟩

end NonVacuityWitness

end Papers.arxiv_2503_10237
