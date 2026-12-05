module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braghadeesh Lakshminarayanan, Cristian R.
   Rojas, "On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter
   Estimation", arXiv:2508.18201 (v1), https://arxiv.org/abs/2508.18201. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.Quantile

/-!
# Decision-Theoretic Problem Setup, Quantile Compression, and Regularity Assumptions

This module formalizes Section 2 (`Overview of the TS Estimator`) and Sections 3.0–3.1
(`Asymptotic Analysis of TS Estimator` and `Main Assumptions`) of Braghadeesh Lakshminarayanan
and Cristian R. Rojas, *"On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven
Parameter Estimation"* (`arXiv:2508.18201v1`), under standard Lean axioms:

1. **Section 2 — Squared Loss, Frequentist/Bayes Risk, Posterior Mean, and Two-Stage Framework**:
   Squared Euclidean loss `squaredLoss` and scalar loss `scalarSquaredLoss` (`squaredLoss_fin_one`),
   risk `estimatorRisk`, Bayes risk `bayesRisk`, posterior expected loss `posteriorExpectedLoss`,
   posterior mean `posteriorMean`, bias-variance identity
   `posteriorExpectedLoss_eq_add_squaredLoss_posteriorMean`, global optimality and uniqueness
   (`isMinOn_posteriorExpectedLoss_posteriorMean`,
   `isMinOn_posteriorExpectedLoss_iff_eq_posteriorMean`), two-stage composite estimator
   `tsCompositeEstimator`, empirical training risk `tsEmpiricalTrainingRisk`, strong consistency
   `IsTSConsistent`, and asymptotic normality predicates `IsTSAsymptoticallyNormal` and
   `IsTSMultivariateAsymptoticallyNormal`.
2. **Sections 3.0 & 3.1 — Quantile First-Stage Compression, Feature Regression, and Assumptions**:
   Interior quantile levels `quantileLevel` ($\gamma_k = \frac{k+1}{n+1}$) and `quantileLevelVec`,
   `1`-indexed sample order statistics `sampleOrderStat` bridged to `TauCeti.orderStatistic`,
   sample quantiles `sampleQuantile`, first-stage compression `firstStageCompression`, population
   $\gamma$-quantiles `populationQuantile` bridged to `MeasureTheory.Measure.quantile` and
   `ProbabilityTheory.genInvCdf`, target quantile vector `targetQuantileVec`, second-stage models
   `secondStageModel` and `multivariateSecondStageModel`, composed estimators `twoStageEstimator`
   and `multivariateTwoStageEstimator`, and regularity conditions `IsLinearlyIdentifiable`,
   `IsMultivariateLinearlyIdentifiable`, `HasInvertibleFeatureGram`, and `HasStrictQuantileAt`.

## Main declarations

- `Papers.«arxiv-2508.18201».squaredLoss`, `Papers.«arxiv-2508.18201».scalarSquaredLoss`
- `Papers.«arxiv-2508.18201».estimatorRisk`, `Papers.«arxiv-2508.18201».bayesRisk`
- `Papers.«arxiv-2508.18201».posteriorExpectedLoss`, `Papers.«arxiv-2508.18201».posteriorMean`,
  `Papers.«arxiv-2508.18201».posteriorExpectedLoss_eq_add_squaredLoss_posteriorMean`,
  `Papers.«arxiv-2508.18201».isMinOn_posteriorExpectedLoss_posteriorMean`,
  `Papers.«arxiv-2508.18201».isMinOn_posteriorExpectedLoss_iff_eq_posteriorMean`
- `Papers.«arxiv-2508.18201».tsCompositeEstimator`,
  `Papers.«arxiv-2508.18201».tsEmpiricalTrainingRisk`, `Papers.«arxiv-2508.18201».IsTSConsistent`,
  `Papers.«arxiv-2508.18201».IsTSAsymptoticallyNormal`,
  `Papers.«arxiv-2508.18201».IsTSMultivariateAsymptoticallyNormal`
- `Papers.«arxiv-2508.18201».quantileLevel`, `Papers.«arxiv-2508.18201».quantileLevelVec`,
  `Papers.«arxiv-2508.18201».sampleOrderStat`, `Papers.«arxiv-2508.18201».sampleQuantile`,
  `Papers.«arxiv-2508.18201».firstStageCompression`
- `Papers.«arxiv-2508.18201».populationQuantile`, `Papers.«arxiv-2508.18201».targetQuantileVec`
- `Papers.«arxiv-2508.18201».secondStageModel`,
  `Papers.«arxiv-2508.18201».multivariateSecondStageModel`,
  `Papers.«arxiv-2508.18201».twoStageEstimator`,
  `Papers.«arxiv-2508.18201».multivariateTwoStageEstimator`
- `Papers.«arxiv-2508.18201».IsLinearlyIdentifiable`,
  `Papers.«arxiv-2508.18201».IsMultivariateLinearlyIdentifiable`,
  `Papers.«arxiv-2508.18201».HasInvertibleFeatureGram`,
  `Papers.«arxiv-2508.18201».HasStrictQuantileAt`

## Source correspondence

- Section 2 (`\label{sec: problem statement}`, `\label{subsec: problem_setup}`,
  `\label{subsec: problem_statement}`): `\label{eq: loss}` (`squaredLoss`, `scalarSquaredLoss`),
  `\label{eq: risk}` (`estimatorRisk`, `bayesRisk`), `\label{eq: bayes_estimator}`
  (`posteriorExpectedLoss`, `posteriorMean`,
  `posteriorExpectedLoss_eq_add_squaredLoss_posteriorMean`), `\label{eq: ts_estimator}`,
  `\label{eq: ts_composite}`, `\label{eq:g_star}`, `\label{eq: final_ts}`, `\label{eq: limit_ts}`
  (`tsCompositeEstimator`, `tsEmpiricalTrainingRisk`), `\label{def: ts_consistency}`
  (`IsTSConsistent`), `\label{def: ts_normality}` (`IsTSAsymptoticallyNormal`,
  `IsTSMultivariateAsymptoticallyNormal`).
- Sections 3.0 & 3.1 (`\label{sec: Asymptotic analysis}`, `\label{subsec: assumptions}`):
  `\label{def: sample quantile}`, `\label{eq: first_stage_data}` (`quantileLevel`,
  `sampleOrderStat`, `sampleQuantile`, `firstStageCompression`), `\label{eq: h_theta}`
  (`populationQuantile`, `targetQuantileVec`), `\label{eq: supervised_representation}`,
  `\label{eq: second_stage_TS}`, `\label{eq: final_TS}` (`secondStageModel`,
  `multivariateSecondStageModel`, `twoStageEstimator`, `multivariateTwoStageEstimator`),
  `\label{assumption: identifiability}` (`IsLinearlyIdentifiable`,
  `IsMultivariateLinearlyIdentifiable`), `\label{assumption: invertibility}`
  (`HasInvertibleFeatureGram`), `\label{assumption: F_diff}` (`HasStrictQuantileAt`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_18201

/-! ### Section 2: Problem Setup, Squared Loss, Risk, and Bayes Optimality -/

/-- Squared Euclidean loss $L(\boldsymbol{\theta}, \hat{\boldsymbol{\theta}}) =
\lVert \boldsymbol{\theta} - \hat{\boldsymbol{\theta}} \rVert_2^2$ on
`EuclideanSpace ℝ (Fin d)`. -/
def squaredLoss {d : ℕ} (θ θ_hat : EuclideanSpace ℝ (Fin d)) : ℝ := ‖θ - θ_hat‖ ^ 2
/-- Function-level unfolding of `squaredLoss`. -/
theorem squaredLoss_def {d : ℕ} : squaredLoss (d := d) = fun θ θ_hat ↦ ‖θ - θ_hat‖ ^ 2 := rfl
/-- Pointwise evaluation of `squaredLoss`. -/
@[simp, grind =]
theorem squaredLoss_apply {d : ℕ} (θ θ_hat : EuclideanSpace ℝ (Fin d)) :
    squaredLoss θ θ_hat = ‖θ - θ_hat‖ ^ 2 := rfl
/-- Squared Euclidean loss is nonnegative. -/
theorem squaredLoss_nonneg {d : ℕ} (θ θ_hat : EuclideanSpace ℝ (Fin d)) :
    0 ≤ squaredLoss θ θ_hat := sq_nonneg ‖θ - θ_hat‖

/-- Squared Euclidean loss vanishes on identical parameter vectors. -/
theorem squaredLoss_self {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) : squaredLoss θ θ = 0 := by
  simp [squaredLoss]
/-- Squared Euclidean loss is symmetric in its two arguments. -/
theorem squaredLoss_comm {d : ℕ} (θ θ_hat : EuclideanSpace ℝ (Fin d)) :
    squaredLoss θ θ_hat = squaredLoss θ_hat θ := by simp only [squaredLoss, norm_sub_rev]

/-- Squared Euclidean loss vanishes if and only if the two parameter vectors are equal. -/
theorem squaredLoss_eq_zero_iff {d : ℕ} (θ θ_hat : EuclideanSpace ℝ (Fin d)) :
    squaredLoss θ θ_hat = 0 ↔ θ = θ_hat := by
  rw [squaredLoss_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Squared Euclidean loss expressed as the inner product of the estimation error with itself. -/
theorem squaredLoss_eq_inner {d : ℕ} (θ θ_hat : EuclideanSpace ℝ (Fin d)) :
    squaredLoss θ θ_hat = ⟪θ - θ_hat, θ - θ_hat⟫ := by
  rw [squaredLoss_apply, real_inner_self_eq_norm_sq]

/-- Scalar squared error loss $L(\theta, \hat{\theta}) = (\theta - \hat{\theta})^2$ on `ℝ`. -/
def scalarSquaredLoss (θ θ_hat : ℝ) : ℝ := (θ - θ_hat) ^ 2
/-- Function-level unfolding of `scalarSquaredLoss`. -/
theorem scalarSquaredLoss_def : scalarSquaredLoss = fun θ θ_hat : ℝ ↦ (θ - θ_hat) ^ 2 := rfl
/-- Pointwise evaluation of `scalarSquaredLoss`. -/
@[simp, grind =]
theorem scalarSquaredLoss_apply (θ θ_hat : ℝ) : scalarSquaredLoss θ θ_hat = (θ - θ_hat) ^ 2 := rfl
/-- Scalar squared loss is nonnegative. -/
theorem scalarSquaredLoss_nonneg (θ θ_hat : ℝ) : 0 ≤ scalarSquaredLoss θ θ_hat :=
  sq_nonneg (θ - θ_hat)
/-- Scalar squared loss vanishes at equal parameters. -/
theorem scalarSquaredLoss_self (θ : ℝ) : scalarSquaredLoss θ θ = 0 := by simp [scalarSquaredLoss]
/-- Scalar squared loss is symmetric. -/
theorem scalarSquaredLoss_comm (θ θ_hat : ℝ) :
    scalarSquaredLoss θ θ_hat = scalarSquaredLoss θ_hat θ := by
  simp only [scalarSquaredLoss]; ring
/-- Scalar squared loss vanishes if and only if the parameters are equal. -/
theorem scalarSquaredLoss_eq_zero_iff (θ θ_hat : ℝ) :
    scalarSquaredLoss θ θ_hat = 0 ↔ θ = θ_hat := by
  rw [scalarSquaredLoss_apply, sq_eq_zero_iff, sub_eq_zero]

/-- Compatibility between `squaredLoss` on `EuclideanSpace ℝ (Fin 1)` and `scalarSquaredLoss` on
`ℝ`. -/
theorem squaredLoss_fin_one (θ θ_hat : EuclideanSpace ℝ (Fin 1)) :
    squaredLoss θ θ_hat = scalarSquaredLoss (θ 0) (θ_hat 0) := by
  rw [squaredLoss_apply, EuclideanSpace.norm_sq_eq]
  simp [scalarSquaredLoss, Real.norm_eq_abs, sq_abs]

/-- Parameter estimation risk $R(\boldsymbol{\theta}, \hat{\boldsymbol{\theta}}) =
\mathbb{E}_{\mathbb{P}_{\boldsymbol{\theta}}}[L(\boldsymbol{\theta},
\hat{\boldsymbol{\theta}})]$. -/
def estimatorRisk {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P_θ : Measure Ω)
    (θ : EuclideanSpace ℝ (Fin d)) (θ_hat : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, squaredLoss θ (θ_hat ω) ∂P_θ
/-- Function-level unfolding of `estimatorRisk`. -/
theorem estimatorRisk_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P_θ : Measure Ω)
    (θ : EuclideanSpace ℝ (Fin d)) (θ_hat : Ω → EuclideanSpace ℝ (Fin d)) :
    estimatorRisk P_θ θ θ_hat = ∫ ω, squaredLoss θ (θ_hat ω) ∂P_θ := rfl
/-- Pointwise evaluation of `estimatorRisk`. -/
@[simp, grind =]
theorem estimatorRisk_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P_θ : Measure Ω)
    (θ : EuclideanSpace ℝ (Fin d)) (θ_hat : Ω → EuclideanSpace ℝ (Fin d)) :
    estimatorRisk P_θ θ θ_hat = ∫ ω, ‖θ - θ_hat ω‖ ^ 2 ∂P_θ := rfl
/-- Parameter estimation risk is always nonnegative. -/
theorem estimatorRisk_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P_θ : Measure Ω)
    (θ : EuclideanSpace ℝ (Fin d)) (θ_hat : Ω → EuclideanSpace ℝ (Fin d)) :
    0 ≤ estimatorRisk P_θ θ θ_hat :=
  integral_nonneg fun ω ↦ squaredLoss_nonneg θ (θ_hat ω)

/-- Prior-integrated Bayes risk $\int R(\boldsymbol{\theta}, \hat{\boldsymbol{\theta}}) \,
d\pi(\boldsymbol{\theta})$ of an estimator $\hat{\boldsymbol{\theta}}$. -/
def bayesRisk {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (π : Measure (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω) (θ_hat : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ θ, estimatorRisk (P θ) θ θ_hat ∂π
/-- Function-level unfolding of `bayesRisk`. -/
theorem bayesRisk_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d))) (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (θ_hat : Ω → EuclideanSpace ℝ (Fin d)) :
    bayesRisk π P θ_hat = ∫ θ, estimatorRisk (P θ) θ θ_hat ∂π := rfl
/-- Bayes risk is always nonnegative. -/
theorem bayesRisk_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d))) (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (θ_hat : Ω → EuclideanSpace ℝ (Fin d)) : 0 ≤ bayesRisk π P θ_hat :=
  integral_nonneg fun θ ↦ estimatorRisk_nonneg (P θ) θ θ_hat

/-- Posterior expected squared Euclidean loss
$\int L(\boldsymbol{\theta}, \boldsymbol{\eta}) \, d\pi_{\mathrm{post}}(\boldsymbol{\theta})$ of a
candidate action $\boldsymbol{\eta} \in \mathbb{R}^d$. -/
def posteriorExpectedLoss {d : ℕ}
    (π_post : Measure (EuclideanSpace ℝ (Fin d))) (η : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ θ, squaredLoss θ η ∂π_post
/-- Function-level unfolding of `posteriorExpectedLoss`. -/
theorem posteriorExpectedLoss_def {d : ℕ} (π_post : Measure (EuclideanSpace ℝ (Fin d))) :
    posteriorExpectedLoss π_post = fun η ↦ ∫ θ, squaredLoss θ η ∂π_post := rfl
/-- Pointwise evaluation of `posteriorExpectedLoss`. -/
@[simp, grind =]
theorem posteriorExpectedLoss_apply {d : ℕ}
    (π_post : Measure (EuclideanSpace ℝ (Fin d))) (η : EuclideanSpace ℝ (Fin d)) :
    posteriorExpectedLoss π_post η = ∫ θ, ‖θ - η‖ ^ 2 ∂π_post := rfl
/-- Posterior expected loss is nonnegative. -/
theorem posteriorExpectedLoss_nonneg {d : ℕ}
    (π_post : Measure (EuclideanSpace ℝ (Fin d))) (η : EuclideanSpace ℝ (Fin d)) :
    0 ≤ posteriorExpectedLoss π_post η :=
  integral_nonneg fun θ ↦ squaredLoss_nonneg θ η

/-- Posterior mean $\int \boldsymbol{\theta} \, d\pi_{\mathrm{post}}(\boldsymbol{\theta})$, the
closed-form Bayes estimate under squared Euclidean loss. -/
def posteriorMean {d : ℕ}
    (π_post : Measure (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) := ∫ θ, θ ∂π_post
/-- Unfolding of `posteriorMean`. -/
theorem posteriorMean_def {d : ℕ} (π_post : Measure (EuclideanSpace ℝ (Fin d))) :
    posteriorMean π_post = ∫ θ, θ ∂π_post := rfl

/-- **Bias-variance quadratic decomposition of the posterior expected squared Euclidean loss.**
For any square-integrable posterior probability distribution `π_post` on
`EuclideanSpace ℝ (Fin d)` and any candidate estimate `η`,
$\mathbb{E}_{\pi_{\mathrm{post}}}[\lVert \boldsymbol{\theta} - \boldsymbol{\eta} \rVert_2^2] =
\mathbb{E}_{\pi_{\mathrm{post}}}[\lVert \boldsymbol{\theta} - \boldsymbol{\mu} \rVert_2^2] +
\lVert \boldsymbol{\mu} - \boldsymbol{\eta} \rVert_2^2$, where
$\boldsymbol{\mu} = \mathbb{E}_{\pi_{\mathrm{post}}}[\boldsymbol{\theta}]$. -/
theorem posteriorExpectedLoss_eq_add_squaredLoss_posteriorMean {d : ℕ}
    (π_post : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π_post]
    (hLp : MemLp id 2 π_post) (η : EuclideanSpace ℝ (Fin d)) :
    posteriorExpectedLoss π_post η =
      posteriorExpectedLoss π_post (posteriorMean π_post) +
        squaredLoss (posteriorMean π_post) η := by
  let μ := posteriorMean π_post
  have hInt_id : Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ) π_post :=
    hLp.integrable one_le_two
  have hLp_sub : MemLp (fun θ ↦ θ - μ) 2 π_post := hLp.sub (memLp_const μ)
  have hInt_sub : Integrable (fun θ ↦ θ - μ) π_post := hInt_id.sub (integrable_const μ)
  have hInt_sq : Integrable (fun θ ↦ ‖θ - μ‖ ^ 2) π_post := by
    simpa using hLp_sub.integrable_norm_pow two_ne_zero
  have h_clm_eq : (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪θ - μ, μ - η⟫) =
      fun θ ↦ (innerSL ℝ (μ - η)) (θ - μ) := by
    ext θ; rw [innerSL_apply_apply, real_inner_comm]
  have hInt_inner : Integrable (fun θ ↦ 2 * ⟪θ - μ, μ - η⟫) π_post := by
    have h1 : Integrable (fun θ ↦ (innerSL ℝ (μ - η)) (θ - μ)) π_post :=
      (innerSL ℝ (μ - η)).integrable_comp hInt_sub
    rw [← h_clm_eq] at h1
    exact h1.const_mul 2
  have h_decomp : (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ - η‖ ^ 2) =
      fun θ ↦ (‖θ - μ‖ ^ 2 + 2 * ⟪θ - μ, μ - η⟫) + ‖μ - η‖ ^ 2 := by
    ext θ
    have hsplit : θ - η = (θ - μ) + (μ - η) := by abel
    rw [hsplit, norm_add_sq_real]
  have h_cross : ∫ θ, 2 * ⟪θ - μ, μ - η⟫ ∂π_post = 0 := by
    rw [integral_const_mul, h_clm_eq, ContinuousLinearMap.integral_comp_comm _ hInt_sub,
      integral_sub hInt_id (integrable_const μ), integral_const, probReal_univ, one_smul]
    change 2 * (innerSL ℝ (μ - η)) (μ - μ) = 0
    simp
  have hInt_sum : Integrable (fun θ ↦ ‖θ - μ‖ ^ 2 + 2 * ⟪θ - μ, μ - η⟫) π_post :=
    hInt_sq.add hInt_inner
  rw [posteriorExpectedLoss_apply, posteriorExpectedLoss_apply, squaredLoss_apply]
  change ∫ θ, ‖θ - η‖ ^ 2 ∂π_post = (∫ θ, ‖θ - μ‖ ^ 2 ∂π_post) + ‖μ - η‖ ^ 2
  rw [h_decomp, integral_add hInt_sum (integrable_const (‖μ - η‖ ^ 2)),
    integral_add hInt_sq hInt_inner, h_cross, add_zero, integral_const, probReal_univ, one_smul]

/-- **Bayes optimality of the posterior mean.** Under squared Euclidean loss, the posterior mean
`posteriorMean π_post` is a global minimizer of `posteriorExpectedLoss π_post`. -/
theorem isMinOn_posteriorExpectedLoss_posteriorMean {d : ℕ}
    (π_post : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π_post]
    (hLp : MemLp id 2 π_post) :
    IsMinOn (posteriorExpectedLoss π_post) Set.univ (posteriorMean π_post) := by
  intro η _
  change posteriorExpectedLoss π_post (posteriorMean π_post) ≤ posteriorExpectedLoss π_post η
  rw [posteriorExpectedLoss_eq_add_squaredLoss_posteriorMean π_post hLp η]
  exact le_add_of_nonneg_right (squaredLoss_nonneg (posteriorMean π_post) η)

/-- **Uniqueness of the Bayes estimator under squared Euclidean loss.** A vector `η` minimizes
`posteriorExpectedLoss π_post` on `Set.univ` if and only if `η = posteriorMean π_post`. -/
theorem isMinOn_posteriorExpectedLoss_iff_eq_posteriorMean {d : ℕ}
    (π_post : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π_post]
    (hLp : MemLp id 2 π_post) (η : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (posteriorExpectedLoss π_post) Set.univ η ↔ η = posteriorMean π_post := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ isMinOn_posteriorExpectedLoss_posteriorMean π_post hLp⟩
  have hle : posteriorExpectedLoss π_post η ≤
      posteriorExpectedLoss π_post (posteriorMean π_post) :=
    hmin (Set.mem_univ (posteriorMean π_post))
  rw [posteriorExpectedLoss_eq_add_squaredLoss_posteriorMean π_post hLp η] at hle
  have hzero : squaredLoss (posteriorMean π_post) η = 0 :=
    le_antisymm (by linarith) (squaredLoss_nonneg (posteriorMean π_post) η)
  exact ((squaredLoss_eq_zero_iff (posteriorMean π_post) η).mp hzero).symm

/-! ### Section 2.2: Two-Stage Composite Estimator and Asymptotic Property Definitions -/

/-- Two-stage composite estimator $\hat{\boldsymbol{\theta}}_{\mathrm{TS}}(\boldsymbol{y}) =
(g \circ h_N)(\boldsymbol{y})$ combining a first-stage data compression map `h_N : Y → Z` and a
second-stage regression model `g : Z → Θ`. -/
def tsCompositeEstimator {Y Z Θ : Type*} (h_N : Y → Z) (g : Z → Θ) (y : Y) : Θ := g (h_N y)
/-- Function-level unfolding of `tsCompositeEstimator`. -/
theorem tsCompositeEstimator_def {Y Z Θ : Type*} (h_N : Y → Z) (g : Z → Θ) :
    tsCompositeEstimator h_N g = fun y ↦ g (h_N y) := rfl
/-- Pointwise evaluation of `tsCompositeEstimator`. -/
@[simp, grind =]
theorem tsCompositeEstimator_apply {Y Z Θ : Type*} (h_N : Y → Z) (g : Z → Θ) (y : Y) :
    tsCompositeEstimator h_N g y = g (h_N y) := rfl
/-- `tsCompositeEstimator` is function composition `g ∘ h_N`. -/
theorem tsCompositeEstimator_eq_comp {Y Z Θ : Type*} (h_N : Y → Z) (g : Z → Θ) :
    tsCompositeEstimator h_N g = g ∘ h_N := rfl

/-- Empirical training risk
$\frac{1}{m} \sum_{i=1}^m L(\tilde{\boldsymbol{\theta}}_i, g(h_N(\boldsymbol{y}_N^{(i)})))$
of a second-stage candidate `g` on `m` synthetic training pairs `(y_tr i, θ_tr i)`. -/
def tsEmpiricalTrainingRisk {Y Z : Type*} {d m : ℕ}
    (h_N : Y → Z) (y_tr : Fin m → Y) (θ_tr : Fin m → EuclideanSpace ℝ (Fin d))
    (g : Z → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, squaredLoss (θ_tr i) (g (h_N (y_tr i)))
/-- Function-level unfolding of `tsEmpiricalTrainingRisk`. -/
theorem tsEmpiricalTrainingRisk_def {Y Z : Type*} {d m : ℕ}
    (h_N : Y → Z) (y_tr : Fin m → Y) (θ_tr : Fin m → EuclideanSpace ℝ (Fin d))
    (g : Z → EuclideanSpace ℝ (Fin d)) :
    tsEmpiricalTrainingRisk h_N y_tr θ_tr g =
      (m : ℝ)⁻¹ * ∑ i : Fin m, squaredLoss (θ_tr i) (g (h_N (y_tr i))) := rfl
/-- Pointwise evaluation of `tsEmpiricalTrainingRisk`. -/
@[simp, grind =]
theorem tsEmpiricalTrainingRisk_apply {Y Z : Type*} {d m : ℕ}
    (h_N : Y → Z) (y_tr : Fin m → Y) (θ_tr : Fin m → EuclideanSpace ℝ (Fin d))
    (g : Z → EuclideanSpace ℝ (Fin d)) :
    tsEmpiricalTrainingRisk h_N y_tr θ_tr g =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖θ_tr i - g (h_N (y_tr i))‖ ^ 2 := rfl
/-- Empirical training risk is always nonnegative. -/
theorem tsEmpiricalTrainingRisk_nonneg {Y Z : Type*} {d m : ℕ}
    (h_N : Y → Z) (y_tr : Fin m → Y) (θ_tr : Fin m → EuclideanSpace ℝ (Fin d))
    (g : Z → EuclideanSpace ℝ (Fin d)) : 0 ≤ tsEmpiricalTrainingRisk h_N y_tr θ_tr g :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun i _ ↦ squaredLoss_nonneg (θ_tr i) (g (h_N (y_tr i))))

/-- **Strong consistency of a limiting Two-Stage estimator family.**
A limiting Two-Stage estimator family `θ_bar_TS : (N : ℕ) → (Fin N → ℝ) → Θ` is strongly
consistent at parameter `θ₀ : Θ` for the observation sequence `Y₀ : ℕ → Ω → ℝ` under `P` if
$\bar{\boldsymbol{\theta}}_{\mathrm{TS}}(\boldsymbol{y}_N^{(0)}) \xrightarrow{\mathrm{a.s.}}
\boldsymbol{\theta}_0$ as $N \to \infty$. -/
def IsTSConsistent {Ω Θ : Type*} [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (θ_bar_TS : (N : ℕ) → (Fin N → ℝ) → Θ) (Y₀ : ℕ → Ω → ℝ) (θ₀ : Θ) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun N ↦ θ_bar_TS N (fun j : Fin N ↦ Y₀ j ω)) atTop (𝓝 θ₀)
/-- Unfolding of `IsTSConsistent`. -/
theorem isTSConsistent_def {Ω Θ : Type*} [MeasurableSpace Ω] [TopologicalSpace Θ]
    (P : Measure Ω) (θ_bar_TS : (N : ℕ) → (Fin N → ℝ) → Θ) (Y₀ : ℕ → Ω → ℝ) (θ₀ : Θ) :
    IsTSConsistent P θ_bar_TS Y₀ θ₀ ↔
      ∀ᵐ ω ∂P, Tendsto (fun N ↦ θ_bar_TS N (fun j : Fin N ↦ Y₀ j ω)) atTop (𝓝 θ₀) := Iff.rfl

/-- **Scalar asymptotic normality of a limiting Two-Stage estimator family.**
A scalar limiting Two-Stage estimator `θ_bar_TS : (N : ℕ) → (Fin N → ℝ) → ℝ` is asymptotically
normal at parameter `θ₀ : ℝ` with asymptotic variance `σ_sq : ℝ≥0` under `P` if `0 < σ_sq` and
$\sqrt{N}(\bar{\theta}_{\mathrm{TS}}(\boldsymbol{y}_N^{(0)}) - \theta_0) \xrightarrow{d}
\mathcal{N}(0, \sigma^2)$ as $N \to \infty$. -/
def IsTSAsymptoticallyNormal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ_bar_TS : (N : ℕ) → (Fin N → ℝ) → ℝ)
    (Y₀ : ℕ → Ω → ℝ) (θ₀ : ℝ) (σ_sq : ℝ≥0) : Prop :=
  0 < σ_sq ∧
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) * (θ_bar_TS N (fun j : Fin N ↦ Y₀ j ω) - θ₀))
      atTop id (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 σ_sq)
/-- Unfolding of `IsTSAsymptoticallyNormal`. -/
theorem isTSAsymptoticallyNormal_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ_bar_TS : (N : ℕ) → (Fin N → ℝ) → ℝ)
    (Y₀ : ℕ → Ω → ℝ) (θ₀ : ℝ) (σ_sq : ℝ≥0) :
    IsTSAsymptoticallyNormal P θ_bar_TS Y₀ θ₀ σ_sq ↔
      0 < σ_sq ∧
        MeasureTheory.TendstoInDistribution
          (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) * (θ_bar_TS N (fun j : Fin N ↦ Y₀ j ω) - θ₀))
          atTop id (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 σ_sq) := Iff.rfl

/-- **Multivariate asymptotic normality of a limiting Two-Stage estimator family.**
A multivariate limiting Two-Stage estimator
`θ_bar_TS : (N : ℕ) → (Fin N → ℝ) → EuclideanSpace ℝ (Fin d)` is asymptotically normal at
`θ₀ : EuclideanSpace ℝ (Fin d)` with asymptotic covariance matrix `S : Matrix (Fin d) (Fin d) ℝ`
under `P` if `S` is positive definite and
$\sqrt{N}(\bar{\boldsymbol{\theta}}_{\mathrm{TS}}(\boldsymbol{y}_N^{(0)}) - \boldsymbol{\theta}_0)
\xrightarrow{d} \mathcal{N}(\boldsymbol{0}, \boldsymbol{S})$ as $N \to \infty$. -/
def IsTSMultivariateAsymptoticallyNormal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θ_bar_TS : (N : ℕ) → (Fin N → ℝ) → EuclideanSpace ℝ (Fin d))
    (Y₀ : ℕ → Ω → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  S.PosDef ∧
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) • (θ_bar_TS N (fun j : Fin N ↦ Y₀ j ω) - θ₀))
      atTop id (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 S)
/-- Unfolding of `IsTSMultivariateAsymptoticallyNormal`. -/
theorem isTSMultivariateAsymptoticallyNormal_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θ_bar_TS : (N : ℕ) → (Fin N → ℝ) → EuclideanSpace ℝ (Fin d))
    (Y₀ : ℕ → Ω → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsTSMultivariateAsymptoticallyNormal P θ_bar_TS Y₀ θ₀ S ↔
      S.PosDef ∧
        MeasureTheory.TendstoInDistribution
          (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) • (θ_bar_TS N (fun j : Fin N ↦ Y₀ j ω) - θ₀))
          atTop id (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 S) := Iff.rfl

/-! ### Section 3.0 & 3.1: First Stage (Sample Quantiles), Population Quantiles, and Second Stage -/

/-- The `k`-th interior quantile level $\gamma_k = \frac{k + 1}{n + 1}$ for `0`-indexed
`k : Fin n` (corresponding to $\frac{k}{n + 1}$ for $1$-indexed $k \in \{1, \ldots, n\}$). -/
def quantileLevel (n : ℕ) (k : Fin n) : ℝ := ((k.1 : ℝ) + 1) / ((n : ℝ) + 1)
/-- Function-level unfolding of `quantileLevel`. -/
theorem quantileLevel_def (n : ℕ) :
    quantileLevel n = fun k : Fin n ↦ ((k.1 : ℝ) + 1) / ((n : ℝ) + 1) := rfl
/-- Pointwise evaluation of `quantileLevel`. -/
@[simp, grind =]
theorem quantileLevel_apply (n : ℕ) (k : Fin n) :
    quantileLevel n k = ((k.1 : ℝ) + 1) / ((n : ℝ) + 1) := rfl
/-- Every quantile level $\gamma_k = \frac{k + 1}{n + 1}$ is strictly positive. -/
theorem quantileLevel_pos (n : ℕ) (k : Fin n) : 0 < quantileLevel n k := by
  rw [quantileLevel_apply]; positivity
/-- Every quantile level $\gamma_k = \frac{k + 1}{n + 1}$ is strictly less than `1`. -/
theorem quantileLevel_lt_one (n : ℕ) (k : Fin n) : quantileLevel n k < 1 := by
  rw [quantileLevel_apply, div_lt_one (by positivity)]
  have hk : (k.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.2
  linarith
/-- Every quantile level $\gamma_k$ belongs to the open unit interval `(0, 1)`. -/
theorem quantileLevel_mem_Ioo (n : ℕ) (k : Fin n) : quantileLevel n k ∈ Set.Ioo 0 1 :=
  ⟨quantileLevel_pos n k, quantileLevel_lt_one n k⟩

/-- The quantile levels `k ↦ quantileLevel n k` are strictly increasing in `k : Fin n`. -/
theorem strictMono_quantileLevel (n : ℕ) : StrictMono (quantileLevel n) := by
  intro k₁ k₂ hk
  rw [quantileLevel_apply, quantileLevel_apply]
  have hk' : (k₁.1 : ℝ) + 1 < (k₂.1 : ℝ) + 1 := by
    have hlt : (k₁.1 : ℝ) < (k₂.1 : ℝ) := Nat.cast_lt.mpr hk
    linarith
  exact div_lt_div_of_pos_right hk' (by positivity)

/-- Vector of quantile levels $\boldsymbol{\gamma}_n = (\gamma_1, \ldots, \gamma_n)^{\top} \in
\mathbb{R}^n$. -/
def quantileLevelVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (quantileLevel n)
/-- Unfolding of `quantileLevelVec`. -/
theorem quantileLevelVec_def (n : ℕ) : quantileLevelVec n = WithLp.toLp 2 (quantileLevel n) := rfl
/-- Coordinate evaluation of `quantileLevelVec`. -/
@[simp, grind =]
theorem quantileLevelVec_apply (n : ℕ) (k : Fin n) : quantileLevelVec n k = quantileLevel n k := rfl

/-- `1`-indexed sample order statistic $y_{(l)}$ of a sample tuple `y : Fin N → ℝ`. For
$1 \le l \le N$, it equals the `0`-indexed `(l - 1)`-th order statistic
`TauCeti.orderStatistic ⟨l - 1, _⟩ y`; outside `1 ≤ l ≤ N` it defaults to `0`. -/
def sampleOrderStat {N : ℕ} (y : Fin N → ℝ) (l : ℕ) : ℝ :=
  if h : 0 < l ∧ l ≤ N then TauCeti.orderStatistic ⟨l - 1, by omega⟩ y else 0
/-- Function-level unfolding of `sampleOrderStat`. -/
theorem sampleOrderStat_def {N : ℕ} (y : Fin N → ℝ) (l : ℕ) :
    sampleOrderStat y l =
      if h : 0 < l ∧ l ≤ N then TauCeti.orderStatistic ⟨l - 1, by omega⟩ y else 0 := rfl

/-- For any valid `1`-based rank `0 < l ∧ l ≤ N`, `sampleOrderStat y l` unfolds to
`TauCeti.orderStatistic ⟨l - 1, _⟩ y`. -/
theorem sampleOrderStat_of_mem {N : ℕ} (y : Fin N → ℝ) {l : ℕ} (hl : 0 < l ∧ l ≤ N) :
    sampleOrderStat y l = TauCeti.orderStatistic ⟨l - 1, by omega⟩ y := by
  simp only [sampleOrderStat_def, hl, and_self, ↓reduceDIte]

/-- Outside the valid `1`-based rank range `0 < l ∧ l ≤ N`, `sampleOrderStat y l = 0`. -/
theorem sampleOrderStat_of_not_mem {N : ℕ} (y : Fin N → ℝ) {l : ℕ} (hl : ¬(0 < l ∧ l ≤ N)) :
    sampleOrderStat y l = 0 := by simp only [sampleOrderStat_def, hl, ↓reduceDIte]

/-- `1`-indexed sample order statistics are nondecreasing in the rank index `l` across
`1 ≤ l₁ ≤ l₂ ≤ N`. -/
theorem sampleOrderStat_mono_rank {N : ℕ} (y : Fin N → ℝ) {l₁ l₂ : ℕ}
    (hl₁ : 0 < l₁) (hl₂ : l₂ ≤ N) (h12 : l₁ ≤ l₂) :
    sampleOrderStat y l₁ ≤ sampleOrderStat y l₂ := by
  rw [sampleOrderStat_of_mem y ⟨hl₁, h12.trans hl₂⟩,
    sampleOrderStat_of_mem y ⟨lt_of_lt_of_le hl₁ h12, hl₂⟩,
    TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort y (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right h12 1))

/-- `1`-indexed sample order statistics are monotone with respect to pointwise dominance of sample
tuples. -/
theorem sampleOrderStat_mono_tuple {N : ℕ} {y₁ y₂ : Fin N → ℝ}
    (hy : ∀ j, y₁ j ≤ y₂ j) (l : ℕ) : sampleOrderStat y₁ l ≤ sampleOrderStat y₂ l := by
  by_cases hl : 0 < l ∧ l ≤ N
  · rw [sampleOrderStat_of_mem y₁ hl, sampleOrderStat_of_mem y₂ hl]
    let k : Fin N := ⟨l - 1, by omega⟩
    rw [TauCeti.orderStatistic_le_iff]
    have hself : (k : ℕ) < #{i : Fin N | y₂ i ≤ TauCeti.orderStatistic k y₂} :=
      (TauCeti.orderStatistic_le_iff k y₂ (TauCeti.orderStatistic k y₂)).mp le_rfl
    refine lt_of_lt_of_le hself (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (hy i).trans hi
  · rw [sampleOrderStat_of_not_mem y₁ hl, sampleOrderStat_of_not_mem y₂ hl]

/-- Each `1`-indexed sample order statistic is a Borel measurable function of the sample tuple. -/
@[fun_prop]
theorem measurable_sampleOrderStat {N : ℕ} (l : ℕ) :
    Measurable (fun y : Fin N → ℝ ↦ sampleOrderStat y l) := by
  by_cases hl : 0 < l ∧ l ≤ N
  · have h_eq : (fun y : Fin N → ℝ ↦ sampleOrderStat y l) =
        TauCeti.orderStatistic ⟨l - 1, by omega⟩ := by ext y; exact sampleOrderStat_of_mem y hl
    rw [h_eq]; exact TauCeti.measurable_orderStatistic _
  · have h_eq : (fun y : Fin N → ℝ ↦ sampleOrderStat y l) = fun _ ↦ 0 := by
      ext y; exact sampleOrderStat_of_not_mem y hl
    rw [h_eq]; exact measurable_const

/-- Empirical $\gamma$-quantile $y_{(\lfloor \gamma N \rfloor)}$ of a sample tuple
`y : Fin N → ℝ`. -/
def sampleQuantile {N : ℕ} (y : Fin N → ℝ) (γ : ℝ) : ℝ := sampleOrderStat y ⌊γ * (N : ℝ)⌋₊
/-- Function-level unfolding of `sampleQuantile`. -/
theorem sampleQuantile_def {N : ℕ} (y : Fin N → ℝ) (γ : ℝ) :
    sampleQuantile y γ = sampleOrderStat y ⌊γ * (N : ℝ)⌋₊ := rfl
/-- Pointwise evaluation of `sampleQuantile`. -/
@[simp, grind =]
theorem sampleQuantile_apply {N : ℕ} (y : Fin N → ℝ) (γ : ℝ) :
    sampleQuantile y γ = sampleOrderStat y ⌊γ * (N : ℝ)⌋₊ := rfl

/-- The empirical $\gamma$-quantile is a Borel measurable function of the sample tuple. -/
@[fun_prop]
theorem measurable_sampleQuantile {N : ℕ} (γ : ℝ) :
    Measurable (fun y : Fin N → ℝ ↦ sampleQuantile y γ) :=
  measurable_sampleOrderStat ⌊γ * (N : ℝ)⌋₊

/-- For any $\gamma \in [0, 1]$, the empirical rank index satisfies $\lfloor \gamma N \rfloor_+ \le
N$. -/
theorem floor_mul_natCast_le {γ : ℝ} (hγ : γ ≤ 1) (N : ℕ) : ⌊γ * (N : ℝ)⌋₊ ≤ N := by
  refine Nat.floor_le_of_le ?_
  have hle : γ * (N : ℝ) ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg N)
  linarith

/-- For any interior quantile level $\gamma \in (0, 1)$, eventually for all sufficiently large
sample sizes $N$, the empirical rank index satisfies $0 < \lfloor \gamma N \rfloor_+ \le N$. -/
theorem eventually_floor_mem_of_mem_Ioo {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    ∀ᶠ N : ℕ in atTop, 0 < ⌊γ * (N : ℝ)⌋₊ ∧ ⌊γ * (N : ℝ)⌋₊ ≤ N := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / γ)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  refine ⟨Nat.floor_pos.mpr ?_, floor_mul_natCast_le hγ.2.le N⟩
  have h1 : 1 / γ < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
  have h2 : 1 < γ * (N : ℝ) := (div_lt_iff₀' hγ.1).mp h1
  linarith

/-- For any $\gamma \ge 0$, the relative rank $\lfloor \gamma N \rfloor_+ / N$ converges to
$\gamma$ as $N \to \infty$. -/
theorem tendsto_floor_div_natCast {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (fun N : ℕ ↦ (⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ)) atTop (𝓝 γ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (1 / ε))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN_gt : max 1 (1 / ε) < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
  have hN_pos : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (1 / ε)).trans hN_gt.le)
  have h_le : (⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) ≤ γ :=
    (div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg hγ hN_pos.le))
  have h_lt : γ - 1 / (N : ℝ) < (⌊γ * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) := by
    rw [lt_div_iff₀ hN_pos, sub_mul, div_mul_cancel₀ 1 hN_pos.ne']
    linarith [Nat.lt_floor_add_one (γ * (N : ℝ))]
  have h_inv_lt : 1 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have h_mul : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp ((le_max_right 1 (1 / ε)).trans_lt hN_gt)
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- First-stage quantile data compression map
$\boldsymbol{h}_N(\boldsymbol{y}) = (y_{(\lfloor \gamma_1 N \rfloor)}, \ldots,
y_{(\lfloor \gamma_n N \rfloor)})^{\top} \in \mathbb{R}^n$. -/
def firstStageCompression (n : ℕ) {N : ℕ} (y : Fin N → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ sampleQuantile y (quantileLevel n k))
/-- Function-level unfolding of `firstStageCompression`. -/
theorem firstStageCompression_def (n : ℕ) {N : ℕ} (y : Fin N → ℝ) :
    firstStageCompression n y =
      WithLp.toLp 2 (fun k : Fin n ↦ sampleQuantile y (quantileLevel n k)) := rfl
/-- Coordinate evaluation of `firstStageCompression`. -/
@[simp, grind =]
theorem firstStageCompression_apply (n : ℕ) {N : ℕ} (y : Fin N → ℝ) (k : Fin n) :
    firstStageCompression n y k = sampleQuantile y (quantileLevel n k) := rfl

/-- The first-stage quantile compression map `firstStageCompression n` is Borel measurable. -/
@[fun_prop]
theorem measurable_firstStageCompression (n : ℕ) {N : ℕ} :
    Measurable (firstStageCompression n : (Fin N → ℝ) → EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun k ↦ measurable_sampleQuantile (quantileLevel n k))

/-- Population $\gamma$-quantile $q_\mu(\gamma) = \inf\{x \in \mathbb{R} : F_\mu(x) \ge \gamma\}$
of a Borel measure `μ` on `ℝ`. -/
def populationQuantile (μ : Measure ℝ) (γ : ℝ) : ℝ := μ.quantile γ
/-- Unfolding of `populationQuantile` in terms of `MeasureTheory.Measure.quantile`. -/
theorem populationQuantile_def (μ : Measure ℝ) (γ : ℝ) :
    populationQuantile μ γ = μ.quantile γ := rfl

/-- Expression of `populationQuantile` as the infimum $\inf\{x \in \mathbb{R} : \gamma \le
F_\mu(x)\}$. -/
theorem populationQuantile_eq_sInf (μ : Measure ℝ) (γ : ℝ) :
    populationQuantile μ γ = sInf {x : ℝ | γ ≤ cdf μ x} := μ.quantile_def γ

/-- Compatibility between `populationQuantile` and `ProbabilityTheory.genInvCdf (cdf μ)`. -/
theorem populationQuantile_eq_genInvCdf (μ : Measure ℝ) (γ : ℝ) :
    populationQuantile μ γ = genInvCdf (cdf μ) γ := (genInvCdf_cdf μ γ).symm

/-- Galois characterization of `populationQuantile` for interior quantile levels $\gamma \in
(0, 1)$. -/
theorem populationQuantile_le_iff (μ : Measure ℝ) {γ x : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    populationQuantile μ γ ≤ x ↔ γ ≤ cdf μ x := μ.quantile_le_iff h0 h1

/-- Strict lower-bound characterization of `populationQuantile` for $\gamma \in (0, 1)$. -/
theorem lt_populationQuantile_iff (μ : Measure ℝ) {γ x : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    x < populationQuantile μ γ ↔ cdf μ x < γ := μ.lt_quantile_iff h0 h1

/-- For any law with continuous CDF, `cdf μ (populationQuantile μ γ) = γ` on `(0, 1)`. -/
@[simp]
theorem cdf_populationQuantile (μ : Measure ℝ) (hμ : Continuous (cdf μ))
    {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    cdf μ (populationQuantile μ γ) = γ := μ.cdf_quantile hμ h0 h1

/-- Target population quantile vector
$\boldsymbol{h}^{(\boldsymbol{\theta})}(\boldsymbol{\gamma}_n) =
(q^{(\boldsymbol{\theta})}(\gamma_1), \ldots, q^{(\boldsymbol{\theta})}(\gamma_n))^{\top} \in
\mathbb{R}^n$. -/
def targetQuantileVec (n : ℕ) (μ : Measure ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ populationQuantile μ (quantileLevel n k))
/-- Unfolding of `targetQuantileVec`. -/
theorem targetQuantileVec_def (n : ℕ) (μ : Measure ℝ) :
    targetQuantileVec n μ =
      WithLp.toLp 2 (fun k : Fin n ↦ populationQuantile μ (quantileLevel n k)) := rfl
/-- Coordinate evaluation of `targetQuantileVec`. -/
@[simp, grind =]
theorem targetQuantileVec_apply (n : ℕ) (μ : Measure ℝ) (k : Fin n) :
    targetQuantileVec n μ k = populationQuantile μ (quantileLevel n k) := rfl

/-- Scalar linear-in-features second-stage regression model
$g(\boldsymbol{z}) = \boldsymbol{\beta}^{\top} \boldsymbol{J}(\boldsymbol{z}) =
\langle \boldsymbol{\beta}, \boldsymbol{J}(\boldsymbol{z}) \rangle_{\mathbb{R}}$. -/
def secondStageModel {n p : ℕ} (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪β, J z⟫
/-- Function-level unfolding of `secondStageModel`. -/
theorem secondStageModel_def {n p : ℕ} (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) : secondStageModel J β = fun z ↦ ⟪β, J z⟫ := rfl
/-- Pointwise evaluation of `secondStageModel`. -/
@[simp, grind =]
theorem secondStageModel_apply {n p : ℕ} (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin n)) :
    secondStageModel J β z = ⟪β, J z⟫ := rfl

/-- Multivariate linear-in-features second-stage regression model
$\boldsymbol{g}(\boldsymbol{z}) = \boldsymbol{B}^{\top} \boldsymbol{J}(\boldsymbol{z}) \in
\mathbb{R}^d$ for a coefficient matrix $\boldsymbol{B} \in \mathbb{R}^{p \times d}$. -/
def multivariateSecondStageModel {n p d : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (B : Matrix (Fin p) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Bᵀ *ᵥ (J z).ofLp)
/-- Function-level unfolding of `multivariateSecondStageModel`. -/
theorem multivariateSecondStageModel_def {n p d : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (B : Matrix (Fin p) (Fin d) ℝ) :
    multivariateSecondStageModel J B = fun z ↦ WithLp.toLp 2 (Bᵀ *ᵥ (J z).ofLp) := rfl
/-- Coordinate evaluation of `multivariateSecondStageModel` as an inner product with the `l`-th
column of `B`. -/
@[simp, grind =]
theorem multivariateSecondStageModel_apply {n p d : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (B : Matrix (Fin p) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin n)) (l : Fin d) :
    multivariateSecondStageModel J B z l = ∑ r : Fin p, B r l * J z r := by
  simp [multivariateSecondStageModel, mulVec, dotProduct]

/-- Composed scalar Two-Stage estimator
$\hat{\theta}_{\mathrm{TS}}(\boldsymbol{y}) = \boldsymbol{\beta}^{\top}
\boldsymbol{J}(\boldsymbol{h}_N(\boldsymbol{y}))$. -/
def twoStageEstimator {n p N : ℕ} (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (y : Fin N → ℝ) : ℝ :=
  secondStageModel J β (firstStageCompression n y)
/-- Function-level unfolding of `twoStageEstimator`. -/
theorem twoStageEstimator_def {n p N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) :
    twoStageEstimator (N := N) J β =
      fun y ↦ secondStageModel J β (firstStageCompression n y) := rfl
/-- Pointwise evaluation of `twoStageEstimator`. -/
@[simp, grind =]
theorem twoStageEstimator_apply {n p N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (y : Fin N → ℝ) :
    twoStageEstimator J β y = ⟪β, J (firstStageCompression n y)⟫ := rfl
/-- `twoStageEstimator` is an instance of `tsCompositeEstimator`. -/
theorem twoStageEstimator_eq_tsCompositeEstimator {n p N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) :
    twoStageEstimator (N := N) J β =
      tsCompositeEstimator (firstStageCompression n) (secondStageModel J β) := rfl

/-- Composed multivariate Two-Stage estimator
$\hat{\boldsymbol{\theta}}_{\mathrm{TS}}(\boldsymbol{y}) =
\boldsymbol{B}^{\top} \boldsymbol{J}(\boldsymbol{h}_N(\boldsymbol{y}))$. -/
def multivariateTwoStageEstimator {n p d N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (B : Matrix (Fin p) (Fin d) ℝ) (y : Fin N → ℝ) : EuclideanSpace ℝ (Fin d) :=
  multivariateSecondStageModel J B (firstStageCompression n y)
/-- Function-level unfolding of `multivariateTwoStageEstimator`. -/
theorem multivariateTwoStageEstimator_def {n p d N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (B : Matrix (Fin p) (Fin d) ℝ) :
    multivariateTwoStageEstimator (N := N) J B =
      fun y ↦ multivariateSecondStageModel J B (firstStageCompression n y) := rfl
/-- Coordinate evaluation of `multivariateTwoStageEstimator`. -/
@[simp, grind =]
theorem multivariateTwoStageEstimator_apply {n p d N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (B : Matrix (Fin p) (Fin d) ℝ) (y : Fin N → ℝ) (l : Fin d) :
    multivariateTwoStageEstimator J B y l =
      ∑ r : Fin p, B r l * J (firstStageCompression n y) r :=
  multivariateSecondStageModel_apply J B (firstStageCompression n y) l
/-- `multivariateTwoStageEstimator` is an instance of `tsCompositeEstimator`. -/
theorem multivariateTwoStageEstimator_eq_tsCompositeEstimator {n p d N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (B : Matrix (Fin p) (Fin d) ℝ) :
    multivariateTwoStageEstimator (N := N) J B =
      tsCompositeEstimator (firstStageCompression n) (multivariateSecondStageModel J B) := rfl

/-- **Scalar linear identifiability of a parametric model family via target quantiles.**
A parameter vector `β_star : EuclideanSpace ℝ (Fin p)` linearly identifies `θ ∈ Θ` through the
feature map `J` applied to the target quantile vector of `P_model θ` if
$\langle \boldsymbol{\beta}^*, \boldsymbol{J}(\boldsymbol{h}^{(\theta)}(\boldsymbol{\gamma}_n))
\rangle_{\mathbb{R}} = \theta$ for all $\theta \in \Theta$. -/
def IsLinearlyIdentifiable {n p : ℕ} (Θ : Set ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (β_star : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ θ ∈ Θ, ⟪β_star, J (targetQuantileVec n (P_model θ))⟫ = θ
/-- Unfolding of `IsLinearlyIdentifiable`. -/
theorem isLinearlyIdentifiable_def {n p : ℕ} (Θ : Set ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (β_star : EuclideanSpace ℝ (Fin p)) :
    IsLinearlyIdentifiable Θ P_model J β_star ↔
      ∀ θ ∈ Θ, ⟪β_star, J (targetQuantileVec n (P_model θ))⟫ = θ := Iff.rfl

/-- **Multivariate linear identifiability of a parametric model family via target quantiles.**
A coefficient matrix `B_star : Matrix (Fin p) (Fin d) ℝ` linearly identifies `θ ∈ Θ` through the
multivariate second-stage feature model applied to the target quantile vector of `P_model θ` if
$\boldsymbol{B}^{*\top}
\boldsymbol{J}(\boldsymbol{h}^{(\boldsymbol{\theta})}(\boldsymbol{\gamma}_n)) =
\boldsymbol{\theta}$ for all $\boldsymbol{\theta} \in \Theta$. -/
def IsMultivariateLinearlyIdentifiable {n p d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (B_star : Matrix (Fin p) (Fin d) ℝ) : Prop :=
  ∀ θ ∈ Θ, multivariateSecondStageModel J B_star (targetQuantileVec n (P_model θ)) = θ
/-- Unfolding of `IsMultivariateLinearlyIdentifiable`. -/
theorem isMultivariateLinearlyIdentifiable_def {n p d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (B_star : Matrix (Fin p) (Fin d) ℝ) :
    IsMultivariateLinearlyIdentifiable Θ P_model J B_star ↔
      ∀ θ ∈ Θ, multivariateSecondStageModel J B_star (targetQuantileVec n (P_model θ)) = θ :=
  Iff.rfl

/-- **Invertibility of the population feature Gram matrix.**
The population feature second-moment matrix
$\mathbb{E}_{\boldsymbol{\theta} \sim \pi}[\boldsymbol{J}(\boldsymbol{h}^{(\boldsymbol{\theta})}
(\boldsymbol{\gamma}_n)) \boldsymbol{J}(\boldsymbol{h}^{(\boldsymbol{\theta})}
(\boldsymbol{\gamma}_n))^{\top}]$ is nonsingular (`IsUnit`). -/
def HasInvertibleFeatureGram {Θ : Type*} [MeasurableSpace Θ] {n p : ℕ}
    (π : Measure Θ) (P_model : Θ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) : Prop :=
  IsUnit (Matrix.of fun r s : Fin p ↦
    ∫ θ, J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s ∂π)
/-- Unfolding of `HasInvertibleFeatureGram`. -/
theorem hasInvertibleFeatureGram_def {Θ : Type*} [MeasurableSpace Θ] {n p : ℕ}
    (π : Measure Θ) (P_model : Θ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) :
    HasInvertibleFeatureGram π P_model J ↔
      IsUnit (Matrix.of fun r s : Fin p ↦
        ∫ θ, J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s ∂π) :=
  Iff.rfl

/-- **Strict quantile uniqueness condition at level $\gamma$.**
A Borel measure `μ` on `ℝ` has a strictly unique $\gamma$-quantile if for every $\varepsilon > 0$,
$F_\mu(q_\mu(\gamma) - \varepsilon) < \gamma < F_\mu(q_\mu(\gamma) + \varepsilon)$. -/
def HasStrictQuantileAt (μ : Measure ℝ) (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    cdf μ (populationQuantile μ γ - ε) < γ ∧ γ < cdf μ (populationQuantile μ γ + ε)
/-- Unfolding of `HasStrictQuantileAt`. -/
theorem hasStrictQuantileAt_def (μ : Measure ℝ) (γ : ℝ) :
    HasStrictQuantileAt μ γ ↔
      ∀ ε : ℝ, 0 < ε →
        cdf μ (populationQuantile μ γ - ε) < γ ∧ γ < cdf μ (populationQuantile μ γ + ε) :=
  Iff.rfl

end Papers.arxiv_2508_18201

end
