module

/- Source paper attribution (adapted work):
   Adapted from: Elena Kulinskaya and David C. Hoaglin, "Point and interval estimators of a
   changepoint in stochastical dominance between two distributions", arXiv:2512.08823,
   https://arxiv.org/abs/2512.08823. Copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original authors is implied.
-/

public import PaperLib.Probability.Moments.FisherSnedecor
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2512_08823.StochasticDominance
public import Papers.arxiv_2512_08823.VarianceRatio

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Point Estimators of the Stochastic Dominance Changepoint

This module formalizes Section 3 (`\label{sec:estA}`, lines 133--162) of Elena Kulinskaya and
David C. Hoaglin, *"Point and interval estimators of a changepoint in stochastical dominance
between two distributions"* (`arXiv:2512.08823`,
`stoch_dominance.tex`).

Given two independent normal samples `X₁ : ι₁ → Ω → ℝ` (`X₁ i ~ N(μ₁, σ₁²)`) and
`X₂ : ι₂ → Ω → ℝ` (`X₂ j ~ N(μ₂, σ₂²)` with `0 < σ₁`, `0 < σ₂`, `1 < Fintype.card ι₁`,
`1 < Fintype.card ι₂`), we establish:

1. **Population scale factor and geometric expansion**:
   `Papers.arxiv_2512_08823.changepointScaleFactor` for `Σ = (1 - σ₁ / σ₂)⁻¹`, its relation to
   `Papers.arxiv_2512_08823.locationScaleChangepoint`, the geometric series
   `∑' j, (σ₁ / σ₂) ^ j = Σ` for `0 ≤ σ₁ < σ₂`, and exact partial-sum remainders.
2. **Plug-in estimator and non-integrability**: `Papers.arxiv_2512_08823.pluginScaleFactor`
   and `Papers.arxiv_2512_08823.pluginChangepointEstimator`, location-scale
   equivariance, subscript-swap symmetry (`1 ↔ 2`), general `IndepFun` expectation factorization
   for integrable functions of `s₁ / s₂`, and proof that both `(1 - s₁ / s₂)⁻¹` and the plug-in
   estimator `Â` fail to be integrable for all `(μ₁, μ₂)` (including `μ₁ = μ₂`).
3. **Moments of `s₁ / s₂` and truncated series estimators**:
   `sampleStdDevRatioMomentFactor` (`M_{j/2}(F_{n₁ - 1, n₂ - 1})`), exact threshold `Integrable
   ((s₁ / s₂) ^ j) ↔ j + 1 < n₂`, unbiased termwise
   estimation of `(σ₁ / σ₂) ^ j`, and the truncated series estimators
   `Papers.arxiv_2512_08823.seriesScaleEstimator` and
   `Papers.arxiv_2512_08823.seriesChangepointEstimator` with exact expectation
   and geometric bias formula for `k < n₂ - 1`.
4. **Second moment and finite-variance threshold**: exact double-sum second moment of `Σ̂_k`,
   existence of finite variance (`MemLp ... 2` and `eVar < ∞`) for `2 * k < n₂ - 1`, and sharpness
   showing `¬ MemLp ... 2` and `eVar = ∞` when `k < n₂ - 1 ≤ 2 * k`.

## Main declarations

- `Papers.arxiv_2512_08823.changepointScaleFactor`,
  `Papers.arxiv_2512_08823.changepointScaleFactor_def`,
  `Papers.arxiv_2512_08823.changepointScaleFactor_apply`,
  `Papers.arxiv_2512_08823.locationScaleChangepoint_eq_add_mul_changepointScaleFactor`,
  `Papers.arxiv_2512_08823.hasSum_div_pow_changepointScaleFactor`,
  `Papers.arxiv_2512_08823.changepointScaleFactor_sub_sum_range`.
- `Papers.arxiv_2512_08823.pluginScaleFactor`,
  `Papers.arxiv_2512_08823.pluginChangepointEstimator`,
  `Papers.arxiv_2512_08823.pluginChangepointEstimator_eq_locationScaleChangepoint`,
  `Papers.arxiv_2512_08823.pluginChangepointEstimator_add_const`,
  `Papers.arxiv_2512_08823.pluginChangepointEstimator_const_mul`,
  `Papers.arxiv_2512_08823.pluginChangepointEstimator_swap`.
- `Papers.arxiv_2512_08823.integral_sampleMean_add_diff_mul_eq`,
  `Papers.arxiv_2512_08823.not_integrable_pluginScaleFactor`,
  `Papers.arxiv_2512_08823.lintegral_abs_pluginScaleFactor_eq_top`,
  `Papers.arxiv_2512_08823.not_integrable_pluginChangepointEstimator`.
- `Papers.arxiv_2512_08823.sampleStdDevRatioMomentFactor`,
  `Papers.arxiv_2512_08823.sampleStdDevRatioMomentFactor_eq`,
  `Papers.arxiv_2512_08823.integrable_stdDevRatio_pow_iff`,
  `Papers.arxiv_2512_08823.integral_stdDevRatio_pow_eq`,
  `Papers.arxiv_2512_08823.integral_stdDevRatio_pow_div_factor_eq`.
- `Papers.arxiv_2512_08823.seriesScaleEstimator`,
  `Papers.arxiv_2512_08823.seriesChangepointEstimator`,
  `Papers.arxiv_2512_08823.integrable_seriesScaleEstimator`,
  `Papers.arxiv_2512_08823.integral_seriesScaleEstimator`,
  `Papers.arxiv_2512_08823.integrable_seriesChangepointEstimator`,
  `Papers.arxiv_2512_08823.integral_seriesChangepointEstimator`,
  `Papers.arxiv_2512_08823.bias_seriesChangepointEstimator`.
- `Papers.arxiv_2512_08823.memLp_two_seriesScaleEstimator`,
  `Papers.arxiv_2512_08823.integral_seriesScaleEstimator_sq`,
  `Papers.arxiv_2512_08823.memLp_two_seriesChangepointEstimator`,
  `Papers.arxiv_2512_08823.evariance_seriesChangepointEstimator_lt_top`,
  `Papers.arxiv_2512_08823.not_memLp_two_seriesChangepointEstimator_of_le_two_mul`,
  `Papers.arxiv_2512_08823.evariance_seriesChangepointEstimator_eq_top_of_le_two_mul`,
  `Papers.arxiv_2512_08823.two_five_seriesChangepointEstimator_witness`.

## Source correspondence

Corresponds to `stoch_dominance.tex`, Section 3
(`\label{sec:estA}`, lines 133--162):
- Line 135--136 (subscript symmetry `1 ↔ 2`):
  `Papers.arxiv_2512_08823.pluginChangepointEstimator_swap`.
- Line 137 (geometric series for `Σ = (1 - σ₁ / σ₂)⁻¹`):
  `Papers.arxiv_2512_08823.changepointScaleFactor`,
  `Papers.arxiv_2512_08823.hasSum_div_pow_changepointScaleFactor`,
  `Papers.arxiv_2512_08823.tsum_div_pow_changepointScaleFactor`.
- `\label{estA}` (lines 138--141): `Papers.arxiv_2512_08823.pluginScaleFactor`,
  `Papers.arxiv_2512_08823.pluginChangepointEstimator`,
  `Papers.arxiv_2512_08823.integral_sampleMean_add_diff_mul_eq`,
  `Papers.arxiv_2512_08823.not_integrable_pluginScaleFactor`,
  `Papers.arxiv_2512_08823.not_integrable_pluginChangepointEstimator`,
  `Papers.arxiv_2512_08823.integrable_pow_fisherSnedecorMeasure_iff_lt_half`.
- `\label{Mj}` (lines 143--148): `Papers.arxiv_2512_08823.sampleStdDevRatioMomentFactor`,
  `Papers.arxiv_2512_08823.sampleStdDevRatioMomentFactor_eq`,
  `Papers.arxiv_2512_08823.integrable_stdDevRatio_pow_iff`,
  `Papers.arxiv_2512_08823.integral_stdDevRatio_pow_eq`,
  `Papers.arxiv_2512_08823.integral_stdDevRatio_pow_div_factor_eq`.
- `\label{approx2}` and `\label{approx}` (lines 149--156):
  `Papers.arxiv_2512_08823.seriesScaleEstimator`,
  `Papers.arxiv_2512_08823.seriesChangepointEstimator`,
  `Papers.arxiv_2512_08823.integral_seriesScaleEstimator`,
  `Papers.arxiv_2512_08823.integral_seriesChangepointEstimator`,
  `Papers.arxiv_2512_08823.bias_seriesChangepointEstimator`.
- Lines 159--161 (second moment and `2 * k < n₂ - 1` variance threshold):
  `Papers.arxiv_2512_08823.seriesScaleEstimator_sq_eq_double_sum`,
  `Papers.arxiv_2512_08823.integral_seriesScaleEstimator_sq`,
  `Papers.arxiv_2512_08823.memLp_two_seriesChangepointEstimator`,
  `Papers.arxiv_2512_08823.evariance_seriesChangepointEstimator_lt_top`,
  `Papers.arxiv_2512_08823.not_memLp_two_seriesChangepointEstimator_of_le_two_mul`,
  `Papers.arxiv_2512_08823.evariance_seriesChangepointEstimator_eq_top_of_le_two_mul`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08823

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal
open scoped Papers.arxiv_2512_08823

/-! ### Population scale factor and geometric series -/

section ScaleFactor

/-- Population scale multiplier `Σ = (1 - σ₁ / σ₂)⁻¹` entering
`locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ = μ₂ + (μ₁ - μ₂) * Σ`. -/
def changepointScaleFactor (σ₁ σ₂ : ℝ) : ℝ :=
  (1 - σ₁ / σ₂)⁻¹

/-- Function-level unfolding of `Papers.arxiv_2512_08823.changepointScaleFactor`. -/
theorem changepointScaleFactor_def :
    changepointScaleFactor = fun σ₁ σ₂ ↦ (1 - σ₁ / σ₂)⁻¹ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.changepointScaleFactor`. -/
@[simp, grind =]
theorem changepointScaleFactor_apply (σ₁ σ₂ : ℝ) :
    changepointScaleFactor σ₁ σ₂ = (1 - σ₁ / σ₂)⁻¹ := by
  rfl

/-- Expressing `Papers.arxiv_2512_08823.locationScaleChangepoint` in terms of
`Papers.arxiv_2512_08823.changepointScaleFactor`. -/
theorem locationScaleChangepoint_eq_add_mul_changepointScaleFactor (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ = μ₂ + (μ₁ - μ₂) * changepointScaleFactor σ₁ σ₂ := by
  rw [locationScaleChangepoint_apply, changepointScaleFactor_apply, div_eq_mul_inv]

/-- Positivity of `Papers.arxiv_2512_08823.changepointScaleFactor` when `0 ≤ σ₁ < σ₂`. -/
theorem changepointScaleFactor_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hlt : σ₁ < σ₂) :
    0 < changepointScaleFactor σ₁ σ₂ := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans_lt hlt
  rw [changepointScaleFactor_apply, inv_pos, sub_pos, div_lt_one hσ₂]
  exact hlt

/-- Nonzero scaling invariance of `Papers.arxiv_2512_08823.changepointScaleFactor`. -/
theorem changepointScaleFactor_const_mul (σ₁ σ₂ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    changepointScaleFactor (c * σ₁) (c * σ₂) = changepointScaleFactor σ₁ σ₂ := by
  simp only [changepointScaleFactor_apply, mul_div_mul_left _ _ hc]

/-- Geometric series identity `∑' j, (σ₁ / σ₂) ^ j = changepointScaleFactor σ₁ σ₂` for
`0 ≤ σ₁ < σ₂`. -/
theorem hasSum_div_pow_changepointScaleFactor {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hlt : σ₁ < σ₂) :
    HasSum (fun j : ℕ ↦ (σ₁ / σ₂) ^ j) (changepointScaleFactor σ₁ σ₂) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans_lt hlt
  rw [changepointScaleFactor_apply]
  exact hasSum_geometric_of_lt_one (div_nonneg hσ₁ hσ₂.le) ((div_lt_one hσ₂).mpr hlt)

/-- `tsum` form of `Papers.arxiv_2512_08823.hasSum_div_pow_changepointScaleFactor`. -/
theorem tsum_div_pow_changepointScaleFactor {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hlt : σ₁ < σ₂) :
    (∑' j : ℕ, (σ₁ / σ₂) ^ j) = changepointScaleFactor σ₁ σ₂ :=
  (hasSum_div_pow_changepointScaleFactor hσ₁ hlt).tsum_eq

/-- Exact geometric remainder between `changepointScaleFactor σ₁ σ₂` and its partial sum up to
degree `k`, whenever `σ₂ ≠ 0` and `σ₁ ≠ σ₂`. -/
theorem changepointScaleFactor_sub_sum_range {σ₁ σ₂ : ℝ} (hσ₂ : σ₂ ≠ 0) (hne : σ₁ ≠ σ₂)
    (k : ℕ) :
    changepointScaleFactor σ₁ σ₂ - ∑ j ∈ Finset.range (k + 1), (σ₁ / σ₂) ^ j =
      (σ₁ / σ₂) ^ (k + 1) * changepointScaleFactor σ₁ σ₂ := by
  have hr : 1 - σ₁ / σ₂ ≠ 0 := by
    intro hzero
    apply hne
    have hdiv : σ₁ / σ₂ = 1 := by linarith
    exact (div_eq_one_iff_eq hσ₂).mp hdiv
  have hgeom : (1 - σ₁ / σ₂) * ∑ j ∈ Finset.range (k + 1), (σ₁ / σ₂) ^ j =
      1 - (σ₁ / σ₂) ^ (k + 1) := by
    have h := mul_geom_sum (σ₁ / σ₂) (k + 1)
    linarith [h]
  rw [changepointScaleFactor_apply]
  apply mul_left_cancel₀ hr
  calc
    (1 - σ₁ / σ₂) * ((1 - σ₁ / σ₂)⁻¹ - ∑ j ∈ Finset.range (k + 1), (σ₁ / σ₂) ^ j)
        = (1 - σ₁ / σ₂) * (1 - σ₁ / σ₂)⁻¹ -
            (1 - σ₁ / σ₂) * ∑ j ∈ Finset.range (k + 1), (σ₁ / σ₂) ^ j := by ring
    _ = 1 - (1 - (σ₁ / σ₂) ^ (k + 1)) := by rw [mul_inv_cancel₀ hr, hgeom]
    _ = (σ₁ / σ₂) ^ (k + 1) * ((1 - σ₁ / σ₂) * (1 - σ₁ / σ₂)⁻¹) := by
          rw [mul_inv_cancel₀ hr, mul_one]; ring
    _ = (1 - σ₁ / σ₂) * ((σ₁ / σ₂) ^ (k + 1) * (1 - σ₁ / σ₂)⁻¹) := by ring

end ScaleFactor

/-! ### Plug-in estimator and non-integrability -/

section PluginEstimator

/-- Plug-in estimator `(1 - s₁ / s₂)⁻¹` of the scale factor `Σ = (1 - σ₁ / σ₂)⁻¹`. -/
def pluginScaleFactor {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) : ℝ :=
  (1 - unbiasedSampleStdDev x₁ / unbiasedSampleStdDev x₂)⁻¹

/-- Function-level unfolding of `Papers.arxiv_2512_08823.pluginScaleFactor`. -/
theorem pluginScaleFactor_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    (pluginScaleFactor : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) = fun x₁ x₂ ↦
      (1 - unbiasedSampleStdDev x₁ / unbiasedSampleStdDev x₂)⁻¹ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.pluginScaleFactor`. -/
@[simp, grind =]
theorem pluginScaleFactor_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    pluginScaleFactor x₁ x₂ = (1 - unbiasedSampleStdDev x₁ / unbiasedSampleStdDev x₂)⁻¹ := by
  rfl

/-- Bridge expressing `Papers.arxiv_2512_08823.pluginScaleFactor` via
`Papers.arxiv_2512_08823.changepointScaleFactor`. -/
theorem pluginScaleFactor_eq_changepointScaleFactor {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    pluginScaleFactor x₁ x₂ =
      changepointScaleFactor (unbiasedSampleStdDev x₁) (unbiasedSampleStdDev x₂) := by
  rw [pluginScaleFactor_apply, changepointScaleFactor_apply]

/-- Plug-in estimator `\hat{A} = \bar{X}₂ + (\bar{X}₁ - \bar{X}₂) / (1 - s₁ / s₂)` of the
location-scale changepoint `A`. -/
def pluginChangepointEstimator {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) : ℝ :=
  sampleMean x₂ +
    (sampleMean x₁ - sampleMean x₂) / (1 - unbiasedSampleStdDev x₁ / unbiasedSampleStdDev x₂)

/-- Function-level unfolding of `Papers.arxiv_2512_08823.pluginChangepointEstimator`. -/
theorem pluginChangepointEstimator_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    (pluginChangepointEstimator : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) = fun x₁ x₂ ↦
      sampleMean x₂ +
        (sampleMean x₁ - sampleMean x₂) /
          (1 - unbiasedSampleStdDev x₁ / unbiasedSampleStdDev x₂) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.pluginChangepointEstimator`. -/
@[simp, grind =]
theorem pluginChangepointEstimator_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    pluginChangepointEstimator x₁ x₂ =
      sampleMean x₂ +
        (sampleMean x₁ - sampleMean x₂) /
          (1 - unbiasedSampleStdDev x₁ / unbiasedSampleStdDev x₂) := by
  rfl

/-- Product form of `Papers.arxiv_2512_08823.pluginChangepointEstimator` in terms of
`Papers.arxiv_2512_08823.pluginScaleFactor`. -/
theorem pluginChangepointEstimator_eq_add_mul_pluginScaleFactor
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    pluginChangepointEstimator x₁ x₂ =
      sampleMean x₂ + (sampleMean x₁ - sampleMean x₂) * pluginScaleFactor x₁ x₂ := by
  rw [pluginChangepointEstimator_apply, pluginScaleFactor_apply, div_eq_mul_inv]

/-- `Papers.arxiv_2512_08823.pluginChangepointEstimator` evaluates
`Papers.arxiv_2512_08823.locationScaleChangepoint` at the sample means and standard
deviations. -/
theorem pluginChangepointEstimator_eq_locationScaleChangepoint
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    pluginChangepointEstimator x₁ x₂ =
      locationScaleChangepoint (sampleMean x₁) (unbiasedSampleStdDev x₁)
        (sampleMean x₂) (unbiasedSampleStdDev x₂) := by
  rw [pluginChangepointEstimator_apply, locationScaleChangepoint_apply]

/-- Translation equivariance of `Papers.arxiv_2512_08823.pluginChangepointEstimator` for
nonempty finite samples. -/
theorem pluginChangepointEstimator_add_const {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) (c : ℝ) :
    pluginChangepointEstimator (fun i ↦ x₁ i + c) (fun j ↦ x₂ j + c) =
      pluginChangepointEstimator x₁ x₂ + c := by
  simp only [pluginChangepointEstimator_eq_locationScaleChangepoint, sampleMean_add_const,
    unbiasedSampleStdDev_add_const, locationScaleChangepoint_add_const]

/-- Positive scaling equivariance of `Papers.arxiv_2512_08823.pluginChangepointEstimator`. -/
theorem pluginChangepointEstimator_const_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) {c : ℝ} (hc : 0 < c) :
    pluginChangepointEstimator (fun i ↦ c * x₁ i) (fun j ↦ c * x₂ j) =
      c * pluginChangepointEstimator x₁ x₂ := by
  simp only [pluginChangepointEstimator_eq_locationScaleChangepoint, sampleMean_const_mul,
    unbiasedSampleStdDev_const_mul, abs_of_pos hc, locationScaleChangepoint_const_mul _ _ _ _ hc]

/-- Subscript symmetry (`1 ↔ 2`) of `Papers.arxiv_2512_08823.pluginChangepointEstimator`
whenever both sample standard deviations are strictly positive and distinct. -/
theorem pluginChangepointEstimator_swap {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ)
    (hs₁ : 0 < unbiasedSampleStdDev x₁) (hs₂ : 0 < unbiasedSampleStdDev x₂)
    (hne : unbiasedSampleStdDev x₁ ≠ unbiasedSampleStdDev x₂) :
    pluginChangepointEstimator x₁ x₂ = pluginChangepointEstimator x₂ x₁ := by
  simp only [pluginChangepointEstimator_eq_locationScaleChangepoint]
  exact locationScaleChangepoint_swap hs₁ hs₂ hne

private lemma aemeasurable_stdDevRatio_comp {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [Fintype ι₂] {P : Measure Ω} {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ}
    (hX₁ : ∀ i, AEMeasurable (X₁ i) P) (hX₂ : ∀ j, AEMeasurable (X₂ j) P) :
    AEMeasurable
      (fun ω ↦
        unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω)) P :=
  (aemeasurable_unbiasedSampleStdDev_comp hX₁).div (aemeasurable_unbiasedSampleStdDev_comp hX₂)

private lemma integrable_sampleMean_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {X : ι → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    Integrable (fun ω ↦ sampleMean (fun i ↦ X i ω)) P := by
  have hm := hasLaw_sampleMean_of_iIndepFun hσ hind hX
  rw [← integrable_id_iff_of_hasLaw hm]
  exact (memLp_id_gaussianReal 1).integrable le_rfl
where
  integrable_id_iff_of_hasLaw {ν : Measure ℝ} {Y : Ω → ℝ} (hY : HasLaw Y ν P) :
      Integrable id ν ↔ Integrable Y P := by
    rw [← hY.map_eq, integrable_map_measure aestronglyMeasurable_id hY.aemeasurable]
    rfl

private lemma memLp_two_sampleMean_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {X : ι → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    MemLp (fun ω ↦ sampleMean (fun i ↦ X i ω)) 2 P := by
  have hm := hasLaw_sampleMean_of_iIndepFun hσ hind hX
  have hmem := (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable (p := 2)).mp
    (hm.map_eq ▸ memLp_id_gaussianReal 2)
  simpa only [Function.id_comp] using hmem

private lemma integral_sampleMean_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {X : ι → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, sampleMean (fun i ↦ X i ω) ∂P = μ := by
  have hm := hasLaw_sampleMean_of_iIndepFun hσ hind hX
  calc
    ∫ ω, sampleMean (fun i ↦ X i ω) ∂P
        = ∫ x, x ∂gaussianReal μ ⟨σ ^ 2 / (Fintype.card ι : ℝ), by positivity⟩ :=
          hm.integral_comp (f := id) aestronglyMeasurable_id
    _ = μ := integral_id_gaussianReal

private lemma hasLaw_twoSample_diffMeans {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    HasLaw (fun ω ↦ sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω))
      (gaussianReal (μ₁ - μ₂)
        (⟨σ₁ ^ 2 / (Fintype.card ι₁ : ℝ), by positivity⟩ +
          ⟨σ₂ ^ 2 / (Fintype.card ι₂ : ℝ), by positivity⟩)) P := by
  have hm₁ := hasLaw_sampleMean_of_iIndepFun hσ₁ hind₁ hX₁
  have hm₂ := gaussianReal_neg (hasLaw_sampleMean_of_iIndepFun hσ₂ hind₂ hX₂)
  have hind_means : IndepFun
      (fun ω ↦ sampleMean (fun i ↦ X₁ i ω))
      (-fun ω ↦ sampleMean (fun j ↦ X₂ j ω)) P := by
    have hm1 : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
    have hm2 : Measurable (fun y : ι₂ → ℝ ↦ -sampleMean y) := by
      rw [sampleMean_def]; fun_prop
    exact hind₁₂.comp hm1 hm2
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind_means hm₁ hm₂
  have hfun :
      ((fun ω ↦ sampleMean (fun i ↦ X₁ i ω)) + -fun ω ↦ sampleMean (fun j ↦ X₂ j ω)) =
        fun ω ↦ sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω) :=
    funext fun ω ↦ (sub_eq_add_neg _ _).symm
  refine ⟨(aemeasurable_sampleMean_comp fun i ↦ (hX₁ i).aemeasurable).sub
      (aemeasurable_sampleMean_comp fun j ↦ (hX₂ j).aemeasurable), ?_⟩
  rw [← hfun, hsum]
  simp only [sub_eq_add_neg]

private lemma not_ae_zero_twoSample_diffMeans {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    ¬ (fun ω ↦ sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) =ᵐ[P] 0 := by
  let _ : IsProbabilityMeasure P := hind₁.isProbabilityMeasure
  intro hzero
  have hlaw := hasLaw_twoSample_diffMeans hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂
  let v : ℝ≥0 :=
    ⟨σ₁ ^ 2 / (Fintype.card ι₁ : ℝ), by positivity⟩ +
      ⟨σ₂ ^ 2 / (Fintype.card ι₂ : ℝ), by positivity⟩
  have hv_pos : (0 : ℝ) < v := by
    have hc₁ : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr Fintype.card_pos
    have hc₂ : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.mpr Fintype.card_pos
    change 0 < σ₁ ^ 2 / (Fintype.card ι₁ : ℝ) + σ₂ ^ 2 / (Fintype.card ι₂ : ℝ)
    positivity
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0] at hv_pos
    simp at hv_pos
  let _ : NullSingletonClass (gaussianReal (μ₁ - μ₂) v) :=
    nullSingletonClass_gaussianReal hv_ne
  have hmeas0 : P {ω | sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω) = 0} = 0 := by
    have hpre : {ω | sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω) = 0} =
        (fun ω ↦ sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) ⁻¹' {0} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
      hlaw.map_eq, measure_singleton]
  have hmeas_ne : P {ω | sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω) ≠ 0} = 0 :=
    ae_iff.mp hzero
  have hle : (1 : ℝ≥0∞) ≤
      P {ω | sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω) = 0} +
        P {ω | sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω) ≠ 0} := by
    rw [← measure_univ (μ := P)]
    refine (measure_mono (fun ω _ ↦ ?_)).trans (measure_union_le _ _)
    exact eq_or_ne _ 0
  rw [hmeas0, hmeas_ne, add_zero] at hle
  exact absurd hle (by norm_num)

/-- **General independence expectation identity**: for any measurable function `g : ℝ → ℝ` such
that `g (s₁ / s₂)` is integrable under independent normal samples `X₁, X₂`, the expectation of
`\bar{X}₂ + (\bar{X}₁ - \bar{X}₂) * g (s₁ / s₂)` equals `μ₂ + (μ₁ - μ₂) * E[g (s₁ / s₂)]`. -/
theorem integral_sampleMean_add_diff_mul_eq
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω ↦
      g (unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω))) P) :
    Integrable (fun ω ↦
      sampleMean (fun j ↦ X₂ j ω) +
        (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) *
          g (unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω))) P ∧
      ∫ ω, sampleMean (fun j ↦ X₂ j ω) +
        (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) *
          g (unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ∂P =
        μ₂ + (μ₁ - μ₂) *
          ∫ ω, g (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
            unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ∂P := by
  have hm₁ := integrable_sampleMean_of_iIndepFun hσ₁ hind₁ hX₁
  have hm₂ := integrable_sampleMean_of_iIndepFun hσ₂ hind₂ hX₂
  have hdiff_int : Integrable
      (fun ω ↦ sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) P := hm₁.sub hm₂
  have hind_dg : IndepFun
      (fun ω ↦ sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω))
      (fun ω ↦ g (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
        unbiasedSampleStdDev (fun j ↦ X₂ j ω))) P :=
    (indepFun_twoSample_diffMeans_stdDevRatio hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂).comp
      measurable_id hg_meas
  have hprod_int : Integrable (fun ω ↦
      (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) *
        g (unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω))) P :=
    hind_dg.integrable_op hdiff_int hg_int (· * ·) continuous_mul 1 fun x y ↦ by
      simp [eNorm_mul]
  refine ⟨hm₂.add hprod_int, ?_⟩
  rw [integral_add hm₂ hprod_int, integral_sampleMean_of_iIndepFun hσ₂ hind₂ hX₂,
    hind_dg.integral_fun_mul_eq_mul_integral hdiff_int.aestronglyMeasurable
      hg_int.aestronglyMeasurable,
    integral_sub hm₁ hm₂, integral_sampleMean_of_iIndepFun hσ₁ hind₁ hX₁,
    integral_sampleMean_of_iIndepFun hσ₂ hind₂ hX₂]

/-- The natural `k`-th moment of `fisherSnedecorMeasure ν₁ ν₂` is finite if and only if
`2 * k < ν₂` (equivalently `(k : ℝ) < ν₂ / 2`). -/
theorem integrable_pow_fisherSnedecorMeasure_iff_lt_half {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (fisherSnedecorMeasure ν₁ ν₂) ↔ (k : ℝ) < ν₂ / 2 := by
  have hae : (fun x : ℝ ↦ x ^ k) =ᵐ[fisherSnedecorMeasure ν₁ ν₂] fun x : ℝ ↦ x ^ (k : ℝ) := by
    filter_upwards with x
    exact (Real.rpow_natCast x k).symm
  rw [integrable_congr hae, integrable_rpow_fisherSnedecorMeasure_iff hν₁ hν₂ (k : ℝ)]
  have hk : -(ν₁ / 2) < (k : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hk, h⟩⟩

/-- **Non-integrability of the plug-in scale factor** (`(1 - s₁ / s₂)⁻¹`): for independent normal
samples `X₁, X₂` (`1 < card ι₁`, `1 < card ι₂`, `0 < σ₁`, `0 < σ₂`),
`Papers.arxiv_2512_08823.pluginScaleFactor` is not integrable. -/
theorem not_integrable_pluginScaleFactor
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    ¬ Integrable (fun ω ↦ pluginScaleFactor (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) P := by
  have hm : (0 : ℝ) < (Fintype.card ι₁ : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card ι₁ := by exact_mod_cast hcard₁
    linarith
  have hn : (0 : ℝ) < (Fintype.card ι₂ : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card ι₂ := by exact_mod_cast hcard₂
    linarith
  have hlaw := hasLaw_twoSample_stdDevRatio_sq hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂
  have hnn : ∀ᵐ ω ∂P,
      0 ≤ unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω) :=
    ae_of_all _ fun _ ↦ div_nonneg (unbiasedSampleStdDev_nonneg _) (unbiasedSampleStdDev_nonneg _)
  simpa only [pluginScaleFactor_apply] using
    not_integrable_inv_one_sub_of_sq_hasLaw_fisherSnedecor hnn hm hn (div_pos hσ₁ hσ₂)
      (by simpa only [div_pow] using hlaw)

/-- The extended-real `L¹` norm of `Papers.arxiv_2512_08823.pluginScaleFactor` diverges to
`⊤`. -/
theorem lintegral_abs_pluginScaleFactor_eq_top
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    ∫⁻ ω, ENNReal.ofReal |pluginScaleFactor (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)| ∂P = ⊤ := by
  by_contra hne
  apply not_integrable_pluginScaleFactor hcard₁ hcard₂ hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂
  have hratio_meas := aemeasurable_stdDevRatio_comp
    (fun i ↦ (hX₁ i).aemeasurable) (fun j ↦ (hX₂ j).aemeasurable)
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ pluginScaleFactor (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) P :=
    ((measurable_one.sub measurable_id).inv.comp_aemeasurable hratio_meas).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  simpa only [Real.eNorm_eq_ofReal_abs] using lt_top_iff_ne_top.mpr hne

/-- **Non-integrability of the plug-in changepoint estimator** (`\hat{A}`):
for independent normal samples `X₁, X₂` (`1 < card ι₁`, `1 < card ι₂`, `0 < σ₁`, `0 < σ₂`) and
arbitrary means `μ₁, μ₂ : ℝ`, `Papers.arxiv_2512_08823.pluginChangepointEstimator` is not
integrable. -/
theorem not_integrable_pluginChangepointEstimator
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    ¬ Integrable (fun ω ↦ pluginChangepointEstimator (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) P := by
  let _ : Nonempty ι₁ := Fintype.card_pos_iff.mp (by omega)
  let _ : Nonempty ι₂ := Fintype.card_pos_iff.mp (by omega)
  intro hint
  have hm₂ := integrable_sampleMean_of_iIndepFun hσ₂ hind₂ hX₂
  have hm₁ := integrable_sampleMean_of_iIndepFun hσ₁ hind₁ hX₁
  have hprod_int : Integrable (fun ω ↦
      (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) *
        pluginScaleFactor (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) P := by
    have heq : (fun ω ↦
        (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) *
          pluginScaleFactor (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) =
        fun ω ↦ pluginChangepointEstimator (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) -
          sampleMean (fun j ↦ X₂ j ω) := by
      funext ω
      rw [pluginChangepointEstimator_eq_add_mul_pluginScaleFactor]
      ring
    rw [heq]
    exact hint.sub hm₂
  have hind_df : IndepFun
      (fun ω ↦ sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω))
      (fun ω ↦ pluginScaleFactor (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) P :=
    (indepFun_twoSample_diffMeans_stdDevRatio hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂).comp
      measurable_id (measurable_one.sub measurable_id).inv
  have hratio_meas := aemeasurable_stdDevRatio_comp
    (fun i ↦ (hX₁ i).aemeasurable) (fun j ↦ (hX₂ j).aemeasurable)
  have hfactor_meas : AEStronglyMeasurable
      (fun ω ↦ pluginScaleFactor (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) P :=
    ((measurable_one.sub measurable_id).inv.comp_aemeasurable hratio_meas).aestronglyMeasurable
  have hnot_zero := not_ae_zero_twoSample_diffMeans hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂
  have hfactor_int : Integrable
      (fun ω ↦ pluginScaleFactor (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) P :=
    hind_df.integrable_right_of_integrable_op (· * ·) 1 one_ne_zero
      (fun x y ↦ by simp [eNorm_mul]) hprod_int (hm₁.sub hm₂).aestronglyMeasurable
      hfactor_meas hnot_zero
  exact not_integrable_pluginScaleFactor hcard₁ hcard₂ hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂
    hfactor_int

end PluginEstimator

/-! ### Moment factor `M_{j/2}(F_{n₁ - 1, n₂ - 1})` and sample SD-ratio moments -/

section SampleRatioMoments

/-- The moment factor `M_{j/2}(F_{n₁ - 1, n₂ - 1})` entering `E[(s₁ / s₂) ^ j]`. -/
def sampleStdDevRatioMomentFactor (n₁ n₂ j : ℕ) : ℝ :=
  fisherSnedecorMomentFactor ((n₁ : ℝ) - 1) ((n₂ : ℝ) - 1) ((j : ℝ) / 2)

/-- Function-level unfolding of `Papers.arxiv_2512_08823.sampleStdDevRatioMomentFactor`. -/
theorem sampleStdDevRatioMomentFactor_def :
    sampleStdDevRatioMomentFactor = fun (n₁ n₂ j : ℕ) ↦
      fisherSnedecorMomentFactor ((n₁ : ℝ) - 1) ((n₂ : ℝ) - 1) ((j : ℝ) / 2) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.sampleStdDevRatioMomentFactor`. -/
@[simp, grind =]
theorem sampleStdDevRatioMomentFactor_apply (n₁ n₂ j : ℕ) :
    sampleStdDevRatioMomentFactor n₁ n₂ j =
      fisherSnedecorMomentFactor ((n₁ : ℝ) - 1) ((n₂ : ℝ) - 1) ((j : ℝ) / 2) := by
  rfl

/-- Closed-form Gamma ratio formula for
`Papers.arxiv_2512_08823.sampleStdDevRatioMomentFactor`. -/
theorem sampleStdDevRatioMomentFactor_eq (n₁ n₂ j : ℕ) :
    sampleStdDevRatioMomentFactor n₁ n₂ j =
      (((n₂ : ℝ) - 1) / ((n₁ : ℝ) - 1)) ^ ((j : ℝ) / 2) *
        (Real.Gamma (((n₁ : ℝ) + j - 1) / 2) * Real.Gamma (((n₂ : ℝ) - j - 1) / 2)) /
          (Real.Gamma (((n₁ : ℝ) - 1) / 2) * Real.Gamma (((n₂ : ℝ) - 1) / 2)) := by
  rw [sampleStdDevRatioMomentFactor_apply, fisherSnedecorMomentFactor_half_nat]
  have h1 : ((n₁ : ℝ) - 1 + j) / 2 = ((n₁ : ℝ) + j - 1) / 2 := by ring
  have h2 : ((n₂ : ℝ) - 1 - j) / 2 = ((n₂ : ℝ) - j - 1) / 2 := by ring
  rw [h1, h2]

/-- At order `j = 0` with `1 < n₁` and `1 < n₂`,
`Papers.arxiv_2512_08823.sampleStdDevRatioMomentFactor` equals `1`. -/
theorem sampleStdDevRatioMomentFactor_zero {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂) :
    sampleStdDevRatioMomentFactor n₁ n₂ 0 = 1 := by
  have h1 : (0 : ℝ) < (n₁ : ℝ) - 1 := by
    have : (1 : ℝ) < n₁ := by exact_mod_cast hn₁
    linarith
  have h2 : (0 : ℝ) < (n₂ : ℝ) - 1 := by
    have : (1 : ℝ) < n₂ := by exact_mod_cast hn₂
    linarith
  simpa only [sampleStdDevRatioMomentFactor_apply, Nat.cast_zero, zero_div] using
    fisherSnedecorMomentFactor_zero h1 h2

/-- Positivity of `Papers.arxiv_2512_08823.sampleStdDevRatioMomentFactor` when `1 < n₁` and
`j + 1 < n₂` (equivalently `j < n₂ - 1`). -/
theorem sampleStdDevRatioMomentFactor_pos {n₁ n₂ j : ℕ} (hn₁ : 1 < n₁) (hj : j + 1 < n₂) :
    0 < sampleStdDevRatioMomentFactor n₁ n₂ j := by
  have hm : (0 : ℝ) < (n₁ : ℝ) - 1 := by
    have : (1 : ℝ) < n₁ := by exact_mod_cast hn₁
    linarith
  have hn : (0 : ℝ) < (n₂ : ℝ) - 1 := by
    have : (1 : ℝ) < n₂ := by exact_mod_cast (show 1 < n₂ by omega)
    linarith
  have hjm : -(((n₁ : ℝ) - 1) / 2) < (j : ℝ) / 2 := by
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) / 2 := by positivity
    linarith
  have hjn : (j : ℝ) / 2 < ((n₂ : ℝ) - 1) / 2 := by
    have hlt : (j : ℝ) + 1 < n₂ := by exact_mod_cast hj
    linarith
  rw [sampleStdDevRatioMomentFactor_apply]
  exact fisherSnedecorMomentFactor_pos hm hn hjm hjn

/-- Exact integrability threshold for powers `(s₁ / s₂) ^ j` under two independent normal
samples: `(s₁ / s₂) ^ j` is integrable if and only if `j + 1 < Fintype.card ι₂` (i.e.
`j < n₂ - 1`). -/
theorem integrable_stdDevRatio_pow_iff
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) (j : ℕ) :
    Integrable
        (fun ω ↦
          (unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun l ↦ X₂ l ω)) ^ j)
        P ↔
      j + 1 < Fintype.card ι₂ := by
  have hm : (0 : ℝ) < (Fintype.card ι₁ : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card ι₁ := by exact_mod_cast hcard₁
    linarith
  have hn : (0 : ℝ) < (Fintype.card ι₂ : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card ι₂ := by exact_mod_cast hcard₂
    linarith
  have hlaw := hasLaw_twoSample_stdDevRatio_sq hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂
  have hnn : ∀ᵐ ω ∂P,
      0 ≤ unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun l ↦ X₂ l ω) :=
    ae_of_all _ fun _ ↦ div_nonneg (unbiasedSampleStdDev_nonneg _) (unbiasedSampleStdDev_nonneg _)
  rw [integrable_pow_iff_of_sq_hasLaw_fisherSnedecor hnn hm hn (div_pos hσ₁ hσ₂)
    (by simpa only [div_pow] using hlaw) j]
  constructor
  · intro h
    have hlt : (j : ℝ) + 1 < (Fintype.card ι₂ : ℝ) := by linarith
    exact_mod_cast hlt
  · intro hj
    have hlt : (j : ℝ) + 1 < (Fintype.card ι₂ : ℝ) := by exact_mod_cast hj
    linarith

/-- Exact moment evaluation `E[(s₁ / s₂) ^ j] = (σ₁ / σ₂) ^ j * M_{j/2}(F_{n₁ - 1, n₂ - 1})` for
`j + 1 < Fintype.card ι₂`. -/
theorem integral_stdDevRatio_pow_eq
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {j : ℕ} (hj : j + 1 < Fintype.card ι₂) :
    ∫ ω,
        (unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun l ↦ X₂ l ω)) ^ j ∂P =
      (σ₁ / σ₂) ^ j *
        sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) j := by
  have hm : (0 : ℝ) < (Fintype.card ι₁ : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card ι₁ := by exact_mod_cast hcard₁
    linarith
  have hn : (0 : ℝ) < (Fintype.card ι₂ : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card ι₂ := by exact_mod_cast hcard₂
    linarith
  have hjr : (j : ℝ) < (Fintype.card ι₂ : ℝ) - 1 := by
    have : (j : ℝ) + 1 < (Fintype.card ι₂ : ℝ) := by exact_mod_cast hj
    linarith
  have hlaw := hasLaw_twoSample_stdDevRatio_sq hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂
  have hnn : ∀ᵐ ω ∂P,
      0 ≤ unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun l ↦ X₂ l ω) :=
    ae_of_all _ fun _ ↦ div_nonneg (unbiasedSampleStdDev_nonneg _) (unbiasedSampleStdDev_nonneg _)
  simpa only [sampleStdDevRatioMomentFactor_apply] using
    integral_pow_of_sq_hasLaw_fisherSnedecor hnn hm hn (div_pos hσ₁ hσ₂)
      (by simpa only [div_pow] using hlaw) j hjr

/-- Unbiasedness of `(s₁ / s₂) ^ j / M_{j/2}(F_{n₁ - 1, n₂ - 1})` as an estimator of
`(σ₁ / σ₂) ^ j` for `j + 1 < Fintype.card ι₂`. -/
theorem integral_stdDevRatio_pow_div_factor_eq
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {j : ℕ} (hj : j + 1 < Fintype.card ι₂) :
    ∫ ω,
        (unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun l ↦ X₂ l ω)) ^ j /
          sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) j ∂P =
      (σ₁ / σ₂) ^ j := by
  have hpos := sampleStdDevRatioMomentFactor_pos hcard₁ hj
  rw [integral_div, integral_stdDevRatio_pow_eq hcard₁ hcard₂ hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂ hj,
    mul_div_cancel_right₀ _ hpos.ne']

end SampleRatioMoments

/-! ### Truncated series estimators `\hat{\Sigma}_k` and `\hat{A}_k` -/

section SeriesEstimator

/-- Truncated series scale estimator `\hat{\Sigma}_k = ∑_{j=0}^k M_{j/2}⁻¹ (s₁ / s₂) ^ j` of
`Σ = (1 - σ₁ / σ₂)⁻¹`. -/
def seriesScaleEstimator {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (k : ℕ) (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) j)⁻¹ *
      (unbiasedSampleStdDev x₁ / unbiasedSampleStdDev x₂) ^ j

/-- Function-level unfolding of `Papers.arxiv_2512_08823.seriesScaleEstimator`. -/
theorem seriesScaleEstimator_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (k : ℕ) :
    (seriesScaleEstimator k : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) = fun x₁ x₂ ↦
      ∑ j ∈ Finset.range (k + 1),
        (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) j)⁻¹ *
          (unbiasedSampleStdDev x₁ / unbiasedSampleStdDev x₂) ^ j := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.seriesScaleEstimator`. -/
@[simp, grind =]
theorem seriesScaleEstimator_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (k : ℕ) (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    seriesScaleEstimator k x₁ x₂ =
      ∑ j ∈ Finset.range (k + 1),
        (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) j)⁻¹ *
          (unbiasedSampleStdDev x₁ / unbiasedSampleStdDev x₂) ^ j := by
  rfl

/-- Truncated series changepoint estimator
`\hat{A}_k = \bar{X}₂ + (\bar{X}₁ - \bar{X}₂) \hat{\Sigma}_k`. -/
def seriesChangepointEstimator {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (k : ℕ) (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) : ℝ :=
  sampleMean x₂ + (sampleMean x₁ - sampleMean x₂) * seriesScaleEstimator k x₁ x₂

/-- Function-level unfolding of `Papers.arxiv_2512_08823.seriesChangepointEstimator`. -/
theorem seriesChangepointEstimator_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (k : ℕ) :
    (seriesChangepointEstimator k : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) = fun x₁ x₂ ↦
      sampleMean x₂ + (sampleMean x₁ - sampleMean x₂) * seriesScaleEstimator k x₁ x₂ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.seriesChangepointEstimator`. -/
@[simp, grind =]
theorem seriesChangepointEstimator_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (k : ℕ) (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    seriesChangepointEstimator k x₁ x₂ =
      sampleMean x₂ + (sampleMean x₁ - sampleMean x₂) * seriesScaleEstimator k x₁ x₂ := by
  rfl

/-- At truncation order `k = 0`, `Papers.arxiv_2512_08823.seriesScaleEstimator` evaluates to `1`
whenever `1 < Fintype.card ι₁` and `1 < Fintype.card ι₂`. -/
theorem seriesScaleEstimator_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    seriesScaleEstimator 0 x₁ x₂ = 1 := by
  rw [seriesScaleEstimator_apply, Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
    mul_one, sampleStdDevRatioMomentFactor_zero hcard₁ hcard₂, inv_one]

/-- At truncation order `k = 0`, `Papers.arxiv_2512_08823.seriesChangepointEstimator` reduces to
the first-sample mean `sampleMean x₁` when `1 < Fintype.card ι₁` and `1 < Fintype.card ι₂`. -/
theorem seriesChangepointEstimator_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    seriesChangepointEstimator 0 x₁ x₂ = sampleMean x₁ := by
  rw [seriesChangepointEstimator_apply, seriesScaleEstimator_zero hcard₁ hcard₂, mul_one]
  ring

/-- Translation invariance of `Papers.arxiv_2512_08823.seriesScaleEstimator`. -/
theorem seriesScaleEstimator_add_const {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (k : ℕ) (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) (c : ℝ) :
    seriesScaleEstimator k (fun i ↦ x₁ i + c) (fun j ↦ x₂ j + c) =
      seriesScaleEstimator k x₁ x₂ := by
  simp only [seriesScaleEstimator_apply, unbiasedSampleStdDev_add_const]

/-- Nonzero scaling invariance of `Papers.arxiv_2512_08823.seriesScaleEstimator`. -/
theorem seriesScaleEstimator_const_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (k : ℕ) (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    seriesScaleEstimator k (fun i ↦ c * x₁ i) (fun j ↦ c * x₂ j) =
      seriesScaleEstimator k x₁ x₂ := by
  simp only [seriesScaleEstimator_apply, unbiasedSampleStdDev_const_mul]
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  simp_rw [mul_div_mul_left _ _ habs]

/-- Translation equivariance of `Papers.arxiv_2512_08823.seriesChangepointEstimator` for nonempty
samples. -/
theorem seriesChangepointEstimator_add_const {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] (k : ℕ) (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) (c : ℝ) :
    seriesChangepointEstimator k (fun i ↦ x₁ i + c) (fun j ↦ x₂ j + c) =
      seriesChangepointEstimator k x₁ x₂ + c := by
  simp only [seriesChangepointEstimator_apply, sampleMean_add_const,
    seriesScaleEstimator_add_const]
  ring

/-- Nonzero scaling equivariance of `Papers.arxiv_2512_08823.seriesChangepointEstimator`. -/
theorem seriesChangepointEstimator_const_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (k : ℕ) (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    seriesChangepointEstimator k (fun i ↦ c * x₁ i) (fun j ↦ c * x₂ j) =
      c * seriesChangepointEstimator k x₁ x₂ := by
  simp only [seriesChangepointEstimator_apply, sampleMean_const_mul,
    seriesScaleEstimator_const_mul _ _ _ hc]
  ring

/-- Nonnegativity of `Papers.arxiv_2512_08823.seriesScaleEstimator` when `1 < Fintype.card ι₁`
and `k + 1 < Fintype.card ι₂`. -/
theorem seriesScaleEstimator_nonneg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (hcard₁ : 1 < Fintype.card ι₁) {k : ℕ} (hk : k + 1 < Fintype.card ι₂)
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    0 ≤ seriesScaleEstimator k x₁ x₂ := by
  refine Finset.sum_nonneg fun j hj ↦ mul_nonneg ?_ ?_
  · rw [Finset.mem_range] at hj
    exact inv_nonneg.mpr (sampleStdDevRatioMomentFactor_pos hcard₁ (by omega)).le
  · exact pow_nonneg (div_nonneg (unbiasedSampleStdDev_nonneg _) (unbiasedSampleStdDev_nonneg _)) j

/-- Integrability of `Papers.arxiv_2512_08823.seriesScaleEstimator` for
`k + 1 < Fintype.card ι₂`. -/
theorem integrable_seriesScaleEstimator
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk : k + 1 < Fintype.card ι₂) :
    Integrable (fun ω ↦ seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) P := by
  simp_rw [seriesScaleEstimator_apply]
  refine integrable_finsetSum _ fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hpow := (integrable_stdDevRatio_pow_iff hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂ j).mpr (by omega)
  exact hpow.const_mul _

/-- Exact expectation of `Papers.arxiv_2512_08823.seriesScaleEstimator`:
`E[\hat{\Sigma}_k] = ∑_{j=0}^k (σ₁ / σ₂) ^ j` when `k + 1 < Fintype.card ι₂`. -/
theorem integral_seriesScaleEstimator
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk : k + 1 < Fintype.card ι₂) :
    ∫ ω, seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ∂P =
      ∑ j ∈ Finset.range (k + 1), (σ₁ / σ₂) ^ j := by
  simp_rw [seriesScaleEstimator_apply]
  rw [integral_finsetSum _ fun j hj ↦ by
    rw [Finset.mem_range] at hj
    exact ((integrable_stdDevRatio_pow_iff hcard₁ hcard₂ hσ₁ hσ₂
      hind₁ hind₂ hind₁₂ hX₁ hX₂ j).mpr (by omega)).const_mul _]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hj' : j + 1 < Fintype.card ι₂ := by omega
  have hpos := sampleStdDevRatioMomentFactor_pos hcard₁ hj'
  rw [integral_const_mul,
    integral_stdDevRatio_pow_eq hcard₁ hcard₂ hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂ hj',
    mul_comm ((σ₁ / σ₂) ^ j), inv_mul_cancel_left₀ hpos.ne']

/-- Integrability and exact expectation of `Papers.arxiv_2512_08823.seriesChangepointEstimator`
for `k + 1 < Fintype.card ι₂`. -/
theorem integral_seriesChangepointEstimator
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk : k + 1 < Fintype.card ι₂) :
    Integrable (fun ω ↦ seriesChangepointEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) P ∧
      ∫ ω, seriesChangepointEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ∂P =
        μ₂ + (μ₁ - μ₂) * ∑ j ∈ Finset.range (k + 1), (σ₁ / σ₂) ^ j := by
  let _ : Nonempty ι₁ := Fintype.card_pos_iff.mp (by omega)
  let _ : Nonempty ι₂ := Fintype.card_pos_iff.mp (by omega)
  let g : ℝ → ℝ := fun r ↦
    ∑ j ∈ Finset.range (k + 1),
      (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) j)⁻¹ * r ^ j
  have hg_meas : Measurable g :=
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_id.pow_const j)
  have hg_eq :
      (fun ω ↦ g (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
        unbiasedSampleStdDev (fun l ↦ X₂ l ω))) =
      fun ω ↦ seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) := by
    funext ω
    rw [seriesScaleEstimator_apply]
  have hg_int : Integrable (fun ω ↦
      g (unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun l ↦ X₂ l ω))) P := by
    rw [hg_eq]
    exact integrable_seriesScaleEstimator hcard₁ hcard₂ hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂ hk
  obtain ⟨hmain_int, hmain_eq⟩ := integral_sampleMean_add_diff_mul_eq hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂ hg_meas hg_int
  have hsum := integral_seriesScaleEstimator hcard₁ hcard₂ hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂ hk
  refine ⟨?_, hmain_eq.trans ?_⟩
  · have hfn :
        (fun ω ↦ sampleMean (fun j ↦ X₂ j ω) +
          (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) *
            g (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
              unbiasedSampleStdDev (fun j ↦ X₂ j ω))) =
        fun ω ↦ seriesChangepointEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) := by
      funext ω
      rw [seriesChangepointEstimator_apply, seriesScaleEstimator_apply]
    exact hfn ▸ hmain_int
  · rw [hg_eq, hsum]

/-- Closed-form bias of `Papers.arxiv_2512_08823.seriesChangepointEstimator` relative to
`Papers.arxiv_2512_08823.locationScaleChangepoint` when `0 < σ₁ < σ₂` and
`k + 1 < Fintype.card ι₂`:
`E[\hat{A}_k] - A = -((μ₁ - μ₂) * ((σ₁ / σ₂) ^ (k + 1) / (1 - σ₁ / σ₂)))`. -/
theorem bias_seriesChangepointEstimator
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk : k + 1 < Fintype.card ι₂) :
    ∫ ω, seriesChangepointEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ∂P -
        locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ =
      -((μ₁ - μ₂) * ((σ₁ / σ₂) ^ (k + 1) / (1 - σ₁ / σ₂))) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ
  have hint := (integral_seriesChangepointEstimator hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂ hk).2
  rw [hint, locationScaleChangepoint_eq_add_mul_changepointScaleFactor]
  have hrem := changepointScaleFactor_sub_sum_range hσ₂.ne' hσ.ne k
  calc
    μ₂ + (μ₁ - μ₂) * ∑ j ∈ Finset.range (k + 1), (σ₁ / σ₂) ^ j -
        (μ₂ + (μ₁ - μ₂) * changepointScaleFactor σ₁ σ₂)
        = -((μ₁ - μ₂) *
            (changepointScaleFactor σ₁ σ₂ - ∑ j ∈ Finset.range (k + 1), (σ₁ / σ₂) ^ j)) := by ring
    _ = -((μ₁ - μ₂) * ((σ₁ / σ₂) ^ (k + 1) * changepointScaleFactor σ₁ σ₂)) := by rw [hrem]
    _ = -((μ₁ - μ₂) * ((σ₁ / σ₂) ^ (k + 1) / (1 - σ₁ / σ₂))) := by
          simp only [changepointScaleFactor_apply, div_eq_mul_inv]

end SeriesEstimator

/-! ### Second moment and finite-variance threshold `2 * k < n₂ - 1` -/

section SecondMomentAndVariance

/-- Double-sum expansion of `(seriesScaleEstimator k x₁ x₂) ^ 2`. -/
theorem seriesScaleEstimator_sq_eq_double_sum
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (k : ℕ) (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    seriesScaleEstimator k x₁ x₂ ^ 2 =
      ∑ j ∈ Finset.range (k + 1), ∑ h ∈ Finset.range (k + 1),
        (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) j)⁻¹ *
          (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) h)⁻¹ *
          (unbiasedSampleStdDev x₁ / unbiasedSampleStdDev x₂) ^ (j + h) := by
  rw [seriesScaleEstimator_apply, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [pow_add]
  ring

private lemma aemeasurable_seriesScaleEstimator_comp
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ}
    (hX₁ : ∀ i, AEMeasurable (X₁ i) P) (hX₂ : ∀ j, AEMeasurable (X₂ j) P) (k : ℕ) :
    AEMeasurable (fun ω ↦ seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) P := by
  simp_rw [seriesScaleEstimator_apply]
  exact Finset.aemeasurable_fun_sum _ fun j _ ↦
    (aemeasurable_stdDevRatio_comp hX₁ hX₂).pow_const j |>.const_mul _

/-- Square-integrability (`MemLp ... 2 P`) of `Papers.arxiv_2512_08823.seriesScaleEstimator`
whenever `1 < Fintype.card ι₁` and `2 * k + 1 < Fintype.card ι₂` (`2 * k < n₂ - 1`). -/
theorem memLp_two_seriesScaleEstimator
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk : 2 * k + 1 < Fintype.card ι₂) :
    MemLp (fun ω ↦ seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) 2 P := by
  let _ : IsProbabilityMeasure P := hind₁.isProbabilityMeasure
  rw [memLp_two_iff_integrable_sq
    (aemeasurable_seriesScaleEstimator_comp
      (fun i ↦ (hX₁ i).aemeasurable) (fun j ↦ (hX₂ j).aemeasurable) k).aestronglyMeasurable]
  simp_rw [seriesScaleEstimator_sq_eq_double_sum]
  refine integrable_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun h hh ↦ ?_
  rw [Finset.mem_range] at hj hh
  have hpow := (integrable_stdDevRatio_pow_iff hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂ (j + h)).mpr (by omega)
  exact hpow.const_mul _

/-- Exact second moment of `Papers.arxiv_2512_08823.seriesScaleEstimator` when
`2 * k + 1 < Fintype.card ι₂`. -/
theorem integral_seriesScaleEstimator_sq
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk : 2 * k + 1 < Fintype.card ι₂) :
    ∫ ω, seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ^ 2 ∂P =
      ∑ j ∈ Finset.range (k + 1), ∑ h ∈ Finset.range (k + 1),
        (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) j)⁻¹ *
          (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) h)⁻¹ *
          ((σ₁ / σ₂) ^ (j + h) *
            sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) (j + h)) := by
  simp_rw [seriesScaleEstimator_sq_eq_double_sum]
  rw [integral_finsetSum _ fun j hj ↦ ?_]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ fun h hh ↦ ?_]
    · refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [Finset.mem_range] at hj hh
      rw [integral_const_mul,
        integral_stdDevRatio_pow_eq hcard₁ hcard₂ hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂ (by omega)]
    · rw [Finset.mem_range] at hj hh
      exact ((integrable_stdDevRatio_pow_iff hcard₁ hcard₂ hσ₁ hσ₂
        hind₁ hind₂ hind₁₂ hX₁ hX₂ (j + h)).mpr (by omega)).const_mul _
  · refine integrable_finsetSum _ fun h hh ↦ ?_
    rw [Finset.mem_range] at hj hh
    exact ((integrable_stdDevRatio_pow_iff hcard₁ hcard₂ hσ₁ hσ₂
      hind₁ hind₂ hind₁₂ hX₁ hX₂ (j + h)).mpr (by omega)).const_mul _

/-- Square-integrability (`MemLp ... 2 P`) of
`Papers.arxiv_2512_08823.seriesChangepointEstimator` when `1 < Fintype.card ι₁` and
`2 * k + 1 < Fintype.card ι₂` (`2 * k < n₂ - 1`). -/
theorem memLp_two_seriesChangepointEstimator
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk : 2 * k + 1 < Fintype.card ι₂) :
    MemLp (fun ω ↦ seriesChangepointEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) 2 P := by
  let _ : Nonempty ι₁ := Fintype.card_pos_iff.mp (by omega)
  let _ : Nonempty ι₂ := Fintype.card_pos_iff.mp (by omega)
  let _ : IsProbabilityMeasure P := hind₁.isProbabilityMeasure
  have hm₁ := memLp_two_sampleMean_of_iIndepFun hσ₁ hind₁ hX₁
  have hm₂ := memLp_two_sampleMean_of_iIndepFun hσ₂ hind₂ hX₂
  have hdiff_lp : MemLp
      (fun ω ↦ sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) 2 P := hm₁.sub hm₂
  have hser_lp := memLp_two_seriesScaleEstimator hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂ hk
  have hind_prod : IndepFun
      (fun ω ↦ (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) ^ 2)
      (fun ω ↦ seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ^ 2) P := by
    have hser_meas : Measurable (fun r : ℝ ↦
        ∑ j ∈ Finset.range (k + 1),
          (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) j)⁻¹ * r ^ j) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_id.pow_const j)
    have h1 := ((indepFun_twoSample_diffMeans_stdDevRatio hσ₁ hσ₂
      hind₁ hind₂ hind₁₂ hX₁ hX₂).comp measurable_id hser_meas).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    simpa only [Function.comp_def, id_eq, seriesScaleEstimator_apply] using h1
  have hsq_int : Integrable (fun ω ↦
      ((sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) *
        seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) ^ 2) P := by
    have heq : (fun ω ↦
        ((sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) *
          seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) ^ 2) =
        fun ω ↦ (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) ^ 2 *
          seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ^ 2 := by
      funext ω; ring
    rw [heq]
    exact hind_prod.integrable_op hdiff_lp.integrable_sq hser_lp.integrable_sq
      (· * ·) continuous_mul 1 fun x y ↦ by simp [eNorm_mul]
  have hprod_lp : MemLp (fun ω ↦
      (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) *
        seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) 2 P :=
    (memLp_two_iff_integrable_sq
      (hdiff_lp.aestronglyMeasurable.mul hser_lp.aestronglyMeasurable)).mpr hsq_int
  exact (hm₂.add hprod_lp).ae_eq (ae_of_all _ fun ω ↦ (seriesChangepointEstimator_apply _ _ _).symm)

/-- Finiteness of the variance (`eVar < ∞`) of
`Papers.arxiv_2512_08823.seriesChangepointEstimator` whenever `1 < Fintype.card ι₁` and
`2 * k + 1 < Fintype.card ι₂` (`2 * k < n₂ - 1`). -/
theorem evariance_seriesChangepointEstimator_lt_top
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk : 2 * k + 1 < Fintype.card ι₂) :
    eVar[fun ω ↦ seriesChangepointEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω); P] < ⊤ := by
  let _ : IsProbabilityMeasure P := hind₁.isProbabilityMeasure
  exact (memLp_two_seriesChangepointEstimator hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂ hk).evariance_lt_top

/-- Sharpness of `2 * k < n₂ - 1` for `Papers.arxiv_2512_08823.seriesScaleEstimator`: when
`k + 1 < Fintype.card ι₂` and `Fintype.card ι₂ ≤ 2 * k + 1`, the second moment fails to be
finite (`¬ MemLp ... 2 P` and `eVar = ⊤`). -/
theorem not_memLp_two_seriesScaleEstimator_of_le_two_mul
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk_mean : k + 1 < Fintype.card ι₂) (hk_var : Fintype.card ι₂ ≤ 2 * k + 1) :
    ¬ MemLp (fun ω ↦ seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) 2 P := by
  let _ : IsProbabilityMeasure P := hind₁.isProbabilityMeasure
  intro hmem
  have hsq_int : Integrable (fun ω ↦
      seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ^ 2) P := hmem.integrable_sq
  have hk_pos : 0 < (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) k)⁻¹ :=
    inv_pos.mpr (sampleStdDevRatioMomentFactor_pos hcard₁ hk_mean)
  have hcoef_pos :
      0 < (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) k)⁻¹ ^ 2 :=
    sq_pos_of_pos hk_pos
  have hbound : ∀ ω,
      ‖(sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) k)⁻¹ ^ 2 *
          (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
            unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ^ (2 * k)‖ ≤
        seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ^ 2 := by
    intro ω
    have hr_nn : 0 ≤ unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
        unbiasedSampleStdDev (fun j ↦ X₂ j ω) :=
      div_nonneg (unbiasedSampleStdDev_nonneg _) (unbiasedSampleStdDev_nonneg _)
    have hterm_le :
        (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) k)⁻¹ *
            (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
              unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ^ k ≤
          seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) := by
      rw [seriesScaleEstimator_apply]
      refine Finset.single_le_sum (f := fun j ↦
        (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) j)⁻¹ *
          (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
            unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ^ j) (fun j hj ↦ ?_)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
      rw [Finset.mem_range] at hj
      exact mul_nonneg
        (inv_nonneg.mpr (sampleStdDevRatioMomentFactor_pos hcard₁ (by omega)).le)
        (pow_nonneg hr_nn j)
    have hterm_nn :
        0 ≤ (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) k)⁻¹ *
          (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
            unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ^ k :=
      mul_nonneg hk_pos.le (pow_nonneg hr_nn k)
    have hsq_le :
        ((sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) k)⁻¹ *
            (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
              unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ^ k) ^ 2 ≤
          seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ^ 2 :=
      pow_le_pow_left₀ hterm_nn hterm_le 2
    have hmul_pow :
        (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) k)⁻¹ ^ 2 *
            (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
              unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ^ (2 * k) =
          ((sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) k)⁻¹ *
            (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
              unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ^ k) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
    rw [Real.norm_of_nonneg (by positivity), hmul_pow]
    exact hsq_le
  have hmeas_dom : AEStronglyMeasurable (fun ω ↦
      (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) k)⁻¹ ^ 2 *
        (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
          unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ^ (2 * k)) P :=
    (((aemeasurable_stdDevRatio_comp (fun i ↦ (hX₁ i).aemeasurable)
      (fun j ↦ (hX₂ j).aemeasurable)).pow_const (2 * k)).const_mul _).aestronglyMeasurable
  have hdom_int : Integrable (fun ω ↦
      (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) k)⁻¹ ^ 2 *
        (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
          unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ^ (2 * k)) P :=
    hsq_int.mono' hmeas_dom (ae_of_all _ hbound)
  have hunit : IsUnit
      ((sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) k)⁻¹ ^ 2) :=
    isUnit_iff_ne_zero.mpr hcoef_pos.ne'
  have hpow_int : Integrable (fun ω ↦
      (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
        unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ^ (2 * k)) P :=
    (integrable_const_mul_iff hunit _).mp hdom_int
  have hlt := (integrable_stdDevRatio_pow_iff hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂ (2 * k)).mp hpow_int
  omega

/-- Sharpness of `2 * k < n₂ - 1` for `Papers.arxiv_2512_08823.seriesChangepointEstimator`:
when `k + 1 < Fintype.card ι₂` and `Fintype.card ι₂ ≤ 2 * k + 1`, the estimator fails to be
square-integrable (`¬ MemLp ... 2 P`, hence `eVar = ⊤`). -/
theorem not_memLp_two_seriesChangepointEstimator_of_le_two_mul
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk_mean : k + 1 < Fintype.card ι₂) (hk_var : Fintype.card ι₂ ≤ 2 * k + 1) :
    ¬ MemLp (fun ω ↦ seriesChangepointEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) 2 P := by
  let _ : Nonempty ι₁ := Fintype.card_pos_iff.mp (by omega)
  let _ : Nonempty ι₂ := Fintype.card_pos_iff.mp (by omega)
  let _ : IsProbabilityMeasure P := hind₁.isProbabilityMeasure
  intro hmem
  have hm₂ := memLp_two_sampleMean_of_iIndepFun hσ₂ hind₂ hX₂
  have hprod_lp : MemLp (fun ω ↦
      (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) *
        seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) 2 P := by
    have heq : (fun ω ↦
        (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) *
          seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) =
        fun ω ↦ seriesChangepointEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) -
          sampleMean (fun j ↦ X₂ j ω) := by
      funext ω
      rw [seriesChangepointEstimator_apply]
      ring
    rw [heq]
    exact hmem.sub hm₂
  have hprod_sq_int : Integrable (fun ω ↦
      (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) ^ 2 *
        seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ^ 2) P := by
    have heq : (fun ω ↦
        (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) ^ 2 *
          seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ^ 2) =
        fun ω ↦
          ((sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) *
            seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) ^ 2 := by
      funext ω; ring
    rw [heq]
    exact hprod_lp.integrable_sq
  have hser_meas : Measurable (fun r : ℝ ↦
      ∑ j ∈ Finset.range (k + 1),
        (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) j)⁻¹ * r ^ j) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_id.pow_const j)
  have hind_sq : IndepFun
      (fun ω ↦ (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) ^ 2)
      (fun ω ↦ seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ^ 2) P := by
    have h1 := ((indepFun_twoSample_diffMeans_stdDevRatio hσ₁ hσ₂
      hind₁ hind₂ hind₁₂ hX₁ hX₂).comp measurable_id hser_meas).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    simpa only [Function.comp_def, id_eq, seriesScaleEstimator_apply] using h1
  have hm₁ := memLp_two_sampleMean_of_iIndepFun hσ₁ hind₁ hX₁
  have hdiff_sq_meas : AEStronglyMeasurable
      (fun ω ↦ (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) ^ 2) P :=
    ((hm₁.sub hm₂).aestronglyMeasurable.pow 2)
  have hser_aem := aemeasurable_seriesScaleEstimator_comp
    (fun i ↦ (hX₁ i).aemeasurable) (fun j ↦ (hX₂ j).aemeasurable) k
  have hnot_zero :
      ¬ (fun ω ↦ (sampleMean (fun i ↦ X₁ i ω) - sampleMean (fun j ↦ X₂ j ω)) ^ 2) =ᵐ[P] 0 := by
    intro hsq0
    apply not_ae_zero_twoSample_diffMeans hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂
    exact hsq0.mono fun _ h ↦ sq_eq_zero_iff.mp h
  have hser_sq_int : Integrable (fun ω ↦
      seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ^ 2) P :=
    hind_sq.integrable_right_of_integrable_op (· * ·) 1 one_ne_zero
      (fun x y ↦ by simp [eNorm_mul]) hprod_sq_int hdiff_sq_meas
      (hser_aem.pow_const 2).aestronglyMeasurable hnot_zero
  have hser_lp : MemLp
      (fun ω ↦ seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) 2 P :=
    (memLp_two_iff_integrable_sq hser_aem.aestronglyMeasurable).mpr hser_sq_int
  exact not_memLp_two_seriesScaleEstimator_of_le_two_mul hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂ hk_mean hk_var hser_lp

/-- Divergence of the extended-real variance (`eVar = ⊤`) of
`Papers.arxiv_2512_08823.seriesChangepointEstimator` when `k + 1 < Fintype.card ι₂` and
`Fintype.card ι₂ ≤ 2 * k + 1`. -/
theorem evariance_seriesChangepointEstimator_eq_top_of_le_two_mul
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk_mean : k + 1 < Fintype.card ι₂) (hk_var : Fintype.card ι₂ ≤ 2 * k + 1) :
    eVar[fun ω ↦ seriesChangepointEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω); P] = ⊤ := by
  let _ : IsProbabilityMeasure P := hind₁.isProbabilityMeasure
  have hmeas := (integral_seriesChangepointEstimator hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂ hk_mean).1.aestronglyMeasurable
  have hnot := not_memLp_two_seriesChangepointEstimator_of_le_two_mul hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂ hk_mean hk_var
  exact evariance_eq_top hmeas hnot

end SecondMomentAndVariance

/-! ### `Fin n₁`, `Fin n₂` specializations and concrete witness -/

section FinAndWitness

/-- `Fin n₁`, `Fin n₂` specialization of
`Papers.arxiv_2512_08823.not_integrable_pluginChangepointEstimator`. -/
theorem not_integrable_pluginChangepointEstimator_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂)
    {X₁ : Fin n₁ → Ω → ℝ} {X₂ : Fin n₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    ¬ Integrable (fun ω ↦ pluginChangepointEstimator (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) P :=
  not_integrable_pluginChangepointEstimator
    (by simpa [Fintype.card_fin] using hn₁) (by simpa [Fintype.card_fin] using hn₂)
    hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂

/-- `Fin n₁`, `Fin n₂` specialization of
`Papers.arxiv_2512_08823.integral_seriesChangepointEstimator`. -/
theorem integral_seriesChangepointEstimator_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂)
    {X₁ : Fin n₁ → Ω → ℝ} {X₂ : Fin n₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk : k + 1 < n₂) :
    Integrable (fun ω ↦ seriesChangepointEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) P ∧
      ∫ ω, seriesChangepointEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ∂P =
        μ₂ + (μ₁ - μ₂) * ∑ j ∈ Finset.range (k + 1), (σ₁ / σ₂) ^ j :=
  integral_seriesChangepointEstimator
    (by simpa [Fintype.card_fin] using hn₁) (by simpa [Fintype.card_fin] using hn₂)
    hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂ (by simpa [Fintype.card_fin] using hk)

/-- `Fin n₁`, `Fin n₂` specialization of
`Papers.arxiv_2512_08823.bias_seriesChangepointEstimator`. -/
theorem bias_seriesChangepointEstimator_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂)
    {X₁ : Fin n₁ → Ω → ℝ} {X₂ : Fin n₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk : k + 1 < n₂) :
    ∫ ω, seriesChangepointEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) ∂P -
        locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ =
      -((μ₁ - μ₂) * ((σ₁ / σ₂) ^ (k + 1) / (1 - σ₁ / σ₂))) :=
  bias_seriesChangepointEstimator
    (by simpa [Fintype.card_fin] using hn₁) (by simpa [Fintype.card_fin] using hn₂)
    hσ₁ hσ hind₁ hind₂ hind₁₂ hX₁ hX₂ (by simpa [Fintype.card_fin] using hk)

/-- `Fin n₁`, `Fin n₂` specialization of
`Papers.arxiv_2512_08823.memLp_two_seriesChangepointEstimator`. -/
theorem memLp_two_seriesChangepointEstimator_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂)
    {X₁ : Fin n₁ → Ω → ℝ} {X₂ : Fin n₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P)
    {k : ℕ} (hk : 2 * k + 1 < n₂) :
    MemLp (fun ω ↦ seriesChangepointEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω)) 2 P :=
  memLp_two_seriesChangepointEstimator
    (by simpa [Fintype.card_fin] using hn₁) (by simpa [Fintype.card_fin] using hn₂)
    hσ₁ hσ₂ hind₁ hind₂ hind₁₂ hX₁ hX₂ (by simpa [Fintype.card_fin] using hk)

/-- Concrete witness on `twoSampleNormalProdMeasure 2 5 0 1 1 2`:
1. The plug-in estimator `pluginChangepointEstimator` is not integrable.
2. For `k = 1` (`2 * 1 < 5 - 1`), `seriesChangepointEstimator 1` has exact expectation
   `1 - 3 / 2 = -1 / 2`, exact bias `+1 / 2` relative to `A = -1`, and finite variance (`MemLp 2`).
3. For `k = 2` (`2 < 5 - 1`, `5 ≤ 2 * 2 + 1`), `seriesChangepointEstimator 2` still has finite
   expectation `-3 / 4` (bias `+1 / 4`), yet infinite variance (`¬ MemLp 2`). -/
theorem two_five_seriesChangepointEstimator_witness :
    let P := twoSampleNormalProdMeasure 2 5 0 1 1 2;
    ¬ Integrable (fun ω : (Fin 2 → ℝ) × (Fin 5 → ℝ) ↦
        pluginChangepointEstimator ω.1 ω.2) P ∧
      ∫ ω : (Fin 2 → ℝ) × (Fin 5 → ℝ),
        seriesChangepointEstimator 1 ω.1 ω.2 ∂P = -(1 / 2 : ℝ) ∧
      (∫ ω : (Fin 2 → ℝ) × (Fin 5 → ℝ),
        seriesChangepointEstimator 1 ω.1 ω.2 ∂P) -
          locationScaleChangepoint 0 1 1 2 = 1 / 2 ∧
      MemLp (fun ω : (Fin 2 → ℝ) × (Fin 5 → ℝ) ↦
        seriesChangepointEstimator 1 ω.1 ω.2) 2 P ∧
      ∫ ω : (Fin 2 → ℝ) × (Fin 5 → ℝ),
        seriesChangepointEstimator 2 ω.1 ω.2 ∂P = -(3 / 4 : ℝ) ∧
      ¬ MemLp (fun ω : (Fin 2 → ℝ) × (Fin 5 → ℝ) ↦
        seriesChangepointEstimator 2 ω.1 ω.2) 2 P := by
  intro P
  have hi₁ := iIndepFun_fst_twoSampleNormalProdMeasure 2 5 0 1 1 2
  have hi₂ := iIndepFun_snd_twoSampleNormalProdMeasure 2 5 0 1 1 2
  have hi₁₂ := indepFun_fst_snd_twoSampleNormalProdMeasure 2 5 0 1 1 2
  have hx₁ := hasLaw_coord_fst_twoSampleNormalProdMeasure 2 5 0 1 1 2
  have hx₂ := hasLaw_coord_snd_twoSampleNormalProdMeasure 2 5 0 1 1 2
  have hplugin := not_integrable_pluginChangepointEstimator_fin
    (by decide : 1 < 2) (by decide : 1 < 5) one_pos (by norm_num : (0 : ℝ) < 2)
    hi₁ hi₂ hi₁₂ hx₁ hx₂
  have h1_int := integral_seriesChangepointEstimator_fin
    (by decide : 1 < 2) (by decide : 1 < 5) one_pos (by norm_num : (0 : ℝ) < 2)
    hi₁ hi₂ hi₁₂ hx₁ hx₂ (k := 1) (by decide)
  have h1_bias := bias_seriesChangepointEstimator_fin
    (by decide : 1 < 2) (by decide : 1 < 5) one_pos (by norm_num : (1 : ℝ) < 2)
    hi₁ hi₂ hi₁₂ hx₁ hx₂ (k := 1) (by decide)
  have h1_lp := memLp_two_seriesChangepointEstimator_fin
    (by decide : 1 < 2) (by decide : 1 < 5) one_pos (by norm_num : (0 : ℝ) < 2)
    hi₁ hi₂ hi₁₂ hx₁ hx₂ (k := 1) (by decide)
  have h2_int := integral_seriesChangepointEstimator_fin
    (by decide : 1 < 2) (by decide : 1 < 5) one_pos (by norm_num : (0 : ℝ) < 2)
    hi₁ hi₂ hi₁₂ hx₁ hx₂ (k := 2) (by decide)
  have h2_not_lp := not_memLp_two_seriesChangepointEstimator_of_le_two_mul
    (by simp [Fintype.card_fin])
    (by simp [Fintype.card_fin])
    one_pos (by norm_num : (0 : ℝ) < 2)
    hi₁ hi₂ hi₁₂ hx₁ hx₂ (k := 2)
    (by simp [Fintype.card_fin])
    (by simp [Fintype.card_fin])
  refine ⟨hplugin, ?_, ?_, h1_lp, ?_, h2_not_lp⟩
  · simpa [Finset.sum_range_succ] using
      h1_int.2.trans (by norm_num [Finset.sum_range_succ])
  · simpa using h1_bias.trans (by norm_num)
  · simpa [Finset.sum_range_succ] using
      h2_int.2.trans (by norm_num [Finset.sum_range_succ])

end FinAndWitness

end Papers.arxiv_2512_08823
