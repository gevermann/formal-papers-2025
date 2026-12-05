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

public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2512_08823.ChangepointEstimator
public import TauCeti.Probability.Quantile.Map

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Parametric Bootstrap Kernel, Confidence Intervals, Simulation Design, and Source Discrepancies

This module formalizes Section 4 (`\label{sec:sims}`, lines 162--273) and the compiled Appendices
A--C (lines 289--477) of Elena Kulinskaya and David C. Hoaglin, *"Point and interval estimators of
a changepoint in stochastical dominance between two distributions"* (`arXiv:2512.08823`,
`stoch_dominance.tex`), together with an end-to-end joint
non-vacuity witness and compiling counterexamples and repairs for verified source discrepancies:

1. **First simulation distributional reduction (`\label{sec:DesignSims}`, line 169)**: exact
   equality in distribution between `Papers.arxiv_2512_08823.pluginScaleFactor` /
   `Papers.arxiv_2512_08823.seriesScaleEstimator` under normal samples and the pushforwards
   `Papers.arxiv_2512_08823.simPluginScale` / `Papers.arxiv_2512_08823.simSeriesScale` of
   `fisherSnedecorMeasure (n₁ - 1) (n₂ - 1)`.
2. **Joint summary law (line 178) and parametric bootstrap Markov kernel (lines 162, 180)**:
   `Papers.arxiv_2512_08823.twoSampleSummaryLaw` verified via Cochran's theorem, the Markov
   kernels `Papers.arxiv_2512_08823.parametricBootstrapSummaryKernel` and
   `Papers.arxiv_2512_08823.parametricBootstrapChangepointKernel`, and exact location-shift and
   positive-scale equivariance of the bootstrap law and its quantiles under
   `(μ₁, μ₂) ↦ (μ₁ + c, μ₂ + c)` and `(μᵢ, σᵢ²) ↦ (c * μᵢ, c² * σᵢ²)` (justifying lines 176,
   264, 268).
3. **Bootstrap quantile confidence intervals, coverage, and relative half-widths
   (lines 180, 260--266, 429)**: `Papers.arxiv_2512_08823.bootstrapQuantile`,
   `Papers.arxiv_2512_08823.bootstrapConfInterval` (nonempty and nominal `1 - β` coverage
   lower bound for `0 < β < 1`, location-shift and positive-scale equivariance, and invariant
   bootstrap coverage probability), `Papers.arxiv_2512_08823.bootstrapLeftRelWidth`
   (`\hat{W}_{left}`), and `Papers.arxiv_2512_08823.bootstrapRightRelWidth` (`\hat{W}_{right}`).
4. **Simulation design grid, `k_max = min (n - 2) 500`, and Table 1 bounds (lines 174, 185--208,
   264, 268)**: `Papers.arxiv_2512_08823.simKMax` (verifying `simKMax n < n - 1` yet
   `n ≤ 2 * simKMax n + 1` on Table 1 sample sizes), `Papers.arxiv_2512_08823.simChangepoint`
   (`σ_C`-invariance at fixed `(μ_C, Δ, α)` and exact range bounds for `α = 0.3` and `α = 0.9`),
   and the `480`-tuple Table 1 design grid.
5. **Joint intended-domain witness and compiled-source discrepancy counterexamples**:
   - End-to-end joint witness linking Sections 2, 3, and 4 on genuine normal distributions.
   - Disproof and split repair for the unguarded z-score equivalence in the proof of Lemma 1
     (lines 120--121).
   - Non-integrability counterexample for `k_max = max (n - 2) 500` at `n = 20` in Appendices A and
     B (lines 305, 370) alongside the repaired `k_max = min (n - 2) 500` theorem.
   - Exact Table 1 parameter-grid cardinality (`480 ≠ 600` at line 182).

Empirical Monte Carlo output numbers and figures reported from R simulations in Section 4.2 and
Appendices A--C are outside theorem-proving scope and are not simulated inside Lean.

## Main declarations

- `Papers.arxiv_2512_08823.simPluginScale`, `Papers.arxiv_2512_08823.simSeriesScale`,
  `Papers.arxiv_2512_08823.hasLaw_pluginScaleFactor_eq_map_fisherSnedecor`,
  `Papers.arxiv_2512_08823.hasLaw_seriesScaleEstimator_eq_map_fisherSnedecor`.
- `Papers.arxiv_2512_08823.singleSummaryLaw`, `Papers.arxiv_2512_08823.twoSampleSummaryLaw`,
  `Papers.arxiv_2512_08823.hasLaw_twoSample_summaries`,
  `Papers.arxiv_2512_08823.singleBootstrapMeanKernel`,
  `Papers.arxiv_2512_08823.singleBootstrapVarKernel`,
  `Papers.arxiv_2512_08823.parametricBootstrapSummaryKernel`,
  `Papers.arxiv_2512_08823.summarySeriesChangepoint`,
  `Papers.arxiv_2512_08823.summarySeriesChangepoint_add_const`,
  `Papers.arxiv_2512_08823.summarySeriesChangepoint_const_mul`,
  `Papers.arxiv_2512_08823.parametricBootstrapChangepointKernel`,
  `Papers.arxiv_2512_08823.parametricBootstrapChangepointKernel_add_const`,
  `Papers.arxiv_2512_08823.parametricBootstrapChangepointKernel_const_mul`.
- `Papers.arxiv_2512_08823.bootstrapQuantile`, `Papers.arxiv_2512_08823.bootstrapConfInterval`,
  `Papers.arxiv_2512_08823.mem_bootstrapConfInterval_iff`,
  `Papers.arxiv_2512_08823.bootstrapQuantile_add_const`,
  `Papers.arxiv_2512_08823.bootstrapQuantile_const_mul`,
  `Papers.arxiv_2512_08823.bootstrapConfInterval_nonempty`,
  `Papers.arxiv_2512_08823.bootstrapConfInterval_width_add_const`,
  `Papers.arxiv_2512_08823.bootstrapConfInterval_width_const_mul`,
  `Papers.arxiv_2512_08823.mem_bootstrapConfInterval_add_const`,
  `Papers.arxiv_2512_08823.mem_bootstrapConfInterval_const_mul`,
  `Papers.arxiv_2512_08823.one_sub_le_measureReal_bootstrapConfInterval`,
  `Papers.arxiv_2512_08823.measureReal_bootstrapConfInterval_add_const`,
  `Papers.arxiv_2512_08823.measureReal_bootstrapConfInterval_const_mul`.
- `Papers.arxiv_2512_08823.bootstrapLeftRelWidth`,
  `Papers.arxiv_2512_08823.bootstrapRightRelWidth`,
  `Papers.arxiv_2512_08823.bootstrapLeftRelWidth_const_mul`,
  `Papers.arxiv_2512_08823.bootstrapRightRelWidth_const_mul`,
  `Papers.arxiv_2512_08823.bootstrapLeftRelWidth_nonneg`,
  `Papers.arxiv_2512_08823.bootstrapRightRelWidth_nonneg`,
  `Papers.arxiv_2512_08823.bootstrapLeftRelWidth_add_rightRelWidth`,
  `Papers.arxiv_2512_08823.bootstrapRightRelWidth_sub_leftRelWidth`,
  `Papers.arxiv_2512_08823.bootstrapLeftRelWidth_lt_rightRelWidth_iff`,
  `Papers.arxiv_2512_08823.bootstrapRightRelWidth_lt_leftRelWidth_iff`.
- `Papers.arxiv_2512_08823.simKMax`, `Papers.arxiv_2512_08823.simKMax_add_one_lt`,
  `Papers.arxiv_2512_08823.simKMax_two_mul_ge`, `Papers.arxiv_2512_08823.simChangepoint`,
  `Papers.arxiv_2512_08823.locationScaleChangepoint_sim_eq`,
  `Papers.arxiv_2512_08823.simChangepoint_alpha_point_three_bounds`,
  `Papers.arxiv_2512_08823.simChangepoint_alpha_point_nine_bounds`,
  `Papers.arxiv_2512_08823.table1CombinationCount_eq`.
- `Papers.arxiv_2512_08823.joint_intended_domain_witness`,
  `Papers.arxiv_2512_08823.erratum_lemma1_proof_zscore_counterexample`,
  `Papers.arxiv_2512_08823.erratum_lemma1_proof_repair`,
  `Papers.arxiv_2512_08823.erratum_appendix_kmax_nonintegrable_counterexample`,
  `Papers.arxiv_2512_08823.erratum_appendix_kmax_repair`,
  `Papers.arxiv_2512_08823.erratum_table1_count_mismatch`.

## Source correspondence

Corresponds to `stoch_dominance.tex`, Section 4 and Appendices A--C:
- Line 169: `Papers.arxiv_2512_08823.simPluginScale`, `Papers.arxiv_2512_08823.simSeriesScale`,
  `Papers.arxiv_2512_08823.hasLaw_pluginScaleFactor_eq_map_fisherSnedecor`,
  `Papers.arxiv_2512_08823.hasLaw_seriesScaleEstimator_eq_map_fisherSnedecor`.
- Line 174: `Papers.arxiv_2512_08823.simKMax`, `Papers.arxiv_2512_08823.simKMax_add_one_lt`,
  `Papers.arxiv_2512_08823.simKMax_two_mul_ge`.
- Lines 176, 268 (`μ_C` shift & `σ_C` scale invariance):
  `Papers.arxiv_2512_08823.parametricBootstrapChangepointKernel_add_const`,
  `Papers.arxiv_2512_08823.parametricBootstrapChangepointKernel_const_mul`,
  `Papers.arxiv_2512_08823.bootstrapQuantile_add_const`,
  `Papers.arxiv_2512_08823.bootstrapQuantile_const_mul`,
  `Papers.arxiv_2512_08823.measureReal_bootstrapConfInterval_add_const`,
  `Papers.arxiv_2512_08823.measureReal_bootstrapConfInterval_const_mul`,
  `Papers.arxiv_2512_08823.locationScaleChangepoint_sim_eq`.
- Lines 162, 178, 180 (summary law, bootstrap kernels, CIs, coverage):
  `Papers.arxiv_2512_08823.twoSampleSummaryLaw`,
  `Papers.arxiv_2512_08823.hasLaw_twoSample_summaries`,
  `Papers.arxiv_2512_08823.parametricBootstrapSummaryKernel`,
  `Papers.arxiv_2512_08823.parametricBootstrapChangepointKernel`,
  `Papers.arxiv_2512_08823.bootstrapQuantile`, `Papers.arxiv_2512_08823.bootstrapConfInterval`,
  `Papers.arxiv_2512_08823.one_sub_le_measureReal_bootstrapConfInterval`.
- Table 1 (`\label{tab:design1}`, lines 182, 185--208) and line 264:
  `Papers.arxiv_2512_08823.table1CombinationCount_eq`,
  `Papers.arxiv_2512_08823.simChangepoint_alpha_point_three_bounds`,
  `Papers.arxiv_2512_08823.simChangepoint_alpha_point_nine_bounds`.
- Lines 258--270, 429 (`\hat{W}_{left}`, `\hat{W}_{right}`, scaling, skewness):
  `Papers.arxiv_2512_08823.bootstrapLeftRelWidth`,
  `Papers.arxiv_2512_08823.bootstrapRightRelWidth`,
  `Papers.arxiv_2512_08823.bootstrapLeftRelWidth_const_mul`,
  `Papers.arxiv_2512_08823.bootstrapRightRelWidth_const_mul`,
  `Papers.arxiv_2512_08823.bootstrapLeftRelWidth_lt_rightRelWidth_iff`.
- Errata (lines 120--121, 182, 305, 370):
  `Papers.arxiv_2512_08823.erratum_lemma1_proof_zscore_counterexample`,
  `Papers.arxiv_2512_08823.erratum_lemma1_proof_repair`,
  `Papers.arxiv_2512_08823.erratum_appendix_kmax_nonintegrable_counterexample`,
  `Papers.arxiv_2512_08823.erratum_appendix_kmax_repair`,
  `Papers.arxiv_2512_08823.erratum_table1_count_mismatch`.

## Formalization Notes

- Compiled source lines 120--121 (Lemma 1 proof), 182 vs Table 1 (lines 195--204), and 305/370
  (Appendices A--B) have verified discrepancies formalized below and documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08823

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2512_08823

/-! ### First simulation F-distribution reduction -/

section SimReduction

/-- Scale-factor simulation map `f ↦ (1 - √(α ^ 2 * f))⁻¹` for `F ~ F(n₁ - 1, n₂ - 1)`. -/
def simPluginScale (α f : ℝ) : ℝ :=
  (1 - √(α ^ 2 * f))⁻¹

/-- Function-level unfolding of `Papers.arxiv_2512_08823.simPluginScale`. -/
theorem simPluginScale_def :
    simPluginScale = fun α f ↦ (1 - √(α ^ 2 * f))⁻¹ := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.simPluginScale`. -/
@[simp, grind =]
theorem simPluginScale_apply (α f : ℝ) :
    simPluginScale α f = (1 - √(α ^ 2 * f))⁻¹ := (rfl)

/-- For `0 ≤ α` and any `f : ℝ`, `simPluginScale α f` equals `(1 - α * √f)⁻¹`. -/
theorem simPluginScale_eq_of_nonneg {α : ℝ} (hα : 0 ≤ α) (f : ℝ) :
    simPluginScale α f = (1 - α * √f)⁻¹ := by
  rw [simPluginScale_apply, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]

/-- Truncated series scale-factor simulation map
`f ↦ ∑_{j=0}^k M_{j/2}(F_{n₁ - 1, n₂ - 1})⁻¹ * (α * √f) ^ j`. -/
def simSeriesScale (k n₁ n₂ : ℕ) (α f : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (sampleStdDevRatioMomentFactor n₁ n₂ j)⁻¹ * (α * √f) ^ j

/-- Function-level unfolding of `Papers.arxiv_2512_08823.simSeriesScale`. -/
theorem simSeriesScale_def (k n₁ n₂ : ℕ) :
    simSeriesScale k n₁ n₂ = fun α f ↦
      ∑ j ∈ Finset.range (k + 1),
        (sampleStdDevRatioMomentFactor n₁ n₂ j)⁻¹ * (α * √f) ^ j := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.simSeriesScale`. -/
@[simp, grind =]
theorem simSeriesScale_apply (k n₁ n₂ : ℕ) (α f : ℝ) :
    simSeriesScale k n₁ n₂ α f =
      ∑ j ∈ Finset.range (k + 1),
        (sampleStdDevRatioMomentFactor n₁ n₂ j)⁻¹ * (α * √f) ^ j := (rfl)

private lemma hasLaw_stdDevRatio_eq_map_fisherSnedecor
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    HasLaw
      (fun ω ↦ unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω))
      ((fisherSnedecorMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)).map
        fun f ↦ (σ₁ / σ₂) * √f) P := by
  have hsq := hasLaw_twoSample_stdDevRatio_sq hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂
  have hsqrt := (hasLaw_map Real.continuous_sqrt.measurable.aemeasurable).fun_comp hsq
  have hae : (fun ω ↦ √(((unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
      unbiasedSampleStdDev (fun j ↦ X₂ j ω)) ^ 2))) =
      fun ω ↦ unbiasedSampleStdDev (fun i ↦ X₁ i ω) / unbiasedSampleStdDev (fun j ↦ X₂ j ω) := by
    funext ω
    exact Real.sqrt_sq (div_nonneg (unbiasedSampleStdDev_nonneg _) (unbiasedSampleStdDev_nonneg _))
  refine ⟨hae ▸ hsqrt.aemeasurable, ?_⟩
  rw [← hae, hsqrt.map_eq, Measure.map_map Real.continuous_sqrt.measurable (by fun_prop)]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_Ioi_fisherSnedecorMeasure
    ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)] with f _hf
  simp only [Function.comp_apply]
  rw [← div_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hσ₁ hσ₂).le]

/-- Exact distributional equivalence showing that `pluginScaleFactor X₁ X₂` has the same law as
`simPluginScale (σ₁ / σ₂) F` for `F ~ F(n₁ - 1, n₂ - 1)`. -/
theorem hasLaw_pluginScaleFactor_eq_map_fisherSnedecor
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    HasLaw (fun ω ↦ pluginScaleFactor (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω))
      ((fisherSnedecorMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)).map
        (simPluginScale (σ₁ / σ₂))) P := by
  have hr := hasLaw_stdDevRatio_eq_map_fisherSnedecor hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂
  have hm : Measurable (fun r : ℝ ↦ (1 - r)⁻¹) := (measurable_one.sub measurable_id).inv
  have hcomp := (hasLaw_map hm.aemeasurable).fun_comp hr
  have heq : (fun ω ↦ (1 - unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
      unbiasedSampleStdDev (fun j ↦ X₂ j ω))⁻¹) =
      fun ω ↦ pluginScaleFactor (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) := by
    funext ω
    rw [pluginScaleFactor_apply]
  refine ⟨heq ▸ hcomp.aemeasurable, ?_⟩
  rw [← heq, hcomp.map_eq, Measure.map_map hm (by fun_prop)]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_Ioi_fisherSnedecorMeasure
    ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)] with f _hf
  simp only [Function.comp_apply]
  rw [simPluginScale_eq_of_nonneg (div_pos hσ₁ hσ₂).le f]

/-- Exact distributional equivalence showing that `seriesScaleEstimator k X₁ X₂` has the same law
as `simSeriesScale k n₁ n₂ (σ₁ / σ₂) F` for `F ~ F(n₁ - 1, n₂ - 1)`. -/
theorem hasLaw_seriesScaleEstimator_eq_map_fisherSnedecor
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) (k : ℕ) :
    HasLaw (fun ω ↦ seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω))
      ((fisherSnedecorMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)).map
        (simSeriesScale k (Fintype.card ι₁) (Fintype.card ι₂) (σ₁ / σ₂))) P := by
  have hr := hasLaw_stdDevRatio_eq_map_fisherSnedecor hcard₁ hcard₂ hσ₁ hσ₂
    hind₁ hind₂ hind₁₂ hX₁ hX₂
  let g : ℝ → ℝ := fun r ↦
    ∑ j ∈ Finset.range (k + 1),
      (sampleStdDevRatioMomentFactor (Fintype.card ι₁) (Fintype.card ι₂) j)⁻¹ * r ^ j
  have hg : Measurable g :=
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_id.pow_const j)
  have hcomp := (hasLaw_map hg.aemeasurable).fun_comp hr
  have heq : (fun ω ↦ g (unbiasedSampleStdDev (fun i ↦ X₁ i ω) /
      unbiasedSampleStdDev (fun j ↦ X₂ j ω))) =
      fun ω ↦ seriesScaleEstimator k (fun i ↦ X₁ i ω) (fun j ↦ X₂ j ω) := by
    funext ω
    rw [seriesScaleEstimator_apply]
  refine ⟨heq ▸ hcomp.aemeasurable, ?_⟩
  rw [← heq, hcomp.map_eq, Measure.map_map hg (by fun_prop)]
  rfl

end SimReduction

/-! ### Two-sample summary law and parametric bootstrap Markov kernel -/

section BootstrapKernel

/-- Single-group normal-mean and scaled-chi-squared-variance summary measure
`N(μ, v / n) ⊗ ((v / (n - 1)) * χ²_{n - 1})`. -/
def singleSummaryLaw (n : ℕ) (μ v : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal μ (Real.toNNReal (v / n))).prod
    ((chiSquaredMeasure (max 0 ((n : ℝ) - 1))).map fun c ↦ (v / ((n : ℝ) - 1)) * c)

/-- Unfolding of `Papers.arxiv_2512_08823.singleSummaryLaw`. -/
theorem singleSummaryLaw_def (n : ℕ) (μ v : ℝ) :
    singleSummaryLaw n μ v =
      (gaussianReal μ (Real.toNNReal (v / n))).prod
        ((chiSquaredMeasure (max 0 ((n : ℝ) - 1))).map fun c ↦ (v / ((n : ℝ) - 1)) * c) := (rfl)

/-- `singleSummaryLaw n μ v` is unconditionally a probability measure. -/
scoped instance instIsProbabilityMeasureSingleSummaryLaw (n : ℕ) (μ v : ℝ) :
    IsProbabilityMeasure (singleSummaryLaw n μ v) := by
  rw [singleSummaryLaw_def]
  let _ : IsProbabilityMeasure (chiSquaredMeasure (max 0 ((n : ℝ) - 1))) :=
    isProbabilityMeasure_chiSquaredMeasure (le_max_left 0 _)
  infer_instance

/-- Joint four-statistic summary law `((X̄₁, s₁²), (X̄₂, s₂²))` of two independent normal-sample
means and unbiased variances. -/
def twoSampleSummaryLaw (n₁ n₂ : ℕ) (μ₁ v₁ μ₂ v₂ : ℝ) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (singleSummaryLaw n₁ μ₁ v₁).prod (singleSummaryLaw n₂ μ₂ v₂)

/-- Unfolding of `Papers.arxiv_2512_08823.twoSampleSummaryLaw`. -/
theorem twoSampleSummaryLaw_def (n₁ n₂ : ℕ) (μ₁ v₁ μ₂ v₂ : ℝ) :
    twoSampleSummaryLaw n₁ n₂ μ₁ v₁ μ₂ v₂ =
      (singleSummaryLaw n₁ μ₁ v₁).prod (singleSummaryLaw n₂ μ₂ v₂) := (rfl)

/-- `twoSampleSummaryLaw n₁ n₂ μ₁ v₁ μ₂ v₂` is unconditionally a probability measure. -/
scoped instance instIsProbabilityMeasureTwoSampleSummaryLaw (n₁ n₂ : ℕ) (μ₁ v₁ μ₂ v₂ : ℝ) :
    IsProbabilityMeasure (twoSampleSummaryLaw n₁ n₂ μ₁ v₁ μ₂ v₂) := by
  rw [twoSampleSummaryLaw_def]
  infer_instance

private lemma hasLaw_single_summary {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    (hc : 1 < Fintype.card ι) {X : ι → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ) (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ (sampleMean (fun i ↦ X i ω), unbiasedSampleVariance (fun i ↦ X i ω)))
      (singleSummaryLaw (Fintype.card ι) μ (σ ^ 2)) P := by
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hm := hasLaw_sampleMean_of_iIndepFun hσ hind hX
  have hv := hasLaw_unbiasedSampleVariance_div_sq hc hσ hind hX
  have hv_law0 := (hasLaw_map (measurable_const_mul (σ ^ 2)).aemeasurable).fun_comp hv
  have hv_eq : (fun ω ↦ σ ^ 2 * (unbiasedSampleVariance (fun i ↦ X i ω) / σ ^ 2)) =
      fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω) := by
    funext ω
    field_simp [hσ.ne']
  have hv_law : HasLaw (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω))
      ((chiSquaredMeasure (max 0 ((Fintype.card ι : ℝ) - 1))).map
        fun c ↦ (σ ^ 2 / ((Fintype.card ι : ℝ) - 1)) * c) P := by
    refine ⟨aemeasurable_unbiasedSampleVariance_comp fun i ↦ (hX i).aemeasurable, ?_⟩
    have hmax : max 0 ((Fintype.card ι : ℝ) - 1) = (Fintype.card ι : ℝ) - 1 :=
      max_eq_right (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ Fintype.card ι by omega)))
    rw [← hv_eq, hv_law0.map_eq, hmax,
      Measure.map_map (measurable_const_mul (σ ^ 2))
        (by fun_prop : Measurable fun y : ℝ ↦ y / ((Fintype.card ι : ℝ) - 1))]
    refine Measure.map_congr (ae_of_all _ fun c ↦ ?_)
    simp only [Function.comp_apply]
    ring
  have hm_law : HasLaw (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (gaussianReal μ (Real.toNNReal (σ ^ 2 / (Fintype.card ι : ℝ)))) P := by
    have hnn : Real.toNNReal (σ ^ 2 / (Fintype.card ι : ℝ)) =
        ⟨σ ^ 2 / (Fintype.card ι : ℝ), by positivity⟩ :=
      Real.toNNReal_of_nonneg (by positivity)
    rwa [hnn]
  exact (indepFun_sampleMean_unbiasedSampleVariance hσ hind hX).hasLaw_prod hm_law hv_law

/-- For independent normal samples `X₁, X₂`, the summary 4-tuple
`((X̄₁, s₁²), (X̄₂, s₂²))` has law
`twoSampleSummaryLaw (card ι₁) (card ι₂) μ₁ (σ₁ ^ 2) μ₂ (σ₂ ^ 2)`. -/
theorem hasLaw_twoSample_summaries
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}
    {X₁ : ι₁ → Ω → ℝ} {X₂ : ι₂ → Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hcard₁ : 1 < Fintype.card ι₁) (hcard₂ : 1 < Fintype.card ι₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hind₁ : iIndepFun X₁ P) (hind₂ : iIndepFun X₂ P)
    (hind₁₂ : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) P)
    (hX₁ : ∀ i, HasLaw (X₁ i) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hX₂ : ∀ j, HasLaw (X₂ j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    HasLaw
      (fun ω ↦
        ((sampleMean (fun i ↦ X₁ i ω), unbiasedSampleVariance (fun i ↦ X₁ i ω)),
         (sampleMean (fun j ↦ X₂ j ω), unbiasedSampleVariance (fun j ↦ X₂ j ω))))
      (twoSampleSummaryLaw (Fintype.card ι₁) (Fintype.card ι₂) μ₁ (σ₁ ^ 2) μ₂ (σ₂ ^ 2)) P := by
  let _ : IsProbabilityMeasure P := hind₁.isProbabilityMeasure
  have h1 := hasLaw_single_summary hcard₁ hσ₁ hind₁ hX₁
  have h2 := hasLaw_single_summary hcard₂ hσ₂ hind₂ hX₂
  have hmean₁ : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hmean₂ : Measurable (sampleMean : (ι₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hm1 : Measurable (fun x : ι₁ → ℝ ↦ (sampleMean x, unbiasedSampleVariance x)) :=
    hmean₁.prodMk measurable_unbiasedSampleVariance
  have hm2 : Measurable (fun y : ι₂ → ℝ ↦ (sampleMean y, unbiasedSampleVariance y)) :=
    hmean₂.prodMk measurable_unbiasedSampleVariance
  exact (hind₁₂.comp hm1 hm2).hasLaw_prod h1 h2

/-- Single-group parametric bootstrap mean kernel sampling `X̄* ~ N(μ, v / n)` from `(μ, v)`. -/
def singleBootstrapMeanKernel (n : ℕ) : Kernel (ℝ × ℝ) ℝ where
  toFun p := gaussianReal p.1 (Real.toNNReal (p.2 / n))
  measurable' :=
    measurable_gaussianReal.comp
      (measurable_fst.prodMk ((measurable_snd.div_const (n : ℝ)).real_toNNReal))

/-- Function-level unfolding of `Papers.arxiv_2512_08823.singleBootstrapMeanKernel`. -/
theorem singleBootstrapMeanKernel_def (n : ℕ) :
    ⇑(singleBootstrapMeanKernel n) =
      fun p : ℝ × ℝ ↦ gaussianReal p.1 (Real.toNNReal (p.2 / n)) := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.singleBootstrapMeanKernel`. -/
@[simp, grind =]
theorem singleBootstrapMeanKernel_apply (n : ℕ) (p : ℝ × ℝ) :
    singleBootstrapMeanKernel n p = gaussianReal p.1 (Real.toNNReal (p.2 / n)) := (rfl)

/-- `singleBootstrapMeanKernel n` is a Markov kernel. -/
scoped instance instIsMarkovKernelSingleBootstrapMeanKernel (n : ℕ) :
    IsMarkovKernel (singleBootstrapMeanKernel n) :=
  ⟨fun p ↦ by
    change IsProbabilityMeasure (gaussianReal p.1 (Real.toNNReal (p.2 / n)))
    infer_instance⟩

/-- Single-group parametric bootstrap variance kernel sampling
`s*² ~ (v / (n - 1)) * χ²_{n - 1}` from `(μ, v)`. -/
def singleBootstrapVarKernel (n : ℕ) : Kernel (ℝ × ℝ) ℝ where
  toFun p := (chiSquaredMeasure (max 0 ((n : ℝ) - 1))).map fun c ↦ (p.2 / ((n : ℝ) - 1)) * c
  measurable' := by
    let χ₀ : ProbabilityMeasure ℝ :=
      ⟨chiSquaredMeasure (max 0 ((n : ℝ) - 1)),
        isProbabilityMeasure_chiSquaredMeasure (le_max_left 0 _)⟩
    have heq : (fun p : ℝ × ℝ ↦
        (chiSquaredMeasure (max 0 ((n : ℝ) - 1))).map fun c ↦ (p.2 / ((n : ℝ) - 1)) * c) =
        fun p : ℝ × ℝ ↦
          (χ₀ : Measure ℝ).map fun c ↦ 0 + (p.2 / ((n : ℝ) - 1)) * c := by
      funext p
      simp only [χ₀, ProbabilityMeasure.coe_mk, zero_add]
    rw [heq]
    exact measurable_map_affine.comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_snd.div_const ((n : ℝ) - 1))))

/-- Function-level unfolding of `Papers.arxiv_2512_08823.singleBootstrapVarKernel`. -/
theorem singleBootstrapVarKernel_def (n : ℕ) :
    ⇑(singleBootstrapVarKernel n) = fun p : ℝ × ℝ ↦
      (chiSquaredMeasure (max 0 ((n : ℝ) - 1))).map fun c ↦ (p.2 / ((n : ℝ) - 1)) * c := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.singleBootstrapVarKernel`. -/
@[simp, grind =]
theorem singleBootstrapVarKernel_apply (n : ℕ) (p : ℝ × ℝ) :
    singleBootstrapVarKernel n p =
      (chiSquaredMeasure (max 0 ((n : ℝ) - 1))).map fun c ↦ (p.2 / ((n : ℝ) - 1)) * c := (rfl)

/-- `singleBootstrapVarKernel n` is a Markov kernel. -/
scoped instance instIsMarkovKernelSingleBootstrapVarKernel (n : ℕ) :
    IsMarkovKernel (singleBootstrapVarKernel n) :=
  ⟨fun p ↦ by
    change IsProbabilityMeasure
      ((chiSquaredMeasure (max 0 ((n : ℝ) - 1))).map fun c ↦ (p.2 / ((n : ℝ) - 1)) * c)
    let _ : IsProbabilityMeasure (chiSquaredMeasure (max 0 ((n : ℝ) - 1))) :=
      isProbabilityMeasure_chiSquaredMeasure (le_max_left 0 _)
    infer_instance⟩

/-- Markov kernel generating parametric bootstrap `(X̄₁*, s₁*²), (X̄₂*, s₂*²)` summary tuples
from realized estimates `((X̄₁, s₁²), (X̄₂, s₂²))`. -/
def parametricBootstrapSummaryKernel (n₁ n₂ : ℕ) :
    Kernel ((ℝ × ℝ) × (ℝ × ℝ)) ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (singleBootstrapMeanKernel n₁ ×ₖ singleBootstrapVarKernel n₁) ∥ₖ
    (singleBootstrapMeanKernel n₂ ×ₖ singleBootstrapVarKernel n₂)

/-- Function-level unfolding of `Papers.arxiv_2512_08823.parametricBootstrapSummaryKernel`. -/
theorem parametricBootstrapSummaryKernel_def (n₁ n₂ : ℕ) :
    parametricBootstrapSummaryKernel n₁ n₂ =
      (singleBootstrapMeanKernel n₁ ×ₖ singleBootstrapVarKernel n₁) ∥ₖ
        (singleBootstrapMeanKernel n₂ ×ₖ singleBootstrapVarKernel n₂) := (rfl)

/-- `parametricBootstrapSummaryKernel n₁ n₂` is a Markov kernel. -/
scoped instance instIsMarkovKernelParametricBootstrapSummaryKernel (n₁ n₂ : ℕ) :
    IsMarkovKernel (parametricBootstrapSummaryKernel n₁ n₂) := by
  rw [parametricBootstrapSummaryKernel_def]
  infer_instance

/-- Evaluation of `Papers.arxiv_2512_08823.parametricBootstrapSummaryKernel` equals
`Papers.arxiv_2512_08823.twoSampleSummaryLaw`. -/
@[simp, grind =]
theorem parametricBootstrapSummaryKernel_apply (n₁ n₂ : ℕ) (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    parametricBootstrapSummaryKernel n₁ n₂ θ =
      twoSampleSummaryLaw n₁ n₂ θ.1.1 θ.1.2 θ.2.1 θ.2.2 := by
  simp only [parametricBootstrapSummaryKernel_def, Kernel.parallelComp_apply, Kernel.prod_apply,
    twoSampleSummaryLaw_def, singleSummaryLaw_def, singleBootstrapMeanKernel_apply,
    singleBootstrapVarKernel_apply]

/-- Series changepoint functional `\hat{A}_k` evaluated directly on a 4-tuple of sample means and
variances `((X̄₁, s₁²), (X̄₂, s₂²))`. -/
def summarySeriesChangepoint (k n₁ n₂ : ℕ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  z.2.1 + (z.1.1 - z.2.1) * ∑ j ∈ Finset.range (k + 1),
    (sampleStdDevRatioMomentFactor n₁ n₂ j)⁻¹ * (√(z.1.2 / z.2.2)) ^ j

/-- Function-level unfolding of `Papers.arxiv_2512_08823.summarySeriesChangepoint`. -/
theorem summarySeriesChangepoint_def (k n₁ n₂ : ℕ) :
    summarySeriesChangepoint k n₁ n₂ = fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      z.2.1 + (z.1.1 - z.2.1) * ∑ j ∈ Finset.range (k + 1),
        (sampleStdDevRatioMomentFactor n₁ n₂ j)⁻¹ * (√(z.1.2 / z.2.2)) ^ j := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.summarySeriesChangepoint`. -/
@[simp, grind =]
theorem summarySeriesChangepoint_apply (k n₁ n₂ : ℕ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    summarySeriesChangepoint k n₁ n₂ z =
      z.2.1 + (z.1.1 - z.2.1) * ∑ j ∈ Finset.range (k + 1),
        (sampleStdDevRatioMomentFactor n₁ n₂ j)⁻¹ * (√(z.1.2 / z.2.2)) ^ j := (rfl)

/-- Measurability of `Papers.arxiv_2512_08823.summarySeriesChangepoint`. -/
@[fun_prop]
theorem measurable_summarySeriesChangepoint (k n₁ n₂ : ℕ) :
    Measurable (summarySeriesChangepoint k n₁ n₂) := by
  rw [summarySeriesChangepoint_def]
  fun_prop

/-- Evaluating `Papers.arxiv_2512_08823.summarySeriesChangepoint` on raw sample means and
variances recovers `Papers.arxiv_2512_08823.seriesChangepointEstimator`. -/
theorem summarySeriesChangepoint_eq_seriesChangepointEstimator
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (k : ℕ) (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    summarySeriesChangepoint k (Fintype.card ι₁) (Fintype.card ι₂)
        ((sampleMean x₁, unbiasedSampleVariance x₁),
         (sampleMean x₂, unbiasedSampleVariance x₂)) =
      seriesChangepointEstimator k x₁ x₂ := by
  rw [summarySeriesChangepoint_apply, seriesChangepointEstimator_apply, seriesScaleEstimator_apply]
  have hsqrt : √(unbiasedSampleVariance x₁ / unbiasedSampleVariance x₂) =
      unbiasedSampleStdDev x₁ / unbiasedSampleStdDev x₂ := by
    rw [Real.sqrt_div (unbiasedSampleVariance_nonneg x₁), unbiasedSampleStdDev_def,
      unbiasedSampleStdDev_def]
  simp_rw [hsqrt]

/-- Translation equivariance of `Papers.arxiv_2512_08823.summarySeriesChangepoint`. -/
theorem summarySeriesChangepoint_add_const (k n₁ n₂ : ℕ) (z : (ℝ × ℝ) × (ℝ × ℝ)) (c : ℝ) :
    summarySeriesChangepoint k n₁ n₂ ((z.1.1 + c, z.1.2), (z.2.1 + c, z.2.2)) =
      summarySeriesChangepoint k n₁ n₂ z + c := by
  simp only [summarySeriesChangepoint_apply]
  ring

/-- Nonzero scaling equivariance of `Papers.arxiv_2512_08823.summarySeriesChangepoint` when
sample means scale by `c` and sample variances scale by `c ^ 2`. -/
theorem summarySeriesChangepoint_const_mul (k n₁ n₂ : ℕ) (z : (ℝ × ℝ) × (ℝ × ℝ))
    {c : ℝ} (hc : c ≠ 0) :
    summarySeriesChangepoint k n₁ n₂ ((c * z.1.1, c ^ 2 * z.1.2), (c * z.2.1, c ^ 2 * z.2.2)) =
      c * summarySeriesChangepoint k n₁ n₂ z := by
  simp only [summarySeriesChangepoint_apply, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
  ring

/-- Markov kernel giving the exact parametric bootstrap distribution of `\hat{A}_k*` conditional on
realized sample summaries `((X̄₁, s₁²), (X̄₂, s₂²))`. -/
def parametricBootstrapChangepointKernel (k n₁ n₂ : ℕ) :
    Kernel ((ℝ × ℝ) × (ℝ × ℝ)) ℝ :=
  (parametricBootstrapSummaryKernel n₁ n₂).map (summarySeriesChangepoint k n₁ n₂)

/-- Function-level unfolding of
`Papers.arxiv_2512_08823.parametricBootstrapChangepointKernel`. -/
theorem parametricBootstrapChangepointKernel_def (k n₁ n₂ : ℕ) :
    parametricBootstrapChangepointKernel k n₁ n₂ =
      (parametricBootstrapSummaryKernel n₁ n₂).map (summarySeriesChangepoint k n₁ n₂) := (rfl)

/-- Pointwise evaluation of
`Papers.arxiv_2512_08823.parametricBootstrapChangepointKernel`. -/
@[simp, grind =]
theorem parametricBootstrapChangepointKernel_apply (k n₁ n₂ : ℕ) (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    parametricBootstrapChangepointKernel k n₁ n₂ θ =
      (twoSampleSummaryLaw n₁ n₂ θ.1.1 θ.1.2 θ.2.1 θ.2.2).map
        (summarySeriesChangepoint k n₁ n₂) := by
  rw [parametricBootstrapChangepointKernel_def,
    Kernel.map_apply _ (measurable_summarySeriesChangepoint k n₁ n₂),
    parametricBootstrapSummaryKernel_apply]

/-- `parametricBootstrapChangepointKernel k n₁ n₂` is a Markov kernel. -/
scoped instance instIsMarkovKernelParametricBootstrapChangepointKernel (k n₁ n₂ : ℕ) :
    IsMarkovKernel (parametricBootstrapChangepointKernel k n₁ n₂) := by
  rw [parametricBootstrapChangepointKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_summarySeriesChangepoint k n₁ n₂)

/-- Translation equivariance of the parametric bootstrap distribution of `\hat{A}_k*`: shifting
both group means by `c` translates the bootstrap law by `c`. -/
theorem parametricBootstrapChangepointKernel_add_const
    (k n₁ n₂ : ℕ) (θ : (ℝ × ℝ) × (ℝ × ℝ)) (c : ℝ) :
    parametricBootstrapChangepointKernel k n₁ n₂ ((θ.1.1 + c, θ.1.2), (θ.2.1 + c, θ.2.2)) =
      (parametricBootstrapChangepointKernel k n₁ n₂ θ).map (· + c) := by
  let shiftPair : ℝ × ℝ → ℝ × ℝ := Prod.map (· + c) id
  let shiftQuad : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := Prod.map shiftPair shiftPair
  have hsingle : ∀ n μ v,
      singleSummaryLaw n (μ + c) v = (singleSummaryLaw n μ v).map shiftPair := by
    intro n μ v
    let χ : Measure ℝ :=
      (chiSquaredMeasure (max 0 ((n : ℝ) - 1))).map fun t ↦ (v / ((n : ℝ) - 1)) * t
    let _ : IsProbabilityMeasure (chiSquaredMeasure (max 0 ((n : ℝ) - 1))) :=
      isProbabilityMeasure_chiSquaredMeasure (le_max_left 0 _)
    let _ : IsProbabilityMeasure χ := by dsimp [χ]; infer_instance
    rw [singleSummaryLaw_def, singleSummaryLaw_def, ← gaussianReal_map_add_const c]
    have hmp := Measure.map_prod_map (gaussianReal μ (Real.toNNReal (v / n))) χ
      (by fun_prop : Measurable fun x : ℝ ↦ x + c) measurable_id
    rw [Measure.map_id] at hmp
    dsimp only [χ, shiftPair] at hmp ⊢
    exact hmp
  have hsp : Measurable shiftPair := (measurable_fst.add_const c).prodMk measurable_snd
  have hsq : Measurable shiftQuad :=
    (hsp.comp measurable_fst).prodMk (hsp.comp measurable_snd)
  have htwo :
      twoSampleSummaryLaw n₁ n₂ (θ.1.1 + c) θ.1.2 (θ.2.1 + c) θ.2.2 =
        (twoSampleSummaryLaw n₁ n₂ θ.1.1 θ.1.2 θ.2.1 θ.2.2).map shiftQuad := by
    rw [twoSampleSummaryLaw_def, twoSampleSummaryLaw_def, hsingle, hsingle]
    dsimp only [shiftQuad]
    exact Measure.map_prod_map (singleSummaryLaw n₁ θ.1.1 θ.1.2)
      (singleSummaryLaw n₂ θ.2.1 θ.2.2) hsp hsp
  rw [parametricBootstrapChangepointKernel_apply, parametricBootstrapChangepointKernel_apply,
    htwo, Measure.map_map (measurable_summarySeriesChangepoint k n₁ n₂) hsq,
    Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ x + c)
      (measurable_summarySeriesChangepoint k n₁ n₂)]
  congr 1
  funext z
  exact summarySeriesChangepoint_add_const k n₁ n₂ z c

/-- Positive scaling equivariance of the parametric bootstrap distribution of `\hat{A}_k*`:
scaling sample means by `c > 0` and sample variances by `c ^ 2` pushes forward the bootstrap law
by `x ↦ c * x`. -/
theorem parametricBootstrapChangepointKernel_const_mul
    (k n₁ n₂ : ℕ) (θ : (ℝ × ℝ) × (ℝ × ℝ)) {c : ℝ} (hc : 0 < c) :
    parametricBootstrapChangepointKernel k n₁ n₂
        ((c * θ.1.1, c ^ 2 * θ.1.2), (c * θ.2.1, c ^ 2 * θ.2.2)) =
      (parametricBootstrapChangepointKernel k n₁ n₂ θ).map (c * ·) := by
  let scalePair : ℝ × ℝ → ℝ × ℝ := Prod.map (c * ·) (c ^ 2 * ·)
  let scaleQuad : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := Prod.map scalePair scalePair
  have hsingle : ∀ n μ v,
      singleSummaryLaw n (c * μ) (c ^ 2 * v) = (singleSummaryLaw n μ v).map scalePair := by
    intro n μ v
    let χ : Measure ℝ :=
      (chiSquaredMeasure (max 0 ((n : ℝ) - 1))).map fun t ↦ (v / ((n : ℝ) - 1)) * t
    let _ : IsProbabilityMeasure (chiSquaredMeasure (max 0 ((n : ℝ) - 1))) :=
      isProbabilityMeasure_chiSquaredMeasure (le_max_left 0 _)
    let _ : IsProbabilityMeasure χ := by dsimp [χ]; infer_instance
    have hvar : Real.toNNReal (c ^ 2 * v / (n : ℝ)) =
        NNReal.mk (c ^ 2) (sq_nonneg c) * Real.toNNReal (v / (n : ℝ)) := by
      rw [mul_div_assoc, Real.toNNReal_mul (sq_nonneg c)]
      congr 1
      ext
      simp [max_eq_left (sq_nonneg c)]
    have hg : gaussianReal (c * μ) (Real.toNNReal (c ^ 2 * v / (n : ℝ))) =
        (gaussianReal μ (Real.toNNReal (v / (n : ℝ)))).map (c * ·) := by
      rw [hvar, ← gaussianReal_map_const_mul c]
    have hχ : (chiSquaredMeasure (max 0 ((n : ℝ) - 1))).map
          (fun t ↦ (c ^ 2 * v / ((n : ℝ) - 1)) * t) =
        χ.map (c ^ 2 * ·) := by
      dsimp [χ]
      rw [Measure.map_map (by fun_prop : Measurable fun y : ℝ ↦ c ^ 2 * y)
        (by fun_prop : Measurable fun t ↦ (v / ((n : ℝ) - 1)) * t)]
      refine Measure.map_congr (ae_of_all _ fun t ↦ ?_)
      simp only [Function.comp_apply]
      ring
    rw [singleSummaryLaw_def, singleSummaryLaw_def, hg, hχ]
    have hmp := Measure.map_prod_map (gaussianReal μ (Real.toNNReal (v / n))) χ
      (by fun_prop : Measurable fun x : ℝ ↦ c * x)
      (by fun_prop : Measurable fun y : ℝ ↦ c ^ 2 * y)
    dsimp only [χ, scalePair] at hmp ⊢
    exact hmp
  have hsp : Measurable scalePair :=
    ((measurable_const_mul c).comp measurable_fst).prodMk
      ((measurable_const_mul (c ^ 2)).comp measurable_snd)
  have hsq : Measurable scaleQuad :=
    (hsp.comp measurable_fst).prodMk (hsp.comp measurable_snd)
  have htwo :
      twoSampleSummaryLaw n₁ n₂ (c * θ.1.1) (c ^ 2 * θ.1.2) (c * θ.2.1) (c ^ 2 * θ.2.2) =
        (twoSampleSummaryLaw n₁ n₂ θ.1.1 θ.1.2 θ.2.1 θ.2.2).map scaleQuad := by
    rw [twoSampleSummaryLaw_def, twoSampleSummaryLaw_def, hsingle, hsingle]
    have hmp := Measure.map_prod_map (singleSummaryLaw n₁ θ.1.1 θ.1.2)
      (singleSummaryLaw n₂ θ.2.1 θ.2.2) hsp hsp
    dsimp only [scaleQuad] at hmp ⊢
    exact hmp
  rw [parametricBootstrapChangepointKernel_apply, parametricBootstrapChangepointKernel_apply,
    htwo, Measure.map_map (measurable_summarySeriesChangepoint k n₁ n₂) hsq,
    Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ c * x)
      (measurable_summarySeriesChangepoint k n₁ n₂)]
  congr 1
  funext z
  exact summarySeriesChangepoint_const_mul k n₁ n₂ z hc.ne'

end BootstrapKernel

/-! ### Bootstrap quantile confidence intervals and relative widths -/

section BootstrapCI

/-- Parametric bootstrap `p`-quantile `\hat{A}_{k,p}^*` defined via
`MeasureTheory.Measure.quantile` on `parametricBootstrapChangepointKernel`. -/
def bootstrapQuantile (k n₁ n₂ : ℕ) (p : ℝ) (θ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (parametricBootstrapChangepointKernel k n₁ n₂ θ).quantile p

/-- Function-level unfolding of `Papers.arxiv_2512_08823.bootstrapQuantile`. -/
theorem bootstrapQuantile_def (k n₁ n₂ : ℕ) (p : ℝ) :
    bootstrapQuantile k n₁ n₂ p = fun θ ↦
      (parametricBootstrapChangepointKernel k n₁ n₂ θ).quantile p := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.bootstrapQuantile`. -/
@[simp, grind =]
theorem bootstrapQuantile_apply (k n₁ n₂ : ℕ) (p : ℝ) (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    bootstrapQuantile k n₁ n₂ p θ =
      (parametricBootstrapChangepointKernel k n₁ n₂ θ).quantile p := (rfl)

/-- Parametric bootstrap `(1 - β)` confidence interval
`[\hat{A}_{k, β/2}^*, \hat{A}_{k, 1 - β/2}^*]`. -/
def bootstrapConfInterval (k n₁ n₂ : ℕ) (β : ℝ) (θ : (ℝ × ℝ) × (ℝ × ℝ)) : Set ℝ :=
  Set.Icc (bootstrapQuantile k n₁ n₂ (β / 2) θ) (bootstrapQuantile k n₁ n₂ (1 - β / 2) θ)

/-- Function-level unfolding of `Papers.arxiv_2512_08823.bootstrapConfInterval`. -/
theorem bootstrapConfInterval_def (k n₁ n₂ : ℕ) (β : ℝ) :
    bootstrapConfInterval k n₁ n₂ β = fun θ ↦
      Set.Icc (bootstrapQuantile k n₁ n₂ (β / 2) θ) (bootstrapQuantile k n₁ n₂ (1 - β / 2) θ) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.bootstrapConfInterval`. -/
@[simp, grind =]
theorem bootstrapConfInterval_apply (k n₁ n₂ : ℕ) (β : ℝ) (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    bootstrapConfInterval k n₁ n₂ β θ =
      Set.Icc (bootstrapQuantile k n₁ n₂ (β / 2) θ) (bootstrapQuantile k n₁ n₂ (1 - β / 2) θ) :=
  (rfl)

/-- Membership characterization for `Papers.arxiv_2512_08823.bootstrapConfInterval`. -/
theorem mem_bootstrapConfInterval_iff (k n₁ n₂ : ℕ) (β : ℝ) (θ : (ℝ × ℝ) × (ℝ × ℝ))
    (A : ℝ) :
    A ∈ bootstrapConfInterval k n₁ n₂ β θ ↔
      bootstrapQuantile k n₁ n₂ (β / 2) θ ≤ A ∧
        A ≤ bootstrapQuantile k n₁ n₂ (1 - β / 2) θ := by
  rw [bootstrapConfInterval_apply, Set.mem_Icc]

/-- Monotonicity of bootstrap quantiles in the interior level `p ∈ (0, 1)`, ensuring
`\hat{A}_{k, β/2}^* ≤ \hat{A}_{k, 1 - β/2}^*` and nonemptiness of `bootstrapConfInterval` for
`0 < β < 1`. -/
theorem bootstrapConfInterval_nonempty {k n₁ n₂ : ℕ} {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    bootstrapQuantile k n₁ n₂ (β / 2) θ ≤ bootstrapQuantile k n₁ n₂ (1 - β / 2) θ ∧
      (bootstrapConfInterval k n₁ n₂ β θ).Nonempty := by
  have hle :
      bootstrapQuantile k n₁ n₂ (β / 2) θ ≤ bootstrapQuantile k n₁ n₂ (1 - β / 2) θ := by
    rw [bootstrapQuantile_apply, bootstrapQuantile_apply]
    exact Measure.monotoneOn_quantile (parametricBootstrapChangepointKernel k n₁ n₂ θ)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  exact ⟨hle, Set.nonempty_Icc.mpr hle⟩

/-- Translation equivariance of `Papers.arxiv_2512_08823.bootstrapQuantile` at any interior
level `0 < p < 1`. -/
theorem bootstrapQuantile_add_const (k n₁ n₂ : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (θ : (ℝ × ℝ) × (ℝ × ℝ)) (c : ℝ) :
    bootstrapQuantile k n₁ n₂ p ((θ.1.1 + c, θ.1.2), (θ.2.1 + c, θ.2.2)) =
      bootstrapQuantile k n₁ n₂ p θ + c := by
  rw [bootstrapQuantile_apply, bootstrapQuantile_apply,
    parametricBootstrapChangepointKernel_add_const]
  exact Measure.quantile_map_of_monotone (fun _ _ h ↦ add_le_add_left h c)
    (continuous_id.add continuous_const) hp₀ hp₁

/-- Positive scaling equivariance of `Papers.arxiv_2512_08823.bootstrapQuantile` at any
interior level `0 < p < 1`. -/
theorem bootstrapQuantile_const_mul (k n₁ n₂ : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (θ : (ℝ × ℝ) × (ℝ × ℝ)) {c : ℝ} (hc : 0 < c) :
    bootstrapQuantile k n₁ n₂ p ((c * θ.1.1, c ^ 2 * θ.1.2), (c * θ.2.1, c ^ 2 * θ.2.2)) =
      c * bootstrapQuantile k n₁ n₂ p θ := by
  rw [bootstrapQuantile_apply, bootstrapQuantile_apply,
    parametricBootstrapChangepointKernel_const_mul k n₁ n₂ θ hc]
  exact Measure.quantile_map_const_mul hc.le hp₀ hp₁

/-- Translation invariance of the bootstrap confidence interval width `q_{1 - β/2} - q_{β/2}` for
every `0 < β < 1`. -/
theorem bootstrapConfInterval_width_add_const (k n₁ n₂ : ℕ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ : (ℝ × ℝ) × (ℝ × ℝ)) (c : ℝ) :
    bootstrapQuantile k n₁ n₂ (1 - β / 2) ((θ.1.1 + c, θ.1.2), (θ.2.1 + c, θ.2.2)) -
        bootstrapQuantile k n₁ n₂ (β / 2) ((θ.1.1 + c, θ.1.2), (θ.2.1 + c, θ.2.2)) =
      bootstrapQuantile k n₁ n₂ (1 - β / 2) θ - bootstrapQuantile k n₁ n₂ (β / 2) θ := by
  rw [bootstrapQuantile_add_const k n₁ n₂ (by linarith) (by linarith),
    bootstrapQuantile_add_const k n₁ n₂ (by linarith) (by linarith)]
  ring

/-- Positive scaling equivariance of the bootstrap confidence interval width
`q_{1 - β/2} - q_{β/2}` for every `0 < β < 1` and `0 < c`. -/
theorem bootstrapConfInterval_width_const_mul (k n₁ n₂ : ℕ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ : (ℝ × ℝ) × (ℝ × ℝ)) {c : ℝ} (hc : 0 < c) :
    bootstrapQuantile k n₁ n₂ (1 - β / 2)
          ((c * θ.1.1, c ^ 2 * θ.1.2), (c * θ.2.1, c ^ 2 * θ.2.2)) -
        bootstrapQuantile k n₁ n₂ (β / 2)
          ((c * θ.1.1, c ^ 2 * θ.1.2), (c * θ.2.1, c ^ 2 * θ.2.2)) =
      c * (bootstrapQuantile k n₁ n₂ (1 - β / 2) θ -
        bootstrapQuantile k n₁ n₂ (β / 2) θ) := by
  rw [bootstrapQuantile_const_mul k n₁ n₂ (by linarith) (by linarith) θ hc,
    bootstrapQuantile_const_mul k n₁ n₂ (by linarith) (by linarith) θ hc]
  ring

/-- Translation equivariance of membership in `Papers.arxiv_2512_08823.bootstrapConfInterval`
for every `0 < β < 1`. -/
theorem mem_bootstrapConfInterval_add_const (k n₁ n₂ : ℕ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ : (ℝ × ℝ) × (ℝ × ℝ)) (A c : ℝ) :
    A + c ∈ bootstrapConfInterval k n₁ n₂ β ((θ.1.1 + c, θ.1.2), (θ.2.1 + c, θ.2.2)) ↔
      A ∈ bootstrapConfInterval k n₁ n₂ β θ := by
  rw [mem_bootstrapConfInterval_iff, mem_bootstrapConfInterval_iff,
    bootstrapQuantile_add_const k n₁ n₂ (by linarith) (by linarith) θ c,
    bootstrapQuantile_add_const k n₁ n₂ (by linarith) (by linarith) θ c,
    add_le_add_iff_right, add_le_add_iff_right]

/-- Positive scaling equivariance of membership in
`Papers.arxiv_2512_08823.bootstrapConfInterval` for every `0 < β < 1` and `0 < c`. -/
theorem mem_bootstrapConfInterval_const_mul (k n₁ n₂ : ℕ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ : (ℝ × ℝ) × (ℝ × ℝ)) (A : ℝ) {c : ℝ} (hc : 0 < c) :
    c * A ∈ bootstrapConfInterval k n₁ n₂ β
        ((c * θ.1.1, c ^ 2 * θ.1.2), (c * θ.2.1, c ^ 2 * θ.2.2)) ↔
      A ∈ bootstrapConfInterval k n₁ n₂ β θ := by
  rw [mem_bootstrapConfInterval_iff, mem_bootstrapConfInterval_iff,
    bootstrapQuantile_const_mul k n₁ n₂ (by linarith) (by linarith) θ hc,
    bootstrapQuantile_const_mul k n₁ n₂ (by linarith) (by linarith) θ hc,
    mul_le_mul_iff_right₀ hc, mul_le_mul_iff_right₀ hc]

/-- Nominal coverage lower bound: for any `0 < β < 1` and summary tuple `θ`, the parametric
bootstrap probability of `bootstrapConfInterval k n₁ n₂ β θ` is at least `1 - β`. -/
theorem one_sub_le_measureReal_bootstrapConfInterval
    (k n₁ n₂ : ℕ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (θ : (ℝ × ℝ) × (ℝ × ℝ)) :
    1 - β ≤ (parametricBootstrapChangepointKernel k n₁ n₂ θ).real
      (bootstrapConfInterval k n₁ n₂ β θ) := by
  let μ := parametricBootstrapChangepointKernel k n₁ n₂ θ
  let qLo := bootstrapQuantile k n₁ n₂ (β / 2) θ
  let qHi := bootstrapQuantile k n₁ n₂ (1 - β / 2) θ
  have hle : qLo ≤ qHi := (bootstrapConfInterval_nonempty hβ₀ hβ₁ θ).1
  have hset : bootstrapConfInterval k n₁ n₂ β θ = Set.Iic qHi \ Set.Iio qLo := by
    rw [bootstrapConfInterval_apply]
    ext x
    simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt]
    tauto
  have hsub : Set.Iio qLo ⊆ Set.Iic qHi := fun _ hx ↦ hx.le.trans hle
  have hdiff : μ.real (bootstrapConfInterval k n₁ n₂ β θ) =
      μ.real (Set.Iic qHi) - μ.real (Set.Iio qLo) := by
    rw [hset, measureReal_sdiff hsub measurableSet_Iio]
  have hhi : 1 - β / 2 ≤ μ.real (Set.Iic qHi) := by
    rw [← cdf_eq_real]
    exact Measure.le_cdf_quantile μ (by linarith)
  have hlo : μ.real (Set.Iio qLo) ≤ β / 2 :=
    Measure.measureReal_Iio_quantile_le μ (by linarith)
  linarith

/-- Translation invariance of the parametric bootstrap coverage probability of
`bootstrapConfInterval k n₁ n₂ β θ` for every `0 < β < 1`. -/
theorem measureReal_bootstrapConfInterval_add_const
    (k n₁ n₂ : ℕ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (θ : (ℝ × ℝ) × (ℝ × ℝ)) (c : ℝ) :
    (parametricBootstrapChangepointKernel k n₁ n₂
        ((θ.1.1 + c, θ.1.2), (θ.2.1 + c, θ.2.2))).real
      (bootstrapConfInterval k n₁ n₂ β ((θ.1.1 + c, θ.1.2), (θ.2.1 + c, θ.2.2))) =
    (parametricBootstrapChangepointKernel k n₁ n₂ θ).real
      (bootstrapConfInterval k n₁ n₂ β θ) := by
  have hmeas : MeasurableSet
      (bootstrapConfInterval k n₁ n₂ β ((θ.1.1 + c, θ.1.2), (θ.2.1 + c, θ.2.2))) := by
    rw [bootstrapConfInterval_apply]
    exact measurableSet_Icc
  rw [parametricBootstrapChangepointKernel_add_const,
    map_measureReal_apply (by fun_prop : Measurable fun x : ℝ ↦ x + c) hmeas]
  congr 1
  ext x
  exact mem_bootstrapConfInterval_add_const k n₁ n₂ hβ₀ hβ₁ θ x c

/-- Positive scaling invariance of the parametric bootstrap coverage probability of
`bootstrapConfInterval k n₁ n₂ β θ` for every `0 < β < 1` and `0 < c`. -/
theorem measureReal_bootstrapConfInterval_const_mul
    (k n₁ n₂ : ℕ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ : (ℝ × ℝ) × (ℝ × ℝ)) {c : ℝ} (hc : 0 < c) :
    (parametricBootstrapChangepointKernel k n₁ n₂
        ((c * θ.1.1, c ^ 2 * θ.1.2), (c * θ.2.1, c ^ 2 * θ.2.2))).real
      (bootstrapConfInterval k n₁ n₂ β
        ((c * θ.1.1, c ^ 2 * θ.1.2), (c * θ.2.1, c ^ 2 * θ.2.2))) =
    (parametricBootstrapChangepointKernel k n₁ n₂ θ).real
      (bootstrapConfInterval k n₁ n₂ β θ) := by
  have hmeas : MeasurableSet
      (bootstrapConfInterval k n₁ n₂ β
        ((c * θ.1.1, c ^ 2 * θ.1.2), (c * θ.2.1, c ^ 2 * θ.2.2))) := by
    rw [bootstrapConfInterval_apply]
    exact measurableSet_Icc
  rw [parametricBootstrapChangepointKernel_const_mul k n₁ n₂ θ hc,
    map_measureReal_apply (by fun_prop : Measurable fun x : ℝ ↦ c * x) hmeas]
  congr 1
  ext x
  exact mem_bootstrapConfInterval_const_mul k n₁ n₂ hβ₀ hβ₁ θ x hc

/-- Left relative half-width `\hat{W}_{left} = 100 * (A - qLo) / |A|`. -/
def bootstrapLeftRelWidth (A qLo : ℝ) : ℝ :=
  100 * (A - qLo) / |A|

/-- Function-level unfolding of `Papers.arxiv_2512_08823.bootstrapLeftRelWidth`. -/
theorem bootstrapLeftRelWidth_def :
    bootstrapLeftRelWidth = fun A qLo ↦ 100 * (A - qLo) / |A| := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.bootstrapLeftRelWidth`. -/
@[simp, grind =]
theorem bootstrapLeftRelWidth_apply (A qLo : ℝ) :
    bootstrapLeftRelWidth A qLo = 100 * (A - qLo) / |A| := (rfl)

/-- Right relative half-width `\hat{W}_{right} = 100 * (qHi - A) / |A|`. -/
def bootstrapRightRelWidth (A qHi : ℝ) : ℝ :=
  100 * (qHi - A) / |A|

/-- Function-level unfolding of `Papers.arxiv_2512_08823.bootstrapRightRelWidth`. -/
theorem bootstrapRightRelWidth_def :
    bootstrapRightRelWidth = fun A qHi ↦ 100 * (qHi - A) / |A| := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.bootstrapRightRelWidth`. -/
@[simp, grind =]
theorem bootstrapRightRelWidth_apply (A qHi : ℝ) :
    bootstrapRightRelWidth A qHi = 100 * (qHi - A) / |A| := (rfl)

/-- Positive scaling invariance of `Papers.arxiv_2512_08823.bootstrapLeftRelWidth`. -/
theorem bootstrapLeftRelWidth_const_mul (A qLo : ℝ) {c : ℝ} (hc : 0 < c) :
    bootstrapLeftRelWidth (c * A) (c * qLo) = bootstrapLeftRelWidth A qLo := by
  simp only [bootstrapLeftRelWidth_apply, abs_mul, abs_of_pos hc]
  have hnum : 100 * (c * A - c * qLo) = c * (100 * (A - qLo)) := by ring
  rw [hnum, mul_div_mul_left _ _ hc.ne']

/-- Positive scaling invariance of `Papers.arxiv_2512_08823.bootstrapRightRelWidth`. -/
theorem bootstrapRightRelWidth_const_mul (A qHi : ℝ) {c : ℝ} (hc : 0 < c) :
    bootstrapRightRelWidth (c * A) (c * qHi) = bootstrapRightRelWidth A qHi := by
  simp only [bootstrapRightRelWidth_apply, abs_mul, abs_of_pos hc]
  have hnum : 100 * (c * qHi - c * A) = c * (100 * (qHi - A)) := by ring
  rw [hnum, mul_div_mul_left _ _ hc.ne']

/-- Nonnegativity of `Papers.arxiv_2512_08823.bootstrapLeftRelWidth` whenever `qLo ≤ A`. -/
theorem bootstrapLeftRelWidth_nonneg {A qLo : ℝ} (h : qLo ≤ A) :
    0 ≤ bootstrapLeftRelWidth A qLo := by
  rw [bootstrapLeftRelWidth_apply]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (abs_nonneg A)

/-- Nonnegativity of `Papers.arxiv_2512_08823.bootstrapRightRelWidth` whenever `A ≤ qHi`. -/
theorem bootstrapRightRelWidth_nonneg {A qHi : ℝ} (h : A ≤ qHi) :
    0 ≤ bootstrapRightRelWidth A qHi := by
  rw [bootstrapRightRelWidth_apply]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (abs_nonneg A)

/-- Total relative width identity `\hat{W}_{left} + \hat{W}_{right} = 100 * (qHi - qLo) / |A|`. -/
theorem bootstrapLeftRelWidth_add_rightRelWidth (A qLo qHi : ℝ) :
    bootstrapLeftRelWidth A qLo + bootstrapRightRelWidth A qHi =
      100 * (qHi - qLo) / |A| := by
  simp only [bootstrapLeftRelWidth_apply, bootstrapRightRelWidth_apply, ← add_div]
  ring

/-- Skewness asymmetry identity
`\hat{W}_{right} - \hat{W}_{left} = 100 * (qHi + qLo - 2 * A) / |A|`. -/
theorem bootstrapRightRelWidth_sub_leftRelWidth (A qLo qHi : ℝ) :
    bootstrapRightRelWidth A qHi - bootstrapLeftRelWidth A qLo =
      100 * (qHi + qLo - 2 * A) / |A| := by
  simp only [bootstrapLeftRelWidth_apply, bootstrapRightRelWidth_apply, ← sub_div]
  ring

/-- For `A ≠ 0`, `bootstrapLeftRelWidth A qLo < bootstrapRightRelWidth A qHi` holds if and only
if the interval midpoint `(qLo + qHi) / 2` lies strictly above `A` (right-skewness relative to
`A`). -/
theorem bootstrapLeftRelWidth_lt_rightRelWidth_iff {A : ℝ} (hA : A ≠ 0) (qLo qHi : ℝ) :
    bootstrapLeftRelWidth A qLo < bootstrapRightRelWidth A qHi ↔ A < (qLo + qHi) / 2 := by
  have hpos : (0 : ℝ) < 100 / |A| := div_pos (by norm_num) (abs_pos.mpr hA)
  have hsub : bootstrapRightRelWidth A qHi - bootstrapLeftRelWidth A qLo =
      (100 / |A|) * (qHi + qLo - 2 * A) := by
    rw [bootstrapRightRelWidth_sub_leftRelWidth]
    ring
  rw [← sub_pos, hsub, mul_pos_iff_of_pos_left hpos]
  constructor <;> intro h <;> linarith

/-- For `A ≠ 0`, `bootstrapRightRelWidth A qHi < bootstrapLeftRelWidth A qLo` holds if and only
if the interval midpoint `(qLo + qHi) / 2` lies strictly below `A` (left-skewness relative to
`A`). -/
theorem bootstrapRightRelWidth_lt_leftRelWidth_iff {A : ℝ} (hA : A ≠ 0) (qLo qHi : ℝ) :
    bootstrapRightRelWidth A qHi < bootstrapLeftRelWidth A qLo ↔ (qLo + qHi) / 2 < A := by
  have hpos : (0 : ℝ) < 100 / |A| := div_pos (by norm_num) (abs_pos.mpr hA)
  have hsub : bootstrapLeftRelWidth A qLo - bootstrapRightRelWidth A qHi =
      (100 / |A|) * (2 * A - (qLo + qHi)) := by
    rw [← neg_sub (bootstrapRightRelWidth A qHi), bootstrapRightRelWidth_sub_leftRelWidth]
    ring
  rw [← sub_pos, hsub, mul_pos_iff_of_pos_left hpos]
  constructor <;> intro h <;> linarith

end BootstrapCI

/-! ### Simulation design grid, `k_max`, and changepoint range bounds -/

section DesignParameters

/-- Truncation order `k_max = min (n - 2) 500` for the truncated series changepoint estimator. -/
def simKMax (n : ℕ) : ℕ :=
  min (n - 2) 500

/-- Function-level unfolding of `Papers.arxiv_2512_08823.simKMax`. -/
theorem simKMax_def : simKMax = fun n ↦ min (n - 2) 500 := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.simKMax`. -/
@[simp, grind =]
theorem simKMax_apply (n : ℕ) : simKMax n = min (n - 2) 500 := (rfl)

/-- For every group size `3 ≤ n`, `simKMax n + 1 < n` (`k_max < n - 1`), ensuring finite
expectation of `\hat{A}_{k_max}`. -/
theorem simKMax_add_one_lt {n : ℕ} (hn : 3 ≤ n) : simKMax n + 1 < n := by
  rw [simKMax_apply]
  have hle : min (n - 2) 500 ≤ n - 2 := min_le_left _ _
  omega

/-- For every group size `3 ≤ n ≤ 1000`, `n ≤ 2 * simKMax n + 1` (`2 * k_max ≥ n - 1`), so the
finite-variance condition `2 * k < n - 1` fails at `k = simKMax n`. -/
theorem simKMax_two_mul_ge {n : ℕ} (hn_lo : 3 ≤ n) (hn_hi : n ≤ 1000) :
    n ≤ 2 * simKMax n + 1 := by
  rw [simKMax_apply]
  rcases le_total (n - 2) 500 with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

/-- Reparameterized changepoint `A = μC + Δ / (1 - α)` corresponding to `μ_T = μC + Δ` and
`σ_T = α * σ_C`. -/
def simChangepoint (μC Δ α : ℝ) : ℝ :=
  μC + Δ / (1 - α)

/-- Function-level unfolding of `Papers.arxiv_2512_08823.simChangepoint`. -/
theorem simChangepoint_def :
    simChangepoint = fun μC Δ α ↦ μC + Δ / (1 - α) := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2512_08823.simChangepoint`. -/
@[simp, grind =]
theorem simChangepoint_apply (μC Δ α : ℝ) :
    simChangepoint μC Δ α = μC + Δ / (1 - α) := (rfl)

/-- Invariance of `locationScaleChangepoint` in `σC` at fixed `(μC, Δ, α)` when `σC ≠ 0`:
`locationScaleChangepoint (μC + Δ) (α * σC) μC σC = simChangepoint μC Δ α`. -/
theorem locationScaleChangepoint_sim_eq (μC Δ α : ℝ) {σC : ℝ} (hσC : σC ≠ 0) :
    locationScaleChangepoint (μC + Δ) (α * σC) μC σC = simChangepoint μC Δ α := by
  rw [locationScaleChangepoint_apply, simChangepoint_apply, mul_div_cancel_right₀ α hσC]
  ring

/-- Simulation-design grid `[20, 50, 100, 250, 500, 1000]` of equal within-group sample sizes. -/
def table1NValues : List ℕ := [20, 50, 100, 250, 500, 1000]

/-- Unfolding of `Papers.arxiv_2512_08823.table1NValues`. -/
theorem table1NValues_def : table1NValues = [20, 50, 100, 250, 500, 1000] := (rfl)

/-- Simulation-design grid `[-2, -1, 1, 2]` of group mean differences `μ_T - μ_C`. -/
def table1DeltaValues : List ℝ := [-2, -1, 1, 2]

/-- Unfolding of `Papers.arxiv_2512_08823.table1DeltaValues`. -/
theorem table1DeltaValues_def : table1DeltaValues = [-2, -1, 1, 2] := (rfl)

/-- Simulation-design grid `[1 / 5, 1 / 2, 1, 3 / 2, 2]` of control standard deviations
`σ_C`. -/
def table1SigmaCValues : List ℝ := [1 / 5, 1 / 2, 1, 3 / 2, 2]

/-- Unfolding of `Papers.arxiv_2512_08823.table1SigmaCValues`. -/
theorem table1SigmaCValues_def : table1SigmaCValues = [1 / 5, 1 / 2, 1, 3 / 2, 2] := (rfl)

/-- Simulation-design grid `[3 / 10, 1 / 2, 7 / 10, 9 / 10]` of standard-deviation ratios
`σ_T / σ_C`. -/
def table1AlphaValues : List ℝ := [3 / 10, 1 / 2, 7 / 10, 9 / 10]

/-- Unfolding of `Papers.arxiv_2512_08823.table1AlphaValues`. -/
theorem table1AlphaValues_def : table1AlphaValues = [3 / 10, 1 / 2, 7 / 10, 9 / 10] := (rfl)

/-- Exact changepoint range bounds at `μ_C = 1` and `α = 3 / 10`: for every
`Δ ∈ table1DeltaValues`, `simChangepoint 1 Δ (3 / 10) ∈ [-13 / 7, 27 / 7] ⊂ (-1.86, 3.86)`. -/
theorem simChangepoint_alpha_point_three_bounds :
    ∀ Δ ∈ table1DeltaValues,
      (-1.86 : ℝ) < simChangepoint 1 Δ (3 / 10) ∧
        simChangepoint 1 Δ (3 / 10) < (3.86 : ℝ) ∧
        -(13 / 7 : ℝ) ≤ simChangepoint 1 Δ (3 / 10) ∧
        simChangepoint 1 Δ (3 / 10) ≤ (27 / 7 : ℝ) := by
  intro Δ hΔ
  simp only [table1DeltaValues_def, List.mem_cons, List.not_mem_nil, or_false] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl <;> rw [simChangepoint_apply] <;> norm_num

/-- Exact changepoint range bounds at `μ_C = 1` and `α = 9 / 10`: for every
`Δ ∈ table1DeltaValues`, `simChangepoint 1 Δ (9 / 10) ∈ [-19, 21]`, attaining endpoints `-19` at
`Δ = -2` and `21` at `Δ = 2`. -/
theorem simChangepoint_alpha_point_nine_bounds :
    simChangepoint 1 (-2) (9 / 10) = -19 ∧
      simChangepoint 1 2 (9 / 10) = 21 ∧
      ∀ Δ ∈ table1DeltaValues,
        (-19 : ℝ) ≤ simChangepoint 1 Δ (9 / 10) ∧
          simChangepoint 1 Δ (9 / 10) ≤ (21 : ℝ) := by
  refine ⟨by rw [simChangepoint_apply]; norm_num, by rw [simChangepoint_apply]; norm_num, ?_⟩
  intro Δ hΔ
  simp only [table1DeltaValues_def, List.mem_cons, List.not_mem_nil, or_false] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl <;> rw [simChangepoint_apply] <;> norm_num

/-- Every sample size `n ∈ table1NValues` satisfies `simKMax n + 1 < n` and
`n ≤ 2 * simKMax n + 1`. -/
theorem table1NValues_kMax_bounds :
    ∀ n ∈ table1NValues, simKMax n + 1 < n ∧ n ≤ 2 * simKMax n + 1 := by
  intro n hn
  simp only [table1NValues_def, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨simKMax_add_one_lt (by decide), simKMax_two_mul_ge (by decide) (by decide)⟩

/-- Exact cardinality of the parameter design grid: `6 * 1 * 4 * 5 * 4 = 480`. -/
theorem table1CombinationCount_eq :
    table1NValues.length * 1 * table1DeltaValues.length *
      table1SigmaCValues.length * table1AlphaValues.length = 480 := by
  rw [table1NValues_def, table1DeltaValues_def, table1SigmaCValues_def, table1AlphaValues_def]
  simp

end DesignParameters

/-! ### Joint intended-domain witness and compiled-source discrepancy counterexamples -/

section WitnessAndErrata

/-- Joint intended-domain witness on genuine normal distributions (`N(0, 1)` vs `N(1, 2 ^ 2)`
with sample sizes `n₁ = 2`, `n₂ = 5`):
1. `N(0, 1)` and `N(1, 2 ^ 2)` satisfy interval stochastic dominance around changepoint `A = -1`
   (`Set.Ici (-1)` and `(Set.Ici (-1))ᶜ`).
2. Under `twoSampleNormalProdMeasure 2 5 0 1 1 2`, `(sampleMean ω.1, sampleMean ω.2)` is
   independent of `s₁ / s₂` and the summary 4-tuple has law `twoSampleSummaryLaw 2 5 0 1 1 4`.
3. `pluginChangepointEstimator` is non-integrable, whereas `seriesChangepointEstimator 1` has
   finite expectation `-1 / 2` and finite variance (`MemLp 2`), while `k = 2` fails `MemLp 2`.
4. The `95%` parametric bootstrap confidence interval (`β = 1 / 20`) at `(0, 1, 1, 4)` is
   nonempty. -/
theorem joint_intended_domain_witness :
    let P := twoSampleNormalProdMeasure 2 5 0 1 1 2;
    let A := locationScaleChangepoint 0 1 1 2;
    A = -1 ∧
      IntervalStochDom (gaussianReal 0 1) id (gaussianReal 1 (2 ^ 2)) id (Set.Ici A) ∧
      IntervalStochDom (gaussianReal 1 (2 ^ 2)) id (gaussianReal 0 1) id (Set.Ici A)ᶜ ∧
      IndepFun
        (fun ω : (Fin 2 → ℝ) × (Fin 5 → ℝ) ↦ (sampleMean ω.1, sampleMean ω.2))
        (fun ω : (Fin 2 → ℝ) × (Fin 5 → ℝ) ↦
          unbiasedSampleStdDev ω.1 / unbiasedSampleStdDev ω.2) P ∧
      HasLaw
        (fun ω : (Fin 2 → ℝ) × (Fin 5 → ℝ) ↦
          ((sampleMean ω.1, unbiasedSampleVariance ω.1),
           (sampleMean ω.2, unbiasedSampleVariance ω.2)))
        (twoSampleSummaryLaw 2 5 0 1 1 4) P ∧
      ¬ Integrable (fun ω : (Fin 2 → ℝ) × (Fin 5 → ℝ) ↦
        pluginChangepointEstimator ω.1 ω.2) P ∧
      ∫ ω : (Fin 2 → ℝ) × (Fin 5 → ℝ),
        seriesChangepointEstimator 1 ω.1 ω.2 ∂P = -(1 / 2 : ℝ) ∧
      MemLp (fun ω : (Fin 2 → ℝ) × (Fin 5 → ℝ) ↦
        seriesChangepointEstimator 1 ω.1 ω.2) 2 P ∧
      ¬ MemLp (fun ω : (Fin 2 → ℝ) × (Fin 5 → ℝ) ↦
        seriesChangepointEstimator 2 ω.1 ω.2) 2 P ∧
      (bootstrapConfInterval 1 2 5 (1 / 20) ((0, 1), (1, 4))).Nonempty := by
  intro P A
  have hA : A = -1 := by
    dsimp [A]
    rw [locationScaleChangepoint_apply]
    norm_num
  have hcdf₁ : ∀ x : ℝ,
      cdf ((gaussianReal 0 1).map id) x = cdf (gaussianReal 0 1) ((x - 0) / 1) := by
    intro x
    rw [Measure.map_id, sub_zero, div_one]
  have hcdf₂ : ∀ x : ℝ, cdf ((gaussianReal 1 (2 ^ 2)).map id) x =
      cdf (gaussianReal 0 1) ((x - 1) / 2) := by
    intro x
    have hv : ((2 ^ 2 : ℝ≥0) ≠ 0) := by norm_num
    rw [Measure.map_id, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 1 hv x]
    have hsqrt : √(((2 ^ 2 : ℝ≥0) : ℝ)) = 2 := by
      push_cast
      exact Real.sqrt_sq (by norm_num)
    rw [hsqrt]
  have hdom := lemma1_part3
    (P₁ := gaussianReal 0 1) (P₂ := gaussianReal 1 (2 ^ 2))
    aemeasurable_id aemeasurable_id (isCdf_cdf (gaussianReal 0 1))
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hcdf₁ hcdf₂
  have hi₁ := iIndepFun_fst_twoSampleNormalProdMeasure 2 5 0 1 1 2
  have hi₂ := iIndepFun_snd_twoSampleNormalProdMeasure 2 5 0 1 1 2
  have hi₁₂ := indepFun_fst_snd_twoSampleNormalProdMeasure 2 5 0 1 1 2
  have hx₁ := hasLaw_coord_fst_twoSampleNormalProdMeasure 2 5 0 1 1 2
  have hx₂ := hasLaw_coord_snd_twoSampleNormalProdMeasure 2 5 0 1 1 2
  have hind := indepFun_twoSample_means_stdDevRatio_fin (n₁ := 2) (n₂ := 5)
    (by decide : 0 < 2) (by decide : 0 < 5) one_pos (by norm_num : (0 : ℝ) < 2)
    hi₁ hi₂ hi₁₂ hx₁ hx₂
  have hsum_law := hasLaw_twoSample_summaries
    (by simp [Fintype.card_fin]) (by simp [Fintype.card_fin])
    one_pos (by norm_num : (0 : ℝ) < 2) hi₁ hi₂ hi₁₂ hx₁ hx₂
  have hw := two_five_seriesChangepointEstimator_witness
  have hci := (bootstrapConfInterval_nonempty (k := 1) (n₁ := 2) (n₂ := 5)
    (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1) ((0, 1), (1, 4))).2
  refine ⟨hA, hdom.1, hdom.2, hind, ?_, hw.1, hw.2.1, hw.2.2.2.1, hw.2.2.2.2.2, hci⟩
  simpa only [Fintype.card_fin, one_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsum_law

/-- Counterexample on `N(1, 1)` (`μ₁ = 1, σ₁ = 1`) and `N(1, 2 ^ 2)` (`μ₂ = 1, σ₂ = 2`,
changepoint `A_cp = 1`) showing that `(A - μ₂) / σ₂ ≤ (A - μ₁) / σ₁` is not equivalent to
`A ≤ A_cp` without splitting on the sign of `1 - σ₁ / σ₂`: at `A = 2` the standardized inequality
and `P(X₁ > 2) < P(X₂ > 2)` hold while `2 ≤ 1` fails, and at `A = 0` `0 ≤ 1` holds while the
standardized inequality fails and `P(X₂ > 0) < P(X₁ > 0)`. -/
theorem erratum_lemma1_proof_zscore_counterexample :
    locationScaleChangepoint 1 1 1 2 = 1 ∧
      ((2 - 1 : ℝ) / 2 ≤ (2 - 1) / 1 ∧ ¬ ((2 : ℝ) ≤ locationScaleChangepoint 1 1 1 2) ∧
        (gaussianReal 1 1).real {x | 2 < x} < (gaussianReal 1 (2 ^ 2)).real {x | 2 < x}) ∧
      ((0 : ℝ) ≤ locationScaleChangepoint 1 1 1 2 ∧ ¬ ((0 - 1 : ℝ) / 2 ≤ (0 - 1) / 1) ∧
        (gaussianReal 1 (2 ^ 2)).real {x | 0 < x} < (gaussianReal 1 1).real {x | 0 < x}) := by
  refine ⟨example_changepoint_eq_one, ⟨by norm_num, ?_, example_gaussian_strict_at_two⟩,
    ⟨?_, by norm_num, example_gaussian_strict_reversal_at_zero⟩⟩ <;>
    rw [example_changepoint_eq_one] <;> norm_num

/-- Sign-split equivalence between `(A - μ₂) / σ₂ ≤ (A - μ₁) / σ₁` and inequality with
`locationScaleChangepoint μ₁ σ₁ μ₂ σ₂` for `0 < σ₁`, `0 < σ₂`: `A ≤ A_cp` when `σ₂ < σ₁`, and
`A_cp ≤ A` when `σ₁ < σ₂`. -/
theorem erratum_lemma1_proof_repair {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (A : ℝ) :
    (σ₂ < σ₁ →
      ((A - μ₂) / σ₂ ≤ (A - μ₁) / σ₁ ↔ A ≤ locationScaleChangepoint μ₁ σ₁ μ₂ σ₂)) ∧
    (σ₁ < σ₂ →
      ((A - μ₂) / σ₂ ≤ (A - μ₁) / σ₁ ↔ locationScaleChangepoint μ₁ σ₁ μ₂ σ₂ ≤ A)) :=
  ⟨fun hgt ↦ locationScale_zscore_le_iff_of_gt hσ₂ hgt A,
   fun hlt ↦ locationScale_zscore_le_iff_of_lt hσ₁ hlt A⟩

private lemma exists_poly_dom_bound (c : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (hc : c k ≠ 0) :
    ∃ R > 0, ∀ r : ℝ, 0 ≤ r →
      (|c k| / 2) * r ^ k ≤
        |∑ j ∈ Finset.range (k + 1), c j * r ^ j| + (|c k| / 2) * R ^ k := by
  let S := ∑ j ∈ Finset.range k, |c j|
  let R : ℝ := max 1 (2 * S / |c k| + 1)
  refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr_nn ↦ ?_⟩
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_bd : 2 * S ≤ R * |c k| := by
    have h1 : 2 * S / |c k| ≤ R := le_trans (by linarith) (le_max_right _ _)
    exact (div_le_iff₀ (abs_pos.mpr hc)).mp h1
  rcases le_or_gt r R with hr_le | hR_lt
  · have hle : (|c k| / 2) * r ^ k ≤ (|c k| / 2) * R ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn hr_le k) (by positivity)
    linarith [abs_nonneg (∑ j ∈ Finset.range (k + 1), c j * r ^ j)]
  · have hr_gt1 : 1 < r := lt_of_le_of_lt hR_ge1 hR_lt
    have htail_le : ∑ j ∈ Finset.range k, |c j * r ^ j| ≤ S * r ^ (k - 1) := by
      calc
        ∑ j ∈ Finset.range k, |c j * r ^ j|
            = ∑ j ∈ Finset.range k, |c j| * r ^ j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (pow_nonneg hr_nn j)]
        _ ≤ ∑ j ∈ Finset.range k, |c j| * r ^ (k - 1) := by
              refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [Finset.mem_range] at hj
              exact pow_le_pow_right₀ hr_gt1.le (Nat.le_sub_one_of_lt hj)
        _ = S * r ^ (k - 1) := (Finset.sum_mul _ _ _).symm
    have hS_mul : S * r ^ (k - 1) ≤ (|c k| / 2) * r ^ k := by
      have hpow_succ : r ^ k = r ^ (k - 1) * r := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
      have h2S : S ≤ (|c k| / 2) * r := by
        have hlt := mul_lt_mul_of_pos_right hR_lt (abs_pos.mpr hc)
        linarith
      calc
        S * r ^ (k - 1) ≤ ((|c k| / 2) * r) * r ^ (k - 1) :=
          mul_le_mul_of_nonneg_right h2S (pow_nonneg hr_nn _)
        _ = (|c k| / 2) * (r ^ (k - 1) * r) := by ring
        _ = (|c k| / 2) * r ^ k := by rw [← hpow_succ]
    have htri : |c k| * r ^ k ≤
        |∑ j ∈ Finset.range (k + 1), c j * r ^ j| + ∑ j ∈ Finset.range k, |c j * r ^ j| := by
      rw [Finset.sum_range_succ, add_comm]
      have habs_lead : |c k * r ^ k| = |c k| * r ^ k := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hr_nn k)]
      have hsub := abs_sub_abs_le_abs_sub (c k * r ^ k) (-∑ j ∈ Finset.range k, c j * r ^ j)
      rw [abs_neg, sub_neg_eq_add, habs_lead, add_comm (c k * r ^ k)] at hsub
      linarith [Finset.abs_sum_le_sum_abs (fun j ↦ c j * r ^ j) (Finset.range k)]
    have hconst_nn : 0 ≤ (|c k| / 2) * R ^ k := by positivity
    linarith [htail_le, hS_mul, htri]

private lemma not_integrable_seriesChangepoint_of_not_scale
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (μ₁ σ₁ μ₂ σ₂ : ℝ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (k : ℕ)
    (hser_not : ¬ Integrable (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
      seriesScaleEstimator k ω.1 ω.2) (twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂)) :
    ¬ Integrable (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
      seriesChangepointEstimator k ω.1 ω.2) (twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂) := by
  let P := twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂
  intro hest_int
  let _ : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩
  let _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  have hi₁ := iIndepFun_fst_twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂
  have hi₂ := iIndepFun_snd_twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂
  have hi₁₂ := indepFun_fst_snd_twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂
  have hx₁ := hasLaw_coord_fst_twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂
  have hx₂ := hasLaw_coord_snd_twoSampleNormalProdMeasure n₁ n₂ μ₁ σ₁ μ₂ σ₂
  have hm1_law := hasLaw_sampleMean_of_iIndepFun hσ₁ hi₁ hx₁
  have hm2_law := hasLaw_sampleMean_of_iIndepFun hσ₂ hi₂ hx₂
  have hm1_int : Integrable (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ sampleMean ω.1) P :=
    (integrable_map_measure aestronglyMeasurable_id hm1_law.aemeasurable).mp
      (hm1_law.map_eq ▸ (memLp_id_gaussianReal 1).integrable le_rfl)
  have hm2_int : Integrable (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ sampleMean ω.2) P :=
    (integrable_map_measure aestronglyMeasurable_id hm2_law.aemeasurable).mp
      (hm2_law.map_eq ▸ (memLp_id_gaussianReal 1).integrable le_rfl)
  have hprod_int : Integrable (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
      (sampleMean ω.1 - sampleMean ω.2) * seriesScaleEstimator k ω.1 ω.2) P := by
    have heq : (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
        (sampleMean ω.1 - sampleMean ω.2) * seriesScaleEstimator k ω.1 ω.2) =
        fun ω ↦ seriesChangepointEstimator k ω.1 ω.2 - sampleMean ω.2 := by
      funext ω
      rw [seriesChangepointEstimator_apply]
      ring
    rw [heq]
    exact hest_int.sub hm2_int
  let c : ℕ → ℝ := fun j ↦ (sampleStdDevRatioMomentFactor n₁ n₂ j)⁻¹
  have hser_meas : Measurable (fun r : ℝ ↦ ∑ j ∈ Finset.range (k + 1), c j * r ^ j) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_id.pow_const j)
  have hind_ds : IndepFun
      (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ sampleMean ω.1 - sampleMean ω.2)
      (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ seriesScaleEstimator k ω.1 ω.2) P := by
    have hbase := (indepFun_twoSample_diffMeans_stdDevRatio_fin hn₁ hn₂ hσ₁ hσ₂
      hi₁ hi₂ hi₁₂ hx₁ hx₂).comp measurable_id hser_meas
    refine hbase.congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun ω ↦ ?_)
    simp only [Function.comp_apply, seriesScaleEstimator_apply, Fintype.card_fin, c]
  have hdiff_law : HasLaw
      (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ sampleMean ω.1 - sampleMean ω.2)
      (gaussianReal (μ₁ - μ₂)
        (⟨σ₁ ^ 2 / (n₁ : ℝ), by positivity⟩ + ⟨σ₂ ^ 2 / (n₂ : ℝ), by positivity⟩)) P := by
    have hneg2 := gaussianReal_neg hm2_law
    have hmean₁ : Measurable (sampleMean : (Fin n₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
    have hmean₂ : Measurable (sampleMean : (Fin n₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
    have hm12 : IndepFun
        (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ sampleMean ω.1)
        (-fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ sampleMean ω.2) P :=
      hi₁₂.comp hmean₁ hmean₂.neg
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hm12 hm1_law hneg2
    refine ⟨(hm1_int.aestronglyMeasurable.sub hm2_int.aestronglyMeasurable).aemeasurable, ?_⟩
    have hfun : ((fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ sampleMean ω.1) +
          -fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ sampleMean ω.2) =
        fun ω ↦ sampleMean ω.1 - sampleMean ω.2 :=
      funext fun ω ↦ (sub_eq_add_neg _ _).symm
    simpa only [hfun, Fintype.card_fin, sub_eq_add_neg] using hadd
  have hnot_zero :
      ¬ (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ sampleMean ω.1 - sampleMean ω.2) =ᵐ[P] 0 := by
    intro hzero
    let v : ℝ≥0 :=
      ⟨σ₁ ^ 2 / (n₁ : ℝ), by positivity⟩ + ⟨σ₂ ^ 2 / (n₂ : ℝ), by positivity⟩
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hv_pos : (0 : ℝ) < v := by
        have hn1 : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
        have hn2 : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
        change 0 < σ₁ ^ 2 / (n₁ : ℝ) + σ₂ ^ 2 / (n₂ : ℝ)
        positivity
      rw [hv0] at hv_pos
      simp at hv_pos
    let _ : NullSingletonClass (gaussianReal (μ₁ - μ₂) v) := nullSingletonClass_gaussianReal hv_ne
    have h0 : P {ω | sampleMean ω.1 - sampleMean ω.2 = 0} = 0 := by
      have hpre : {ω | sampleMean ω.1 - sampleMean ω.2 = 0} =
          (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ sampleMean ω.1 - sampleMean ω.2) ⁻¹' {0} :=
        rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable hdiff_law.aemeasurable
        (measurableSet_singleton 0), hdiff_law.map_eq, measure_singleton]
    have hne0 : P {ω | sampleMean ω.1 - sampleMean ω.2 ≠ 0} = 0 := ae_iff.mp hzero
    have hle : (1 : ℝ≥0∞) ≤ P {ω | sampleMean ω.1 - sampleMean ω.2 = 0} +
        P {ω | sampleMean ω.1 - sampleMean ω.2 ≠ 0} := by
      rw [← measure_univ (μ := P)]
      exact (measure_mono fun ω _ ↦ eq_or_ne _ 0).trans (measure_union_le _ _)
    rw [h0, hne0, add_zero] at hle
    exact absurd hle (by norm_num)
  have hser_aem : AEStronglyMeasurable
      (fun ω : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ seriesScaleEstimator k ω.1 ω.2) P := by
    simp_rw [seriesScaleEstimator_apply, Fintype.card_fin]
    exact (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (((aemeasurable_unbiasedSampleStdDev_comp fun i ↦ (hx₁ i).aemeasurable).div
        (aemeasurable_unbiasedSampleStdDev_comp fun l ↦ (hx₂ l).aemeasurable)).pow_const j
        |>.const_mul _)).aestronglyMeasurable
  exact hser_not (hind_ds.integrable_right_of_integrable_op (· * ·) 1 one_ne_zero
    (fun x y ↦ by simp [eNorm_mul]) hprod_int
    (hm1_int.sub hm2_int).aestronglyMeasurable hser_aem hnot_zero)

/-- Non-integrability counterexample for `n = 20`, `μ₁ = 2`, `σ₁ = 3 / 10`, `μ₂ = 1`, `σ₂ = 1`
with `kBad = max (20 - 2) 500 = 500`: since `500 ≥ 19`, `(s₁ / s₂) ^ 500`,
`seriesScaleEstimator 500`, and `seriesChangepointEstimator 500` fail to be integrable under
`twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1`. -/
theorem erratum_appendix_kmax_nonintegrable_counterexample :
    let P := twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1;
    let kBad := max (20 - 2) 500;
    kBad = 500 ∧
      ¬ Integrable (fun ω : (Fin 20 → ℝ) × (Fin 20 → ℝ) ↦
        (unbiasedSampleStdDev ω.1 / unbiasedSampleStdDev ω.2) ^ kBad) P ∧
      ¬ Integrable (fun ω : (Fin 20 → ℝ) × (Fin 20 → ℝ) ↦
        seriesScaleEstimator kBad ω.1 ω.2) P ∧
      ¬ Integrable (fun ω : (Fin 20 → ℝ) × (Fin 20 → ℝ) ↦
        seriesChangepointEstimator kBad ω.1 ω.2) P := by
  intro P kBad
  have hkBad : kBad = 500 := by decide
  have hi₁ := iIndepFun_fst_twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1
  have hi₂ := iIndepFun_snd_twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1
  have hi₁₂ := indepFun_fst_snd_twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1
  have hx₁ := hasLaw_coord_fst_twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1
  have hx₂ := hasLaw_coord_snd_twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1
  have hpow_not : ¬ Integrable (fun ω : (Fin 20 → ℝ) × (Fin 20 → ℝ) ↦
      (unbiasedSampleStdDev ω.1 / unbiasedSampleStdDev ω.2) ^ kBad) P := by
    rw [integrable_stdDevRatio_pow_iff (by simp [Fintype.card_fin])
      (by simp [Fintype.card_fin]) (by norm_num : (0 : ℝ) < 3 / 10) one_pos
      hi₁ hi₂ hi₁₂ hx₁ hx₂ kBad, Fintype.card_fin, hkBad]
    decide
  let c : ℕ → ℝ := fun j ↦ (sampleStdDevRatioMomentFactor 20 20 j)⁻¹
  have hc_top : c kBad ≠ 0 := by
    have hfac_ne : sampleStdDevRatioMomentFactor 20 20 kBad ≠ 0 := by
      rw [hkBad, sampleStdDevRatioMomentFactor_eq]
      have hnum_gt : (0 : ℝ) < ((20 : ℝ) - 1) / ((20 : ℝ) - 1) := by norm_num
      have hpow_ne : ((((20 : ℝ) - 1) / ((20 : ℝ) - 1)) ^ ((500 : ℝ) / 2)) ≠ 0 :=
        (Real.rpow_pos_of_pos hnum_gt _).ne'
      have hG1 : Real.Gamma (((20 : ℝ) + 500 - 1) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have hG2 : Real.Gamma (((20 : ℝ) - 500 - 1) / 2) ≠ 0 := by
        refine Real.Gamma_ne_zero fun m ↦ ?_
        have hhalf : ((20 : ℝ) - 500 - 1) / 2 = -(481 / 2 : ℝ) := by norm_num
        rw [hhalf]
        intro hm
        have h481 : (481 : ℝ) = 2 * (m : ℝ) := by linarith
        have h481N : 481 = 2 * m := by exact_mod_cast h481
        omega
      have hG3 : Real.Gamma (((20 : ℝ) - 1) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by norm_num)).ne'
      exact div_ne_zero (mul_ne_zero hpow_ne (mul_ne_zero hG1 hG2)) (mul_ne_zero hG3 hG3)
    exact inv_ne_zero hfac_ne
  have hser_not : ¬ Integrable (fun ω : (Fin 20 → ℝ) × (Fin 20 → ℝ) ↦
      seriesScaleEstimator kBad ω.1 ω.2) P := by
    intro hser_int
    obtain ⟨R, _hR_pos, hpoly_bd⟩ := exists_poly_dom_bound c (by rw [hkBad]; decide) hc_top
    have hr_meas : AEMeasurable
        (fun ω : (Fin 20 → ℝ) × (Fin 20 → ℝ) ↦
          unbiasedSampleStdDev ω.1 / unbiasedSampleStdDev ω.2) P :=
      (aemeasurable_unbiasedSampleStdDev_comp fun i ↦ (hx₁ i).aemeasurable).div
        (aemeasurable_unbiasedSampleStdDev_comp fun j ↦ (hx₂ j).aemeasurable)
    have hdom_int : Integrable (fun ω : (Fin 20 → ℝ) × (Fin 20 → ℝ) ↦
        |seriesScaleEstimator kBad ω.1 ω.2| + (|c kBad| / 2) * R ^ kBad) P :=
      hser_int.norm.add (integrable_const _)
    have hpow_scaled : Integrable (fun ω : (Fin 20 → ℝ) × (Fin 20 → ℝ) ↦
        (|c kBad| / 2) * (unbiasedSampleStdDev ω.1 / unbiasedSampleStdDev ω.2) ^ kBad) P := by
      refine hdom_int.mono' ((hr_meas.pow_const kBad).const_mul _).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have hr_nn : 0 ≤ unbiasedSampleStdDev ω.1 / unbiasedSampleStdDev ω.2 :=
        div_nonneg (unbiasedSampleStdDev_nonneg _) (unbiasedSampleStdDev_nonneg _)
      rw [Real.norm_of_nonneg (by positivity)]
      simpa only [seriesScaleEstimator_apply, Fintype.card_fin, c] using hpoly_bd _ hr_nn
    have hunit : IsUnit (|c kBad| / 2) :=
      isUnit_iff_ne_zero.mpr (by positivity)
    exact hpow_not ((integrable_const_mul_iff hunit _).mp hpow_scaled)
  have hest_not : ¬ Integrable (fun ω : (Fin 20 → ℝ) × (Fin 20 → ℝ) ↦
      seriesChangepointEstimator kBad ω.1 ω.2) P :=
    not_integrable_seriesChangepoint_of_not_scale (by decide : 0 < 20) (by decide : 0 < 20)
      2 (3 / 10) 1 1 (by norm_num : (0 : ℝ) < 3 / 10) one_pos kBad hser_not
  exact ⟨hkBad, hpow_not, hser_not, hest_not⟩

/-- Using `simKMax 20 = min (20 - 2) 500 = 18 < 19` restores integrability of
`seriesChangepointEstimator (simKMax 20)` under
`twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1` with exact finite expectation and bias. -/
theorem erratum_appendix_kmax_repair :
    let P := twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1;
    let kOk := simKMax 20;
    kOk = 18 ∧
      Integrable (fun ω : (Fin 20 → ℝ) × (Fin 20 → ℝ) ↦
        seriesChangepointEstimator kOk ω.1 ω.2) P ∧
      ∫ ω : (Fin 20 → ℝ) × (Fin 20 → ℝ),
        seriesChangepointEstimator kOk ω.1 ω.2 ∂P -
          locationScaleChangepoint 2 (3 / 10) 1 1 =
        -((2 - 1 : ℝ) * ((3 / 10 : ℝ) ^ 19 / (1 - 3 / 10))) := by
  intro P kOk
  have hkOk : kOk = 18 := by decide
  have hi₁ := iIndepFun_fst_twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1
  have hi₂ := iIndepFun_snd_twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1
  have hi₁₂ := indepFun_fst_snd_twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1
  have hx₁ := hasLaw_coord_fst_twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1
  have hx₂ := hasLaw_coord_snd_twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1
  have hint := (integral_seriesChangepointEstimator_fin (n₁ := 20) (n₂ := 20)
    (by decide : 1 < 20) (by decide : 1 < 20) (by norm_num : (0 : ℝ) < 3 / 10) one_pos
    hi₁ hi₂ hi₁₂ hx₁ hx₂ (k := kOk) (simKMax_add_one_lt (by decide))).1
  have hbias := bias_seriesChangepointEstimator_fin (n₁ := 20) (n₂ := 20)
    (by decide : 1 < 20) (by decide : 1 < 20)
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) < 1)
    hi₁ hi₂ hi₁₂ hx₁ hx₂ (k := kOk) (simKMax_add_one_lt (by decide))
  refine ⟨hkOk, hint, ?_⟩
  simpa only [hkOk, div_one] using hbias

/-- Combinatorial verification that the simulation parameter lists (`6` values of `n`, `1` of
`μ_C`, `4` of `Δ`, `5` of `σ_C`, and `4` of `α`) yield `480` tuples (`480 ≠ 600`). -/
theorem erratum_table1_count_mismatch :
    table1NValues.length * 1 * table1DeltaValues.length *
        table1SigmaCValues.length * table1AlphaValues.length = 480 ∧
      table1NValues.length * 1 * table1DeltaValues.length *
        table1SigmaCValues.length * table1AlphaValues.length ≠ 600 :=
  ⟨table1CombinationCount_eq, by rw [table1CombinationCount_eq]; decide⟩

end WitnessAndErrata

end Papers.arxiv_2512_08823
