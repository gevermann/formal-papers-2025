module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavlina K. Jordanova and Evelina Veleva,
"IAPO estimators in Exponentiated Fréchet case", arXiv:2506.12743 (v1),
https://arxiv.org/abs/2506.12743v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2506_12743.AsymmetricFences
public import Papers.arxiv_2506_12743.EmpiricalQuantiles

/-!
# Empirical Asymmetric Fences, Outside Frequencies, and IAPO Estimators

This module formalizes Section 3 (lines 166–219) and the distribution-general and deterministic
consistency theory underlying Section 4 of Pavlina K. Jordanova and Evelina Veleva,
*"IAPO estimators in Exponentiated Fréchet case"* (`arXiv:2506.12743v1`):

1. **Empirical asymmetric `p`-fences and outside-value counts and frequencies**:
   `empiricalAsymRightFence`, `empiricalAsymLeftFence`, `empiricalAsymRightOutsideCount`,
   `empiricalAsymLeftOutsideCount`, `empiricalAsymRightOutsideFreq`, and
   `empiricalAsymLeftOutsideFreq`, with equivalent algebraic forms, bridges to `asymRightFence`,
   `asymLeftFence`, `asymRightOutsideProb`, and `asymLeftOutsideProb` on
   `TauCeti.Probability.empiricalMeasureOfFintype`, monotonicity/antitonicity, median and minimum
   bounds, Borel measurability, positive affine equivariance/invariance, and strict fence reversal.
2. **Distribution-general Kolmogorov–Smirnov and Glivenko–Cantelli consistency**:
   Kolmogorov–Smirnov convergence of asymmetric fences and outside probabilities, and almost-sure
   consistency of empirical asymmetric fences and outside frequencies for pairwise independent
   observations with continuous cumulative distribution function strictly increasing on an open
   order-connected full-measure support.
3. **IAPO-NM and IAPO equations, global uniqueness, and deterministic consistency**:
   `IsIapoNmSolution`, `IsIapoSolution`, `iapoLogRatio`,
   logarithmic decoupling into `\label{EqIAPOlambda}` and `\label{EqIAPOalpha}`, strict
   monotonicity of `iapoKernelRatio` on `(0, ∞)`, global uniqueness of positive IAPO solutions,
   totalized estimators `iapoLambda`, `iapoAlpha`, `iapoTailIndex`, and `iapoQuantile`, positive
   affine invariance/equivariance, and filter-general deterministic consistency.

## Main declarations

* `Papers.arxiv_2506_12743.empiricalAsymRightFence`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftFence`,
  `Papers.arxiv_2506_12743.empiricalAsymRightOutsideFreq`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftOutsideFreq`: empirical asymmetric `p`-fences and
  sample outside-value relative frequencies.
* `Papers.arxiv_2506_12743.tendsto_asymRightFence_of_tendsto_kolmogorovSmirnovDist`,
  `Papers.arxiv_2506_12743.tendsto_asymRightOutsideProb_of_tendsto_kolmogorovSmirnovDist`,
  `Papers.arxiv_2506_12743.ae_tendsto_empiricalAsymRightFence`,
  `Papers.arxiv_2506_12743.ae_tendsto_empiricalAsymRightOutsideFreq`: Kolmogorov–Smirnov and
  Glivenko–Cantelli consistency of empirical fences and outside frequencies.
* `Papers.arxiv_2506_12743.IsIapoNmSolution`, `Papers.arxiv_2506_12743.IsIapoSolution`,
  `Papers.arxiv_2506_12743.iapoLogRatio`,
  `Papers.arxiv_2506_12743.isIapoSolution_iff_rpow_and_alpha_eq`: IAPO-NM and IAPO estimation
  equations and exact logarithmic decoupling.
* `Papers.arxiv_2506_12743.iapoKernelRatio`,
  `Papers.arxiv_2506_12743.strictMonoOn_iapoKernelRatio`,
  `Papers.arxiv_2506_12743.IsIapoSolution.unique`: strict monotonicity of the two-fence
  log-survival ratio and global uniqueness of positive `(α, λ)` solutions.
* `Papers.arxiv_2506_12743.iapoLambda`, `Papers.arxiv_2506_12743.iapoAlpha`,
  `Papers.arxiv_2506_12743.iapoTailIndex`, `Papers.arxiv_2506_12743.iapoQuantile`,
  `Papers.arxiv_2506_12743.tendsto_iapoEstimators_of_tendsto`: totalized IAPO estimators and
  deterministic consistency.

## Source correspondence

From `AMEE2025ArXiv.tex` (`arXiv:2506.12743v1`, Sections 3–4,
lines 166–274):

* Empirical asymmetric `p`-fences and outside frequencies (Section 3, lines 166–176):
  `Papers.arxiv_2506_12743.empiricalAsymRightFence`,
  `Papers.arxiv_2506_12743.empiricalAsymRightFence_def`,
  `Papers.arxiv_2506_12743.empiricalAsymRightFence_eq_sub`,
  `Papers.arxiv_2506_12743.empiricalAsymRightFence_eq_median_add`,
  `Papers.arxiv_2506_12743.empiricalAsymRightFence_eq_asymRightFence`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftFence`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftFence_def`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftFence_eq_sub`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftFence_eq_median_sub`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftFence_eq_asymLeftFence`,
  `Papers.arxiv_2506_12743.measurable_empiricalAsymRightFence`,
  `Papers.arxiv_2506_12743.measurable_empiricalAsymLeftFence`,
  `Papers.arxiv_2506_12743.antitoneOn_empiricalAsymRightFence`,
  `Papers.arxiv_2506_12743.monotoneOn_empiricalAsymLeftFence`,
  `Papers.arxiv_2506_12743.empiricalQuantileTypeOne_one_half_le_empiricalAsymRightFence`,
  `Papers.arxiv_2506_12743.orderStatistic_zero_le_empiricalAsymRightFence`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftFence_le_empiricalQuantileTypeOne_one_half`,
  `Papers.arxiv_2506_12743.empiricalAsymRightFence_add_mul`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftFence_add_mul`,
  `Papers.arxiv_2506_12743.empiricalAsymRightOutsideCount`,
  `Papers.arxiv_2506_12743.empiricalAsymRightOutsideCount_def`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftOutsideCount`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftOutsideCount_def`,
  `Papers.arxiv_2506_12743.empiricalAsymRightOutsideFreq`,
  `Papers.arxiv_2506_12743.empiricalAsymRightOutsideFreq_def`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftOutsideFreq`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftOutsideFreq_def`,
  `Papers.arxiv_2506_12743.empiricalAsymRightOutsideFreq_eq_asymRightOutsideProb`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftOutsideFreq_eq_asymLeftOutsideProb`,
  `Papers.arxiv_2506_12743.empiricalAsymRightOutsideFreq_nonneg`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftOutsideFreq_nonneg`,
  `Papers.arxiv_2506_12743.empiricalAsymRightOutsideFreq_le_one_half`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftOutsideFreq_le_one_half`,
  `Papers.arxiv_2506_12743.monotoneOn_empiricalAsymRightOutsideFreq`,
  `Papers.arxiv_2506_12743.monotoneOn_empiricalAsymLeftOutsideFreq`,
  `Papers.arxiv_2506_12743.measurable_empiricalAsymRightOutsideFreq`,
  `Papers.arxiv_2506_12743.measurable_empiricalAsymLeftOutsideFreq`,
  `Papers.arxiv_2506_12743.empiricalAsymRightOutsideFreq_add_mul`,
  `Papers.arxiv_2506_12743.empiricalAsymLeftOutsideFreq_add_mul`,
  `Papers.arxiv_2506_12743.empiricalAsymRightFence_lt_of_outsideFreq_lt`.
* `\label{thesystem}` (Section 3, lines 177–186):
  `Papers.arxiv_2506_12743.IsIapoNmSolution`, `Papers.arxiv_2506_12743.isIapoNmSolution_def`,
  `Papers.arxiv_2506_12743.isIapoNmSolution_iff`,
  `Papers.arxiv_2506_12743.isIapoNmSolution_add_mul_iff`.
* `\label{System}`, and extreme-quantile estimation
  (Section 3, lines 187–219):
  `Papers.arxiv_2506_12743.IsIapoSolution`, `Papers.arxiv_2506_12743.isIapoSolution_def`,
  `Papers.arxiv_2506_12743.isIapoSolution_iff`,
  `Papers.arxiv_2506_12743.isIapoSolution_add_mul_iff`, `Papers.arxiv_2506_12743.iapoLogRatio`,
  `Papers.arxiv_2506_12743.iapoLogRatio_def`, `Papers.arxiv_2506_12743.iapoLogRatio_eq_div`,
  `Papers.arxiv_2506_12743.iapoLogRatio_add_mul`, `Papers.arxiv_2506_12743.one_lt_iapoLogRatio`,
  `Papers.arxiv_2506_12743.isIapoSolution_iff_log_eq`,
  `Papers.arxiv_2506_12743.isIapoSolution_iff_rpow_and_alpha_eq`,
  `Papers.arxiv_2506_12743.iapoKernelRatio`, `Papers.arxiv_2506_12743.iapoKernelRatio_def`,
  `Papers.arxiv_2506_12743.strictMonoOn_iapoKernelRatio`,
  `Papers.arxiv_2506_12743.IsIapoSolution.unique`, `Papers.arxiv_2506_12743.iapoLambda`,
  `Papers.arxiv_2506_12743.iapoLambda_def`, `Papers.arxiv_2506_12743.iapoAlpha`,
  `Papers.arxiv_2506_12743.iapoAlpha_def`, `Papers.arxiv_2506_12743.iapoQuantile`,
  `Papers.arxiv_2506_12743.iapoQuantile_def`,
  `Papers.arxiv_2506_12743.isIapoSolution_iapoAlpha_iapoLambda`,
  `Papers.arxiv_2506_12743.IsIapoSolution.iapoLambda_eq`,
  `Papers.arxiv_2506_12743.IsIapoSolution.iapoAlpha_eq`,
  `Papers.arxiv_2506_12743.iapoLambda_add_mul`, `Papers.arxiv_2506_12743.iapoAlpha_add_mul`,
  `Papers.arxiv_2506_12743.iapoQuantile_add_mul`.
* Tail-index product estimator and consistency of empirical fences, outside frequencies, and IAPO
  estimators (Section 4, lines 250–254):
  `Papers.arxiv_2506_12743.tendsto_asymRightFence_of_tendsto_kolmogorovSmirnovDist`,
  `Papers.arxiv_2506_12743.tendsto_asymLeftFence_of_tendsto_kolmogorovSmirnovDist`,
  `Papers.arxiv_2506_12743.tendsto_asymRightOutsideProb_of_tendsto_kolmogorovSmirnovDist`,
  `Papers.arxiv_2506_12743.tendsto_asymLeftOutsideProb_of_tendsto_kolmogorovSmirnovDist`,
  `Papers.arxiv_2506_12743.ae_tendsto_empiricalAsymRightFence`,
  `Papers.arxiv_2506_12743.ae_tendsto_empiricalAsymLeftFence`,
  `Papers.arxiv_2506_12743.ae_tendsto_empiricalAsymRightOutsideFreq`,
  `Papers.arxiv_2506_12743.ae_tendsto_empiricalAsymLeftOutsideFreq`,
  `Papers.arxiv_2506_12743.iapoTailIndex`, `Papers.arxiv_2506_12743.iapoTailIndex_def`,
  `Papers.arxiv_2506_12743.iapoTailIndex_add_mul`,
  `Papers.arxiv_2506_12743.tendsto_iapoEstimators_of_tendsto`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2506_12743

open ProbabilityTheory

/-! ### Private interval and empirical-measure helpers -/

private lemma mem_Ioo_one_half : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩

private lemma mem_Ioc_one_sub_of_mem_Ioc {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    1 - p ∈ Set.Ioc 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩

private lemma mem_Ioo_one_sub_of_mem_Ioc {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    1 - p ∈ Set.Ioo 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩

private lemma mem_Ioo_of_mem_Ioc {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    p ∈ Set.Ioo 0 1 := ⟨hp.1, hp.2.trans_lt (by norm_num)⟩

private lemma empiricalMeasureOfFintype_real_eq_card_div {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {s : Set ℝ} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real s =
      ((#{j : Fin n | x j ∈ s} : ℕ) : ℝ) / (n : ℝ) := by
  rw [Measure.real, TauCeti.Probability.empiricalMeasureOfFintype_apply hs, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum,
    div_eq_inv_mul]
  · congr 1
    have hsum : (∑ j : Fin n, (s.indicator (1 : ℝ → ℝ≥0∞) (x j)).toReal) =
        ∑ j : Fin n, if x j ∈ s then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hj : x j ∈ s <;> simp [hj]
    rw [hsum, Finset.sum_boole]
  · intro j _; by_cases hj : x j ∈ s <;> simp [hj]

private lemma empiricalMeasure_coe_eq_empiricalMeasureOfFintype (x : ℕ → ℝ) (n : ℕ) :
    (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j : Fin (n + 1) ↦ x j) : Measure ℝ) := by
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm

private lemma affine_sub_div_eq (a b x m σ : ℝ) (hb : b ≠ 0) :
    (a + b * x - (a + b * m)) / (b * σ) = (x - m) / σ := by
  have hsub : a + b * x - (a + b * m) = b * (x - m) := by ring
  rw [hsub, mul_div_mul_left _ _ hb]

/-! ### Empirical Asymmetric `p`-Fences and Sample Outside Frequencies -/

section EmpiricalAsymmetricFences

variable {n : ℕ} [NeZero n]

/-- Empirical asymmetric right `p`-fence `R_n^A(p)` of a nonempty finite sample `x : Fin n → ℝ`. -/
def empiricalAsymRightFence (x : Fin n → ℝ) (p : ℝ) : ℝ :=
  empiricalQuantileTypeOne x (1 - p) +
    2 * ((1 - p) / p) * (empiricalQuantileTypeOne x (1 - p) - empiricalQuantileTypeOne x (1 / 2))

/-- Explicit unfolding of `Papers.arxiv_2506_12743.empiricalAsymRightFence`. -/
theorem empiricalAsymRightFence_def (x : Fin n → ℝ) (p : ℝ) :
    empiricalAsymRightFence x p = empiricalQuantileTypeOne x (1 - p) +
      2 * ((1 - p) / p) *
        (empiricalQuantileTypeOne x (1 - p) - empiricalQuantileTypeOne x (1 / 2)) := by rfl

/-- Linear-combination form of `Papers.arxiv_2506_12743.empiricalAsymRightFence` for `p ≠ 0`. -/
theorem empiricalAsymRightFence_eq_sub (x : Fin n → ℝ) {p : ℝ} (hp : p ≠ 0) :
    empiricalAsymRightFence x p = ((2 - p) / p) * empiricalQuantileTypeOne x (1 - p) -
      2 * ((1 - p) / p) * empiricalQuantileTypeOne x (1 / 2) := by
  rw [empiricalAsymRightFence_def]; field_simp [hp]; ring

/-- Median-centered form of `Papers.arxiv_2506_12743.empiricalAsymRightFence` for `p ≠ 0`. -/
theorem empiricalAsymRightFence_eq_median_add (x : Fin n → ℝ) {p : ℝ} (hp : p ≠ 0) :
    empiricalAsymRightFence x p = empiricalQuantileTypeOne x (1 / 2) +
      ((2 - p) / p) *
        (empiricalQuantileTypeOne x (1 - p) - empiricalQuantileTypeOne x (1 / 2)) := by
  rw [empiricalAsymRightFence_def]; field_simp [hp]; ring

/-- On `p ∈ Set.Ioc 0 (1 / 2)`, `empiricalAsymRightFence` coincides with `asymRightFence` of
`TauCeti.Probability.empiricalMeasureOfFintype x`. -/
theorem empiricalAsymRightFence_eq_asymRightFence (x : Fin n → ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    empiricalAsymRightFence x p =
      asymRightFence (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) p := by
  rw [empiricalAsymRightFence_def, asymRightFence_def,
    empiricalQuantileTypeOne_eq_quantile x (mem_Ioc_one_sub_of_mem_Ioc hp),
    empiricalQuantileTypeOne_eq_quantile x ⟨by norm_num, by norm_num⟩]

/-- Empirical asymmetric left `p`-fence `L_n^A(p)` of a nonempty finite sample `x : Fin n → ℝ`. -/
def empiricalAsymLeftFence (x : Fin n → ℝ) (p : ℝ) : ℝ :=
  empiricalQuantileTypeOne x p -
    2 * ((1 - p) / p) * (empiricalQuantileTypeOne x (1 / 2) - empiricalQuantileTypeOne x p)

/-- Explicit unfolding of `Papers.arxiv_2506_12743.empiricalAsymLeftFence`. -/
theorem empiricalAsymLeftFence_def (x : Fin n → ℝ) (p : ℝ) :
    empiricalAsymLeftFence x p = empiricalQuantileTypeOne x p -
      2 * ((1 - p) / p) * (empiricalQuantileTypeOne x (1 / 2) - empiricalQuantileTypeOne x p) := by
  rfl

/-- Linear-combination form of `Papers.arxiv_2506_12743.empiricalAsymLeftFence` for `p ≠ 0`. -/
theorem empiricalAsymLeftFence_eq_sub (x : Fin n → ℝ) {p : ℝ} (hp : p ≠ 0) :
    empiricalAsymLeftFence x p = ((2 - p) / p) * empiricalQuantileTypeOne x p -
      2 * ((1 - p) / p) * empiricalQuantileTypeOne x (1 / 2) := by
  rw [empiricalAsymLeftFence_def]; field_simp [hp]; ring

/-- Median-centered form of `Papers.arxiv_2506_12743.empiricalAsymLeftFence` for `p ≠ 0`. -/
theorem empiricalAsymLeftFence_eq_median_sub (x : Fin n → ℝ) {p : ℝ} (hp : p ≠ 0) :
    empiricalAsymLeftFence x p = empiricalQuantileTypeOne x (1 / 2) -
      ((2 - p) / p) * (empiricalQuantileTypeOne x (1 / 2) - empiricalQuantileTypeOne x p) := by
  rw [empiricalAsymLeftFence_def]; field_simp [hp]; ring

/-- On `p ∈ Set.Ioc 0 (1 / 2)`, `empiricalAsymLeftFence` coincides with `asymLeftFence` of
`TauCeti.Probability.empiricalMeasureOfFintype x`. -/
theorem empiricalAsymLeftFence_eq_asymLeftFence (x : Fin n → ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    empiricalAsymLeftFence x p =
      asymLeftFence (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) p := by
  rw [empiricalAsymLeftFence_def, asymLeftFence_def,
    empiricalQuantileTypeOne_eq_quantile x ⟨hp.1, hp.2.trans (by norm_num)⟩,
    empiricalQuantileTypeOne_eq_quantile x ⟨by norm_num, by norm_num⟩]

/-- For every fixed `p ∈ ℝ`, `x ↦ empiricalAsymRightFence x p` is Borel measurable. -/
@[fun_prop]
theorem measurable_empiricalAsymRightFence (p : ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ empiricalAsymRightFence x p) := by
  simp_rw [empiricalAsymRightFence_def]; fun_prop

/-- For every fixed `p ∈ ℝ`, `x ↦ empiricalAsymLeftFence x p` is Borel measurable. -/
@[fun_prop]
theorem measurable_empiricalAsymLeftFence (p : ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ empiricalAsymLeftFence x p) := by
  simp_rw [empiricalAsymLeftFence_def]; fun_prop

/-- `Papers.arxiv_2506_12743.empiricalAsymRightFence x` is antitone on `Set.Ioc 0 (1 / 2)`. -/
theorem antitoneOn_empiricalAsymRightFence (x : Fin n → ℝ) :
    AntitoneOn (empiricalAsymRightFence x) (Set.Ioc 0 (1 / 2)) := fun _ hp₁ _ hp₂ hp ↦ by
  rw [empiricalAsymRightFence_eq_asymRightFence x hp₁,
    empiricalAsymRightFence_eq_asymRightFence x hp₂]
  exact antitoneOn_asymRightFence _ hp₁ hp₂ hp

/-- `Papers.arxiv_2506_12743.empiricalAsymLeftFence x` is monotone on `Set.Ioc 0 (1 / 2)`. -/
theorem monotoneOn_empiricalAsymLeftFence (x : Fin n → ℝ) :
    MonotoneOn (empiricalAsymLeftFence x) (Set.Ioc 0 (1 / 2)) := fun _ hp₁ _ hp₂ hp ↦ by
  rw [empiricalAsymLeftFence_eq_asymLeftFence x hp₁,
    empiricalAsymLeftFence_eq_asymLeftFence x hp₂]
  exact monotoneOn_asymLeftFence _ hp₁ hp₂ hp

/-- For `p ∈ Set.Ioc 0 (1 / 2)`, `empiricalAsymRightFence x p` is at least the sample median. -/
theorem empiricalQuantileTypeOne_one_half_le_empiricalAsymRightFence (x : Fin n → ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    empiricalQuantileTypeOne x (1 / 2) ≤ empiricalAsymRightFence x p := by
  rw [empiricalQuantileTypeOne_eq_quantile x ⟨by norm_num, by norm_num⟩,
    empiricalAsymRightFence_eq_asymRightFence x hp]
  exact quantile_one_half_le_asymRightFence _ hp

/-- For `p ∈ Set.Ioc 0 (1 / 2)`, `empiricalAsymRightFence x p` is at least the sample minimum. -/
theorem orderStatistic_zero_le_empiricalAsymRightFence (x : Fin n → ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    TauCeti.orderStatistic 0 x ≤ empiricalAsymRightFence x p := by
  have hmin : TauCeti.orderStatistic 0 x ≤ empiricalQuantileTypeOne x (1 / 2) := by
    rw [← empiricalQuantileTypeOne_zero x]
    exact monotoneOn_empiricalQuantileTypeOne x ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  exact hmin.trans (empiricalQuantileTypeOne_one_half_le_empiricalAsymRightFence x hp)

/-- For `p ∈ Set.Ioc 0 (1 / 2)`, `empiricalAsymLeftFence x p` is at most the sample median. -/
theorem empiricalAsymLeftFence_le_empiricalQuantileTypeOne_one_half (x : Fin n → ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    empiricalAsymLeftFence x p ≤ empiricalQuantileTypeOne x (1 / 2) := by
  rw [empiricalQuantileTypeOne_eq_quantile x ⟨by norm_num, by norm_num⟩,
    empiricalAsymLeftFence_eq_asymLeftFence x hp]
  exact asymLeftFence_le_quantile_one_half _ hp

/-- Positive affine equivariance of `empiricalAsymRightFence` on `p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem empiricalAsymRightFence_add_mul (x : Fin n → ℝ) (m : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    empiricalAsymRightFence (fun j ↦ m + σ * x j) p = m + σ * empiricalAsymRightFence x p := by
  rw [empiricalAsymRightFence_def, empiricalAsymRightFence_def,
    empiricalQuantileTypeOne_add_mul x m hσ ⟨by linarith [hp.2], by linarith [hp.1]⟩,
    empiricalQuantileTypeOne_add_mul x m hσ ⟨by norm_num, by norm_num⟩]; ring

/-- Positive affine equivariance of `empiricalAsymLeftFence` on `p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem empiricalAsymLeftFence_add_mul (x : Fin n → ℝ) (m : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    empiricalAsymLeftFence (fun j ↦ m + σ * x j) p = m + σ * empiricalAsymLeftFence x p := by
  rw [empiricalAsymLeftFence_def, empiricalAsymLeftFence_def,
    empiricalQuantileTypeOne_add_mul x m hσ ⟨hp.1.le, hp.2.trans (by norm_num)⟩,
    empiricalQuantileTypeOne_add_mul x m hσ ⟨by norm_num, by norm_num⟩]; ring

/-- Sample count `n_R^A(p, n)` of empirical asymmetric right `p`-outside values. -/
def empiricalAsymRightOutsideCount (x : Fin n → ℝ) (p : ℝ) : ℕ :=
  #{j : Fin n | empiricalAsymRightFence x p < x j}

/-- Explicit unfolding of `Papers.arxiv_2506_12743.empiricalAsymRightOutsideCount`. -/
theorem empiricalAsymRightOutsideCount_def (x : Fin n → ℝ) (p : ℝ) :
    empiricalAsymRightOutsideCount x p = #{j : Fin n | empiricalAsymRightFence x p < x j} := by rfl

/-- Sample count of empirical asymmetric left `p`-outside values. -/
def empiricalAsymLeftOutsideCount (x : Fin n → ℝ) (p : ℝ) : ℕ :=
  #{j : Fin n | x j < empiricalAsymLeftFence x p}

/-- Explicit unfolding of `Papers.arxiv_2506_12743.empiricalAsymLeftOutsideCount`. -/
theorem empiricalAsymLeftOutsideCount_def (x : Fin n → ℝ) (p : ℝ) :
    empiricalAsymLeftOutsideCount x p = #{j : Fin n | x j < empiricalAsymLeftFence x p} := by rfl

/-- Relative frequency `\hat{p}_R^A(p, n)` of empirical asymmetric right `p`-outside values. -/
def empiricalAsymRightOutsideFreq (x : Fin n → ℝ) (p : ℝ) : ℝ :=
  (empiricalAsymRightOutsideCount x p : ℝ) / (n : ℝ)

/-- Explicit unfolding of `Papers.arxiv_2506_12743.empiricalAsymRightOutsideFreq`. -/
theorem empiricalAsymRightOutsideFreq_def (x : Fin n → ℝ) (p : ℝ) :
    empiricalAsymRightOutsideFreq x p = (empiricalAsymRightOutsideCount x p : ℝ) / (n : ℝ) := by rfl

/-- Relative frequency of empirical asymmetric left `p`-outside values. -/
def empiricalAsymLeftOutsideFreq (x : Fin n → ℝ) (p : ℝ) : ℝ :=
  (empiricalAsymLeftOutsideCount x p : ℝ) / (n : ℝ)

/-- Explicit unfolding of `Papers.arxiv_2506_12743.empiricalAsymLeftOutsideFreq`. -/
theorem empiricalAsymLeftOutsideFreq_def (x : Fin n → ℝ) (p : ℝ) :
    empiricalAsymLeftOutsideFreq x p = (empiricalAsymLeftOutsideCount x p : ℝ) / (n : ℝ) := by rfl

/-- On `p ∈ Set.Ioc 0 (1 / 2)`, `empiricalAsymRightOutsideFreq` coincides with
`asymRightOutsideProb` of `TauCeti.Probability.empiricalMeasureOfFintype x`. -/
theorem empiricalAsymRightOutsideFreq_eq_asymRightOutsideProb (x : Fin n → ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    empiricalAsymRightOutsideFreq x p =
      asymRightOutsideProb (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) p := by
  rw [empiricalAsymRightOutsideFreq_def, empiricalAsymRightOutsideCount_def,
    asymRightOutsideProb_def, ← empiricalAsymRightFence_eq_asymRightFence x hp,
    empiricalMeasureOfFintype_real_eq_card_div x measurableSet_Ioi]; rfl

/-- On `p ∈ Set.Ioc 0 (1 / 2)`, `empiricalAsymLeftOutsideFreq` coincides with
`asymLeftOutsideProb` of `TauCeti.Probability.empiricalMeasureOfFintype x`. -/
theorem empiricalAsymLeftOutsideFreq_eq_asymLeftOutsideProb (x : Fin n → ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    empiricalAsymLeftOutsideFreq x p =
      asymLeftOutsideProb (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) p := by
  rw [empiricalAsymLeftOutsideFreq_def, empiricalAsymLeftOutsideCount_def,
    asymLeftOutsideProb_def, ← empiricalAsymLeftFence_eq_asymLeftFence x hp,
    empiricalMeasureOfFintype_real_eq_card_div x measurableSet_Iio]; rfl

/-- `Papers.arxiv_2506_12743.empiricalAsymRightOutsideFreq` is always nonnegative. -/
theorem empiricalAsymRightOutsideFreq_nonneg (x : Fin n → ℝ) (p : ℝ) :
    0 ≤ empiricalAsymRightOutsideFreq x p := by rw [empiricalAsymRightOutsideFreq_def]; positivity

/-- `Papers.arxiv_2506_12743.empiricalAsymLeftOutsideFreq` is always nonnegative. -/
theorem empiricalAsymLeftOutsideFreq_nonneg (x : Fin n → ℝ) (p : ℝ) :
    0 ≤ empiricalAsymLeftOutsideFreq x p := by rw [empiricalAsymLeftOutsideFreq_def]; positivity

/-- For `p ∈ Set.Ioc 0 (1 / 2)`, `empiricalAsymRightOutsideFreq x p ≤ 1 / 2`. -/
theorem empiricalAsymRightOutsideFreq_le_one_half (x : Fin n → ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    empiricalAsymRightOutsideFreq x p ≤ 1 / 2 := by
  rw [empiricalAsymRightOutsideFreq_eq_asymRightOutsideProb x hp]
  exact asymRightOutsideProb_le_one_half _ hp

/-- For `p ∈ Set.Ioc 0 (1 / 2)`, `empiricalAsymLeftOutsideFreq x p ≤ 1 / 2`. -/
theorem empiricalAsymLeftOutsideFreq_le_one_half (x : Fin n → ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    empiricalAsymLeftOutsideFreq x p ≤ 1 / 2 := by
  rw [empiricalAsymLeftOutsideFreq_eq_asymLeftOutsideProb x hp]
  exact asymLeftOutsideProb_le_one_half _ hp

/-- `Papers.arxiv_2506_12743.empiricalAsymRightOutsideFreq x` is monotone on `Set.Ioc 0 (1 / 2)`.
`Papers.arxiv_2506_12743.empiricalAsymRightOutsideFreq x` is monotone on `Set.Ioc 0 (1 / 2)`. -/
theorem monotoneOn_empiricalAsymRightOutsideFreq (x : Fin n → ℝ) :
    MonotoneOn (empiricalAsymRightOutsideFreq x) (Set.Ioc 0 (1 / 2)) := fun _ hp₁ _ hp₂ hp ↦ by
  rw [empiricalAsymRightOutsideFreq_eq_asymRightOutsideProb x hp₁,
    empiricalAsymRightOutsideFreq_eq_asymRightOutsideProb x hp₂]
  exact monotoneOn_asymRightOutsideProb _ hp₁ hp₂ hp

/-- `Papers.arxiv_2506_12743.empiricalAsymLeftOutsideFreq x` is monotone on `Set.Ioc 0 (1 / 2)`.
`Papers.arxiv_2506_12743.empiricalAsymLeftOutsideFreq x` is monotone on `Set.Ioc 0 (1 / 2)`. -/
theorem monotoneOn_empiricalAsymLeftOutsideFreq (x : Fin n → ℝ) :
    MonotoneOn (empiricalAsymLeftOutsideFreq x) (Set.Ioc 0 (1 / 2)) := fun _ hp₁ _ hp₂ hp ↦ by
  rw [empiricalAsymLeftOutsideFreq_eq_asymLeftOutsideProb x hp₁,
    empiricalAsymLeftOutsideFreq_eq_asymLeftOutsideProb x hp₂]
  exact monotoneOn_asymLeftOutsideProb _ hp₁ hp₂ hp

/-- For every fixed `p ∈ ℝ`, `x ↦ empiricalAsymRightOutsideFreq x p` is Borel measurable. -/
@[fun_prop]
theorem measurable_empiricalAsymRightOutsideFreq (p : ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ empiricalAsymRightOutsideFreq x p) := by
  have heq : (fun x : Fin n → ℝ ↦ empiricalAsymRightOutsideFreq x p) = fun x ↦ ((∑ j : Fin n,
      (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℕ)
        (x j - empiricalAsymRightFence x p) : ℕ) : ℝ) / n := by
    ext x
    rw [empiricalAsymRightOutsideFreq_def, empiricalAsymRightOutsideCount_def, Finset.card_filter]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_Ioi, Pi.one_apply, sub_pos]
  rw [heq]
  exact (measurable_from_top.comp (Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_const.indicator measurableSet_Ioi).comp
      ((measurable_pi_apply j).sub (measurable_empiricalAsymRightFence p)))).div_const _

/-- For every fixed `p ∈ ℝ`, `x ↦ empiricalAsymLeftOutsideFreq x p` is Borel measurable. -/
@[fun_prop]
theorem measurable_empiricalAsymLeftOutsideFreq (p : ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ empiricalAsymLeftOutsideFreq x p) := by
  have heq : (fun x : Fin n → ℝ ↦ empiricalAsymLeftOutsideFreq x p) = fun x ↦ ((∑ j : Fin n,
      (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℕ) (empiricalAsymLeftFence x p - x j) : ℕ) : ℝ) / n := by
    ext x
    rw [empiricalAsymLeftOutsideFreq_def, empiricalAsymLeftOutsideCount_def, Finset.card_filter]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_Ioi, Pi.one_apply, sub_pos]
  rw [heq]
  exact (measurable_from_top.comp (Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_const.indicator measurableSet_Ioi).comp
      ((measurable_empiricalAsymLeftFence p).sub (measurable_pi_apply j)))).div_const _

/-- Location-scale invariance of `empiricalAsymRightOutsideFreq` on `p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem empiricalAsymRightOutsideFreq_add_mul (x : Fin n → ℝ) (m : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    empiricalAsymRightOutsideFreq (fun j ↦ m + σ * x j) p = empiricalAsymRightOutsideFreq x p := by
  rw [empiricalAsymRightOutsideFreq_def, empiricalAsymRightOutsideFreq_def,
    empiricalAsymRightOutsideCount_def, empiricalAsymRightOutsideCount_def]
  congr 3; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    empiricalAsymRightFence_add_mul x m hσ hp, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hσ]

/-- Location-scale invariance of `empiricalAsymLeftOutsideFreq` on `p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem empiricalAsymLeftOutsideFreq_add_mul (x : Fin n → ℝ) (m : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    empiricalAsymLeftOutsideFreq (fun j ↦ m + σ * x j) p = empiricalAsymLeftOutsideFreq x p := by
  rw [empiricalAsymLeftOutsideFreq_def, empiricalAsymLeftOutsideFreq_def,
    empiricalAsymLeftOutsideCount_def, empiricalAsymLeftOutsideCount_def]
  congr 3; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    empiricalAsymLeftFence_add_mul x m hσ hp, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hσ]

/-- Strict fence reversal: if `empiricalAsymRightOutsideFreq x p₁ <
empiricalAsymRightOutsideFreq x p₂`, then `empiricalAsymRightFence x p₂ <
empiricalAsymRightFence x p₁`. -/
theorem empiricalAsymRightFence_lt_of_outsideFreq_lt {x : Fin n → ℝ} {p₁ p₂ : ℝ}
    (h : empiricalAsymRightOutsideFreq x p₁ < empiricalAsymRightOutsideFreq x p₂) :
    empiricalAsymRightFence x p₂ < empiricalAsymRightFence x p₁ := by
  refine lt_of_not_ge fun hle ↦ h.not_ge ?_
  rw [empiricalAsymRightOutsideFreq_def, empiricalAsymRightOutsideFreq_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg n)
  rw [empiricalAsymRightOutsideCount_def, empiricalAsymRightOutsideCount_def]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hle.trans_lt hj

end EmpiricalAsymmetricFences

/-! ### Distribution-General Kolmogorov–Smirnov and Glivenko–Cantelli Consistency -/

section EmpiricalConsistency

/-- Kolmogorov–Smirnov convergence of asymmetric right `p`-fences on `p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem tendsto_asymRightFence_of_tendsto_kolmogorovSmirnovDist
    {ι : Type*} {l : Filter ι} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ_cont : Continuous (cdf Q)) {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected)
    (hQs : ∀ᵐ y ∂Q, y ∈ s) (hmono : StrictMonoOn (cdf Q) s) {ν : ι → Measure ℝ}
    (hks : Tendsto (fun a ↦ kolmogorovSmirnovDist (ν a) Q) l (𝓝 0))
    {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    Tendsto (fun a ↦ asymRightFence (ν a) p) l (𝓝 (asymRightFence Q p)) := by
  simp_rw [asymRightFence_def]
  have hq₁ := tendsto_quantile_of_tendsto_kolmogorovSmirnovDist_of_strictMonoOn
    hQ_cont hs hs_ord hQs hmono hks (mem_Ioo_one_sub_of_mem_Ioc hp)
  have hq₂ := tendsto_quantile_of_tendsto_kolmogorovSmirnovDist_of_strictMonoOn
    hQ_cont hs hs_ord hQs hmono hks mem_Ioo_one_half
  exact hq₁.add ((hq₁.sub hq₂).const_mul (2 * ((1 - p) / p)))

/-- Kolmogorov–Smirnov convergence of asymmetric left `p`-fences on `p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem tendsto_asymLeftFence_of_tendsto_kolmogorovSmirnovDist
    {ι : Type*} {l : Filter ι} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ_cont : Continuous (cdf Q)) {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected)
    (hQs : ∀ᵐ y ∂Q, y ∈ s) (hmono : StrictMonoOn (cdf Q) s) {ν : ι → Measure ℝ}
    (hks : Tendsto (fun a ↦ kolmogorovSmirnovDist (ν a) Q) l (𝓝 0))
    {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    Tendsto (fun a ↦ asymLeftFence (ν a) p) l (𝓝 (asymLeftFence Q p)) := by
  simp_rw [asymLeftFence_def]
  have hq₁ := tendsto_quantile_of_tendsto_kolmogorovSmirnovDist_of_strictMonoOn
    hQ_cont hs hs_ord hQs hmono hks (mem_Ioo_of_mem_Ioc hp)
  have hq₂ := tendsto_quantile_of_tendsto_kolmogorovSmirnovDist_of_strictMonoOn
    hQ_cont hs hs_ord hQs hmono hks mem_Ioo_one_half
  exact hq₁.sub ((hq₂.sub hq₁).const_mul (2 * ((1 - p) / p)))

/-- Kolmogorov–Smirnov convergence of asymmetric right `p`-outside probabilities on
`p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem tendsto_asymRightOutsideProb_of_tendsto_kolmogorovSmirnovDist
    {ι : Type*} {l : Filter ι} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ_cont : Continuous (cdf Q)) {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected)
    (hQs : ∀ᵐ y ∂Q, y ∈ s) (hmono : StrictMonoOn (cdf Q) s)
    {ν : ι → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]
    (hks : Tendsto (fun a ↦ kolmogorovSmirnovDist (ν a) Q) l (𝓝 0))
    {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    Tendsto (fun a ↦ asymRightOutsideProb (ν a) p) l (𝓝 (asymRightOutsideProb Q p)) := by
  simp_rw [asymRightOutsideProb_def]
  exact tendsto_measureReal_Ioi_of_tendsto_kolmogorovSmirnovDist hQ_cont hks
    (tendsto_asymRightFence_of_tendsto_kolmogorovSmirnovDist hQ_cont hs hs_ord hQs hmono hks hp)

/-- Kolmogorov–Smirnov convergence of asymmetric left `p`-outside probabilities on
`p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem tendsto_asymLeftOutsideProb_of_tendsto_kolmogorovSmirnovDist
    {ι : Type*} {l : Filter ι} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ_cont : Continuous (cdf Q)) {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected)
    (hQs : ∀ᵐ y ∂Q, y ∈ s) (hmono : StrictMonoOn (cdf Q) s)
    {ν : ι → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]
    (hks : Tendsto (fun a ↦ kolmogorovSmirnovDist (ν a) Q) l (𝓝 0))
    {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    Tendsto (fun a ↦ asymLeftOutsideProb (ν a) p) l (𝓝 (asymLeftOutsideProb Q p)) := by
  simp_rw [asymLeftOutsideProb_def]
  exact tendsto_measureReal_Iio_of_tendsto_kolmogorovSmirnovDist hQ_cont hks
    (tendsto_asymLeftFence_of_tendsto_kolmogorovSmirnovDist hQ_cont hs hs_ord hQs hmono hks hp)

/-- Strong consistency of `empiricalAsymRightFence` for pairwise independent observations with
common marginal law `Q` on `p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem ae_tendsto_empiricalAsymRightFence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ_cont : Continuous (cdf Q))
    {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected) (hQs : ∀ᵐ y ∂Q, y ∈ s)
    (hmono : StrictMonoOn (cdf Q) s) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, P.map (X i) = Q) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ empiricalAsymRightFence (fun j : Fin (n + 1) ↦ X j ω) p)
      atTop (𝓝 (asymRightFence Q p)) := by
  filter_upwards [tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae hX hmap hindep] with ω hω
  refine (tendsto_asymRightFence_of_tendsto_kolmogorovSmirnovDist
    hQ_cont hs hs_ord hQs hmono hω hp).congr fun n ↦ ?_
  rw [empiricalMeasure_coe_eq_empiricalMeasureOfFintype,
    ← empiricalAsymRightFence_eq_asymRightFence _ hp]

/-- Strong consistency of `empiricalAsymLeftFence` for pairwise independent observations with
common marginal law `Q` on `p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem ae_tendsto_empiricalAsymLeftFence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ_cont : Continuous (cdf Q))
    {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected) (hQs : ∀ᵐ y ∂Q, y ∈ s)
    (hmono : StrictMonoOn (cdf Q) s) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, P.map (X i) = Q) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ empiricalAsymLeftFence (fun j : Fin (n + 1) ↦ X j ω) p)
      atTop (𝓝 (asymLeftFence Q p)) := by
  filter_upwards [tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae hX hmap hindep] with ω hω
  refine (tendsto_asymLeftFence_of_tendsto_kolmogorovSmirnovDist
    hQ_cont hs hs_ord hQs hmono hω hp).congr fun n ↦ ?_
  rw [empiricalMeasure_coe_eq_empiricalMeasureOfFintype,
    ← empiricalAsymLeftFence_eq_asymLeftFence _ hp]

/-- Strong consistency of `empiricalAsymRightOutsideFreq` for pairwise independent observations
with common marginal law `Q` on `p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem ae_tendsto_empiricalAsymRightOutsideFreq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ_cont : Continuous (cdf Q))
    {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected) (hQs : ∀ᵐ y ∂Q, y ∈ s)
    (hmono : StrictMonoOn (cdf Q) s) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, P.map (X i) = Q) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ empiricalAsymRightOutsideFreq (fun j : Fin (n + 1) ↦ X j ω) p)
      atTop (𝓝 (asymRightOutsideProb Q p)) := by
  filter_upwards [tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae hX hmap hindep] with ω hω
  refine (tendsto_asymRightOutsideProb_of_tendsto_kolmogorovSmirnovDist
    hQ_cont hs hs_ord hQs hmono hω hp).congr fun n ↦ ?_
  rw [empiricalMeasure_coe_eq_empiricalMeasureOfFintype,
    ← empiricalAsymRightOutsideFreq_eq_asymRightOutsideProb _ hp]

/-- Strong consistency of `empiricalAsymLeftOutsideFreq` for pairwise independent observations
with common marginal law `Q` on `p ∈ Set.Ioc 0 (1 / 2)`. -/
theorem ae_tendsto_empiricalAsymLeftOutsideFreq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ_cont : Continuous (cdf Q))
    {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected) (hQs : ∀ᵐ y ∂Q, y ∈ s)
    (hmono : StrictMonoOn (cdf Q) s) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, P.map (X i) = Q) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ empiricalAsymLeftOutsideFreq (fun j : Fin (n + 1) ↦ X j ω) p)
      atTop (𝓝 (asymLeftOutsideProb Q p)) := by
  filter_upwards [tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae hX hmap hindep] with ω hω
  refine (tendsto_asymLeftOutsideProb_of_tendsto_kolmogorovSmirnovDist
    hQ_cont hs hs_ord hQs hmono hω hp).congr fun n ↦ ?_
  rw [empiricalMeasure_coe_eq_empiricalMeasureOfFintype,
    ← empiricalAsymLeftOutsideFreq_eq_asymLeftOutsideProb _ hp]

end EmpiricalConsistency

/-! ### IAPO-NM and IAPO Equations and Logarithmic Decoupling -/

section IapoEquations

variable {n : ℕ} [NeZero n]

/-- Solution predicate for the location-scale-free IAPO-NM equations. -/
def IsIapoNmSolution (x : Fin n → ℝ) (p₁ p₂ α lam : ℝ) : Prop :=
  0 < α ∧ 0 < lam ∧
    empiricalAsymRightOutsideFreq x p₁ =
      (1 - Real.exp (-((((2 - p₁) / p₁) * (-Real.log (1 - p₁ ^ (1 / α))) ^ (-1 / lam) -
        2 * ((1 - p₁) / p₁) * (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)) ^ (-lam)))) ^ α ∧
    empiricalAsymRightOutsideFreq x p₂ =
      (1 - Real.exp (-((((2 - p₂) / p₂) * (-Real.log (1 - p₂ ^ (1 / α))) ^ (-1 / lam) -
        2 * ((1 - p₂) / p₂) * (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)) ^ (-lam)))) ^ α

/-- Explicit unfolding of `Papers.arxiv_2506_12743.IsIapoNmSolution`. -/
theorem isIapoNmSolution_def (x : Fin n → ℝ) (p₁ p₂ α lam : ℝ) :
    IsIapoNmSolution x p₁ p₂ α lam = (0 < α ∧ 0 < lam ∧
      empiricalAsymRightOutsideFreq x p₁ =
        (1 - Real.exp (-((((2 - p₁) / p₁) * (-Real.log (1 - p₁ ^ (1 / α))) ^ (-1 / lam) -
          2 * ((1 - p₁) / p₁) * (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)) ^ (-lam)))) ^ α ∧
      empiricalAsymRightOutsideFreq x p₂ =
        (1 - Real.exp (-((((2 - p₂) / p₂) * (-Real.log (1 - p₂ ^ (1 / α))) ^ (-1 / lam) -
          2 * ((1 - p₂) / p₂) * (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)) ^ (-lam)))) ^
          α) := by rfl

@[simp, grind =]
theorem isIapoNmSolution_iff {x : Fin n → ℝ} {p₁ p₂ α lam : ℝ} :
    IsIapoNmSolution x p₁ p₂ α lam ↔ 0 < α ∧ 0 < lam ∧
      empiricalAsymRightOutsideFreq x p₁ =
        (1 - Real.exp (-((((2 - p₁) / p₁) * (-Real.log (1 - p₁ ^ (1 / α))) ^ (-1 / lam) -
          2 * ((1 - p₁) / p₁) * (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)) ^ (-lam)))) ^ α ∧
      empiricalAsymRightOutsideFreq x p₂ =
        (1 - Real.exp (-((((2 - p₂) / p₂) * (-Real.log (1 - p₂ ^ (1 / α))) ^ (-1 / lam) -
          2 * ((1 - p₂) / p₂) * (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)) ^ (-lam)))) ^
          α := by rfl

/-- Location-scale invariance of `IsIapoNmSolution` on `p₁, p₂ ∈ Set.Ioc 0 (1 / 2)`. -/
theorem isIapoNmSolution_add_mul_iff (x : Fin n → ℝ) (m : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioc 0 (1 / 2)) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2)) (α lam : ℝ) :
    IsIapoNmSolution (fun j ↦ m + σ * x j) p₁ p₂ α lam ↔ IsIapoNmSolution x p₁ p₂ α lam := by
  simp only [isIapoNmSolution_iff, empiricalAsymRightOutsideFreq_add_mul x m hσ hp₁,
    empiricalAsymRightOutsideFreq_add_mul x m hσ hp₂]

/-- Solution predicate for the auxiliary-fence IAPO equations. -/
def IsIapoSolution (x : Fin n → ℝ) (m σ p₁ p₂ α lam : ℝ) : Prop :=
  0 < α ∧ 0 < lam ∧
    empiricalAsymRightOutsideFreq x p₁ =
      (1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^ (-lam)))) ^ α ∧
    empiricalAsymRightOutsideFreq x p₂ =
      (1 - Real.exp (-(((empiricalAsymRightFence x p₂ - m) / σ) ^ (-lam)))) ^ α

/-- Explicit unfolding of `Papers.arxiv_2506_12743.IsIapoSolution`. -/
theorem isIapoSolution_def (x : Fin n → ℝ) (m σ p₁ p₂ α lam : ℝ) :
    IsIapoSolution x m σ p₁ p₂ α lam = (0 < α ∧ 0 < lam ∧
      empiricalAsymRightOutsideFreq x p₁ =
        (1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^ (-lam)))) ^ α ∧
      empiricalAsymRightOutsideFreq x p₂ =
        (1 - Real.exp (-(((empiricalAsymRightFence x p₂ - m) / σ) ^ (-lam)))) ^ α) := by rfl

@[simp, grind =]
theorem isIapoSolution_iff {x : Fin n → ℝ} {m σ p₁ p₂ α lam : ℝ} :
    IsIapoSolution x m σ p₁ p₂ α lam ↔ 0 < α ∧ 0 < lam ∧
      empiricalAsymRightOutsideFreq x p₁ =
        (1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^ (-lam)))) ^ α ∧
      empiricalAsymRightOutsideFreq x p₂ =
        (1 - Real.exp (-(((empiricalAsymRightFence x p₂ - m) / σ) ^ (-lam)))) ^ α := by rfl

/-- Positive affine invariance of `IsIapoSolution` on `p₁, p₂ ∈ Set.Ioc 0 (1 / 2)` under
`x_j ↦ a + b * x_j`, `m ↦ a + b * m`, and `σ ↦ b * σ` (`0 < b`). -/
theorem isIapoSolution_add_mul_iff (x : Fin n → ℝ) (a : ℝ) {b : ℝ} (hb : 0 < b) (m σ : ℝ)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioc 0 (1 / 2)) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2)) (α lam : ℝ) :
    IsIapoSolution (fun j ↦ a + b * x j) (a + b * m) (b * σ) p₁ p₂ α lam ↔
      IsIapoSolution x m σ p₁ p₂ α lam := by
  simp only [isIapoSolution_iff, empiricalAsymRightOutsideFreq_add_mul x a hb hp₁,
    empiricalAsymRightOutsideFreq_add_mul x a hb hp₂,
    empiricalAsymRightFence_add_mul x a hb hp₁, empiricalAsymRightFence_add_mul x a hb hp₂,
    affine_sub_div_eq a b _ m σ hb.ne']

/-- Empirical log-base ratio `c = \log_{\hat{p}_R^A(p_2, n)}(\hat{p}_R^A(p_1, n))` decoupling the
IAPO equation for `λ`. -/
def iapoLogRatio (x : Fin n → ℝ) (p₁ p₂ : ℝ) : ℝ :=
  Real.logb (empiricalAsymRightOutsideFreq x p₂) (empiricalAsymRightOutsideFreq x p₁)

/-- Explicit unfolding of `Papers.arxiv_2506_12743.iapoLogRatio`. -/
theorem iapoLogRatio_def (x : Fin n → ℝ) (p₁ p₂ : ℝ) :
    iapoLogRatio x p₁ p₂ =
      Real.logb (empiricalAsymRightOutsideFreq x p₂) (empiricalAsymRightOutsideFreq x p₁) := by rfl

/-- Quotient-of-natural-logarithms representation of `Papers.arxiv_2506_12743.iapoLogRatio`. -/
theorem iapoLogRatio_eq_div (x : Fin n → ℝ) (p₁ p₂ : ℝ) :
    iapoLogRatio x p₁ p₂ =
      Real.log (empiricalAsymRightOutsideFreq x p₁) /
        Real.log (empiricalAsymRightOutsideFreq x p₂) := by
  rw [iapoLogRatio_def, ← Real.log_div_log]

/-- Location-scale invariance of `iapoLogRatio` on `p₁, p₂ ∈ Set.Ioc 0 (1 / 2)`. -/
theorem iapoLogRatio_add_mul (x : Fin n → ℝ) (m : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioc 0 (1 / 2)) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2)) :
    iapoLogRatio (fun j ↦ m + σ * x j) p₁ p₂ = iapoLogRatio x p₁ p₂ := by
  rw [iapoLogRatio_def, iapoLogRatio_def, empiricalAsymRightOutsideFreq_add_mul x m hσ hp₁,
    empiricalAsymRightOutsideFreq_add_mul x m hσ hp₂]

/-- Whenever `p₂ ∈ Set.Ioc 0 (1 / 2)` and `0 < \hat{p}_R^A(p₁, n) < \hat{p}_R^A(p₂, n)`,
`1 < iapoLogRatio x p₁ p₂`. -/
theorem one_lt_iapoLogRatio {x : Fin n → ℝ} {p₁ p₂ : ℝ}
    (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2)) (hq₁ : 0 < empiricalAsymRightOutsideFreq x p₁)
    (hq₁₂ : empiricalAsymRightOutsideFreq x p₁ < empiricalAsymRightOutsideFreq x p₂) :
    1 < iapoLogRatio x p₁ p₂ := by
  rw [iapoLogRatio_eq_div]
  have hq₂_lt_one : empiricalAsymRightOutsideFreq x p₂ < 1 :=
    (empiricalAsymRightOutsideFreq_le_one_half x hp₂).trans_lt (by norm_num)
  exact (one_lt_div_of_neg (Real.log_neg (hq₁.trans hq₁₂) hq₂_lt_one)).mpr
    (Real.log_lt_log hq₁ hq₁₂)

private lemma one_sub_exp_neg_rpow_mem_Ioo {z : ℝ} (hz : 0 < z) (lam : ℝ) :
    1 - Real.exp (-(z ^ (-lam))) ∈ Set.Ioo 0 1 :=
  ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.rpow_pos_of_pos hz (-lam)))),
    sub_lt_self 1 (Real.exp_pos _)⟩

/-- Logarithmic linearization of `IsIapoSolution` (Section 3, lines 201–203). -/
theorem isIapoSolution_iff_log_eq {x : Fin n → ℝ} {m σ p₁ p₂ α lam : ℝ}
    (hσ : 0 < σ) (hm : m < empiricalAsymRightFence x p₂)
    (hq₁ : 0 < empiricalAsymRightOutsideFreq x p₁)
    (hq₁₂ : empiricalAsymRightOutsideFreq x p₁ < empiricalAsymRightOutsideFreq x p₂) :
    IsIapoSolution x m σ p₁ p₂ α lam ↔ 0 < α ∧ 0 < lam ∧
      Real.log (empiricalAsymRightOutsideFreq x p₁) =
        α * Real.log (1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^ (-lam)))) ∧
      Real.log (empiricalAsymRightOutsideFreq x p₂) =
        α * Real.log (1 - Real.exp (-(((empiricalAsymRightFence x p₂ - m) / σ) ^ (-lam)))) := by
  have hm₁ := hm.trans (empiricalAsymRightFence_lt_of_outsideFreq_lt hq₁₂)
  have hu₁ := (one_sub_exp_neg_rpow_mem_Ioo (div_pos (sub_pos.mpr hm₁) hσ) lam).1
  have hu₂ := (one_sub_exp_neg_rpow_mem_Ioo (div_pos (sub_pos.mpr hm) hσ) lam).1
  rw [isIapoSolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [← Real.log_injOn_pos.eq_iff hq₁ (Real.rpow_pos_of_pos hu₁ α), Real.log_rpow hu₁]
  · rw [← Real.log_injOn_pos.eq_iff (hq₁.trans hq₁₂) (Real.rpow_pos_of_pos hu₂ α),
      Real.log_rpow hu₂]

/-- Exact algebraic decoupling of `IsIapoSolution` into `\label{EqIAPOlambda}` and
`\label{EqIAPOalpha}`. -/
theorem isIapoSolution_iff_rpow_and_alpha_eq {x : Fin n → ℝ} {m σ p₁ p₂ α lam : ℝ}
    (hσ : 0 < σ) (hm : m < empiricalAsymRightFence x p₂) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2))
    (hq₁ : 0 < empiricalAsymRightOutsideFreq x p₁)
    (hq₁₂ : empiricalAsymRightOutsideFreq x p₁ < empiricalAsymRightOutsideFreq x p₂) :
    IsIapoSolution x m σ p₁ p₂ α lam ↔ 0 < lam ∧
      (1 - Real.exp (-(((empiricalAsymRightFence x p₂ - m) / σ) ^ (-lam)))) ^
        iapoLogRatio x p₁ p₂ =
        1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^ (-lam))) ∧
      α = Real.log (empiricalAsymRightOutsideFreq x p₁) /
        Real.log (1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^ (-lam)))) := by
  have hm₁ := hm.trans (empiricalAsymRightFence_lt_of_outsideFreq_lt hq₁₂)
  set u₁ := 1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^ (-lam)))
  set u₂ := 1 - Real.exp (-(((empiricalAsymRightFence x p₂ - m) / σ) ^ (-lam)))
  have hu₁ := one_sub_exp_neg_rpow_mem_Ioo (div_pos (sub_pos.mpr hm₁) hσ) lam
  have hu₂ := one_sub_exp_neg_rpow_mem_Ioo (div_pos (sub_pos.mpr hm) hσ) lam
  have hlu₁_neg : Real.log u₁ < 0 := Real.log_neg hu₁.1 hu₁.2
  have hlu₂_neg : Real.log u₂ < 0 := Real.log_neg hu₂.1 hu₂.2
  have hq₂_lt_one : empiricalAsymRightOutsideFreq x p₂ < 1 :=
    (empiricalAsymRightOutsideFreq_le_one_half x hp₂).trans_lt (by norm_num)
  have hlq₁_neg := Real.log_neg hq₁ (hq₁₂.trans hq₂_lt_one)
  have hlq₂_neg := Real.log_neg (hq₁.trans hq₁₂) hq₂_lt_one
  rw [isIapoSolution_iff_log_eq hσ hm hq₁ hq₁₂]
  refine ⟨fun ⟨hα, hlam, heq₁, heq₂⟩ ↦ ⟨hlam, Real.log_injOn_pos (Real.rpow_pos_of_pos hu₂.1 _)
    hu₁.1 ?_, (eq_div_iff hlu₁_neg.ne).mpr (by linarith)⟩, fun ⟨hlam, hrpow, hα_eq⟩ ↦ ?_⟩
  · rw [Real.log_rpow hu₂.1, iapoLogRatio_eq_div, heq₁, heq₂, mul_div_mul_left _ _ hα.ne',
      div_mul_cancel₀ _ hlu₂_neg.ne]
  · have hlog_rpow : iapoLogRatio x p₁ p₂ * Real.log u₂ = Real.log u₁ := by
      rw [← Real.log_rpow hu₂.1, hrpow]
    refine ⟨hα_eq ▸ div_pos_of_neg_of_neg hlq₁_neg hlu₁_neg, hlam,
      by rw [hα_eq, div_mul_cancel₀ _ hlu₁_neg.ne], ?_⟩
    rw [iapoLogRatio_eq_div] at hlog_rpow
    change Real.log (empiricalAsymRightOutsideFreq x p₂) = α * Real.log u₂
    rw [hα_eq, ← hlog_rpow]; field_simp [hlq₁_neg.ne, hlq₂_neg.ne, hlu₂_neg.ne]

end IapoEquations

/-! ### Strict Monotonicity of the IAPO Kernel Ratio and Global Uniqueness -/

section IapoKernelMonotonicity

/-- Two-fence log-survival ratio `log(1 - exp(-z₁^{-lam})) / log(1 - exp(-z₂^{-lam}))` whose
level-`c` root defines `λ` in `\label{EqIAPOlambda}`. -/
def iapoKernelRatio (z₁ z₂ lam : ℝ) : ℝ :=
  Real.log (1 - Real.exp (-(z₁ ^ (-lam)))) / Real.log (1 - Real.exp (-(z₂ ^ (-lam))))

/-- Explicit unfolding of `Papers.arxiv_2506_12743.iapoKernelRatio`. -/
theorem iapoKernelRatio_def (z₁ z₂ lam : ℝ) :
    iapoKernelRatio z₁ z₂ lam =
      Real.log (1 - Real.exp (-(z₁ ^ (-lam)))) / Real.log (1 - Real.exp (-(z₂ ^ (-lam)))) := by rfl

private def iapoAuxH (t : ℝ) : ℝ := -Real.log (1 - Real.exp (-Real.exp (-t)))

private lemma one_sub_exp_neg_exp_mem_Ioo (t : ℝ) :
    1 - Real.exp (-Real.exp (-t)) ∈ Set.Ioo 0 1 :=
  ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos (-t)))),
    sub_lt_self 1 (Real.exp_pos _)⟩

private lemma iapoAuxH_pos (t : ℝ) : 0 < iapoAuxH t :=
  neg_pos.mpr (Real.log_neg (one_sub_exp_neg_exp_mem_Ioo t).1 (one_sub_exp_neg_exp_mem_Ioo t).2)

private lemma iapoKernelRatio_eq_iapoAuxH_div {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (lam : ℝ) :
    iapoKernelRatio z₁ z₂ lam = iapoAuxH (lam * Real.log z₁) / iapoAuxH (lam * Real.log z₂) := by
  have hr₁ : z₁ ^ (-lam) = Real.exp (-(lam * Real.log z₁)) := by
    rw [Real.rpow_def_of_pos hz₁]; congr 1; ring
  have hr₂ : z₂ ^ (-lam) = Real.exp (-(lam * Real.log z₂)) := by
    rw [Real.rpow_def_of_pos hz₂]; congr 1; ring
  rw [iapoKernelRatio_def, hr₁, hr₂]; dsimp [iapoAuxH]; rw [neg_div_neg_eq]

private lemma hasDerivAt_iapoAuxH (t : ℝ) :
    HasDerivAt iapoAuxH (Real.exp (-t) / (Real.exp (Real.exp (-t)) - 1)) t := by
  set u := Real.exp (-t)
  have hu_pos : 0 < u := Real.exp_pos (-t)
  have h_u : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-u) t := by
    simpa [u, mul_neg, mul_one] using (hasDerivAt_neg' t).exp
  have hm := one_sub_exp_neg_exp_mem_Ioo t
  refine (((h_u.fun_neg.exp.const_sub 1).log hm.1.ne').fun_neg).congr_deriv ?_
  have hexp_ne : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu_pos)).ne'
  have hprod : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [neg_neg, neg_div, neg_neg, div_eq_div_iff hm.1.ne' hexp_ne]
  calc
    Real.exp (-u) * u * (Real.exp u - 1) = u * (Real.exp u * Real.exp (-u) - Real.exp (-u)) := by
      ring
    _ = u * (1 - Real.exp (-u)) := by rw [hprod]

private def iapoAuxW (t : ℝ) : ℝ :=
  (Real.exp (Real.exp (-t)) - 1) * iapoAuxH t / Real.exp (-t)

private lemma iapoAuxW_pos (t : ℝ) : 0 < iapoAuxW t := by
  have hu : 0 < Real.exp (-t) := Real.exp_pos (-t)
  exact div_pos (mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)) (iapoAuxH_pos t)) hu

private lemma hasDerivAt_iapoAuxW (t : ℝ) :
    HasDerivAt iapoAuxW (1 - iapoAuxH t *
      (Real.exp (-t) * Real.exp (Real.exp (-t)) - Real.exp (Real.exp (-t)) + 1) /
        Real.exp (-t)) t := by
  set u := Real.exp (-t)
  have hu_pos : 0 < u := Real.exp_pos (-t)
  have hexp_ne : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu_pos)).ne'
  have h_u : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-u) t := by
    simpa [u, mul_neg, mul_one] using (hasDerivAt_neg' t).exp
  refine (((h_u.exp.sub_const 1).fun_mul (hasDerivAt_iapoAuxH t)).fun_div h_u
    hu_pos.ne').congr_deriv ?_
  dsimp only [u] at hexp_ne hu_pos ⊢
  rw [mul_div_cancel₀ (Real.exp (-t)) hexp_ne]; field_simp [hu_pos.ne']; ring

private lemma iapoAuxW_deriv_pos (t : ℝ) :
    0 < 1 - iapoAuxH t *
      (Real.exp (-t) * Real.exp (Real.exp (-t)) - Real.exp (Real.exp (-t)) + 1) /
        Real.exp (-t) := by
  set u := Real.exp (-t)
  have hu_pos : 0 < u := Real.exp_pos (-t)
  set p := Real.exp (-u)
  have hp_pos : 0 < p := Real.exp_pos (-u)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos))
  have hprod : Real.exp u * p = 1 := by
    dsimp [p]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hH_lt : iapoAuxH t < p / (1 - p) := by
    have h1 := Real.add_one_lt_exp (iapoAuxH_pos t).ne'
    have hexp_H : Real.exp (iapoAuxH t) = (1 - p)⁻¹ := by
      dsimp [iapoAuxH, p, u]; rw [Real.exp_neg, Real.exp_log h1p_pos]
    have h2 : (1 - p)⁻¹ - 1 = p / (1 - p) := by field_simp [h1p_pos.ne']; ring
    rw [hexp_H] at h1; linarith
  have h_up_lt : (u + 1) * p < 1 := by
    nlinarith [mul_lt_mul_of_pos_right (Real.add_one_lt_exp hu_pos.ne') hp_pos]
  have h_diff_pos : 0 < u - (1 - p) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hu_pos.ne')]
  have h_fac_eq : u * Real.exp u - Real.exp u + 1 = (u - (1 - p)) / p := by
    rw [eq_div_iff hp_pos.ne']
    calc
      (u * Real.exp u - Real.exp u + 1) * p = u * (Real.exp u * p) - Real.exp u * p + p := by ring
      _ = u - (1 - p) := by rw [hprod]; ring
  have h_prod_lt_u : iapoAuxH t * (u * Real.exp u - Real.exp u + 1) < u := by
    rw [h_fac_eq]
    calc
      iapoAuxH t * ((u - (1 - p)) / p) < (p / (1 - p)) * ((u - (1 - p)) / p) :=
        mul_lt_mul_of_pos_right hH_lt (div_pos h_diff_pos hp_pos)
      _ = (u - (1 - p)) / (1 - p) := by field_simp [hp_pos.ne', h1p_pos.ne']
      _ < u := by rw [div_lt_iff₀ h1p_pos]; linarith
  linarith [(div_lt_one hu_pos).mpr h_prod_lt_u]

private lemma iapoAuxW_sub_mul_deriv_pos (t : ℝ) :
    0 < iapoAuxW t - t * (1 - iapoAuxH t *
      (Real.exp (-t) * Real.exp (Real.exp (-t)) - Real.exp (Real.exp (-t)) + 1) /
        Real.exp (-t)) := by
  rcases le_or_gt t 0 with ht | ht
  · linarith [iapoAuxW_pos t, mul_nonpos_of_nonpos_of_nonneg ht (iapoAuxW_deriv_pos t).le]
  · set u := Real.exp (-t)
    have hu_pos : 0 < u := Real.exp_pos (-t)
    have h_1mp_lt_u : 1 - Real.exp (-u) < u := by
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hu_pos.ne')]
    have ht_lt_H : t < iapoAuxH t := by
      have hlog := Real.log_lt_log (one_sub_exp_neg_exp_mem_Ioo t).1 h_1mp_lt_u
      have hlogu : Real.log u = -t := Real.log_exp (-t)
      dsimp [iapoAuxH, u]; linarith
    have h_fac_pos : 0 < u * Real.exp u - Real.exp u + 1 := by
      have hprod : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hrew : u * Real.exp u - Real.exp u + 1 = Real.exp u * (u - (1 - Real.exp (-u))) := by
        calc
          u * Real.exp u - Real.exp u + 1
              = u * Real.exp u - Real.exp u + Real.exp u * Real.exp (-u) := by rw [hprod]
          _ = Real.exp u * (u - (1 - Real.exp (-u))) := by ring
      rw [hrew]; exact mul_pos (Real.exp_pos u) (sub_pos.mpr h_1mp_lt_u)
    have h_bracket_gt_u : u < (Real.exp u - 1) + t * (u * Real.exp u - Real.exp u + 1) := by
      linarith [Real.add_one_lt_exp hu_pos.ne', mul_pos ht h_fac_pos]
    have h_mul := mul_lt_mul'' ht_lt_H h_bracket_gt_u ht.le hu_pos.le
    have h_rew : iapoAuxW t - t * (1 - iapoAuxH t * (u * Real.exp u - Real.exp u + 1) / u) =
        (iapoAuxH t * ((Real.exp u - 1) + t * (u * Real.exp u - Real.exp u + 1)) - t * u) / u := by
      dsimp [iapoAuxW, u]; field_simp [hu_pos.ne']; ring
    rw [h_rew]; exact div_pos (sub_pos.mpr h_mul) hu_pos

private def iapoAuxPsi (t : ℝ) : ℝ := t / iapoAuxW t

private lemma strictMono_iapoAuxPsi : StrictMono iapoAuxPsi := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  have hd : HasDerivAt iapoAuxPsi
      ((1 * iapoAuxW t - t * (1 - iapoAuxH t *
        (Real.exp (-t) * Real.exp (Real.exp (-t)) - Real.exp (Real.exp (-t)) + 1) /
          Real.exp (-t))) / (iapoAuxW t) ^ 2) t :=
    (hasDerivAt_id t).fun_div (hasDerivAt_iapoAuxW t) (iapoAuxW_pos t).ne'
  rw [hd.deriv, one_mul]
  exact div_pos (iapoAuxW_sub_mul_deriv_pos t) (sq_pos_of_pos (iapoAuxW_pos t))

/-- For `0 < z₂ < z₁`, `lam ↦ iapoKernelRatio z₁ z₂ lam` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_iapoKernelRatio {z₁ z₂ : ℝ} (hz₂ : 0 < z₂) (hz : z₂ < z₁) :
    StrictMonoOn (iapoKernelRatio z₁ z₂) (Set.Ioi 0) := by
  have hz₁ : 0 < z₁ := hz₂.trans hz
  set a₁ := Real.log z₁
  set a₂ := Real.log z₂
  have ha : a₂ < a₁ := Real.log_lt_log hz₂ hz
  let G : ℝ → ℝ := fun l ↦ Real.log (iapoAuxH (l * a₁)) - Real.log (iapoAuxH (l * a₂))
  have hG_deriv : ∀ l : ℝ, HasDerivAt G
      (((Real.exp (-(l * a₁)) / (Real.exp (Real.exp (-(l * a₁))) - 1)) * (1 * a₁)) /
          iapoAuxH (l * a₁) -
        ((Real.exp (-(l * a₂)) / (Real.exp (Real.exp (-(l * a₂))) - 1)) * (1 * a₂)) /
          iapoAuxH (l * a₂)) l := fun l ↦
    (((hasDerivAt_iapoAuxH (l * a₁)).comp l ((hasDerivAt_id l).mul_const a₁)).log
      (iapoAuxH_pos (l * a₁)).ne').fun_sub
      (((hasDerivAt_iapoAuxH (l * a₂)).comp l ((hasDerivAt_id l).mul_const a₂)).log
        (iapoAuxH_pos (l * a₂)).ne')
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun l ↦ (hG_deriv l).continuousAt
  have hG_mono : StrictMonoOn G (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hG_cont.continuousOn fun l hl ↦ ?_
    rw [interior_Ioi] at hl
    have hl_pos : 0 < l := hl
    rw [(hG_deriv l).deriv]
    have hpsi_eq : ∀ a : ℝ,
        ((Real.exp (-(l * a)) / (Real.exp (Real.exp (-(l * a))) - 1)) * (1 * a)) /
          iapoAuxH (l * a) = iapoAuxPsi (l * a) / l := fun a ↦ by
      have hu : 0 < Real.exp (-(l * a)) := Real.exp_pos _
      have hexp : Real.exp (Real.exp (-(l * a))) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
      dsimp [iapoAuxPsi, iapoAuxW]
      field_simp [hl_pos.ne', hu.ne', hexp, (iapoAuxH_pos (l * a)).ne']
    rw [hpsi_eq a₁, hpsi_eq a₂, ← sub_div]
    exact div_pos (sub_pos.mpr (strictMono_iapoAuxPsi (mul_lt_mul_of_pos_left ha hl_pos))) hl_pos
  intro l₁ hl₁ l₂ hl₂ hlt
  have hexp_eq : ∀ l : ℝ, Real.exp (G l) = iapoKernelRatio z₁ z₂ l := fun l ↦ by
    rw [iapoKernelRatio_eq_iapoAuxH_div hz₁ hz₂ l]; dsimp [G, a₁, a₂]
    rw [Real.exp_sub, Real.exp_log (iapoAuxH_pos _), Real.exp_log (iapoAuxH_pos _)]
  rw [← hexp_eq l₁, ← hexp_eq l₂]; exact Real.exp_lt_exp.mpr (hG_mono hl₁ hl₂ hlt)

/-- Global uniqueness of positive IAPO solutions under the non-degeneracy conditions of
Section 3. -/
theorem IsIapoSolution.unique {n : ℕ} [NeZero n] {x : Fin n → ℝ} {m σ p₁ p₂ α₁ lam₁ α₂ lam₂ : ℝ}
    (hσ : 0 < σ) (hm : m < empiricalAsymRightFence x p₂) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2))
    (hq₁ : 0 < empiricalAsymRightOutsideFreq x p₁)
    (hq₁₂ : empiricalAsymRightOutsideFreq x p₁ < empiricalAsymRightOutsideFreq x p₂)
    (h₁ : IsIapoSolution x m σ p₁ p₂ α₁ lam₁) (h₂ : IsIapoSolution x m σ p₁ p₂ α₂ lam₂) :
    α₁ = α₂ ∧ lam₁ = lam₂ := by
  set z₁ := (empiricalAsymRightFence x p₁ - m) / σ
  set z₂ := (empiricalAsymRightFence x p₂ - m) / σ
  have hz₂ : 0 < z₂ := div_pos (sub_pos.mpr hm) hσ
  have hz : z₂ < z₁ := div_lt_div_of_pos_right
    (sub_lt_sub_right (empiricalAsymRightFence_lt_of_outsideFreq_lt hq₁₂) m) hσ
  obtain ⟨hlam₁, hrpow₁, hα₁⟩ := (isIapoSolution_iff_rpow_and_alpha_eq hσ hm hp₂ hq₁ hq₁₂).mp h₁
  obtain ⟨hlam₂, hrpow₂, hα₂⟩ := (isIapoSolution_iff_rpow_and_alpha_eq hσ hm hp₂ hq₁ hq₁₂).mp h₂
  have hker : ∀ {l : ℝ},
      (1 - Real.exp (-(z₂ ^ (-l)))) ^ iapoLogRatio x p₁ p₂ = 1 - Real.exp (-(z₁ ^ (-l))) →
        iapoKernelRatio z₁ z₂ l = iapoLogRatio x p₁ p₂ := fun {l} hrpow ↦ by
    have hu₂ := one_sub_exp_neg_rpow_mem_Ioo hz₂ l
    have hlog := congrArg Real.log hrpow
    rw [Real.log_rpow hu₂.1] at hlog
    rw [iapoKernelRatio_def, ← hlog, mul_div_cancel_right₀ _ (Real.log_neg hu₂.1 hu₂.2).ne]
  have hlam_eq := (strictMonoOn_iapoKernelRatio hz₂ hz).injOn hlam₁ hlam₂
    ((hker hrpow₁).trans (hker hrpow₂).symm)
  subst hlam_eq; exact ⟨hα₁.trans hα₂.symm, rfl⟩

end IapoKernelMonotonicity

/-! ### Totalized IAPO Estimators, Affine Equivariance, and Deterministic Consistency -/

section IapoEstimators

variable {n : ℕ} [NeZero n]

/-- Totalized IAPO shape estimator `\hat{λ}_n^A` solving `\label{EqIAPOlambda}` on `(0, ∞)` when a
positive root exists and defaulting to `0` otherwise. -/
def iapoLambda (x : Fin n → ℝ) (m σ p₁ p₂ : ℝ) : ℝ :=
  @dite ℝ (∃ lam : ℝ, 0 < lam ∧
      (1 - Real.exp (-(((empiricalAsymRightFence x p₂ - m) / σ) ^ (-lam)))) ^
        iapoLogRatio x p₁ p₂ =
        1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^ (-lam))))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Explicit unfolding of `Papers.arxiv_2506_12743.iapoLambda`. -/
theorem iapoLambda_def (x : Fin n → ℝ) (m σ p₁ p₂ : ℝ) :
    iapoLambda x m σ p₁ p₂ = @dite ℝ (∃ lam : ℝ, 0 < lam ∧
      (1 - Real.exp (-(((empiricalAsymRightFence x p₂ - m) / σ) ^ (-lam)))) ^
        iapoLogRatio x p₁ p₂ =
        1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^ (-lam))))
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Totalized IAPO exponent estimator `\hat{α}_n^A` defined by `\label{EqIAPOalpha}`. -/
def iapoAlpha (x : Fin n → ℝ) (m σ p₁ p₂ : ℝ) : ℝ :=
  Real.log (empiricalAsymRightOutsideFreq x p₁) /
    Real.log (1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^
      (-(iapoLambda x m σ p₁ p₂)))))

/-- Explicit unfolding of `Papers.arxiv_2506_12743.iapoAlpha`. -/
theorem iapoAlpha_def (x : Fin n → ℝ) (m σ p₁ p₂ : ℝ) :
    iapoAlpha x m σ p₁ p₂ = Real.log (empiricalAsymRightOutsideFreq x p₁) /
      Real.log (1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^
        (-(iapoLambda x m σ p₁ p₂))))) := by rfl

/-- IAPO right-tail regular-variation index estimator `\hat{α}_n^A * \hat{λ}_n^A`. -/
def iapoTailIndex (x : Fin n → ℝ) (m σ p₁ p₂ : ℝ) : ℝ :=
  iapoAlpha x m σ p₁ p₂ * iapoLambda x m σ p₁ p₂

/-- Explicit unfolding of `Papers.arxiv_2506_12743.iapoTailIndex`. -/
theorem iapoTailIndex_def (x : Fin n → ℝ) (m σ p₁ p₂ : ℝ) :
    iapoTailIndex x m σ p₁ p₂ = iapoAlpha x m σ p₁ p₂ * iapoLambda x m σ p₁ p₂ := by rfl

/-- Plug-in IAPO quantile estimator `\hat{F}_n^←(p)` for extreme quantiles. -/
def iapoQuantile (x : Fin n → ℝ) (m σ p₁ p₂ p : ℝ) : ℝ :=
  m + σ * (-Real.log (1 - (1 - p) ^ (1 / iapoAlpha x m σ p₁ p₂))) ^
    (-1 / iapoLambda x m σ p₁ p₂)

/-- Explicit unfolding of `Papers.arxiv_2506_12743.iapoQuantile`. -/
theorem iapoQuantile_def (x : Fin n → ℝ) (m σ p₁ p₂ p : ℝ) :
    iapoQuantile x m σ p₁ p₂ p = m + σ *
      (-Real.log (1 - (1 - p) ^ (1 / iapoAlpha x m σ p₁ p₂))) ^ (-1 / iapoLambda x m σ p₁ p₂) := by
  rfl

/-- Whenever `\label{EqIAPOlambda}` admits a positive root under the non-degeneracy conditions of
Section 3, `(iapoAlpha x m σ p₁ p₂, iapoLambda x m σ p₁ p₂)` solves `\label{System}`. -/
theorem isIapoSolution_iapoAlpha_iapoLambda {x : Fin n → ℝ} {m σ p₁ p₂ : ℝ}
    (hσ : 0 < σ) (hm : m < empiricalAsymRightFence x p₂) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2))
    (hq₁ : 0 < empiricalAsymRightOutsideFreq x p₁)
    (hq₁₂ : empiricalAsymRightOutsideFreq x p₁ < empiricalAsymRightOutsideFreq x p₂)
    (hex : ∃ lam : ℝ, 0 < lam ∧
      (1 - Real.exp (-(((empiricalAsymRightFence x p₂ - m) / σ) ^ (-lam)))) ^
        iapoLogRatio x p₁ p₂ =
        1 - Real.exp (-(((empiricalAsymRightFence x p₁ - m) / σ) ^ (-lam)))) :
    IsIapoSolution x m σ p₁ p₂ (iapoAlpha x m σ p₁ p₂) (iapoLambda x m σ p₁ p₂) := by
  have hlam_eq : iapoLambda x m σ p₁ p₂ = hex.choose := by rw [iapoLambda_def, dite_eq_left hex]
  obtain ⟨hlam_pos, hrpow⟩ := hex.choose_spec
  rw [isIapoSolution_iff_rpow_and_alpha_eq hσ hm hp₂ hq₁ hq₁₂]
  exact ⟨hlam_eq ▸ hlam_pos, hlam_eq ▸ hrpow, iapoAlpha_def x m σ p₁ p₂⟩

/-- Under the non-degeneracy conditions of Section 3, any solution `(α, lam)` of `IsIapoSolution`
satisfies `iapoLambda x m σ p₁ p₂ = lam`. -/
theorem IsIapoSolution.iapoLambda_eq {x : Fin n → ℝ} {m σ p₁ p₂ α lam : ℝ}
    (hσ : 0 < σ) (hm : m < empiricalAsymRightFence x p₂) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2))
    (hq₁ : 0 < empiricalAsymRightOutsideFreq x p₁)
    (hq₁₂ : empiricalAsymRightOutsideFreq x p₁ < empiricalAsymRightOutsideFreq x p₂)
    (hsol : IsIapoSolution x m σ p₁ p₂ α lam) :
    iapoLambda x m σ p₁ p₂ = lam := by
  obtain ⟨hlam, hrpow, _⟩ := (isIapoSolution_iff_rpow_and_alpha_eq hσ hm hp₂ hq₁ hq₁₂).mp hsol
  exact ((isIapoSolution_iapoAlpha_iapoLambda hσ hm hp₂ hq₁ hq₁₂ ⟨lam, hlam, hrpow⟩).unique
    hσ hm hp₂ hq₁ hq₁₂ hsol).2

/-- Under the non-degeneracy conditions of Section 3, any solution `(α, lam)` of `IsIapoSolution`
satisfies `iapoAlpha x m σ p₁ p₂ = α`. -/
theorem IsIapoSolution.iapoAlpha_eq {x : Fin n → ℝ} {m σ p₁ p₂ α lam : ℝ}
    (hσ : 0 < σ) (hm : m < empiricalAsymRightFence x p₂) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2))
    (hq₁ : 0 < empiricalAsymRightOutsideFreq x p₁)
    (hq₁₂ : empiricalAsymRightOutsideFreq x p₁ < empiricalAsymRightOutsideFreq x p₂)
    (hsol : IsIapoSolution x m σ p₁ p₂ α lam) :
    iapoAlpha x m σ p₁ p₂ = α := by
  obtain ⟨hlam, hrpow, _⟩ := (isIapoSolution_iff_rpow_and_alpha_eq hσ hm hp₂ hq₁ hq₁₂).mp hsol
  exact ((isIapoSolution_iapoAlpha_iapoLambda hσ hm hp₂ hq₁ hq₁₂ ⟨lam, hlam, hrpow⟩).unique
    hσ hm hp₂ hq₁ hq₁₂ hsol).1

/-- Location-scale invariance of `iapoLambda` on `p₁, p₂ ∈ Set.Ioc 0 (1 / 2)` under
`x_j ↦ a + b * x_j`, `m ↦ a + b * m`, `σ ↦ b * σ` (`0 < b`). -/
theorem iapoLambda_add_mul (x : Fin n → ℝ) (a : ℝ) {b : ℝ} (hb : 0 < b) (m σ : ℝ)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioc 0 (1 / 2)) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2)) :
    iapoLambda (fun j ↦ a + b * x j) (a + b * m) (b * σ) p₁ p₂ = iapoLambda x m σ p₁ p₂ := by
  let F : ℝ → ℝ → ℝ → ℝ := fun z₁ z₂ c ↦ @dite ℝ (∃ lam : ℝ, 0 < lam ∧
    (1 - Real.exp (-(z₂ ^ (-lam)))) ^ c = 1 - Real.exp (-(z₁ ^ (-lam))))
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)
  have hF (y : Fin n → ℝ) (m' σ' : ℝ) : iapoLambda y m' σ' p₁ p₂ =
      F ((empiricalAsymRightFence y p₁ - m') / σ') ((empiricalAsymRightFence y p₂ - m') / σ')
        (iapoLogRatio y p₁ p₂) := iapoLambda_def _ _ _ _ _
  rw [hF, hF, empiricalAsymRightFence_add_mul x a hb hp₁,
    empiricalAsymRightFence_add_mul x a hb hp₂, iapoLogRatio_add_mul x a hb hp₁ hp₂,
    affine_sub_div_eq a b _ m σ hb.ne', affine_sub_div_eq a b _ m σ hb.ne']

/-- Location-scale invariance of `iapoAlpha` on `p₁, p₂ ∈ Set.Ioc 0 (1 / 2)`. -/
theorem iapoAlpha_add_mul (x : Fin n → ℝ) (a : ℝ) {b : ℝ} (hb : 0 < b) (m σ : ℝ)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioc 0 (1 / 2)) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2)) :
    iapoAlpha (fun j ↦ a + b * x j) (a + b * m) (b * σ) p₁ p₂ = iapoAlpha x m σ p₁ p₂ := by
  rw [iapoAlpha_def, iapoAlpha_def, empiricalAsymRightOutsideFreq_add_mul x a hb hp₁,
    empiricalAsymRightFence_add_mul x a hb hp₁, affine_sub_div_eq a b _ m σ hb.ne',
    iapoLambda_add_mul x a hb m σ hp₁ hp₂]

/-- Location-scale invariance of `iapoTailIndex` on `p₁, p₂ ∈ Set.Ioc 0 (1 / 2)`. -/
theorem iapoTailIndex_add_mul (x : Fin n → ℝ) (a : ℝ) {b : ℝ} (hb : 0 < b) (m σ : ℝ)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioc 0 (1 / 2)) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2)) :
    iapoTailIndex (fun j ↦ a + b * x j) (a + b * m) (b * σ) p₁ p₂ = iapoTailIndex x m σ p₁ p₂ := by
  rw [iapoTailIndex_def, iapoTailIndex_def, iapoAlpha_add_mul x a hb m σ hp₁ hp₂,
    iapoLambda_add_mul x a hb m σ hp₁ hp₂]

/-- Positive affine equivariance of `iapoQuantile` on `p₁, p₂ ∈ Set.Ioc 0 (1 / 2)`. -/
theorem iapoQuantile_add_mul (x : Fin n → ℝ) (a : ℝ) {b : ℝ} (hb : 0 < b) (m σ : ℝ)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioc 0 (1 / 2)) (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2)) (p : ℝ) :
    iapoQuantile (fun j ↦ a + b * x j) (a + b * m) (b * σ) p₁ p₂ p =
      a + b * iapoQuantile x m σ p₁ p₂ p := by
  rw [iapoQuantile_def, iapoQuantile_def, iapoAlpha_add_mul x a hb m σ hp₁ hp₂,
    iapoLambda_add_mul x a hb m σ hp₁ hp₂]; ring

end IapoEstimators

section DeterministicConsistency

private lemma continuous_iapoKernelRatio {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    Continuous (iapoKernelRatio z₁ z₂) := by
  change Continuous (fun l ↦ iapoKernelRatio z₁ z₂ l); simp_rw [iapoKernelRatio_def]
  have hcont_log : ∀ {z : ℝ}, 0 < z →
      Continuous (fun l : ℝ ↦ Real.log (1 - Real.exp (-(z ^ (-l))))) := fun {z} hz ↦
    (continuous_const.sub (Real.continuous_exp.comp
      ((continuous_const.rpow continuous_neg fun _ ↦ Or.inl hz.ne').neg))).log
      fun l ↦ (one_sub_exp_neg_rpow_mem_Ioo hz l).1.ne'
  exact (hcont_log hz₁).div (hcont_log hz₂) fun l ↦
    (Real.log_neg (one_sub_exp_neg_rpow_mem_Ioo hz₂ l).1
      (one_sub_exp_neg_rpow_mem_Ioo hz₂ l).2).ne

private lemma tendsto_iapoKernelRatio_of_tendsto {ι : Type*} {l : Filter ι}
    {z₁ z₂ : ι → ℝ} {z₁₀ z₂₀ : ℝ} (hz₁₀ : 0 < z₁₀) (hz₂₀ : 0 < z₂₀)
    (hz₁ : Tendsto z₁ l (𝓝 z₁₀)) (hz₂ : Tendsto z₂ l (𝓝 z₂₀)) (lam : ℝ) :
    Tendsto (fun a ↦ iapoKernelRatio (z₁ a) (z₂ a) lam) l (𝓝 (iapoKernelRatio z₁₀ z₂₀ lam)) := by
  simp_rw [iapoKernelRatio_def]
  have hlog : ∀ {z : ι → ℝ} {z₀ : ℝ}, 0 < z₀ → Tendsto z l (𝓝 z₀) →
      Tendsto (fun a ↦ Real.log (1 - Real.exp (-((z a) ^ (-lam))))) l
        (𝓝 (Real.log (1 - Real.exp (-(z₀ ^ (-lam)))))) := fun {z z₀} hz₀ hz ↦
    (tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp
      (hz.rpow tendsto_const_nhds (Or.inl hz₀.ne')).neg)).log
      (one_sub_exp_neg_rpow_mem_Ioo hz₀ lam).1.ne'
  have hu₂₀ := one_sub_exp_neg_rpow_mem_Ioo hz₂₀ lam
  exact (hlog hz₁₀ hz₁).div (hlog hz₂₀ hz₂) (Real.log_neg hu₂₀.1 hu₂₀.2).ne

private lemma eventually_iapoSolution_and_mem_Icc {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} [∀ a, NeZero (n a)] {x : (a : ι) → Fin (n a) → ℝ}
    {m σ p₁ p₂ α lam r₁ r₂ δ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ)
    (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2)) (hm : m < r₂) (hr : r₂ < r₁) (hδ : 0 < δ) (hδ_lt : δ < lam)
    (hr₁ : Tendsto (fun a ↦ empiricalAsymRightFence (x a) p₁) l (𝓝 r₁))
    (hr₂ : Tendsto (fun a ↦ empiricalAsymRightFence (x a) p₂) l (𝓝 r₂))
    (hq₁ : Tendsto (fun a ↦ empiricalAsymRightOutsideFreq (x a) p₁) l
      (𝓝 ((1 - Real.exp (-(((r₁ - m) / σ) ^ (-lam)))) ^ α)))
    (hq₂ : Tendsto (fun a ↦ empiricalAsymRightOutsideFreq (x a) p₂) l
      (𝓝 ((1 - Real.exp (-(((r₂ - m) / σ) ^ (-lam)))) ^ α))) :
    ∀ᶠ a in l, IsIapoSolution (x a) m σ p₁ p₂
        (iapoAlpha (x a) m σ p₁ p₂) (iapoLambda (x a) m σ p₁ p₂) ∧
      iapoLambda (x a) m σ p₁ p₂ ∈ Set.Icc (lam - δ) (lam + δ) := by
  set z₁₀ := (r₁ - m) / σ
  set z₂₀ := (r₂ - m) / σ
  have hz₂₀ : 0 < z₂₀ := div_pos (sub_pos.mpr hm) hσ
  have hz₀_lt : z₂₀ < z₁₀ := div_lt_div_of_pos_right (sub_lt_sub_right hr m) hσ
  have hz₁₀ : 0 < z₁₀ := hz₂₀.trans hz₀_lt
  set u₁₀ := 1 - Real.exp (-(z₁₀ ^ (-lam)))
  set u₂₀ := 1 - Real.exp (-(z₂₀ ^ (-lam)))
  have hu₁₀ := one_sub_exp_neg_rpow_mem_Ioo hz₁₀ lam
  have hu₂₀ := one_sub_exp_neg_rpow_mem_Ioo hz₂₀ lam
  have hu₀_lt : u₁₀ < u₂₀ := by
    have hrpow_lt : z₁₀ ^ (-lam) < z₂₀ ^ (-lam) := by
      rw [Real.rpow_def_of_pos hz₁₀, Real.rpow_def_of_pos hz₂₀, Real.exp_lt_exp]
      nlinarith [Real.log_lt_log hz₂₀ hz₀_lt]
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hrpow_lt)]
  set q₁₀ := u₁₀ ^ α
  set q₂₀ := u₂₀ ^ α
  have hq₁₀_pos : 0 < q₁₀ := Real.rpow_pos_of_pos hu₁₀.1 α
  have hq₂₀_pos : 0 < q₂₀ := Real.rpow_pos_of_pos hu₂₀.1 α
  have hq₀_lt : q₁₀ < q₂₀ := Real.rpow_lt_rpow hu₁₀.1.le hu₀_lt hα
  have hlq₂₀_neg := Real.log_neg hq₂₀_pos (Real.rpow_lt_one hu₂₀.1.le hu₂₀.2 hα)
  have hc_lim : Tendsto (fun a ↦ iapoLogRatio (x a) p₁ p₂) l
      (𝓝 (iapoKernelRatio z₁₀ z₂₀ lam)) := by
    have hc₀_eq : Real.log q₁₀ / Real.log q₂₀ = iapoKernelRatio z₁₀ z₂₀ lam := by
      dsimp [q₁₀, q₂₀, u₁₀, u₂₀]
      rw [Real.log_rpow hu₁₀.1, Real.log_rpow hu₂₀.1, mul_div_mul_left _ _ hα.ne',
        iapoKernelRatio_def]
    simp_rw [iapoLogRatio_eq_div]; rw [← hc₀_eq]
    exact (hq₁.log hq₁₀_pos.ne').div (hq₂.log hq₂₀_pos.ne') hlq₂₀_neg.ne
  let l₁ := lam - δ
  let l₂ := lam + δ
  have hl₁_pos : 0 < l₁ := sub_pos.mpr hδ_lt
  have hl₁_lt : l₁ < lam := sub_lt_self lam hδ
  have hlam_lt_l₂ : lam < l₂ := lt_add_of_pos_right lam hδ
  have hker_low := strictMonoOn_iapoKernelRatio hz₂₀ hz₀_lt hl₁_pos hlam hl₁_lt
  have hker_high := strictMonoOn_iapoKernelRatio hz₂₀ hz₀_lt hlam (hlam.trans hlam_lt_l₂) hlam_lt_l₂
  let z₁ : ι → ℝ := fun a ↦ (empiricalAsymRightFence (x a) p₁ - m) / σ
  let z₂ : ι → ℝ := fun a ↦ (empiricalAsymRightFence (x a) p₂ - m) / σ
  have hz₁_lim : Tendsto z₁ l (𝓝 z₁₀) := (hr₁.sub_const m).div_const σ
  have hz₂_lim : Tendsto z₂ l (𝓝 z₂₀) := (hr₂.sub_const m).div_const σ
  filter_upwards [
    (tendsto_iapoKernelRatio_of_tendsto hz₁₀ hz₂₀ hz₁_lim hz₂_lim l₁).eventually
      (Iio_mem_nhds (left_lt_add_div_two.mpr hker_low)),
    (tendsto_iapoKernelRatio_of_tendsto hz₁₀ hz₂₀ hz₁_lim hz₂_lim l₂).eventually
      (Ioi_mem_nhds (add_div_two_lt_right.mpr hker_high)),
    hc_lim.eventually (Ioo_mem_nhds
      (add_div_two_lt_right.mpr hker_low) (left_lt_add_div_two.mpr hker_high)),
    hr₂.eventually (Ioi_mem_nhds hm),
    hq₁.eventually (Ioo_mem_nhds hq₁₀_pos (left_lt_add_div_two.mpr hq₀_lt)),
    hq₂.eventually (Ioi_mem_nhds (add_div_two_lt_right.mpr hq₀_lt))] with a
      hker₁ hker₂ hc_a hm_a hq₁_a hq₂_a
  have hq₁₂_a := hq₁_a.2.trans hq₂_a
  have hz₂_a : 0 < z₂ a := div_pos (sub_pos.mpr hm_a) hσ
  have hz₁_a : 0 < z₁ a :=
    div_pos (sub_pos.mpr (hm_a.trans (empiricalAsymRightFence_lt_of_outsideFreq_lt hq₁₂_a))) hσ
  obtain ⟨L, hL_mem, hL_eq⟩ := intermediate_value_Icc (hl₁_lt.le.trans hlam_lt_l₂.le)
    (continuous_iapoKernelRatio hz₁_a hz₂_a).continuousOn
    ⟨(hker₁.trans hc_a.1).le, (hc_a.2.trans hker₂).le⟩
  have hL_pos : 0 < L := hl₁_pos.trans_le hL_mem.1
  have hrpow_L : (1 - Real.exp (-((z₂ a) ^ (-L)))) ^ iapoLogRatio (x a) p₁ p₂ =
      1 - Real.exp (-((z₁ a) ^ (-L))) := by
    have hu₁_L := one_sub_exp_neg_rpow_mem_Ioo hz₁_a L
    have hu₂_L := one_sub_exp_neg_rpow_mem_Ioo hz₂_a L
    apply Real.log_injOn_pos (Real.rpow_pos_of_pos hu₂_L.1 _) hu₁_L.1
    rw [Real.log_rpow hu₂_L.1, ← hL_eq, iapoKernelRatio_def,
      div_mul_cancel₀ _ (Real.log_neg hu₂_L.1 hu₂_L.2).ne]
  have hsol_L : IsIapoSolution (x a) m σ p₁ p₂
      (Real.log (empiricalAsymRightOutsideFreq (x a) p₁) /
        Real.log (1 - Real.exp (-((z₁ a) ^ (-L))))) L :=
    (isIapoSolution_iff_rpow_and_alpha_eq hσ hm_a hp₂ hq₁_a.1 hq₁₂_a).mpr ⟨hL_pos, hrpow_L, rfl⟩
  exact ⟨isIapoSolution_iapoAlpha_iapoLambda hσ hm_a hp₂ hq₁_a.1 hq₁₂_a ⟨L, hL_pos, hrpow_L⟩,
    (hsol_L.iapoLambda_eq hσ hm_a hp₂ hq₁_a.1 hq₁₂_a) ▸ hL_mem⟩

/-- Deterministic consistency bridge for IAPO estimators along an arbitrary filter `l`. -/
theorem tendsto_iapoEstimators_of_tendsto {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} [∀ a, NeZero (n a)] {x : (a : ι) → Fin (n a) → ℝ}
    {m σ p₁ p₂ α lam r₁ r₂ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ)
    (hp₂ : p₂ ∈ Set.Ioc 0 (1 / 2)) (hm : m < r₂) (hr : r₂ < r₁)
    (hr₁ : Tendsto (fun a ↦ empiricalAsymRightFence (x a) p₁) l (𝓝 r₁))
    (hr₂ : Tendsto (fun a ↦ empiricalAsymRightFence (x a) p₂) l (𝓝 r₂))
    (hq₁ : Tendsto (fun a ↦ empiricalAsymRightOutsideFreq (x a) p₁) l
      (𝓝 ((1 - Real.exp (-(((r₁ - m) / σ) ^ (-lam)))) ^ α)))
    (hq₂ : Tendsto (fun a ↦ empiricalAsymRightOutsideFreq (x a) p₂) l
      (𝓝 ((1 - Real.exp (-(((r₂ - m) / σ) ^ (-lam)))) ^ α))) :
    (∀ᶠ a in l, IsIapoSolution (x a) m σ p₁ p₂
        (iapoAlpha (x a) m σ p₁ p₂) (iapoLambda (x a) m σ p₁ p₂)) ∧
      Tendsto (fun a ↦ iapoLambda (x a) m σ p₁ p₂) l (𝓝 lam) ∧
      Tendsto (fun a ↦ iapoAlpha (x a) m σ p₁ p₂) l (𝓝 α) ∧
      Tendsto (fun a ↦ iapoTailIndex (x a) m σ p₁ p₂) l (𝓝 (α * lam)) ∧
      ∀ p ∈ Set.Ioo 0 1, Tendsto (fun a ↦ iapoQuantile (x a) m σ p₁ p₂ p) l
        (𝓝 (m + σ * (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam))) := by
  have h_sol_ev : ∀ᶠ a in l, IsIapoSolution (x a) m σ p₁ p₂
      (iapoAlpha (x a) m σ p₁ p₂) (iapoLambda (x a) m σ p₁ p₂) := by
    filter_upwards [eventually_iapoSolution_and_mem_Icc hα hlam hσ hp₂ hm hr
      (half_pos hlam) (half_lt_self hlam) hr₁ hr₂ hq₁ hq₂] with a ha using ha.1
  have h_lam_lim : Tendsto (fun a ↦ iapoLambda (x a) m σ p₁ p₂) l (𝓝 lam) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ := min (ε / 2) (lam / 2)
    filter_upwards [eventually_iapoSolution_and_mem_Icc hα hlam hσ hp₂ hm hr
      (lt_min (half_pos hε) (half_pos hlam)) ((min_le_right _ _).trans_lt (half_lt_self hlam))
      hr₁ hr₂ hq₁ hq₂] with a ha
    rw [Real.dist_eq]
    refine (abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr ha.2.2,
      sub_le_comm.mp ha.2.1⟩).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  have h_alpha_lim : Tendsto (fun a ↦ iapoAlpha (x a) m σ p₁ p₂) l (𝓝 α) := by
    set z₁₀ := (r₁ - m) / σ
    have hz₁₀ : 0 < z₁₀ := div_pos (sub_pos.mpr (hm.trans hr)) hσ
    have hu₁₀ := one_sub_exp_neg_rpow_mem_Ioo hz₁₀ lam
    have hlu₁₀_ne := (Real.log_neg hu₁₀.1 hu₁₀.2).ne
    simp_rw [iapoAlpha_def]
    have hrpow : Tendsto (fun a ↦
        ((empiricalAsymRightFence (x a) p₁ - m) / σ) ^ (-(iapoLambda (x a) m σ p₁ p₂))) l
        (𝓝 (z₁₀ ^ (-lam))) :=
      ((hr₁.sub_const m).div_const σ).rpow h_lam_lim.neg (Or.inl hz₁₀.ne')
    have hu₁_lim : Tendsto (fun a ↦
        1 - Real.exp (-(((empiricalAsymRightFence (x a) p₁ - m) / σ) ^
          (-(iapoLambda (x a) m σ p₁ p₂))))) l (𝓝 (1 - Real.exp (-(z₁₀ ^ (-lam))))) :=
      tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp hrpow.neg)
    have hdiv := (hq₁.log (Real.rpow_pos_of_pos hu₁₀.1 α).ne').div (hu₁_lim.log hu₁₀.1.ne') hlu₁₀_ne
    rwa [Real.log_rpow hu₁₀.1, mul_div_cancel_right₀ _ hlu₁₀_ne] at hdiv
  have h_tail_lim : Tendsto (fun a ↦ iapoTailIndex (x a) m σ p₁ p₂) l (𝓝 (α * lam)) := by
    simp_rw [iapoTailIndex_def]; exact h_alpha_lim.mul h_lam_lim
  refine ⟨h_sol_ev, h_lam_lim, h_alpha_lim, h_tail_lim, fun p hp ↦ ?_⟩
  simp_rw [iapoQuantile_def]
  have h1p : 1 - p ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have h_inv_α : Tendsto (fun a ↦ 1 / iapoAlpha (x a) m σ p₁ p₂) l (𝓝 (1 / α)) :=
    tendsto_const_nhds.div h_alpha_lim hα.ne'
  have h_rpow₁ : Tendsto (fun a ↦ (1 - p) ^ (1 / iapoAlpha (x a) m σ p₁ p₂)) l
      (𝓝 ((1 - p) ^ (1 / α))) := tendsto_const_nhds.rpow h_inv_α (Or.inl h1p.1.ne')
  have h1p_rpow : (1 - p) ^ (1 / α) ∈ Set.Ioo 0 1 :=
    ⟨Real.rpow_pos_of_pos h1p.1 _, Real.rpow_lt_one h1p.1.le h1p.2 (one_div_pos.mpr hα)⟩
  have h_sub_pos : 0 < 1 - (1 - p) ^ (1 / α) := sub_pos.mpr h1p_rpow.2
  have h_neg_log_pos := neg_pos.mpr (Real.log_neg h_sub_pos (sub_lt_self 1 h1p_rpow.1))
  have h_neg_log : Tendsto (fun a ↦ -Real.log (1 - (1 - p) ^ (1 / iapoAlpha (x a) m σ p₁ p₂))) l
      (𝓝 (-Real.log (1 - (1 - p) ^ (1 / α)))) :=
    ((tendsto_const_nhds.sub h_rpow₁).log h_sub_pos.ne').neg
  have h_inv_lam : Tendsto (fun a ↦ -1 / iapoLambda (x a) m σ p₁ p₂) l (𝓝 (-1 / lam)) :=
    tendsto_const_nhds.div h_lam_lim hlam.ne'
  exact tendsto_const_nhds.add
    ((h_neg_log.rpow h_inv_lam (Or.inl h_neg_log_pos.ne')).const_mul σ)

end DeterministicConsistency

end Papers.arxiv_2506_12743
