module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein,
   "Consistent Empirical Bayes Estimation of the Mean of a Mixing Distribution with Applications
   to Treatment of Nonresponse", arXiv:2511.15373 (v1), https://arxiv.org/abs/2511.15373v1.
   Original paper copyright (c) 2025 Eitan Greenshtein, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Statistics.Bayesian.MixtureLikelihood
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_15373.SurveyChannels

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Prod

/-!
# MNAR Selection Bias and Super-Population Weighted Covariate Model

This module formalizes the Missing-Not-At-Random (MNAR) positive-covariance bias of the naive
responder-only estimator, the genuine mixing-measure derivations for the discrete and continuous
Binomial-Binomial simulation configurations, and the super-population Poisson stratum-size
covariate extension from Eitan Greenshtein, *"Consistent Empirical Bayes Estimation of the Mean of
a Mixing Distribution with Applications to Treatment of Nonresponse"* (`arXiv:2511.15373v1`).

## Main declarations

* General MNAR positive-covariance bias:
  `Papers.arxiv_2511_15373.condExpectation_sub_eq_cov_div`,
  `Papers.arxiv_2511_15373.integral_lt_condExpectation_of_cov_pos`.
* Discrete and continuous Binomial-Binomial MNAR mixing measures and naive responder limits:
  `Papers.arxiv_2511_15373.table1_populationMean`,
  `Papers.arxiv_2511_15373.table1NaiveResponderLimit`,
  `Papers.arxiv_2511_15373.half_lt_table1NaiveResponderLimit`,
  `Papers.arxiv_2511_15373.table1MixingDist`,
  `Papers.arxiv_2511_15373.integral_snd_table1MixingDist`,
  `Papers.arxiv_2511_15373.naiveResponderRatio_table1MixingDist`,
  `Papers.arxiv_2511_15373.uniformSquareProba`,
  `Papers.arxiv_2511_15373.toMeasure_uniformSquareProba`,
  `Papers.arxiv_2511_15373.table2MixingDist`,
  `Papers.arxiv_2511_15373.table2_populationMean`,
  `Papers.arxiv_2511_15373.table2NaiveResponderLimit`,
  `Papers.arxiv_2511_15373.half_lt_table2NaiveResponderLimit`,
  `Papers.arxiv_2511_15373.integral_snd_table2MixingDist`,
  `Papers.arxiv_2511_15373.naiveResponderRatio_table2MixingDist`.
* Super-population weighted-stratum covariate model:
  `Papers.arxiv_2511_15373.weightedStratumResponseSet`,
  `Papers.arxiv_2511_15373.weightedStratumScore`, `Papers.arxiv_2511_15373.weightedStratumPMF`,
  `Papers.arxiv_2511_15373.responseProb_weightedStratumPMF`,
  `Papers.arxiv_2511_15373.condResponseMean_weightedStratumPMF`.

## Source correspondence

* Section 1.2 (`sts.tex` lines 290–297): general positive-covariance bias of the naive
  responder-only ratio `E[h(Y) I] / E[I]` relative to `E[h(Y)]`
  (`condExpectation_sub_eq_cov_div`, `integral_lt_condExpectation_of_cov_pos`).
* Section 4 (`sts.tex` lines 1071–1133): two-point (`table1MixingDist`) and two-component
  uniform square
  (`table2MixingDist`) mixing distributions on `ℝ × ℝ`, their exact population mean `1 / 2`
  (`integral_snd_table1MixingDist`, `integral_snd_table2MixingDist`), exact naive responder ratio
  under the Binomial-Binomial model (`naiveResponderRatio_table1MixingDist`,
  `naiveResponderRatio_table2MixingDist`), and strict positive selection bias
  (`half_lt_table1NaiveResponderLimit`, `half_lt_table2NaiveResponderLimit`).
* Section 5 (`sts.tex` lines 1174–1185): super-population Poisson
  stratum-size covariate augmentation (`weightedStratumResponseSet`, `weightedStratumScore`,
  `weightedStratumPMF`, `responseProb_weightedStratumPMF`, `condResponseMean_weightedStratumPMF`).
-/

public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2511_15373

/-! ### General MNAR positive-covariance bias -/

section GeneralMNARBias

/-- Identity expressing the bias of the responder-weighted ratio
`(∫ hY * I dP) / (∫ I dP)` relative to `∫ hY dP` as `Cov_P(hY, I) / E_P[I]` on any probability
space `(Ω, P)` whenever `∫ I dP ≠ 0`. -/
theorem condExpectation_sub_eq_cov_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {hY I : Ω → ℝ}
    (hhY : Integrable hY P) (hI_int : Integrable I P)
    (hprod : Integrable (fun ω ↦ hY ω * I ω) P) (hI : ∫ ω, I ω ∂P ≠ 0) :
    (∫ ω, hY ω * I ω ∂P) / (∫ ω, I ω ∂P) - ∫ ω, hY ω ∂P =
      (∫ ω, (hY ω - ∫ z, hY z ∂P) * (I ω - ∫ z, I z ∂P) ∂P) / (∫ ω, I ω ∂P) := by
  set μY : ℝ := ∫ z, hY z ∂P
  set μI : ℝ := ∫ z, I z ∂P
  have h1 : Integrable (fun ω ↦ μI * hY ω) P := hhY.const_mul μI
  have h2 : Integrable (fun ω ↦ μY * I ω) P := hI_int.const_mul μY
  have h3 : Integrable (fun _ : Ω ↦ μY * μI) P := integrable_const (μY * μI)
  have h12 : Integrable (fun ω ↦ hY ω * I ω - μI * hY ω) P := hprod.sub h1
  have h123 : Integrable (fun ω ↦ hY ω * I ω - μI * hY ω - μY * I ω) P := h12.sub h2
  have hexpand : (fun ω ↦ (hY ω - μY) * (I ω - μI)) =
      fun ω ↦ ((hY ω * I ω - μI * hY ω) - μY * I ω) + μY * μI := by
    funext ω; ring
  have hcov_eq : ∫ ω, (hY ω - μY) * (I ω - μI) ∂P = (∫ ω, hY ω * I ω ∂P) - μY * μI := by
    rw [hexpand, integral_add h123 h3, integral_sub h12 h2,
      integral_sub hprod h1, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ ω, hY ω * I ω ∂P) - μI * μY - μY * μI + μY * μI = _
    ring
  rw [hcov_eq, sub_div, mul_div_cancel_right₀ _ hI]

/-- Under `0 < ∫ I dP` and `0 < Cov_P(hY, I)`, the naive responder-only expectation
`(∫ hY * I dP) / (∫ I dP)` strictly exceeds the population mean `∫ hY dP`. -/
theorem integral_lt_condExpectation_of_cov_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {hY I : Ω → ℝ}
    (hhY : Integrable hY P) (hI_int : Integrable I P)
    (hprod : Integrable (fun ω ↦ hY ω * I ω) P)
    (hI_pos : 0 < ∫ ω, I ω ∂P)
    (hcov : 0 < ∫ ω, (hY ω - ∫ z, hY z ∂P) * (I ω - ∫ z, I z ∂P) ∂P) :
    ∫ ω, hY ω ∂P < (∫ ω, hY ω * I ω ∂P) / (∫ ω, I ω ∂P) := by
  have hdiff := condExpectation_sub_eq_cov_div hhY hI_int hprod hI_pos.ne'
  have hpos : 0 < (∫ ω, hY ω * I ω ∂P) / (∫ ω, I ω ∂P) - ∫ ω, hY ω ∂P := by
    rw [hdiff]; exact div_pos hcov hI_pos
  linarith

end GeneralMNARBias

/-! ### MNAR selection bias of the naive responder estimator -/

section MNARBias

private lemma setIntegral_stratumPropScore_mul_binomStratumPMF_of_ne {κ : ℕ} {π p : ℝ}
    (hne : 1 - (1 - π) ^ κ ≠ 0) :
    ∫ y in binomStratumResponseSet κ,
      stratumPropScore y * binomStratumPMF κ y (π, p) ∂Measure.count =
      p * (1 - (1 - π) ^ κ) := by
  have hmean := condResponseMean_binomStratumPMF (κ := κ) (π := π) (p := p) hne
  rw [condResponseMean_eq_div MeasurableSet.of_discrete, responseProb_binomStratumPMF] at hmean
  calc ∫ y in binomStratumResponseSet κ,
          stratumPropScore y * binomStratumPMF κ y (π, p) ∂Measure.count
      = ((∫ y in binomStratumResponseSet κ,
            stratumPropScore y * binomStratumPMF κ y (π, p) ∂Measure.count) /
          (1 - (1 - π) ^ κ)) * (1 - (1 - π) ^ κ) := (div_mul_cancel₀ _ hne).symm
    _ = p * (1 - (1 - π) ^ κ) := by rw [hmean]

/-- In the symmetric two-stratum configuration with equal weights on `1 / 2 - δ` and `1 / 2 + δ`,
the true population mean equals `1 / 2`. -/
theorem table1_populationMean (δ : ℝ) :
    ((1 / 2 - δ) + (1 / 2 + δ)) / 2 = 1 / 2 := by ring

/-- Asymptotic limit of the naive responder-only estimator in the symmetric two-stratum Binomial
MNAR configuration with stratum sample size `κ` and parameter offset `δ`. -/
noncomputable def table1NaiveResponderLimit (κ : ℕ) (δ : ℝ) : ℝ :=
  ((1 / 2 - δ) * (1 - (1 - (1 / 2 - δ)) ^ κ) +
    (1 / 2 + δ) * (1 - (1 - (1 / 2 + δ)) ^ κ)) /
  ((1 - (1 - (1 / 2 - δ)) ^ κ) + (1 - (1 - (1 / 2 + δ)) ^ κ))

/-- Unfolding lemma for `table1NaiveResponderLimit`. -/
lemma table1NaiveResponderLimit_def (κ : ℕ) (δ : ℝ) :
    table1NaiveResponderLimit κ δ =
      ((1 / 2 - δ) * (1 - (1 - (1 / 2 - δ)) ^ κ) +
        (1 / 2 + δ) * (1 - (1 - (1 / 2 + δ)) ^ κ)) /
      ((1 - (1 - (1 / 2 - δ)) ^ κ) + (1 - (1 - (1 / 2 + δ)) ^ κ)) := by rfl

/-- Strict positive MNAR selection bias `1 / 2 < table1NaiveResponderLimit κ δ` for all `1 ≤ κ` and
`0 < δ < 1 / 2`. -/
theorem half_lt_table1NaiveResponderLimit {κ : ℕ} {δ : ℝ}
    (hκ : 1 ≤ κ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    1 / 2 < table1NaiveResponderLimit κ δ := by
  rw [table1NaiveResponderLimit_def]
  have hκ_ne : κ ≠ 0 := Nat.ne_of_gt hκ
  have hpow_lt : (1 - (1 / 2 + δ)) ^ κ < (1 - (1 / 2 - δ)) ^ κ :=
    pow_lt_pow_left₀ (by linarith) (by linarith) hκ_ne
  have hpow_lt_one : (1 - (1 / 2 - δ)) ^ κ < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) hκ_ne
  set r₁ : ℝ := 1 - (1 - (1 / 2 - δ)) ^ κ
  set r₂ : ℝ := 1 - (1 - (1 / 2 + δ)) ^ κ
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr_lt : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  rw [lt_div_iff₀ (by linarith : 0 < r₁ + r₂)]
  have hdiff : ((1 / 2 - δ) * r₁ + (1 / 2 + δ) * r₂) - 1 / 2 * (r₁ + r₂) = δ * (r₂ - r₁) := by
    ring
  have hpos : 0 < δ * (r₂ - r₁) := mul_pos hδ₀ (sub_pos.mpr hr_lt)
  linarith

/-- Symmetric two-point mixing distribution
`1/2 • δ_{(1/2 - δ, 1/2 - δ)} + 1/2 • δ_{(1/2 + δ, 1/2 + δ)}` on `ℝ × ℝ`. -/
noncomputable def table1MixingDist (δ : ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  (diracProba (1 / 2 - δ, 1 / 2 - δ)).convexComb ENNReal.inv_two_add_inv_two
    (diracProba (1 / 2 + δ, 1 / 2 + δ))

/-- Unfolding lemma for `table1MixingDist`. -/
lemma table1MixingDist_def (δ : ℝ) :
    table1MixingDist δ =
      (diracProba (1 / 2 - δ, 1 / 2 - δ)).convexComb ENNReal.inv_two_add_inv_two
        (diracProba (1 / 2 + δ, 1 / 2 + δ)) := by rfl

private lemma integral_table1MixingDist (δ : ℝ) (g : ℝ × ℝ → ℝ) :
    ∫ θ : ℝ × ℝ, g θ ∂(table1MixingDist δ : Measure (ℝ × ℝ)) =
      (1 / 2 : ℝ) * g (1 / 2 - δ, 1 / 2 - δ) + (1 / 2 : ℝ) * g (1 / 2 + δ, 1 / 2 + δ) := by
  have hinv_ne : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by simp
  rw [table1MixingDist_def, ProbabilityMeasure.toMeasure_convexComb]
  change ∫ θ : ℝ × ℝ, g θ ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 / 2 - δ, 1 / 2 - δ) +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 / 2 + δ, 1 / 2 + δ)) = _
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure hinv_ne)
      ((integrable_dirac (by simp)).smul_measure hinv_ne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]
  norm_num

/-- Under `table1MixingDist δ`, the mixing-distribution population mean `∫ θ, θ.2 dG` equals
`1 / 2`. -/
theorem integral_snd_table1MixingDist (δ : ℝ) :
    ∫ θ : ℝ × ℝ, θ.2 ∂(table1MixingDist δ : Measure (ℝ × ℝ)) = 1 / 2 := by
  rw [integral_table1MixingDist]; ring

/-- Under `table1MixingDist δ` with `1 ≤ κ` and `0 < δ < 1 / 2`, the exact naive responder ratio of
the Binomial-Binomial model equals `table1NaiveResponderLimit κ δ`. -/
theorem naiveResponderRatio_table1MixingDist {κ : ℕ} {δ : ℝ}
    (hκ : 1 ≤ κ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    (∫ θ : ℝ × ℝ,
        (∫ y in binomStratumResponseSet κ,
          stratumPropScore y * binomStratumPMF κ y θ ∂Measure.count)
        ∂(table1MixingDist δ : Measure (ℝ × ℝ))) /
      (∫ θ : ℝ × ℝ,
        responseProb Measure.count (binomStratumPMF κ) (binomStratumResponseSet κ) θ
        ∂(table1MixingDist δ : Measure (ℝ × ℝ))) =
      table1NaiveResponderLimit κ δ := by
  have hκ_ne : κ ≠ 0 := Nat.ne_of_gt hκ
  have hne₁ : 1 - (1 - (1 / 2 - δ)) ^ κ ≠ 0 := by
    have hlt : (1 - (1 / 2 - δ)) ^ κ < 1 := pow_lt_one₀ (by linarith) (by linarith) hκ_ne
    linarith
  have hne₂ : 1 - (1 - (1 / 2 + δ)) ^ κ ≠ 0 := by
    have hlt : (1 - (1 / 2 + δ)) ^ κ < 1 := pow_lt_one₀ (by linarith) (by linarith) hκ_ne
    linarith
  rw [integral_table1MixingDist, integral_table1MixingDist,
    setIntegral_stratumPropScore_mul_binomStratumPMF_of_ne hne₁,
    setIntegral_stratumPropScore_mul_binomStratumPMF_of_ne hne₂,
    responseProb_binomStratumPMF, responseProb_binomStratumPMF, table1NaiveResponderLimit_def,
    ← mul_add, ← mul_add, mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]

private lemma intervalIntegral_id_eq (a b : ℝ) :
    ∫ x in a..b, x = (b - a) * (a + b) / 2 := by
  have hrefl : ∫ x in a..b, ((a + b) - x) = ∫ x in a..b, x := by
    have h := intervalIntegral.integral_comp_sub_left (fun u ↦ u) (a + b) (a := a) (b := b)
    rwa [show a + b - b = a by ring, show a + b - a = b by ring] at h
  have hlin : ∫ x in a..b, ((a + b) - x) = (b - a) * (a + b) - ∫ x in a..b, x := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ a + b) (g := fun x : ℝ ↦ x)
      intervalIntegrable_const (continuous_id.intervalIntegrable a b),
      intervalIntegral.integral_const, smul_eq_mul]
  linarith

/-- Uniform probability measure on the compact square `[a, b] × [a, b]` for `a < b`. -/
noncomputable def uniformSquareProba (a b : ℝ) (hab : a < b) : ProbabilityMeasure (ℝ × ℝ) :=
  let μ : Measure ℝ := ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Set.Icc a b)
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
      smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hab).le),
      inv_mul_cancel₀ (sub_pos.mpr hab).ne', ENNReal.ofReal_one]
  ⟨μ.prod μ, inferInstance⟩

/-- Underlying measure of `uniformSquareProba a b hab`. -/
theorem toMeasure_uniformSquareProba (a b : ℝ) (hab : a < b) :
    (uniformSquareProba a b hab : Measure (ℝ × ℝ)) =
      (ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Set.Icc a b)).prod
        (ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Set.Icc a b)) := by rfl

/-- Equal-weight two-component continuous mixing distribution
`1/2 • Uniform([0.1, 0.6]²) + 1/2 • Uniform([0.4, 0.9]²)` on `ℝ × ℝ`. -/
noncomputable def table2MixingDist : ProbabilityMeasure (ℝ × ℝ) :=
  (uniformSquareProba (0.1 : ℝ) 0.6 (by norm_num)).convexComb ENNReal.inv_two_add_inv_two
    (uniformSquareProba (0.4 : ℝ) 0.9 (by norm_num))

/-- Unfolding lemma for `table2MixingDist`. -/
lemma table2MixingDist_def :
    table2MixingDist =
      (uniformSquareProba (0.1 : ℝ) 0.6 (by norm_num)).convexComb ENNReal.inv_two_add_inv_two
        (uniformSquareProba (0.4 : ℝ) 0.9 (by norm_num)) := by rfl

private lemma integrable_uniformIcc_of_continuous {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Set.Icc a b)) :=
  (hf.continuousOn.integrableOn_Icc).smul_measure ENNReal.ofReal_ne_top

private lemma integral_uniformIcc_eq {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ x, f x ∂(ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Set.Icc a b)) =
      (b - a)⁻¹ * ∫ x in a..b, f x := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_pos.mpr hab).le),
    smul_eq_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]

private lemma integral_uniformSquareProba_mul {a b : ℝ} (hab : a < b) (f g : ℝ → ℝ) :
    ∫ θ : ℝ × ℝ, f θ.1 * g θ.2 ∂(uniformSquareProba a b hab : Measure (ℝ × ℝ)) =
      ((b - a)⁻¹ * ∫ x in a..b, f x) * ((b - a)⁻¹ * ∫ y in a..b, g y) := by
  rw [toMeasure_uniformSquareProba, MeasureTheory.integral_prod_mul,
    integral_uniformIcc_eq hab f, integral_uniformIcc_eq hab g]

private lemma integral_table2MixingDist_mul {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ θ : ℝ × ℝ, f θ.1 * g θ.2 ∂(table2MixingDist : Measure (ℝ × ℝ)) =
      (1 / 2 : ℝ) *
        ((((0.6 : ℝ) - 0.1)⁻¹ * ∫ x in (0.1 : ℝ)..0.6, f x) *
          (((0.6 : ℝ) - 0.1)⁻¹ * ∫ y in (0.1 : ℝ)..0.6, g y)) +
      (1 / 2 : ℝ) *
        ((((0.9 : ℝ) - 0.4)⁻¹ * ∫ x in (0.4 : ℝ)..0.9, f x) *
          (((0.9 : ℝ) - 0.4)⁻¹ * ∫ y in (0.4 : ℝ)..0.9, g y)) := by
  have hinv_ne : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by simp
  have hint1 : Integrable (fun θ : ℝ × ℝ ↦ f θ.1 * g θ.2)
      (uniformSquareProba (0.1 : ℝ) 0.6 (by norm_num) : Measure (ℝ × ℝ)) := by
    rw [toMeasure_uniformSquareProba]
    exact (integrable_uniformIcc_of_continuous hf).mul_prod (integrable_uniformIcc_of_continuous hg)
  have hint2 : Integrable (fun θ : ℝ × ℝ ↦ f θ.1 * g θ.2)
      (uniformSquareProba (0.4 : ℝ) 0.9 (by norm_num) : Measure (ℝ × ℝ)) := by
    rw [toMeasure_uniformSquareProba]
    exact (integrable_uniformIcc_of_continuous hf).mul_prod (integrable_uniformIcc_of_continuous hg)
  rw [table2MixingDist_def, ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure (hint1.smul_measure hinv_ne) (hint2.smul_measure hinv_ne),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    integral_uniformSquareProba_mul, integral_uniformSquareProba_mul]
  have hhalf : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by norm_num
  rw [hhalf]

/-- In the continuous two-component uniform MNAR mixture
`1/2 • Uniform([0.1, 0.6]²) + 1/2 • Uniform([0.4, 0.9]²)`, the population mean of `p` equals
`1 / 2`. -/
theorem table2_populationMean :
    (1 / 2 : ℝ) * ((∫ p in (0.1 : ℝ)..0.6, p) / (0.6 - 0.1)) +
      (1 / 2 : ℝ) * ((∫ p in (0.4 : ℝ)..0.9, p) / (0.9 - 0.4)) = 1 / 2 := by
  rw [intervalIntegral_id_eq, intervalIntegral_id_eq]
  norm_num

/-- Under `table2MixingDist`, the mixing-distribution population mean `∫ θ, θ.2 dG` equals
`1 / 2`. -/
theorem integral_snd_table2MixingDist :
    ∫ θ : ℝ × ℝ, θ.2 ∂(table2MixingDist : Measure (ℝ × ℝ)) = 1 / 2 := by
  have hrew : (fun θ : ℝ × ℝ ↦ θ.2) = fun θ : ℝ × ℝ ↦ (1 : ℝ) * θ.2 := by
    funext θ; rw [one_mul]
  rw [hrew,
    integral_table2MixingDist_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun p : ℝ ↦ p)
      continuous_const continuous_id,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral_id_eq, intervalIntegral_id_eq]
  norm_num

/-- Asymptotic limit of the naive responder-only estimator in the continuous two-component uniform
MNAR configuration `1/2 • Uniform([0.1, 0.6]²) + 1/2 • Uniform([0.4, 0.9]²)` with stratum sample
size `κ`. -/
noncomputable def table2NaiveResponderLimit (κ : ℕ) : ℝ :=
  ((0.35 : ℝ) * (∫ π in (0.1 : ℝ)..0.6, (1 - (1 - π) ^ κ)) +
    (0.65 : ℝ) * (∫ π in (0.4 : ℝ)..0.9, (1 - (1 - π) ^ κ))) /
  ((∫ π in (0.1 : ℝ)..0.6, (1 - (1 - π) ^ κ)) +
    (∫ π in (0.4 : ℝ)..0.9, (1 - (1 - π) ^ κ)))

/-- Unfolding lemma for `table2NaiveResponderLimit`. -/
lemma table2NaiveResponderLimit_def (κ : ℕ) :
    table2NaiveResponderLimit κ =
      ((0.35 : ℝ) * (∫ π in (0.1 : ℝ)..0.6, (1 - (1 - π) ^ κ)) +
        (0.65 : ℝ) * (∫ π in (0.4 : ℝ)..0.9, (1 - (1 - π) ^ κ))) /
      ((∫ π in (0.1 : ℝ)..0.6, (1 - (1 - π) ^ κ)) +
        (∫ π in (0.4 : ℝ)..0.9, (1 - (1 - π) ^ κ))) := by rfl

private lemma ae_stratumIntegral_uniformSquareProba {κ : ℕ} (hκ : 1 ≤ κ)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    ∀ᵐ θ : ℝ × ℝ ∂(uniformSquareProba a b hab : Measure (ℝ × ℝ)),
      ∫ y in binomStratumResponseSet κ,
        stratumPropScore y * binomStratumPMF κ y θ ∂Measure.count =
        (1 - (1 - θ.1) ^ κ) * θ.2 := by
  have hae : ∀ᵐ θ : ℝ × ℝ ∂(uniformSquareProba a b hab : Measure (ℝ × ℝ)), θ.1 ∈ Set.Icc a b := by
    rw [toMeasure_uniformSquareProba, ae_iff]
    have hset : {θ : ℝ × ℝ | ¬ θ.1 ∈ Set.Icc a b} = (Set.Icc a b)ᶜ ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨x, y⟩; simp
    rw [hset, Measure.prod_prod]
    simp [smul_apply, Measure.restrict_apply measurableSet_Icc.compl]
  filter_upwards [hae] with θ hθ
  have hlt : (1 - θ.1) ^ κ < 1 :=
    pow_lt_one₀ (by linarith [hθ.2]) (by linarith [hθ.1]) (Nat.ne_of_gt hκ)
  rw [setIntegral_stratumPropScore_mul_binomStratumPMF_of_ne (by linarith), mul_comm]

/-- Under `table2MixingDist` with `1 ≤ κ`, the exact naive responder ratio of the Binomial-Binomial
model equals `table2NaiveResponderLimit κ`. -/
theorem naiveResponderRatio_table2MixingDist {κ : ℕ} (hκ : 1 ≤ κ) :
    (∫ θ : ℝ × ℝ,
        (∫ y in binomStratumResponseSet κ,
          stratumPropScore y * binomStratumPMF κ y θ ∂Measure.count)
        ∂(table2MixingDist : Measure (ℝ × ℝ))) /
      (∫ θ : ℝ × ℝ,
        responseProb Measure.count (binomStratumPMF κ) (binomStratumResponseSet κ) θ
        ∂(table2MixingDist : Measure (ℝ × ℝ))) =
      table2NaiveResponderLimit κ := by
  have hae : ∀ᵐ θ : ℝ × ℝ ∂(table2MixingDist : Measure (ℝ × ℝ)),
      ∫ y in binomStratumResponseSet κ,
        stratumPropScore y * binomStratumPMF κ y θ ∂Measure.count =
        (1 - (1 - θ.1) ^ κ) * θ.2 := by
    rw [table2MixingDist_def, ProbabilityMeasure.toMeasure_convexComb, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure
      (ae_stratumIntegral_uniformSquareProba hκ (by norm_num) (by norm_num) (by norm_num)) _,
      Measure.ae_smul_measure
      (ae_stratumIntegral_uniformSquareProba hκ (by norm_num) (by norm_num) (by norm_num)) _⟩
  have hnum : ∫ θ : ℝ × ℝ,
      (∫ y in binomStratumResponseSet κ,
        stratumPropScore y * binomStratumPMF κ y θ ∂Measure.count)
      ∂(table2MixingDist : Measure (ℝ × ℝ)) =
      (0.35 : ℝ) * (∫ π in (0.1 : ℝ)..0.6, (1 - (1 - π) ^ κ)) +
        (0.65 : ℝ) * (∫ π in (0.4 : ℝ)..0.9, (1 - (1 - π) ^ κ)) := by
    rw [integral_congr_ae hae,
      integral_table2MixingDist_mul
        (f := fun π : ℝ ↦ 1 - (1 - π) ^ κ) (g := fun p : ℝ ↦ p)
        (by fun_prop) continuous_id,
      intervalIntegral_id_eq, intervalIntegral_id_eq]
    ring
  have hden : ∫ θ : ℝ × ℝ,
      responseProb Measure.count (binomStratumPMF κ) (binomStratumResponseSet κ) θ
      ∂(table2MixingDist : Measure (ℝ × ℝ)) =
      (∫ π in (0.1 : ℝ)..0.6, (1 - (1 - π) ^ κ)) +
        (∫ π in (0.4 : ℝ)..0.9, (1 - (1 - π) ^ κ)) := by
    have hrew : (fun θ : ℝ × ℝ ↦
        responseProb Measure.count (binomStratumPMF κ) (binomStratumResponseSet κ) θ) =
        fun θ : ℝ × ℝ ↦ (1 - (1 - θ.1) ^ κ) * (1 : ℝ) := by
      funext ⟨π, p⟩; rw [responseProb_binomStratumPMF, mul_one]
    rw [hrew,
      integral_table2MixingDist_mul
        (f := fun π : ℝ ↦ 1 - (1 - π) ^ κ) (g := fun _ : ℝ ↦ (1 : ℝ))
        (by fun_prop) continuous_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const]
    norm_num; ring
  rw [hnum, hden, table2NaiveResponderLimit_def]

/-- Strict positive MNAR selection bias `1 / 2 < table2NaiveResponderLimit κ` for all `1 ≤ κ`. -/
theorem half_lt_table2NaiveResponderLimit {κ : ℕ} (hκ : 1 ≤ κ) :
    1 / 2 < table2NaiveResponderLimit κ := by
  rw [table2NaiveResponderLimit_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hκ
  let I₁ : ℝ := ∫ π in (0.1 : ℝ)..0.6, (1 - (1 - π) ^ (m + 1))
  let I₂ : ℝ := ∫ π in (0.4 : ℝ)..0.9, (1 - (1 - π) ^ (m + 1))
  change 1 / 2 < ((0.35 : ℝ) * I₁ + (0.65 : ℝ) * I₂) / (I₁ + I₂)
  have hle : (0.1 : ℝ) ≤ 0.6 := by norm_num
  have hint₁ : IntervalIntegrable (fun π : ℝ ↦ 1 - (1 - π) ^ (m + 1)) volume 0.1 0.6 :=
    (by fun_prop : Continuous fun π : ℝ ↦ 1 - (1 - π) ^ (m + 1)).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable (fun π : ℝ ↦ 1 - (0.7 - π) ^ (m + 1)) volume 0.1 0.6 :=
    (by fun_prop : Continuous fun π : ℝ ↦ 1 - (0.7 - π) ^ (m + 1)).intervalIntegrable _ _
  have hI₁_pos : 0 < I₁ := by
    have h9 : (0.9 : ℝ) ^ (m + 1) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero m)
    have hmono : ∫ _ in (0.1 : ℝ)..0.6, (1 - (0.9 : ℝ) ^ (m + 1)) ≤ I₁ :=
      intervalIntegral.integral_mono_on hle intervalIntegrable_const hint₁ fun π hπ ↦ by
        have hp : (1 - π) ^ (m + 1) ≤ (0.9 : ℝ) ^ (m + 1) :=
          pow_le_pow_left₀ (by linarith [hπ.2]) (by linarith [hπ.1]) (m + 1)
        linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    nlinarith
  have hI₂_shift : I₂ = ∫ π in (0.1 : ℝ)..0.6, (1 - (0.7 - π) ^ (m + 1)) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun u ↦ 1 - (1 - u) ^ (m + 1)) (0.3 : ℝ) (a := (0.1 : ℝ)) (b := 0.6)
    rw [show (0.1 : ℝ) + 0.3 = 0.4 by norm_num, show (0.6 : ℝ) + 0.3 = 0.9 by norm_num] at h
    dsimp only [I₂]; rw [← h]
    exact intervalIntegral.integral_congr fun π _ ↦ by congr 2; ring
  have hdiff_pos : 0 < I₂ - I₁ := by
    have hsub : I₂ - I₁ =
        ∫ π in (0.1 : ℝ)..0.6, ((1 - π) ^ (m + 1) - (0.7 - π) ^ (m + 1)) := by
      rw [hI₂_shift]; dsimp only [I₁]; rw [← intervalIntegral.integral_sub hint₂ hint₁]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hsub]
    have hmono : ∫ _ in (0.1 : ℝ)..0.6, ((0.3 : ℝ) * (0.4 : ℝ) ^ m) ≤
        ∫ π in (0.1 : ℝ)..0.6, ((1 - π) ^ (m + 1) - (0.7 - π) ^ (m + 1)) := by
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
        ((by fun_prop : Continuous fun π : ℝ ↦
          (1 - π) ^ (m + 1) - (0.7 - π) ^ (m + 1)).intervalIntegrable _ _)
        fun π hπ ↦ ?_
      have hb_nn : 0 ≤ 0.7 - π := by linarith [hπ.2]
      have hpow_ab : (0.7 - π) ^ m ≤ (1 - π) ^ m := pow_le_pow_left₀ hb_nn (by linarith) m
      have hpow_lo : (0.4 : ℝ) ^ m ≤ (1 - π) ^ m :=
        pow_le_pow_left₀ (by norm_num) (by linarith [hπ.2]) m
      calc (0.3 : ℝ) * (0.4 : ℝ) ^ m
          ≤ (0.3 : ℝ) * (1 - π) ^ m := mul_le_mul_of_nonneg_left hpow_lo (by norm_num)
        _ = (1 - π) * (1 - π) ^ m - (0.7 - π) * (1 - π) ^ m := by ring
        _ ≤ (1 - π) * (1 - π) ^ m - (0.7 - π) * (0.7 - π) ^ m :=
            sub_le_sub_left (mul_le_mul_of_nonneg_left hpow_ab hb_nn) _
        _ = (1 - π) ^ (m + 1) - (0.7 - π) ^ (m + 1) := by rw [pow_succ', pow_succ']
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have : 0 < ((0.6 : ℝ) - 0.1) * ((0.3 : ℝ) * (0.4 : ℝ) ^ m) := by positivity
    linarith
  rw [lt_div_iff₀ (by linarith : 0 < I₁ + I₂)]
  have halg : ((0.35 : ℝ) * I₁ + (0.65 : ℝ) * I₂) - 1 / 2 * (I₁ + I₂) =
      (0.15 : ℝ) * (I₂ - I₁) := by ring
  nlinarith

end MNARBias

/-! ### Super-population weighted-stratum covariate model -/

section WeightedStratum

private lemma hasSum_poissonPMF_local (lam : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) 1 := by
  have hexp : HasSum (fun n : ℕ ↦ lam ^ n / (n.factorial : ℝ)) (Real.exp lam) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable lam).hasSum
  have hmul := hexp.mul_left (Real.exp (-lam))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  exact hmul.congr_fun fun _ ↦ by ring

private lemma hasSum_mul_poissonPMF_local (lam : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ))) lam := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have hbase := (hasSum_poissonPMF_local lam).mul_left lam
  rw [mul_one] at hbase
  refine hbase.congr_fun fun m ↦ ?_
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
  field_simp [hm_ne, (Nat.cast_ne_zero.mpr m.factorial_ne_zero : (m.factorial : ℝ) ≠ 0)]

/-- Response region `{z : (ℕ × ℕ) × ℕ | z.1 ∈ binomStratumResponseSet κ}` for the weighted-stratum
model observing `((x, k), N)` with stratum responder counts `(x, k)` and stratum size `N`. -/
def weightedStratumResponseSet (κ : ℕ) : Set ((ℕ × ℕ) × ℕ) :=
  {z | z.1 ∈ binomStratumResponseSet κ}

/-- Unfolding lemma for `weightedStratumResponseSet`. -/
lemma weightedStratumResponseSet_def (κ : ℕ) :
    weightedStratumResponseSet κ = {z | z.1 ∈ binomStratumResponseSet κ} := by rfl

@[simp, grind =]
lemma mem_weightedStratumResponseSet {κ : ℕ} {z : (ℕ × ℕ) × ℕ} :
    z ∈ weightedStratumResponseSet κ ↔ z.1 ∈ binomStratumResponseSet κ := by rfl

/-- Size-weighted responder score `stratumPropScore z.1 * (z.2 : ℝ)` estimating `p * N` on a
responding stratum. -/
noncomputable def weightedStratumScore (z : (ℕ × ℕ) × ℕ) : ℝ :=
  stratumPropScore z.1 * (z.2 : ℝ)

/-- Unfolding lemma for `weightedStratumScore`. -/
lemma weightedStratumScore_def (z : (ℕ × ℕ) × ℕ) :
    weightedStratumScore z = stratumPropScore z.1 * (z.2 : ℝ) := by rfl

@[simp, grind =]
lemma weightedStratumScore_apply (z : (ℕ × ℕ) × ℕ) :
    weightedStratumScore z = stratumPropScore z.1 * (z.2 : ℝ) := by rfl

/-- Joint PMF of `z = ((x, k), N)` under parameter `θ = (π, p, λ)`, combining `binomStratumPMF κ`
for `(x, k)` with an independent `Poisson(λ)` distribution on `N`. -/
noncomputable def weightedStratumPMF (κ : ℕ) (z : (ℕ × ℕ) × ℕ) (θ : ℝ × ℝ × ℝ) : ℝ :=
  binomStratumPMF κ z.1 (θ.1, θ.2.1) *
    (Real.exp (-θ.2.2) * θ.2.2 ^ z.2 / (z.2.factorial : ℝ))

/-- Unfolding lemma for `weightedStratumPMF`. -/
lemma weightedStratumPMF_def (κ : ℕ) (z : (ℕ × ℕ) × ℕ) (θ : ℝ × ℝ × ℝ) :
    weightedStratumPMF κ z θ =
      binomStratumPMF κ z.1 (θ.1, θ.2.1) *
        (Real.exp (-θ.2.2) * θ.2.2 ^ z.2 / (z.2.factorial : ℝ)) := by rfl

@[simp, grind =]
lemma weightedStratumPMF_apply (κ : ℕ) (z : (ℕ × ℕ) × ℕ) (θ : ℝ × ℝ × ℝ) :
    weightedStratumPMF κ z θ =
      binomStratumPMF κ z.1 (θ.1, θ.2.1) *
        (Real.exp (-θ.2.2) * θ.2.2 ^ z.2 / (z.2.factorial : ℝ)) := by rfl

private lemma indicator_eq_finsetSum_ite {α : Type*} [DecidableEq α]
    {A : Set α} {s : Finset α} (hs : (s : Set α) = A) (H g : α → ℝ) :
    A.indicator (fun a ↦ H a * g a) =
      fun a : α ↦ ∑ x ∈ s, H x * (if a = x then g a else 0) := by
  ext a
  by_cases ha : a ∈ A
  · have ha_s : a ∈ s := by rw [← Finset.mem_coe, hs]; exact ha
    rw [Set.indicator_of_mem ha, Finset.sum_eq_single a]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro hnot; exact absurd ha_s hnot
  · rw [Set.indicator_of_notMem ha, Finset.sum_eq_zero]
    intro x hx
    by_cases hax : a = x
    · exact absurd (hax ▸ (hs ▸ Finset.mem_coe.mpr hx)) ha
    · simp [hax]

private lemma integral_ite_eq_of_hasSum {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq β] (proj : α → β) (q : α → ℝ) {R : ℝ}
    (hq_nn : ∀ a, 0 ≤ q a) (hq_sum : ∀ b, HasSum (fun a ↦ if proj a = b then q a else 0) R)
    (b : β) :
    Integrable (fun a ↦ if proj a = b then q a else 0) Measure.count ∧
      ∫ a, (if proj a = b then q a else 0) ∂Measure.count = R := by
  let g : α → ℝ := fun a ↦ if proj a = b then q a else 0
  have hint : Integrable g Measure.count :=
    integrable_sum_measure (fun _ ↦ integrable_dirac (by simp))
      (by convert (hq_sum b).summable using 1; funext a; rw [integral_dirac]
          exact Real.norm_of_nonneg (by dsimp [g]; split_ifs <;> [exact hq_nn a; exact le_rfl]))
  have hhas' : HasSum g (∫ a, g a ∂Measure.count) := by
    simpa [Measure.count, integral_dirac] using hasSum_integral_measure hint
  exact ⟨hint, hhas'.unique (hq_sum b)⟩

private lemma setIntegral_weightedStratum_mul {κ : ℕ} (H : ℕ × ℕ → ℝ) {q : ℕ → ℝ} {R : ℝ}
    (hq_nn : ∀ N, 0 ≤ q N) (hq_sum : HasSum q R) :
    ∫ z in weightedStratumResponseSet κ, H z.1 * q z.2 ∂Measure.count =
      (∫ y in binomStratumResponseSet κ, H y ∂Measure.count) * R := by
  let s : Finset (ℕ × ℕ) := (finite_binomStratumResponseSet κ).toFinset
  have hs : (s : Set (ℕ × ℕ)) = binomStratumResponseSet κ :=
    (finite_binomStratumResponseSet κ).coe_toFinset
  have hslice := integral_ite_eq_of_hasSum Prod.fst (fun z : (ℕ × ℕ) × ℕ ↦ q z.2)
    (fun z ↦ hq_nn z.2) fun b ↦ by
      refine ((Prod.mk_right_injective b).hasSum_iff ?_).mp (hq_sum.congr_fun fun _ ↦ by simp)
      rintro ⟨y', N⟩ hnot
      exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨N, h ▸ rfl⟩ hnot
  have hpt := integral_ite_eq_of_hasSum (fun y : ℕ × ℕ ↦ y) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (fun b ↦ by simpa only [eq_comm] using hasSum_ite_eq b (1 : ℝ))
  have hind1 : (weightedStratumResponseSet κ).indicator (fun z ↦ H z.1 * q z.2) =
      fun z : (ℕ × ℕ) × ℕ ↦ ∑ x ∈ s, H x * (if z.1 = x then q z.2 else 0) :=
    funext fun ⟨y, N⟩ ↦ congrFun (indicator_eq_finsetSum_ite hs H (fun _ ↦ q N)) y
  have hind2 : (binomStratumResponseSet κ).indicator H =
      fun y : ℕ × ℕ ↦ ∑ x ∈ s, H x * (if y = x then (1 : ℝ) else 0) := by
    simpa only [mul_one] using indicator_eq_finsetSum_ite hs H (fun _ ↦ 1)
  rw [← integral_indicator MeasurableSet.of_discrete, hind1,
    integral_finsetSum _ fun y _ ↦ (hslice y).1.const_mul (H y),
    ← integral_indicator MeasurableSet.of_discrete, hind2]
  dsimp only
  rw [integral_finsetSum _ fun x _ ↦ (hpt x).1.const_mul (H x), Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [integral_const_mul, (hslice y).2, integral_const_mul, (hpt y).2, mul_one]

/-- Response probability of `weightedStratumPMF κ` on `weightedStratumResponseSet κ` equals
`1 - (1 - π) ^ κ` for `0 ≤ lam`. -/
theorem responseProb_weightedStratumPMF (κ : ℕ) (π p : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    responseProb Measure.count (weightedStratumPMF κ) (weightedStratumResponseSet κ) (π, p, lam) =
      1 - (1 - π) ^ κ := by
  rw [responseProb_def]
  have hq_nn : ∀ N : ℕ, 0 ≤ Real.exp (-lam) * lam ^ N / (N.factorial : ℝ) := fun N ↦ by
    have : (0 : ℝ) ≤ (N.factorial : ℝ) := Nat.cast_nonneg _; positivity
  simpa only [weightedStratumPMF_apply, mul_one, ← responseProb_def, responseProb_binomStratumPMF]
    using setIntegral_weightedStratum_mul (κ := κ) (fun y ↦ binomStratumPMF κ y (π, p)) hq_nn
      (hasSum_poissonPMF_local lam)

/-- Conditional response mean of `weightedStratumScore` under `weightedStratumPMF κ` over
`weightedStratumResponseSet κ` equals `p * lam` when `1 - (1 - π) ^ κ ≠ 0` and `0 ≤ lam`. -/
theorem condResponseMean_weightedStratumPMF {κ : ℕ} {π p lam : ℝ}
    (hne : 1 - (1 - π) ^ κ ≠ 0) (hlam : 0 ≤ lam) :
    condResponseMean Measure.count (weightedStratumPMF κ) (weightedStratumResponseSet κ)
      weightedStratumScore (π, p, lam) = p * lam := by
  rw [condResponseMean_eq_div MeasurableSet.of_discrete,
    responseProb_weightedStratumPMF κ π p hlam]
  have hq_nn : ∀ N : ℕ, 0 ≤ (N : ℝ) * (Real.exp (-lam) * lam ^ N / (N.factorial : ℝ)) := fun N ↦ by
    have : (0 : ℝ) ≤ (N.factorial : ℝ) := Nat.cast_nonneg _; positivity
  have hcongr : ∫ z in weightedStratumResponseSet κ,
      weightedStratumScore z * weightedStratumPMF κ z (π, p, lam) ∂Measure.count =
      ∫ z in weightedStratumResponseSet κ,
        (fun y ↦ stratumPropScore y * binomStratumPMF κ y (π, p)) z.1 *
          ((z.2 : ℝ) * (Real.exp (-lam) * lam ^ z.2 / (z.2.factorial : ℝ))) ∂Measure.count :=
    setIntegral_congr_fun MeasurableSet.of_discrete fun z _ ↦ by
      rw [weightedStratumScore_apply, weightedStratumPMF_apply]; ring
  have hmean := condResponseMean_binomStratumPMF (π := π) (p := p) hne
  rw [condResponseMean_eq_div MeasurableSet.of_discrete, responseProb_binomStratumPMF] at hmean
  rw [hcongr, setIntegral_weightedStratum_mul (fun y ↦ stratumPropScore y *
    binomStratumPMF κ y (π, p)) hq_nn (hasSum_mul_poissonPMF_local lam), mul_div_right_comm, hmean]

end WeightedStratum
end Papers.arxiv_2511_15373
