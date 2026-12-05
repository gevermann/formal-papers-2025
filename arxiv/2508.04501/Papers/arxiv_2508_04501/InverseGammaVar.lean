module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Calvert, Dana Randall, "Local-global
   correlations of dynamics on disordered energy landscapes", arXiv:2508.04501,
   https://arxiv.org/abs/2508.04501. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04501.Definitions
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import PaperLib.Statistics.Sufficiency.CochranSampleMean
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Inverse Gamma Law and Moments of Reciprocal Gaussian Sample Variance

Formalizes the distributional identification and moment formulas for the reciprocal empirical
variance `(sampleVariance W)⁻¹` of `n ≥ 6` i.i.d. centered Gaussian random variables
`W_i ~ N(0, σ_W^2)`.

## Main declarations

* `Papers.arxiv_2508_04501.hasLaw_inv_sampleVariance`: `(sampleVariance W)⁻¹` has inverse gamma
  law `InvGam((n - 1) / 2, n / (2 σ_W^2))`.
* `Papers.arxiv_2508_04501.memLp_two_inv_sampleVariance`: `(sampleVariance W)⁻¹` is square
  integrable (`MemLp · 2 P`) when `n ≥ 6`.
* `Papers.arxiv_2508_04501.integrable_inv_sampleVariance`: `(sampleVariance W)⁻¹` is integrable
  when `n ≥ 6`.
* `Papers.arxiv_2508_04501.integral_inv_sampleVariance`: expectation
  `E[(sampleVariance W)⁻¹] = n / ((n - 3) σ_W^2)`.
* `Papers.arxiv_2508_04501.variance_inv_sampleVariance`: variance
  `Var[(sampleVariance W)⁻¹] = 2 n^2 / ((n - 3)^2 (n - 5) σ_W^4)`.

## Source correspondence

`main.tex` (`arXiv:2508.04501v1`), Section 4.1:
* Lemma 4.1 (`\label{lem:invvar}`): `hasLaw_inv_sampleVariance`, `memLp_two_inv_sampleVariance`,
  `integral_inv_sampleVariance`, `variance_inv_sampleVariance`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2508_04501

/-! ### 1. Algebraic scaling and inverse gamma parameter bounds -/

private lemma sampleVariance_eq_sampleSumSqDev_div {V : Type*} [Fintype V] (x : V → ℝ) :
    ProbabilityTheory.sampleVariance x =
      ProbabilityTheory.sampleSumSqDev x / (Fintype.card V : ℝ) := by
  rw [ProbabilityTheory.sampleVariance_eq_centeredL2Norm_sq_div,
    ProbabilityTheory.sampleSumSqDev_eq_centeredL2Norm_sq]

private lemma inv_sampleVariance_eq_mul_inv_div_sq {V : Type*} [Fintype V]
    {σW : ℝ} (hσW : σW ≠ 0) (x : V → ℝ) :
    (ProbabilityTheory.sampleVariance x)⁻¹ =
      ((Fintype.card V : ℝ) / σW ^ 2) *
        (ProbabilityTheory.sampleSumSqDev x / σW ^ 2)⁻¹ := by
  rw [sampleVariance_eq_sampleSumSqDev_div]
  have hmul : ProbabilityTheory.sampleSumSqDev x / (Fintype.card V : ℝ) =
      (σW ^ 2 / (Fintype.card V : ℝ)) * (ProbabilityTheory.sampleSumSqDev x / σW ^ 2) := by
    field_simp [hσW]
  rw [hmul, mul_inv, inv_div]

private lemma invGamma_shape_gt_two {n : ℕ} (hn : 6 ≤ n) :
    (2 : ℝ) < ((n : ℝ) - 1) / 2 := by
  have hn' : (6 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  linarith

private lemma invGamma_rate_pos {n : ℕ} (hn : 6 ≤ n) {σW : ℝ} (hσW : 0 < σW) :
    0 < (n : ℝ) / (2 * σW ^ 2) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by
    have : (6 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  positivity

private lemma invGamma_mean_formula {n : ℕ} (hn : 6 ≤ n) {σW : ℝ} (hσW : 0 < σW) :
    ((n : ℝ) / (2 * σW ^ 2)) / ((((n : ℝ) - 1) / 2) - 1) =
      (n : ℝ) / (((n : ℝ) - 3) * σW ^ 2) := by
  have hn' : (6 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hsub3 : 0 < (n : ℝ) - 3 := by linarith
  have hhalf : 0 < (((n : ℝ) - 1) / 2) - 1 := by linarith
  have hden1 : (2 * σW ^ 2) * ((((n : ℝ) - 1) / 2) - 1) ≠ 0 := by positivity
  have hden2 : ((n : ℝ) - 3) * σW ^ 2 ≠ 0 := by positivity
  rw [div_div, div_eq_div_iff hden1 hden2]
  ring

private lemma invGamma_variance_formula {n : ℕ} (hn : 6 ≤ n) {σW : ℝ} (hσW : 0 < σW) :
    ((n : ℝ) / (2 * σW ^ 2)) ^ 2 /
        (((((n : ℝ) - 1) / 2) - 1) ^ 2 * ((((n : ℝ) - 1) / 2) - 2)) =
      2 * (n : ℝ) ^ 2 / (((n : ℝ) - 3) ^ 2 * ((n : ℝ) - 5) * σW ^ 4) := by
  have hn' : (6 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hsub3 : 0 < (n : ℝ) - 3 := by linarith
  have hsub5 : 0 < (n : ℝ) - 5 := by linarith
  have hhalf1 : 0 < (((n : ℝ) - 1) / 2) - 1 := by linarith
  have hhalf2 : 0 < (((n : ℝ) - 1) / 2) - 2 := by linarith
  have hden1 : (2 * σW ^ 2) ^ 2 *
      (((((n : ℝ) - 1) / 2) - 1) ^ 2 * ((((n : ℝ) - 1) / 2) - 2)) ≠ 0 := by positivity
  have hden2 : ((n : ℝ) - 3) ^ 2 * ((n : ℝ) - 5) * σW ^ 4 ≠ 0 := by positivity
  rw [div_pow, div_div, div_eq_div_iff hden1 hden2]
  ring

private lemma memLp_two_id_inverseGammaMeasure {a r : ℝ} (ha : 2 < a) (hr : 0 < r) :
    MeasureTheory.MemLp id 2 (TauCeti.Probability.inverseGammaMeasure a r) := by
  have ha0 : 0 < a := by linarith
  have hprob : IsProbabilityMeasure (TauCeti.Probability.inverseGammaMeasure a r) :=
    TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure ha0 hr
  rw [MeasureTheory.memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  exact (TauCeti.Probability.integrable_pow_inverseGammaMeasure_iff ha0 hr 2).mpr
    (by norm_num; exact ha)

/-! ### 2. Inverse gamma law and moments of reciprocal sample variance -/

section InverseSampleVariance

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω}
  (hcard : 6 ≤ Fintype.card V) {σW : ℝ} (hσW : 0 < σW) {W : Ω → V → ℝ}
  (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ W ω i) P)
  (hlaw : ∀ i : V, ProbabilityTheory.HasLaw (fun ω ↦ W ω i)
    (ProbabilityTheory.gaussianReal 0 ⟨σW ^ 2, sq_nonneg σW⟩) P)

include hcard hσW hindep hlaw in
/-- For `n = |V| ≥ 6` i.i.d. `N(0, σ_W^2)` random variables `W`, the reciprocal empirical variance
`(sampleVariance W)⁻¹` follows the inverse gamma distribution
`InvGam((n - 1) / 2, n / (2 σ_W^2))`. -/
theorem hasLaw_inv_sampleVariance :
    ProbabilityTheory.HasLaw (fun ω ↦ (ProbabilityTheory.sampleVariance (W ω))⁻¹)
      (TauCeti.Probability.inverseGammaMeasure
        (((Fintype.card V : ℝ) - 1) / 2) ((Fintype.card V : ℝ) / (2 * σW ^ 2))) P := by
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcard_ge : (6 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hdeg_pos : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  have ha_pos : 0 < ((Fintype.card V : ℝ) - 1) / 2 := by linarith
  have hr_half_pos : 0 < (1 / 2 : ℝ) := by norm_num
  have hb_pos : 0 < (Fintype.card V : ℝ) / σW ^ 2 := by positivity
  have hchi : ProbabilityTheory.HasLaw
      (fun ω ↦ ProbabilityTheory.sampleSumSqDev (W ω) / σW ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((Fintype.card V : ℝ) - 1)) P :=
    ProbabilityTheory.hasLaw_sampleSumSqDev_div_sq_of_iIndepFun hσW hindep hlaw
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hdeg_pos] at hchi
  have hinv : ProbabilityTheory.HasLaw
      (fun ω ↦ (ProbabilityTheory.sampleSumSqDev (W ω) / σW ^ 2)⁻¹)
      (TauCeti.Probability.inverseGammaMeasure (((Fintype.card V : ℝ) - 1) / 2) (1 / 2)) P := by
    rw [TauCeti.Probability.inverseGammaMeasure_of_pos ha_pos hr_half_pos]
    exact (ProbabilityTheory.hasLaw_map measurable_inv.aemeasurable).fun_comp hchi
  have hscale : ProbabilityTheory.HasLaw
      (fun ω ↦ ((Fintype.card V : ℝ) / σW ^ 2) *
        (ProbabilityTheory.sampleSumSqDev (W ω) / σW ^ 2)⁻¹)
      (TauCeti.Probability.inverseGammaMeasure
        (((Fintype.card V : ℝ) - 1) / 2) (((Fintype.card V : ℝ) / σW ^ 2) * (1 / 2))) P := by
    rw [← TauCeti.Probability.inverseGammaMeasure_map_const_mul hb_pos]
    exact (ProbabilityTheory.hasLaw_map (measurable_const_mul _).aemeasurable).fun_comp hinv
  have hrate : ((Fintype.card V : ℝ) / σW ^ 2) * (1 / 2) =
      (Fintype.card V : ℝ) / (2 * σW ^ 2) := by ring
  rw [hrate] at hscale
  simpa only [inv_sampleVariance_eq_mul_inv_div_sq hσW.ne'] using hscale

include hcard hσW hindep hlaw in
/-- For `n = |V| ≥ 6` i.i.d. `N(0, σ_W^2)` random variables `W`, the reciprocal empirical variance
`(sampleVariance W)⁻¹` lies in `L^2(P)`. -/
theorem memLp_two_inv_sampleVariance :
    MeasureTheory.MemLp (fun ω ↦ (ProbabilityTheory.sampleVariance (W ω))⁻¹) 2 P :=
  (hasLaw_inv_sampleVariance hcard hσW hindep hlaw).memLp
    (memLp_two_id_inverseGammaMeasure (invGamma_shape_gt_two hcard)
      (invGamma_rate_pos hcard hσW))

include hcard hσW hindep hlaw in
/-- For `n = |V| ≥ 6` i.i.d. `N(0, σ_W^2)` random variables `W`, the reciprocal empirical variance
`(sampleVariance W)⁻¹` is integrable with respect to `P`. -/
theorem integrable_inv_sampleVariance [IsProbabilityMeasure P] :
    MeasureTheory.Integrable (fun ω ↦ (ProbabilityTheory.sampleVariance (W ω))⁻¹) P :=
  (memLp_two_inv_sampleVariance hcard hσW hindep hlaw).integrable one_le_two

include hcard hσW hindep hlaw in
/-- For `n = |V| ≥ 6` i.i.d. `N(0, σ_W^2)` random variables `W`, the expectation of the reciprocal
empirical variance equals `n / ((n - 3) σ_W^2)`. -/
theorem integral_inv_sampleVariance :
    ∫ ω, (ProbabilityTheory.sampleVariance (W ω))⁻¹ ∂P =
      (Fintype.card V : ℝ) / (((Fintype.card V : ℝ) - 3) * σW ^ 2) := by
  have ha_gt_one : (1 : ℝ) < ((Fintype.card V : ℝ) - 1) / 2 := by
    linarith [invGamma_shape_gt_two hcard]
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.inverseGammaMeasure
        (((Fintype.card V : ℝ) - 1) / 2) ((Fintype.card V : ℝ) / (2 * σW ^ 2))) :=
    TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure
      (by linarith) (invGamma_rate_pos hcard hσW)
  rw [(hasLaw_inv_sampleVariance hcard hσW hindep hlaw).integral_eq,
    TauCeti.Probability.integral_id_inverseGammaMeasure (invGamma_rate_pos hcard hσW) ha_gt_one,
    invGamma_mean_formula hcard hσW]

include hcard hσW hindep hlaw in
/-- For `n = |V| ≥ 6` i.i.d. `N(0, σ_W^2)` random variables `W`, the variance of the reciprocal
empirical variance equals `2 n^2 / ((n - 3)^2 (n - 5) σ_W^4)`. -/
theorem variance_inv_sampleVariance :
    ProbabilityTheory.variance (fun ω ↦ (ProbabilityTheory.sampleVariance (W ω))⁻¹) P =
      2 * (Fintype.card V : ℝ) ^ 2 /
        (((Fintype.card V : ℝ) - 3) ^ 2 * ((Fintype.card V : ℝ) - 5) * σW ^ 4) := by
  rw [(hasLaw_inv_sampleVariance hcard hσW hindep hlaw).variance_eq,
    TauCeti.Probability.variance_id_inverseGammaMeasure
      (invGamma_rate_pos hcard hσW) (invGamma_shape_gt_two hcard),
    invGamma_variance_formula hcard hσW]

end InverseSampleVariance

end Papers.arxiv_2508_04501
