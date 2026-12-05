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
public import Papers.arxiv_2511_15373.SurveyChannels
public import TauCeti.Probability.StrongLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bernoulli Mixture Non-Identifiability, GMLE Ambiguity, and Stratified MNAR Non-Identifiability

This module formalizes the Bernoulli and stratified Binomial-Binomial non-identifiability and
Generalized Maximum Likelihood Estimator (GMLE) phenomena from Eitan Greenshtein,
*"Consistent Empirical Bayes Estimation of the Mean of a Mixing Distribution with Applications to
Treatment of Nonresponse"* (`arXiv:2511.15373v1`):

1. Non-identifiability of the Bernoulli observation model (`not_isMixtureIdentifiable_bernoulli`),
   characterization of Bernoulli marginal equality via equality of mixing means
   (`mixingDensity_bernoulli_eq_iff_integral_eq`), characterization of Bernoulli GMLEs via the
   sample mean (`isGMLE_bernoulli_iff`), concrete Bernoulli GMLE non-uniqueness on a balanced
   binary sample (`bernoulliHatG1` and `bernoulliHatG2`), discrepancy of the quadratic functional
   `θ ↦ θ²` and failure of `IsConditionalMeanRegular` for `θ ↦ θ²`, agreement of the linear
   functional `θ ↦ θ` alongside conditional-mean regularity on compact interior subintervals
   `[δ, 1 - δ]`, and ambiguity of plug-in Empirical Bayes posterior expectations (`0.5` versus
   `0.625`).
2. The `Uniform([0, 1])` Bernoulli mixture phenomenon: exact moments of `uniformUnitInterval`
   (`integral_coe_uniformUnitInterval` and `integral_sq_uniformUnitInterval`), construction of a
   mean-matching family `uniformMeanMatch` converging weakly to `uniformUnitInterval` at `1 / 2`,
   almost-sure existence on the canonical i.i.d. Bernoulli mixture space of two GMLE sequences
   sharing every finite-sample likelihood optimum while converging weakly to distinct limits
   (`uniformUnitInterval` versus `bernoulliHatG1`), and almost-sure asymptotic failure
   (`1 / 12 ≠ 0`) of plug-in estimation for `θ ↦ θ²`
   (`ae_tendsto_integral_sq_sub_uniformBernoulliGMLE`,
   `ae_not_tendsto_zero_integral_sq_sub_uniformBernoulliGMLE`).
3. Non-identifiability (`¬ IsMixtureIdentifiable`) of both the censored and truncated stratified
   Binomial-Binomial observation channels over `BinomStratumParam δ` for every stratum sample cap
   `κ` and margin `δ < 1 / 2`, via polynomial moment matching on `κ + 2` distinct support points.

## Main declarations

* Concrete Bernoulli GMLEs, identifiability, moments, and posterior ambiguity:
  `Papers.arxiv_2511_15373.not_isMixtureIdentifiable_bernoulli`,
  `Papers.arxiv_2511_15373.mixingDensity_bernoulli_eq_iff_integral_eq`,
  `Papers.arxiv_2511_15373.isGMLE_bernoulli_iff`,
  `Papers.arxiv_2511_15373.bernoulliHatG1`, `Papers.arxiv_2511_15373.bernoulliHatG2`,
  `Papers.arxiv_2511_15373.bernoulliHatG1_ne_bernoulliHatG2`,
  `Papers.arxiv_2511_15373.balancedBinarySample`,
  `Papers.arxiv_2511_15373.isGMLE_balancedBinarySample_bernoulliHatG1`,
  `Papers.arxiv_2511_15373.isGMLE_balancedBinarySample_bernoulliHatG2`,
  `Papers.arxiv_2511_15373.integral_sq_bernoulliHatG1`,
  `Papers.arxiv_2511_15373.integral_sq_bernoulliHatG2`,
  `Papers.arxiv_2511_15373.integral_sq_bernoulliHatG2_ne_312_div_1000`,
  `Papers.arxiv_2511_15373.integral_sq_bernoulliHatG1_ne_bernoulliHatG2`,
  `Papers.arxiv_2511_15373.not_exists_condResponseMean_bernoulli_sq`,
  `Papers.arxiv_2511_15373.not_isConditionalMeanRegular_bernoulli_sq`,
  `Papers.arxiv_2511_15373.integral_coe_bernoulliHatG1`,
  `Papers.arxiv_2511_15373.integral_coe_bernoulliHatG2`,
  `Papers.arxiv_2511_15373.isConditionalMeanRegular_bernoulli_subinterval`,
  `Papers.arxiv_2511_15373.not_isConditionalMeanRegular_bernoulli_subinterval_sq`,
  `Papers.arxiv_2511_15373.mixturePosteriorMean_bernoulliHatG1_true`,
  `Papers.arxiv_2511_15373.mixturePosteriorMean_bernoulliHatG2_true`,
  `Papers.arxiv_2511_15373.mixturePosteriorMean_bernoulliHatG1_ne_bernoulliHatG2_true`.
* `Uniform([0, 1])` Bernoulli mixture and dual GMLE limit sequences:
  `Papers.arxiv_2511_15373.uniformUnitInterval`,
  `Papers.arxiv_2511_15373.integral_coe_uniformUnitInterval`,
  `Papers.arxiv_2511_15373.integral_sq_uniformUnitInterval`,
  `Papers.arxiv_2511_15373.uniformUnitInterval_ne_bernoulliHatG1`,
  `Papers.arxiv_2511_15373.uniformMeanMatch`,
  `Papers.arxiv_2511_15373.integral_coe_uniformMeanMatch`,
  `Papers.arxiv_2511_15373.tendsto_uniformMeanMatch_half`,
  `Papers.arxiv_2511_15373.uniformBernoulliMarginal`,
  `Papers.arxiv_2511_15373.uniformBernoulliIIDMeasure`,
  `Papers.arxiv_2511_15373.binarySampleMean`,
  `Papers.arxiv_2511_15373.ae_tendsto_coe_binarySampleMean`,
  `Papers.arxiv_2511_15373.ae_tendsto_binarySampleMean`,
  `Papers.arxiv_2511_15373.uniformBernoulliGMLE0`,
  `Papers.arxiv_2511_15373.uniformBernoulliGMLE1`,
  `Papers.arxiv_2511_15373.isGMLE_uniformBernoulliGMLE0`,
  `Papers.arxiv_2511_15373.isGMLE_uniformBernoulliGMLE1`,
  `Papers.arxiv_2511_15373.ae_tendsto_uniformBernoulliGMLE_pair`,
  `Papers.arxiv_2511_15373.ae_tendsto_integral_sq_sub_uniformBernoulliGMLE`,
  `Papers.arxiv_2511_15373.ae_not_tendsto_zero_integral_sq_sub_uniformBernoulliGMLE`.
* Stratified Binomial-Binomial MNAR non-identifiability:
  `Papers.arxiv_2511_15373.not_isMixtureIdentifiable_censored_binomStratum`,
  `Papers.arxiv_2511_15373.not_isMixtureIdentifiable_truncated_binomStratum`.

## Source correspondence

* Section 1 (`sts.tex` lines 119–148), Section 1 (`sts.tex` lines 212–218),
  Section 1.1 (`sts.tex` lines 250–266), and Section 2.4 (`sts.tex` lines 871–874):
  Bernoulli non-identifiability and mean-equivalence (`not_isMixtureIdentifiable_bernoulli`,
  `mixingDensity_bernoulli_eq_iff_integral_eq`), two-GMLE Bernoulli witness (`bernoulliHatG1`,
  `bernoulliHatG2`, `balancedBinarySample`, `isGMLE_balancedBinarySample_bernoulliHatG1`,
  `isGMLE_balancedBinarySample_bernoulliHatG2`), quadratic versus linear functional behavior
  (`integral_sq_bernoulliHatG1`, `integral_sq_bernoulliHatG2`,
  `not_exists_condResponseMean_bernoulli_sq`, `not_isConditionalMeanRegular_bernoulli_sq`,
  `integral_coe_bernoulliHatG1`, `integral_coe_bernoulliHatG2`,
  `isConditionalMeanRegular_bernoulli_subinterval`,
  `not_isConditionalMeanRegular_bernoulli_subinterval_sq`), posterior
  expectation ambiguity (`mixturePosteriorMean_bernoulliHatG1_true`,
  `mixturePosteriorMean_bernoulliHatG2_true`,
  `mixturePosteriorMean_bernoulliHatG1_ne_bernoulliHatG2_true`), and asymptotic failure of
  plug-in estimation for `θ ↦ θ²` (`ae_tendsto_integral_sq_sub_uniformBernoulliGMLE`,
  `ae_not_tendsto_zero_integral_sq_sub_uniformBernoulliGMLE`).
* Section 3 (`sts.tex` lines 995–1008): Bernoulli GMLE characterization (`isGMLE_bernoulli_iff`),
  `U[0, 1]` Bernoulli mixture (`uniformUnitInterval`, `integral_coe_uniformUnitInterval`,
  `integral_sq_uniformUnitInterval`), and existence of two GMLE sequences
  (`uniformBernoulliGMLE0`, `uniformBernoulliGMLE1`) converging weakly almost surely to
  `uniformUnitInterval` and `bernoulliHatG1` respectively (`isGMLE_uniformBernoulliGMLE0`,
  `isGMLE_uniformBernoulliGMLE1`, `ae_tendsto_uniformBernoulliGMLE_pair`).
* Section 4 (`sts.tex` lines 1135–1145): finite-support non-identifiability of the stratified
  Binomial-Binomial censored and truncated observation models
  (`not_isMixtureIdentifiable_censored_binomStratum`,
  `not_isMixtureIdentifiable_truncated_binomStratum`).

## Formalization notes

* In Example 1 (`sts.tex` line 133), the expectation of `η(θ) = θ²` under
  `Ĝ₂ = 0.5 δ_{0.75} + 0.5 δ_{0.25}` is displayed to three decimal places as `0.312`; its exact
  rational value is `0.5 × 0.75² + 0.5 × 0.25² = 5 / 16 = 0.3125`
  (`integral_sq_bernoulliHatG2`, `integral_sq_bernoulliHatG2_ne_312_div_1000`), leaving the strict
  inequality `E_{Ĝ₁}[θ²] ≠ E_{Ĝ₂}[θ²]` (`1 / 4 ≠ 5 / 16`) unchanged.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_15373

/-! ### Two-GMLE Bernoulli witness, quadratic vs. linear functionals, and posterior ambiguity -/

section BernoulliExample

private noncomputable def halfUnit : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def threeQuartersUnit : unitInterval :=
  ⟨3 / 4, by norm_num, by norm_num⟩

private noncomputable def oneQuarterUnit : unitInterval :=
  ⟨1 / 4, by norm_num, by norm_num⟩

/-- Point-mass GMLE `δ_{1/2}` on `unitInterval` assigning probability `1` to `θ = 1 / 2`. -/
noncomputable def bernoulliHatG1 : ProbabilityMeasure unitInterval :=
  diracProba halfUnit

/-- Unfolding lemma for `bernoulliHatG1`. -/
lemma bernoulliHatG1_def :
    bernoulliHatG1 = diracProba ⟨1 / 2, by norm_num, by norm_num⟩ := by rfl

/-- Symmetric two-point GMLE `1/2 • δ_{3/4} + 1/2 • δ_{1/4}` on `unitInterval`. -/
noncomputable def bernoulliHatG2 : ProbabilityMeasure unitInterval :=
  (diracProba threeQuartersUnit).convexComb ENNReal.inv_two_add_inv_two
    (diracProba oneQuarterUnit)

/-- Unfolding lemma for `bernoulliHatG2`. -/
lemma bernoulliHatG2_def :
    bernoulliHatG2 =
      (diracProba ⟨3 / 4, by norm_num, by norm_num⟩).convexComb ENNReal.inv_two_add_inv_two
        (diracProba ⟨1 / 4, by norm_num, by norm_num⟩) := by rfl

private lemma integral_continuous_bernoulliHatG1 {g : unitInterval → ℝ} :
    ∫ θ : unitInterval, g θ ∂(bernoulliHatG1 : Measure unitInterval) = g halfUnit := by
  change ∫ θ : unitInterval, g θ ∂Measure.dirac halfUnit = g halfUnit
  exact integral_dirac g halfUnit

private lemma integral_convexComb_continuous {P Q : ProbabilityMeasure unitInterval}
    {a b : ℝ≥0∞} (hab : a + b = 1) {g : unitInterval → ℝ} (hg : Continuous g) :
    ∫ θ : unitInterval, g θ ∂(P.convexComb hab Q : Measure unitInterval) =
      a.toReal * (∫ θ : unitInterval, g θ ∂(P : Measure unitInterval)) +
        b.toReal * (∫ θ : unitInterval, g θ ∂(Q : Measure unitInterval)) := by
  have ha : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have hint : ∀ R : ProbabilityMeasure unitInterval, Integrable g (R : Measure unitInterval) :=
    fun _ ↦ hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  rw [ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure ((hint P).smul_measure ha) ((hint Q).smul_measure hb),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]

private lemma integral_continuous_bernoulliHatG2 {g : unitInterval → ℝ} (hg : Continuous g) :
    ∫ θ : unitInterval, g θ ∂(bernoulliHatG2 : Measure unitInterval) =
      (1 / 2 : ℝ) * g threeQuartersUnit + (1 / 2 : ℝ) * g oneQuarterUnit := by
  rw [bernoulliHatG2_def, integral_convexComb_continuous _ hg]
  change ((2 : ℝ≥0∞)⁻¹).toReal * (∫ θ, g θ ∂Measure.dirac threeQuartersUnit) +
      ((2 : ℝ≥0∞)⁻¹).toReal * (∫ θ, g θ ∂Measure.dirac oneQuarterUnit) = _
  rw [integral_dirac, integral_dirac]
  norm_num [threeQuartersUnit, oneQuarterUnit]

/-- Under `bernoulliHatG1 = δ_{1/2}`, the expectation of `θ ↦ (θ : ℝ) ^ 2` equals `1 / 4`. -/
theorem integral_sq_bernoulliHatG1 :
    ∫ θ : unitInterval, (θ : ℝ) ^ 2 ∂(bernoulliHatG1 : Measure unitInterval) = 1 / 4 := by
  rw [integral_continuous_bernoulliHatG1]
  norm_num [halfUnit]

/-- Under `bernoulliHatG2 = 1/2 • δ_{3/4} + 1/2 • δ_{1/4}`, the expectation of `θ ↦ (θ : ℝ) ^ 2`
equals `5 / 16` (`0.3125`). -/
theorem integral_sq_bernoulliHatG2 :
    ∫ θ : unitInterval, (θ : ℝ) ^ 2 ∂(bernoulliHatG2 : Measure unitInterval) = 5 / 16 := by
  rw [integral_continuous_bernoulliHatG2 (g := fun θ : unitInterval ↦ (θ : ℝ) ^ 2) (by fun_prop)]
  norm_num [threeQuartersUnit, oneQuarterUnit]

/-- Discrepancy witness confirming that the exact second moment `5 / 16 = 0.3125` under
`bernoulliHatG2` differs from the three-decimal rounding `312 / 1000`. -/
theorem integral_sq_bernoulliHatG2_ne_312_div_1000 :
    ∫ θ : unitInterval, (θ : ℝ) ^ 2 ∂(bernoulliHatG2 : Measure unitInterval) ≠ 312 / 1000 := by
  rw [integral_sq_bernoulliHatG2]
  norm_num

/-- `bernoulliHatG1` and `bernoulliHatG2` assign distinct expectations (`1 / 4 ≠ 5 / 16`) to the
quadratic functional `θ ↦ (θ : ℝ) ^ 2`. -/
theorem integral_sq_bernoulliHatG1_ne_bernoulliHatG2 :
    ∫ θ : unitInterval, (θ : ℝ) ^ 2 ∂(bernoulliHatG1 : Measure unitInterval) ≠
      ∫ θ : unitInterval, (θ : ℝ) ^ 2 ∂(bernoulliHatG2 : Measure unitInterval) := by
  rw [integral_sq_bernoulliHatG1, integral_sq_bernoulliHatG2]
  norm_num

/-- `bernoulliHatG1` and `bernoulliHatG2` are distinct mixing probability measures on
`unitInterval`. -/
theorem bernoulliHatG1_ne_bernoulliHatG2 : bernoulliHatG1 ≠ bernoulliHatG2 :=
  fun h ↦ integral_sq_bernoulliHatG1_ne_bernoulliHatG2 (by rw [h])

/-- The Bernoulli observation family `bernoulliMixtureKernel` over `unitInterval` is not
mixture-identifiable. -/
theorem not_isMixtureIdentifiable_bernoulli :
    ¬ IsMixtureIdentifiable bernoulliMixtureKernel :=
  not_isMixtureIdentifiable_bernoulliMixtureKernel

/-- Two mixing probability distributions `G₁, G₂` on `unitInterval` induce identical Bernoulli
marginal densities under `bernoulliMixtureKernel` if and only if they have the same mean. -/
theorem mixingDensity_bernoulli_eq_iff_integral_eq (G₁ G₂ : ProbabilityMeasure unitInterval) :
    mixingDensity bernoulliMixtureKernel G₁ = mixingDensity bernoulliMixtureKernel G₂ ↔
      ∫ θ : unitInterval, (θ : ℝ) ∂(G₁ : Measure unitInterval) =
        ∫ θ : unitInterval, (θ : ℝ) ∂(G₂ : Measure unitInterval) := by
  constructor
  · intro h
    have htrue := congrFun h true
    rwa [mixingDensity_bernoulliMixtureKernel_true,
      mixingDensity_bernoulliMixtureKernel_true] at htrue
  · intro hmean
    ext b
    cases b
    · rw [mixingDensity_bernoulliMixtureKernel_false,
        mixingDensity_bernoulliMixtureKernel_false, hmean]
    · rw [mixingDensity_bernoulliMixtureKernel_true,
        mixingDensity_bernoulliMixtureKernel_true, hmean]

/-- A probability measure `G` on `unitInterval` is a Kiefer-Wolfowitz GMLE for
`bernoulliMixtureKernel` on a nonempty finite binary sample `y : ι → Bool` if and only if its
mean equals the empirical proportion of `true` outcomes. -/
theorem isGMLE_bernoulli_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (y : ι → Bool) (G : ProbabilityMeasure unitInterval) :
    IsGMLE bernoulliMixtureKernel y G ↔
      ∫ θ : unitInterval, (θ : ℝ) ∂(G : Measure unitInterval) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, if y i then (1 : ℝ) else 0 :=
  isGMLE_bernoulliMixtureKernel_iff y G

/-- Under `bernoulliHatG1`, the mean `∫ θ, (θ : ℝ) dG₁` equals `1 / 2`. -/
theorem integral_coe_bernoulliHatG1 :
    ∫ θ : unitInterval, (θ : ℝ) ∂(bernoulliHatG1 : Measure unitInterval) = 1 / 2 := by
  rw [integral_continuous_bernoulliHatG1]
  norm_num [halfUnit]

/-- Under `bernoulliHatG2`, the mean `∫ θ, (θ : ℝ) dG₂` equals `1 / 2`. -/
theorem integral_coe_bernoulliHatG2 :
    ∫ θ : unitInterval, (θ : ℝ) ∂(bernoulliHatG2 : Measure unitInterval) = 1 / 2 := by
  rw [integral_continuous_bernoulliHatG2 continuous_subtype_val]
  norm_num [threeQuartersUnit, oneQuarterUnit]

/-- Balanced binary order-statistics sample of length `2 * m`, equal to `false` (`0`) on the first
`m` indices and `true` (`1`) on the remaining `m` indices. -/
def balancedBinarySample (m : ℕ) : Fin (2 * m) → Bool :=
  fun i ↦ decide (m ≤ i.1)

/-- Unfolding lemma for `balancedBinarySample`. -/
lemma balancedBinarySample_def (m : ℕ) :
    balancedBinarySample m = fun i : Fin (2 * m) ↦ decide (m ≤ i.1) := by rfl

@[simp, grind =]
lemma balancedBinarySample_apply (m : ℕ) (i : Fin (2 * m)) :
    balancedBinarySample m i = decide (m ≤ i.1) := by rfl

private lemma sampleProportion_balancedBinarySample {m : ℕ} (hm : 1 ≤ m) :
    (Fintype.card (Fin (2 * m)) : ℝ)⁻¹ *
      (∑ i : Fin (2 * m), if balancedBinarySample m i then (1 : ℝ) else 0) = 1 / 2 := by
  rw [Fintype.card_fin]
  have hsum : (∑ i : Fin (2 * m), if balancedBinarySample m i then (1 : ℝ) else 0) = (m : ℝ) := by
    simp only [balancedBinarySample_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if decide (m ≤ k) then (1 : ℝ) else 0) (2 * m),
      show 2 * m = m + m by omega, Finset.sum_range_add]
    have h1 : ∑ k ∈ Finset.range m, (if decide (m ≤ k) then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hlt : ¬ m ≤ k := not_le.mpr (Finset.mem_range.mp hk)
        simp [hlt]
    have h2 : ∑ k ∈ Finset.range m, (if decide (m ≤ m + k) then (1 : ℝ) else 0) = (m : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ by simp]
      simp
    rw [h1, h2, zero_add]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [hsum, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hm_ne]

/-- For every `1 ≤ m`, `bernoulliHatG1` is a Kiefer-Wolfowitz GMLE for `bernoulliMixtureKernel` on
`balancedBinarySample m`. -/
theorem isGMLE_balancedBinarySample_bernoulliHatG1 {m : ℕ} (hm : 1 ≤ m) :
    IsGMLE bernoulliMixtureKernel (balancedBinarySample m) bernoulliHatG1 := by
  have : Nonempty (Fin (2 * m)) := Fin.pos_iff_nonempty.mp (by omega)
  rw [isGMLE_bernoulliMixtureKernel_iff, integral_coe_bernoulliHatG1,
    sampleProportion_balancedBinarySample hm]

/-- For every `1 ≤ m`, `bernoulliHatG2` is a Kiefer-Wolfowitz GMLE for `bernoulliMixtureKernel` on
`balancedBinarySample m`. -/
theorem isGMLE_balancedBinarySample_bernoulliHatG2 {m : ℕ} (hm : 1 ≤ m) :
    IsGMLE bernoulliMixtureKernel (balancedBinarySample m) bernoulliHatG2 := by
  have : Nonempty (Fin (2 * m)) := Fin.pos_iff_nonempty.mp (by omega)
  rw [isGMLE_bernoulliMixtureKernel_iff, integral_coe_bernoulliHatG2,
    sampleProportion_balancedBinarySample hm]

/-- **Section 2.4 Remark (`sts.tex:872–873`)**: in Example 1 (`bernoulliMixtureKernel` on
`unitInterval = [0, 1]`), Part i) of Assumption 1 fails directly for `η(θ) = θ ^ 2`, because
every score `h : Bool → ℝ` induces an affine conditional mean
`θ ↦ h true * θ + h false * (1 - θ)`. -/
theorem not_exists_condResponseMean_bernoulli_sq :
    ¬ ∃ h : Bool → ℝ, ∀ θ : unitInterval,
      (θ : ℝ) ^ 2 = condResponseMean Measure.count bernoulliMixtureKernel Set.univ h θ := by
  rintro ⟨h, hη⟩
  have hmean : ∀ θ : unitInterval,
      condResponseMean Measure.count bernoulliMixtureKernel Set.univ h θ =
        h true * (θ : ℝ) + h false * (1 - (θ : ℝ)) := fun θ ↦ by
    have hresp : responseProb Measure.count bernoulliMixtureKernel Set.univ θ = 1 := by
      rw [responseProb_def, Measure.restrict_univ, integral_count, Fintype.sum_bool,
        bernoulliMixtureKernel_true, bernoulliMixtureKernel_false]
      ring
    rw [condResponseMean_eq_div MeasurableSet.univ, hresp, div_one, Measure.restrict_univ,
      integral_count, Fintype.sum_bool, bernoulliMixtureKernel_true, bernoulliMixtureKernel_false]
  have h0 := (hη 0).trans (hmean 0)
  have h1 := (hη 1).trans (hmean 1)
  have hhalf := (hη halfUnit).trans (hmean halfUnit)
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, halfUnit] at h0 h1 hhalf
  linarith

/-- The quadratic functional `θ ↦ (θ : ℝ) ^ 2` fails `IsConditionalMeanRegular` with respect to
`bernoulliMixtureKernel` on `Set.univ : Set Bool` under `Measure.count`, because every score
`h : Bool → ℝ` induces an affine conditional mean `θ ↦ h true * θ + h false * (1 - θ)`. -/
theorem not_isConditionalMeanRegular_bernoulli_sq :
    ¬ IsConditionalMeanRegular Measure.count bernoulliMixtureKernel Set.univ
      (fun θ : unitInterval ↦ (θ : ℝ) ^ 2) := fun hCond ↦ by
  obtain ⟨h, -, -, hη⟩ := hCond.exists_condMean
  exact not_exists_condResponseMean_bernoulli_sq ⟨h, hη⟩

/-- On any compact interior subinterval `↥(Set.Icc δ (1 - δ))` with `0 < δ`, the linear
functional `θ ↦ θ.1` satisfies `IsConditionalMeanRegular` under `Measure.count` on
`Set.univ : Set Bool`. -/
theorem isConditionalMeanRegular_bernoulli_subinterval {δ : ℝ} (hδ₀ : 0 < δ) :
    IsConditionalMeanRegular Measure.count
      (fun (y : Bool) (θ : ↥(Set.Icc δ (1 - δ))) ↦ if y then θ.1 else 1 - θ.1)
      Set.univ (fun θ ↦ θ.1) := by
  have : CompactSpace ↥(Set.Icc δ (1 - δ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : DiscreteUniformity Bool := ⟨rfl⟩
  have hcont : Continuous
      (fun (y : Bool) (θ : ↥(Set.Icc δ (1 - δ))) ↦ if y then θ.1 else 1 - θ.1).uncurry := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y₀, θ₀⟩
    have hnhds : ({y₀} : Set Bool) ×ˢ (Set.univ : Set ↥(Set.Icc δ (1 - δ))) ∈ 𝓝 (y₀, θ₀) := by
      rw [nhds_prod_eq, nhds_discrete]
      exact Filter.prod_mem_prod (Filter.mem_pure.mpr rfl) Filter.univ_mem
    have hy₀ : Continuous fun θ : ↥(Set.Icc δ (1 - δ)) ↦ if y₀ then θ.1 else 1 - θ.1 := by
      cases y₀ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    refine ((hy₀.comp continuous_snd).continuousAt).congr (Filter.mem_of_superset hnhds ?_)
    rintro ⟨y, _⟩ ⟨hy, -⟩
    rcases Set.mem_singleton_iff.mp hy with rfl
    rfl
  refine IsConditionalMeanRegular.of_isCompact
    isCompact_univ MeasurableSet.univ (Measure.count_apply_lt_top.mpr Set.univ.toFinite)
    hcont.continuousOn ⟨δ, hδ₀, ?_⟩
    (h := fun b : Bool ↦ if b then (1 : ℝ) else 0) continuous_of_discreteTopology ?_ ?_
  · intro y _ θ
    obtain ⟨hlo, hhi⟩ := θ.2
    cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, ?_⟩
    rintro _ ⟨b, rfl⟩
    cases b <;> simp
  · intro θ
    have hresp : responseProb Measure.count
        (fun (y : Bool) (θ' : ↥(Set.Icc δ (1 - δ))) ↦ if y then θ'.1 else 1 - θ'.1)
        Set.univ θ = 1 := by
      rw [responseProb_def, Measure.restrict_univ, integral_count, Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    rw [condResponseMean_eq_div MeasurableSet.univ, hresp, div_one, Measure.restrict_univ,
      integral_count, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring

/-- On any non-degenerate subinterval `↥(Set.Icc δ (1 - δ))` with `δ < 1 / 2` (in particular on
every interior subinterval `0 < δ < 1 / 2`, where Parts ii)–iv) of Assumption 1 all hold and
`θ ↦ θ.1` satisfies `IsConditionalMeanRegular`), `θ ↦ θ.1 ^ 2` still fails Part i) and hence
`IsConditionalMeanRegular`. -/
theorem not_isConditionalMeanRegular_bernoulli_subinterval_sq {δ : ℝ} (hδ₁ : δ < 1 / 2) :
    ¬ IsConditionalMeanRegular Measure.count
      (fun (y : Bool) (θ : ↥(Set.Icc δ (1 - δ))) ↦ if y then θ.1 else 1 - θ.1)
      Set.univ (fun θ ↦ θ.1 ^ 2) := by
  intro hCond
  obtain ⟨h, -, -, hη⟩ := hCond.exists_condMean
  have hmean : ∀ θ : ↥(Set.Icc δ (1 - δ)),
      condResponseMean Measure.count
        (fun (y : Bool) (θ' : ↥(Set.Icc δ (1 - δ))) ↦ if y then θ'.1 else 1 - θ'.1)
        Set.univ h θ = h true * θ.1 + h false * (1 - θ.1) := fun θ ↦ by
    have hresp : responseProb Measure.count
        (fun (y : Bool) (θ' : ↥(Set.Icc δ (1 - δ))) ↦ if y then θ'.1 else 1 - θ'.1)
        Set.univ θ = 1 := by
      rw [responseProb_def, Measure.restrict_univ, integral_count, Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    rw [condResponseMean_eq_div MeasurableSet.univ, hresp, div_one, Measure.restrict_univ,
      integral_count, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
  let θL : ↥(Set.Icc δ (1 - δ)) := ⟨δ, le_rfl, by linarith⟩
  let θR : ↥(Set.Icc δ (1 - δ)) := ⟨1 - δ, by linarith, le_rfl⟩
  let θM : ↥(Set.Icc δ (1 - δ)) := ⟨1 / 2, by linarith, by linarith⟩
  have hL := (hη θL).trans (hmean θL)
  have hR := (hη θR).trans (hmean θR)
  have hM := (hη θM).trans (hmean θM)
  dsimp only [θL, θR, θM] at hL hR hM
  nlinarith

/-- Under `bernoulliHatG1`, the plug-in Empirical Bayes posterior expectation of `θ` given
`Y = true` equals `1 / 2` (`0.5`). -/
theorem mixturePosteriorMean_bernoulliHatG1_true :
    mixturePosteriorMean bernoulliMixtureKernel bernoulliHatG1 (fun θ ↦ (θ : ℝ)) true = 1 / 2 := by
  rw [bernoulliHatG1_def, mixturePosteriorMean_dirac]
  rw [bernoulliMixtureKernel_true]
  norm_num

/-- Under `bernoulliHatG2`, the plug-in Empirical Bayes posterior expectation of `θ` given
`Y = true` equals `5 / 8` (`0.625`). -/
theorem mixturePosteriorMean_bernoulliHatG2_true :
    mixturePosteriorMean bernoulliMixtureKernel bernoulliHatG2 (fun θ ↦ (θ : ℝ)) true = 5 / 8 := by
  rw [mixturePosteriorMean_apply, mixingDensity_bernoulliMixtureKernel_true,
    integral_coe_bernoulliHatG2]
  have hsq : (fun θ : unitInterval ↦ (θ : ℝ) * bernoulliMixtureKernel true θ) =
      fun θ : unitInterval ↦ (θ : ℝ) ^ 2 := funext fun θ ↦ by
    rw [bernoulliMixtureKernel_true, sq]
  rw [hsq, integral_sq_bernoulliHatG2]
  norm_num

/-- Posterior expectation ambiguity under non-unique GMLEs: `bernoulliHatG1` and `bernoulliHatG2`
yield distinct posterior point estimates (`1 / 2 ≠ 5 / 8`) given `Y = true`. -/
theorem mixturePosteriorMean_bernoulliHatG1_ne_bernoulliHatG2_true :
    mixturePosteriorMean bernoulliMixtureKernel bernoulliHatG1 (fun θ ↦ (θ : ℝ)) true ≠
      mixturePosteriorMean bernoulliMixtureKernel bernoulliHatG2 (fun θ ↦ (θ : ℝ)) true := by
  rw [mixturePosteriorMean_bernoulliHatG1_true, mixturePosteriorMean_bernoulliHatG2_true]
  norm_num

end BernoulliExample

/-! ### `Uniform([0, 1])` Bernoulli mixture and divergent GMLE sequences -/

section UniformBernoulliPhenomenon

private instance instIsProbabilityMeasureVolumeRestrictIcc01 :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- Uniform probability distribution `U[0, 1]` on `unitInterval`, constructed by pushing forward
restricted Lebesgue measure on `Set.Icc (0 : ℝ) 1` along `Set.projIcc 0 1 zero_le_one`. -/
noncomputable def uniformUnitInterval : ProbabilityMeasure unitInterval :=
  ⟨(volume.restrict (Set.Icc (0 : ℝ) 1)).map (Set.projIcc 0 1 zero_le_one),
    ⟨by
      rw [Measure.map_apply continuous_projIcc.measurable MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num⟩⟩

/-- Unfolding lemma for the underlying measure of `uniformUnitInterval`. -/
lemma uniformUnitInterval_def :
    (uniformUnitInterval : Measure unitInterval) =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map (Set.projIcc 0 1 zero_le_one) := by rfl

/-- The mean of `uniformUnitInterval` equals `1 / 2`. -/
theorem integral_coe_uniformUnitInterval :
    ∫ θ : unitInterval, (θ : ℝ) ∂(uniformUnitInterval : Measure unitInterval) = 1 / 2 := by
  rw [uniformUnitInterval_def,
    integral_map continuous_projIcc.measurable.aemeasurable
      continuous_subtype_val.aestronglyMeasurable]
  have hcongr : ∫ x in Set.Icc (0 : ℝ) 1, (Set.projIcc 0 1 zero_le_one x : ℝ) =
      ∫ x in Set.Icc (0 : ℝ) 1, x :=
    setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
      rw [Set.projIcc_of_mem zero_le_one hx]
  rw [hcongr, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hrefl : ∫ x in (0 : ℝ)..1, (1 - x) = ∫ x in (0 : ℝ)..1, x := by
    have h := intervalIntegral.integral_comp_sub_left (fun u ↦ u) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simpa using h
  have hlin : ∫ x in (0 : ℝ)..1, (1 - x) = 1 - ∫ x in (0 : ℝ)..1, x := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ 1) (g := fun x : ℝ ↦ x)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

/-- The second moment of `uniformUnitInterval` equals `1 / 3`. -/
theorem integral_sq_uniformUnitInterval :
    ∫ θ : unitInterval, (θ : ℝ) ^ 2 ∂(uniformUnitInterval : Measure unitInterval) = 1 / 3 := by
  rw [uniformUnitInterval_def,
    integral_map continuous_projIcc.measurable.aemeasurable
      (by fun_prop : Continuous fun θ : unitInterval ↦ (θ : ℝ) ^ 2).aestronglyMeasurable]
  have hcongr : ∫ x in Set.Icc (0 : ℝ) 1, (Set.projIcc 0 1 zero_le_one x : ℝ) ^ 2 =
      ∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 :=
    setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
      rw [Set.projIcc_of_mem zero_le_one hx]
  rw [hcongr, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow 2]
  norm_num

/-- `uniformUnitInterval` and `bernoulliHatG1 = δ_{1/2}` are distinct probability measures on
`unitInterval`. -/
theorem uniformUnitInterval_ne_bernoulliHatG1 :
    uniformUnitInterval ≠ bernoulliHatG1 := by
  intro h
  have hmeas := congrArg (fun μ : ProbabilityMeasure unitInterval ↦
    (μ : Measure unitInterval) {halfUnit}) h
  have hpre : Set.projIcc (0 : ℝ) 1 zero_le_one ⁻¹' {halfUnit} = {(1 / 2 : ℝ)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, Set.coe_projIcc,
      halfUnit, max_def, min_def]
    split_ifs <;> constructor <;> intro hx <;> linarith
  have hunif : (uniformUnitInterval : Measure unitInterval) {halfUnit} = 0 := by
    rw [uniformUnitInterval_def,
      Measure.map_apply continuous_projIcc.measurable (measurableSet_singleton halfUnit), hpre]
    exact nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le _ {(1 / 2 : ℝ)}).trans_eq Real.volume_singleton)
  have hdirac : (bernoulliHatG1 : Measure unitInterval) {halfUnit} = 1 := by
    simp [bernoulliHatG1]
  rw [hunif, hdirac] at hmeas
  exact zero_ne_one hmeas

/-- Continuous family of probability measures on `unitInterval` with prescribed mean `m` that
interpolates `uniformUnitInterval` with `diracProba 0` for `m ≤ 1 / 2` and with `diracProba 1` for
`1 / 2 < m`, coinciding with `uniformUnitInterval` at `m = 1 / 2`. -/
noncomputable def uniformMeanMatch (m : unitInterval) : ProbabilityMeasure unitInterval :=
  if hm : (m : ℝ) ≤ 1 / 2 then
    uniformUnitInterval.convexComb
      (a := ENNReal.ofReal (2 * (m : ℝ))) (b := ENNReal.ofReal (1 - 2 * (m : ℝ)))
      (by
        rw [← ENNReal.ofReal_add (by linarith [m.2.1]) (by linarith),
          show 2 * (m : ℝ) + (1 - 2 * (m : ℝ)) = 1 by ring, ENNReal.ofReal_one])
      (diracProba 0)
  else
    uniformUnitInterval.convexComb
      (a := ENNReal.ofReal (2 * (1 - (m : ℝ)))) (b := ENNReal.ofReal (2 * (m : ℝ) - 1))
      (by
        rw [← ENNReal.ofReal_add (by linarith [m.2.2]) (by linarith),
          show 2 * (1 - (m : ℝ)) + (2 * (m : ℝ) - 1) = 1 by ring, ENNReal.ofReal_one])
      (diracProba 1)

/-- Unfolding lemma for `uniformMeanMatch`. -/
lemma uniformMeanMatch_def (m : unitInterval) :
    uniformMeanMatch m =
      if hm : (m : ℝ) ≤ 1 / 2 then
        uniformUnitInterval.convexComb
          (a := ENNReal.ofReal (2 * (m : ℝ))) (b := ENNReal.ofReal (1 - 2 * (m : ℝ)))
          (by
            rw [← ENNReal.ofReal_add (by linarith [m.2.1]) (by linarith),
              show 2 * (m : ℝ) + (1 - 2 * (m : ℝ)) = 1 by ring, ENNReal.ofReal_one])
          (diracProba 0)
      else
        uniformUnitInterval.convexComb
          (a := ENNReal.ofReal (2 * (1 - (m : ℝ)))) (b := ENNReal.ofReal (2 * (m : ℝ) - 1))
          (by
            rw [← ENNReal.ofReal_add (by linarith [m.2.2]) (by linarith),
              show 2 * (1 - (m : ℝ)) + (2 * (m : ℝ) - 1) = 1 by ring, ENNReal.ofReal_one])
          (diracProba 1) := by rfl

/-- For every `m : unitInterval`, the mean of `uniformMeanMatch m` equals `(m : ℝ)`. -/
theorem integral_coe_uniformMeanMatch (m : unitInterval) :
    ∫ θ : unitInterval, (θ : ℝ) ∂(uniformMeanMatch m : Measure unitInterval) = (m : ℝ) := by
  rw [uniformMeanMatch_def]
  split_ifs with hm
  · rw [integral_convexComb_continuous _ continuous_subtype_val, integral_coe_uniformUnitInterval,
      ENNReal.toReal_ofReal (by linarith [m.2.1]), ENNReal.toReal_ofReal (by linarith)]
    change 2 * (m : ℝ) * (1 / 2) + (1 - 2 * (m : ℝ)) *
      (∫ θ : unitInterval, (θ : ℝ) ∂Measure.dirac 0) = (m : ℝ)
    rw [integral_dirac, Set.Icc.coe_zero]
    ring
  · rw [integral_convexComb_continuous _ continuous_subtype_val, integral_coe_uniformUnitInterval,
      ENNReal.toReal_ofReal (by linarith [m.2.2]), ENNReal.toReal_ofReal (by linarith)]
    change 2 * (1 - (m : ℝ)) * (1 / 2) + (2 * (m : ℝ) - 1) *
      (∫ θ : unitInterval, (θ : ℝ) ∂Measure.dirac 1) = (m : ℝ)
    rw [integral_dirac, Set.Icc.coe_one]
    ring

/-- As `m → 1 / 2` in `unitInterval`, `uniformMeanMatch m` converges weakly to
`uniformUnitInterval`. -/
theorem tendsto_uniformMeanMatch_half :
    Tendsto uniformMeanMatch (𝓝 ⟨1 / 2, by norm_num, by norm_num⟩) (𝓝 uniformUnitInterval) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have hU_bound :
      |∫ θ : unitInterval, φ θ ∂(uniformUnitInterval : Measure unitInterval)| ≤ ‖φ‖ := by
    calc |∫ θ : unitInterval, φ θ ∂(uniformUnitInterval : Measure unitInterval)|
        = ‖∫ θ : unitInterval, φ θ ∂(uniformUnitInterval : Measure unitInterval)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ θ : unitInterval, ‖φ θ‖ ∂(uniformUnitInterval : Measure unitInterval) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : unitInterval, ‖φ‖ ∂(uniformUnitInterval : Measure unitInterval) :=
          integral_mono
            ((φ.continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace φ)).norm)
            (integrable_const ‖φ‖) (fun θ ↦ φ.norm_coe_le_norm θ)
      _ = ‖φ‖ := by simp
  have hdist : ∀ m : unitInterval,
      dist (∫ θ : unitInterval, φ θ ∂(uniformMeanMatch m : Measure unitInterval))
        (∫ θ : unitInterval, φ θ ∂(uniformUnitInterval : Measure unitInterval)) ≤
        4 * ‖φ‖ * |(m : ℝ) - 1 / 2| := fun m ↦ by
    rw [Real.dist_eq, uniformMeanMatch_def]
    split_ifs with hm
    · rw [integral_convexComb_continuous _ φ.continuous,
        ENNReal.toReal_ofReal (by linarith [m.2.1]), ENNReal.toReal_ofReal (by linarith)]
      have hdir : ∫ θ : unitInterval, φ θ ∂(diracProba (0 : unitInterval) : Measure unitInterval) =
          φ 0 := integral_dirac φ 0
      rw [hdir]
      have halg : 2 * (m : ℝ) * (∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)) +
          (1 - 2 * (m : ℝ)) * φ 0 -
          (∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)) =
          (1 - 2 * (m : ℝ)) *
            (φ 0 - ∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)) := by ring
      rw [halg, abs_mul]
      have habs_m : |1 - 2 * (m : ℝ)| = 2 * |(m : ℝ) - 1 / 2| := by
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
      have habs_φ : |φ 0 - ∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)| ≤ 2 * ‖φ‖ := by
        calc |φ 0 - ∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)|
            ≤ |φ 0| + |∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)| := abs_sub _ _
          _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm 0)
              hU_bound
          _ = 2 * ‖φ‖ := by ring
      rw [habs_m]
      calc 2 * |(m : ℝ) - 1 / 2| *
              |φ 0 - ∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)|
          ≤ 2 * |(m : ℝ) - 1 / 2| * (2 * ‖φ‖) :=
            mul_le_mul_of_nonneg_left habs_φ (by positivity)
        _ = 4 * ‖φ‖ * |(m : ℝ) - 1 / 2| := by ring
    · rw [integral_convexComb_continuous _ φ.continuous,
        ENNReal.toReal_ofReal (by linarith [m.2.2]), ENNReal.toReal_ofReal (by linarith)]
      have hdir : ∫ θ : unitInterval, φ θ ∂(diracProba (1 : unitInterval) : Measure unitInterval) =
          φ 1 := integral_dirac φ 1
      rw [hdir]
      have halg : 2 * (1 - (m : ℝ)) * (∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)) +
          (2 * (m : ℝ) - 1) * φ 1 -
          (∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)) =
          (2 * (m : ℝ) - 1) *
            (φ 1 - ∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)) := by ring
      rw [halg, abs_mul]
      have habs_m : |2 * (m : ℝ) - 1| = 2 * |(m : ℝ) - 1 / 2| := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
      have habs_φ : |φ 1 - ∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)| ≤ 2 * ‖φ‖ := by
        calc |φ 1 - ∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)|
            ≤ |φ 1| + |∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)| := abs_sub _ _
          _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm 1)
              hU_bound
          _ = 2 * ‖φ‖ := by ring
      rw [habs_m]
      calc 2 * |(m : ℝ) - 1 / 2| *
              |φ 1 - ∫ θ, φ θ ∂(uniformUnitInterval : Measure unitInterval)|
          ≤ 2 * |(m : ℝ) - 1 / 2| * (2 * ‖φ‖) :=
            mul_le_mul_of_nonneg_left habs_φ (by positivity)
        _ = 4 * ‖φ‖ * |(m : ℝ) - 1 / 2| := by ring
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) hdist ?_
  have hcont : Continuous fun m : unitInterval ↦ 4 * ‖φ‖ * |(m : ℝ) - 1 / 2| := by fun_prop
  simpa using hcont.tendsto ⟨1 / 2, by norm_num, by norm_num⟩

/-- Marginal single-observation law on `Bool` induced by `bernoulliMixtureKernel` under the mixing
distribution `uniformUnitInterval` (`P(Y = true) = P(Y = false) = 1 / 2`). -/
noncomputable def uniformBernoulliMarginal : Measure Bool :=
  (Measure.count : Measure Bool).withDensity fun b ↦
    ENNReal.ofReal (mixingDensity bernoulliMixtureKernel uniformUnitInterval b)

/-- Unfolding lemma for `uniformBernoulliMarginal`. -/
lemma uniformBernoulliMarginal_def :
    uniformBernoulliMarginal =
      (Measure.count : Measure Bool).withDensity fun b ↦
        ENNReal.ofReal (mixingDensity bernoulliMixtureKernel uniformUnitInterval b) := by rfl

/-- `uniformBernoulliMarginal` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureUniformBernoulliMarginal :
    IsProbabilityMeasure uniformBernoulliMarginal := by
  refine ⟨?_⟩
  rw [uniformBernoulliMarginal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_fintype, Fintype.sum_bool]
  simp only [Measure.count_singleton, mul_one, mixingDensity_bernoulliMixtureKernel_true,
    mixingDensity_bernoulliMixtureKernel_false, integral_coe_uniformUnitInterval]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Canonical i.i.d. infinite-product measure on `ℕ → Bool` under `uniformBernoulliMarginal`. -/
noncomputable def uniformBernoulliIIDMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformBernoulliMarginal

/-- Unfolding lemma for `uniformBernoulliIIDMeasure`. -/
lemma uniformBernoulliIIDMeasure_def :
    uniformBernoulliIIDMeasure = Measure.infinitePi fun _ : ℕ ↦ uniformBernoulliMarginal := by rfl

/-- `uniformBernoulliIIDMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureUniformBernoulliIIDMeasure :
    IsProbabilityMeasure uniformBernoulliIIDMeasure := by
  rw [uniformBernoulliIIDMeasure_def]
  infer_instance

/-- Empirical proportion `(n : ℝ)⁻¹ * ∑ i : Fin n, if x i then 1 else 0` of `true` outcomes among
the first `n` observations, valued in `unitInterval` (and defaulting to `1 / 2` at `n = 0`). -/
noncomputable def binarySampleMean (n : ℕ) (x : ℕ → Bool) : unitInterval :=
  if hn : n = 0 then
    halfUnit
  else
    ⟨(n : ℝ)⁻¹ * (∑ i : Fin n, if x i then (1 : ℝ) else 0), by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsum_nn : 0 ≤ ∑ i : Fin n, if x i then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun i _ ↦ by cases x i <;> norm_num
      have hsum_le : (∑ i : Fin n, if x i then (1 : ℝ) else 0) ≤ (n : ℝ) := by
        calc (∑ i : Fin n, if x i then (1 : ℝ) else 0)
            ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by cases x i <;> norm_num
          _ = (n : ℝ) := by simp
      refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum_nn, ?_⟩
      calc (n : ℝ)⁻¹ * (∑ i : Fin n, if x i then (1 : ℝ) else 0)
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
        _ = 1 := inv_mul_cancel₀ hn_pos.ne'⟩

/-- Unfolding lemma for the real value of `binarySampleMean`. -/
lemma binarySampleMean_def (n : ℕ) (x : ℕ → Bool) :
    (binarySampleMean n x : ℝ) =
      if n = 0 then 1 / 2 else (n : ℝ)⁻¹ * (∑ i : Fin n, if x i then (1 : ℝ) else 0) := by
  dsimp [binarySampleMean, halfUnit]
  split_ifs <;> rfl

@[simp]
lemma coe_binarySampleMean_zero (x : ℕ → Bool) :
    (binarySampleMean 0 x : ℝ) = 1 / 2 := by
  simp [binarySampleMean_def]

lemma coe_binarySampleMean_of_ne_zero {n : ℕ} (hn : n ≠ 0) (x : ℕ → Bool) :
    (binarySampleMean n x : ℝ) = (n : ℝ)⁻¹ * (∑ i : Fin n, if x i then (1 : ℝ) else 0) := by
  simp [binarySampleMean_def, hn]

/-- Under `uniformBernoulliIIDMeasure`, the binary sample means `(binarySampleMean n x : ℝ)`
converge almost surely to `1 / 2`. -/
theorem ae_tendsto_coe_binarySampleMean :
    ∀ᵐ x ∂uniformBernoulliIIDMeasure,
      Tendsto (fun n ↦ (binarySampleMean n x : ℝ)) atTop (𝓝 (1 / 2)) := by
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hind_mean : ∫ b : Bool, ind b ∂uniformBernoulliMarginal = 1 / 2 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have htrue : uniformBernoulliMarginal.real {true} = 1 / 2 := by
      rw [measureReal_def, uniformBernoulliMarginal_def,
        withDensity_apply _ (measurableSet_singleton true), Measure.restrict_singleton,
        Measure.count_singleton, one_smul, lintegral_dirac,
        mixingDensity_bernoulliMixtureKernel_true, integral_coe_uniformUnitInterval,
        ENNReal.toReal_ofReal (by norm_num)]
    simp [ind, htrue]
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi
    uniformBernoulliMarginal (f := ind) Integrable.of_finite
  rw [hind_mean, ← uniformBernoulliIIDMeasure_def] at hslln
  filter_upwards [hslln] with x hx
  refine hx.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [coe_binarySampleMean_of_ne_zero hn, smul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun i ↦ if x i then (1 : ℝ) else 0) n]

/-- Under `uniformBernoulliIIDMeasure`, `binarySampleMean n x` converges almost surely in
`unitInterval` to `⟨1 / 2, ...⟩`. -/
theorem ae_tendsto_binarySampleMean :
    ∀ᵐ x ∂uniformBernoulliIIDMeasure,
      Tendsto (fun n ↦ binarySampleMean n x) atTop (𝓝 ⟨1 / 2, by norm_num, by norm_num⟩) := by
  filter_upwards [ae_tendsto_coe_binarySampleMean] with x hx
  exact tendsto_subtype_rng.mpr hx

/-- First GMLE sequence `uniformMeanMatch (binarySampleMean n x)` on `unitInterval`, constructed to
converge weakly to the true `Uniform([0, 1])` mixing distribution when the sample mean converges to
`1 / 2`. -/
noncomputable def uniformBernoulliGMLE0 (n : ℕ) (x : ℕ → Bool) :
    ProbabilityMeasure unitInterval :=
  uniformMeanMatch (binarySampleMean n x)

/-- Unfolding lemma for `uniformBernoulliGMLE0`. -/
lemma uniformBernoulliGMLE0_def (n : ℕ) (x : ℕ → Bool) :
    uniformBernoulliGMLE0 n x = uniformMeanMatch (binarySampleMean n x) := by rfl

@[simp, grind =]
lemma uniformBernoulliGMLE0_apply (n : ℕ) (x : ℕ → Bool) :
    uniformBernoulliGMLE0 n x = uniformMeanMatch (binarySampleMean n x) := by rfl

/-- Second GMLE sequence `diracProba (binarySampleMean n x)` on `unitInterval`, concentrating all
mass at the empirical sample mean. -/
noncomputable def uniformBernoulliGMLE1 (n : ℕ) (x : ℕ → Bool) :
    ProbabilityMeasure unitInterval :=
  diracProba (binarySampleMean n x)

/-- Unfolding lemma for `uniformBernoulliGMLE1`. -/
lemma uniformBernoulliGMLE1_def (n : ℕ) (x : ℕ → Bool) :
    uniformBernoulliGMLE1 n x = diracProba (binarySampleMean n x) := by rfl

@[simp, grind =]
lemma uniformBernoulliGMLE1_apply (n : ℕ) (x : ℕ → Bool) :
    uniformBernoulliGMLE1 n x = diracProba (binarySampleMean n x) := by rfl

/-- For every sample size `n` and sample path `x : ℕ → Bool`, `uniformBernoulliGMLE0 n x` is a
GMLE for `bernoulliMixtureKernel` on `(fun j : Fin n ↦ x j)`. -/
theorem isGMLE_uniformBernoulliGMLE0 (n : ℕ) (x : ℕ → Bool) :
    IsGMLE bernoulliMixtureKernel (fun j : Fin n ↦ x j) (uniformBernoulliGMLE0 n x) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact isGMLE_of_isEmpty _ _ _
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    rw [isGMLE_bernoulliMixtureKernel_iff, uniformBernoulliGMLE0_apply,
      integral_coe_uniformMeanMatch, coe_binarySampleMean_of_ne_zero hn, Fintype.card_fin]

/-- For every sample size `n` and sample path `x : ℕ → Bool`, `uniformBernoulliGMLE1 n x` is a
GMLE for `bernoulliMixtureKernel` on `(fun j : Fin n ↦ x j)`. -/
theorem isGMLE_uniformBernoulliGMLE1 (n : ℕ) (x : ℕ → Bool) :
    IsGMLE bernoulliMixtureKernel (fun j : Fin n ↦ x j) (uniformBernoulliGMLE1 n x) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact isGMLE_of_isEmpty _ _ _
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    rw [isGMLE_bernoulliMixtureKernel_iff, uniformBernoulliGMLE1_apply]
    change ∫ θ : unitInterval, (θ : ℝ) ∂Measure.dirac (binarySampleMean n x) = _
    rw [integral_dirac, coe_binarySampleMean_of_ne_zero hn, Fintype.card_fin]

/-- Under the `Uniform([0, 1])` i.i.d. Bernoulli mixture law `uniformBernoulliIIDMeasure`, almost
surely the GMLE sequence `uniformBernoulliGMLE0` converges weakly to `uniformUnitInterval` while the
GMLE sequence `uniformBernoulliGMLE1` converges weakly to the distinct point-mass distribution
`bernoulliHatG1 = δ_{1/2}`. -/
theorem ae_tendsto_uniformBernoulliGMLE_pair :
    ∀ᵐ x ∂uniformBernoulliIIDMeasure,
      Tendsto (fun n ↦ uniformBernoulliGMLE0 n x) atTop (𝓝 uniformUnitInterval) ∧
        Tendsto (fun n ↦ uniformBernoulliGMLE1 n x) atTop (𝓝 bernoulliHatG1) ∧
        bernoulliHatG1 ≠ uniformUnitInterval := by
  filter_upwards [ae_tendsto_binarySampleMean] with x hx
  refine ⟨tendsto_uniformMeanMatch_half.comp hx, ?_, uniformUnitInterval_ne_bernoulliHatG1.symm⟩
  exact (continuous_diracProba.tendsto halfUnit).comp hx

/-- Under `uniformBernoulliIIDMeasure`, the difference between the plug-in expectations of
`θ ↦ (θ : ℝ) ^ 2` under the two GMLE sequences `uniformBernoulliGMLE0` and
`uniformBernoulliGMLE1` converges almost surely to `1 / 12` (`1 / 3 - 1 / 4`). -/
theorem ae_tendsto_integral_sq_sub_uniformBernoulliGMLE :
    ∀ᵐ x ∂uniformBernoulliIIDMeasure,
      Tendsto
        (fun n ↦
          (∫ θ : unitInterval, (θ : ℝ) ^ 2 ∂(uniformBernoulliGMLE0 n x : Measure unitInterval)) -
            (∫ θ : unitInterval, (θ : ℝ) ^ 2 ∂(uniformBernoulliGMLE1 n x : Measure unitInterval)))
        atTop (𝓝 (1 / 12)) := by
  have hsq_cont : Continuous fun θ : unitInterval ↦ (θ : ℝ) ^ 2 := by fun_prop
  have hsq_bdd : Bornology.IsBounded (Set.range fun θ : unitInterval ↦ (θ : ℝ) ^ 2) :=
    (isCompact_range hsq_cont).isBounded
  filter_upwards [ae_tendsto_uniformBernoulliGMLE_pair] with x ⟨hx0, hx1, _⟩
  have ht0 := tendsto_integral_of_tendsto_probabilityMeasure hsq_cont hsq_bdd hx0
  have ht1 := tendsto_integral_of_tendsto_probabilityMeasure hsq_cont hsq_bdd hx1
  rw [integral_sq_uniformUnitInterval] at ht0
  rw [integral_sq_bernoulliHatG1] at ht1
  simpa only [show (1 / 3 : ℝ) - 1 / 4 = 1 / 12 by norm_num] using ht0.sub ht1

/-- Under `uniformBernoulliIIDMeasure`, the discrepancy between the plug-in expectations of
`θ ↦ (θ : ℝ) ^ 2` under `uniformBernoulliGMLE0` and `uniformBernoulliGMLE1` almost surely does
not converge to `0`. -/
theorem ae_not_tendsto_zero_integral_sq_sub_uniformBernoulliGMLE :
    ∀ᵐ x ∂uniformBernoulliIIDMeasure,
      ¬ Tendsto
        (fun n ↦
          (∫ θ : unitInterval, (θ : ℝ) ^ 2 ∂(uniformBernoulliGMLE0 n x : Measure unitInterval)) -
            (∫ θ : unitInterval, (θ : ℝ) ^ 2 ∂(uniformBernoulliGMLE1 n x : Measure unitInterval)))
        atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_integral_sq_sub_uniformBernoulliGMLE] with x hx h0
  have heq : (1 / 12 : ℝ) = 0 := tendsto_nhds_unique hx h0
  norm_num at heq

end UniformBernoulliPhenomenon

/-! ### Non-identifiability of censored and truncated stratified Binomial-Binomial models -/

section BinomStratumNonIdentifiable

/-- Shared polynomial moment-matching construction producing two distinct mixing probability
measures `G₁ ≠ G₂` on `BinomStratumParam δ` (supported on `{(1/2, p_i)}`) that agree on all
expectations of `binomStratumPMF κ y` and fix the first parameter coordinate at `1 / 2`. -/
private lemma exists_distinct_binomStratumParam_eq_binomStratumPMF (κ : ℕ) {δ : ℝ}
    (hδ₁ : δ < 1 / 2) :
    ∃ G₁ G₂ : ProbabilityMeasure (BinomStratumParam δ),
      G₁ ≠ G₂ ∧
      (∀ y : ℕ × ℕ,
        ∫ θ, binomStratumPMF κ y θ.1 ∂(G₁ : Measure (BinomStratumParam δ)) =
          ∫ θ, binomStratumPMF κ y θ.1 ∂(G₂ : Measure (BinomStratumParam δ))) ∧
      (∀ c : ℝ,
        (∫ _ : BinomStratumParam δ, c ∂(G₁ : Measure (BinomStratumParam δ))) = c ∧
          (∫ _ : BinomStratumParam δ, c ∂(G₂ : Measure (BinomStratumParam δ))) = c) ∧
      (∀ (F : BinomStratumParam δ → ℝ) (g : ℝ × ℝ → ℝ),
        (∀ θ : BinomStratumParam δ, θ.1.1 = 1 / 2 → F θ = g (1 / 2, θ.1.2)) →
        (∫ θ, F θ ∂(G₁ : Measure (BinomStratumParam δ)) =
          ∫ θ, g (1 / 2, θ.1.2) ∂(G₁ : Measure (BinomStratumParam δ))) ∧
        (∫ θ, F θ ∂(G₂ : Measure (BinomStratumParam δ)) =
          ∫ θ, g (1 / 2, θ.1.2) ∂(G₂ : Measure (BinomStratumParam δ)))) := by
  have hκ1_pos : (0 : ℝ) < ((κ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos κ)
  let p : Fin (κ + 2) → ℝ := fun i ↦ δ + ((i : ℕ) : ℝ) / ((κ + 1 : ℕ) : ℝ) * (1 - 2 * δ)
  have hp_mem : ∀ i : Fin (κ + 2), p i ∈ Set.Icc δ (1 - δ) := fun i ↦ by
    have hi_le : ((i : ℕ) : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
    have hfrac_nn : 0 ≤ ((i : ℕ) : ℝ) / ((κ + 1 : ℕ) : ℝ) := by positivity
    have hfrac_le : ((i : ℕ) : ℝ) / ((κ + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hκ1_pos).mpr hi_le
    refine ⟨?_, ?_⟩
    · dsimp [p]
      nlinarith
    · dsimp [p]
      nlinarith
  have hp_inj : Function.Injective p := by
    intro i j hij
    dsimp [p] at hij
    have hgap : (1 : ℝ) - 2 * δ ≠ 0 := by linarith
    have hdiv : ((i : ℕ) : ℝ) / ((κ + 1 : ℕ) : ℝ) = ((j : ℕ) : ℝ) / ((κ + 1 : ℕ) : ℝ) :=
      mul_right_cancel₀ hgap (by linarith)
    have hcast : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) :=
      (div_left_inj₀ hκ1_pos.ne').mp hdiv
    exact Fin.ext (Nat.cast_injective hcast)
  let pt : Fin (κ + 2) → BinomStratumParam δ :=
    fun i ↦ ⟨(1 / 2, p i), ⟨by linarith, by linarith⟩, hp_mem i⟩
  have hpt_inj : Function.Injective pt := fun i j h ↦
    hp_inj (congrArg (fun z : BinomStratumParam δ ↦ z.1.2) h)
  let L : (Fin (κ + 2) → ℝ) →ₗ[ℝ] (Fin (κ + 1) → ℝ) :=
    { toFun := fun v m ↦ ∑ i : Fin (κ + 2), v i * (p i) ^ (m : ℕ)
      map_add' := fun u v ↦ by
        ext m; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective L := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v, hv_ker, hv_ne⟩ := hnot_inj
  have hv_mom : ∀ m ≤ κ, ∑ i : Fin (κ + 2), v i * (p i) ^ m = 0 := fun m hm ↦ by
    have h := congrFun hv_ker ⟨m, Nat.lt_succ_of_le hm⟩
    simpa [L] using h
  have hv_sum0 : ∑ i : Fin (κ + 2), v i = 0 := by
    simpa using hv_mom 0 (Nat.zero_le κ)
  let vPos : Fin (κ + 2) → ℝ := fun i ↦ max (v i) 0
  let vNeg : Fin (κ + 2) → ℝ := fun i ↦ max (-v i) 0
  have hv_decomp : ∀ i, vPos i - vNeg i = v i := fun i ↦ by
    dsimp [vPos, vNeg]
    rcases le_total 0 (v i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  let S : ℝ := ∑ i : Fin (κ + 2), vPos i
  have hS_eq : ∑ i : Fin (κ + 2), vNeg i = S := by
    have hdiff : (∑ i, vPos i) - ∑ i, vNeg i = ∑ i, v i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hv_decomp i
    dsimp [S]
    linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (κ + 2), v i₀ ≠ 0 := Function.ne_iff.mp hv_ne
  have hS_pos : 0 < S := by
    rcases lt_trichotomy (v i₀) 0 with hlt | heq | hgt
    · have hpos : 0 < vNeg i₀ := lt_max_of_lt_left (by linarith)
      rw [← hS_eq]
      exact lt_of_lt_of_le hpos
        (Finset.single_le_sum (f := vNeg) (fun i _ ↦ le_max_right _ _) (Finset.mem_univ i₀))
    · exact absurd heq hi₀
    · have hpos : 0 < vPos i₀ := lt_max_of_lt_left hgt
      exact lt_of_lt_of_le hpos
        (Finset.single_le_sum (f := vPos) (fun i _ ↦ le_max_right _ _) (Finset.mem_univ i₀))
  let w₁ : Fin (κ + 2) → ℝ := fun i ↦ vPos i / S
  let w₂ : Fin (κ + 2) → ℝ := fun i ↦ vNeg i / S
  have hw₁_nn : ∀ i, 0 ≤ w₁ i := fun i ↦ div_nonneg (le_max_right _ _) hS_pos.le
  have hw₂_nn : ∀ i, 0 ≤ w₂ i := fun i ↦ div_nonneg (le_max_right _ _) hS_pos.le
  have hw₁_sum : ∑ i, w₁ i = 1 := by
    dsimp [w₁]; rw [← Finset.sum_div, div_self hS_pos.ne']
  have hw₂_sum : ∑ i, w₂ i = 1 := by
    dsimp [w₂]; rw [← Finset.sum_div, hS_eq, div_self hS_pos.ne']
  let μ₁ : Measure (BinomStratumParam δ) :=
    Measure.sum fun i : Fin (κ + 2) ↦ ENNReal.ofReal (w₁ i) • Measure.dirac (pt i)
  let μ₂ : Measure (BinomStratumParam δ) :=
    Measure.sum fun i : Fin (κ + 2) ↦ ENNReal.ofReal (w₂ i) • Measure.dirac (pt i)
  have hprob : ∀ (w : Fin (κ + 2) → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      IsProbabilityMeasure
        (Measure.sum fun i : Fin (κ + 2) ↦ ENNReal.ofReal (w i) • Measure.dirac (pt i)) :=
    fun w hw_nn hw_sum ↦ ⟨by
      rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw_nn i), hw_sum, ENNReal.ofReal_one]⟩
  let G₁ : ProbabilityMeasure (BinomStratumParam δ) := ⟨μ₁, hprob w₁ hw₁_nn hw₁_sum⟩
  let G₂ : ProbabilityMeasure (BinomStratumParam δ) := ⟨μ₂, hprob w₂ hw₂_nn hw₂_sum⟩
  have hint_eval : ∀ (w : Fin (κ + 2) → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (F : BinomStratumParam δ → ℝ),
      ∫ θ, F θ ∂(Measure.sum fun i : Fin (κ + 2) ↦ ENNReal.ofReal (w i) • Measure.dirac (pt i)) =
      ∑ i : Fin (κ + 2), w i * F (pt i) := fun w hw_nn F ↦ by
    rw [integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hw_nn i), smul_eq_mul]
  have hint_eval₁ : ∀ F : BinomStratumParam δ → ℝ,
      ∫ θ, F θ ∂(G₁ : Measure (BinomStratumParam δ)) = ∑ i : Fin (κ + 2), w₁ i * F (pt i) :=
    hint_eval w₁ hw₁_nn
  have hint_eval₂ : ∀ F : BinomStratumParam δ → ℝ,
      ∫ θ, F θ ∂(G₂ : Measure (BinomStratumParam δ)) = ∑ i : Fin (κ + 2), w₂ i * F (pt i) :=
    hint_eval w₂ hw₂_nn
  have hG_ne : G₁ ≠ G₂ := by
    intro hEq
    have hmeas := congrArg (fun M : ProbabilityMeasure (BinomStratumParam δ) ↦
      (M : Measure (BinomStratumParam δ)) {pt i₀}) hEq
    have heval_pt : ∀ w : Fin (κ + 2) → ℝ,
        (Measure.sum fun i : Fin (κ + 2) ↦ ENNReal.ofReal (w i) • Measure.dirac (pt i))
          {pt i₀} = ENNReal.ofReal (w i₀) := fun w ↦ by
      rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi_ne
        have hpt_ne : pt i ≠ pt i₀ := fun hp_eq ↦ hi_ne (hpt_inj hp_eq)
        simp [hpt_ne.symm]
      · simp
    change μ₁ {pt i₀} = μ₂ {pt i₀} at hmeas
    rw [heval_pt w₁, heval_pt w₂] at hmeas
    have hw_eq : w₁ i₀ = w₂ i₀ := by
      have h1 := congrArg ENNReal.toReal hmeas
      rwa [ENNReal.toReal_ofReal (hw₁_nn i₀), ENNReal.toReal_ofReal (hw₂_nn i₀)] at h1
    have hv_zero : v i₀ = 0 := by
      have hsub : (vPos i₀ - vNeg i₀) / S = 0 := by
        rw [sub_div]; exact sub_eq_zero.mpr hw_eq
      rw [hv_decomp] at hsub
      exact (div_eq_zero_iff.mp hsub).resolve_right hS_pos.ne'
    exact hi₀ hv_zero
  have hw_mom : ∀ m ≤ κ, ∑ i, w₁ i * (p i) ^ m = ∑ i, w₂ i * (p i) ^ m := fun m hm ↦ by
    have hdiff : (∑ i, w₁ i * (p i) ^ m) - ∑ i, w₂ i * (p i) ^ m =
        (∑ i, v i * (p i) ^ m) / S := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [w₁, w₂]
      rw [← hv_decomp i]
      ring
    rw [hv_mom m hm, zero_div] at hdiff
    linarith
  refine ⟨G₁, G₂, hG_ne, ?_, ?_, ?_⟩
  · rintro ⟨x, k⟩
    rw [hint_eval₁, hint_eval₂]
    by_cases hkx : k ≤ κ ∧ x ≤ k
    · rcases hkx with ⟨hk, hx⟩
      let C : ℝ := (κ.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2) ^ (κ - k) * (k.choose x : ℝ)
      have hexpand : ∀ w : Fin (κ + 2) → ℝ,
          ∑ i : Fin (κ + 2), w i * binomStratumPMF κ (x, k) (pt i).1 =
            ∑ j ∈ Finset.range (k - x + 1),
              C * ((k - x).choose j : ℝ) * (-1 : ℝ) ^ j *
                ∑ i : Fin (κ + 2), w i * (p i) ^ (x + j) := fun w ↦ by
        have hterm : ∀ i : Fin (κ + 2),
            w i * binomStratumPMF κ (x, k) (pt i).1 =
              ∑ j ∈ Finset.range (k - x + 1),
                C * ((k - x).choose j : ℝ) * (-1 : ℝ) ^ j * (w i * (p i) ^ (x + j)) := fun i ↦ by
          rw [binomStratumPMF_of_le hk hx]
          have h1p : (1 - p i) ^ (k - x) = (-(p i) + 1) ^ (k - x) := by ring
          rw [h1p]
          change w i * (C * (p i) ^ x * (-(p i) + 1) ^ (k - x)) = _
          rw [add_pow (-(p i)) 1 (k - x), Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [one_pow, mul_one, neg_eq_neg_one_mul (p i), mul_pow, pow_add]
          ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
      rw [hexpand w₁, hexpand w₂]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : x + j ≤ κ := by
        have hlt := Finset.mem_range.mp hj
        omega
      rw [hw_mom (x + j) hj_le]
    · simp only [not_and_or, not_le] at hkx
      rcases hkx with hk_gt | hx_gt
      · simp [binomStratumPMF_of_gt_cap (y := (x, k)) hk_gt]
      · simp [binomStratumPMF_of_fst_gt_snd (y := (x, k)) hx_gt]
  · intro c
    simp
  · intro F g hFg
    rw [hint_eval₁, hint_eval₁, hint_eval₂, hint_eval₂]
    exact ⟨Finset.sum_congr rfl fun i _ ↦ by rw [hFg (pt i) rfl],
      Finset.sum_congr rfl fun i _ ↦ by rw [hFg (pt i) rfl]⟩

/-- For every stratum sample size `κ` and margin `δ < 1 / 2`, the censored stratified
Binomial-Binomial observation family over `BinomStratumParam δ` is not mixture-identifiable. -/
theorem not_isMixtureIdentifiable_censored_binomStratum (κ : ℕ) {δ : ℝ}
    (hδ₁ : δ < 1 / 2) :
    ¬ IsMixtureIdentifiable (fun y (θ : BinomStratumParam δ) ↦
      censoredDensity Measure.count (binomStratumPMF κ) (binomStratumResponseSet κ) y θ.1) := by
  intro hIdent
  obtain ⟨G₁, G₂, hne, hpmf, hconst, hslice⟩ :=
    exists_distinct_binomStratumParam_eq_binomStratumPMF κ hδ₁
  refine hne (hIdent G₁ G₂ ?_)
  ext y
  rw [mixingDensity_apply, mixingDensity_apply]
  by_cases hy : y ∈ binomStratumResponseSet κ
  · simp_rw [censoredDensity_of_mem hy]
    exact hpmf y
  · have hnot00 : (0, 0) ∉ binomStratumResponseSet κ := by simp
    have hc : ∀ θ : BinomStratumParam δ, θ.1.1 = 1 / 2 →
        censoredDensity Measure.count (binomStratumPMF κ) (binomStratumResponseSet κ) y θ.1 =
          (1 - 1 / 2 : ℝ) ^ κ := fun θ hθ1 ↦ by
      rw [censoredDensity_of_notMem hy, ← censoredDensity_of_notMem hnot00,
        show θ.1 = (1 / 2, θ.1.2) from Prod.ext hθ1 rfl,
        censoredDensity_binomStratumPMF_zero]
    obtain ⟨h1, h2⟩ := hslice
      (fun θ ↦ censoredDensity Measure.count (binomStratumPMF κ) (binomStratumResponseSet κ) y θ.1)
      (fun _ ↦ (1 - 1 / 2 : ℝ) ^ κ) hc
    rw [h1, h2, (hconst _).1, (hconst _).2]

/-- For every stratum sample size `κ` and margin `δ < 1 / 2`, the truncated stratified
Binomial-Binomial observation family over `BinomStratumParam δ` is not mixture-identifiable. -/
theorem not_isMixtureIdentifiable_truncated_binomStratum (κ : ℕ) {δ : ℝ}
    (hδ₁ : δ < 1 / 2) :
    ¬ IsMixtureIdentifiable (fun y (θ : BinomStratumParam δ) ↦
      truncatedDensity Measure.count (binomStratumPMF κ) (binomStratumResponseSet κ) y θ.1) := by
  intro hIdent
  obtain ⟨G₁, G₂, hne, hpmf, _, hslice⟩ :=
    exists_distinct_binomStratumParam_eq_binomStratumPMF κ hδ₁
  refine hne (hIdent G₁ G₂ ?_)
  ext y
  rw [mixingDensity_apply, mixingDensity_apply]
  by_cases hy : y ∈ binomStratumResponseSet κ
  · have ht : ∀ θ : BinomStratumParam δ, θ.1.1 = 1 / 2 →
        truncatedDensity Measure.count (binomStratumPMF κ) (binomStratumResponseSet κ) y θ.1 =
          binomStratumPMF κ y (1 / 2, θ.1.2) / (1 - (1 - 1 / 2 : ℝ) ^ κ) := fun θ hθ1 ↦ by
      rw [truncatedDensity_of_mem hy, show θ.1 = (1 / 2, θ.1.2) from Prod.ext hθ1 rfl,
        responseProb_binomStratumPMF]
    obtain ⟨h1, h2⟩ := hslice
      (fun θ ↦ truncatedDensity Measure.count (binomStratumPMF κ) (binomStratumResponseSet κ) y θ.1)
      (fun z ↦ binomStratumPMF κ y z / (1 - (1 - 1 / 2 : ℝ) ^ κ)) ht
    obtain ⟨h1', h2'⟩ := hslice
      (fun θ ↦ binomStratumPMF κ y θ.1) (fun z ↦ binomStratumPMF κ y z)
      (fun θ hθ1 ↦ by rw [show θ.1 = (1 / 2, θ.1.2) from Prod.ext hθ1 rfl])
    rw [h1, h2, integral_div, integral_div, ← h1', ← h2', hpmf y]
  · simp_rw [truncatedDensity_of_notMem hy]
    simp

end BinomStratumNonIdentifiable

end Papers.arxiv_2511_15373
