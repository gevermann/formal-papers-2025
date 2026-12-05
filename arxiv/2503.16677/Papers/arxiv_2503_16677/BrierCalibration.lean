module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiewei Feng, Ken R. Duffy, Muriel Médard,
   "Leveraging Code Structure to Improve Soft Output for GRAND, GCD, OSD, and SCL",
   arXiv:2503.16677 (v2), https://arxiv.org/abs/2503.16677. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.GoodnessOfFit.BrierScore
public import Papers.arxiv_2503_16677.OrbgrandDifference

import Mathlib.Tactic.Positivity

/-!
# Soft-Output Quality Quantification via Brier Score Calibration and Refinement

This module formalizes Section V (`\label{section_bs}`) of J. Feng, K. R. Duffy, and M. Médard,
*"Leveraging Code Structure to Improve Soft Output for GRAND, GCD, OSD, and SCL"*
(`arXiv:2503.16677v2`, `ITW_2026.tex`), and provides a joint intended-domain non-vacuity theorem
instantiating eq. (SO-II) (`thm_even_so`) and Section IV Theorem 1 (`thm_diff_bound`) together
with the Section V Brier score decomposition on the even binary linear single-parity-check code
`TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)`.

## Main declarations

- `Papers.«arxiv-2503.16677».forecastFreq`: empirical frequency
  $v(s) = N^{-1} \sum_{t=1}^N I_{\{s_t = s\}}$ that the forecaster outputs prediction $s$.
- `Papers.«arxiv-2503.16677».conditionalAccuracy`: empirical conditional probability of correct
  decoding $\rho(s) = \sum_{t=1}^N I_{\{s_t = s\}} o_t / \sum_{t=1}^N I_{\{s_t = s\}}$ given
  forecast value $s$.
- `Papers.«arxiv-2503.16677».brierCalibrationTerm`,
  `Papers.«arxiv-2503.16677».brierRefinementTerm`: the calibration term
  $\sum_{s \in \mathcal{S}} v(s)[s - \rho(s)]^2$ and refinement term
  $\sum_{s \in \mathcal{S}} v(s)\rho(s)[1 - \rho(s)]$ of equation (14) (`\label{BS3}`).
- `Papers.«arxiv-2503.16677».brierScore_eq_weightedExpectedBrier_bins`,
  `Papers.«arxiv-2503.16677».brierScore_eq_calibration_add_refinement`: exact bridge between
  `Statistics.brierScore` (equation (13), `\label{BS1}`), `Statistics.weightedExpectedBrier`, and
  the calibration-refinement decomposition (equation (14), `\label{BS3}`).
- `Papers.«arxiv-2503.16677».IsWellCalibratedOn`,
  `Papers.«arxiv-2503.16677».brierCalibrationTerm_eq_zero_iff`,
  `Papers.«arxiv-2503.16677».brierScore_eq_refinement_of_isWellCalibratedOn`: characterization of
  well-calibrated quantized forecasters by vanishing calibration penalty.
- `Papers.«arxiv-2503.16677».blockErrorRate`,
  `Papers.«arxiv-2503.16677».brierScore_naive_eq_blockErrorRate`,
  `Papers.«arxiv-2503.16677».brierSkillRatio`: Block Error Rate (BLER), proof that the naive
  always-confident estimator $S = 1$ has $\mathrm{BS} = \mathrm{BLER}$, and the Brier Skill Ratio
  (BSR) over a reference BLER.
- `Papers.«arxiv-2503.16677».intended_domain_even_spc4_verification`: joint intended-domain
  non-vacuity theorem on `TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)` simultaneously
  verifying eq. (SO-II), Section IV Theorem 1, and Section V.
-/

@[expose] public section

namespace Papers.arxiv_2503_16677

open scoped BigOperators

/-! ### Empirical Forecast Frequency and Conditional Accuracy -/

section QuantizedBrierDecomposition

variable {τ : Type*}

/-- The bin $\{t \in \mathrm{trials} : s_t = v\}$ of trials on which a quantized forecaster
$s : \tau \to \mathbb{R}$ outputs the prediction $v \in \mathbb{R}$. -/
noncomputable def forecastBin (trials : Finset τ) (s : τ → ℝ) (val : ℝ) : Finset τ :=
  trials.filter (fun t ↦ s t = val)

@[simp]
lemma mem_forecastBin {trials : Finset τ} {s : τ → ℝ} {val : ℝ} {t : τ} :
    t ∈ forecastBin trials s val ↔ t ∈ trials ∧ s t = val :=
  Finset.mem_filter

/-- Empirical frequency $v(s) = N^{-1} \sum_{t=1}^N I_{\{s_t = s\}}$ that the forecaster outputs
prediction `val` over `trials`. -/
noncomputable def forecastFreq (trials : Finset τ) (s : τ → ℝ) (val : ℝ) : ℝ :=
  ((forecastBin trials s val).card : ℝ) / (trials.card : ℝ)

/-- Empirical conditional probability of correct decoding
$\rho(s) = \sum_{t=1}^N I_{\{s_t = s\}} o_t / \sum_{t=1}^N I_{\{s_t = s\}}$ given that the
forecaster outputs `val`. -/
noncomputable def conditionalAccuracy (trials : Finset τ) (s o : τ → ℝ) (val : ℝ) : ℝ :=
  (∑ t ∈ forecastBin trials s val, o t) / ((forecastBin trials s val).card : ℝ)

/-- Nonnegativity of the empirical forecast frequency $v(s) \ge 0$. -/
lemma forecastFreq_nonneg (trials : Finset τ) (s : τ → ℝ) (val : ℝ) :
    0 ≤ forecastFreq trials s val := by
  unfold forecastFreq
  positivity

/-- Upper bound $v(s) \le 1$ on the empirical forecast frequency. -/
lemma forecastFreq_le_one (trials : Finset τ) (s : τ → ℝ) (val : ℝ) :
    forecastFreq trials s val ≤ 1 := by
  unfold forecastFreq
  by_cases hcard : trials.card = 0
  · simp [hcard]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Positivity characterization for `forecastFreq`: $v(s) > 0$ if and only if `trials` contains at
least one trial with forecast $s_t = s$. -/
lemma forecastFreq_pos_iff (trials : Finset τ) (s : τ → ℝ) (val : ℝ) :
    0 < forecastFreq trials s val ↔ (forecastBin trials s val).Nonempty := by
  unfold forecastFreq
  constructor
  · intro hpos
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hpos
  · intro hne
    have hsub : forecastBin trials s val ⊆ trials := Finset.filter_subset _ _
    have htr : trials.Nonempty := hne.mono hsub
    exact div_pos (Nat.cast_pos.mpr hne.card_pos) (Nat.cast_pos.mpr htr.card_pos)

/-- Whenever all forecasts $s_t$ on a nonempty sample `trials` belong to a finite quantization set
$S \subset \mathbb{R}$, the empirical frequencies $v(s)$ sum to $1$ over $S$. -/
theorem sum_forecastFreq_eq_one {trials : Finset τ} (htr : trials.Nonempty)
    {S : Finset ℝ} {s : τ → ℝ} (hs : ∀ t ∈ trials, s t ∈ S) :
    ∑ val ∈ S, forecastFreq trials s val = 1 := by
  unfold forecastFreq forecastBin
  rw [← Finset.sum_div]
  have hcard_pos : (trials.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htr.card_ne_zero
  rw [div_eq_one_iff_eq hcard_pos, ← Nat.cast_sum]
  exact congrArg Nat.cast (Finset.card_eq_sum_card_fiberwise hs).symm

/-- For outcomes $o_t \in [0, 1]$, the empirical conditional accuracy $\rho(s)$ lies in $[0, 1]$. -/
lemma conditionalAccuracy_mem_Icc {trials : Finset τ} (s : τ → ℝ) {o : τ → ℝ}
    (ho : ∀ t ∈ trials, o t ∈ Set.Icc (0 : ℝ) 1) (val : ℝ) :
    conditionalAccuracy trials s o val ∈ Set.Icc (0 : ℝ) 1 := by
  unfold conditionalAccuracy
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun t ht ↦ ?_) (Nat.cast_nonneg _)
    exact (ho t (Finset.mem_of_mem_filter t ht)).1
  · by_cases hbin : (forecastBin trials s val).card = 0
    · simp [hbin]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hbin))]
      calc ∑ t ∈ forecastBin trials s val, o t
          ≤ ∑ _t ∈ forecastBin trials s val, (1 : ℝ) :=
            Finset.sum_le_sum fun t ht ↦ (ho t (Finset.mem_of_mem_filter t ht)).2
        _ = ((forecastBin trials s val).card : ℝ) := by simp

/-- On any forecast bin, the sum of outcomes equals the bin cardinality times the empirical
conditional accuracy $\rho(s)$. -/
lemma sum_forecastBin_eq_card_mul_conditionalAccuracy (trials : Finset τ) (s o : τ → ℝ)
    (val : ℝ) :
    (∑ t ∈ forecastBin trials s val, o t) =
      ((forecastBin trials s val).card : ℝ) * conditionalAccuracy trials s o val := by
  unfold conditionalAccuracy
  by_cases hbin : (forecastBin trials s val).card = 0
  · obtain hemp := Finset.card_eq_zero.mp hbin
    simp [hemp]
  · have hne : ((forecastBin trials s val).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbin
    exact (mul_div_cancel₀ _ hne).symm

/-! ### Calibration and Refinement Terms (Equation 14, `\label{BS3}`) -/

/-- The calibration term $\sum_{s \in \mathcal{S}} v(s)[s - \rho(s)]^2$ in the Brier score
decomposition (equation (14), `\label{BS3}`). -/
noncomputable def brierCalibrationTerm (trials : Finset τ) (S : Finset ℝ) (s o : τ → ℝ) : ℝ :=
  ∑ val ∈ S, forecastFreq trials s val * (val - conditionalAccuracy trials s o val) ^ 2

/-- The refinement term $\sum_{s \in \mathcal{S}} v(s)\rho(s)[1 - \rho(s)]$ in the Brier score
decomposition (equation (14), `\label{BS3}`). -/
noncomputable def brierRefinementTerm (trials : Finset τ) (S : Finset ℝ) (s o : τ → ℝ) : ℝ :=
  ∑ val ∈ S,
    forecastFreq trials s val *
      conditionalAccuracy trials s o val *
      (1 - conditionalAccuracy trials s o val)

/-- Nonnegativity of the Brier calibration penalty `brierCalibrationTerm`. -/
lemma brierCalibrationTerm_nonneg (trials : Finset τ) (S : Finset ℝ) (s o : τ → ℝ) :
    0 ≤ brierCalibrationTerm trials S s o :=
  Finset.sum_nonneg fun val _ ↦
    mul_nonneg (forecastFreq_nonneg trials s val) (sq_nonneg _)

/-- Nonnegativity of the Brier refinement term `brierRefinementTerm` for outcomes in $[0, 1]$. -/
lemma brierRefinementTerm_nonneg {trials : Finset τ} (S : Finset ℝ) (s : τ → ℝ) {o : τ → ℝ}
    (ho : ∀ t ∈ trials, o t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ brierRefinementTerm trials S s o := by
  refine Finset.sum_nonneg fun val _ ↦ ?_
  obtain ⟨h0, h1⟩ := conditionalAccuracy_mem_Icc s ho val
  have hv := forecastFreq_nonneg trials s val
  have hsub : 0 ≤ 1 - conditionalAccuracy trials s o val := by linarith
  positivity

/-- For binary outcomes $o_t \in \{0, 1\}$, the sum of squared errors on a forecast bin
$\{t \in \mathrm{trials} : s_t = v\}$ decomposes as
$|B_v| \bigl((v - \rho(v))^2 + \rho(v)(1 - \rho(v))\bigr)$. -/
lemma sum_forecastBin_sq_sub_eq {trials : Finset τ} {s o : τ → ℝ}
    (ho : ∀ t ∈ trials, o t = 0 ∨ o t = 1) (val : ℝ) :
    (∑ t ∈ forecastBin trials s val, (s t - o t) ^ 2) =
      ((forecastBin trials s val).card : ℝ) *
        ((val - conditionalAccuracy trials s o val) ^ 2 +
          conditionalAccuracy trials s o val * (1 - conditionalAccuracy trials s o val)) := by
  have hrewrite :
      (∑ t ∈ forecastBin trials s val, (s t - o t) ^ 2) =
        ∑ t ∈ forecastBin trials s val, (val ^ 2 + (1 - 2 * val) * o t) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨ht_mem, hst⟩ := mem_forecastBin.mp ht
    have hot_sq : (o t) ^ 2 = o t := by
      rcases ho t ht_mem with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hst]
    calc (val - o t) ^ 2 = val ^ 2 - 2 * val * o t + (o t) ^ 2 := by ring
      _ = val ^ 2 - 2 * val * o t + o t := by rw [hot_sq]
      _ = val ^ 2 + (1 - 2 * val) * o t := by ring
  rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    sum_forecastBin_eq_card_mul_conditionalAccuracy]
  ring

/-- Bridge from finite-sample `Statistics.brierScore` (equation (13), `\label{BS1}`) to
`Statistics.weightedExpectedBrier` over the quantized forecast alphabet $S \subset \mathbb{R}$. -/
theorem brierScore_eq_weightedExpectedBrier_bins {trials : Finset τ} {S : Finset ℝ}
    {s o : τ → ℝ} (hs : ∀ t ∈ trials, s t ∈ S) (ho : ∀ t ∈ trials, o t = 0 ∨ o t = 1) :
    Statistics.brierScore trials s o =
      Statistics.weightedExpectedBrier S (forecastFreq trials s)
        (conditionalAccuracy trials s o) id := by
  rw [Statistics.brierScore_def, Statistics.weightedExpectedBrier_def]
  rw [← Finset.sum_fiberwise_of_maps_to hs (fun t ↦ (s t - o t) ^ 2)]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun val _ ↦ ?_
  change (∑ t ∈ forecastBin trials s val, (s t - o t) ^ 2) / (trials.card : ℝ) =
    forecastFreq trials s val *
      Statistics.expectedBinaryBrier (conditionalAccuracy trials s o val) val
  rw [sum_forecastBin_sq_sub_eq ho val, Statistics.expectedBinaryBrier_eq_add_sq]
  unfold forecastFreq
  ring

/-- The truth-telling `Statistics.weightedExpectedBrier` over the quantized forecast bins equals
the refinement term `brierRefinementTerm` of equation (14) (`\label{BS3}`). -/
lemma weightedExpectedBrier_self_eq_brierRefinementTerm (trials : Finset τ) (S : Finset ℝ)
    (s o : τ → ℝ) :
    Statistics.weightedExpectedBrier S (forecastFreq trials s)
      (conditionalAccuracy trials s o) (conditionalAccuracy trials s o) =
      brierRefinementTerm trials S s o := by
  rw [Statistics.weightedExpectedBrier_def, brierRefinementTerm]
  refine Finset.sum_congr rfl fun val _ ↦ ?_
  rw [Statistics.expectedBinaryBrier_self]
  ring

/-- **Brier Score Calibration--Refinement Decomposition** (Equation (14), `\label{BS3}`):
for any finite sample `trials`, binary correctness outcomes $o_t \in \{0, 1\}$, and quantized
soft-output forecasts $s_t \in \mathcal{S}$,
$$\mathrm{BS} = \sum_{s \in \mathcal{S}} v(s)[s - \rho(s)]^2 +
  \sum_{s \in \mathcal{S}} v(s)\rho(s)[1 - \rho(s)].$$ -/
theorem brierScore_eq_calibration_add_refinement {trials : Finset τ} {S : Finset ℝ}
    {s o : τ → ℝ} (hs : ∀ t ∈ trials, s t ∈ S) (ho : ∀ t ∈ trials, o t = 0 ∨ o t = 1) :
    Statistics.brierScore trials s o =
      brierCalibrationTerm trials S s o + brierRefinementTerm trials S s o := by
  rw [brierScore_eq_weightedExpectedBrier_bins hs ho,
    Statistics.weightedExpectedBrier_eq_uncertainty_add_calibration,
    weightedExpectedBrier_self_eq_brierRefinementTerm, add_comm]
  rfl

/-- Indexed-experiment form of equation (13) (`\label{BS1}`): over $N$ experiments indexed by
`Fin N`, `Statistics.brierScore Finset.univ s o` equals
$\frac{1}{N} \sum_{t=1}^N (s_t - o_t)^2$. -/
lemma brierScore_fin_univ_eq {N : ℕ} (s o : Fin N → ℝ) :
    Statistics.brierScore (Finset.univ : Finset (Fin N)) s o =
      (N : ℝ)⁻¹ * ∑ t : Fin N, (s t - o t) ^ 2 := by
  rw [Statistics.brierScore_def, Finset.card_univ, Fintype.card_fin, div_eq_inv_mul]

/-! ### Well-Calibrated Forecasters -/

/-- A quantized forecaster $s$ is empirically well-calibrated on $(trials, S)$ with respect to
outcomes $o$ if $\rho(v) = v$ for every forecast value $v \in S$ that occurs with positive
empirical frequency $v(v) > 0$. -/
def IsWellCalibratedOn (trials : Finset τ) (S : Finset ℝ) (s o : τ → ℝ) : Prop :=
  ∀ val ∈ S, 0 < forecastFreq trials s val → conditionalAccuracy trials s o val = val

/-- The calibration term in equation (14) (`\label{BS3}`) vanishes if and only if the forecaster
is well-calibrated on active bins (`IsWellCalibratedOn`). -/
theorem brierCalibrationTerm_eq_zero_iff (trials : Finset τ) (S : Finset ℝ) (s o : τ → ℝ) :
    brierCalibrationTerm trials S s o = 0 ↔ IsWellCalibratedOn trials S s o := by
  unfold brierCalibrationTerm IsWellCalibratedOn
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun val _ ↦ mul_nonneg (forecastFreq_nonneg trials s val) (sq_nonneg _))]
  constructor
  · intro h val hval hpos
    rcases mul_eq_zero.mp (h val hval) with hv0 | hsq
    · exact absurd hv0 (ne_of_gt hpos)
    · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
  · intro h val hval
    rcases eq_or_lt_of_le (forecastFreq_nonneg trials s val) with hv0 | hpos
    · rw [← hv0, zero_mul]
    · rw [h val hval hpos, sub_self, zero_pow two_ne_zero, mul_zero]

/-- When a quantized forecaster is well-calibrated, its Brier score equals its refinement term
$\sum_{s \in \mathcal{S}} v(s)\rho(s)[1 - \rho(s)]$. -/
theorem brierScore_eq_refinement_of_isWellCalibratedOn {trials : Finset τ} {S : Finset ℝ}
    {s o : τ → ℝ} (hs : ∀ t ∈ trials, s t ∈ S) (ho : ∀ t ∈ trials, o t = 0 ∨ o t = 1)
    (hcal : IsWellCalibratedOn trials S s o) :
    Statistics.brierScore trials s o = brierRefinementTerm trials S s o := by
  rw [brierScore_eq_calibration_add_refinement hs ho,
    (brierCalibrationTerm_eq_zero_iff trials S s o).mpr hcal, zero_add]

/-- The refinement term is a lower bound on the Brier score of any quantized forecaster with the
same empirical conditional accuracies. -/
theorem brierRefinementTerm_le_brierScore {trials : Finset τ} {S : Finset ℝ}
    {s o : τ → ℝ} (hs : ∀ t ∈ trials, s t ∈ S) (ho : ∀ t ∈ trials, o t = 0 ∨ o t = 1) :
    brierRefinementTerm trials S s o ≤ Statistics.brierScore trials s o := by
  rw [brierScore_eq_calibration_add_refinement hs ho]
  linarith [brierCalibrationTerm_nonneg trials S s o]

/-! ### Block Error Rate (BLER), Naive Estimator ($S = 1$), and Brier Skill Ratio (BSR) -/

/-- Empirical Block Error Rate $\mathrm{BLER} = \frac{1}{N} \sum_{t=1}^N (1 - o_t)$ over a finite
sample of decoding trials with binary correctness outcomes $o_t \in \{0, 1\}$. -/
noncomputable def blockErrorRate (trials : Finset τ) (o : τ → ℝ) : ℝ :=
  (∑ t ∈ trials, (1 - o t)) / (trials.card : ℝ)

/-- For binary outcomes $o_t \in \{0, 1\}$, `blockErrorRate` equals the fraction of trials on
which the decoded codeword is erroneous ($o_t = 0$). -/
theorem blockErrorRate_eq_card_filter_zero {trials : Finset τ} {o : τ → ℝ}
    (ho : ∀ t ∈ trials, o t = 0 ∨ o t = 1) :
    blockErrorRate trials o =
      ((trials.filter (fun t ↦ o t = 0)).card : ℝ) / (trials.card : ℝ) := by
  unfold blockErrorRate
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rcases ho t ht with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For binary outcomes $o_t \in \{0, 1\}$, $0 \le \mathrm{BLER} \le 1$. -/
lemma blockErrorRate_mem_Icc {trials : Finset τ} {o : τ → ℝ}
    (ho : ∀ t ∈ trials, o t = 0 ∨ o t = 1) :
    blockErrorRate trials o ∈ Set.Icc (0 : ℝ) 1 := by
  rw [blockErrorRate_eq_card_filter_zero ho]
  constructor
  · positivity
  · by_cases hcard : trials.card = 0
    · simp [hcard]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- **Naive Estimator Identity** (Section V, paragraph 3):
for the naive forecaster that is always confident the decoding is correct ($s_t = 1$ for all $t$),
equation (13) (`\label{BS1}`) yields $\mathrm{BS} = \mathrm{BLER}$. -/
theorem brierScore_naive_eq_blockErrorRate {trials : Finset τ} {o : τ → ℝ}
    (ho : ∀ t ∈ trials, o t = 0 ∨ o t = 1) :
    Statistics.brierScore trials (fun _ ↦ (1 : ℝ)) o = blockErrorRate trials o := by
  rw [Statistics.brierScore_def, blockErrorRate]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rcases ho t ht with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The well-calibrated constant forecaster predicting the empirical success probability
$1 - \mathrm{BLER}$ achieves Brier score $\mathrm{BLER} \cdot (1 - \mathrm{BLER})$, which is at
most the naive estimator's Brier score $\mathrm{BLER}$. -/
theorem brierScore_constant_accuracy_le_blockErrorRate {trials : Finset τ} (htr : trials.Nonempty)
    {o : τ → ℝ} (ho : ∀ t ∈ trials, o t = 0 ∨ o t = 1) :
    Statistics.brierScore trials (fun _ ↦ 1 - blockErrorRate trials o) o =
      blockErrorRate trials o * (1 - blockErrorRate trials o) ∧
    Statistics.brierScore trials (fun _ ↦ 1 - blockErrorRate trials o) o ≤
      Statistics.brierScore trials (fun _ ↦ (1 : ℝ)) o := by
  have hcard : (trials.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htr.card_ne_zero
  have hsum_one_sub : (∑ t ∈ trials, (1 - o t)) = (trials.card : ℝ) * blockErrorRate trials o := by
    unfold blockErrorRate
    exact (mul_div_cancel₀ _ hcard).symm
  have hsq :
      (∑ t ∈ trials, (1 - blockErrorRate trials o - o t) ^ 2) =
        (trials.card : ℝ) * (blockErrorRate trials o * (1 - blockErrorRate trials o)) := by
    have hterm :
        (∑ t ∈ trials, (1 - blockErrorRate trials o - o t) ^ 2) =
          ∑ t ∈ trials,
            ((1 - o t) * (1 - 2 * blockErrorRate trials o) + (blockErrorRate trials o) ^ 2) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rcases ho t ht with h0 | h1
      · simp [h0]; ring
      · simp [h1]
    rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_one_sub, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have hbs_eq :
      Statistics.brierScore trials (fun _ ↦ 1 - blockErrorRate trials o) o =
        blockErrorRate trials o * (1 - blockErrorRate trials o) := by
    rw [Statistics.brierScore_def, hsq, mul_div_cancel_left₀ _ hcard]
  refine ⟨hbs_eq, ?_⟩
  rw [hbs_eq, brierScore_naive_eq_blockErrorRate ho]
  obtain ⟨hb0, hb1⟩ := blockErrorRate_mem_Icc ho
  nlinarith

/-- Brier Skill Ratio (BSR): the Brier score of a soft-output forecaster normalized by a reference
(e.g., lowest) BLER at the operating SNR. -/
noncomputable def brierSkillRatio (trials : Finset τ) (s o : τ → ℝ) (refBler : ℝ) : ℝ :=
  Statistics.brierScore trials s o / refBler

/-- Normalizing the naive always-confident estimator $S = 1$ by its own positive BLER yields a
Brier Skill Ratio of $1$. -/
lemma brierSkillRatio_naive_eq_one {trials : Finset τ} {o : τ → ℝ}
    (ho : ∀ t ∈ trials, o t = 0 ∨ o t = 1) (hbler : blockErrorRate trials o ≠ 0) :
    brierSkillRatio trials (fun _ ↦ (1 : ℝ)) o (blockErrorRate trials o) = 1 := by
  rw [brierSkillRatio, brierScore_naive_eq_blockErrorRate ho, div_self hbler]

end QuantizedBrierDecomposition

/-! ### Joint Intended-Domain Non-Vacuity Verification -/

section IntendedDomainVerification

/-- Concrete intended-domain verification on the length-$4$ binary single-parity-check code
`TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)` (an even linear code of dimension $k = 3$ and
block length $n = 4$):
1. `TauCeti.BinaryCode.IsEven` holds on the code, so `IsEvenCodebook` holds on its finite codeword
   set $C \subseteq \mathbb{F}_2^4$.
2. With strictly positive linear reliability slope $\beta = 1/2$ and received hard-decision vector
   $y^4 = 0$, the channel noise likelihood coincides with $\Theta(w_L(z^4))$ and sums to $1$.
3. Eq. (SO-II) (`thm_even_so`) and the Section IV Theorem 1 bound (`thm_diff_bound`) hold
   simultaneously on this code and channel configuration. -/
theorem intended_domain_even_spc4_verification :
    ∃ (C : Finset (Fin 4 → ZMod 2)) (y : Fin 4 → ZMod 2) (B : Fin 4 → ℝ) (β : ℝ) (wStar : ℕ),
      IsEvenCodebook C ∧
      0 < β ∧
      wStar ≤ 4 ∧
      (∀ i : Fin 4, B i = linearBitErrorProb β i) ∧
      (∀ z : Fin 4 → ZMod 2, noiseLikelihood B z = thetaWeight β B (logisticWeight z)) ∧
      soGrand (4 - 1) 3 1 ({0} : Finset ℕ)
        (fun _ ↦ (noiseLikelihood B 0 * parityIndicator y 0) / evenParityProb B y) 0 =
        evenSoGrand 4 3 1 ({0} : Finset ℕ)
          (fun _ ↦ noiseLikelihood B 0) (fun _ ↦ parityIndicator y 0)
          (evenParityProb B y) 0 ∧
      |orbgrandDelta B y wStar| ≤
        2 * thetaWeight β B wStar +
          |∑ w ∈ Finset.Icc (4 + 1) (4 * (4 + 1) / 2),
            thetaWeight β B w * ((evenLogisticCount w 4 : ℝ) - (oddLogisticCount w 4 : ℝ))| := by
  classical
  let LCode : TauCeti.LinearCode (ZMod 2) (Fin 4) :=
    TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)
  let C : Finset (Fin 4 → ZMod 2) := Finset.univ.filter (· ∈ LCode)
  have hEvenL : TauCeti.BinaryCode.IsEven LCode :=
    (isEven_iff_forall_wordParity_eq_zero LCode).mpr fun c hc ↦
      (mem_singleParityCheckCode_iff_wordParity_eq_zero c).mp hc
  have hEvenC : IsEvenCodebook C :=
    (isEven_iff_isEvenCodebook_filter LCode).mp hEvenL
  let B : Fin 4 → ℝ := linearBitErrorProb (1 / 2)
  have hB_le : ∀ i : Fin 4, B i ≤ 1 := by
    intro i
    dsimp [B]
    rw [linearBitErrorProb_def]
    exact le_of_lt (bitErrorProb_lt_one _)
  have hψ_ne : evenParityProb B 0 ≠ 0 := by
    rw [evenParityProb_def]
    have hpar0 : wordParity (0 : Fin 4 → ZMod 2) = 0 := by simp [wordParity_def]
    simp only [hpar0, ↓reduceIte]
    have hprod_nonneg : 0 ≤ ∏ i : Fin 4, (1 - 2 * B i) := by
      refine Finset.prod_nonneg fun i _ ↦ ?_
      have hhalf : B i ≤ 1 / 2 := by
        dsimp [B]
        rw [linearBitErrorProb_def]
        exact bitErrorProb_le_half (by positivity)
      linarith
    linarith
  refine ⟨C, 0, B, 1 / 2, 2, hEvenC, by norm_num, by omega,
    fun _ ↦ rfl, fun z ↦ noiseLikelihood_eq_thetaWeight (1 / 2) z, ?_, ?_⟩
  · refine thm_even_so 4 3 1 ({0} : Finset ℕ)
      (fun _ ↦ noiseLikelihood B 0) (fun _ ↦ parityIndicator (0 : Fin 4 → ZMod 2) 0)
      hψ_ne (parityIndicator_of_eq rfl) (fun _ _ ↦ parityIndicator_of_eq rfl)
  · exact thm_diff_bound (n := 4) (by norm_num) hB_le
      (fun z ↦ noiseLikelihood_eq_thetaWeight (1 / 2) z) 0 (by omega)

end IntendedDomainVerification

end Papers.arxiv_2503_16677
