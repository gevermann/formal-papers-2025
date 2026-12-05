module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Pérez-Casany, Ariel Duarte-López, and
   Jordi Valero, "Exploring the Zipf Distribution Through the Lens of Mixtures", arXiv:2511.11530
   (v1), https://arxiv.org/abs/2511.11530v1. Original paper copyright (c) 2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2511_11530/README.md.
-/

public import PaperLib.Probability.Distributions.MixedZTPoisson.Basic
public import Papers.arxiv_2511_11530.ZTPMixture
public import Papers.arxiv_2511_11530.ZipfAnalytic

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Cdf

/-!
# Section 4: Method-of-Moments ZTP Inversion, Empirical Frequency Tables, and Table Zipf MLE

Formalizes the method-of-moments zero-truncated Poisson (ZTP) parameter estimation procedure,
empirical frequency and ZTP rate mixing measures, empirical and theoretical MZTP CDF formulas and
regularity, mean matching, and table Zipf maximum likelihood estimation from Section 4
(`\label{section_poc}`, lines 338–380) of `template.tex`
(`arXiv:2511.11530v1`), proved under standard Lean axioms.

## Main declarations

- **Method-of-moments ZTP parameter estimation**: `Papers.arxiv_2511_11530.ztpMomentEstimate`,
  `Papers.arxiv_2511_11530.ztpMean_ztpMomentEstimate`,
  `Papers.arxiv_2511_11530.eq_ztpMomentEstimate_of_ztpMean_eq`,
  `Papers.arxiv_2511_11530.ztpMean_eq_natCast_iff`,
  `Papers.arxiv_2511_11530.existsUnique_ztpMean_eq_natCast`,
  `Papers.arxiv_2511_11530.ztpMomentEstimate_one`,
  `Papers.arxiv_2511_11530.ztpMomentEstimate_pos_of_two_le`,
  `Papers.arxiv_2511_11530.ztpMomentEstimate_strictMono`,
  `Papers.arxiv_2511_11530.ztpMomentEstimate_eq_zero_iff`,
  `Papers.arxiv_2511_11530.pairwise_lt_map_ztpMomentEstimate`.
- **Empirical frequency and ZTP mixing measures and CDFs**:
  `Papers.arxiv_2511_11530.tableFreqCount`,
  `Papers.arxiv_2511_11530.empiricalFreqMeasure`,
  `Papers.arxiv_2511_11530.empiricalZtpLambdaMeasure`,
  `Papers.arxiv_2511_11530.isProbabilityMeasure_empiricalFreqMeasure`,
  `Papers.arxiv_2511_11530.isProbabilityMeasure_empiricalZtpLambdaMeasure`,
  `Papers.arxiv_2511_11530.empiricalFreqMeasure_real_singleton`,
  `Papers.arxiv_2511_11530.empiricalZtpLambdaMeasure_singleton_zero`,
  `Papers.arxiv_2511_11530.cdf_map_empiricalZtpLambdaMeasure_zero`,
  `Papers.arxiv_2511_11530.cdf_map_empiricalZtpLambdaMeasure_of_lt_zero`,
  `Papers.arxiv_2511_11530.cdf_map_empiricalZtpLambdaMeasure_eq`,
  `Papers.arxiv_2511_11530.cdf_map_empiricalZtpLambdaMeasure_eq_div`,
  `Papers.arxiv_2511_11530.continuous_cdf_map_zipfZTPMixMeasure`,
  `Papers.arxiv_2511_11530.strictMonoOn_cdf_map_zipfZTPMixMeasure`,
  `Papers.arxiv_2511_11530.integrable_empiricalFreqMeasure`,
  `Papers.arxiv_2511_11530.integral_empiricalFreqMeasure`,
  `Papers.arxiv_2511_11530.integrable_natCast_mixedZTPoissonMeasure_empiricalZtpLambdaMeasure`,
  `Papers.arxiv_2511_11530.integral_natCast_mixedZTPoissonMeasure_empiricalZtpLambdaMeasure`.
- **Table Zipf MLE log-likelihood and unique existence**:
  `Papers.arxiv_2511_11530.tableAvgLogLikelihood`,
  `Papers.arxiv_2511_11530.tableAvgLogLikelihood_def`,
  `Papers.arxiv_2511_11530.tableAvgLogLikelihood_eq_integral_log_pmf`,
  `Papers.arxiv_2511_11530.hasDerivAt_tableAvgLogLikelihood`,
  `Papers.arxiv_2511_11530.deriv_tableAvgLogLikelihood_eq_zero_iff`,
  `Papers.arxiv_2511_11530.strictConcaveOn_tableAvgLogLikelihood`,
  `Papers.arxiv_2511_11530.integral_log_empiricalFreqMeasure_pos_of_mem`,
  `Papers.arxiv_2511_11530.existsUnique_table_zipf_mle`,
  `Papers.arxiv_2511_11530.table_zipf_mle_two_row_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_11530

/-! ### Private list-measure helpers -/

private lemma list_sum_measure_apply {α : Type*} [MeasurableSpace α]
    (L : List (Measure α)) (s : Set α) :
    L.sum s = (L.map fun μ ↦ μ s).sum := by
  induction L with
  | nil => simp
  | cons μ rest ih => simp [ih]

private lemma unnorm_freqMeasure_apply (counts : List (ℕ × ℕ)) (s : Set ℕ) :
    (counts.map fun p ↦ (p.2 : ℝ≥0∞) • Measure.dirac p.1).sum s =
      (counts.map fun p ↦ s.indicator (fun _ ↦ (p.2 : ℝ≥0∞)) p.1).sum := by
  rw [list_sum_measure_apply, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  by_cases hp : p.1 ∈ s <;> simp [hp]

private lemma integrable_unnorm_freqMeasure (counts : List (ℕ × ℕ)) (f : ℕ → ℝ) :
    Integrable f (counts.map fun p ↦ (p.2 : ℝ≥0∞) • Measure.dirac p.1).sum := by
  induction counts with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((integrable_dirac (by simp)).smul_measure (ENNReal.natCast_ne_top p.2)).add_measure ih

private lemma integral_unnorm_freqMeasure (counts : List (ℕ × ℕ)) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂(counts.map fun p ↦ (p.2 : ℝ≥0∞) • Measure.dirac p.1).sum =
      (counts.map fun p ↦ (p.2 : ℝ) * f p.1).sum := by
  induction counts with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp : Integrable f ((p.2 : ℝ≥0∞) • Measure.dirac p.1) :=
      (integrable_dirac (by simp)).smul_measure (ENNReal.natCast_ne_top p.2)
    rw [integral_add_measure hp (integrable_unnorm_freqMeasure rest f), ih]
    simp only [integral_smul_measure, ENNReal.toReal_natCast, integral_dirac, smul_eq_mul]

/-! ### Method-of-moments ZTP parameter estimation -/

/-- Method-of-moments ZTP rate estimate associated with observed positive integer frequency `i`,
defined as the unique `r : ℝ≥0` satisfying `ztpMean (r : ℝ) = (i : ℝ)` when `1 ≤ i`. -/
def ztpMomentEstimate (i : ℕ) : ℝ≥0 := ztpMeanInv (i : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2511_11530.ztpMomentEstimate`. -/
lemma ztpMomentEstimate_def (i : ℕ) : ztpMomentEstimate i = ztpMeanInv (i : ℝ) := rfl

/-- For every positive observed frequency `1 ≤ i`, the ZTP mean at `ztpMomentEstimate i` equals
`(i : ℝ)`. -/
theorem ztpMean_ztpMomentEstimate {i : ℕ} (hi : 1 ≤ i) :
    ztpMean (ztpMomentEstimate i : ℝ) = (i : ℝ) :=
  ztpMeanInv_spec (by exact_mod_cast hi)

/-- Uniqueness of the method-of-moments ZTP rate estimate: any `r : ℝ≥0` with
`ztpMean (r : ℝ) = (i : ℝ)` must equal `ztpMomentEstimate i`. -/
theorem eq_ztpMomentEstimate_of_ztpMean_eq {i : ℕ} {r : ℝ≥0}
    (h : ztpMean (r : ℝ) = (i : ℝ)) : r = ztpMomentEstimate i :=
  (ztpMeanInv_eq h).symm

/-- Characterization of the ZTP method-of-moments equation `ztpMean (r : ℝ) = (i : ℝ)` for
`1 ≤ i`. -/
@[simp]
theorem ztpMean_eq_natCast_iff {i : ℕ} (hi : 1 ≤ i) (r : ℝ≥0) :
    ztpMean (r : ℝ) = (i : ℝ) ↔ r = ztpMomentEstimate i :=
  ⟨eq_ztpMomentEstimate_of_ztpMean_eq, fun hr ↦ hr ▸ ztpMean_ztpMomentEstimate hi⟩

/-- Existence and uniqueness of a `ℝ≥0` solution to the ZTP method-of-moments equation for every
positive observed frequency `1 ≤ i`. -/
theorem existsUnique_ztpMean_eq_natCast {i : ℕ} (hi : 1 ≤ i) :
    ∃! r : ℝ≥0, ztpMean (r : ℝ) = (i : ℝ) :=
  ⟨ztpMomentEstimate i, ztpMean_ztpMomentEstimate hi,
    fun _ hr ↦ eq_ztpMomentEstimate_of_ztpMean_eq hr⟩

/-- Words occurring with frequency `1` have ZTP method-of-moments estimate `0`. -/
@[simp]
theorem ztpMomentEstimate_one : ztpMomentEstimate 1 = 0 := by
  simp [ztpMomentEstimate_def]

/-- Every observed frequency `2 ≤ i` yields a strictly positive ZTP rate estimate. -/
theorem ztpMomentEstimate_pos_of_two_le {i : ℕ} (hi : 2 ≤ i) :
    0 < ztpMomentEstimate i := by
  rw [ztpMomentEstimate_def, ztpMeanInv_pos_iff (by exact_mod_cast (by omega : 1 ≤ i))]
  exact_mod_cast (by omega : 1 < i)

/-- On positive frequencies `1 ≤ i < j`, the ZTP method-of-moments estimate is strictly
increasing. -/
theorem ztpMomentEstimate_strictMono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    ztpMomentEstimate i < ztpMomentEstimate j :=
  ztpMeanInv_strictMonoOn (Set.mem_Ici.mpr (by exact_mod_cast hi))
    (Set.mem_Ici.mpr (by exact_mod_cast (hi.trans hij.le))) (by exact_mod_cast hij)

/-- Among positive frequencies `1 ≤ i`, the ZTP rate estimate vanishes if and only if `i = 1`. -/
theorem ztpMomentEstimate_eq_zero_iff {i : ℕ} (hi : 1 ≤ i) :
    ztpMomentEstimate i = 0 ↔ i = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact ztpMomentEstimate_one⟩
  by_contra hne
  exact (ztpMomentEstimate_pos_of_two_le (by omega : 2 ≤ i)).ne' h

/-- Along any table whose observed frequencies are at least `1` and strictly increasing, the
associated ZTP method-of-moments rate estimates are strictly increasing. -/
theorem pairwise_lt_map_ztpMomentEstimate {counts : List (ℕ × ℕ)}
    (hfreq : ∀ p ∈ counts, 1 ≤ p.1)
    (hinc : (counts.map Prod.fst).Pairwise (· < ·)) :
    (counts.map fun p ↦ ztpMomentEstimate p.1).Pairwise (· < ·) := by
  rw [show (counts.map fun p ↦ ztpMomentEstimate p.1) =
      (counts.map Prod.fst).map ztpMomentEstimate by simp [List.map_map, Function.comp_def],
    List.pairwise_map]
  refine hinc.imp_of_mem fun {a b} ha _ hab ↦ ?_
  rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
  exact ztpMomentEstimate_strictMono (hfreq p hp) hab

/-! ### Empirical frequency and mixing measures from frequency-of-frequencies tables -/

/-- Total word count associated with observed frequency `i` in a frequency-of-frequencies table
`counts` of `(frequency, wordCount)` pairs. -/
def tableFreqCount (counts : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  ((counts.filter fun p ↦ p.1 == i).map Prod.snd).sum

/-- Definitional unfolding of `Papers.arxiv_2511_11530.tableFreqCount`. -/
lemma tableFreqCount_def (counts : List (ℕ × ℕ)) (i : ℕ) :
    tableFreqCount counts i = ((counts.filter fun p ↦ p.1 == i).map Prod.snd).sum := rfl

/-- Normalized empirical distribution over observed word frequencies determined by a finite
frequency-of-frequencies table `counts` of `(frequency, wordCount)` pairs. -/
def empiricalFreqMeasure (counts : List (ℕ × ℕ)) : Measure ℕ :=
  (((counts.map Prod.snd).sum : ℝ≥0∞)⁻¹) •
    (counts.map fun p ↦ (p.2 : ℝ≥0∞) • Measure.dirac p.1).sum

/-- Definitional unfolding of `Papers.arxiv_2511_11530.empiricalFreqMeasure`. -/
lemma empiricalFreqMeasure_def (counts : List (ℕ × ℕ)) :
    empiricalFreqMeasure counts =
      (((counts.map Prod.snd).sum : ℝ≥0∞)⁻¹) •
        (counts.map fun p ↦ (p.2 : ℝ≥0∞) • Measure.dirac p.1).sum := rfl

/-- Empirical mixing measure on `ℝ≥0` obtained by pushing `empiricalFreqMeasure counts` forward
along `ztpMomentEstimate`. -/
def empiricalZtpLambdaMeasure (counts : List (ℕ × ℕ)) : Measure ℝ≥0 :=
  (empiricalFreqMeasure counts).map ztpMomentEstimate

/-- Definitional unfolding of `Papers.arxiv_2511_11530.empiricalZtpLambdaMeasure`. -/
lemma empiricalZtpLambdaMeasure_def (counts : List (ℕ × ℕ)) :
    empiricalZtpLambdaMeasure counts = (empiricalFreqMeasure counts).map ztpMomentEstimate := rfl

private lemma unnorm_freqMeasure_univ (counts : List (ℕ × ℕ)) :
    (counts.map fun p ↦ (p.2 : ℝ≥0∞) • Measure.dirac p.1).sum Set.univ =
      ((counts.map Prod.snd).sum : ℝ≥0∞) := by
  rw [unnorm_freqMeasure_apply]
  induction counts with
  | nil => simp
  | cons p rest ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      Nat.cast_add, ih, Set.indicator_of_mem (Set.mem_univ _)]

private lemma unnorm_freqMeasure_singleton (counts : List (ℕ × ℕ)) (i : ℕ) :
    (counts.map fun p ↦ (p.2 : ℝ≥0∞) • Measure.dirac p.1).sum {i} =
      (tableFreqCount counts i : ℝ≥0∞) := by
  rw [unnorm_freqMeasure_apply, tableFreqCount_def]
  induction counts with
  | nil => simp
  | cons p rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : p.1 = i
    · subst h; simp [Set.indicator_of_mem]
    · simp [h, Set.indicator_of_notMem]

/-- Every empirical frequency measure is finite. -/
instance isFiniteMeasure_empiricalFreqMeasure (counts : List (ℕ × ℕ)) :
    IsFiniteMeasure (empiricalFreqMeasure counts) := by
  refine ⟨?_⟩
  rw [empiricalFreqMeasure_def, _root_.smul_apply, smul_eq_mul, unnorm_freqMeasure_univ]
  by_cases h0 : (counts.map Prod.snd).sum = 0
  · simp [h0]
  · rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr h0) (ENNReal.natCast_ne_top _)]
    exact ENNReal.one_lt_top

/-- Every empirical ZTP rate mixing measure is finite. -/
instance isFiniteMeasure_empiricalZtpLambdaMeasure (counts : List (ℕ × ℕ)) :
    IsFiniteMeasure (empiricalZtpLambdaMeasure counts) := by
  rw [empiricalZtpLambdaMeasure_def]
  infer_instance

/-- When the total word count `(counts.map Prod.snd).sum` is positive, `empiricalFreqMeasure counts`
is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_empiricalFreqMeasure {counts : List (ℕ × ℕ)}
    (hpos : 0 < (counts.map Prod.snd).sum) :
    IsProbabilityMeasure (empiricalFreqMeasure counts) := by
  refine ⟨?_⟩
  rw [empiricalFreqMeasure_def, _root_.smul_apply, smul_eq_mul, unnorm_freqMeasure_univ]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- When the total word count `(counts.map Prod.snd).sum` is positive,
`empiricalZtpLambdaMeasure counts` is a probability measure on `ℝ≥0`. -/
theorem isProbabilityMeasure_empiricalZtpLambdaMeasure {counts : List (ℕ × ℕ)}
    (hpos : 0 < (counts.map Prod.snd).sum) :
    IsProbabilityMeasure (empiricalZtpLambdaMeasure counts) := by
  let _ := isProbabilityMeasure_empiricalFreqMeasure hpos
  refine ⟨?_⟩
  rw [empiricalZtpLambdaMeasure_def, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Singleton real mass of `empiricalFreqMeasure counts` at frequency `i`. -/
theorem empiricalFreqMeasure_real_singleton (counts : List (ℕ × ℕ)) (i : ℕ) :
    (empiricalFreqMeasure counts).real {i} =
      (tableFreqCount counts i : ℝ) / ((counts.map Prod.snd).sum : ℝ) := by
  rw [measureReal_def, empiricalFreqMeasure_def, _root_.smul_apply, smul_eq_mul,
    unnorm_freqMeasure_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_inv_mul]

private lemma empiricalFreqMeasure_apply_zero_of_ge_one {counts : List (ℕ × ℕ)}
    (hfreq : ∀ p ∈ counts, 1 ≤ p.1) :
    empiricalFreqMeasure counts {0} = 0 := by
  rw [empiricalFreqMeasure_def, _root_.smul_apply, smul_eq_mul, unnorm_freqMeasure_apply]
  have hzero :
      (counts.map fun p ↦ ({0} : Set ℕ).indicator (fun _ ↦ (p.2 : ℝ≥0∞)) p.1).sum = 0 := by
    induction counts with
    | nil => simp
    | cons p rest ih =>
      have hp1 : p.1 ≠ 0 := by have := hfreq p List.mem_cons_self; omega
      rw [List.map_cons, List.sum_cons, Set.indicator_of_notMem (by simp [hp1]), zero_add,
        ih fun q hq ↦ hfreq q (List.mem_cons_of_mem p hq)]
  rw [hzero, mul_zero]

/-- Whenever all tabulated frequencies satisfy `1 ≤ p.1`, the empirical ZTP rate measure places at
`λ = 0` the exact empirical probability mass of words occurring once (`i = 1`). -/
theorem empiricalZtpLambdaMeasure_singleton_zero {counts : List (ℕ × ℕ)}
    (hfreq : ∀ p ∈ counts, 1 ≤ p.1) :
    (empiricalZtpLambdaMeasure counts).real {0} = (empiricalFreqMeasure counts).real {1} := by
  rw [measureReal_def, measureReal_def, empiricalZtpLambdaMeasure_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
  congr 1
  rw [empiricalFreqMeasure_def, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [unnorm_freqMeasure_apply, unnorm_freqMeasure_apply]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  have hp1 : 1 ≤ p.1 := hfreq p hp
  have hiff : p.1 ∈ ztpMomentEstimate ⁻¹' {0} ↔ p.1 ∈ ({1} : Set ℕ) := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ztpMomentEstimate_eq_zero_iff hp1]
  by_cases h1 : p.1 ∈ ({1} : Set ℕ)
  · simp [hiff.mpr h1, h1]
  · simp [mt hiff.mp h1, h1]

/-- For any positive-frequency table with positive total word count, the empirical CDF of the
estimated ZTP rates evaluated at `0` equals the empirical proportion of words appearing once. -/
theorem cdf_map_empiricalZtpLambdaMeasure_zero {counts : List (ℕ × ℕ)}
    (hfreq : ∀ p ∈ counts, 1 ≤ p.1) (hpos : 0 < (counts.map Prod.snd).sum) :
    cdf ((empiricalZtpLambdaMeasure counts).map NNReal.toReal) 0 =
      (empiricalFreqMeasure counts).real {1} := by
  let _ := isProbabilityMeasure_empiricalZtpLambdaMeasure hpos
  let _ : IsProbabilityMeasure ((empiricalZtpLambdaMeasure counts).map NNReal.toReal) := ⟨by
    rw [Measure.map_apply NNReal.continuous_coe.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hpre : NNReal.toReal ⁻¹' Set.Iic (0 : ℝ) = ({0} : Set ℝ≥0) := by
    ext r
    exact ⟨fun hr ↦ NNReal.coe_eq_zero.mp (le_antisymm hr r.coe_nonneg),
      fun hr ↦ by rw [Set.mem_singleton_iff.mp hr]; simp⟩
  rw [cdf_eq_real, map_measureReal_apply NNReal.continuous_coe.measurable measurableSet_Iic,
    hpre, empiricalZtpLambdaMeasure_singleton_zero hfreq]

/-- Below `0`, the empirical CDF of the estimated ZTP rates vanishes. -/
theorem cdf_map_empiricalZtpLambdaMeasure_of_lt_zero {counts : List (ℕ × ℕ)}
    (hpos : 0 < (counts.map Prod.snd).sum) {x : ℝ} (hx : x < 0) :
    cdf ((empiricalZtpLambdaMeasure counts).map NNReal.toReal) x = 0 := by
  let _ := isProbabilityMeasure_empiricalZtpLambdaMeasure hpos
  let _ : IsProbabilityMeasure ((empiricalZtpLambdaMeasure counts).map NNReal.toReal) := ⟨by
    rw [Measure.map_apply NNReal.continuous_coe.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hpre : NNReal.toReal ⁻¹' Set.Iic x = (∅ : Set ℝ≥0) := by
    ext r
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
    linarith [r.coe_nonneg]
  rw [cdf_eq_real, map_measureReal_apply NNReal.continuous_coe.measurable measurableSet_Iic,
    hpre, measureReal_empty]

private lemma unnorm_freqMeasure_filter (counts : List (ℕ × ℕ)) (p : ℕ → Bool) :
    (counts.map fun q ↦ (q.2 : ℝ≥0∞) • Measure.dirac q.1).sum {k : ℕ | p k} =
      (((counts.filter fun q ↦ p q.1).map Prod.snd).sum : ℝ≥0∞) := by
  rw [unnorm_freqMeasure_apply]
  induction counts with
  | nil => simp
  | cons q rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases hq : p q.1 <;> simp [hq, Nat.cast_add]

/-- For any table with positive total word count, the empirical CDF of the estimated ZTP rates
at `x : ℝ` equals the empirical frequency mass of `{k : ℕ | (ztpMomentEstimate k : ℝ) ≤ x}`. -/
theorem cdf_map_empiricalZtpLambdaMeasure_eq {counts : List (ℕ × ℕ)}
    (hpos : 0 < (counts.map Prod.snd).sum) (x : ℝ) :
    cdf ((empiricalZtpLambdaMeasure counts).map NNReal.toReal) x =
      (empiricalFreqMeasure counts).real {k : ℕ | (ztpMomentEstimate k : ℝ) ≤ x} := by
  have hprob : IsProbabilityMeasure (empiricalFreqMeasure counts) :=
    isProbabilityMeasure_empiricalFreqMeasure hpos
  rw [empiricalZtpLambdaMeasure_def,
    Measure.map_map NNReal.continuous_coe.measurable Measurable.of_discrete,
    Measure.cdf_map (empiricalFreqMeasure counts) (NNReal.toReal ∘ ztpMomentEstimate)
      Measurable.of_discrete.aemeasurable x]
  rfl

/-- Filtered word-count ratio formula for the empirical CDF of the estimated ZTP rates at
`x : ℝ`. -/
theorem cdf_map_empiricalZtpLambdaMeasure_eq_div {counts : List (ℕ × ℕ)}
    (hpos : 0 < (counts.map Prod.snd).sum) (x : ℝ) :
    cdf ((empiricalZtpLambdaMeasure counts).map NNReal.toReal) x =
      (((counts.filter fun p ↦ decide ((ztpMomentEstimate p.1 : ℝ) ≤ x)).map
        Prod.snd).sum : ℝ) / ((counts.map Prod.snd).sum : ℝ) := by
  rw [cdf_map_empiricalZtpLambdaMeasure_eq hpos x, measureReal_def, empiricalFreqMeasure_def,
    _root_.smul_apply, smul_eq_mul]
  have hset : {k : ℕ | (ztpMomentEstimate k : ℝ) ≤ x} =
      {k : ℕ | decide ((ztpMomentEstimate k : ℝ) ≤ x)} := by
    ext k
    simp
  rw [hset, unnorm_freqMeasure_filter, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

private lemma isProbabilityMeasure_map_toReal (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map NNReal.toReal) :=
  ⟨by
    rw [Measure.map_apply NNReal.continuous_coe.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

/-- For `1 < α`, the theoretical MZTP mixing CDF `cdf ((zipfZTPMixMeasure α).map NNReal.toReal)`
is continuous on all of `ℝ`. -/
theorem continuous_cdf_map_zipfZTPMixMeasure {α : ℝ} (hα : 1 < α) :
    Continuous (cdf ((zipfZTPMixMeasure α).map NNReal.toReal)) := by
  have hprob : IsProbabilityMeasure (zipfZTPMixMeasure α) :=
    isProbabilityMeasure_zipfZTPMixMeasure hα
  have hprob_map : IsProbabilityMeasure ((zipfZTPMixMeasure α).map NNReal.toReal) :=
    isProbabilityMeasure_map_toReal (zipfZTPMixMeasure α)
  have hnull : NullSingletonClass ((zipfZTPMixMeasure α).map NNReal.toReal) :=
    ⟨fun x ↦ zipfZTPMixMeasure_map_singleton α x⟩
  exact Measure.continuous_cdf_of_noAtoms ((zipfZTPMixMeasure α).map NNReal.toReal)

/-- For `1 < α`, the theoretical MZTP mixing CDF `cdf ((zipfZTPMixMeasure α).map NNReal.toReal)`
is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cdf_map_zipfZTPMixMeasure {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (cdf ((zipfZTPMixMeasure α).map NNReal.toReal)) (Set.Ici (0 : ℝ)) := by
  have hprob : IsProbabilityMeasure (zipfZTPMixMeasure α) :=
    isProbabilityMeasure_zipfZTPMixMeasure hα
  have hprob_map : IsProbabilityMeasure ((zipfZTPMixMeasure α).map NNReal.toReal) :=
    isProbabilityMeasure_map_toReal (zipfZTPMixMeasure α)
  intro a ha b hb hab
  rw [← Measure.measure_Ioc_pos_iff_cdf_lt]
  exact lt_of_lt_of_le (zipfZTPMixMeasure_Ioo_pos hα (Set.mem_Ici.mp ha) hab)
    (measure_mono Set.Ioo_subset_Ioc_self)

private lemma unnorm_freqMeasure_eq_zero_of_sum_eq_zero {counts : List (ℕ × ℕ)}
    (h0 : (counts.map Prod.snd).sum = 0) :
    (counts.map fun p ↦ (p.2 : ℝ≥0∞) • Measure.dirac p.1).sum = 0 := by
  induction counts with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h0 ⊢
    rw [h0.1, Nat.cast_zero, zero_smul, zero_add, ih h0.2]

/-- Every real-valued function on `ℕ` is integrable under `empiricalFreqMeasure counts`. -/
theorem integrable_empiricalFreqMeasure (counts : List (ℕ × ℕ)) (f : ℕ → ℝ) :
    Integrable f (empiricalFreqMeasure counts) := by
  rw [empiricalFreqMeasure_def]
  by_cases h0 : (counts.map Prod.snd).sum = 0
  · rw [unnorm_freqMeasure_eq_zero_of_sum_eq_zero h0, smul_zero]
    exact integrable_zero_measure
  · exact (integrable_unnorm_freqMeasure counts f).smul_measure
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr h0))

/-- Exact formula for the expectation of any `f : ℕ → ℝ` under `empiricalFreqMeasure counts`. -/
theorem integral_empiricalFreqMeasure (counts : List (ℕ × ℕ)) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂empiricalFreqMeasure counts =
      (counts.map fun p ↦ (p.2 : ℝ) * f p.1).sum / ((counts.map Prod.snd).sum : ℝ) := by
  rw [empiricalFreqMeasure_def, integral_smul_measure, integral_unnorm_freqMeasure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]

/-- The natural-number count variable has finite expectation under the empirical MZTP mixture
`mixedZTPoissonMeasure (empiricalZtpLambdaMeasure counts)`. -/
theorem integrable_natCast_mixedZTPoissonMeasure_empiricalZtpLambdaMeasure
    (counts : List (ℕ × ℕ)) :
    Integrable (fun k : ℕ ↦ (k : ℝ))
      (mixedZTPoissonMeasure (empiricalZtpLambdaMeasure counts)) := by
  rw [integrable_natCast_mixedZTPoissonMeasure_iff, empiricalZtpLambdaMeasure_def,
    integrable_map_measure (g := fun r : ℝ≥0 ↦ ztpMean (r : ℝ))
      (measurable_ztpMean.comp NNReal.continuous_coe.measurable).aestronglyMeasurable
      Measurable.of_discrete.aemeasurable]
  exact integrable_empiricalFreqMeasure counts _

/-- **Mean-matching property of the empirical MZTP model**: whenever all observed frequencies
satisfy `1 ≤ p.1`, the expected count under
`mixedZTPoissonMeasure (empiricalZtpLambdaMeasure counts)` equals the empirical mean word frequency
`∫ k, (k : ℝ) ∂empiricalFreqMeasure counts`. -/
theorem integral_natCast_mixedZTPoissonMeasure_empiricalZtpLambdaMeasure {counts : List (ℕ × ℕ)}
    (hfreq : ∀ p ∈ counts, 1 ≤ p.1) :
    ∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure (empiricalZtpLambdaMeasure counts) =
      ∫ k : ℕ, (k : ℝ) ∂empiricalFreqMeasure counts := by
  rw [integral_natCast_mixedZTPoissonMeasure, empiricalZtpLambdaMeasure_def]
  refine (integral_map (μ := empiricalFreqMeasure counts) (φ := ztpMomentEstimate)
    Measurable.of_discrete.aemeasurable
    (measurable_ztpMean.comp NNReal.continuous_coe.measurable).aestronglyMeasurable).trans ?_
  refine integral_congr_ae ?_
  have hzero : empiricalFreqMeasure counts {0} = 0 :=
    empiricalFreqMeasure_apply_zero_of_ge_one hfreq
  have hae : ∀ᵐ k : ℕ ∂empiricalFreqMeasure counts, 1 ≤ k := by
    rw [ae_iff]
    convert hzero using 2
    ext k
    simp [Nat.one_le_iff_ne_zero]
  exact hae.mono fun k hk ↦ ztpMean_ztpMomentEstimate hk

/-! ### Table Zipf MLE log-likelihood and unique MLE existence -/

/-- Average Zipf log-likelihood of a frequency-of-frequencies table `counts` at exponent `α`:
`-α * (∫ k : ℕ, Real.log (k : ℝ) ∂empiricalFreqMeasure counts) - Real.log (riemannZeta α).re`. -/
def tableAvgLogLikelihood (counts : List (ℕ × ℕ)) (α : ℝ) : ℝ :=
  -α * (∫ k : ℕ, Real.log (k : ℝ) ∂empiricalFreqMeasure counts) - Real.log (riemannZeta α).re

/-- Definitional unfolding of `Papers.arxiv_2511_11530.tableAvgLogLikelihood`. -/
lemma tableAvgLogLikelihood_def (counts : List (ℕ × ℕ)) (α : ℝ) :
    tableAvgLogLikelihood counts α =
      -α * (∫ k : ℕ, Real.log (k : ℝ) ∂empiricalFreqMeasure counts) -
        Real.log (riemannZeta α).re :=
  rfl

/-- For `1 < α`, on any positive-frequency table `counts` with positive total word count,
`tableAvgLogLikelihood counts α` equals the empirical expectation
`∫ k : ℕ, Real.log ((zipfMeasure α).real {k}) ∂empiricalFreqMeasure counts`. -/
theorem tableAvgLogLikelihood_eq_integral_log_pmf (counts : List (ℕ × ℕ)) {α : ℝ} (hα : 1 < α)
    (hfreq : ∀ p ∈ counts, 1 ≤ p.1) (hpos : 0 < (counts.map Prod.snd).sum) :
    tableAvgLogLikelihood counts α =
      ∫ k : ℕ, Real.log ((zipfMeasure α).real {k}) ∂empiricalFreqMeasure counts := by
  have hprob : IsProbabilityMeasure (empiricalFreqMeasure counts) :=
    isProbabilityMeasure_empiricalFreqMeasure hpos
  have hzero : empiricalFreqMeasure counts {0} = 0 :=
    empiricalFreqMeasure_apply_zero_of_ge_one hfreq
  have hae : ∀ᵐ k : ℕ ∂empiricalFreqMeasure counts, 1 ≤ k := by
    rw [ae_iff]
    convert hzero using 2
    ext k
    simp [Nat.one_le_iff_ne_zero]
  have hcongr :
      (fun k : ℕ ↦ Real.log ((zipfMeasure α).real {k})) =ᵐ[empiricalFreqMeasure counts]
        fun k : ℕ ↦ -α * Real.log (k : ℝ) - Real.log (riemannZeta α).re :=
    hae.mono fun k hk ↦ zipf_log_pmf_eq hα hk
  rw [integral_congr_ae hcongr,
    integral_sub ((integrable_empiricalFreqMeasure counts _).const_mul (-α))
      (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul,
    tableAvgLogLikelihood_def]

/-- For `1 < α`, `tableAvgLogLikelihood counts` has derivative
`∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α -
  ∫ k : ℕ, Real.log (k : ℝ) ∂empiricalFreqMeasure counts` at `α`. -/
theorem hasDerivAt_tableAvgLogLikelihood (counts : List (ℕ × ℕ)) {α : ℝ} (hα : 1 < α) :
    HasDerivAt (tableAvgLogLikelihood counts)
      (∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α -
        ∫ k : ℕ, Real.log (k : ℝ) ∂empiricalFreqMeasure counts)
      α := by
  have h0 := hasDerivAt_zipfAvgLogLikelihood (Fin.elim0 : Fin 0 → ℕ) hα
  have hfn0 : zipfAvgLogLikelihood (Fin.elim0 : Fin 0 → ℕ) =
      fun t : ℝ ↦ -Real.log (riemannZeta t).re := by
    ext t
    simp [zipfAvgLogLikelihood_def]
  have hd0 : (∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α -
      ((0 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 0, Real.log ((Fin.elim0 i : ℕ) : ℝ)) =
      ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α := by
    simp
  rw [hfn0, hd0] at h0
  let c : ℝ := ∫ k : ℕ, Real.log (k : ℝ) ∂empiricalFreqMeasure counts
  have hlin : HasDerivAt (fun t : ℝ ↦ -t * c) (-c) α := by
    simpa [c] using ((hasDerivAt_id α).neg).mul_const c
  refine ((hlin.add h0).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [tableAvgLogLikelihood_def, c, sub_eq_add_neg]
  · simp [c, sub_eq_add_neg, add_comm]

/-- Score equation for `tableAvgLogLikelihood counts`: for `1 < α`, the derivative vanishes at
`α` if and only if the Zipf log-moment equals the empirical table log-mean. -/
theorem deriv_tableAvgLogLikelihood_eq_zero_iff (counts : List (ℕ × ℕ)) {α : ℝ} (hα : 1 < α) :
    deriv (tableAvgLogLikelihood counts) α = 0 ↔
      ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α =
        ∫ k : ℕ, Real.log (k : ℝ) ∂empiricalFreqMeasure counts := by
  rw [(hasDerivAt_tableAvgLogLikelihood counts hα).deriv, sub_eq_zero]

/-- Strict concavity of `tableAvgLogLikelihood counts` on `(1, ∞)`. -/
theorem strictConcaveOn_tableAvgLogLikelihood (counts : List (ℕ × ℕ)) :
    StrictConcaveOn ℝ (Set.Ioi (1 : ℝ)) (tableAvgLogLikelihood counts) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (1 : ℝ)) ?_ ?_
  · intro α hα
    exact (hasDerivAt_tableAvgLogLikelihood counts hα).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro α₁ hα₁ α₂ hα₂ hlt
    rw [(hasDerivAt_tableAvgLogLikelihood counts hα₁).deriv,
      (hasDerivAt_tableAvgLogLikelihood counts hα₂).deriv]
    exact sub_lt_sub_right (integral_log_zipfMeasure_strictAntiOn hα₁ hα₂ hlt) _

private lemma strictMax_of_deriv_tableAvgLogLikelihood_eq_zero (counts : List (ℕ × ℕ))
    {α : ℝ} (hα : 1 < α) (hderiv : deriv (tableAvgLogLikelihood counts) α = 0) :
    ∀ β : ℝ, 1 < β → β ≠ α →
      tableAvgLogLikelihood counts β < tableAvgLogLikelihood counts α := by
  have hconc := strictConcaveOn_tableAvgLogLikelihood counts
  have hdiff : DifferentiableAt ℝ (tableAvgLogLikelihood counts) α :=
    (hasDerivAt_tableAvgLogLikelihood counts hα).differentiableAt
  intro β hβ hne
  rcases lt_or_gt_of_ne hne with hβα | hαβ
  · have hsl := hconc.deriv_lt_slope hβ hα hβα hdiff
    rw [hderiv, slope_def_field, lt_div_iff₀ (sub_pos.mpr hβα), zero_mul, sub_pos] at hsl
    exact hsl
  · have hsl := hconc.slope_lt_deriv hα hβ hαβ hdiff
    rw [hderiv, slope_def_field, div_lt_iff₀ (sub_pos.mpr hαβ), zero_mul, sub_lt_zero] at hsl
    exact hsl

/-- Sufficient condition for positivity of the empirical log-mean: if the total word count is
positive and some row `p ∈ counts` has observed frequency `2 ≤ p.1` and positive word count
`0 < p.2`, then `0 < ∫ k : ℕ, Real.log (k : ℝ) ∂empiricalFreqMeasure counts`. -/
theorem integral_log_empiricalFreqMeasure_pos_of_mem {counts : List (ℕ × ℕ)}
    (hpos : 0 < (counts.map Prod.snd).sum) {p : ℕ × ℕ} (hp : p ∈ counts)
    (hp1 : 2 ≤ p.1) (hp2 : 0 < p.2) :
    0 < ∫ k : ℕ, Real.log (k : ℝ) ∂empiricalFreqMeasure counts := by
  rw [integral_empiricalFreqMeasure]
  have hden : (0 : ℝ) < ((counts.map Prod.snd).sum : ℝ) := Nat.cast_pos.mpr hpos
  refine div_pos ?_ hden
  have hmem : (p.2 : ℝ) * Real.log (p.1 : ℝ) ∈
      counts.map fun q ↦ (q.2 : ℝ) * Real.log (q.1 : ℝ) :=
    List.mem_map_of_mem hp
  have hterm_pos : 0 < (p.2 : ℝ) * Real.log (p.1 : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hp2) (Real.log_pos (by exact_mod_cast (by omega : 1 < p.1)))
  have hle : (p.2 : ℝ) * Real.log (p.1 : ℝ) ≤
      (counts.map fun q ↦ (q.2 : ℝ) * Real.log (q.1 : ℝ)).sum := by
    refine List.single_le_sum (fun x hx ↦ ?_) _ hmem
    rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
    exact mul_nonneg (Nat.cast_nonneg q.2) (Real.log_natCast_nonneg q.1)
  exact hterm_pos.trans_le hle

/-- Existence and uniqueness of the Zipf maximum likelihood estimator on `(1, ∞)` for any
frequency-of-frequencies table `counts` with strictly positive empirical log-mean: there exists a
unique `1 < α` solving the score equation `deriv (tableAvgLogLikelihood counts) α = 0`, and it
strictly maximizes `tableAvgLogLikelihood counts` over all `β > 1`. -/
theorem existsUnique_table_zipf_mle {counts : List (ℕ × ℕ)}
    (hpos : 0 < ∫ k : ℕ, Real.log (k : ℝ) ∂empiricalFreqMeasure counts) :
    ∃! α : ℝ, 1 < α ∧ deriv (tableAvgLogLikelihood counts) α = 0 ∧
      ∀ β : ℝ, 1 < β → β ≠ α →
        tableAvgLogLikelihood counts β < tableAvgLogLikelihood counts α := by
  obtain ⟨α, ⟨hα, hα_eq⟩, huniq⟩ := existsUnique_integral_log_zipfMeasure_eq hpos
  have hderiv : deriv (tableAvgLogLikelihood counts) α = 0 :=
    (deriv_tableAvgLogLikelihood_eq_zero_iff counts hα).mpr hα_eq
  refine ⟨α, ⟨hα, hderiv,
    strictMax_of_deriv_tableAvgLogLikelihood_eq_zero counts hα hderiv⟩, ?_⟩
  rintro γ ⟨hγ, hγ_deriv, _⟩
  exact huniq γ ⟨hγ, (deriv_tableAvgLogLikelihood_eq_zero_iff counts hγ).mp hγ_deriv⟩

/-- Concrete two-row frequency-table witness `[(1, 3), (2, 1)]` establishing simultaneous
non-vacuity of unique table Zipf MLE existence, empirical MZTP mean matching (`5 / 4`), and the
empirical ZTP rate CDF jump at `0` (`3 / 4`). -/
theorem table_zipf_mle_two_row_witness :
    (∃! α : ℝ, 1 < α ∧ deriv (tableAvgLogLikelihood [(1, 3), (2, 1)]) α = 0 ∧
      ∀ β : ℝ, 1 < β → β ≠ α →
        tableAvgLogLikelihood [(1, 3), (2, 1)] β <
          tableAvgLogLikelihood [(1, 3), (2, 1)] α) ∧
    (∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure (empiricalZtpLambdaMeasure [(1, 3), (2, 1)]) =
      5 / 4) ∧
    (cdf ((empiricalZtpLambdaMeasure [(1, 3), (2, 1)]).map NNReal.toReal) 0 = 3 / 4) := by
  have hfreq : ∀ p ∈ ([(1, 3), (2, 1)] : List (ℕ × ℕ)), 1 ≤ p.1 := by decide
  have hpos : 0 < (([(1, 3), (2, 1)] : List (ℕ × ℕ)).map Prod.snd).sum := by decide
  refine ⟨existsUnique_table_zipf_mle
      (integral_log_empiricalFreqMeasure_pos_of_mem (p := (2, 1)) hpos (by decide)
        (by decide) (by decide)), ?_, ?_⟩
  · rw [integral_natCast_mixedZTPoissonMeasure_empiricalZtpLambdaMeasure hfreq,
      integral_empiricalFreqMeasure]
    norm_num
  · rw [cdf_map_empiricalZtpLambdaMeasure_zero hfreq hpos, empiricalFreqMeasure_real_singleton,
      tableFreqCount_def]
    norm_num

end Papers.arxiv_2511_11530

end
