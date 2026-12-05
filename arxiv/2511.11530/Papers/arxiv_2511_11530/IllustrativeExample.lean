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

public import Papers.arxiv_2511_11530.EmpiricalFrequencyTables

/-!
# Section 4 & Appendix B: *Moby Dick* Empirical Analysis and Discrepancy Counterexamples

Formalizes the *Moby Dick* Chapters 1 and 135 empirical frequency-of-frequencies tables, Table 3
summaries
(`\label{tab_results}`, rows 1 and 135), unique Zipf MLE existence, empirical MZTP rate atom
masses/CDFs and mean matching, and the Section 4 (`\label{section_poc}`, line 347)
method-of-moments counterexamples and repaired theorems from Marta Pérez-Casany, Ariel
Duarte-López, and Jordi Valero, *Exploring the Zipf Distribution Through the Lens of Mixtures*
(`arXiv:2511.11530v1`), building on `Papers.arxiv_2511_11530.EmpiricalFrequencyTables`.

## Main declarations

- **Moby Dick Chapters 1 & 135 datasets and Table 3 summaries**:
  `Papers.arxiv_2511_11530.mobyDickCh1Table`,
  `Papers.arxiv_2511_11530.mobyDickCh135Table`,
  `Papers.arxiv_2511_11530.mobyDickCh1_freqs_ge_one`,
  `Papers.arxiv_2511_11530.mobyDickCh135_freqs_ge_one`,
  `Papers.arxiv_2511_11530.mobyDickCh1_distinctFreqs`,
  `Papers.arxiv_2511_11530.mobyDickCh135_distinctFreqs`,
  `Papers.arxiv_2511_11530.mobyDickCh1_min_max_freq`,
  `Papers.arxiv_2511_11530.mobyDickCh135_min_max_freq`,
  `Papers.arxiv_2511_11530.mobyDickCh1_freqs_strictMono`,
  `Papers.arxiv_2511_11530.mobyDickCh135_freqs_strictMono`,
  `Papers.arxiv_2511_11530.mobyDickCh1_estimates_strictMono`,
  `Papers.arxiv_2511_11530.mobyDickCh135_estimates_strictMono`,
  `Papers.arxiv_2511_11530.mobyDickCh1_zero_atom_frac`,
  `Papers.arxiv_2511_11530.mobyDickCh135_zero_atom_frac`,
  `Papers.arxiv_2511_11530.mobyDickCh1_cdf_zero`,
  `Papers.arxiv_2511_11530.mobyDickCh135_cdf_zero`,
  `Papers.arxiv_2511_11530.mobyDickCh1_empirical_mean`,
  `Papers.arxiv_2511_11530.mobyDickCh135_empirical_mean`,
  `Papers.arxiv_2511_11530.mobyDickCh1_zipf_mle_existsUnique`,
  `Papers.arxiv_2511_11530.mobyDickCh135_zipf_mle_existsUnique`.
- **Discrepancy counterexamples and repaired specification**:
  `Papers.arxiv_2511_11530.erratum_sec4_line347_ch1_at_one`,
  `Papers.arxiv_2511_11530.erratum_sec4_line347_ch1_at_eight`,
  `Papers.arxiv_2511_11530.erratum_sec4_line347_ch1_at_nine`,
  `Papers.arxiv_2511_11530.mobyDickCh1_ztpMomentEstimate_repaired`,
  `Papers.arxiv_2511_11530.mobyDickCh135_ztpMomentEstimate_repaired`.

## Source correspondence

- `template.tex` (`arXiv:2511.11530v1`):
  - Section 4 (`\label{section_poc}`, lines 338–380) & Appendix B (`\label{app_poc}`,
    lines 441–535, 668): Chapter 1 frequency-of-frequencies table
    (`\label{tab:freq_chapter1}`, lines 455–468: `mobyDickCh1Table`, `mobyDickCh1_distinctFreqs`,
    `mobyDickCh1_min_max_freq`, `mobyDickCh1_zipf_mle_existsUnique`) and Chapter 135
    frequency-of-frequencies table (`\label{tab:freq_chapter135}`, lines 481–506:
    `mobyDickCh135Table`, `mobyDickCh135_distinctFreqs`, `mobyDickCh135_min_max_freq`,
    `mobyDickCh135_zipf_mle_existsUnique`).

## Formalization notes

- **Section 4, line 347 statement discrepancy**: `template.tex` line 347 prints
  `n_i = \lambda_i / (1 - \exp(-\lambda_i))` for `i = 1, ..., m`, placing the word count `n_i`
  (the number of distinct words occurring at frequency `i`) on the left-hand side instead of the
  observed frequency `i`. As prose on lines 345–346 and 350 clarifies, method-of-moments estimation
  equates the ZTP mean to the observed frequency `i` (`i = \lambda_i / (1 - \exp(-\lambda_i))`).
  On the Chapter 1 table, the literal printed formula fails at
  `i = 1` (`n_1 = 555 ≠ 1 = ztpMean 0`, contradicting line 358; `erratum_sec4_line347_ch1_at_one`),
  has no solution at `i = 8` (`n_8 = 0 ≠ ztpMean r` for all `r ≥ 0`;
  `erratum_sec4_line347_ch1_at_eight`), and forces `λ_9 = 0` at `i = 9` (`n_9 = 1`;
  `erratum_sec4_line347_ch1_at_nine`). Equating `ztpMean (r : ℝ) = (i : ℝ)` yields a unique
  solution `r = ztpMomentEstimate i` for every `i ≥ 1` (`existsUnique_ztpMean_eq_natCast`,
  `mobyDickCh1_ztpMomentEstimate_repaired`, `mobyDickCh135_ztpMomentEstimate_repaired`).
- **Appendix B, Table 3 numerical outputs**: `mobyDickCh1_min_max_freq`,
  `mobyDickCh135_min_max_freq`, `mobyDickCh1_distinctFreqs`, `mobyDickCh135_distinctFreqs`,
  `mobyDickCh1_zipf_mle_existsUnique`, and `mobyDickCh135_zipf_mle_existsUnique` formalize the
  exact integer summaries and unique MLE existence for Chapters 1 and 135; external corpus
  preprocessing and R `ks.test` numerical outputs lie outside self-contained mathematical proofs.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_11530

/-! ### Moby Dick Chapter 1 and Chapter 135 empirical tables (Appendix B) -/

/-- Frequency-of-frequencies table for Chapter 1 of *Moby Dick*, storing pairs
`(wordFrequency, distinctWordCount)`. -/
def mobyDickCh1Table : List (ℕ × ℕ) :=
  [ (1, 555), (2, 75), (3, 31), (4, 15), (5, 6), (6, 10),
    (7, 4), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1) ]

/-- Frequency-of-frequencies table for Chapter 135 of *Moby Dick*, storing pairs
`(wordFrequency, distinctWordCount)`. -/
def mobyDickCh135Table : List (ℕ × ℕ) :=
  [ (1, 769), (2, 163), (3, 77), (4, 38), (5, 29), (6, 12),
    (7, 9), (8, 12), (9, 9), (10, 7), (11, 3), (12, 3),
    (13, 1), (14, 1), (15, 1), (16, 2), (17, 2), (18, 1),
    (19, 1), (20, 1), (23, 1), (30, 1), (31, 1), (36, 1) ]

/-- Every observed frequency in `mobyDickCh1Table` is at least `1`. -/
theorem mobyDickCh1_freqs_ge_one : ∀ p ∈ mobyDickCh1Table, 1 ≤ p.1 := by decide

/-- Every observed frequency in `mobyDickCh135Table` is at least `1`. -/
theorem mobyDickCh135_freqs_ge_one : ∀ p ∈ mobyDickCh135Table, 1 ≤ p.1 := by decide

/-- Chapter 1 has `12` distinct observed frequency rows and `701` distinct words in total. -/
theorem mobyDickCh1_distinctFreqs :
    mobyDickCh1Table.length = 12 ∧ (mobyDickCh1Table.map Prod.snd).sum = 701 := by decide

/-- Chapter 135 has `24` distinct observed frequency rows and `1145` distinct words in total. -/
theorem mobyDickCh135_distinctFreqs :
    mobyDickCh135Table.length = 24 ∧ (mobyDickCh135Table.map Prod.snd).sum = 1145 := by decide

/-- Table 3 summary bounds for Chapter 1 of *Moby Dick*: all tabulated word frequencies lie in
`[1, 13]`, with minimum observed frequency `1` and maximum observed frequency `13`. -/
theorem mobyDickCh1_min_max_freq :
    (∀ p ∈ mobyDickCh1Table, 1 ≤ p.1 ∧ p.1 ≤ 13) ∧
      (∃ p ∈ mobyDickCh1Table, p.1 = 1 ∧ 0 < p.2) ∧
      (∃ p ∈ mobyDickCh1Table, p.1 = 13 ∧ 0 < p.2) ∧
      (mobyDickCh1Table.map Prod.fst).min? = some 1 ∧
      (mobyDickCh1Table.map Prod.fst).max? = some 13 := by
  decide

/-- Table 3 summary bounds for Chapter 135 of *Moby Dick*: all tabulated word frequencies lie in
`[1, 36]`, with minimum observed frequency `1` and maximum observed frequency `36`. -/
theorem mobyDickCh135_min_max_freq :
    (∀ p ∈ mobyDickCh135Table, 1 ≤ p.1 ∧ p.1 ≤ 36) ∧
      (∃ p ∈ mobyDickCh135Table, p.1 = 1 ∧ 0 < p.2) ∧
      (∃ p ∈ mobyDickCh135Table, p.1 = 36 ∧ 0 < p.2) ∧
      (mobyDickCh135Table.map Prod.fst).min? = some 1 ∧
      (mobyDickCh135Table.map Prod.fst).max? = some 36 := by
  decide

/-- Observed frequencies in Chapter 1 are listed in strictly increasing order. -/
theorem mobyDickCh1_freqs_strictMono :
    (mobyDickCh1Table.map Prod.fst).Pairwise (· < ·) := by decide

/-- Observed frequencies in Chapter 135 are listed in strictly increasing order. -/
theorem mobyDickCh135_freqs_strictMono :
    (mobyDickCh135Table.map Prod.fst).Pairwise (· < ·) := by decide

/-- Estimated ZTP rates along Chapter 1 are strictly increasing across distinct frequency rows. -/
theorem mobyDickCh1_estimates_strictMono :
    (mobyDickCh1Table.map fun p ↦ ztpMomentEstimate p.1).Pairwise (· < ·) :=
  pairwise_lt_map_ztpMomentEstimate mobyDickCh1_freqs_ge_one mobyDickCh1_freqs_strictMono

/-- Estimated ZTP rates along Chapter 135 are strictly increasing across distinct frequency rows. -/
theorem mobyDickCh135_estimates_strictMono :
    (mobyDickCh135Table.map fun p ↦ ztpMomentEstimate p.1).Pairwise (· < ·) :=
  pairwise_lt_map_ztpMomentEstimate mobyDickCh135_freqs_ge_one mobyDickCh135_freqs_strictMono

/-- The empirical frequency distribution of Chapter 1 is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_empiricalFreqMeasure_mobyDickCh1 :
    IsProbabilityMeasure (empiricalFreqMeasure mobyDickCh1Table) :=
  isProbabilityMeasure_empiricalFreqMeasure (by decide)

/-- The empirical ZTP rate mixing measure of Chapter 1 is a probability measure on `ℝ≥0`. -/
instance isProbabilityMeasure_empiricalZtpLambdaMeasure_mobyDickCh1 :
    IsProbabilityMeasure (empiricalZtpLambdaMeasure mobyDickCh1Table) :=
  isProbabilityMeasure_empiricalZtpLambdaMeasure (by decide)

/-- The empirical frequency distribution of Chapter 135 is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_empiricalFreqMeasure_mobyDickCh135 :
    IsProbabilityMeasure (empiricalFreqMeasure mobyDickCh135Table) :=
  isProbabilityMeasure_empiricalFreqMeasure (by decide)

/-- The empirical ZTP rate mixing measure of Chapter 135 is a probability measure on `ℝ≥0`. -/
instance isProbabilityMeasure_empiricalZtpLambdaMeasure_mobyDickCh135 :
    IsProbabilityMeasure (empiricalZtpLambdaMeasure mobyDickCh135Table) :=
  isProbabilityMeasure_empiricalZtpLambdaMeasure (by decide)

private lemma mobyDickCh1_freq_one : tableFreqCount mobyDickCh1Table 1 = 555 := by decide
private lemma mobyDickCh1_freq_eight : tableFreqCount mobyDickCh1Table 8 = 0 := by decide
private lemma mobyDickCh1_freq_nine : tableFreqCount mobyDickCh1Table 9 = 1 := by decide
private lemma mobyDickCh135_freq_one : tableFreqCount mobyDickCh135Table 1 = 769 := by decide
private lemma mobyDickCh1_weighted_sum :
    (mobyDickCh1Table.map fun p ↦ (p.2 : ℝ) * (p.1 : ℝ)).sum = 1031 := by
  norm_num [mobyDickCh1Table]

private lemma mobyDickCh135_weighted_sum :
    (mobyDickCh135Table.map fun p ↦ (p.2 : ℝ) * (p.1 : ℝ)).sum = 2359 := by
  norm_num [mobyDickCh135Table]

/-- In Chapter 1, the empirical ZTP mixing measure places probability mass `555 / 701` at `0`. -/
theorem mobyDickCh1_zero_atom_frac :
    (empiricalZtpLambdaMeasure mobyDickCh1Table).real {0} = 555 / 701 := by
  rw [empiricalZtpLambdaMeasure_singleton_zero mobyDickCh1_freqs_ge_one,
    empiricalFreqMeasure_real_singleton, mobyDickCh1_freq_one, mobyDickCh1_distinctFreqs.2]
  norm_num

/-- In Chapter 135, the empirical ZTP mixing measure places probability mass `769 / 1145` at `0`. -/
theorem mobyDickCh135_zero_atom_frac :
    (empiricalZtpLambdaMeasure mobyDickCh135Table).real {0} = 769 / 1145 := by
  rw [empiricalZtpLambdaMeasure_singleton_zero mobyDickCh135_freqs_ge_one,
    empiricalFreqMeasure_real_singleton, mobyDickCh135_freq_one, mobyDickCh135_distinctFreqs.2]
  norm_num

/-- In Chapter 1, the empirical CDF of the estimated ZTP rates at `0` equals `555 / 701`. -/
theorem mobyDickCh1_cdf_zero :
    cdf ((empiricalZtpLambdaMeasure mobyDickCh1Table).map NNReal.toReal) 0 = 555 / 701 := by
  rw [cdf_map_empiricalZtpLambdaMeasure_zero mobyDickCh1_freqs_ge_one (by decide),
    ← empiricalZtpLambdaMeasure_singleton_zero mobyDickCh1_freqs_ge_one, mobyDickCh1_zero_atom_frac]

/-- In Chapter 135, the empirical CDF of the estimated ZTP rates at `0` equals `769 / 1145`. -/
theorem mobyDickCh135_cdf_zero :
    cdf ((empiricalZtpLambdaMeasure mobyDickCh135Table).map NNReal.toReal) 0 = 769 / 1145 := by
  rw [cdf_map_empiricalZtpLambdaMeasure_zero mobyDickCh135_freqs_ge_one (by decide),
    ← empiricalZtpLambdaMeasure_singleton_zero mobyDickCh135_freqs_ge_one,
    mobyDickCh135_zero_atom_frac]

/-- Mean word frequency `1031 / 701` matched by the Chapter 1 empirical MZTP model. -/
theorem mobyDickCh1_empirical_mean :
    ∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure (empiricalZtpLambdaMeasure mobyDickCh1Table) =
      1031 / 701 := by
  rw [integral_natCast_mixedZTPoissonMeasure_empiricalZtpLambdaMeasure mobyDickCh1_freqs_ge_one,
    integral_empiricalFreqMeasure, mobyDickCh1_weighted_sum, mobyDickCh1_distinctFreqs.2]
  norm_num

/-- Mean word frequency `2359 / 1145` matched by the Chapter 135 empirical MZTP model. -/
theorem mobyDickCh135_empirical_mean :
    ∫ k : ℕ, (k : ℝ) ∂mixedZTPoissonMeasure (empiricalZtpLambdaMeasure mobyDickCh135Table) =
      2359 / 1145 := by
  rw [integral_natCast_mixedZTPoissonMeasure_empiricalZtpLambdaMeasure mobyDickCh135_freqs_ge_one,
    integral_empiricalFreqMeasure, mobyDickCh135_weighted_sum, mobyDickCh135_distinctFreqs.2]
  norm_num

/-- Unique Zipf MLE existence for Chapter 1 of *Moby Dick*. -/
theorem mobyDickCh1_zipf_mle_existsUnique :
    ∃! α : ℝ, 1 < α ∧ deriv (tableAvgLogLikelihood mobyDickCh1Table) α = 0 ∧
      ∀ β : ℝ, 1 < β → β ≠ α →
        tableAvgLogLikelihood mobyDickCh1Table β < tableAvgLogLikelihood mobyDickCh1Table α :=
  existsUnique_table_zipf_mle
    (integral_log_empiricalFreqMeasure_pos_of_mem (p := (2, 75)) (by decide) (by decide)
      (by decide) (by decide))

/-- Unique Zipf MLE existence for Chapter 135 of *Moby Dick*. -/
theorem mobyDickCh135_zipf_mle_existsUnique :
    ∃! α : ℝ, 1 < α ∧ deriv (tableAvgLogLikelihood mobyDickCh135Table) α = 0 ∧
      ∀ β : ℝ, 1 < β → β ≠ α →
        tableAvgLogLikelihood mobyDickCh135Table β <
          tableAvgLogLikelihood mobyDickCh135Table α :=
  existsUnique_table_zipf_mle
    (integral_log_empiricalFreqMeasure_pos_of_mem (p := (2, 163)) (by decide) (by decide)
      (by decide) (by decide))

/-! ### Counterexamples to the printed `n_i = ztpMean λ_i` formula and repaired statement -/

/-- Counterexample at `i = 1` on Chapter 1: `n_1 = 555`, so `(n_1 : ℝ) ≠ ztpMean (0 : ℝ)`,
refuting the printed equation with `n_1` on the left-hand side at `λ = 0`. -/
theorem erratum_sec4_line347_ch1_at_one :
    tableFreqCount mobyDickCh1Table 1 = 555 ∧
      (tableFreqCount mobyDickCh1Table 1 : ℝ) ≠ ztpMean (0 : ℝ) := by
  refine ⟨mobyDickCh1_freq_one, ?_⟩
  rw [mobyDickCh1_freq_one, ztpMean_zero]
  norm_num

/-- Counterexample at `i = 8` on Chapter 1: `n_8 = 0`, so no `r : ℝ≥0` satisfies
`(n_8 : ℝ) = ztpMean (r : ℝ)`. -/
theorem erratum_sec4_line347_ch1_at_eight :
    tableFreqCount mobyDickCh1Table 8 = 0 ∧
      ∀ r : ℝ≥0, (tableFreqCount mobyDickCh1Table 8 : ℝ) ≠ ztpMean (r : ℝ) := by
  refine ⟨mobyDickCh1_freq_eight, fun r ↦ ?_⟩
  rw [mobyDickCh1_freq_eight, Nat.cast_zero]
  exact (ztpMean_ne_zero (r : ℝ)).symm

/-- Counterexample at `i = 9` on Chapter 1: `n_9 = 1`, so any solution `r : ℝ≥0` to
`(n_9 : ℝ) = ztpMean (r : ℝ)` is forced to satisfy `r = 0`, whereas the ZTP method-of-moments
estimate at frequency `9` satisfies `0 < ztpMomentEstimate 9`. -/
theorem erratum_sec4_line347_ch1_at_nine :
    tableFreqCount mobyDickCh1Table 9 = 1 ∧
      (∀ r : ℝ≥0, (tableFreqCount mobyDickCh1Table 9 : ℝ) = ztpMean (r : ℝ) → r = 0) ∧
      0 < ztpMomentEstimate 9 := by
  refine ⟨mobyDickCh1_freq_nine, fun r hr ↦ ?_, ztpMomentEstimate_pos_of_two_le (by decide)⟩
  rw [mobyDickCh1_freq_nine, Nat.cast_one] at hr
  exact NNReal.coe_injective ((ztpMean_eq_one_iff r.coe_nonneg).mp hr.symm)

/-- Repaired ZTP method-of-moments inversion on every tabulated Chapter 1 frequency row:
`ztpMean (ztpMomentEstimate p.1 : ℝ) = (p.1 : ℝ)` holds uniquely. -/
theorem mobyDickCh1_ztpMomentEstimate_repaired {p : ℕ × ℕ} (hp : p ∈ mobyDickCh1Table) :
    ztpMean (ztpMomentEstimate p.1 : ℝ) = (p.1 : ℝ) ∧
      ∀ r : ℝ≥0, ztpMean (r : ℝ) = (p.1 : ℝ) → r = ztpMomentEstimate p.1 :=
  ⟨ztpMean_ztpMomentEstimate (mobyDickCh1_freqs_ge_one p hp),
    fun _ hr ↦ eq_ztpMomentEstimate_of_ztpMean_eq hr⟩

/-- Repaired ZTP method-of-moments inversion on every tabulated Chapter 135 frequency row:
`ztpMean (ztpMomentEstimate p.1 : ℝ) = (p.1 : ℝ)` holds uniquely. -/
theorem mobyDickCh135_ztpMomentEstimate_repaired {p : ℕ × ℕ} (hp : p ∈ mobyDickCh135Table) :
    ztpMean (ztpMomentEstimate p.1 : ℝ) = (p.1 : ℝ) ∧
      ∀ r : ℝ≥0, ztpMean (r : ℝ) = (p.1 : ℝ) → r = ztpMomentEstimate p.1 :=
  ⟨ztpMean_ztpMomentEstimate (mobyDickCh135_freqs_ge_one p hp),
    fun _ hr ↦ eq_ztpMomentEstimate_of_ztpMean_eq hr⟩

end Papers.arxiv_2511_11530

end
