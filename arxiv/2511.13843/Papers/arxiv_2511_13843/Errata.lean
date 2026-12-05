module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian G. Soltes, "QUASAR: An Evolutionary
   Algorithm to Accelerate High-Dimensional Numerical Optimization", arXiv:2511.13843,
   https://arxiv.org/abs/2511.13843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13843.Mutation
public import Papers.arxiv_2511_13843.Reinitialization
public import Papers.arxiv_2511_13843.StatisticalAnalysis

/-!
# QUASAR Source Discrepancies: Counterexamples and Sharp Repairs

Formal counterexamples and sharp repaired statements for compiled-source mathematical discrepancies
in Julian G. Soltes, "QUASAR: An Evolutionary Algorithm to Accelerate High-Dimensional Numerical
Optimization" (`arXiv:2511.13843`), under standard Lean axioms.

## Main declarations

- **Global mutation distribution (`QUASAR.tex:171`)**:
  `erratum1_measureSum_counterexample`, `erratum1_convolution_unimodal_counterexample`,
  `erratum1_repaired_bimodal_mixture`.
- **Dimension-variant optimization run total (`QUASAR.tex:293`)**:
  `erratum2_dimVariant_runs_counterexample`, `erratum2_sampleVariant_runs_exact`.
- **Dimension-variant Friedman rank sum (`QUASAR.tex:357–370`, Table 2 `tab:rank_sums`)**:
  `erratum3_dimVariant_rankSum_counterexample`, `erratum3_sampleVariant_rankSum_exact`.
- **Sample-variant `N = 100, D = 100` vs `N < D` boundary (`QUASAR.tex:235, 296, 406, 455`)**:
  `erratum4_sampleVariant_n100_d100_boundary`.

## Source correspondence

- **Global mutation factor (`QUASAR.tex:171`, §2.2)**:
  The paper states that $F_{\mathrm{global}}$ is sampled from "a bimodal distribution
  $\mathcal{N}(0.5, 0.25^2) + \mathcal{N}(-0.5, 0.25^2)$".
  - Interpreted literally as a sum of measures (`literalGlobalMeasureSum`), the total mass is
    $2 \neq 1$, so it is not a probability measure (`erratum1_measureSum_counterexample`).
  - Interpreted as the sum of two independent normal random variables
    (`literalGlobalConvolution`), the resulting law is $\mathcal{N}(0, 1/8)$, whose density
    decreases monotonically on $[0, \infty)$ with a unique global mode at $0$ strictly above
    its value at $1/2$ (`erratum1_convolution_unimodal_counterexample`).
  - The sharp repair matching symmetric bimodal exploration is the equal-weight two-component
    Gaussian mixture
    $\frac{1}{2}\mathcal{N}(0.5, 0.25^2) + \frac{1}{2}\mathcal{N}(-0.5, 0.25^2)$
    (`globalMutationMixture`), which is a valid probability law with mean $0$, variance $5/16$,
    Lebesgue density `globalMixturePDF`, and strict peaks at $\pm 0.5$ above its valley at $0$
    (`erratum1_repaired_bimodal_mixture`).
- **Dimension-variant total runs (`QUASAR.tex:293`, §3.3.1)**:
  With `numAlgorithms = 3`, `numBenchFunctions = 29`, `dimVariantCount = 4`, and
  `defaultTrialsPerCombo = 30`, each algorithm executes $29 \times 4 \times 30 = 3{,}480$ runs,
  so the total across all 3 algorithms is $3 \times 3{,}480 = 10{,}440$ rather than the stated
  $10{,}400$ (`erratum2_dimVariant_runs_counterexample`, differing by $40$ runs). By contrast, the
  sample-variant counts in §3.3.2 (`QUASAR.tex:298`) agree exactly: $3{,}770$ runs per algorithm
  and $11{,}310$ total runs (`erratum2_sampleVariant_runs_exact`).
- **Table 2 (`tab:rank_sums`, `QUASAR.tex:357–370`) dimension-variant rank sum**:
  Across `dimVariantScenarios = 116` scenarios and `numAlgorithms = 3` optimizers, tie-averaged
  Friedman ranks sum to $116 \times 6 = 696$, whereas Table 2 reports $150 + 229 + 305 = 684$
  (`erratum3_dimVariant_rankSum_counterexample`; non-averaged competition ranking can fall below
  $6$ per scenario on exact ties, whereas the sample-variant column sums to
  $217 + 223 + 430 = 870 = 145 \times 6$, `erratum3_sampleVariant_rankSum_exact`).
- **`N = 100, D = 100` vs `N < D` bypass (`QUASAR.tex:235, 296, 308–309, 406, 455`)**:
  Section 2.5 states that reinitialization is bypassed for $N < D$ and attributes its omission
  in the $N = 100$ sample-variant trials ($D = 100$) to this condition; formally $100 < 100$ is
  false, though `eliteCount 100 = 25 ≤ 100` (`erratum4_sampleVariant_n100_d100_boundary`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2511_13843

/-! ### 1. Global Mutation Factor Distribution (`QUASAR.tex:171`) -/

section GlobalMutationErratum

/-- Counterexample showing that the literal measure sum `N(0.5, 0.25^2) + N(-0.5, 0.25^2)` from
the global mutation specification (`QUASAR.tex:171`) has total mass `2` and therefore fails to be a
probability measure. -/
theorem erratum1_measureSum_counterexample :
    literalGlobalMeasureSum Set.univ = 2 ∧ ¬ IsProbabilityMeasure literalGlobalMeasureSum := by
  have huniv : literalGlobalMeasureSum Set.univ = 2 := literalGlobalMeasureSum_univ
  have hnot : ¬ IsProbabilityMeasure literalGlobalMeasureSum :=
    not_isProbabilityMeasure_literalGlobalMeasureSum
  exact ⟨huniv, hnot⟩

/-- Counterexample showing that the independent-sum convolution
`N(0.5, 0.25^2) ∗ N(-0.5, 0.25^2)` from `QUASAR.tex:171` collapses to the centered Gaussian
`N(0, 1 / 8)`, whose density is antitone on `[0, ∞)` and strictly larger at `0` than at `1 / 2`,
failing bimodality. -/
theorem erratum1_convolution_unimodal_counterexample :
    literalGlobalConvolution = ProbabilityTheory.gaussianReal 0 (1 / 8 : ℝ≥0) ∧
      AntitoneOn (ProbabilityTheory.gaussianPDFReal 0 (1 / 8 : ℝ≥0)) (Set.Ici 0) ∧
      ProbabilityTheory.gaussianPDFReal 0 (1 / 8 : ℝ≥0) (1 / 2) <
        ProbabilityTheory.gaussianPDFReal 0 (1 / 8 : ℝ≥0) 0 := by
  have heq : literalGlobalConvolution = ProbabilityTheory.gaussianReal 0 (1 / 8 : ℝ≥0) :=
    literalGlobalConvolution_eq
  have hant : AntitoneOn (ProbabilityTheory.gaussianPDFReal 0 (1 / 8 : ℝ≥0)) (Set.Ici 0) :=
    antitoneOn_literalGlobalConvolution_pdf
  have hpeak :
      ProbabilityTheory.gaussianPDFReal 0 (1 / 8 : ℝ≥0) (1 / 2) <
        ProbabilityTheory.gaussianPDFReal 0 (1 / 8 : ℝ≥0) 0 :=
    literalGlobalConvolution_pdf_half_lt_zero
  exact ⟨heq, hant, hpeak⟩

/-- Sharp repaired statement for the global mutation factor distribution (`QUASAR.tex:171`): the
equal-weight two-component mixture `(1 / 2) • N(0.5, 0.25^2) + (1 / 2) • N(-0.5, 0.25^2)`
(`globalMutationMixture`) is a probability measure with mean `0`, variance `5 / 16`, explicit
Lebesgue density `globalMixturePDF`, and genuine bimodal peaks at `±(1 / 2)` strictly exceeding its
density at `0`. -/
theorem erratum1_repaired_bimodal_mixture :
    IsProbabilityMeasure globalMutationMixture ∧
      (∫ x, x ∂globalMutationMixture = 0) ∧
      Var[id; globalMutationMixture] = 5 / 16 ∧
      globalMixturePDF 0 < globalMixturePDF (1 / 2) ∧
      globalMixturePDF 0 < globalMixturePDF (-1 / 2) ∧
      globalMutationMixture =
        MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (globalMixturePDF x)) := by
  have hprob : IsProbabilityMeasure globalMutationMixture :=
    isProbabilityMeasure_globalMutationMixture
  have hmean : ∫ x, x ∂globalMutationMixture = 0 := integral_id_globalMutationMixture
  have hvar : Var[id; globalMutationMixture] = 5 / 16 := variance_id_globalMutationMixture
  have hposPeak : globalMixturePDF 0 < globalMixturePDF (1 / 2) := globalMixturePDF_zero_lt_half
  have hnegPeak : globalMixturePDF 0 < globalMixturePDF (-1 / 2) :=
    globalMixturePDF_zero_lt_neg_half
  have hdens :
      globalMutationMixture =
        MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (globalMixturePDF x)) :=
    globalMutationMixture_eq_withDensity
  exact ⟨hprob, hmean, hvar, hposPeak, hnegPeak, hdens⟩

end GlobalMutationErratum

/-! ### 2. Dimension-Variant Total Optimization Runs (`QUASAR.tex:293`) -/

section DimensionVariantRunsErratum

/-- Counterexample showing that for the dimension-variant experimental parameters
(`numAlgorithms = 3`, `numBenchFunctions = 29`, `dimVariantCount = 4`,
`defaultTrialsPerCombo = 30`), the per-algorithm run count is `3480` and the total run count across
all three algorithms is `3 * 3480 = 10440` rather than `10400` (`QUASAR.tex:293`), differing by
`40` runs. -/
theorem erratum2_dimVariant_runs_counterexample :
    (numAlgorithms = 3 ∧ numBenchFunctions = 29 ∧ dimVariantCount = 4 ∧
        defaultTrialsPerCombo = 30) ∧
      dimVariantRunsPerAlg = 3480 ∧
      dimVariantTotalRuns = 10440 ∧
      dimVariantTotalRuns ≠ 10400 ∧
      dimVariantTotalRuns - 10400 = 40 := by
  have hparams :
      numAlgorithms = 3 ∧ numBenchFunctions = 29 ∧ dimVariantCount = 4 ∧
        defaultTrialsPerCombo = 30 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hper : dimVariantRunsPerAlg = 3480 := dimVariantRunsPerAlg_eq
  have htot : dimVariantTotalRuns = 10440 := dimVariantTotalRuns_eq
  have hne : dimVariantTotalRuns ≠ 10400 := dimVariantTotalRuns_ne
  have hdiff : dimVariantTotalRuns - 10400 = 40 := by
    rw [htot]
  exact ⟨hparams, hper, htot, hne, hdiff⟩

/-- Exact run-count verification for the sample-variant trials (`QUASAR.tex:298`), contrasting with
`erratum2_dimVariant_runs_counterexample`: `29 * (4 * 30 + 10) = 3770` runs per algorithm and
`3 * 3770 = 11310` total runs across all three optimizers. -/
theorem erratum2_sampleVariant_runs_exact :
    sampleVariantRunsPerAlg = 3770 ∧ sampleVariantTotalRuns = 11310 := by
  have hper : sampleVariantRunsPerAlg = 3770 := sampleVariantRunsPerAlg_eq
  have htot : sampleVariantTotalRuns = 11310 := sampleVariantTotalRuns_eq
  exact ⟨hper, htot⟩

end DimensionVariantRunsErratum

/-! ### 3. Table 2 Dimension-Variant Rank Sum (`QUASAR.tex:357–370`) -/

section RankSumErratum

/-- Discrepancy in Table 2 (`tab:rank_sums`, `QUASAR.tex:357–370`): across `dimVariantScenarios =
116` scenarios and `numAlgorithms = 3` algorithms, any tie-averaged Friedman rank matrix `scores`
has total rank sum `696 ≠ 150 + 229 + 305 = 684`. (Non-averaged minimum-rank competition ranking
can sum below `6` per scenario on exact ties, as verified by `exists_competitionRank_sum_lt`.) -/
theorem erratum3_dimVariant_rankSum_counterexample
    (scores : Fin dimVariantScenarios → Fin numAlgorithms → ℝ) :
    ∑ a, friedmanRankSum scores a = 696 ∧
      ∑ a, friedmanRankSum scores a ≠ (150 + 229 + 305 : ℝ) ∧
      ∃ v : Fin 3 → ℝ,
        ∑ i, competitionRank v i = 5 ∧ ∑ i, competitionRank v i < ∑ i, avgRank v i := by
  obtain ⟨h696, hne⟩ := dimVariantScenarios_rankSum_ne scores
  obtain ⟨v, _, _, _, h5, hlt⟩ := exists_competitionRank_sum_lt
  exact ⟨h696, hne, v, h5, hlt⟩

/-- Exact tie-averaged Friedman rank-sum verification for the sample-variant column of Table 2
(`tab:rank_sums`, `QUASAR.tex:357–370`): across `sampleVariantScenarios = 145` scenarios, the total
rank sum equals `870 = 217 + 223 + 430`. -/
theorem erratum3_sampleVariant_rankSum_exact
    (scores : Fin sampleVariantScenarios → Fin numAlgorithms → ℝ) :
    ∑ a, friedmanRankSum scores a = 870 ∧
      ∑ a, friedmanRankSum scores a = (217 + 223 + 430 : ℝ) :=
  sampleVariantScenarios_rankSum_eq scores

end RankSumErratum

/-! ### 4. Sample-Variant `N = 100, D = 100` vs `N < D` Boundary (`QUASAR.tex:235, 296, 406`) -/

section ReinitThresholdBoundary

/-- Boundary note for `QUASAR.tex:235, 296, 406, 455`: in the `N = 100` sample-variant trials
with `D = 100`, the strict inequality `N < D` does not hold (`¬ (100 < 100)`), whereas the top
25% elite slice `eliteCount 100 = 25 ≤ 100` still yields a singular unregularized sample covariance
(`det = 0`, `¬ PosDef`) for any `100`-individual population in `ℝ^100`. -/
theorem erratum4_sampleVariant_n100_d100_boundary
    (f : EuclideanSpace ℝ (Fin 100) → ℝ) (pop : Fin 100 → EuclideanSpace ℝ (Fin 100)) :
    ¬ ((100 : ℕ) < 100) ∧
      eliteCount 100 = 25 ∧
      eliteCount 100 ≤ 100 ∧
      (topEliteSampleCov (eliteCount 100) (eliteCount_le 100) f pop).det = 0 ∧
      ¬ (topEliteSampleCov (eliteCount 100) (eliteCount_le 100) f pop).PosDef := by
  refine ⟨Nat.lt_irrefl 100, by decide, by decide, ?_, ?_⟩
  · exact det_topEliteSampleCov_eq_zero_of_le (eliteCount 100) (eliteCount_le 100) f pop
      (by decide) (by decide)
  · exact not_posDef_topEliteSampleCov_of_le (eliteCount 100) (eliteCount_le 100) f pop
      (by decide) (by decide)

end ReinitThresholdBoundary

end Papers.arxiv_2511_13843
