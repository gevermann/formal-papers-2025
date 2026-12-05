# QUASAR: An Evolutionary Algorithm to Accelerate High-Dimensional Numerical Optimization

Lean 4 formalization of the mathematical mechanisms, covariance regularization theory, generational evolution properties, and statistical evaluation metrics in Julian G. Soltes's *QUASAR: An Evolutionary Algorithm to Accelerate High-Dimensional Numerical Optimization*.

## Formalization Notes

Source: Julian G. Soltes, *QUASAR: An Evolutionary Algorithm to Accelerate High-Dimensional Numerical Optimization*, `arXiv:2511.13843` (`QUASAR.tex`).

Four compiled-source items in `QUASAR.tex` admit formal discrepancies or boundary clarifications under standard mathematical definitions. Each item below cites the exact compiled source location, summarizes the discrepancy, and identifies the corresponding Lean 4 counterexample or verification in `Papers/arxiv_2511_13843/Errata.lean`.

### 1. Global Mutation Factor Distribution Notation (`QUASAR.tex:171`, Section 2.2)

- **Compiled source text**: Section 2.2 ("Global Mutations (Exploration)") states that the global scaling factor $F_{\mathrm{global}}$ is sampled from "a bimodal distribution $\mathcal{N}(0.5, 0.25^2) + \mathcal{N}(-0.5, 0.25^2)$ to drive non-local exploration."
- **Note**: Under either standard mathematical reading of `+` on distributions, the literal expression does not define a bimodal probability law:
  1. Interpreted literally as a sum of Borel measures (`literalGlobalMeasureSum`), its total mass is $1 + 1 = 2 \neq 1$, so it is not a probability measure.
  2. Interpreted as the distribution of the sum of two independent random variables $X + Y$ with $X \sim \mathcal{N}(0.5, 0.25^2)$ and $Y \sim \mathcal{N}(-0.5, 0.25^2)$ (the measure convolution `literalGlobalConvolution`), the law collapses to the centered univariate Gaussian $\mathcal{N}(0, 0.25^2 + 0.25^2) = \mathcal{N}(0, 1/8)$, whose Lebesgue density is strictly decreasing on $[0, \infty)$ and uniquely maximized at $0$, hence unimodal rather than bimodal.
- **Lean counterexamples**:
  - `Papers.arxiv_2511_13843.erratum1_measureSum_counterexample` proves `literalGlobalMeasureSum Set.univ = 2 ∧ ¬ IsProbabilityMeasure literalGlobalMeasureSum`.
  - `Papers.arxiv_2511_13843.erratum1_convolution_unimodal_counterexample` proves `literalGlobalConvolution = ProbabilityTheory.gaussianReal 0 (1 / 8 : ℝ≥0)`, `AntitoneOn (ProbabilityTheory.gaussianPDFReal 0 (1 / 8 : ℝ≥0)) (Set.Ici 0)`, and `gaussianPDFReal 0 (1 / 8) (1 / 2) < gaussianPDFReal 0 (1 / 8) 0`.
- **Formalization**: Replace the additive notation with the equal-weight two-component Gaussian mixture $\frac{1}{2}\mathcal{N}(0.5, 0.25^2) + \frac{1}{2}\mathcal{N}(-0.5, 0.25^2)$ (`globalMutationMixture`). `Papers.arxiv_2511_13843.erratum1_repaired_bimodal_mixture` proves that `globalMutationMixture` is a probability measure with mean $0$, variance $5/16$ (strictly larger than the local variance $0.33^2$), Lebesgue density `globalMixturePDF`, and strict bimodal peaks at $\pm 0.5$ above its value at $0$.

### 2. Dimension-Variant Total Run Count (`QUASAR.tex:293`, Section 3.3.1)

- **Compiled source text**: Section 3.3.1 ("Dimension-Variant Trials") states that 3 optimizers evaluated across 29 CEC2017 benchmark functions, 4 dimensions (`[10, 30, 50, 100]`), and 30 independent trials per function/dimension combination yield "a total of 10,400 full optimization runs; 3,480 for each algorithm."
- **Note**: While each optimizer indeed executes $29 \times 4 \times 30 = 3{,}480$ runs, the total across 3 optimizers is $3 \times 3{,}480 = 10{,}440$ runs rather than $10{,}400$ (a difference of $40$ runs). By contrast, the sample-variant total in Section 3.3.2 (`QUASAR.tex:298`), namely $29 \times (4 \times 30 + 10) = 3{,}770$ runs per optimizer and $3 \times 3{,}770 = 11{,}310$ total runs, is exact.
- **Lean counterexample & exact check**:
  - `Papers.arxiv_2511_13843.erratum2_dimVariant_runs_counterexample` proves `dimVariantRunsPerAlg = 3480`, `dimVariantTotalRuns = 10440`, `dimVariantTotalRuns ≠ 10400`, and `dimVariantTotalRuns - 10400 = 40`.
  - `Papers.arxiv_2511_13843.erratum2_sampleVariant_runs_exact` proves `sampleVariantRunsPerAlg = 3770 ∧ sampleVariantTotalRuns = 11310`.

### 3. Dimension-Variant Friedman Rank Sum in Table 2 (`QUASAR.tex:357–370`, `tab:rank_sums`)

- **Compiled source text**: Table 2 (`tab:rank_sums`, Section 4) reports dimension-variant rank sums `QUASAR = 150`, `L-SHADE = 229`, `DE = 305` (sum `684`) across `29 × 4 = 116` function/dimension combinations, and sample-variant rank sums `217`, `223`, `430` (sum `870`) across `29 × 5 = 145` function/sample-size combinations.
- **Discrepancy / ranking-convention note**: Under tie-averaged Friedman ranking across 3 algorithms, the ranks in every scenario sum to `1 + 2 + 3 = 6`, so `145` scenarios sum to `145 × 6 = 870` (matching the sample-variant column), whereas `116` scenarios must sum to `116 × 6 = 696` rather than `684`. (Non-averaged minimum-rank competition ranking can produce scenario sums strictly below `6` when median errors tie exactly, e.g. ranks `1, 1, 3` summing to `5`.)
- **Lean counterexample & exact check**:
  - `Papers.arxiv_2511_13843.erratum3_dimVariant_rankSum_counterexample` proves that any `116 × 3` tie-averaged Friedman score table has total rank sum `696 ≠ 150 + 229 + 305`, alongside the `Fin 3` competition-rank tie witness summing to `5 < 6`.
  - `Papers.arxiv_2511_13843.erratum3_sampleVariant_rankSum_exact` proves that any `145 × 3` tie-averaged Friedman score table has total rank sum `870 = 217 + 223 + 430`.

### 4. `N = 100, D = 100` vs `N < D` Reinitialization Bypass (`QUASAR.tex:235, 296, 406, 455`)

- **Compiled source text**: Section 2.5 (`QUASAR.tex:235`) states that asymptotic reinitialization "is bypassed for cases where $N < D$. The effects of skipping the reinitialization can be seen in the $N = 100$ sample-variant trials", and Sections 4.1.2 and 4.2.2 (`QUASAR.tex:406, 455`) repeat that covariance reinitialization was skipped in the $N = 100$ sample-variant trials (`D = 100` per `QUASAR.tex:296` and Table 1).
- **Note**: For `N = 100` and `D = 100`, the strict inequality `N < D` (`100 < 100`) is false (`N = D`), so an implementation gated literally on `N < D` does not bypass reinitialization at `N = 100, D = 100` (though `eliteCount 100 = 25 ≤ 100 = D` would still yield a singular unregularized elite covariance without ridge regularization).
- **Lean verification**:
  - `Papers.arxiv_2511_13843.erratum4_sampleVariant_n100_d100_boundary` proves `¬ ((100 : ℕ) < 100)`, `eliteCount 100 = 25 ≤ 100`, and `(topEliteSampleCov (eliteCount 100) ...).det = 0` (`¬ PosDef`).

## Source & Attribution

- **Title**: *QUASAR: An Evolutionary Algorithm to Accelerate High-Dimensional Numerical Optimization*
- **Author(s)**: Julian G. Soltes
- **Copyright**: Copyright © 2026 Julian G. Soltes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.13843 (`arXiv:2511.13843`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Covers the deterministic algorithmic equations, individual operator/noise probability laws, covariance regularization guarantees, trajectory elitism, and comparison-metric identities from Sections 2.1–2.5 and Sections 3.3–3.4 of `QUASAR.tex`, together with the scenario/run counts of Table 1 (`tab:test_parameters`) and the structural rank-sum identities behind Table 2 (`tab:rank_sums`). Reusable Bessel-corrected sample covariance and diagonal ridge regularization theory is factored into `PaperLib.Statistics.SampleCovariance`.
- **Components outside formal scope**:
  1. Initial population generators named in prose without explicit construction formulas (Sobol, Latin Hypercube, uniform random, and Hyperellipsoid Density sequences, §2.1);
  2. A joint population-level Markov transition kernel coupling random draws across generations (the formalization models the individual Gaussian/mixture/uniform laws and the per-realization step `quasarGenStep` / `quasarTrajectory`);
  3. The specific parameter value lists in Table 1 (`D ∈ [10, 30, 50, 100]`, `N ∈ [100, 250, 500, 1000, 5000]`, `g_max = 100`) beyond their scenario counts;
  4. $p$-value and 95% confidence-interval inference procedures behind Tables 3–5 (§3.4.4); and
  5. Empirical CEC2017 benchmark experiments, implementations (`NumPy`, `SciPy`, `MealPy`, `hdim_opt`), plots, and numerical result tables (Tables 2–5) in Sections 3.1–3.2 and 4–7. For Table 2 (`tab:rank_sums`), the formalization verifies that the sample-variant column sum `217 + 223 + 430 = 870` matches `145 * 6` under tie-averaged Friedman ranking over 3 optimizers, whereas the dimension-variant column sums to `150 + 229 + 305 = 684` rather than the tie-averaged `116 * 6 = 696` (non-averaged competition ranking under exact median ties can yield sums strictly below `696`, as illustrated by `exists_competitionRank_sum_lt`).

## Module Map

| Source section | Lean module | Contents |
|:--- |:--- |:--- |
| §2.1–2.2 (`QUASAR.tex:145–188`) | `Papers/arxiv_2511_13843/Mutation.lean` | Search box `boxSet`, `MutationStrategy` probabilities, `Spooky-Best`/`Spooky-Current`/`Spooky-Random` operators, local Gaussian law `N(0, 0.33²)`, bimodal global Gaussian mixture `globalMutationMixture`, and literal sum/convolution analysis |
| §2.3–2.4 (`QUASAR.tex:190–212`) | `Papers/arxiv_2511_13843/CrossoverSelection.lean` | Fitness ranking `indivRank`, linearly decaying `crossoverRate` (`∈ [0.33, 1]`), binomial crossover with `boxSet` closure and uniform coordinate probability, greedy elitism, and `N = 4, D = 2` witness |
| §2.5 (`QUASAR.tex:214–266`) | `Papers/arxiv_2511_13843/Reinitialization.lean` | Decaying probability `reinitProb`, top-`M` elite mean and ridge-regularized covariance `topEliteCov`, Gaussian noise convolution `hasLaw_reinitNoisySample`, Euclidean clipping `clipToBox`, `quasarGenStep`/`quasarTrajectory` with antitone `popMinCost`, and `D = 2, N = 8, M = 2` witness |
| §2.5 covariance support | `PaperLib/Statistics/SampleCovariance/Basic.lean` | General Bessel-corrected sample covariance `besselSampleCov`, quadratic form, centered rank bound `rank ≤ card κ - 1`, small-sample singularity (`card κ ≤ card ι`), `diagRidgeCov`, spectral shift `eigenvalues₀_diagRidgeCov_eq`, and `Fin 2` witnesses |
| §3.3–3.4, Tables 1–2 (`QUASAR.tex:285–371`) | `Papers/arxiv_2511_13843/StatisticalAnalysis.lean` | Trial run totals, scenario median `centralSampleMedian`, tie-averaged Friedman rank sums (`sum_friedmanRankSum`), geometric mean error factor `R_error`/`R̄_error` (AM-GM, quotient, transitivity, subgroup balance), runtime ratios `R_time`, and Wilcoxon signed-rank `W⁺`/`W⁻`/`W` |
| §2.2, §2.5, §3.3.1, Table 2 | `Papers/arxiv_2511_13843/Errata.lean` | Counterexamples, boundary notes, and adjusted formulations for `QUASAR.tex:171`, `293`, `357–370`, and `235/406` |

Top-level umbrella module: `Papers/arxiv_2511_13843.lean`.

## Key Formalized Results

1. **Bimodal global mutation repair (`Mutation.lean`, `Errata.lean`)**: The literal expression `N(0.5, 0.25²) + N(-0.5, 0.25²)` has total mass `2 ≠ 1` as a measure sum and collapses to the strictly unimodal law `N(0, 1/8)` under independent convolution. Replacing it with the equal-weight two-component mixture `(1/2) N(0.5, 0.25²) + (1/2) N(-0.5, 0.25²)` yields a probability measure with mean `0`, variance `5/16 > 0.33²`, and genuine symmetric peaks at `±0.5` strictly exceeding its central density at `0`.
2. **Rank-based crossover and elitism (`CrossoverSelection.lean`, `Reinitialization.lean`)**: For `N ≥ 2`, `rawCrossoverRate` averages `1/2` over all ranks and `crossoverRate` maps rank `0` to `1` and worst rank `N - 1` to `0.33`. Because the worst-33% reinitialization rank threshold `N - ⌊0.33 N⌋` is at least `1` for every `N ≥ 1`, the best-ranked individual is never overwritten by reinitialization, ensuring `popMinCost f (quasarTrajectory ... g)` is antitone in generation `g`.
3. **Covariance singularity and ridge stabilization (`SampleCovariance/Basic.lean`, `Reinitialization.lean`)**: For `M ≤ D` (`1 ≤ D`), the unregularized Bessel-corrected sample covariance `besselSampleCov` of `M` elite points has rank at most `M - 1 < D` and vanishes in determinant; adding `ε I` (`ε > 0`, defaulting to `10⁻¹²`) shifts every sorted eigenvalue by `+ε`, guarantees strict positive definiteness (`det > 0`), and remains positive definite upon adding the nonnegative diagonal exploration-noise covariance `reinitNoiseCov`.
4. **Statistical comparison laws (`StatisticalAnalysis.lean`)**: Proves exact rank-sum conservation `∑ a, friedmanRankSum scores a = K * m * (m + 1) / 2` under tie-averaged ranks, exact quotient/transitivity/AM-GM identities for `R_error`, equivalence of `sampleMean` and total-sum runtime ratios `R_time`, and `wilcoxonWPlus_add_wilcoxonWMinus` (`W⁺ + W⁻ = m * (m + 1) / 2`) with magnitude ties and zero differences.
