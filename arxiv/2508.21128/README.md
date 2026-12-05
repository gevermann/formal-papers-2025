# Detection of Collective and Point Anomalies in the Presence of Trend and Seasonality

Lean 4 formalization of Yiyin Zhang, Florian Pein, and Idris A. Eckley,
*"Detection of collective and point anomalies in the presence of trend and seasonality"*
(`arXiv:2508.21128v1`, `main.tex` compiled lines `1–2686`), proved
entirely inside `namespace Papers.arxiv_2508_21128` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Detection of collective and point anomalies in the presence of trend and seasonality*
- **Author(s)**: Yiyin Zhang, Florian Pein, Idris A. Eckley
- **Copyright**: Copyright © 2026 Yiyin Zhang, Florian Pein, Idris A. Eckley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21128 (`arXiv:2508.21128v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axiom profile**: Every declaration in `Papers/arxiv_2508_21128.lean` and
  `Papers/arxiv_2508_21128/*.lean` is proved strictly under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Theoretical vs. algorithmic scope (Section 3, `main.tex:571`)**: In accordance with Section 3 of
  the source paper, the consistency proofs (`Settings 1–3`, `Propositions 1–6`, and `Theorem 1`)
  formalize `stadTheoreticalEstimate` for collective-anomaly time series (`O = ∅`) using ordinary
  least squares (`l2TrendEstimate`) and the initial sample median (`centralSampleMedian`) rather than
  Tukey's biweight M-estimator (`tukeyBiweight`), IRLS optimization (Appendix C), or GCV cubic
  smoothing splines (Section 2.5.1). Both `tukeyBiweight` and `capaCostWithPoints` are defined in
  [`Papers/arxiv_2508_21128/Model.lean`](Papers/arxiv_2508_21128/Model.lean); empirical simulation
  studies (Section 4), electricity-price data experiments (Section 5), and pseudocode/IRLS listings
  (Appendices A–C) are omitted.
- **Statement clarifications & non-vacuity**: Statement clarifications for `arXiv:2508.21128v1`—covering
  CAPA penalty exponents and quadratic variance scaling, squared jump magnitudes, ambient sample-size
  factors, lag-ratio/proportionality conditions, differenced subsampling grid inheritance, minor-term
  bounds, Gaussian CDF nonnegativity, and seasonal `L²` variance scaling—are documented under
  `## Formalization Notes` below with exact compiled line references and compiling Lean
  counterexamples in
  [`Papers/arxiv_2508_21128/ErrataCounterexamples.lean`](Papers/arxiv_2508_21128/ErrataCounterexamples.lean)
  and
  [`Papers/arxiv_2508_21128/ErrataSeasonality.lean`](Papers/arxiv_2508_21128/ErrataSeasonality.lean).
  Joint satisfiability of all hypotheses of `theorem_main` on a concrete quadratic-trend,
  alternating-seasonal, collective-anomaly STAD family is verified in
  [`Papers/arxiv_2508_21128/MainTheoremWitness.lean`](Papers/arxiv_2508_21128/MainTheoremWitness.lean)
  under standard Lean axioms.

## Shared Upstream Carriers

Definitions and proofs are built directly on canonical upstream types:
- Finite-dimensional Euclidean inner-product spaces, multiple OLS projections, and Gram matrices:
  `EuclideanSpace ℝ (Fin m)`, `Matrix (Fin m) (Fin d) ℝ`,
  `PaperLib.Statistics.LinearModel.{MultipleOLS,GaussianProjection}`,
  `PaperLib.LinearAlgebra.Matrix.{Adjugate,OrthogonalProjectionMinor}`, and
  `PaperLib.Probability.Concentration.GaussianQuadraticForm`.
- Gaussian laws, CDF/quantile bounds, and order statistics / sample medians:
  `Mathlib.Probability.Distributions.Gaussian.{Real,Multivariate}`,
  `Mathlib.Probability.Moments.SubGaussian`,
  `TauCeti.Probability.Distributions.Gaussian.{Basic,Cdf,Quantile,Affine,Projection}`,
  `TauCeti.Data.Fin.Tuple.OrderStatistic`, and `PaperLib.Statistics.Nonparametric.SampleMedian`.

## Section-to-Module Mapping

| Source location (`main.tex` `arXiv:2508.21128v1`) | Formalized content | Lean module |
| :--- | :--- | :--- |
| Umbrella re-export | Re-exports all 15 paper modules | [`Papers/arxiv_2508_21128.lean`](Papers/arxiv_2508_21128/) |
| Sections 2.1–2.6, Section 3, Assumptions 1–7, Settings 1–3 | `AnomalyPartition`, design matrices, `iqrScaleEstimate`, `capaCost`, `capaMinimizer`, `samplingUnion`, `selectTrendAndAnomalies`, `centeredSeasonVector`, `stadTheoreticalEstimate`, `STADNoiseModel`, assumptions, settings | [`Papers/arxiv_2508_21128/Model.lean`](Papers/arxiv_2508_21128/Model.lean) |
| Appendix D.1 (`Proposition 1`), Appendix D.2 (`Lemma 1`) | IQR scale concentration (`proposition_varianceEstimate*`) and lag-`D` differencing decomposition + Gaussian covariance (`lemma_differencedSequence`) | [`Papers/arxiv_2508_21128/VarianceAndDiff.lean`](Papers/arxiv_2508_21128/VarianceAndDiff.lean) |
| Appendix D.3.1–D.3.2 (`Lemmas 2–3`, `Lemmas 5–7`) | Subsegment anomaly intersection (`lemma_intersectionAnomaly`), subsampling probability (`prob_exists_good_sample`), Gauss-reduction identities (`lemma_simplifyM`, `lemma_differencemterms`, `lemma_calculatemterms`) | [`Papers/arxiv_2508_21128/SamplingAndDeterminant.lean`](Papers/arxiv_2508_21128/SamplingAndDeterminant.lean) |
| Appendix D.3.2 (`Lemma 4`, `Lemma 8`, `Lemma 9`) | Gram determinant bounds (`lemma_determinant_setting*`), trace bounds (`lemma_trace_setting*`), single-sample & uniform OLS trend concentration (`lemma_trendEstimation_*`) | [`Papers/arxiv_2508_21128/MatrixAndTrendSingle.lean`](Papers/arxiv_2508_21128/MatrixAndTrendSingle.lean) |
| Appendix D.3.3–D.3.4 (`Lemmas 10–15`) | Uniform projection noise (`lemma_noiseLin_*`), polynomial mixed term (`lemma_mixedtermNoisePolynomial`), cost reduction / extra-CP / step-vs-polynomial / missing-CP bounds | [`Papers/arxiv_2508_21128/NoiseAndMissCp.lean`](Papers/arxiv_2508_21128/NoiseAndMissCp.lean) |
| Appendix D.3.4 (`Lemmas 16–18`) | Tolerance cast / degree promotion helpers, local cost bounds (`lemma_T1k`, `lemma_T2k`), global CAPA cost gap (`lemma_differenceCosts`), interval-splitting helpers | [`Papers/arxiv_2508_21128/CostAndFinalTrend.lean`](Papers/arxiv_2508_21128/CostAndFinalTrend.lean) |
| Appendix D.3 (`Propositions 2–3`, deterministic) | Fixed-realization CAPA localization (`proposition_withinSetB_det`) and `O(σ₀² log n)` trend error bound | [`Papers/arxiv_2508_21128/FinalTrend.lean`](Papers/arxiv_2508_21128/FinalTrend.lean) |
| Appendix D.3 (`Propositions 2–3`, probabilistic) | Finite-sample uniform and asymptotic `Propositions 2–3` in `Setting 1(a)` and `Setting 1(b)`, plus `stadInitialTrend` degree bridges | [`Papers/arxiv_2508_21128/FinalTrendProb.lean`](Papers/arxiv_2508_21128/FinalTrendProb.lean) |
| Appendix D.4 (`Lemmas 20–24`) | Standard Gaussian density/CDF lower bounds (`lemma_boundphi`, `lemma_boundPhi`), residue cardinality (`lemma_sizeOfV0`), reference median tail & anticoncentration (`lemma_boundTildeq`, `lemma_boundSuccessProbability`) | [`Papers/arxiv_2508_21128/SeasonalityMedian.lean`](Papers/arxiv_2508_21128/SeasonalityMedian.lean) |
| Appendix D.4 (`Lemma 19`, `Proposition 4`) | Uniform seasonal median intervals (`lemma_medianInterval*`) and fixed/uniform `O(σ₀² log n)` seasonal `L²` estimation (`proposition_estSeasonality*`) | [`Papers/arxiv_2508_21128/Seasonality.lean`](Papers/arxiv_2508_21128/Seasonality.lean) |
| Appendix D.5–D.6 (`Setting 3`, `Propositions 5–6`, bridges) | Final anomaly localization and `L²` error (`proposition_goodFinalAnomalyDetection`, `proposition_goodFinalAnomalyEstimate`), `L² → L^∞` polynomial inequality, lag-`D` recovery bridge | [`Papers/arxiv_2508_21128/AnomalyAndBridge.lean`](Papers/arxiv_2508_21128/AnomalyAndBridge.lean) |
| Section 3, Appendix D.6 (`Theorem 1`) | End-to-end finite-sample (`theorem_main_finite`) and asymptotic (`theorem_main`) consistency of `stadTheoreticalEstimate` | [`Papers/arxiv_2508_21128/MainTheorem.lean`](Papers/arxiv_2508_21128/MainTheorem.lean) |
| Intended-domain non-vacuity check | Concrete quadratic-trend, alternating-seasonal, collective-anomaly STAD model family (`exists_theorem_main_intended_witness`, `theorem_main_intended_nonvacuous`) | [`Papers/arxiv_2508_21128/MainTheoremWitness.lean`](Papers/arxiv_2508_21128/MainTheoremWitness.lean) |
| Statement clarifications & counterexamples (items 1–6, 8) | Compiling witnesses illustrating CAPA penalty, jump-length, ambient-length, Lemma 1/7/22, and lag-bridge repairs in `## Formalization Notes` | [`Papers/arxiv_2508_21128/ErrataCounterexamples.lean`](Papers/arxiv_2508_21128/ErrataCounterexamples.lean) |
| Seasonality variance-scaling counterexamples (item 7) | Asymptotic witnesses (`counterexample_prop4_unsquared_*`, `counterexample_thm1_unsquared_sigma0_step`) for `σ₀²` scaling in Proposition 4 and Theorem 1 | [`Papers/arxiv_2508_21128/ErrataSeasonality.lean`](Papers/arxiv_2508_21128/ErrataSeasonality.lean) |

## Formalization Notes

All line numbers and equation references below refer strictly to the compiled text of
`main.tex` (`arXiv:2508.21128v1`, lines `1–2686`). Every
clarification is accompanied by a compiling counterexample on the paper's canonical carriers in
[`Papers/arxiv_2508_21128/ErrataCounterexamples.lean`](Papers/arxiv_2508_21128/ErrataCounterexamples.lean)
and
[`Papers/arxiv_2508_21128/ErrataSeasonality.lean`](Papers/arxiv_2508_21128/ErrataSeasonality.lean),
with the corresponding repaired statement used across
[`Papers/arxiv_2508_21128/Model.lean`](Papers/arxiv_2508_21128/Model.lean)–[`Papers/arxiv_2508_21128/MainTheorem.lean`](Papers/arxiv_2508_21128/MainTheorem.lean).

### 1. CAPA Penalty Exponent, Scale Homogeneity, and Degree-Penalty Floor

- **Compiled source**: `main.tex:308–317` (Equations (12) and (13)),
  `main.tex:434` (Equation (23)), and `main.tex:1946–1973, 2015, 2022, 2091, 2098`
  (Lemmas 16 and 18).
- **Clarification**: Equations (12) and (13) write
  the CAPA penalty as `K̃ λ_coll σ̂₀² log(n)` (exponent `1` on `log n` instead of `log(n)^{1+δ}`
  with `δ > 0`), whereas the proof steps in `main.tex:1765, 1887, 2609, 2612` rely on
  `λ_coll σ̂₀² log(n)^{1+δ}` so the penalty strictly dominates `O(σ₀² log n)` noise projections.
  Conversely, `main.tex:1965–1973, 2015, 2022, 2091, 2098` write linear `σ̂₀` alongside
  `log(n)^{1+δ}`, and `main.tex:434, 1946` add a linear-in-`σ̂₀` degree penalty `Q̃ σ̂₀ log(n)`
  without bounding `σ₀` away from zero across `n`.
- **Counterexamples**:
  - `Papers.arxiv_2508_21128.counterexample_unrepaired_capa_log_penalty`: at `δ = 0`, even for a
    bounded-projection vector `e` satisfying `noiseProjQuad ≤ 5 log n`, adding a spurious
    single-point segment `(0, 1]` yields a strictly negative extra-changepoint cost difference and
    strictly decreases `capaCost` below the empty partition.
  - `Papers.arxiv_2508_21128.counterexample_unrepaired_capa_linear_sigmaHat`: replacing `σ̂₀²` by
    linear `σ̂₀` (`capaCostLinearSigma`) breaks scale homogeneity for every `n ≥ 3` (at
    `σ₀ = σ̂₀ = √(log n) + 1`, `δ = 1 / 2`), allowing a spurious partition
    `A_split ∉ goodAnomalySet` to attain strictly lower penalized cost than
    `AnomalyPartition.empty`.
- **Repaired formalization**: `capaCost` and `capaCostWithPoints` use `sigmaHat ^ 2 * (Real.log n) ^ (1 + δ)` (`0 < δ`), and `theorem_main` includes a uniform noise lower floor `0 < σ_min ≤ (model n).σ₀` so the degree penalty `d * sigmaHat * log n ≤ C₅ σ_min⁻¹ d σ₀² log n` is dominated asymptotically by `σ₀² (log n)^{1 + δ}`.

### 2. Squared Jump Magnitude in Minimum Segment-Length Assumptions

- **Compiled source**: `main.tex:530` (Assumption 1, Equation (30)),
  `main.tex:1013, 1017` (Assumption 5).
- **Clarification**: Both assumptions write `e_k - b_k ≥ (σ₀² / μ_k) log(n)^{1+δ+δ̃}` (and
  `b_{k+1} - e_k ≥ (σ₀² / μ_k) log(n)^{1+δ+δ̃}`) with an unsquared denominator `μ_k`. For negative
  jumps (`μ_k < 0`), the right-hand side is negative so the inequality holds automatically for any
  nonempty segment; for small positive jumps (`0 < μ_k < 1`), the unsquared bound understates the
  minimum detectable segment length `Θ((σ₀² / μ_k²) (log n)^{1+δ+δ̃})`.
- **Counterexamples**:
  - `Papers.arxiv_2508_21128.counterexample_unsquared_mu_negative`: with `μ 0 = -1` on `(4, 5]`
    (`n ≥ 10`, `D = 2`), the unsquared inequality and all separation/lag bounds hold, yet on
    noiseless `Y = A.signal μ` `capaMinimizer` outputs `K = 0`.
  - `Papers.arxiv_2508_21128.counterexample_unsquared_mu_small_positive`: for any `Q` and
    `0 < γ < 1`, for all sufficiently large `n` with `L = ⌈(log n)^3⌉` and positive jump
    `μ 0 = (log n)⁻¹`, the unsquared condition, all gap/lag bounds, and
    `AnomalyLengthCombinedAssump A Q γ` hold, yet the total anomaly energy `L μ_0²` falls below the
    CAPA penalty so `capaMinimizer` returns `K = 0`.
- **Repaired formalization**: `SegmentLengthAssump` and `SegmentLengthTrendAssump` require
  `μ k ≠ 0` and `(σ₀ ^ 2 / μ k ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde)`. (In addition,
  `theorem_main` retains `3 * 4 ^ (Q_grid.sup id + 1) ≤ (A n).stop j - (A n).start j`—and
  `proposition_goodFinalAnomalyDetection` / `proposition_goodFinalAnomalyEstimate` retain
  `3 * 4 ^ (Q + 1)`—so the `4 ^ (d + 1)` floor inside `kappaBound` satisfies `3 * κ_j ≤ e_j - b_j`
  even if `μ n j` is not bounded above across `n`.)

### 3. Ambient Sample-Size Factor in Total Anomaly-Length Bounds

- **Compiled source**: `main.tex:546` (Assumption 2),
  `main.tex:1024` (Assumption 6), and `main.tex:2325` (Assumption 7).
- **Clarification**: Each assumption bounds `∑_{k=1}^K (e_k - b_k)` by `< γ / max(4(Q+1), 8)`,
  `< γ / (2(Q+1))`, or `< 1/8` without multiplying the right-hand side by the ambient series length
  `n` (or `m_n`). Since every nonempty anomaly segment has integer length `e_k - b_k ≥ 1`, no
  nonempty anomaly partition (`K ≥ 1`) satisfies an unscaled bound `< 1`.
- **Counterexample**:
  - `Papers.arxiv_2508_21128.counterexample_omitted_ambient_length`: proves that every
    `A : AnomalyPartition n` with `1 ≤ A.K` has `1 ≤ (A.totalLength : ℝ)` and therefore violates
    all three unscaled upper bounds for every `Q : ℕ` and `γ < 1`.
- **Repaired formalization**: `AnomalyLengthCombinedAssump`, `AnomalyLengthTrendAssump`, and
  `AnomalyLengthSeasonAssump` multiply the upper bounds by `(n : ℝ)` (or `(m : ℝ)`), matching the
  proofs at `main.tex:1160, 2389, 2400`.

### 4. Lag-Ratio Condition and Explicit Differenced Grid Condition in Lemma 1

- **Compiled source**: `main.tex:1028–1038, 1099` (Lemma 1).
- **Clarification**: Lemma 1 deduces `Assumptions 3, 5, 6` on the lag-`D` differenced series `Y_D`
  (of length `n - D` with `2K` segments) solely from `Assumptions 1, 2, 3` on `Y`. When `D` is large
  relative to `n`, doubling total anomaly length on `n - D` can exceed the `AnomalyLengthTrend`
  threshold `γ (n - D) / (2((Q - 1) + 1))`. Moreover, even when `(max 2 (Q + 1)) * D ≤ n` holds,
  `GridBandQAssump A Q B_grid Q_grid γ` does not imply `GridBandQAssump A_D (Q - 1) B_grid
  (Q_grid.image (· - 1)) γ` because `A_D` has `2K` segments on shorter length `n - D`.
- **Counterexamples**:
  - `Papers.arxiv_2508_21128.counterexample_lemma1_anomalyLengthTrend_large_D`: at `n = 1000`,
    `P = 10`, `D = 370`, `Q = 2`, `A = (460, 540]`, `μ = 100`, `γ = 99 / 100`, `Assumptions 1` and
    `2` hold on `A`, yet `A_D.totalLength = 160 > 157.5 = (n - D) / 4`, refuting
    `AnomalyLengthTrendAssump A_D (Q - 1) γ'` for every `γ' < 1`.
  - `Papers.arxiv_2508_21128.counterexample_lemma1_gridBandQ_not_inherited`: at `n = 1000`,
    `P = 10`, `D = 100`, `Q = 1`, `B_grid = {3}`, `Q_grid = {1}`, `A = (450, 460]`, `γ = 4 / 5`,
    `Assumptions 1, 2, 3` and `(max 2 (Q + 1)) * D ≤ n` all hold, yet `GridBandQAssump` fails on
    `A_D` for `B_grid = {3}`.
- **Repaired formalization**: `lemma_differencedSequence` includes `(max 2 (Q + 1)) * D ≤ n`, and
  `theorem_main` explicitly assumes `GridBandQAssump` for `diffAnomalyPartition` (`hGridDiff`).

### 5. Minor-Term Index, Absolute Value, and Differenced Exponent in Lemma 7 and (27)

- **Compiled source**: `main.tex:1367–1375, 1437` (Lemma 7) and
  `main.tex:1521–1524` (third condition on `B` in the proof of Lemma 4).
- **Clarification**:
  1. Lemma 7 states `m_i^{(s)}(v) ≥ (B L / n)^{2^{s-1}}` (and `((D / n) B L / n)^{2^{s-1}}` in
     Setting 1(b)) without absolute values and for arbitrary `i` instead of `i = s`. With `w_1 < w_2`,
     alternating minor determinants become negative for `s = 2` (0-based `s = 1`), and for
     off-diagonal `i > s` (e.g., `i = 2, s = 1`, 0-based `i = 1, s = 0`) `|m_i^{(s)}(v)|` can be
     strictly smaller than `(B L / n)^{2^{s-1}}`.
  2. In the third condition on `B` (`main.tex:1523`), the right-hand side retains `(D / n)^{2^{s-1}}`
     instead of `(D / n)^{2^s}`, whereas the squared minor sum on the left scales with `(D / n)^{2^s}`.
- **Counterexamples**:
  - `Papers.arxiv_2508_21128.counterexample_lemma7_sign_s_eq_two`: at 0-based `s = 1, i = 1`
    (`n = 10, B = 1, L = 2, w = (2, 6)`), `mTerm (fSettingA 10) 1 1 (mkTree 1 w) = -2 / 5 < 0`.
  - `Papers.arxiv_2508_21128.counterexample_lemma7_i_ne_s`: at 0-based `s = 0, i = 1`
    (`n = 10, B = 1, L = 3, w 0 = 1`), `|mTerm (fSettingA 10) 0 1 (mkTree 0 w)| = 1 / 10 < 3 / 10`.
  - `Papers.arxiv_2508_21128.counterexample_eq27_exponent_mismatch`: at 0-based `s = 1` (`D = 1`,
    `B = 4`, `L = n / 8`), the left-hand side of the third condition on `B` (`main.tex:1523`) is
    `O((D / n)^4)` and drops strictly below `C_tilde3 * (D / n)^2` for all large `n`.
- **Repaired formalization**: `lemma_calculatemterms_settingA` and `lemma_calculatemterms_settingB`
  prove the lower bound on `|mTerm f s s (mkTree s w)|` (diagonal `i = s` and absolute value), and
  `lemma_determinant_settingB_bound` in
  [`Papers/arxiv_2508_21128/MatrixAndTrendSingle.lean`](Papers/arxiv_2508_21128/MatrixAndTrendSingle.lean)
  establishes the Gram determinant lower bound directly via Cauchy–Binet and Vandermonde minors.

### 6. Nonnegativity Hypothesis `0 ≤ x` in Gaussian CDF Lower Bound (`Lemma 22`)

- **Compiled source**: `main.tex:2421–2426` (Lemma 22).
- **Clarification**: States `Φ(x) ≥ 1 / 2 + 5 / (6 √(2π)) * x` for all `x ≤ 1`, omitting `0 ≤ x`.
  For negative arguments such as `x = -1`, `Φ(-1) < 1 / 2 - 5 / (6 √(2π))` because
  `∫_0^1 φ(t) dt > 5 / (6 √(2π))`.
- **Counterexample**:
  - `Papers.arxiv_2508_21128.counterexample_lemma22_negative_x`: proves `(-1 : ℝ) ≤ 1` and
    `cdf (gaussianReal 0 1) (-1) < 1 / 2 + 5 / (6 * Real.sqrt (2 * Real.pi)) * (-1)`.
- **Repaired formalization**: `lemma_boundPhi` in
  [`Papers/arxiv_2508_21128/SeasonalityMedian.lean`](Papers/arxiv_2508_21128/SeasonalityMedian.lean)
  explicitly assumes `0 ≤ x` and `x ≤ 1`.

### 7. Quadratic Noise-Variance Scaling `σ₀²` in Seasonality Estimation

- **Compiled source**: `main.tex:2349` (Proposition 4) and
  `main.tex:2675` (seasonal estimation bound in the proof of Theorem 1).
- **Clarification**: Both statements write `∑_{l=1}^n (ŝ_l - s_l)^2 ≤ C_{20} log(n) σ₀` with linear
  `σ₀` rather than `σ₀²`. Because `centeredSeasonVector` is positively 1-homogeneous in the
  observations and `Setting 2` permits deterministic remainder `R` of magnitude
  `C₁₉ √(log(n)/n) σ₀`, the squared `L²` estimation error scales quadratically with `σ₀`.
- **Counterexamples** (in [`Papers/arxiv_2508_21128/ErrataSeasonality.lean`](Papers/arxiv_2508_21128/ErrataSeasonality.lean)):
  - `Papers.arxiv_2508_21128.counterexample_prop4_unsquared_sigma0`: for any `C₁₉, C₂₀ > 0`,
    fixing `σ₀ = 8 C₂₀ / C₁₉² + 1`, `P = 2`, `A_n = empty`, `S_n = 0`, `b_n = 0`, and alternating
    `R_n(i) = ± C₁₉ √(log(n)/n) σ₀` satisfies all `Setting 2` assumptions (`1 ≤ n`), yet
    `P({‖ŝ - S‖₂² ≤ C₂₀ log(n) σ₀}) → 0` as `n → ∞`.
  - `Papers.arxiv_2508_21128.counterexample_prop4_unsquared_varying_sigma0`: with growing
    `σ₀(n) = n + 1`, all `Setting 2` assumptions hold while `P({‖ŝ - S‖₂² ≤ C₂₀ log(n) σ₀(n)}) → 0`
    simultaneously for every constant `C₂₀ > 0`.
  - `Papers.arxiv_2508_21128.counterexample_thm1_unsquared_sigma0_step`: for any `C₂₀, C₃ > 0`,
    at small `σ₀ = C₂₀ / (16 C₃)` and `R_n(i) = ± √(5 C₃) √(log(n)/n) σ₀`, all `Setting 2`
    assumptions hold yet `P({‖ŝ - S‖₂² ≤ C₂₀ log(n) σ₀ ∧ C₃ σ₀² log n < ‖ŝ - S‖₂²}) → 1` as
    `n → ∞`, refuting the `main.tex:2675 → 2685` implication.
- **Repaired formalization**: `proposition_estSeasonality` and `theorem_main` prove the
  scale-homogeneous `C₂₀ * σ₀ ^ 2 * Real.log n` bound.

### 8. Lag-Scaling Bridge (`c_D n ≤ D`) and `O(√(log(n)/n) σ₀)` Supremum Rate

- **Compiled source**: `main.tex:2643–2651, 2667–2671` (Proof of Theorem 1).
- **Clarification**: In Step 1 → Step 2, the proof claims that an `L²` polynomial error bound on the
  lag-`D` differenced series implies `max_i |(T - β₀ - X β̂_D)_i| ≤ C̃_3 σ₀² log n` and therefore
  satisfies Setting 2 (`main.tex:2336`), and in Step 2 → Step 3 likewise writes
  `max_i |(T̂ - T)_i| ≤ C̃_5 σ₀² log n`. Two ingredients are missing:
  1. If the lag ratio `D / n → 0` (e.g., `D = 1`), the differenced `L²` norm attenuates linear and
     higher-order trend coefficients by `D / n`, so the full-series error `‖T - β₀ - X β̂_D‖_∞` can
     still grow like `n √(log(n)/n) σ₀` while the differenced `L²` error stays `σ₀² log n`.
  2. Even on the full series, the `L²`-to-`L^∞` polynomial inequality scales as
     `O(√(log(n)/n) σ₀)` (matching Setting 2 at `main.tex:2336`), whereas `C̃ σ₀² log n` does not
     decay as `n → ∞`.
- **Counterexample**:
  - `Papers.arxiv_2508_21128.counterexample_diff_to_full_trend_bridge_small_D`: for linear trend
    `Q = 1` with `D = 1` and `β_D = n √(log(n)/(n - 1)) σ₀`, the differenced `L²` norm equals
    `σ₀² log n`, yet the endpoint error `|(X (0, β_D))_{n-1}|` exceeds any `C₁₉ √(log(n)/n) σ₀`,
    and simultaneously `C_tilde σ₀² log n` exceeds `C₁₉ √(log(n)/n) σ₀` for all large `n`.
- **Repaired formalization**: `theorem_main` explicitly requires a proportional lag ratio `0 < c_D`
  with `c_D * (n : ℝ) ≤ (D n : ℝ)` eventually, and `Papers/arxiv_2508_21128/AnomalyAndBridge.lean`
  proves the exact `O(√(log(n)/n) σ₀)` uniform polynomial supremum bounds
  (`poly_sup_Icc_le_of_sum_sq_le` and `diffPoly_sup_sub_const_le`).
