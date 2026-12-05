# The Art of Misclassification: Too Many Classes, Not Enough Points (`arXiv:2502.08041v1`)

Lean 4 formalization of the mathematical definitions, lemmas, and theorems in Mario Franco, Gerardo Febres, Nelson Fernández, and Carlos Gershenson, *The Art of Misclassification: Too Many Classes, Not Enough Points* (`arXiv:2502.08041v1`). All results are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Threshold Neighborhood Self-Inclusion (`Classificability.tex:396` vs. `Classificability.tex:501`, Section 4 & Section 5, Lemma 3 `lemma:class_converges_th_0`)**:
   - **Source text**: In Section 4 (`Classificability.tex`, line 396), the $\theta$-neighborhood around $\bar{x}$ is printed with a punctured dataset domain:
     $$\mathcal{B}(\bar{x}, \theta) = \left\{ (\bar{y}, \gamma) \mid \lVert \bar{y} - \bar{x} \rVert < \theta,\ (\bar{y}, \gamma) \in D \setminus \{\bar{x}\} \right\}.$$
     However, in Section 5, Lemma 3 (`lemma:class_converges_th_0`, `Classificability.tex`, line 501), the proof states that for sufficiently small $\epsilon > 0$, $\forall (\bar{x}, \alpha) \in D,\ \mathcal{B}(\bar{x}, \epsilon) = \{\bar{x}\}$, so that $\mathcal{H}(\bar{x}, \epsilon) = 0$ and $\widehat{\mathscr{C}_D}(\theta) \to 1$ as $\theta \to 0^+$.
   - **Note**: For any finite dataset $D = \{(x_1, \alpha_1), \dots, (x_n, \alpha_n)\}$ with pairwise distinct points in a metric space, let $\theta_0 = \min_{i \ne j} \mathrm{dist}(x_i, x_j) > 0$. Under the punctured definition $D \setminus \{\bar{x}_i\}$, whenever $0 < \theta \le \theta_0$, every neighborhood $\mathcal{B}(\bar{x}_i, \theta)$ is empty, so $\hat{p}(\bar{x}_i, \alpha) = 0$ for every class $\alpha \in \Gamma$, giving $1 - \max_\alpha \hat{p}(\bar{x}_i, \alpha) = 1$ and $\widehat{\mathscr{C}_D}(\theta) = 0$ rather than $1$.
   - **Formalization & Counterexample**: In [`Defs.lean`](Papers/arxiv_2502_08041/Defs.lean), `thresholdBall` defines $\mathcal{B}(\bar{x}, \theta) = \{ j \in \mathrm{Fin}\, n \mid \mathrm{dist}(x_j, \bar{x}) < \theta \}$ over all dataset indices (including $\bar{x}$ itself when $\bar{x} = x_i$ and $\theta > 0$), which preserves $\mathcal{B}(x_i, \theta) = \{i\}$ for $0 < \theta \le \theta_0$ and makes Lemma 3 (`empClassificability_tendsto_one_ae`, `prob_empClassificability_tendsto_one_eq_one` in [`FiniteSampleLimits.lean`](Papers/arxiv_2502_08041/FiniteSampleLimits.lean)) hold unconditionally. [`FiniteSampleLimits.lean`](Papers/arxiv_2502_08041/FiniteSampleLimits.lean) also formalizes the literal punctured formula (`puncturedThresholdBall`, `puncturedEmpClassificability`) and proves on the two-point dataset `errataCounterexampleDataset` $= \{(0, 0), (1, 1)\} \subset \mathbb{R} \times \mathrm{Fin}\, 2$ that `puncturedThresholdBall_errataCounterexample_eq_empty` holds for all $0 < \theta \le 1$, yielding `puncturedEmpClassificability_counterexample` ($\widehat{\mathscr{C}_D}^{\mathrm{punct}}(\theta) = 0$) and `puncturedEmpClassificability_tendsto_zero` ($\lim_{\theta \to 0^+} \widehat{\mathscr{C}_D}^{\mathrm{punct}}(\theta) = 0 \ne 1$).

## Source & Attribution

- **Title**: *The Art of Misclassification: Too Many Classes, Not Enough Points*
- **Author(s)**: Mario Franco, Gerardo Febres, Nelson Fernández, Carlos Gershenson
- **Copyright**: Copyright © 2025 Mario Franco, Gerardo Febres, Nelson Fernández, Carlos Gershenson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08041 (`arXiv:2502.08041v1`); DOI: https://doi.org/10.1140/epjds/s13688-025-00565-7; EPJ Data Science, 14(1):49, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2502_08041.lean`](Papers/arxiv_2502_08041/): Top-level export module for `Papers.arxiv_2502_08041`.
- [`Papers/arxiv_2502_08041/Defs.lean`](Papers/arxiv_2502_08041/Defs.lean): Core mathematical definitions from Sections 3–6:
  - Product-space class density extension `extendClassDensity` (Section 3, Remark after Definition 1).
  - Finite labeled datasets `LabeledDataset`, prefix sample processes `prefixDataset`, class counts/proportions (`classIndices`, `classCount`, `classProportion`), empirical accuracy `empiricalAccuracy`, expected dataset accuracy `expectedDatasetAccuracy`, and Bayes-optimal models `IsBayesOptimalModel` (Section 3, Definitions 2–3).
  - Relative class probabilities (`relClassProb`, `weightedRelClassProb`), constant-distribution invariant reference density (`constInvariantDensity`), pointwise local entropy (`pointwiseLocalEntropy`), and theoretical classificability limits (`classificabilityLimit`, `normClassificabilityLimit`) (Section 3, Definition 4, and Section 4).
  - Threshold-ball neighborhood `thresholdBall` and empirical estimators `empRelProb`, `empInvariantDensity`, `empLocalEntropy`, and `empClassificability` (Section 4).
  - Deterministic $k$-nearest neighbor sets (`IsKNNSet`, `knnSet`) and empirical $k$-NN estimators `empRelProbKNN`, `empInvariantDensityKNN`, `empLocalEntropyKNN`, and `empClassificabilityKNN` (Section 5).
  - Discrete classification model-space cardinality `modelSpaceSize` ($N = \prod_{d=1}^D r_d$) and sample-density criterion `HasSufficientSampleDensity` ($P \ge 20 N$) (Section 6).
- [`Papers/arxiv_2502_08041/EntropyProperties.lean`](Papers/arxiv_2502_08041/EntropyProperties.lean): Structural identities, bounds, and worked examples:
  - Closed-form constant-density local entropy identity `pointwiseLocalEntropy_constInvariantDensity` ($\mathcal{H}(p, \rho_{\mathrm{const}}(p)) = 1 - \max_\alpha p(\alpha)$) and normalized classificability representation `normClassificabilityLimit_eq_integral_sup` (Sections 3–4).
  - Extreme boundary values `classificabilityLimit_eq_one_of_zero_kl`, `pointwiseLocalEntropy_constInvariantDensity_pure`, `classificabilityLimit_uniform_eq_inv_card`, and `normClassificabilityLimit_uniform_eq_inv_card` (Section 3).
  - Fubini total-integral preservation for product-space class density extensions `integral_extendClassDensity` and `integral_extendClassDensity_of_integral_one` (Section 3).
  - Bayes posterior upper bound `expectedPosteriorAccuracy_le_normClassificabilityLimit` and attainment `expectedPosteriorAccuracy_bayesOptimalClassifier_eq` (Sections 3–4).
  - Simplified empirical local entropy formulas, $[1/|\Gamma|, 1]$ bounds (`empClassificability_mem_Icc`, `empClassificabilityKNN_mem_Icc_of_card`), and simplex continuity (`continuous_constInvariantDensity`, `continuousOn_pointwiseLocalEntropy_constInvariantDensity`) (Sections 4–5).
  - Worked two-class linear density example `linearDensity` on $[0, 1]$ with normalized classificability limit $3/4$ (`normClassificabilityLimit_linearDensity`, Section 2).
  - Monotonicity and exponential lower bound `pow_le_modelSpaceSize` ($m^D \le \prod_{d=1}^D r_d$) for discrete model-space cardinality (Section 6).
- [`Papers/arxiv_2502_08041/AsymptoticConvergence.lean`](Papers/arxiv_2502_08041/AsymptoticConvergence.lean): Iterated asymptotic consistency ($n \to \infty$ followed by $\theta \to 0^+$) for threshold-ball empirical estimators (Section 4):
  - **Lemma 1** (`lemma_p_converges`): almost-sure convergence $\hat{p}_n(x, \alpha) \to p_\theta(x, \alpha)$ via the Strong Law of Large Numbers (`empRelProb_tendsto_ball_ae`) and small-radius convergence $p_\theta(x, \alpha) \to p(x, \alpha)$ for continuous class densities (`ballClassProb_tendsto_weightedRelClassProb`, `ballClassProb_tendsto_relClassProb`).
  - **Lemma 2** (`lemma_rho_converges`): iterated convergence $\hat{\rho}_n(x, \alpha) \to \rho_\theta(x, \alpha) \to \rho(x, \alpha)$ (`empInvariantDensity_tendsto_ball_ae`, `ballInvariantDensity_tendsto_constInvariantDensity`).
  - **Theorem 1** (`theorem_c_converges`, `theorem_c_converges_uniform_prior`): exchangeability reduction (`integral_empClassificability_eq`) and two-stage Dominated Convergence for $\mathbb{E}[\widehat{\mathscr{C}_{D_{n+1}}}(\theta)] \to \mathscr{C}_\Pi^{\mathrm{norm}}$ (`tendsto_expected_empClassificability_atTop`, `tendsto_expected_empClassificability_limit_nhdsWithin`).
- [`Papers/arxiv_2502_08041/FiniteSampleLimits.lean`](Papers/arxiv_2502_08041/FiniteSampleLimits.lean): Finite-sample and $k$-nearest neighbor limit theorems (Section 5) and punctured-neighborhood counterexample:
  - **Lemma 3** (`empClassificability_tendsto_one_of_injective`, `empClassificability_tendsto_one_ae`, `prob_empClassificability_tendsto_one_eq_one`, corresponding to `lemma:class_converges_th_0`): almost-sure small-threshold limit $\lim_{\theta \to 0^+} \widehat{\mathscr{C}_D}(\theta) = 1$ under independent atomless feature distributions.
  - **Lemma 4** (`empClassificability_eq_sup_proportion_of_gt`, `empClassificability_tendsto_sup_proportion`, corresponding to `lemma:class_converges_th_inf`): large-threshold limit $\lim_{\theta \to \infty} \widehat{\mathscr{C}_D}(\theta) = \max_{\alpha \in \Gamma} |D_\alpha|/|D|$.
  - **Lemma 5** (`empRelProbKNN_tendsto_in_probability`, corresponding to `lemma:p_k_neighbors_converges`): convergence in probability $\hat{p}(\bar{x}, \alpha; k_n) \to p(\bar{x}, \alpha)$ as $n \to \infty$, $k_n \to \infty$, and $k_n / n \to 0$.
  - **Lemma 6** (`empClassificabilityKNN_eq_sup_proportion_at_card`, `empClassificabilityKNN_tendsto_sup_proportion`, corresponding to `lemma:class_converges_k_neighbors_inf`): full-sample $k$-nearest neighbor limit $\lim_{k \to |D|} \widehat{\mathscr{C}_D}(k) = \max_{\alpha \in \Gamma} |D_\alpha|/|D|$.
  - Counterexample (`errataCounterexampleDataset`, `puncturedEmpClassificability_counterexample`) documenting the neighborhood self-inclusion convention in Section 4 (`## Formalization Notes`).

## Scope & Mathematical Notes

- All formal mathematical definitions (Definitions 1–4), analytical identities, asymptotic consistency results (Lemmas 1–2, Theorem 1), finite-sample and $k$-nearest neighbor limit theorems (Lemmas 3–6), the Section 2 two-class linear worked example, and the Section 6 model-space resolution bounds from `arXiv:2502.08041v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Sections 2 and 5–7 of the paper also present numerical simulations and empirical classifier benchmarks on synthetic datasets (concentric circles, two moons, four blobs, Madelon) and real-world UCI datasets; those experimental studies do not state mathematical theorems and lie outside the formal theorem scope.
- See `## Formalization Notes` for the statement discrepancy between the punctured neighborhood formula $D \setminus \{\bar{x}\}$ printed in Section 4 and the self-inclusive neighborhood $\mathcal{B}(\bar{x}, \epsilon) = \{\bar{x}\}$ used in Section 5, Lemma 3.
