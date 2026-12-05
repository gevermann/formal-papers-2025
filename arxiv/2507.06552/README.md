# On the Hardness of Unsupervised Domain Adaptation (`arXiv:2507.06552v1`)

Lean 4 formalization of Zhiyi Dong, Zixuan Liu, and Yongyi Mao, *"On the Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic Perspective"* (`arXiv:2507.06552v1`).

All theorems, propositions, lemmas, corollaries, continuous and finite-domain examples, and counterexamples are formally proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms. Scope conditions, hypothesis repairs, and numerical corrections discovered during formalization are documented with explicit compiling counterexamples in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On the Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic Perspective*
- **Author(s)**: Zhiyi Dong, Zixuan Liu, Yongyi Mao
- **Copyright**: Copyright © 2025 Zhiyi Dong, Zixuan Liu, Yongyi Mao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.06552 (`arXiv:2507.06552v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

- **General measurable-space & discrete `PMF` formulations**: Sections 2 and 3.1–3.3 are formalized both on general measurable spaces (`MeasureTheory.Measure` with finite label type `Y`, supporting continuous domains) and on finite-alphabet `PMF` classes (`UDAClass`), connected via exact bridge lemmas (`measureTargetRisk_toMeasure_eq_targetRisk`, `measureSampleWiseRisk_toMeasure_eq`, `ptluMeas_toMeasure_eq_ptlu`, `eptluMeas_toMeasure_eq_eptlu`).
- **Discrepancy measures & four continuous case studies (Section 3.4, Appendix F)**: Examples 1–4 are formalized directly on genuine probability measures on `ℝ` and `EuclideanSpace ℝ (Fin 2)` using `InformationTheory.fDiv`, `TauCeti.wassersteinEDist`, `measureHDeltaHDiv`, `measureYDiscrepancy`, and `MeasureHasMarginalTransferExponent`.
- **Repaired finite-sample & asymptotic bounds**:
  - Finite-sample Lemma 1 and Theorem 1 optimality are proved under constant target distributions across `α` (including single-pair UDA classes), together with the exact target-conditioned decomposition for arbitrary multi-target classes (`overallRisk_eq_expectation_targetCondSampleWiseRisk`) and multi-target counterexamples (`DecompositionCounterexample.lean`).
  - Theorem 3 (`sec/3opt.tex:155`), Theorem 4 (`sec/5EPTLU.tex:38-48`), Assumption `(A1)` / Lemma 2 (`sec/5EPTLU.tex:63`, `sec/Apdx.tex:418-445`), Appendix H target expectation (`sec/Apdx.tex:735`), and Theorem 5 (`sec/5EPTLU.tex:76-91`) are proved in repaired non-asymptotic finite-`X` form alongside compiling counterexamples to the literal unconditioned statements (see [Formalization Notes](#formalization-notes)).

## Module Map

| Module | Coverage |
| :--- | :--- |
| [`Papers/arxiv_2507_06552.lean`](Papers/arxiv_2507_06552/) | Root umbrella re-exporting all 14 modules |
| [`Defs.lean`](Papers/arxiv_2507_06552/Defs.lean) | Section 2, 3.1, 3.3, 5.1 measurable-space and discrete `PMF` definitions |
| [`Posterior.lean`](Papers/arxiv_2507_06552/Posterior.lean) | Finite-sample, infinite-sample, and target-conditioned posteriors, PTLU, EPTLU |
| [`Discrepancies.lean`](Papers/arxiv_2507_06552/Discrepancies.lean) | `fDiv`, $W_d$, $d_{\mathcal{H}\Delta\mathcal{H}}$, $d_{\mathcal{Y}}$, marginal transfer exponent, Appendix F integrals |
| [`OptimalLearner.lean`](Papers/arxiv_2507_06552/OptimalLearner.lean) | Lemma 1, Theorem 1, Corollary 1, general measurable-space optimality |
| [`DecompositionCounterexample.lean`](Papers/arxiv_2507_06552/DecompositionCounterexample.lean) | Multi-target counterexamples to unconditioned Lemma 1 and Theorem 1 |
| [`ExamplesLine.lean`](Papers/arxiv_2507_06552/ExamplesLine.lean) | Measure-theoretic Case Study 3 on `ℝ` |
| [`ExamplesPlane.lean`](Papers/arxiv_2507_06552/ExamplesPlane.lean) | Measure-theoretic Case Study 4 on `EuclideanSpace ℝ (Fin 2)` (both orientation branches) |
| [`ExamplesCircle.lean`](Papers/arxiv_2507_06552/ExamplesCircle.lean) | Unit-circle infrastructure and Case Study 1 (`[0, 360]` hypothesis class) |
| [`Example2Circle.lean`](Papers/arxiv_2507_06552/Example2Circle.lean) | Measure-theoretic Case Study 2 (asymmetric transfer on unit-circle arcs) |
| [`PTLULowerBounds.lean`](Papers/arxiv_2507_06552/PTLULowerBounds.lean) | General `[MeasurableSpace X]` & discrete Theorem 2, Corollary 2, Theorem 3, Eq. (25) counterexample |
| [`EPTLULowerBounds.lean`](Papers/arxiv_2507_06552/EPTLULowerBounds.lean) | Theorem 4 (`thm:finite to infinite wrt xt and q`) and counterexamples |
| [`PosteriorConcentration.lean`](Papers/arxiv_2507_06552/PosteriorConcentration.lean) | Discrete TV/Hellinger/support parameters, unlabeled posteriors, finite-`X` Lemma 2 |
| [`FiniteToInfinite.lean`](Papers/arxiv_2507_06552/FiniteToInfinite.lean) | Appendix H perturbation chain, coupon-collector coverage, Weissman bridge, Theorem 5 |
| [`Theorem5Counterexamples.lean`](Papers/arxiv_2507_06552/Theorem5Counterexamples.lean) | Counterexamples to literal Eq. (28) and Appendix H target-coverage equality |

## Key Paper Results to Lean Declarations

| Paper Result | Lean Declaration(s) |
| :--- | :--- |
| Lemma 1 (`lem:key`, $\infty$) | `infiniteOverallRisk_eq_expectation_infiniteSampleWiseRisk` |
| Lemma 1 (`lem:key`, $(m,n)$) | `overallRisk_eq_expectation_sampleWiseRisk_of_targetDist_eq`, `overallRisk_eq_expectation_targetCondSampleWiseRisk` |
| Theorem 1 (`thm:optimal_mn`) | `measureOptimalSampleWiseRisk_le_measureSampleWiseRisk`, `optimalSampleWiseRisk_eq`, `optimalSampleWiseRisk_le_sampleWiseRisk`, `overallRisk_optimalLearner_le_of_targetDist_eq` |
| Corollary 1 (`coro:optimal_infty`) | `optimalInfiniteSampleWiseRisk_eq`, `optimalInfiniteSampleWiseRisk_le_infiniteSampleWiseRisk`, `infiniteOverallRisk_optimalInfiniteLearner_le` |
| Theorem 2 (`thm:LB_mn`) | `measureSampleWiseRisk_ge_ptluMeas_sub_one_div_log`, `measureSampleWiseRisk_ge_ptluMeas_sq_div_four_add_optimal_sq`, `sampleWiseRisk_ge_ptlu_sub_one_div_log`, `sampleWiseRisk_ge_ptlu_sq_div_four_add_optimal_sq` |
| Corollary 2 (`coro:LB_infty`) | `measureSampleWiseRisk_ge_ptluMeas_sub_one_div_log`, `measureSampleWiseRisk_ge_ptluMeas_sq_div_four_add_optimal_sq`, `infiniteSampleWiseRisk_ge_infinitePtlu_sub_one_div_log`, `infiniteSampleWiseRisk_ge_infinitePtlu_sq_div_four_add_optimal_sq` |
| Theorem 3 (`thm:R(g)`) | `prob_targetRisk_ge_ptlu_sub_one_div_log_sub_sqrt`, `prob_targetRisk_ge_ptlu_sq_div_four_add_optimal_sq_sub_sqrt` |
| Example 1 (`sec/4exp.tex:13-66`) | `ex1_optimalOverallRisk_pi1`, `ex1_optimalOverallRisk_pi2`, `ex1_ptlu_pi1`, `ex1_ptlu_pi2_bits`, `ex1_ptlu_pi2_nats`, `ex1_target1_targetRisk_eq_source`, `ex1_source_consistent_at_zero_iff`, `ex1_wasserstein_target2_lt_target1`, `ex1_hDeltaHDiv_pi1`, `ex1_hDeltaHDiv_pi2`, `ex1_hasMarginalTransferExponent_pi1`, `ex1_not_hasMarginalTransferExponent_pi2` |
| Example 2 (`sec/4exp.tex:69-117`) | `ex2_optimalOverallRisk_pi1`, `ex2_optimalOverallRisk_pi2`, `ex2_ptlu_pi1`, `ex2_ptlu_pi2_bits`, `ex2_ptlu_pi2_nats`, `ex2_wasserstein_comm`, `ex2_hDeltaHDiv_symm`, `ex2_yDiscrepancy_symm`, `ex2_hasMarginalTransferExponent_pi1`, `ex2_not_hasMarginalTransferExponent_pi2` |
| Example 3 (`sec/4exp.tex:188-198`) | `ex3_optimalOverallRisk_pi1`, `ex3_optimalOverallRisk_pi2`, `ex3_optimalSampleWiseRisk_pi1`, `ex3_optimalSampleWiseRisk_pi2`, `ex3_ptlu_pi1_bits`, `ex3_ptlu_pi2_bits`, `ex3_ptlu_pi1_nats`, `ex3_ptlu_pi2_nats`, `ex3_wasserstein1_pi2_lt_pi1`, `ex3_hDeltaHDiv_pi1`, `ex3_hDeltaHDiv_pi2`, `ex3_not_hasMarginalTransferExponent_pi1`, `ex3_not_hasMarginalTransferExponent_pi2` |
| Example 4 (`sec/4exp.tex:200-248`) | `ex4_optimalOverallRisk`, `ex4_aggregate_dirac`, `ex4_aggregate_dirac_neg`, `ex4_optimalSampleWiseRisk`, `ex4_optimalSampleWiseRisk_neg`, `ex4_ptlu`, `ex4_ptlu_neg`, `ex4_fDiv`, `ex4_hDeltaHDiv`, `ex4_yDiscrepancy`, `ex4_yDiscrepancy_neg`, `ex4_not_hasMarginalTransferExponent`, `ex4_not_hasMarginalTransferExponent_neg` |
| Theorem 4 (`thm:finite to infinite wrt xt and q`) | `prob_sampleWiseRisk_ge_eptlu_sub_t_sub_one_div_log`, `prob_sampleWiseRisk_ge_max_eptlu_sub_t_sq_div_four_add_optimal_sq` |
| Lemma 2 (`lem:convergence rates of joint posterior`) | `prob_pairPosterior_tvDist_gt_le_of_priorPairWeight`, `prob_pairPosterior_tvDist_gt_le`, `prob_pairPosterior_tvDist_gt_le_exp` |
| Theorem 5 (`thm:finite to infinite`) | `prob_abs_infinitePtlu_sub_eptlu_le`, `prob_infiniteSampleWiseRisk_ge_eptlu_of_card_gt_two`, `prob_infiniteSampleWiseRisk_ge_eptlu_of_card_two` |

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2507_06552
```

## Formalization Notes

This document records statement discrepancies, missing hypotheses, and computational typos identified in compiled TeX of Zhiyi Dong, Zixuan Liu, and Yongyi Mao (*"On the Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic Perspective"*, `arXiv:2507.06552v1`), together with the Lean repairs and explicit compiling counterexamples formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Finite-Sample Risk Decomposition (`lem:key`, `sec/3opt.tex:64-77`, Appendix B)

- **Source statement**: Eq. (16) (`sec/3opt.tex:68-71`) and Appendix B (`sec/Apdx.tex:69-77`) write
  $$R(\mathscr{A}_{m,n}) = \mathbb{E}_{(p,q,f)\sim\pi}\,\mathbb{E}_{s_{m,n}\sim(p,q,f)}\, e(\mathscr{A}_{m,n}; s_{m,n}, q),$$
  defining $e(\mathscr{A}_{m,n}; s_{m,n}, q)$ via the unconditioned posterior $\rho(\cdot \mid s_{m,n}) = \pi_{F \mid S}(\cdot \mid s_{m,n})$.
- **Discrepancy**: In general multi-target UDA classes where the target distribution $q_a$ varies across $\alpha$, conditioning only on $S = s_{m,n}$ does not decouple $F$ from $Q$ (unlike the infinite-sample observation $(p, q, f_p)$, where $q$ is directly observed). Consequently, the factorized step `sec/Apdx.tex:74-75` equates $\pi_{F \mid P, Q, S}(\cdot \mid p, q, s_{m,n})$ with $\pi_{F \mid S}(\cdot \mid s_{m,n})$, which fails when $Q$ and $F$ are coupled given $S$.
- **Counterexample**: `exists_overallRisk_ne_expectation_sampleWiseRisk` (`DecompositionCounterexample.lean`) exhibits a 2-instance UDA class on `X = Fin 3`, `Y = Fin 2`, `α = Fin 2` and a constant $(1, 1)$-learner $\mathscr{A}$ with $R(\mathscr{A}) = 2/3 \ne 14/27$.
- **Repairs**:
  - `overallRisk_eq_expectation_sampleWiseRisk_of_targetDist_eq` and `overallRisk_eq_expectation_sampleWiseRisk_of_subsingleton` (`OptimalLearner.lean`) prove Eq. (16) whenever the target distribution is constant across $\alpha$ (including all single-pair UDA classes).
  - `overallRisk_eq_expectation_targetCondSampleWiseRisk` (`OptimalLearner.lean`) proves the exact general finite-sample identity using `targetCondPosteriorClassifier` ($\pi_{F \mid P, Q, S}$).

### 2. Unconditioned Optimality of $\mathscr{A}^*_{m,n}$ (`thm:optimal_mn`, `sec/3opt.tex:84-92`)

- **Source statement**: Theorem 1 asserts that $\mathscr{A}^*_{m,n}$, defined from the unconditioned posterior $\rho(\cdot \mid s_{m,n})$, minimizes overall target domain risk $R(\mathscr{A}_{m,n})$ over all $(m, n)$-learners $\mathscr{A}_{m,n}$.
- **Discrepancy**: Because $\rho(\cdot \mid s_{m,n})$ averages over all $(p, q)$ compatible with $s_{m,n}$ rather than weighting by $q$-dependent target risk or conditioning on $q$, $\mathscr{A}^*_{m,n}$ can be strictly suboptimal for $R(\cdot)$ when `π.targetDist` varies across $\alpha$.
- **Counterexample**: `exists_overallRisk_lt_optimalLearner` (`DecompositionCounterexample.lean`) exhibits a 2-instance UDA class on `X = Fin 2`, `Y = Fin 2`, `α = Fin 2` and a $(1, 1)$-learner $\mathscr{A}$ achieving $R(\mathscr{A}) = 1/10 < 11/80 = R(\mathscr{A}^*_{1,1})$.
- **Repairs**: `optimalSampleWiseRisk_le_sampleWiseRisk` gives unconditional sample-wise optimality for any fixed evaluation distribution `q`, and `overallRisk_optimalLearner_le_of_targetDist_eq` / `overallRisk_optimalLearner_le_of_subsingleton` establish overall optimality of $\mathscr{A}^*_{m,n}$ under shared target distributions.

### 3. Binary Lower Bound in Theorem 3 (`thm:R(g)`, `sec/3opt.tex:155`)

- **Source statement**: For $|\mathcal{Y}| = 2$, Eq. (25) (`sec/3opt.tex:155`) states
  $$R(g \mid q, f) \ge \frac{U^2(s_{m,n}, q)}{4} + e^*(p, q, f_p)^2 - \sqrt{\frac{\mathbb{V}_{f \sim \rho(\cdot \mid s_{m,n})}[R(g \mid q, f)]}{\delta}}$$
  with probability at least $1 - \delta$ over $f \sim \rho(\cdot \mid s_{m,n})$.
- **Discrepancy**: Theorem 3 combines Theorem 2 (`thm:LB_mn`, whose binary term is $e^*(s_{m,n}, q)^2$) with Chebyshev's inequality (`sec/Apdx.tex:180-208`). The infinite-sample risk $e^*(p, q, f_p)^2$ appears in Eq. (25) instead of the finite-sample optimal risk $e^*(s_{m,n}, q)^2$ when $e^*(p, q, f_p) > e^*(s_{m,n}, q)$.
- **Counterexample**: `exists_targetRisk_lt_literal_thm3` (`PTLULowerBounds.lean`) constructs a 3-point UDA class (`X = Fin 3`, `Y = Fin 2`, `α = Unit`) with $e^*(p, q, f_p)^2 = 1/4$, $\delta = 1/2$, and $\Pr_{f \sim \rho(\cdot \mid s)}(R(g \mid q, f) \ge \mathrm{rhs}) \le 1/50 < 1/2 = 1 - \delta$.
- **Repair**: `prob_targetRisk_ge_ptlu_sq_div_four_add_optimal_sq_sub_sqrt` (and `prob_targetRisk_ge_ptlu_sub_one_div_log_sub_sqrt` for $k > 2$, both proved unconditionally for every `g : X → Y` in `PTLULowerBounds.lean`) replace $e^*(p, q, f_p)^2$ with `optimalSampleWiseRisk π s q ^ 2`.

### 4. Theorem 4 (`thm:finite to infinite wrt xt and q`, `sec/5EPTLU.tex:38-48`, Appendix G)

- **Source statement**: For $|\mathcal{Y}| = k$, any learner $\mathscr{A}_{m,n}$, any $t > 0$, and sample $s_{m,n}$ realizing $(p, q, f)$, Theorem 4 asserts with probability at least $1 - \exp(-2 n t^2 / (\log_2 k)^2)$:
  $$k = 2 : \quad e(\mathscr{A}_{m,n}; s_{m,n}, q) \ge \frac{(\widetilde{U}(s_{m,n}) - t)^2}{4} + e^*(s_{m,n}, q)^2.$$
- **Discrepancies**:
  1. **Missing positive-part truncation (`max 0`) when $k = 2$**: When $t > \widetilde{U}(s_{m,n})$, $(\widetilde{U}(s_{m,n}) - t)^2 / 4 > 0$ even when $e(\mathscr{A}_{m,n}; s_{m,n}, q) = 0$.
  2. **Multi-target dependence on $\mathbf{x}_{\mathrm{t}}$**: Appendix G (`sec/Apdx.tex:375-396`) applies Hoeffding's inequality over $\mathbf{x}_{\mathrm{t}} \sim q^n$ treating $\rho(\cdot \mid x, s_{m,n})$ as independent of $\mathbf{x}_{\mathrm{t}}$. When `π.targetDist` varies across $\alpha$, the posterior $\rho(\cdot \mid \mathbf{x}_{\mathrm{s}}, \mathbf{x}_{\mathrm{t}}, \mathbf{y}_{\mathrm{s}})$ depends on $\mathbf{x}_{\mathrm{t}}$ because different target samples change the likelihood of different `a : α`.
- **Counterexamples**:
  - `exists_thm4_literal_sq_fails_of_t_gt_eptlu` (`EPTLULowerBounds.lean`) refutes the untruncated square for a deterministic single-instance UDA class ($1/4 > 0$ with probability `1`).
  - `exists_thm4_multiTarget_counterexample` (`EPTLULowerBounds.lean`) exhibits a multi-target UDA class (`X = Fin 13`, `Y = Fin 2`, `α = Option (Fin 12)`) where, with probability `1` over $\mathbf{x}_{\mathrm{t}} \sim q_{\mathrm{none}}^1$ (while $1 - \exp(-2 n t^2) > 0$), the literal binary lower bound strictly exceeds $e(\mathscr{A}^*_{1,1}; s_{1,1}, q_{\mathrm{none}})$.
- **Repairs**: `prob_sampleWiseRisk_ge_eptlu_sub_t_sub_one_div_log` and `prob_sampleWiseRisk_ge_max_eptlu_sub_t_sq_div_four_add_optimal_sq` (`EPTLULowerBounds.lean`) prove Theorem 4 using `max 0 (eptlu - t)` and the shared-target hypothesis `∀ a, π.targetDist a = q` (under which `posteriorClassifier_eq_sourceOnlyPosterior_of_targetDist_eq` holds a.s.).

### 5. Density Ratio in Assumption `(A1)` and Lemma 2 (`sec/5EPTLU.tex:63`, `sec/Apdx.tex:418-445`)

- **Source statement**: `(A1)` (`sec/5EPTLU.tex:63`) and Lemma 2 (`sec/Apdx.tex:430`) require
  $$\pi_{PQ}\!\left((p', q') : h^2(p' \otimes q', p \otimes q) \cdot \left\Vert \frac{p' \otimes q'}{p \otimes q} \right\Vert_\infty \le \epsilon_i^2\right) \ge \exp(-i \epsilon_i^2 C).$$
- **Discrepancy**: Following Ghosal, Ghosh, and van der Vaart (2000, Theorem 2.1), bounding the Kullback–Leibler divergence $D(p \otimes q \,\Vert\, p' \otimes q')$ and second KL moment in terms of Hellinger distance requires the ratio with the true distribution $p \otimes q$ in the numerator, $\Vert (p \otimes q) / (p' \otimes q') \Vert_\infty$, rather than its reciprocal (which vanishes or stays bounded even when $\Omega(p \otimes q) \nsubseteq \Omega(p' \otimes q')$, causing KL divergence to blow up).
- **Repair**: `ggvdvNeighborhood` (`PosteriorConcentration.lean`) uses `pmfMaxRatio (pmfProd p q) (pmfProd (π.sourceDist a') (π.targetDist a'))`, and Lemma 2 is proved non-asymptotically for finite `X` in `prob_pairPosterior_tvDist_gt_le`, `prob_pairPosterior_tvDist_gt_le_exp`, and the single-index prior lower bound specialization `prob_pairPosterior_tvDist_gt_le_of_priorPairWeight` under explicit finite-`X` sample-balance (`m + n ≤ κ * min m n`), smallness (`√2 * ε ≤ (1/2) * min (√α_p) (√α_q)`), and dimension-threshold conditions.

### 6. Target Support Coverage vs. Empirical Expectation (`sec/Apdx.tex:735`)

- **Source statement**: `sec/Apdx.tex:735` equates $\mathbb{E}_{x \sim \mathbf{x}_{\mathrm{t}}} \mathscr{H}(\rho^{\mathrm{A}}(\cdot \mid x, s_{m,n}))$ with $\mathbb{E}_{x \sim q} \mathscr{H}(\rho^{\mathrm{A}}(\cdot \mid x, s_{m,n}))$ under the event that every $x \in \Omega(q)$ appears in $\mathbf{x}_{\mathrm{t}}$.
- **Discrepancy**: Visiting every element of $\Omega(q)$ at least once does not force the empirical frequencies of $\mathbf{x}_{\mathrm{t}}$ to equal $q$.
- **Counterexample**: `exists_target_cover_eptlu_ne_ptlu` (`Theorem5Counterexamples.lean`) exhibits `X = Fin 2`, `Y = Fin 2`, $n = 2$, $q = \frac{1}{4}\delta_0 + \frac{3}{4}\delta_1$, and $\mathbf{x}_{\mathrm{t}} = (0, 1)$, which covers $\Omega(q)$ while $\widetilde{U}(s_{1,2}) = 1/2 \ne 3/4 = U(s_{1,2}, q)$.
- **Repair**: `abs_ptlu_sub_eptlu_le` (`FiniteToInfinite.lean`) bounds $|U(s_{m,n}, q) - \widetilde{U}(s_{m,n})| \le (\log_2 |\mathcal{Y}|) \, d_{\mathrm{TV}}(\hat{q}_n, q)$, combined with Weissman's $\ell_1$ empirical concentration bound (`prod_target_cover_and_emp_prob_le`) in `prob_abs_infinitePtlu_sub_eptlu_le`.

### 7. Binary Truncation and Learner Quantifier in Theorem 5 (`thm:finite to infinite`, `sec/5EPTLU.tex:76-91`)

- **Source statement**: Theorem 5 states for "any learner $\mathscr{A}_{m,n}$" (`sec/5EPTLU.tex:81`) and $k = 2$ (Eq. (28), `sec/5EPTLU.tex:87`):
  $$e(\mathscr{A}_\infty; p, q, f_p) \ge \frac{(\widetilde{U}(s_{m,n}) - A \cdot \epsilon_{m \wedge n})^2}{4} + e^*(s_{m,n}, q)^2.$$
- **Discrepancies**:
  1. **Missing `max 0` before squaring in Eq. (28)**: When $\widetilde{U}(s_{m,n}) < A \cdot \epsilon_{m \wedge n}$, the untruncated square can be arbitrarily large and exceed $e(\mathscr{A}^*_\infty; p, q, f_p)$ with probability `1` even under all standing assumptions `(A1)`–`(A3)`.
  2. **Learner symbol in prose (`sec/5EPTLU.tex:81`)**: The prose writes "any learner $\mathscr{A}_{m,n}$" immediately before the displayed inequalities (`sec/5EPTLU.tex:86-87`), whereas the displayed inequalities and proof (`sec/Apdx.tex:809`) apply Corollary 2 (`coro:LB_infty`) to infinite-sample learners $\mathscr{A}_\infty$.
  3. **Target expectation concentration**: Following Section 6 above, the target coupon-collector probability term $N_q \exp(-n \alpha_q)$ in `sec/5EPTLU.tex:79` is replaced in the repaired bound by Weissman's empirical $\ell_1$ tail bound $\exp(-2 n \delta_q^2 + |\mathcal{X}| \ln 2)$ (with an unconditional $O(1)$ exponential posterior tail bound avoiding $N_q K^2$).
- **Counterexample**: `exists_thm5_literal_sq_counterexample` (`Theorem5Counterexamples.lean`) verifies all assumptions `(A1)`, `(A2)`, and `(A3)` on `X = Fin 2`, `Y = Fin 2`, `α = Unit`, $p = \delta_0$, $q = \delta_1$, $\varepsilon_i = i^{-1/4}$, and $m = n = 16$, proving that for every $A \ge 2$ the literal Eq. (28) bound fails for $\mathscr{A}^*_\infty$ with probability `1` while the literal Theorem 5 probability lower bound is strictly positive.
- **Repairs**: `prob_infiniteSampleWiseRisk_ge_eptlu_of_card_gt_two` and `prob_infiniteSampleWiseRisk_ge_eptlu_of_card_two` (`FiniteToInfinite.lean`) prove the repaired Theorem 5 for `InfiniteLearner` with `max 0 (eptlu - err)` and both `optimalInfiniteSampleWiseRisk` and `max 0 (optimalSampleWiseRisk - K * Δ₂)`.

### 8. Computational and Notation Discrepancies in Examples 1–3 (`sec/4exp.tex`, Appendix F)

- **Example 1 (`sec/4exp.tex:61`)**: The prose writes $\left((\rho^1)^{\mathrm{A}}\right)^{\mathrm{H}}(x \mid p, q^1, f_p^0) = 1$ for all $x \in \Omega(q^1)$, whereas $f^0(x) = 0$ on the second quadrant $(90^\circ, 180^\circ)$; Appendix F (`sec/Apdx.tex:223-226`) gives the consistent value $f^0(x) = 0$ (`ex1_aggregate_pi1` in `ExamplesCircle.lean`).
- **Example 2 (`sec/4exp.tex:71, 117`)**:
  - `sec/4exp.tex:71` swaps the arc supports of $p$ and $q$ relative to Figure 2 (`Fig:eg3`), `sec/4exp.tex:115-117`, and `sec/Apdx.tex:244-274`. Formalized matching Figure 2 and the risk calculations (`ex2CrossMeas` and `ex2PureMeas` in `Example2Circle.lean`).
  - `sec/4exp.tex:117` writes *"the $\mathcal{H}\Delta\mathcal{H}$ divergence and $\mathcal{Y}$-discrepancy are both $1/2$"*, whereas Table 2 (`sec/Apdx.tex:351`) and `ex2_hDeltaHDiv_symm` (`Example2Circle.lean`) give `1` for $d_{\mathcal{H}\Delta\mathcal{H}}$ and `1/2` for $d_{\mathcal{Y}}$ (`ex2_yDiscrepancy_symm`).
- **Example 3 (`sec/4exp.tex:194,197`, `sec/Apdx.tex:291-300`, Table 2 `sec/Apdx.tex:356-361`)**:
  - `sec/4exp.tex:194` rounds $e^{2*} = 1/8 = 0.125$ to `0.05` (`ex3_optimalSampleWiseRisk_pi2`);
  - `sec/4exp.tex:197` states the expected posterior classifier risks as `1/2` for $\pi^1$ and `1/4` for $\pi^2$, whereas exact integration yields `1/4` (`ex3_expected_posterior_risk_pi1`) and `1/8` (`ex3_expected_posterior_risk_pi2`), respectively;
  - `sec/Apdx.tex:291-300` transposes the labels `y = 0` and `y = 1` (and swaps `a` and `x`) relative to $f^c(x) = \mathbbm{1}\{x \ge c\}$ (`sec/4exp.tex:191`);
  - Table 2 (`sec/Apdx.tex:356-361`) repeats Example 2's numerical entries in the Example 3 row instead of the Example 3 values computed in `ExamplesLine.lean` (`ex3_hDeltaHDiv_pi1`, `ex3_hDeltaHDiv_pi2`, `ex3_yDiscrepancy_pi1`, `ex3_yDiscrepancy_pi2`, `ex3_not_hasMarginalTransferExponent_pi1`, `ex3_not_hasMarginalTransferExponent_pi2`).
