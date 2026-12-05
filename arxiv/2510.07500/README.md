# Black-Box Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence

Formalization in Lean 4 of the mathematical theory of **SurpMark** from Shuangyi Chen and Ashish Khisti, *"Black-Box Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence"* (`arXiv:2510.07500v1`).

All definitions, intermediate lemmas, propositions, theorems, amended statements, counterexamples, and joint intended-domain witnesses are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external megatheorems. All declarations are scoped inside `namespace Papers.arxiv_2510_07500` and exported via `Papers/arxiv-2510.07500.lean`.

## Formalization Context

This formalization covers every mathematical definition, algorithm, assumption, lemma, proposition, and theorem in the compiled paper `example_paper.tex` (`arXiv:2510.07500v1`):

- **Section 2 & Appendix A**: Empirical first-order transition count estimators (`eq:counts`), interval quantizers, generalized Jensen–Shannon divergence (`gjsDiv`, `gjsUnnorm`, `markovGJS`, `deltaGJS`, `deltaGJSUnnorm`), decision rule, and offline/online SurpMark algorithms (`alg:surpmark-offline`, `alg:surpmark-online`).
- **Section 3.1 & Appendix B.2**: Gray's finite-order Markov approximation variational optimality, conditional mutual information order gap $I(a_t; a_{t-2} \mid a_{t-1})$, and finite-sample plug-in cross-entropy reduction.
- **Section 3.2 & Appendix D.2 (Discretization–Estimation Tradeoff)**:
  - Stationarity of quantized Markov kernels (Lemma D.10, `lem:quant-stationary`), regular $f$-divergence generators (Assumption D.2, `assump:3`), approximate Lipschitz bounds (Lemma D.3, `lemma:Lip`), general $f$-divergence quantization (Proposition D.5, `prop:quantization-error`), and total-variation Lipschitz kernels (Assumption D.4, `assumption:tx-lip`).
  - Discretization error bound for Markov GJS divergence (Proposition 3.1, `prop:quant-error`) and statistical estimation error bound (Theorem 3.2, `thm:sta-error`), built from Assumption D.1 (`assumption:markov-chain`), row-wise $L^1$ concentration (Lemma D.6, `conditional-row-tv-bound`), missing transition mass concentration (Lemma D.7, `thm:missing-mass`), Markov Chernoff bounds (Lemma D.8, `thm:estimation-state`), and the uniform log-exponential inequality (Lemma D.9, `lem:uniform-bound`).
  - Optimal $N^{1/5}$ bin-count scaling minimizing the statistical-versus-quantization tradeoff (Section 3.2.1 & Appendix D.2.5).
- **Section 3.2.2 & Appendix D.3 (Decision Statistic Analysis)**:
  - Generalized conditional log-likelihood ratio characterization of $\Delta\mathrm{GJS}_n$ (Proposition 3.4, `prop:GJS-n-as-LLR`) and second-order Taylor expansion of GJS (Lemma D.11, `GJS-exp`).
  - Additive-functional Markov CLT (Lemma D.12, `lemma:clt-AF`), resolvent asymptotic variance formula (Lemma D.13, `lemma:var-markov-chain`), typical transition set concentration, lifted edge-chain martingale CLT, and asymptotic normality of $\Delta\mathrm{GJS}_n$ under $H_0$ and $H_1$ (Theorem D.14, `thm:asymptotic-normality`).

Several compiled statements in `arXiv:2510.07500v1` require local mathematical repairs (such as missing hypotheses, normalization factors, or algebraic typos in the $f_{JS}^w$ formula at `example_paper.tex:L1356`, Lemma D.3, Proposition 3.1, Proposition 3.4, Lemma D.6, Lemma D.7, Theorem 3.2, the optimal bin-count formula at `example_paper.tex:L1777`, Lemma D.11, and Theorem D.14). In every case, we formally prove a concrete counterexample to the literal printed claim under standard Lean axioms and then prove the sharp amended statement and all downstream results. Full details with exact source line citations and declaration names are documented in [Formalization Notes](#formalization-notes). Note also that Proposition D.5 (`exists_partition_fDiv_quantization_le`), `kernelMarkovGJS`, and `intermediateMarkovGJS` are formalized unconditionally via Csiszár's general $f$-divergence (`InformationTheory.csiszarFDiv`) without any absolute-continuity assumption (`P ≪ Q` or `S_P x ≪ S_Q x`), preserving the finite Lebesgue singular-part contribution (`fDivRecession * singularPart`). Experimental evaluation sections (Section 4 and Appendix E, covering LLM benchmarks, tables, and plots) are empirical rather than theorem-proving content and are outside the scope of formalization.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2510.07500.lean` | Root umbrella importing all 17 paper modules |
| `Papers/arxiv-2510.07500/Defs.lean` | Empirical transitions, interval quantizers, `gjsDiv`/`gjsUnnorm`, `markovGJS`, `deltaGJS`, SurpMark algorithms, Gray's Markov optimality & order gap |
| `Papers/arxiv-2510.07500/Quantization.lean` | Lemma D.10 (`lem:quant-stationary`), Assumption D.2 (`assump:3`), Lemma D.3 (`lemma:Lip`, counterexample + repair), general Proposition D.5 (`prop:quantization-error` via `csiszarFDiv` without $P \ll Q$) |
| `Papers/arxiv-2510.07500/MarkovQuantization.lean` | Assumption D.4 (`assumption:tx-lip`, using `ProbabilityTheory.probTvDist`), continuous & intermediate Markov GJS via `csiszarFDiv` (with singular Lebesgue contribution, unconditional `integrable_toReal_csiszarFDiv_fJS`, `toReal_csiszarFDiv_fJS_withDensity`, and non-AC witness `kernelMarkovGJS_dirac_zero_one`), counterexample to unconditional Proposition 3.1 |
| `Papers/arxiv-2510.07500/MarkovQuantizationBound.lean` | Repaired $O(1/k)$ uniform-partition Markov GJS quantization bound (`uniform_partition_markov_gjs_quantization_bound`) and joint witness |
| `Papers/arxiv-2510.07500/LikelihoodRatio.lean` | Proposition 3.4 (`prop:GJS-n-as-LLR`, 3 counterexamples + exact pooled conditional LLR identity) and Lemma D.11 (`GJS-exp`, Fréchet derivative & Taylor remainder) |
| `Papers/arxiv-2510.07500/StatisticalError.lean` | Lemma D.9 (`lem:uniform-bound`), finite-state Markov path laws (`markovPathLaw`), Lemma D.8 (`thm:estimation-state` with exact `72 * T` exponent) |
| `Papers/arxiv-2510.07500/RowConcentration.lean` | Stationary $L^1$ frequency estimation error and conditional row Hoeffding bounds |
| `Papers/arxiv-2510.07500/TransitionError.lean` | Assumption D.1 (`IsErgodicBoundedChain` + witness) and Lemma D.6 (`conditional-row-tv-bound`, counterexample + repaired high-probability and expected bounds) |
| `Papers/arxiv-2510.07500/MissingMass.lean` | Lifted edge Markov chain, burn-in mixing, and Lemma D.7 (`thm:missing-mass`, non-stationary counterexample + stationary/burn-in bounds) |
| `Papers/arxiv-2510.07500/RowGJSBound.lean` | Row-wise GJS perturbation bounds and expected statistical error decomposition helpers |
| `Papers/arxiv-2510.07500/StatisticalErrorBound.lean` | Amended Theorem 3.2 (`expected_markovGJS_stat_error_le`) |
| `Papers/arxiv-2510.07500/OptimalBinScaling.lean` | Optimal $N^{1/5}$ bin scaling (`optimal_bin_count_scaling`), Theorem 3.2 joint witness, and counterexamples to `example_paper.tex:L1356`, literal Theorem 3.2, and `example_paper.tex:L1777` |
| `Papers/arxiv-2510.07500/AsymptoticNormality.lean` | Lemma D.12 (`lemma:clt-AF`), Lemma D.13 (`lemma:var-markov-chain`), and typical transition set concentration |
| `Papers/arxiv-2510.07500/EdgeMartingaleCLT.lean` | Lifted edge-chain martingale CLT, resolvent variance collapse, and strict positivity of `markovGJS` and edge martingale variances |
| `Papers/arxiv-2510.07500/ProductCLT.lean` | Independent product-space Gaussian CLT, state-frequency concentration, and GJS Taylor linearization remainders |
| `Papers/arxiv-2510.07500/DecisionAsymptotics.lean` | Amended Theorem D.14 (`deltaGJS_asymptotic_normality_H0`/`H1` and `deltaGJSUnnorm_asymptotic_normality_H0`/`H1`) |
| `Papers/arxiv-2510.07500/DecisionAsymptoticsErrata.lean` | Counterexamples to variance scaling (`example_paper.tex:L1872,L1887,L2053`) and expansion/centering formulas (`example_paper.tex:L1901,L1954,L1991,L2015,L2047`), plus simultaneous four-part witness |

## Formalization Notes

This file records mathematical discrepancies identified in the compiled LaTeX source (`example_paper.tex`, `arXiv:2510.07500v1`) of Shuangyi Chen and Ashish Khisti, *"Black-Box Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence"*. Every entry below is backed by a formally verified counterexample and a sharp amended theorem proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2510_07500`.

---

### 1. Raw $\alpha$ in Place of $w = \alpha / (1 + \alpha)$ in the GJS Generator Formula

- **Source location**: `example_paper.tex:1354-1357` (`arXiv:2510.07500v1`, Appendix D.2.1, display at `example_paper.tex:L1356`).
- **Note**: After introducing $w = \alpha / (1 + \alpha)$, the display at `example_paper.tex:L1356` prints $f_{JS}^{w}(t) = \alpha t \log\bigl(\frac{t}{\alpha t + 1 - \alpha}\bigr) + (1 - \alpha)\log\bigl(\frac{1}{\alpha t + 1 - \alpha}\bigr)$ with raw $\alpha$ instead of $w$. For $\alpha > 1$, this expression can be strictly negative (e.g., at $\alpha = 2, t = 2$ it evaluates to $\log(16/27) < 0$), so it is not a valid nonnegative $f$-divergence generator.
- **Counterexample**: `Papers.arxiv_2510_07500.errata_fJS_alpha_weight_counterexample` (`OptimalBinScaling.lean`).
- **Formalization**: Define $f_{JS}^w$ using $w = \alpha / (1 + \alpha) \in (0, 1)$ (`Papers.arxiv_2510_07500.fJS`, `gjsWeight` in `Defs.lean`) and verify all regularity conditions of Assumption D.2 in `Papers.arxiv_2510_07500.fJS_isRegularFDivGenerator` (`Quantization.lean`).

---

### 2. Missing $+ C_1$ Term in the Approximate Lipschitz Bound (Lemma D.3)

- **Source location**: `example_paper.tex:1371-1377` (`arXiv:2510.07500v1`, Appendix D.2.1, `lemma:Lip`, displays at `example_paper.tex:L1374-1375`).
- **Note**: Integrating $|f'(u)| \le C_1 \max(1, \log(1/u))$ on $[0, p']$ contributes $\int_0^{p'} \log(1/u)\,du = p'(\log(1/p') + 1)$, which produces an additional $+ C_1$ term inside the Lipschitz prefactor. Omitting $+ C_1$ makes the literal bound at `example_paper.tex:L1374` fail for regular generators satisfying Assumption D.2.
- **Counterexample**: `Papers.arxiv_2510_07500.errata_lemma_lip_counterexample` (`Quantization.lean`).
- **Formalization**: Include the $+ C_1$ (and conjugate $+ C_1^*$) term in `Papers.arxiv_2510_07500.psi_approx_lipschitz_left`, `Papers.arxiv_2510_07500.psi_approx_lipschitz_right`, and `Papers.arxiv_2510_07500.gjsPerspective_approx_lipschitz` (`Quantization.lean`).

---

### 3. Shared Threshold Quantizer Discretization Error Without Density Regularity (Proposition 3.1)

- **Source location**: `example_paper.tex:438-443` and `example_paper.tex:1695-1773` (`arXiv:2510.07500v1`, Section 3.2 `prop:quant-error` and Appendix D.2.4, display at `example_paper.tex:L1717`).
- **Note**: The proof invokes Proposition D.5 (`prop:quantization-error`, which produces row-dependent Borel level-set partitions of size $\le 2k$) to claim that a single shared $k$-bin threshold interval quantizer $B_i = [b_i, b_{i+1})$ achieves $O(1/k)$ error under Assumption D.4 (`assumption:tx-lip`) alone. Without spatial regularity of the transition densities, even state-independent kernels ($L_P = L_Q = 0$) with mutually absolutely continuous laws on $(0, 1]$ can force every $k$-bin threshold quantizer to incur $\Omega(k^{-1/2})$ GJS discretization error.
- **Counterexample**: `Papers.arxiv_2510_07500.errata_prop_quant_error_counterexample` (`MarkovQuantization.lean`).
- **Formalization**: Under bounded Lipschitz transition densities on a compact interval $[a, a + W]$, a shared uniform $k$-bin threshold quantizer achieves explicit $O(1/k)$ Markov GJS discretization error, proved in `Papers.arxiv_2510_07500.uniform_partition_markov_gjs_quantization_bound` with non-degenerate witness `Papers.arxiv_2510_07500.exists_uniform_partition_markov_gjs_witness` (`MarkovQuantizationBound.lean`).

---

### 4. Normalization, Boundary, and Row-Weight Discrepancies in the Log-Likelihood Ratio Identity (Proposition 3.4)

- **Source location**: `example_paper.tex:475-487` and `example_paper.tex:1823-1865` (`arXiv:2510.07500v1`, Section 3.2.2 `prop:GJS-n-as-LLR` and Appendix D.3.2).
- **Note**:
  1. Section 2 defines $\mathrm{GJS}$ with the $(1 + \alpha)^{-1}$ normalization, whereas the generalized conditional log-likelihood ratio equals the unnormalized $(1 + \alpha)$-scaled variant $\Delta\mathrm{GJS}^{\mathrm{unnorm}}_n = (1 + \alpha)\Delta\mathrm{GJS}_n$ (with $H_1$ in the numerator and $H_0$ in the denominator to match `example_paper.tex:L1850` and the decision rule $\Delta\mathrm{GJS}_n > \tau \Rightarrow H_1$).
  2. Full stationary sequence likelihoods $\pi_M(a_1) \prod M(a_t, a_{t+1})$ and literal sequence concatenation $(a^P_{1:N}, a^T_{1:n})$ introduce an initial-state factor $\log \pi_M(a_1)$ and an extra cross-sequence boundary transition $(a^P_N, a^T_1)$.
  3. Exact reduction to row-wise GJS requires matching empirical state frequencies ($\hat\pi_P = \hat\pi_T$ and $\hat\pi_Q = \hat\pi_T$) with rows weighted by $\hat\pi_T$.
- **Counterexamples**: `Papers.arxiv_2510_07500.errata_prop_llr_normalization_counterexample`, `Papers.arxiv_2510_07500.errata_prop_llr_boundary_counterexample`, and `Papers.arxiv_2510_07500.errata_prop_llr_row_weight_counterexample` (`LikelihoodRatio.lean`).
- **Formalization**: Exact pooled conditional log-likelihood ratio identities `Papers.arxiv_2510_07500.pooledCondLogLikRatio_eq_deltaGJSUnnorm` and `Papers.arxiv_2510_07500.pooledCondLogLikRatio_eq_one_add_mul_deltaGJS` (`LikelihoodRatio.lean`).

---

### 5. Omitted $\pi_{\min}$ Denominator in the Row-Wise TV Bound (Lemma D.6)

- **Source location**: `example_paper.tex:1399-1410` (`arXiv:2510.07500v1`, Appendix D.2.1, `conditional-row-tv-bound`).
- **Note**: The display at `example_paper.tex:L1407` bounds $\max_s \|\hat{M}(\cdot \mid s) - M(\cdot \mid s)\|_1 \le C \sqrt{\tau_{\mathrm{mix}} k \log(k N / \delta) / N}$ without $\pi_{\min}$ in the denominator. On reversible 1-step-mixing 2-state chains whose rare state has stationary probability $\varepsilon \to 0^+$, the rare state goes unvisited with high probability, keeping the maximum row $L^1$ error bounded below by $1$ even when $N$ is large.
- **Counterexample**: `Papers.arxiv_2510_07500.errata_row_tv_bound_counterexample` (`TransitionError.lean`).
- **Formalization**: Restore $\pi_{\min}$ in the denominator in `Papers.arxiv_2510_07500.markov_row_tv_high_prob`, `Papers.arxiv_2510_07500.expected_row_l1_le`, and `Papers.arxiv_2510_07500.expected_row_l1_le_of_ergodicBounded` (`TransitionError.lean`).

---

### 6. Missing Stationarity / Burn-In Condition in the Missing-Mass Bound (Lemma D.7)

- **Source location**: `example_paper.tex:1414-1434` (`arXiv:2510.07500v1`, Appendix D.2.1, `thm:missing-mass`).
- **Note**: Lemma D.7 states $\Pr[\hat{M}_P(a \mid s) = 0] \le \exp(-c N \pi_P(s) M_P(a \mid s) / T)$ without assuming a stationary start $X_0 \sim \pi_P$ or a burn-in prefix. For $N = 1$ transition on a 1-step-mixing reversible 2-state chain started deterministically at state $0$, state $1$ is never visited at time $0$, so $\Pr[\hat{M}(0 \mid 1) = 0] = 1 > \exp(-c \cdot 1 \cdot \pi(1) M(0 \mid 1) / T)$ for every $c > 0$ and $T \ge 1$.
- **Counterexample**: `Papers.arxiv_2510_07500.errata_missing_mass_nonstationary_counterexample` (`MissingMass.lean`).
- **Formalization**: Proved under stationary start in `Papers.arxiv_2510_07500.missing_mass_joint_tail_le` and `Papers.arxiv_2510_07500.missing_mass_mgf_le`, and for arbitrary initial distributions after a mixing burn-in in `Papers.arxiv_2510_07500.missing_mass_burnin_single_le` (`MissingMass.lean`).

---

### 7. Omitted Outer Expectation and $c \ge 0$ Condition in Theorem 3.2

- **Source location**: `example_paper.tex:445-452` (`arXiv:2510.07500v1`, Section 3.2 `thm:sta-error`, display at `example_paper.tex:L449`).
- **Note**:
  1. The display at `example_paper.tex:L449` omits the outer expectation $\mathbb{E}[\cdot]$ around $|\mathcal{D}_f(\hat M_P, \hat M_Q) - \mathcal{D}_f(M_P, M_Q)|$. On concrete positive reversible 2-state chains with $M_P \ne M_Q$, the constant-trajectory event has strictly positive probability and incurs constant error $\mathcal{D}_f(M_P, M_Q) > 0$, exceeding the vanishing right-hand side for large $N$.
  2. Line 446 states $\pi_{\min} \ge c / k$ with $c \ge 0$ (rather than $c > 0$). Allowing $c = 0$ removes any uniform lower bound on $\pi_{\min}$, and taking $\pi_P = (1 - \varepsilon, \varepsilon)$ with $\varepsilon \to 0^+$ makes even the expected statistical error exceed the stated bound for arbitrarily large $N$.
- **Counterexamples**: `Papers.arxiv_2510_07500.errata_sta_error_pointwise_counterexample` and `Papers.arxiv_2510_07500.errata_sta_error_zero_c_counterexample` (`OptimalBinScaling.lean`).
- **Formalization**: Explicit finite-sample expectation bound assuming $c_0 > 0$ proved unconditionally for all $k \ge 2, N \ge 2$ in `Papers.arxiv_2510_07500.expected_markovGJS_stat_error_le` (`StatisticalErrorBound.lean`), instantiated on non-degenerate chains in `Papers.arxiv_2510_07500.exists_theorem42_stat_error_witness` (`OptimalBinScaling.lean`).

---

### 8. Algebraic Typo in the Optimal Bin-Count Prefactor (`example_paper.tex:L1777`)

- **Source location**: `example_paper.tex:1774-1780` (`arXiv:2510.07500v1`, Appendix D.2.5, display at `example_paper.tex:L1777`).
- **Note**: Setting the derivative of $f(k) = c_1 k^{3/2} N^{-1/2} + c_2 / k$ to zero gives $\frac{3}{2} c_1 k^{1/2} N^{-1/2} = c_2 k^{-2}$, hence $k^{5/2} = \frac{2 c_2}{3 c_1} N^{1/2}$ and $k^* = (2 c_2 / (3 c_1))^{2/5} N^{1/5}$. The display at `example_paper.tex:L1777` prints $(4 c_2 / (3 c_1))^{2/7} N^{1/5}$, which is neither a critical point nor a minimizer of $f$ (e.g., at $c_1 = c_2 = N = 1$).
- **Counterexample**: `Papers.arxiv_2510_07500.errata_optimal_bin_exponent_counterexample` (`OptimalBinScaling.lean`).
- **Formalization**: Unique strict global minimizer $k^* = (2 c_2 / (3 c_1))^{2/5} N^{1/5}$ proved in `Papers.arxiv_2510_07500.optimal_bin_count_scaling` (`OptimalBinScaling.lean`).

---

### 9. Variance Scaling, Row-Weight Alignment, and Centering in Theorem D.14 (and Lemma D.11)

- **Source location**: `example_paper.tex:1787-1803` (Lemma D.11, `GJS-exp`) and `example_paper.tex:1867-2062` (`arXiv:2510.07500v1`, Appendix D.3.3, `thm:asymptotic-normality`, displays at `example_paper.tex:L1872,L1881,L1887,L1901,L1954,L1991,L2015,L2047,L2053`).
- **Note**:
  1. **Normalization in Lemma D.11 (`GJS-exp`)**: The first-order coefficients $(\alpha \iota_1, \iota_2)$ correspond to the unnormalized divergence `gjsUnnorm = (1 + α) * gjsDiv`; the Section 2 normalized divergence `gjsDiv` has first-order coefficients $(\frac{\alpha}{1+\alpha} \iota_1, \frac{1}{1+\alpha} \iota_2)$.
  2. **Variance scaling at `example_paper.tex:L1872,L1881,L1887,L2053`**: Dividing $\sqrt{n}(\Delta\mathrm{GJS}_n - \mu_{H_\bullet})$ by $\sqrt{\sigma_{H_\bullet}^2}$ where $\sigma_{H_\bullet}^2 = \frac{\alpha^2}{N^2} \sigma_{1,\bullet}^2 + \frac{1}{n^2} \sigma_{2,\bullet}^2 = \Theta(n^{-2})$ rescales the normalized statistic by an extra $\Theta(n)$ factor, causing it to diverge rather than converge to $\mathcal{N}(0, 1)$. The correct limiting variance of $\sqrt{n}(\Delta\mathrm{GJS}_n - \mu_{H_\bullet})$ is $v_{H_\bullet} = \frac{\alpha}{(1 + \alpha)^2}\sigma_{1,\bullet}^2 + \frac{1}{(1 + \alpha)^2}\sigma_{2,\bullet}^2$ (for normalized `deltaGJS`) or $\alpha \sigma_{1,\bullet}^2 + \sigma_{2,\bullet}^2$ (for `deltaGJSUnnorm`), where $\sigma_{1,\bullet}^2, \sigma_{2,\bullet}^2$ are the per-step conditional martingale variances.
  3. **Row weights and centering at `example_paper.tex:L1901,L1954,L1991,L2015,L2047`**: The expansion of $\mathrm{GJS}(\hat{M}_Q, \hat{M}_T, \alpha)$ at $(M_Q, M_P)$ weights both linear terms by $\pi_Q$ rather than $\pi_Q$ and $\pi_P$ (requiring the density-ratio weight $\pi_Q(s) / \pi_P(s)$ in the test-side sum when $\pi_P \ne \pi_Q$), and the resolvent variance formula requires the centered observable $\tilde{f}_1 = f_1 - \mu_1$ in $\|\tilde{f}_1\|^2$ (and conditional centering $f(s, a) - \mathbb{E}_M[f(s, \cdot)]$, for which the lifted edge-chain resolvent collapses exactly to the conditional martingale variance).
- **Counterexamples**: `Papers.arxiv_2510_07500.errata_clt_sqrt_n_scaling_counterexample` and `Papers.arxiv_2510_07500.errata_clt_variance_centering_counterexample` (`DecisionAsymptoticsErrata.lean`).
- **Formalization**:
  - Both normalized and unnormalized GJS Taylor expansions proved in `Papers.arxiv_2510_07500.hasFDerivAt_gjsDiv`, `Papers.arxiv_2510_07500.hasFDerivAt_gjsUnnorm`, and `Papers.arxiv_2510_07500.markovGJS_taylor_remainder_bound` (`LikelihoodRatio.lean`).
  - Repaired asymptotic normality under both $H_0$ and $H_1$ (for both `deltaGJS` and `deltaGJSUnnorm`) proved in `Papers.arxiv_2510_07500.deltaGJS_asymptotic_normality_H0`, `Papers.arxiv_2510_07500.deltaGJS_asymptotic_normality_H1`, `Papers.arxiv_2510_07500.deltaGJSUnnorm_asymptotic_normality_H0`, and `Papers.arxiv_2510_07500.deltaGJSUnnorm_asymptotic_normality_H1` (`DecisionAsymptotics.lean`), with a simultaneous four-part witness in `Papers.arxiv_2510_07500.exists_surpMark_asymptotic_normality_witness` (`DecisionAsymptoticsErrata.lean`). Note that `deltaGJS_asymptotic_normality_H0/H1` and `deltaGJSUnnorm_asymptotic_normality_H0/H1` strengthen Assumption D.1's irreducibility and aperiodicity hypotheses to strict entrywise positivity (`∀ s a, 0 < M s a`) on `M_P` and `M_Q`.

## Source & Attribution

- **Title**: *Black-Box Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence*
- **Author(s)**: Shuangyi Chen, Ashish Khisti
- **Copyright**: Copyright © 2026 Shuangyi Chen, Ashish Khisti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07500 (`arXiv:2510.07500v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
