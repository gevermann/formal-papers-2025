# Unifying the Landscape of Super-Logarithmic Dynamic Cell-Probe Lower Bounds

Lean 4 (`v4.36.0`) formalization of Young Kun Ko, *Unifying the Landscape of Super-Logarithmic
Dynamic Cell-Probe Lower Bounds* (`arXiv:2510.17717`), built directly on `Mathlib`, `TauCeti`,
`Cslib.CellProbe`, and `CslibFrontier` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Unifying the Landscape of Super-Logarithmic Dynamic Cell-Probe Lower Bounds*
- **Author(s)**: Young Kun Ko
- **Copyright**: Copyright © 2025 Young Kun Ko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.17717 (`arXiv:2510.17717`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture and Modules

- `Papers/arxiv_2510_17717.lean` — Top-level umbrella exporting all 17 submodules.
- `Papers/arxiv_2510_17717/InfoTheory.lean` — KL divergence, Pinsker's inequality, entropy chain
  rule, and mutual information inequalities (Section 2.1).
- `Papers/arxiv_2510_17717/MinEntropy.lean` — Rényi 2-entropy, min-entropy, average min-entropy,
  DORS chain rule, KKL-style hypercontractivity, and direct average min-entropy Fourier-bias bounds
  (Section 4.1).
- `Papers/arxiv_2510_17717/Defs.lean` — Zero-mean row normalization, one-way discrepancy, static
  cache and dynamic chronogram cell-probe models (`StaticCacheDS`, `DynamicGMPDS` on
  `Cslib.CellProbe.IndexedScheme`), and quantitative hardness `IsHardAtEpoch`.
- `Papers/arxiv_2510_17717/MinEntropyChainRule.lean` — Prefix strong chain rule for min-entropy
  (`thm_strong_chain_rule_min_prefix`) and telescoping corollary (`cor_strong_chain_rule_min`).
- `Papers/arxiv_2510_17717/MinEntropyChainRuleCounterexample.lean` — Formal counterexample
  (`thm_strong_chain_rule_min_arbitrary_subset_counterexample`) to the arbitrary-subset version of
  `thm:strong_chain_rule_min`.
- `Papers/arxiv_2510_17717/ChebyshevApprox.lean` — Newton-basis Chebyshev polynomial approximation
  with controlled binomial-weight coefficients.
- `Papers/arxiv_2510_17717/BernoulliEncoding.lean` — Snapshot message encoding (`lyMsgBits`),
  i.i.d. Bernoulli PMF algebra, Chernoff bound, and polynomial-weight pre-image operator.
- `Papers/arxiv_2510_17717/LySimulation.lean` — Static-cache-to-one-way simulation theorem
  (`thm_ly_simulation`).
- `Papers/arxiv_2510_17717/Simulation.lean` — Dynamic chronogram conditioning (`cl_good_event_minus_i`,
  `cl_good_event`) and dynamic-to-one-way simulation (`thm_simulation`).
- `Papers/arxiv_2510_17717/CombinatorialProcess.lean` — Sequential query-selection random process
  and one-way-to-rectangle reduction (`cl_one_way_to_rectangle`).
- `Papers/arxiv_2510_17717/CombinatorialLB.lean` — Information-leakage bound (`cl_little_info_s`)
  and literal-`m` counterexample (`cl_little_info_s_literal_m_counterexample`).
- `Papers/arxiv_2510_17717/CombinatorialCorr.lean` — Coordinate marginal proximity (`cl_s_l_1`) and
  low-correlation bound (`cl_low_correlation`).
- `Papers/arxiv_2510_17717/MainCombinatorial.lean` — Main combinatorial upper bound
  (`thm_main_combinatorial`).
- `Papers/arxiv_2510_17717/Applications.lean` — Hadamard quasi-randomness (`fact_hadamard`),
  inner-product hardness (`lem_ip_hard`), and Sherstov pattern-matrix lifting (`lem_pattern_matrix`,
  `odisc_pattern_matrix_le`).
- `Papers/arxiv_2510_17717/MainTheorem.lean` — Unified dynamic cell-probe lower bound
  (`thm_main_formal_finite`, `thm_main_formal`, `thm_main_formal_superlog`), inner-product
  corollary (`cor_multiphase_ip_lower_bound`), and concrete non-degenerate joint-hypothesis witness
  (`thm_main_formal_nonvacuous`).
- `Papers/arxiv_2510_17717/ZeroXorBasic.lean` — Generalized 0-XOR definitions, `prop_good_MB`,
  `lem_good_MB`, `fact_mcdiarmid`, `avgMinEntropy_block_bounded_diff`,
  `lem_inductive_2_counterexample`, `lem_KKL_applied`, and `cor_kkl_applied`.
- `Papers/arxiv_2510_17717/ZeroXor.lean` — Inductive prefix concentration (`lem_min_main`),
  single-epoch discrepancy (`oneWayDiscBound_zeroXorEpoch_le`), main 0-XOR hardness
  (`thm_min_main`), and dynamic lower-bound corollary (`cor_zero_xor_lower_bound`).

## Formalized Results

| Paper Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2510_17717.*`) | Module | Status |
| --- | --- | --- | --- |
| Theorem 1.3 (Informal, `L299`) | `thm_main_formal_finite`, `thm_main_formal`, `thm_main_formal_superlog` | `MainTheorem.lean` | Proved (quantitative form) |
| Theorem 1.4 (`thm:ly_simulation`, `L374` / `L605`) | `thm_ly_simulation` | `LySimulation.lean` | Proved |
| Fact 2.2 (`fact:conditioningentropy`, `L431`) | `fact_conditioning_decreases_entropy` | `InfoTheory.lean` | Proved |
| Fact 2.5 (`fact:KL_Mutual`, `L458`) | `fact_kl_mutual` | `InfoTheory.lean` | Proved |
| Fact 2.6 (`fact:pinsker`, `L438`) | `fact_pinsker` | `InfoTheory.lean` | Proved |
| Facts 2.7–2.9 (`fact:chainrule`, `L445`) | `fact_chain_rule`, `fact_chain_rule_mono`, `fact_chain_rule_anti` | `InfoTheory.lean` | Proved |
| Theorem 3.1 (`thm:main_formal`, `L515`) | `thm_main_formal_finite`, `thm_main_formal`, `thm_main_formal_superlog`, `thm_main_formal_nonvacuous` | `MainTheorem.lean` | Proved (with non-vacuity witness) |
| Theorem 3.2 (`thm:simulation`, `L590`) | `thm_simulation` | `Simulation.lean` | Proved |
| Claim 3.4 (`cl:good_event_minus_i`, `L649`) | `cl_good_event_minus_i` | `Simulation.lean` | Proved |
| Claim 3.5 (`cl:good_event`, `L662`) | `cl_good_event` | `Simulation.lean` | Proved |
| Theorem 3.6 (`thm:main_combinatorial`, `L728`) | `thm_main_combinatorial` | `MainCombinatorial.lean` | Proved |
| Claim 3.7 (`cl:little_info_s`, `L750`) | `cl_little_info_s`, `cl_little_info_s_literal_m_counterexample` | `CombinatorialLB.lean` | Proved (repaired denominator `\|Q₁\|`; literal `m` refuted) |
| Claim 3.8 (`cl:s_l_1`, `L786`) | `cl_s_l_1` | `CombinatorialCorr.lean` | Proved (repaired denominator `\|Q₁\|`) |
| Claim 3.9 (`cl:one-way_to_rectangle`, `L822`) | `cl_one_way_to_rectangle` | `CombinatorialProcess.lean` | Proved |
| Claim 3.10 (`cl:low_correlation`, `L872`) | `cl_low_correlation` | `CombinatorialCorr.lean` | Proved |
| `fact:renyi` (`L1110`) | `fact_renyi`, `fact_renyi_cond` | `MinEntropy.lean` | Proved |
| Lemma 4.4 (`lem:dors`, `L1128`) | `lem_dors` | `MinEntropy.lean` | Proved |
| Claim 4.5 (`cl:conditioning_infty`, `L1135`) | `cl_conditioning_infty` | `MinEntropy.lean` | Proved |
| Claim 4.6 (`cl:min_entropy_supp`, `L1169`) | `cl_min_entropy_supp` | `MinEntropy.lean` | Proved |
| Theorem 4.7 (`thm:strong_chain_rule_min`, `L1187`) | `thm_strong_chain_rule_min_prefix`, `thm_strong_chain_rule_min_arbitrary_subset_counterexample` | `MinEntropyChainRule.lean`, `MinEntropyChainRuleCounterexample.lean` | Proved (prefix form; arbitrary-subset refuted) |
| Corollary 4.8 (`L1209`) | `cor_strong_chain_rule_min` | `MinEntropyChainRule.lean` | Proved |
| Lemma 4.9 (`lem:kkl`, `L1231`) | `lem_kkl`, `sum_rpow_fourier_sq_le_of_avgMinEntropy` | `MinEntropy.lean` | Proved |
| `fact:hadamard` (`L1260`) | `fact_hadamard` | `Applications.lean` | Proved |
| Lemma 4.10 (`lem:ip_hard`, `L1269`) | `lem_ip_hard`, `cor_multiphase_ip_lower_bound` | `Applications.lean`, `MainTheorem.lean` | Proved |
| Lemma 4.13 (`lem:pattern_matrix`, `L1299`) | `lem_pattern_matrix`, `odisc_pattern_matrix_le` | `Applications.lean` | Proved |
| Theorem 5.2 (`thm:min_main`, `L1356`) | `thm_min_main`, `cor_zero_xor_lower_bound` | `ZeroXor.lean` | Proved (repaired; bypasses `lem:inductive_2`) |
| Proposition 5.3 (`prop:good_MB`, `L1381`) | `prop_good_MB` | `ZeroXorBasic.lean` | Proved (prefix form) |
| Lemma 5.4 (`lem:good_MB`, `L1406`) | `lem_good_MB` | `ZeroXorBasic.lean` | Proved (repaired general slack) |
| Lemma 5.5 (`lem:inductive_2`, `L1449`) | `avgMinEntropy_block_bounded_diff`, `lem_inductive_2_counterexample` | `ZeroXorBasic.lean` | **Bypassed** (arbitrary-subset step refuted; bounded-differences proved; `lem:min_main`/`thm:min_main` proved directly without it) |
| `fact:mcdiarmid` (`L1461`) | `fact_mcdiarmid` | `ZeroXorBasic.lean` | Proved (corrected sign) |
| Lemma 5.7 (`lem:KKL_applied`, `L1538`) | `lem_KKL_applied` | `ZeroXorBasic.lean` | Proved |
| Corollary 5.8 (`cor:kkl_applied`, `L1592`) | `cor_kkl_applied` | `ZeroXorBasic.lean` | Proved (repaired exponent) |
| Lemma 5.9 (`lem:min_main`, `L1617`) | `lem_min_main` | `ZeroXor.lean` | Proved (bypasses `lem:inductive_2`) |

## Formalization Notes

During formalization of `arXiv:2510.17717`, we encountered and resolved the following technical
points in the source manuscript (`main.tex`), while preserving
unconditional formal proofs of every main theorem (`thm:main_formal`, `thm:simulation`,
`thm:ly_simulation`, `thm:main_combinatorial`, `lem:ip_hard`, `lem:pattern_matrix`,
`lem:min_main`, and `thm:min_main`):

1. **Arbitrary-subset vs. prefix conditioning in `thm:strong_chain_rule_min` (`main.tex:1187-1205`)**:
   As stated, `thm:strong_chain_rule_min` asserts that a partition $\mathcal{B}$ of size
   $O(t (\log\log |\mathcal{X}| + \log\log \varepsilon^{-1} + \log(t/\delta)))$ achieves the
   min-entropy chain rule and $|\widetilde{H}_\infty - H_\infty| \le O(\delta)$ simultaneously for
   *every* subset $I \subseteq [i - 1]$ of earlier coordinates. For arbitrary subsets $I$, this
   statement does not hold: `Papers.arxiv_2510_17717.thm_strong_chain_rule_min_arbitrary_subset_counterexample`
   constructs an explicit distribution (`antiDist`) on $2r + 1$ coordinates where every partition
   satisfying the bit-length and coverage bounds has a heavy bucket $B$ and an index subset $I$
   violating $|\widetilde{H}_\infty(X_i \mid X_I, B) - H_\infty(X_i \mid X_I, B)| \le C_{\mathrm{err}} \delta$.
   For prefix subsets $I = \{0, \dots, i - 1\}$ (the regime used by the backward-bucketing proof in
   `main.tex:1187-1226`), the theorem holds verbatim and is proved in
   `Papers.arxiv_2510_17717.thm_strong_chain_rule_min_prefix` together with its telescoping
   corollary `Papers.arxiv_2510_17717.cor_strong_chain_rule_min`.

2. **Denominator `|Q₁|` vs. `m` in `cl:little_info_s` (`main.tex:750-758`) and `cl:s_l_1` (`main.tex:786-790`)**:
   In `cl:little_info_s`, the bound is written with denominator $m$ (`(C + l) / m`), whereas the
   sequential extraction chooses indices without replacement from the active subset $\mathcal{Q}_1$
   of size $|\mathcal{Q}_1| \ge g_i m / 2$. When $|\mathcal{Q}_1| \ll m$, the literal denominator
   $m$ can fail; `Papers.arxiv_2510_17717.cl_little_info_s_literal_m_counterexample` exhibits a
   concrete distribution where the mutual information exceeds `(C + l) / m` for arbitrary `m`.
   Replacing `m` with `|Q₁|` (which equals $\Omega(g_i m)$ in `thm:main_formal`) yields the sharp
   bounds proved in `Papers.arxiv_2510_17717.cl_little_info_s` and
   `Papers.arxiv_2510_17717.cl_s_l_1`, which feed directly into
   `Papers.arxiv_2510_17717.thm_main_combinatorial` and `Papers.arxiv_2510_17717.thm_main_formal_finite`.

3. **Typographical signs and directions in Section 5.2 (`main.tex:1385, 1468, 1682-1718`)**:
   - In `fact:mcdiarmid` (`main.tex:1468`), the right-hand side omits the minus sign in the exponent
     ($\exp(2\varepsilon^2 / \sum c_i^2)$ instead of $\exp(-2\varepsilon^2 / \sum c_i^2)$);
     `Papers.arxiv_2510_17717.fact_mcdiarmid` formalizes the standard negative-exponent bound via
     `TauCeti.Probability.McDiarmid.Independent`.
   - In `eq:good_MB_condition_thmproof` (`main.tex:1696`), the inequality direction is reversed
     (`≤` instead of `≥`, whereas `eq:good_MB` at `main.tex:1434` has the intended `≥`).
   - At `main.tex:1385, 1682, 1686, 1692, 1718`, $\exp(n^{-\Omega(1)})$ is written where the
     exponentially small error $\exp(-n^{\Omega(1)})$ is intended.

4. **Exponent arithmetic in `cor:kkl_applied` (`main.tex:1592-1607`)**:
   At `main.tex:1605`, the ratio $2^{1 + R \log(4\gamma)} / 2^{R \log(8\gamma)}$ equals
   $2^{1 - R}$ rather than $2^{1 - 2R}$. In `Papers.arxiv_2510_17717.lem_KKL_applied` and
   `Papers.arxiv_2510_17717.cor_kkl_applied`, applying `sum_rpow_fourier_sq_le_of_avgMinEntropy`
   directly avoids the extra factor of $2$ and gives the sharp tail bound
   $(4 L / (R M))^R / \varepsilon^2$ (which evaluates to $2^{-R}$ for $L = \gamma R M$ and
   $\varepsilon = (8\gamma)^{R/2}$, still $n^{-\Omega(1)}$ for $R = \Theta(\log n)$).

5. **Tail threshold in `lem:good_MB` (`main.tex:1406-1430`)**:
   At `main.tex:1428`, the step $D \cdot 2^{-(|M| + |\mathcal{B}|)} \le 2^{-n^{1/3}}$ holds when
   $|M| + |\mathcal{B}| \ge n^{1/3} + \log_2 D$, rather than for arbitrary small $|M| + |\mathcal{B}|$.
   `Papers.arxiv_2510_17717.lem_good_MB` proves the exact general tail bound $D \cdot 2^{-\Delta}$
   for any slack $\Delta \in \mathbb{R}$, eliminating any lower-bound assumption on $|M|$.

6. **Direct unconditional proof of `lem:min_main` and `thm:min_main` bypassing `lem:inductive_2` (`main.tex:1449-1720`)**:
   The proof of `lem:inductive_2` (`main.tex:1479-1488`) applies the arbitrary-subset form of
   `thm:strong_chain_rule_min` (refuted in `Papers.arxiv_2510_17717.lem_inductive_2_counterexample`).
   We prove the unconditional block bounded-differences inequality in
   `Papers.arxiv_2510_17717.avgMinEntropy_block_bounded_diff`, and prove both
   `Papers.arxiv_2510_17717.lem_min_main` and `Papers.arxiv_2510_17717.thm_min_main`
   unconditionally by applying full-column average-min-entropy hypercontractivity
   (`Papers.arxiv_2510_17717.sum_rpow_fourier_sq_le_of_avgMinEntropy`) together with
   `Papers.arxiv_2510_17717.avgMinEntropy_filter_fst_ge` and
   `Papers.arxiv_2510_17717.lem_good_MB`, without introducing partition bucketing $\mathcal{B}$.

7. **Section 5.1 (`Lemma 5.4 of [LY25]`, `main.tex:1332-1346`)**:
   Section 5.1 quotes Lemma 5.4 of Larsen–Yu (2025) as an expository reinterpretation whose details
   are explicitly omitted by the author (`main.tex:1346`) and is unused elsewhere in the paper.
