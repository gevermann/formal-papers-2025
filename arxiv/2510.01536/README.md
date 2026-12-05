# QScale: Probabilistic Chained Consensus for Moderate-Scale Systems (`arXiv:2510.01536`)

Lean 4 (`v4.36.0`) formalization of *QScale: Probabilistic Chained Consensus for Moderate-Scale Systems* by Hasan Heydari, Alysson Bessani, and Kartik Nayak (`arXiv:2510.01536`), compiled unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, and zero megatheorem axioms.

Every compiled mathematical result in `main.tex` is formalized in `namespace Papers.arxiv_2510_01536`, reusing canonical carriers from `Mathlib` (`ProbabilityTheory.binomial`, `PMF`, `Matrix`, `Finset`, `unitInterval`) and `CslibFrontier` (`Cslib.Probability.PMF.coin`, `Cslib.Probability.PMF.pi`, `Cslib.Probability.MarkovChain`, `Cslib.Distributed.PartialSynchrony.quorum_inter_notMem`, Chernoff and Hoeffding tail inequalities). Where a compiled statement in `arXiv:2510.01536` has a sign, direction, or boundary discrepancy, we document it in [Formalization Notes](#formalization-notes), ship a compiling counterexample theorem under standard Lean axioms, and prove the sharp repaired result and all downstream theorems.

## Source & Attribution

- **Title**: *QScale: Probabilistic Chained Consensus for Moderate-Scale Systems*
- **Author(s)**: Hasan Heydari, Alysson Bessani, Kartik Nayak
- **Copyright**: Copyright © 2026 Hasan Heydari, Alysson Bessani, Kartik Nayak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01536 (`arXiv:2510.01536`); arXiv:2510.01536
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2510_01536.lean` — Root umbrella module re-exporting all seven submodules.
- `Papers/arxiv_2510_01536/Protocol.lean` — Core protocol data structures (`Block`, `Certificate`, `CertifiedBlock`, `IsChain`, `ConsecutiveEpochs`, `IsCommittedLedger`, `LedgerSafe`, `ConflictingCertifiedChains`, `HonestVotingDiscipline`), deterministic partial-synchrony quorum-intersection and locking (`psync_quorum_intersection_or_le_half`, `psync_conflicting_chains_small_candidate_pairs`), Section 3.3 expected message complexity bounds, and Appendix B hypergeometric CDF (`hypergeometricCDF`).
- `Papers/arxiv_2510_01536/Chernoff.lean` — Bernoulli product spaces on `Cslib.Probability.PMF.pi` and `coin`, Appendix C multiplicative Chernoff bounds (Eqs. (1)–(2)), Hoeffding lower tail, exponential bounds, and exact bridge to `ProbabilityTheory.binomial`.
- `Papers/arxiv_2510_01536/Propagation.lean` — Finite Markov chain `propMarkovChain` for block propagation, Appendix D Theorem 1 (`thm_all_receive_exp`, `thm_all_receive`), Appendix D Theorem 2 (`thm_all_receive_exact`), and positivity (`propagation_all_receive_pos`).
- `Papers/arxiv_2510_01536/PartialSyncSafety.lean` — Appendix E Lemma 1 (`lem_psync_safety_1`, `lem_psync_safety_1_exact`), Lemma 2 (`lem_psync_safety_2`), Theorem 3 (`thm_psync_safety`, end-to-end `thm_psync_safety_of_conflicting_chains`), Corollary 1 (`cor_psync_safety`), and compiled counterexamples.
- `Papers/arxiv_2510_01536/SyncSafety.lean` — Appendix F Lemma 3 (`lem_4TvB0G`), single-block and multi-stage Synchrony Safety (`sync_safety_single_block`, `thm_sync_safety_stages`, `prod_sync_prop_bounds_eq`, `thm_sync_safety_pure_byz`, `thm_sync_safety_pure_prop`, `thm_sync_safety_uniform_dominance`), and algebraic proof-step counterexamples.
- `Papers/arxiv_2510_01536/Liveness.lean` — Appendix G Lemma 4 (`lem_percentage_0`, `lem_percentage_0_exp`), Corollary 2 (`cor_percentage_0`), Lemma 5 (`lem_percentage`, `lem_percentage_exp_sufficient`), exact Corollary 3 (`cor_percentage`), Lemma 6 (`lem_qc_max`, `lem_qc`), Corollary 4 (`cor_liveness_5_max`, `cor_liveness_5`), Theorem 5 unclamped-formula disproofs and sharp repairs (`thm_liveness_clamped`, `thm_liveness_exact_prop`, `thm_liveness_general_chi_rounds`), and asymptotic probability-`1` liveness (`thm_asymptotic_liveness_prob_one`).
- `Papers/arxiv_2510_01536/Witnesses.lean` — Section 1 combined theorem (`qscale_main_guarantees`) and concrete non-degenerate joint-hypothesis witnesses (`Fin 10`, `Fin 100`, `n = 500`).

## Main Results

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2510_01536.*`) | Status |
| :--- | :--- | :--- |
| Section 1 Informal Main Result (`main.tex:164-178`) | `qscale_main_guarantees`, `witness_qscale_main_guarantees` | Repaired (inherits sharp repairs below) |
| Section 3.2 Algorithms 1–2 (`main.tex:436-590`) | `Block`, `Certificate`, `CertifiedBlock`, `IsChain`, `ConsecutiveEpochs`, `IsCommittedLedger`, `LedgerSafe`, `ConflictingCertifiedChains`, `HonestVotingDiscipline`, `psync_quorum_intersection_or_le_half`, `psync_conflicting_chains_small_candidate_pairs` | Faithful |
| Section 3.3 Complexity Analysis (`main.tex:638-665`) | `epochExpectedMessages_le`, `perBlockExpectedMessages_le`, `leaderExpectedMessages_le`, `amortizedPerProcessMessages_le` | Faithful |
| Appendix B Static Committee (`main.tex:902-916`) | `hypergeometricCDF`, `hypergeometricCDF_nonneg`, `hypergeometricCDF_mono` | Faithful |
| Appendix C Chernoff Eqs. (1)–(2) (`main.tex:961-969`) | `chernoff_lower_tail`, `chernoff_upper_tail`, `hoeffding_lower_tail`, `bernoulliProduct_count_prob_eq_binomial` | Faithful |
| Appendix D Theorem 1 (`thm:all:receive`, `main.tex:977-1011`) | `thm_all_receive_exp`, `thm_all_receive` | Faithful |
| Appendix D Theorem 2 (`thm:all:receive:exact`, `main.tex:1013-1066`) | `propRoundStep_card_prob_eq_matrix`, `propMarkovChain_pow_card_prob_eq_matrix_pow`, `thm_all_receive_exact`, `propagation_all_receive_pos` | Faithful |
| Appendix E Lemma 1 (`lem_psync_safety_1`, `main.tex:1095-1135`) | `lem_psync_safety_1`, `lem_psync_safety_1_exact`, `lem_psync_safety_1_literal_counterexample` | Repaired (see Note 1) |
| Appendix E Lemma 2 (`lem_psync_safety_2`, `main.tex:1137-1195`) | `cond_inter_union_le`, `lem_psync_safety_2`, `lem_psync_safety_2_literal_counterexample` | Repaired (see Note 1) |
| Appendix E Theorem 3 (`thm_psync_safety`, `main.tex:1197-1327`) | `thm_psync_safety`, `thm_psync_safety_of_conflicting_chains`, `witness_committed_and_conflicting_chains_psync` | Repaired (see Note 1) |
| Appendix E Corollary 1 (`cor_psync_safety`, `main.tex:1329-1336`) | `cor_psync_safety`, `cor_psync_safety_zero_slack_counterexample`, `witness_cor_psync_safety_moderate_scale` | Repaired (see Note 2) |
| Appendix F Lemma 3 (`lem_4TvB0G`, `main.tex:1341-1368`) | `lem_4TvB0G` | Faithful |
| Appendix F Synchrony Safety Theorem (`main.tex:1370-1436`) | `sync_safety_single_block`, `thm_sync_safety_stages`, `prod_sync_prop_bounds_eq`, `thm_sync_safety_pure_byz`, `thm_sync_safety_pure_prop`, `thm_sync_safety_uniform_dominance`, `sync_safety_product_exponent_counterexample`, `sync_safety_max_prod_counterexample`, `witness_sync_safety` | Repaired (see Note 3) |
| Appendix G Lemma 4 (`lem:percentage:0`, `main.tex:1441-1464`) | `lem_percentage_0`, `lem_percentage_0_exp` | Faithful |
| Appendix G Corollary 2 (`cor:percentage:0`, `main.tex:1466-1472`) | `cor_percentage_0` | Faithful |
| Appendix G Lemma 5 (`thm:percentage`, `main.tex:1474-1537`) | `lem_percentage`, `lem_percentage_exp_sufficient`, `lem_percentage_exp_direction_counterexample` | Repaired (see Note 4) |
| Appendix G Corollary 3 (`cor:percentage`, `main.tex:1539-1560`) | `cor_percentage` | Faithful (see Note 4) |
| Appendix G Lemma 6 (`lem:qc`, `main.tex:1562-1604`) | `lem_qc_max`, `lem_qc`, `lem_qc_negative_product_counterexample` | Repaired (see Note 5) |
| Appendix G Corollary 4 (`cor_liveness_5`, `main.tex:1606-1617`) | `cor_liveness_5_max`, `cor_liveness_5` | Repaired (see Note 5) |
| Appendix G Theorem 5 (Liveness, `main.tex:1619-1655`) | `thm_liveness_clamped`, `thm_liveness_exact_prop`, `thm_liveness_general_chi_rounds`, `thm_asymptotic_liveness_prob_one`, `thm_liveness_literal_factors_incompatible`, `thm_liveness_literal_counterexample_even`, `thm_liveness_literal_counterexample_all_kappa`, `witness_liveness_asymptotic`, `witness_liveness_general_chi_rounds` | Repaired (see Note 5) |

## Formalization Notes

All notes below pertain strictly to compiled statements in `main.tex` (`arXiv:2510.01536`). Each statement discrepancy is accompanied by a compiling counterexample theorem under standard Lean axioms and a sharp repaired theorem covering all downstream results.

### 1. Reversed `δ` Inequality in Appendix E (`lem_psync_safety_1`, `lem_psync_safety_2`, `thm_psync_safety`)

In `arXiv:2510.01536`, Lemma 1 (`main.tex:1102`), Lemma 2 (`main.tex:1143`), and Theorem 3 (`main.tex:1204`) state the parameter condition as $\delta \ge \frac{2q}{(n+f)p_{\mathrm{vote}}} - 1$. In the upper-tail Chernoff bound $\Pr[X \ge q] \le \exp\bigl(-\frac{\delta^2 (n+f) p_{\mathrm{vote}}}{2(2+\delta)}\bigr)$, the proof requires $(1 + \delta)\mu \le q$, which rearranges to $0 \le \delta \le \frac{2q}{(n+f)p_{\mathrm{vote}}} - 1$. With the reversed direction $\ge$, sending $\delta \to \infty$ forces the upper bound toward $0$ while the true probability stays positive.

- **Counterexamples**: `Papers.arxiv_2510_01536.lem_psync_safety_1_literal_counterexample` (`Fin 4`, $f = 0$, $|C| = 2$, $q = 2$, $p_{\mathrm{vote}} = 1/2$, $\delta = 10$: $\Pr[X \ge 2] = 1/4 > e^{-25/3}$) and `Papers.arxiv_2510_01536.lem_psync_safety_2_literal_counterexample` ($\Pr[X_1 \ge 2 \wedge X_2 \ge 2] = 1/16 > 2 e^{-25/3}$).
- **Repairs**: `Papers.arxiv_2510_01536.lem_psync_safety_1` (and exact-equality specialization `lem_psync_safety_1_exact`), `lem_psync_safety_2`, `thm_psync_safety`, and end-to-end `thm_psync_safety_of_conflicting_chains` prove the exact bounds under $0 \le \delta \le \frac{2q}{(n+f)p_{\mathrm{vote}}} - 1$.

### 2. Zero-Slack Boundary and Lower Bound in Appendix E Corollary 1 (`cor_psync_safety`)

In `arXiv:2510.01536`, Corollary 1 (`main.tex:1329-1333`) assumes $q \ge (n+f)p_{\mathrm{vote}}/2$ and $p_{\mathrm{vote}} = O(\operatorname{polylog} n / n)$ and concludes exponential decay $e^{-c(\kappa-1)\operatorname{polylog} n}$. At the exact boundary $q = (n+f)p_{\mathrm{vote}}/2$ (giving $\delta = 0$), the bound of Theorem 3 reduces to $2^{\kappa-1} \ge 2$ for every $\kappa \ge 2$, and big-$O$ alone allows $p_{\mathrm{vote}} = 0$.

- **Counterexample**: `Papers.arxiv_2510_01536.cor_psync_safety_zero_slack_counterexample` verifies that at $\delta = 0$, $2^{\kappa-1} \cdot \mathrm{psyncSafetyBound}(n, f, p_{\mathrm{vote}}, 0)^{\kappa-1} = 2^{\kappa-1} \ge 2$ for all $\kappa \ge 2$.
- **Repair**: `Papers.arxiv_2510_01536.cor_psync_safety` proves exponential decay $\exp\bigl(-\frac{\delta_0^2 c_0}{4(2+\delta_0)} (\kappa - 1) (\log n)^d\bigr)$ under constant relative slack $\delta_0 > 0$ (i.e., $q \ge (1 + \delta_0)(n+f)p_{\mathrm{vote}}/2$) and asymptotic lower bound $p_{\mathrm{vote}} \ge c_0 (\log n)^d / n$ once $\log 2 \le \frac{\delta_0^2 c_0 (\log n)^d}{4(2+\delta_0)}$.

### 3. Product Exponent and $\prod \max$ Interchange in Appendix F Synchrony Safety

In `arXiv:2510.01536`, the Synchrony Safety Theorem (`main.tex:1370-1378`, proof `main.tex:1419-1436`) writes the propagation term as $\frac{1}{(\kappa - 1)!}\bigl(\frac{n-1}{3 p_{\mathrm{prop}}}\bigr)^{\kappa - 2}$ and bounds $\prod_{\ell=2}^{\kappa} \max(a, b_\ell)$ by $\max\bigl(a^{\kappa-1}, \prod_{\ell=2}^{\kappa} b_\ell\bigr)$. Neither algebraic step holds in general: the product over $\ell = 2, \dots, \kappa$ has $\kappa - 1$ factors, yielding exponent $\kappa - 1$ rather than $\kappa - 2$, and the product of stagewise maxima can strictly exceed the maximum of the two pure products when different stages are dominated by different regimes.

- **Counterexamples**: `Papers.arxiv_2510_01536.sync_safety_product_exponent_counterexample` ($\kappa = 2$, $n = 4$, $p_{\mathrm{prop}} = 1/2$: product equals $2 \ne 1$) and `Papers.arxiv_2510_01536.sync_safety_max_prod_counterexample` ($a = 1/2$, $b = (1, 1/4)$: $\max(a^2, b_0 b_1) = 1/4 < 1/2 = \max(a, b_0)\max(a, b_1)$).
- **Repairs**: `Papers.arxiv_2510_01536.sync_safety_single_block` proves the exact single-stage bound (`main.tex:1419`); `thm_sync_safety_stages` proves the exact multi-stage product of maxima; `prod_sync_prop_bounds_eq`, `thm_sync_safety_pure_byz`, `thm_sync_safety_pure_prop`, and `thm_sync_safety_uniform_dominance` establish the closed-form factorial bound with the exact exponent $\kappa - 1$ in both pure regimes and whenever one regime uniformly dominates all stages.

### 4. Reversed Exponential Condition in Appendix G Lemma 5 (`thm:percentage`) and Unconditional Proof of Corollary 3 (`cor:percentage`)

In `arXiv:2510.01536`, Lemma 5 (`main.tex:1474-1478`, proof `main.tex:1508-1517`) omits the definition $\delta = 1 - \frac{a(1-\epsilon)n}{\mu}$ from the theorem statement and writes the threshold condition as $a < 1 - \exp\bigl(-\frac{m p_{\mathrm{sample}}}{1 - p_{\mathrm{sample}}}\bigr)$. Because $(1 - p)^m \ge \exp\bigl(-\frac{m p}{1 - p}\bigr)$ for $p \in (0, 1)$, we have $1 - (1 - p)^m \le 1 - \exp\bigl(-\frac{m p}{1 - p}\bigr)$, so that condition is necessary rather than sufficient for $a < 1 - (1 - p)^m$ (as needed to ensure $\delta > 0$).

- **Counterexample**: `Papers.arxiv_2510_01536.lem_percentage_exp_direction_counterexample` shows that at $p = 1/2, m = 1$, $1 - (1 - p)^m = 1/2 < 1 - e^{-1} = 1 - \exp(-m p / (1 - p))$.
- **Repairs**: `Papers.arxiv_2510_01536.lem_percentage` states and proves Lemma 5 under the proof's exact condition $a < 1 - (1 - p_{\mathrm{sample}})^m$ with $\delta = 1 - a |C| / \mu$, and `lem_percentage_exp_sufficient` provides the sharp closed-form sufficient bound $1 - \exp(-m p_{\mathrm{sample}}) \le 1 - (1 - p_{\mathrm{sample}})^m$.
- **Unconditional exact Corollary 3 (`cor:percentage`, `main.tex:1539-1560`)**: Although the paper's proof of Corollary 3 substitutes $\phi = 1/2, \delta = 1/2$ into Lemma 5, the stated bound $1 - \frac{13}{|C|} - \frac{8}{|C| p_{\mathrm{sample}}}$ for $0.6321 |C|$ candidates under $|C| > n / 2$ and $p_{\mathrm{sample}} \ge 2 / \sqrt{n}$ is **true unconditionally as stated**. `Papers.arxiv_2510_01536.cor_percentage` proves the exact literal statement by choosing $\phi = 38/125$ for the first layer (Chernoff + $e^{-u} \le \frac{1}{eu}$) and Hoeffding's lower tail (`hoeffding_lower_tail`) with gap $\gamma = 0.1191$ for the second layer.

### 5. Sign Flips in Appendix G Lemma 6 / Corollary 4 and Incompatible Unclamped Factors in Theorem 5 (Liveness)

In `arXiv:2510.01536`:
1. Lemma 6 (`main.tex:1562-1570`) and Corollary 4 (`main.tex:1606-1614`) multiply two probability lower bounds of the form $1 - A$ and $1 - B$ without clamping at $0$. When both factors are negative, their product becomes positive and can strictly exceed $1$, invalidating the lower bound on a probability.
2. Theorem 5 (`main.tex:1619-1628`) takes the $\kappa$-th power of the unclamped product of three factors:
   $$\left(1 - \frac{13}{(1-\epsilon)n p_{\mathrm{vote}}}\right)\left(1 - \frac{13}{(1-\epsilon)n} - \frac{8}{(1-\epsilon)n p_{\mathrm{sample}}}\right)\left(1 - \frac{n-1}{3 p_{\mathrm{prop}}}\right).$$
   For valid system parameters ($n \ge 1$, $\epsilon \in [0, 1)$, $p_{\mathrm{sample}}, p_{\mathrm{vote}}, p_{\mathrm{prop}} \in (0, 1]$), nonnegativity of the second factor requires $n \ge 21$, whereas nonnegativity of the third factor requires $n \le 4$. Thus the three factors are mutually incompatible for every parameter choice, and the unclamped right-hand side can strictly exceed $1$.

- **Counterexamples**:
  - `Papers.arxiv_2510_01536.lem_qc_negative_product_counterexample`: at $|C| = 20, p_{\mathrm{sample}} = 1/2, p_{\mathrm{vote}} = 1/10, q = 1$, the unclamped Lemma 6 product exceeds $15 > 1$.
  - `Papers.arxiv_2510_01536.thm_liveness_literal_factors_incompatible`: proves no valid parameter tuple makes all three Theorem 5 factors simultaneously nonnegative.
  - `Papers.arxiv_2510_01536.thm_liveness_literal_counterexample_even`: at $n = 100, \epsilon = 0, p_{\mathrm{sample}} = p_{\mathrm{vote}} = p_{\mathrm{prop}} = 1/2$ (satisfying $p_{\mathrm{sample}} \ge 2 / \sqrt{100}$) and $\kappa = 2$, the literal right-hand side exceeds $1166 > 1$.
  - `Papers.arxiv_2510_01536.thm_liveness_literal_counterexample_all_kappa`: at $n = 3, \epsilon = 0, p_{\mathrm{sample}} = p_{\mathrm{vote}} = p_{\mathrm{prop}} = 1$, the literal right-hand side equals $(20/3)^\kappa > 1$ for every $\kappa \ge 1$.
- **Repairs**:
  - `Papers.arxiv_2510_01536.lem_qc_max` and `cor_liveness_5_max` prove the unconditional clamped forms (and `lem_qc`, `cor_liveness_5` prove the unclamped forms whenever at least one factor is nonnegative).
  - `Papers.arxiv_2510_01536.thm_liveness_clamped` proves the unconditional clamped $\kappa$-epoch bound.
  - `Papers.arxiv_2510_01536.thm_liveness_exact_prop` replaces the loose third factor with the exact Markov transition formula $I_\chi T^3 I_n$ from Theorem 2 (`thm_all_receive_exact`, matching the paper's own discussion at `main.tex:1078`), giving a strictly positive commitment bound across all moderate-scale regimes.
  - `Papers.arxiv_2510_01536.thm_liveness_general_chi_rounds` proves the unclamped closed-form bound for general initial holder size $\chi = |H_0|$ and propagation budget $r \ge 1$ whenever all three factors are nonnegative (witnessed non-trivially on `Fin 100` by `witness_liveness_general_chi_rounds`).
  - `Papers.arxiv_2510_01536.thm_asymptotic_liveness_prob_one` proves that across $M$ independent disjoint honest-leader windows of length $\kappa + 2$, the probability of committing a block is at least $1 - (1 - p_{\mathrm{win}})^M$ with $p_{\mathrm{win}} > 0$ and converges to $1$ as $M \to \infty$.
