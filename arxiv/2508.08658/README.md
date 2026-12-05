# Byzantine-Resilient Decentralized Online Resource Allocation (`arXiv:2508.08658`)

Formalization in Lean 4 of the decentralized online resource allocation framework, attack-free and Byzantine-resilient online primal-dual algorithms, robust aggregation analyses, and finite-horizon convergence theorems from Runhua Wang, Qing Ling, Hoi-To Wai, and Zhi Tian, *Byzantine-Resilient Decentralized Online Resource Allocation* (`arXiv:2508.08658`, publication date `2026-05-25`).

All formalized definitions, algorithms, supporting lemmas, main theorems, amended statements, counterexamples, and non-vacuity witnesses compile without `sorry` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to compiled text in `main.tex` (`arXiv:2508.08658`, publication date `2026-05-25`). Each discrepancy is witnessed by a machine-checked counterexample satisfying all applicable assumptions of the paper in `Errata.lean` or `ErrataAggregation.lean`, accompanied by a amended statement used in the formalization.

### 1. Constraint Violation Prefactor and Initial Sum in Eq. (43)

- **Source location**: Appendix A-A, Eq. (43) (`main.tex:740-748`).
- **Note**: Eq. (43) writes the prefactor $\frac{M}{2H - M}$ and sums the initial primal distance $\frac{1}{2\alpha} \sum_{i \in \mathcal{M}} \|P_i^1 - P_i^{0*}\|^2$ over all agents $i \in \mathcal{M}$. First, Algorithm 2 only updates primal strategies on benign agents $i \in \mathcal{H}$, so the telescoping primal sum from the saddle-point inequality (`alg2_saddle_bound`) runs over $i \in \mathcal{H}$. Second, when $2H < M$ (more than half of the agents are Byzantine), $2H - M < 0$, making the right-hand side of Eq. (43) strictly negative under valid Theorem 2 hypotheses while the left-hand side is nonnegative. Substituting $\lambda = \frac{(H/M) \sum_{t=1}^T \sum_{i \in \mathcal{H}} G_i^t(P_i^t)}{2(\theta H T / 2 + H / (2\beta))}$ into the saddle-point inequality yields the valid prefactor $(M/H)^2$ (with $P_i^{0*}$ summed over $i \in \mathcal{H}$).
- **Lean counterexample**: `Papers.arxiv_2508_08658.erratum_violation_factor_t2` (`Errata.lean`), on $K_5$ with $H = \{0, 1\}$ ($M/(2H - M) = -5$).
- **Formalized statement**: `Papers.arxiv_2508_08658.alg2_violation_bound` (`ByzantineResilient.lean`), which feeds directly into `theorem_two`.

### 2. Squared Contraction and Skewness Terms in Lemma 4

- **Source location**: Appendix A-A, Lemma 4 (`main.tex:958-967`, referencing Lemma 3, `main.tex:828-837`).
- **Note**: The statement of Lemma 4 prints $(4\rho^2 H + \chi^2)$, whereas the proof of Lemma 4 derives $4\rho H + \chi$ and the proof of Theorem 2 uses $4\rho H + \chi$. For small $\chi \in (0, 1)$, $\chi^2 < \chi$ causes the printed inequality to fail even under Lemma 3's $\rho < (1-\kappa)^2/(64H)$ hypothesis and $\epsilon = 1-\kappa-8\sqrt{\rho H}$ (`alg2Eps H κ ρ`).
- **Lean counterexample**: `Papers.arxiv_2508_08658.erratum_lemma5_squared_rho_chi` (`Errata.lean`), on $K_3$ with $H = \{0, 1\}$, $\rho = 0 < (1-\kappa)^2/(64H)$, $\chi = 1/400$, $\beta = 1/1000$, and $\theta = 1/10$ at $t = 1$.
- **Formalized statement**: `Papers.arxiv_2508_08658.lemma_four` (`ByzantineLemmas.lean`) with linear factor `4 * ρ * (H.card : ℝ) + skewness H E`.

### 3. Index-Set `i ∈ S_i^c` Mismatch, Denominator Boundary, and Case 2 (`‖\bar{λ}_i‖ > C_i`) of `ARC` Bridges

- **Source location**: Appendix A-C, Lemma 8 (`AGG(ARC)` Property 1 bridge), Lemma 9 (Variance reduction), and Lemma 10 (Bias clipping), `main.tex:1632-1844`.
- **Discrepancies**:
  1. **Inclusion of $i$ in $S_i^c$ and $\sum_{S_i^c} e_{ij} = 1$ boundary**: `main.tex:1634, 1638` defines $S_i^c := \{j \in \mathcal{N}_i \cap \mathcal{H} \cup \{i\} : \|\lambda_j\| \ge C_i\}$ (`1716` writes strict $> C_i$), which includes agent $i$ itself even though `ARC` leaves $y_i := \lambda_i$ unclipped (`main.tex:283, 1638`). Consequently, the step $y_j = \frac{C_i}{\|\lambda_j\|}\lambda_j$ in the variance-reduction proof (`main.tex:1725`) fails at $j = i$, falsifying Lemma 9 even in **Case 1** ($\|\bar{\lambda}_i\| \le C_i$) under both $> C_i$ and $\ge C_i$ (`21 > 0` on $K_4$ with $E_0 = [0.3, 0.6, 0.1]$, $\lambda = [10, -5, 0]$, $C_0 = 0$). Moreover, under $\ge C_i$, $C_0 = 0$ places every $j \in S_0$ in $S_0^c$, giving $\sum_{S_0^c} e_{0j} = 1$ (zero denominator $1 - \sum_{S_0^c} e_{0j}$ in Lemma 10 and Lemma 8; under $> C_i$, $\sum_{S_i^c} e_{ij} = 1$ also arises when $|\mathcal{N}_i| = 2 b_i$). In Case 2 ($\|\bar{\lambda}_i\| > C_i$) under literal $S_i^c$ with $\sum_{S_i^c} e_{ij} < 1$, Lemma 10 and the $\tilde{\rho} = 0$ case of Lemma 8 hold (`49 \le 81` on `arc4Etilde`), whereas Lemma 9 Case 2 (`13.41 > 1.7`) and Lemma 8 Case 2 with $\tilde{\rho} > 0$ (`99.0025 > 92.25` at $\tilde{\rho} = 5/4$ on a `PropertyOne` base aggregator) both fail under both $> C_i$ and $\ge C_i$.
  2. **Case 2 (`\|\bar{\lambda}_i\| > C_i`) under repaired $S_i^c \setminus \{i\}$**: Even after excluding $i$ from $S_i^c$ (`arcClippedSet`) so that Case 1 holds (`lemma_variance_reduction_case1`, `lemma_bias_clipping_raw`, `lemma_bias_clipping_case1`, `lemma_agg_arc_case1` under $\sum_{S_i^c \setminus \{i\}} e_{ij} < 1$), the Case 2 inequality (`main.tex:1775`) assumes $\|\bar{y}_i\| \le C_i$ whenever $\|\bar{\lambda}_i\| > C_i$. Because $y_i = \lambda_i$ remains unclipped, $\|\bar{y}_i\| > C_i$ can still occur, giving a counterexample to Case 2 of all three bounds on symmetric doubly stochastic weights (`16 > -16` and `49 > 21`).
- **Lean counterexamples**:
  - `Papers.arxiv_2508_08658.erratum_arc_literal_sc_false` (`ErrataAggregation.lean`): witnesses Case 1 Lemma 9 failure and $\sum_{S_0^c} e_{0j} = 1$ under literal $i \in S_0^c$ on $K_4$ ($H = \{0, 1, 2\}$, $b_k = |N_k \setminus H| = 1$, $2 b_k < 3$), plus Case 2 failure of Lemma 9 and Lemma 8 ($\tilde{\rho} = 5/4 > 0$, `PropertyOne`) under both $> C_0$ and $\ge C_0$.
  - `Papers.arxiv_2508_08658.erratum_arc_case2_false` (`ErrataAggregation.lean`): witnesses Case 2 failure of all three bounds under repaired `arcClippedSet` ($S_i^c \setminus \{i\}$) on $K_4$ with valid `ARC` parameters $b_k = 1$, $2 b_k < 3$, $\lambda = [10, 10, 0]$, $C_0 = 0$, $\|\bar{y}_0\| = 2 > 0$.
- **Amended theorems**: `lemma_variance_reduction_case1`, `lemma_bias_clipping_raw`, `lemma_bias_clipping_case1`, and `lemma_agg_arc_case1` (`AggregationArcBridge.lean`) prove the repaired $S_i^c \setminus \{i\}$ Case 1 statements; `lemma_agg_arc_repaired` establishes an unconditional contraction bridge for arbitrary $\lambda$ whenever $b_i = 0 \lor 2 b_i < |N_i|$ and $|N_i \setminus H| \le b_i$.

### 4. Lemma 6 (`SCC(ARC)`) and Lemma 7 (`IOS(ARC)`): Doubly Stochasticity, Case 2 Contraction, and Denominator Sign

- **Source location**: Appendix A-C, Lemma 6 (`main.tex:1501-1514`) and Lemma 7 (`main.tex:1547-1562`).
- **Discrepancies**:
  1. Both lemmas assert that the benign-agent matrix $E$ is doubly stochastic. When $\widetilde{E}$ is doubly stochastic (with positive support on graph edges and the diagonal) and satisfies $2 b_k < |N_k|$ and $W_k < 1/3$ for all benign agents $k \in \mathcal{H}$, asymmetry of $\widetilde{E}$ can still produce a row-stochastic (`benignAdjMatrix_row_sum`) yet non-column-stochastic matrix $E$. (Theorem 2 only requires $E$ to be row stochastic, measuring non-column-stochasticity by $\chi$.)
  2. Relying on Case 2 of Lemma 8, the stated contraction constant $\max_{k \in \mathcal{H}} \rho_{\text{claim}}(k)$ of `SCC(ARC)` fails when $\|\bar{\lambda}_i\| > C_i$, even when $1 - b_k \max_{S_k} \tilde{e}_{kj} > 0$ holds for every $k \in \mathcal{H}$.
  3. In `IOS(ARC)`, the denominator $1 - b_i \max_{j \in \mathcal{N}_i \cap \mathcal{H} \cup \{i\}} \tilde{e}_{ij}$ can be strictly negative even when $\sum_{j \in \mathcal{N}_{i, b_i}} \tilde{e}_{ij} < 1/3$ (e.g. when the self-weight $\tilde{e}_{ii}$ exceeds $1/b_i$), making the claimed second summand negative.
- **Lean counterexample**: `Papers.arxiv_2508_08658.erratum_scc_ios_arc` (`ErrataAggregation.lean`), establishing (1) non-doubly-stochastic $E$ (column-0 sum $5/6 \ne 1$) from asymmetric circulant $\widetilde{E}$ on $K_4$ ($H = \{0, 1, 2\}$, $b_k = 1$, $W_k = 1/4 < 1/3$), (2) failure of the literal `SCC(ARC)` contraction bound $\max_{k \in H} \rho_{\text{claim}}(k) = 52681/19125 \approx 2.7546$ across every benign $k \in H = \{0, 1, 2, 3\}$ on symmetric $K_5$ ($2420.64 > 2.7546 \cdot 176.76$ with $1 - b_k \max_{S_k} \tilde{e}_{kj} = 51/100 > 0$), and (3) negative denominator $1 - 2 \max_{S_0} \tilde{e}_{0j} = -1/50000$ under $W_0 = 49999/200000 < 1/3$ on $K_5$.
- **Amended theorems**: `lemma_sccArc_case1` and `lemma_iosArc_case1` (`AggregationScc.lean`, `AggregationIos.lean`) prove the repaired $S_i^c \setminus \{i\}$ Case 1 statements; `lemma_sccArc_repaired` and `lemma_iosArc_propertyOne` prove unconditional `PropertyOne` for `SCC(ARC)` and `IOS(ARC)` across all $\lambda$ with contraction constants `sccArcContractionConst` and `iosArcContractionConst`.

### 5. Unaveraged Dual Sum in Lemma 16

- **Source location**: Appendix B, Lemma 16 (`main.tex:2327-2335`).
- **Note**: The statement of Lemma 16 defines $\widetilde{\Delta}^t := \sum_{i \in \mathcal{M}} \|\lambda_i^{t+1} - \lambda\|^2 - (1 - \beta\theta) \sum_{i \in \mathcal{M}} \|\lambda_i^t - \lambda\|^2$, whereas the proof (`main.tex:2380-2385`) defines and bounds $\widetilde{\Delta}^t := M \|\bar{\lambda}^{t+1} - \lambda\|^2 - M \|\bar{\lambda}^t - \lambda\|^2$ (which is also what telescopes in the proof of Theorem 1). With the unaveraged definition, the inequality can fail.
- **Lean counterexample**: `Papers.arxiv_2508_08658.erratum_lemma9_unaveraged_sum` (`Errata.lean`), on $K_2$ at $t = 3$.
- **Formalized statement**: `Papers.arxiv_2508_08658.lemma_sixteen` (`AttackFree.lean`), stating the averaged drift inequality from the proof.

### 6. Step-Size and Nonemptiness Hypotheses Made Explicit in Formalization

- **Step-size condition $\beta \theta \le 1$ (and $\beta \theta < 1$)**: In `ByzantineLemmas.lean` (`lemma_one`, `lemma_one_dual`, `lemma_two`, `lemma_two_half`, `lemma_three`, `lemma_four`) and `AttackFree.lean` (`lemma_fourteen`, `alg1Dual_norm_le`, `lemma_fifteen`, `lemma_fifteen_at`, `lemma_sixteen`), the formalization makes explicit the step-size condition `β * θ ≤ 1` (with `0 ≤ β * θ ≤ 1` in `lemma_two` and strict `β * θ < 1` in `lemma_four`), alongside `D 0 = 0`, `H.Nonempty`, `β > 0`, and `θ > 0`. This condition is required so that $1 - \beta\theta \ge 0$ (and $(1 - \beta\theta)^2 \le 1$) holds at every time step $t$ (without $\beta\theta \le 1$, `break_lemma_one_dual_drop_step` shows the dual norm bound fails). In `theorem_one` and `theorem_two`, the asymptotic choices $\beta = T^{-1/2}$ and $\theta = T^{-c}$ (or fixed $\theta > 0$ for large $T$) satisfy $\beta\theta \le 1$ automatically.
- **Byzantine neighbor nonemptiness `(N_i \ H).Nonempty`**: In `AggregationScc.lean` (`lemma_scc_contraction`, `lemma_sccArc_case1`, `lemma_sccArc_repaired`), the formalization explicitly requires `((G.neighborFinset i.1).filter (· ∉ H)).Nonempty` so that the denominator $\sum_{j \in \mathcal{N}_i \setminus \mathcal{H}} \tilde{e}_{ij}$ in `sccIdealThreshold` is strictly positive.
- **Trimmed-mean half-degree bound `2 * b i ≤ |N_i|`**: In `AggregationProperty1.lean` (`lemma_ctm_propertyOne`) and `Aggregation.lean` (`lemma_eleven`), the formalization explicitly assumes `2 * b i ≤ (G.neighborFinset i.1).card` from Section 4 (shown necessary by `break_ctm_propertyOne_drop_half`).

## Source & Attribution

- **Title**: *Byzantine-Resilient Decentralized Online Resource Allocation*
- **Author(s)**: Runhua Wang, Qing Ling, Hoi-To Wai, Zhi Tian
- **Copyright**: Copyright © 2026 Runhua Wang, Qing Ling, Hoi-To Wai, Zhi Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.08658 (`arXiv:2508.08658`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Source version**: Formalized from `main.tex` (`arXiv:2508.08658`, `2026-05-25`; no `vN` version suffix is recorded in `SOURCE_LICENSE.txt`). Only compiled material up to `\end{document}` is included; commented-out `\begin{comment}` draft passages are excluded.
- **Scope**: Formalizes all mathematical assumptions, algorithms, properties, supporting lemmas, main asymptotic theorems (`theorem_one` and `theorem_two`), mathematical remarks (`remark_one_sublinear_exponents`, `remark_two_linear`, `remark_two_sublinear`), robust aggregation rules (`ARC`, `TM`, `CTM`, `IOS`, `IOS(ARC)`, `SCC`, `SCC(ARC)`), and counterexamples in Sections 2–5 and Appendices A–B. Non-theorem prose items — the illustrative economic-dispatch problem formulation (`Example`, Section 2), narrative remarks (the regularization remark in Section 3, unlabeled Remark after Property 1, and the `ARC` remark in Section 4), Section 6 (numerical economic-dispatch experiments and simulation plots, whose figure files are absent from the arXiv TeX source), and Section 7 (concluding narrative) — are omitted.
- **Statement discrepancies**: Five mathematical discrepancies in intermediate inequalities and aggregation lemmas of `main.tex` are disproved on valid problem instances in `Errata.lean` and `ErrataAggregation.lean` and documented in `## Formalization Notes`, alongside both the repaired convergence-analysis theorems used in `theorem_one` and `theorem_two` (`lemma_sixteen`, `lemma_four`, `alg2_violation_bound`) and the standalone repaired aggregation theorems (`lemma_agg_arc_repaired`, `lemma_sccArc_repaired`, `lemma_iosArc_propertyOne`, instantiated for `PropertyOne`/`PropertyTwo` in `NonVacuity.ctm_iosArc_propertyOneTwo_nonvacuous` and `NonVacuity.sccArc_propertyOneTwo_nonvacuous`, together with repaired `S_i^c \ {i}` Case 1 forms).
- **Namespace isolation**: Every declaration resides strictly inside `namespace Papers.arxiv_2508_08658`.

## Canonical Carriers

- Primal and dual iterates: `EuclideanSpace ℝ (Fin d)`
- Communication graphs and benign subgraphs: `SimpleGraph V` and `G.induce (H : Set V)`
- Weight matrices: `Matrix.doublyStochastic ℝ V`, `Matrix.rowStochastic ℝ ↥H`
- Matrix norms: `Matrix.Norms.L2Operator`, `Matrix.Norms.Frobenius`
- Projected primal update: `Optimization.metricProj`

## Module & Section Inventory

| Source section / appendix | Lean module | Main declarations |
|:--- |:--- |:--- |
| Root entrypoint | `Papers/arxiv-2508.08658.lean` | Public re-export of all paper submodules |
| Sections 2–5 (Algorithms 1–2, Properties 1–2, Assumptions 1–2) | `Papers/arxiv_2508_08658/Problem.lean` | `l2OpNorm`, `frobNorm`, `skewness`, `Gtilde`, `Gbenign`, `primalStep`, `alg1PrimalDual`, `alg2PrimalDual`, `PropertyOne`, `PropertyTwo`, `AssumptionOne`, `AssumptionTwo`, `IsInstOptimal`, `dynamicRegret`, `constraintViolation` |
| Section 4, Appendices A-B & A-D (Lemmas 11–13) | `Papers/arxiv_2508_08658/Aggregation.lean` | `clipVec`, `benignAdjMatrix`, `arcThreshold`, `arcClip`, `tmAggregate`, `ctmAggregate`, `iosAggregate`, `iosArcAggregate`, `sccAggregate`, `sccArcAggregate`, `ctm_not_propertyTwo`, `ios_not_propertyTwo`, `scc_not_propertyTwo`, `lemma_eleven`, `lemma_twelve`, `lemma_thirteen` |
| Appendix A-C (Lemma 5, `CTM`) | `Papers/arxiv_2508_08658/AggregationProperty1.lean` | `ctmUniformMatrix`, `ctmContractionConst`, `lemma_ctm_propertyOne` |
| Appendix A-C (Lemmas 8–10, `ARC` bridges) | `Papers/arxiv_2508_08658/AggregationArcBridge.lean` | `arcClippedSet`, `arcClipVec`, `lemma_variance_reduction_case1`, `lemma_bias_clipping_raw`, `lemma_bias_clipping_case1`, `lemma_agg_arc_case1`, `lemma_agg_arc_repaired` |
| Appendix A-C (Lemma 6, `SCC(ARC)`) | `Papers/arxiv_2508_08658/AggregationScc.lean` | `benignMinWeight`, `benignNbrMaxWeight`, `lemma_scc_contraction`, `lemma_sccArc_case1`, `sccArcContractionConst`, `lemma_sccArc_repaired` |
| Appendix A-C (Lemma 7, `IOS(ARC)`) | `Papers/arxiv_2508_08658/AggregationIos.lean` | `iosMaxByzWeight`, `lemma_ios_contraction`, `iosContractionConst`, `lemma_ios_propertyOne`, `lemma_iosArc_case1`, `iosArcContractionConst`, `lemma_iosArc_propertyOne` |
| Section 5.1 & Appendix B (Theorem 1, Remark 1, Lemmas 14–16) | `Papers/arxiv_2508_08658/AttackFree.lean` | `lemma_fourteen`, `alg1Dual_norm_le`, `lemma_fifteen_at`, `lemma_fifteen`, `lemma_sixteen`, `alg1_saddle_bound`, `alg1_regret_bound`, `alg1_violation_bound`, `theorem_one`, `remark_one_sublinear_exponents` |
| Appendix A-A (Lemmas 1–4) | `Papers/arxiv_2508_08658/ByzantineLemmas.lean` | `lemma_one`, `lemma_one_dual`, `lemma_two`, `lemma_two_half`, `lemma_three`, `lemma_four` |
| Section 5.2 & Appendix A-A (Theorem 2, Remark 2) | `Papers/arxiv_2508_08658/ByzantineResilient.lean` | `alg2Eps`, `alg2_saddle_bound`, `alg2_regret_bound`, `alg2_violation_bound`, `theorem_two`, `remark_two_linear`, `remark_two_sublinear` |
| Joint intended-domain non-vacuity | `Papers/arxiv-2508.08658/NonVacuity.lean` | `theorem_one_nonvacuous`, `theorem_two_nonvacuous`, `ctm_iosArc_propertyOneTwo_nonvacuous`, `sccArc_propertyOneTwo_nonvacuous` |
| Convergence-analysis counterexamples | `Papers/arxiv-2508.08658/Errata.lean` | `erratum_violation_factor_t2`, `erratum_lemma5_squared_rho_chi`, `erratum_lemma9_unaveraged_sum` |
| Aggregation-rule counterexamples | `Papers/arxiv-2508.08658/ErrataAggregation.lean` | `erratum_arc_literal_sc_false`, `erratum_arc_case2_false`, `erratum_scc_ios_arc` |
