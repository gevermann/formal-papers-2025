# Variable Min-Cut Max-Flow Bounds and Algorithms in Finite Regime (`arXiv:2507.14852v1`)

Lean 4 formalization of the mathematical definitions, bounds, counterexamples, and algorithms in *Variable Min-Cut Max-Flow Bounds and Algorithms in Finite Regime* by Rivka Gitik and Alejandro Cohen (`arXiv:2507.14852v1`). All declarations live in `namespace Papers.arxiv_2507_14852` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Rivka Gitik and Alejandro Cohen, *Variable Min-Cut Max-Flow Bounds and Algorithms in Finite Regime* (`arXiv:2507.14852v1`, `main.tex`), together with the compiling counterexamples and amended formulations proved in Lean 4 under standard Lean axioms.

### 1. RTT Normalization in Cut Rate Bounds (Section IV, Theorem 1, L193–196 vs. L205)

- **Source location**: `main.tex`, Section IV, Theorem 1, Eq. (3)–(4) (L193–196) and the convention note at L205.
- **Note**: Eq. (3)–(4) defines $w^{\max}(C)$ and $w^{\min}(C)$ using RTT-normalized mean link rates $r_i(t^-)/\alpha_i$ while bounding them against $\sum_{e_i \in C} r_i^{\max}$ and $\sum_{e_i \in C} r_i^{\min}$, deferring the convention that $r_i^{\max}$ and $r_i^{\min}$ denote RTT-normalized values to L205. When evaluated with the unnormalized single-link bounds of Proposition 1 (Eq. (1)–(2)), $w^{\max}(C) \le \sum_{e_i \in C} r_i^{\max}$ fails whenever $\alpha_i < 1$.
- **Counterexample & formalization**:
  - `Papers.arxiv_2507_14852.not_cutMaxRate_le_sum_rawMaxRate` (`ThroughputBounds.lean`) constructs a two-edge path on `Fin 3` with $\mathrm{RTT}_1 = 1$, $\mathrm{RTT}_2 = 2$ ($\alpha_1 = 1/2$), and $p = 1/2$, where $w^{\max}(C) > \sum_{e \in C} r_e^{\max,\mathrm{raw}}$.
  - `cutMaxRate_le_sum_normMaxRate` and `sum_normMinRate_le_cutMinRate` (`ThroughputBounds.lean`) prove the inequalities for RTT-normalized single-link bounds `normMaxRate` and `normMinRate`.

### 2. General-Graph Characterization of Minimum-Cut Stability (Section V-B, Theorem 4 Proof & Theorem 5, L303–307, L312–318)

- **Source location**: `main.tex`, Section V-B, proof of Theorem 4 (L303–307) and Theorem 5 (L312–318).
- **Note**: The proof at L303–307 and the verification algorithm at L312–318 treat stability of a minimum cut $MC$ on a general network $G = (V, E)$ as equivalent to the pairwise condition $r_i^{\max} \le r_j^{\min}$ for every $e_i \in MC$ and every edge $e_j \in E$ lying on a common $s$–$d$ path with $e_i$. While this equivalence holds on networks partitioned into edge-disjoint $s$–$d$ paths, on general graphs with cross-edges neither direction holds:
  1. A cut $MC$ can remain the unique minimum cut across all valid rate realizations even when some edge $e_j$ sharing an $s$–$d$ path with $e_i \in MC$ satisfies $r_i^{\max} > r_j^{\min}$ (because every cut crossing $e_j$ also crosses other high-capacity edges).
  2. Conversely, every $s$–$d$ path through edges of a cut $C_0$ can satisfy $r_i^{\max} \le r_j^{\min}$ without $C_0$ being a minimum cut (because $C_0$ may traverse multiple edges of the same $s$–$d$ path).
- **Counterexamples & formalization**:
  - `Papers.arxiv_2507_14852.stability_not_implies_path_bottleneck` (`MinCutStability.lean`) constructs a 4-vertex network (`Fin 4`, $s = 0$, $d = 3$) with cross-edge $s(1,2)$ of capacity $[0, 10]$ and cut $\{s(0,1), s(0,2)\}$ of capacity $[11, 13]$, proving $\{s(0,1), s(0,2)\}$ is the unique minimum cut for every realization despite $r^{\max}_{s(0,1)} = 2 > 0 = r^{\min}_{s(1,2)}$ on the simple path $0 - 1 - 2 - 3$.
  - `Papers.arxiv_2507_14852.path_bottleneck_not_implies_stability` (`MinCutStability.lean`) constructs a 4-vertex network (`Fin 4`, $s = 0$, $d = 3$) where $C_0 = \{s(0,2), s(1,2), s(1,3)\}$ satisfies $r^{\max}_{s(1,2)} = 6 \le 10 = r^{\min}_e$ on every simple $s$–$d$ path through $s(1,2)$, yet $\mathrm{cap}(C_0) \ge 25 > 22 \ge \mathrm{cap}(\{s(0,1), s(0,2)\})$, so $C_0$ is never a minimum cut.
  - `adversarial_minCut_characterization` (`MinCutStability.lean`) proves the exact necessary and sufficient condition for general graphs: $C_0 = \mathrm{cutEdges}(G, S_0)$ is a minimum cut for every realization $r \in [\mathrm{lo}, \mathrm{hi}]$ if and only if $S_0$ is a minimum cut under the adversarial assignment placing $\mathrm{hi}(e)$ on $e \in C_0$ and $\mathrm{lo}(e)$ on $e \notin C_0$. `disjointPaths_bottleNeck_stable` and `verifyStabilityCheck_implies_stable_of_disjointPaths` prove the pairwise bottleneck condition on edge-disjoint path networks.

### 3. Stable Cut Bounds vs. Cutwise Infimum and Multi-Edge Realization Interval (Section V-B, Theorem 4, Eq. (8)–(9), L294–307)

- **Source location**: `main.tex`, Section V-B, Theorem 4, Eq. (8)–(9) (L294–307).
- **Note**:
  1. Because $w^{\max}(C)$ and $w^{\min}(C)$ include the cut-level standard-deviation term $\pm \sqrt{\sum_{e \in C} \mathrm{var}_e} / \sum_{e \in C} \mathrm{RTT}_e$ (which shrinks as $\sum_{e \in C} \mathrm{RTT}_e$ grows), a non-minimum cut $C$ with larger total RTT can satisfy $w^{\max}(C) < w^{\max}(MC) = \eta^{\max}_{\mathrm{stable}}$ even when $MC$ is strictly stable.
  2. For an individual realization $r$ with $r_e \in [r_e^{\min}, r_e^{\max}]$, the realized minimum-cut value $\sum_{e \in MC} r_e$ ranges over $[\sum_{e \in MC} r_e^{\min}, \sum_{e \in MC} r_e^{\max}]$. When $|MC| \ge 2$ and $\mathrm{var}_e > 0$, this interval is strictly wider than $[\eta^{\min}_{\mathrm{stable}}, \eta^{\max}_{\mathrm{stable}}]$ by Theorem 1.
- **Counterexamples & formalization**:
  - `Papers.arxiv_2507_14852.stable_etaMax_lt_etaMaxStable_counterexample` (`MinCutStability.lean`) constructs a strictly stable 1-edge minimum cut whose $\eta^{\max}_{\mathrm{stable}}$ strictly exceeds the cutwise minimum $\eta^{\max}$ attained at a multi-edge cut with larger total RTT.
  - `Papers.arxiv_2507_14852.stable_realized_cut_outside_etaStable_counterexample` (`MinCutStability.lean`) exhibits a valid realization on a 2-edge stable cut whose realized capacity exceeds $\eta^{\max}_{\mathrm{stable}}$, while `etaMinStable_le_realized_cut_le_etaMaxStable_of_card_eq_one` and `sum_normMinRate_le_realized_minCut_le_sum_normMaxRate` prove the sharp single-edge and multi-edge bounds.

### 4. Single-Path Sorting Key, Worst-Case Perturbation Sign, and General-Graph Cut Persistence (Section VI, L329, Theorem 7 Proof L378, Theorem 8 L390–396)

- **Source location**: `main.tex`, Section VI-A (L329) and Section VI-B (Theorem 7 proof, L378; Theorem 8, L390–396).
- **Note**:
  1. At L329, the single-path algorithm orders $\{e_2, \dots, e_m\}$ by ascending initial $r_i^{\min}$ rather than $r_i^{\mathrm{mean}}$. When $e_1$ has much smaller variance than another edge $e_2$, $r_1^{\min} \le r_2^{\min}$ can hold while $r_2^{\mathrm{mean}} < r_1^{\mathrm{mean}}$, producing $\sigma_2 < 0$ in the formula at L334.
  2. At L378, the proof of Theorem 7 writes $r_j^{\mathrm{mean}} + \epsilon = r_i^{\mathrm{mean}}$ instead of $r_j^{\mathrm{mean}} = r_i^{\mathrm{mean}} + \epsilon$ ($\epsilon > 0$) for non-bottleneck path edges $e_j$ competing with $e_i \in MC(t^-)$.
  3. At L390–396 (Theorem 8), the condition $e_{pi}^{\mathrm{mean}} \ge e_j^{\mathrm{mean}}$ along paths through $e_j \in MC(t^-)$ guarantees invariance of $MC(t^-)$ on edge-disjoint path networks, whereas on general graphs an unrelated bypass cut can drop below $MC(t^-)$ while $e_{pi}^{\mathrm{mean}} \ge e_j^{\mathrm{mean}}$ continues to hold on all paths through $e_j$.
- **Counterexamples & formalization**:
  - `Papers.arxiv_2507_14852.minRate_sort_order_counterexample` and `generalGraph_mean_minCut_not_invariant_counterexample` (`StabilityAlgorithm.lean`) formalize both counterexamples, while `forcedEdgeSigma_nonneg`, `tendsto_worstCase_adjustedCutMaxRate`, and `disjointPaths_mean_minCut_invariant` prove the corrected theorems.

## Source & Attribution

- **Title**: *Variable Min-Cut Max-Flow Bounds and Algorithms in Finite Regime*
- **Author(s)**: Rivka Gitik, Alejandro Cohen
- **Copyright**: Copyright © 2025 Rivka Gitik, Alejandro Cohen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14852 (`arXiv:2507.14852v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Compiled source coverage**: Covers all mathematical definitions, propositions, lemmas, theorems, corollaries, and numerical comparisons in Sections III–VII and Appendix A of `main.tex` (`arXiv:2507.14852v1`). Non-theorem overview prose (Sections I–II and VIII) and visual plot rendering (Fig. 3, whose underlying Appendix A calculations are formalized in `appendix_three_vs_fortyEight_links`) are outside the formal theorem scope.
- **Statement clarifications and counterexamples**: Where general-graph statements in Sections IV–VI require edge-disjoint path structure or corrected ordering/sign conventions, both the exact general-graph characterizations/amended theorems and explicit Lean counterexamples to the unguarded formulations are proved and cataloged in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2507_14852.lean`](Papers/arxiv_2507_14852/): Umbrella module importing and re-exporting all four components.
- [`Papers/arxiv_2507_14852/NetworkModel.lean`](Papers/arxiv_2507_14852/NetworkModel.lean): System model (Section III), Bernoulli/Binomial link mean and variance (`bernoulli_link_mean_and_variance`), RTT normalization (`rttFactor`, `normMeanRate`, `normMaxRate`, `normMinRate`), $s$–$d$ cuts (`IsAdmissibleCut`, `cutEdges`), exact cut count `2 ^ (|V| - 2)` (`card_admissibleCuts`), rate realizations (`IsValidRealization`), minimum cuts (`IsMinCut`), throughput, and in-order delivery delay.
- [`Papers/arxiv_2507_14852/ThroughputBounds.lean`](Papers/arxiv_2507_14852/ThroughputBounds.lean): Cut rate bounds (`cutMaxRate_le_sum_normMaxRate`, `sum_normMinRate_le_cutMinRate`), variance additivity (`indep_cut_rate_variance`), 3-link comparison (`three_link_example_variability`), uncertainty width strict monotonicity (`cutUncertaintyWidth_strictAnti_of_const_prob`, `maxLink_optimal_strategy`), $O(1/\sqrt{\sum \mathrm{RTT}})$ convergence (`cutMaxRate_sub_cutMeanRate_isBigO`), general network bounds (`etaMax`, `etaMin`, `etaMean`) with undirected max-flow/min-cut duality (`flow_val_le_etaMean`, `exists_flow_val_eq_etaMean`), and Appendix A 3-link vs. 48-link comparison (`appendix_three_vs_fortyEight_links`).
- [`Papers/arxiv_2507_14852/MinCutStability.lean`](Papers/arxiv_2507_14852/MinCutStability.lean): Cut equivalence (`AreCutEdgesEquivalent`), exponential ($2^n$) distinct minimum cuts on $n$-path diamond networks (`exponential_distinct_minCuts`), minimum-cut stability (`IsMinCutStable`, `IsStrictlyMinCutStable`), stable throughput bounds (`etaMaxStable`, `etaMinStable`), general-graph adversarial minimum-cut characterization (`adversarial_minCut_characterization`), edge-disjoint path stability (`disjointPaths_bottleNeck_stable`, `verifyStabilityCheck`), and Wheatstone-type counterexamples (`stability_not_implies_path_bottleneck`, `path_bottleneck_not_implies_stability`).
- [`Papers/arxiv_2507_14852/StabilityAlgorithm.lean`](Papers/arxiv_2507_14852/StabilityAlgorithm.lean): Stability-forcing parameter updates (`midpointSigma`, `forcedEdgeSigma`, `virtualTieMaxRate`, `sharedEdgeSigma`), $O(|E|^2 + |V|)$ runtime analysis (`stabilityAlgorithmSteps_le`), worst-case convergence (`tendsto_worstCase_adjustedCutMaxRate`), minimum-cut persistence (`disjointPaths_mean_minCut_invariant`), and AR-RLNC group decoding (`arRlnc_group_decodable`) and group-size monotonicity (`arRlncGroupCount_mono`).
- `## Formalization Notes`: Formalized statement discrepancies and Lean counterexamples against `arXiv:2507.14852v1`.
