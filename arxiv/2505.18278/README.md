# Formalization of `arXiv:2505.18278`

Lean 4 (`v4.36.0`) formalization of all mathematical problem formulations, complexity bounds, and
evaluation metrics from Rabab Alkhalifa, Fatima Alkhomayes, Boushra Almazroua, Dana Alhaidan,
Maryam Alothman, and Jumana Almuhaidib, *A Comparative Review of Parallel Exact, Heuristic,
Metaheuristic, and Hybrid Optimization Techniques for the Traveling Salesman Problem*
(`arXiv:2505.18278`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `CslibFrontier` carriers.

The source manuscript is a comparative literature review without formal theorem environments. This
package formalizes every compiled mathematical formulation, complexity bound, and evaluation metric
in `main.tex` (Section 1 and compiled Equations (1)–(14) in
Section 4), recalling upstream `CslibFrontier` NP-completeness and Word-RAM Held–Karp theorems,
proving Miller–Tucker–Zemlin (MTZ) ILP soundness and completeness, and proving the exact
characterizations, invariances, bounds, and cross-metric couplings of every evaluation metric.

## Source & Attribution

- **Title**: *A Comparative Review of Parallel Exact, Heuristic, Metaheuristic, and Hybrid Optimization Techniques for the Traveling Salesman Problem*
- **Author(s)**: Rabab Alkhalifa, Fatima Alkhomayes, Boushra Almazroua, Dana Alhaidan, Maryam Alothman, Jumana Almuhaidib
- **Copyright**: Copyright © 2025 Rabab Alkhalifa, Fatima Alkhomayes, Boushra Almazroua, Dana Alhaidan, Maryam Alothman, Jumana Almuhaidib (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.18278 (`arXiv:2505.18278`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source-to-Lean Coverage Map

All declarations live in `namespace Papers.arxiv_2505_18278`. Compiled equation numbers follow
document order in `main.tex` (note that raw LaTeX labels
`\label{eq12}`, `\label{eq11}` compile as
Equations (10)–(14) respectively).

| Compiled Source Item | Module | Lean Declaration(s) | Upstream Carriers / Notes |
| :--- | :--- | :--- | :--- |
| §1 TSP permutation objective (`main.tex:91-99`) | `TSPComplexity` | `tourCost`, `optimalTourCost`, `isLeast_optimalTourCost`, `tourCost_comp_add`, `tourCost_reverse_of_symm`, `card_tsp_tours`, `card_rooted_tsp_tours` | `Equiv.Perm (Fin n)`, cyclic wraparound `i + 1 : Fin n` |
| §1 TSP NP-hardness (`main.tex:72,91`) | `TSPComplexity` | `TSP`, `SymTSP`, `tsp_mem_NP`, `tsp_npHard`, `tsp_npComplete`, `symTsp_npHard`, `symTsp_npComplete` | Direct 1:1 recall of `CslibFrontier.Computability.Complexity.Problems.TSP` and `.Symmetric` |
| §4.1.1 Eq. (1) Held–Karp time (`\label{eq1}`, `main.tex:369-372`) | `TSPComplexity` | `heldKarp`, `isLeast_heldKarp_tourCostNat`, `optimalTourCost_nat_eq_heldKarp`, `heldKarp_wordRAM_time_isBigO`, `heldKarp_time_bound_isBigO` | Bridges `tourCostNat` to `Cslib.Algorithms.Lean.TSP.heldKarp` and recalls `Cslib.Algorithms.WordRAM.HeldKarp.uniformComputableInO_heldKarp` |
| §4.1.1 Eq. (2) Speedup (`\label{eq2}`, `main.tex:395-400`) | `ParallelMetrics` | `speedup`, `speedup_one`, `speedup_pos`, `speedup_eq_linear_iff`, `speedup_le_linear_iff`, `speedup_anti_right` | Characterizes ideal linear speedup $S = p$ |
| §4.1.2 Eq. (3) Strong scaling efficiency (`\label{eq3}`, `main.tex:415-419`) | `ParallelMetrics` | `strongScalingEfficiency`, `parallelEfficiency_eq_strongScaling` | Proves $E_s = PE = S / P$ |
| §4.1.2 Eq. (4) Weak scaling efficiency (`\label{eq4}`, `main.tex:422-426`) | `ParallelMetrics` | `weakScalingEfficiency`, `weakScalingEfficiency_mul_eq_one_iff`, `strong_mul_weakScalingEfficiency_of_linear_work` | Matches the source ratio $T(n, P) / T(n/P, 1)$ and proves $E_s \cdot E_w = 1$ under linear work |
| §4.1.3 Eq. (5) Optimality gap (`\label{eq5}`, `main.tex:449-455`) | `ParallelMetrics` | `optimalityGap`, `optimalityGap_nonneg`, `optimalityGap_eq_zero_iff`, `optimalityGap_tourCost_nonneg`, `optimalityGap_heldKarp_eq_zero` | Links zero optimality gap directly to exact `optimalTourCost` and `heldKarp` |
| §4.1.4 Eq. (6) Held–Karp memory (`\label{eq6}`, `main.tex:469-472`) | `TSPComplexity` | `heldKarpSpace`, `heldKarpSpace_eq_wordRAM_spaceBound`, `heldKarpSpace_isBigO_sharp`, `heldKarpSpace_isBigO` | Proves both sharper $\mathcal{O}(n \cdot 2^n)$ and Eq. (6) $\mathcal{O}(n^2 \cdot 2^n)$ bounds for `Cslib.Algorithms.WordRAM.HeldKarp.Instance.spaceBound` |
| §4.1.4 Eq. (7) ILP memory (`\label{eq7}`, `main.tex:476-479`) | `TSPComplexity` | `MTZSolution`, `mtzCost`, `mtzOfPerm`, `exists_perm_of_mtz`, `isLeast_mtzCost_optimalTourCost`, `mtzVarCount_isBigO`, `mtzConstraintCount_isBigO` | Full MTZ ILP subtour-elimination soundness/completeness and $\mathcal{O}(n^2)$ variable/constraint counts |
| §4.1.5 Eq. (8) Parallel efficiency (`\label{eq8}`, `main.tex:505-511`) | `ParallelMetrics` | `parallelEfficiency`, `parallelEfficiency_eq_one_iff_time`, `time_double_processors_of_perfect_scaling`, `amdahl_speedup_le`, `amdahl_parallelEfficiency_lt_one` | Perfect-scaling halving under processor doubling and strict $PE < 1$ under Amdahl/synchronization overhead |
| §4.3.1 Eq. (9) Heuristic Robustness Index (`\label{eq9}`, `main.tex:546-551`) | `HeuristicHybridMetrics` | `meanQuality`, `heuristicRobustnessIndex`, `heuristicRobustnessIndex_nonneg`, `heuristicRobustnessIndex_scale`, `heuristicRobustnessIndex_eq_secondMoment_sub_one`, `heuristicRobustnessIndex_eq_zero_iff` | Scale invariance, variance/second-moment identity, and zero-iff-constant characterization |
| §4.3.2 Eq. (10) Convergence rate (`\label{eq12}`, `main.tex:558-563`) | `HeuristicHybridMetrics` | `HasConvergenceRate`, `hasConvergenceRate_refl`, `hasConvergenceRate_trans`, `hasConvergenceRate_add`, `hasConvergenceRate_const_mul` | `Asymptotics.IsBigO` formulation along `Filter.atTop` |
| §4.3.3 Eq. (11) Shannon–Wiener entropy (`\label{eq13}`, `main.tex:574-579`) | `HeuristicHybridMetrics` | `IsProbDist`, `shannonWienerEntropy`, `shannonWienerEntropy_pmf_eq`, `shannonWienerEntropy_nonneg`, `shannonWienerEntropy_le_log_card`, `shannonWienerEntropy_eq_log_iff_uniform`, `shannonWienerEntropy_eq_zero_iff_pointMass` | Bridged to `Cslib.Probability.PMF.entropy`; proves Gibbs bound $0 \le E(p) \le \log R$, strict uniqueness of uniform maximizer, and point-mass stagnation characterization |
| §4.3.3 Eq. (12) Spread factor (`\label{eq14}`, `main.tex:585-590`) | `HeuristicHybridMetrics` | `coordCentroid`, `spreadFactor`, `spreadFactor_eq_meanAbsDev`, `spreadFactor_eq_zero_iff`, `spreadFactor_translate`, `spreadFactor_scale`, `spreadFactor_le_stdDev` | Mean-absolute-deviation identity, translation/scaling laws, and Cauchy–Schwarz bound by empirical std-dev |
| §4.4.1 Eq. (13) Hybrid Integration Ratio (`\label{eq10}`, `main.tex:606-611`) | `HeuristicHybridMetrics` | `hybridIntegrationRatio`, `bestStandaloneQuality`, `hybridIntegrationRatioOfComponents`, `hybridIntegrationRatioOfComponents_pos_iff` | Positive HIR iff hybrid beats every standalone component |
| §4.4.2 Eq. (14) Algorithmic Synergy Index (`\label{eq11}`, `main.tex:620-630`) | `HeuristicHybridMetrics` | `algorithmicSynergyIndex`, `algorithmicSynergyIndex_gt_one_iff`, `algorithmicSynergyIndex_lt_one_iff`, `asi_le_one_add_hir_div_hundred`, `hir_pos_of_asi_gt_one`, `asi_lt_one_at_best_standalone` | Synergy/redundancy thresholds and coupling $\mathrm{ASI} \le 1 + \mathrm{HIR}/100$ (`ASI > 1 → HIR > 0`) |
| Non-degenerate witnesses | `Witnesses` | `witness_sampleDist4_heldKarp`, `witness_tsp_mtz_optimalityGap`, `witness_parallel_scaling`, `witness_hri`, `witness_shannonWienerEntropy`, `witness_spreadFactor`, `witness_hybrid_hir_asi` | Concrete multi-city / multi-processor / multi-component witnesses |

## Module Structure

- `Papers/arxiv_2505_18278.lean` — Top-level umbrella importing all four submodules.
- `Papers/arxiv_2505_18278/TSPComplexity.lean` — TSP permutation formulation, upstream `CslibFrontier` NP-completeness & Held–Karp bounds, and MTZ ILP equivalence.
- `Papers/arxiv_2505_18278/ParallelMetrics.lean` — Speedup, strong/weak scaling, optimality gap, and parallel efficiency.
- `Papers/arxiv_2505_18278/HeuristicHybridMetrics.lean` — HRI, convergence rate, Shannon–Wiener entropy, spread factor, HIR, and ASI.
- `Papers/arxiv_2505_18278/Witnesses.lean` — Concrete unconditional ground witnesses.

## Verification

```bash
lake build
lake exe module-system 'Papers.arxiv_2505_18278'
lake exe axioms --module 'Papers.arxiv_2505_18278'
lake exe runLinter --no-build
```
