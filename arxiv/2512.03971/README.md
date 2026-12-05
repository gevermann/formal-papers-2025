# Approximate Optimal Active Learning of Decision Trees (`arXiv:2512.03971`)

## Source & Attribution

- **Title**: *Approximate Optimal Active Learning of Decision Trees*
- **Author(s)**: Zunchen Huang, Chenglu Jin
- **Copyright**: Copyright © 2025 Zunchen Huang, Chenglu Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.03971 (`arXiv:2512.03971`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, CNF encodings, theoretical analysis, active-learning algorithm (`SAMCAL`), and worked motivation example from *Approximate Optimal Active Learning of Decision Trees* (`arXiv:2512.03971`) in Lean 4 (`v4.36.0`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2512_03971` and build directly on canonical upstream carriers from Mathlib, `Cslib`, and `CslibFrontier` (`Cslib.DecisionTree`, `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.Clause.oneEncoding`, `Cslib.Logic.PL.CNF.modelCountOn`, `Cslib.MachineLearning.PACLearning.VersionSpace`, and `Cslib.MachineLearning.OnlineLearning.MistakeBound.versionSpace`).

Empirical runtime benchmarks and plots from Section 6 (`ApproxMC`/`MiniSat` execution times and query-savings tables on randomly sampled trees) are outside formal proof scope; all nine Table 2 hypothesis-space sizes and the Section 6 observation on non-attainability of exact 50% halving are formally proved.

## Structure

- [Papers/arxiv_2512_03971.lean](Papers/arxiv_2512_03971/): top-level module re-exporting all submodules.
- [Papers/arxiv_2512_03971/HypothesisSpace.lean](Papers/arxiv_2512_03971/HypothesisSpace.lean): full binary decision trees (`FullDecisionTree`) over `Cslib.DecisionTree`, 1-based heap node indexing (`InternalNode`, `Leaf`, `TreeNode`), node/leaf count identities, Lemma 1, and exact path reachability (`reaches`, `evalLeaf`).
- [Papers/arxiv_2512_03971/CNFEncoding.lean](Papers/arxiv_2512_03971/CNFEncoding.lean): propositional CNF encoding (`phiSel`, `phiLeaf`, `phiRoot`, `phiProp`, `phiOracle`, `phiAll`, and biconditional `phiAllExact`), projected and unprojected model counting via `CNF.modelCountOn`, the Section 4.3 unprojected counterexample, and the two-copy SAT functional equivalence check (`phiEquivCheck`).
- [Papers/arxiv_2512_03971/ActiveLearning.lean](Papers/arxiv_2512_03971/ActiveLearning.lean): list-indexed version spaces bridged to `Cslib` (`PACLearning.VersionSpace`, `MistakeBound.versionSpace`), exact and `(1 + ε)`-approximate halving analysis, geometric decay and logarithmic query bounds, and the `SAMCAL` active learner (`samcal`) with termination, non-redundancy, and soundness theorems.
- [Papers/arxiv_2512_03971/MotivationExample.lean](Papers/arxiv_2512_03971/MotivationExample.lean): Section 5 motivation example (`hiddenTree`, Table 1 exact version-space counts `432, 216, 108, 72, 35, 17, 9, 1`, exact halving optimality of all 7 queries, unique identification without `(1, 1, 0)`, and non-attainability of exact 50% halving at Step 3), Table 2 hypothesis-space counts (Section 6), and intended-domain joint non-vacuity witnesses.

## Main Results

| Source reference (`main.tex`) | Formalization |
| :--- | :--- |
| Section 2.1, Section 4, Appendix Lemma 1 (`\label{lem}`, L262–273, L590–626) | `Papers.arxiv_2512_03971.IsFullOfDepth.nodeCount_eq`, `IsFullOfDepth.leafCount_eq`, `sum_two_pow_eq`, `card_fullDecisionTree_general`, `card_fullDecisionTree` |
| Section 2.2–2.3 Version space & membership oracle (L123–135) | `Papers.arxiv_2512_03971.treeVersionSpace`, `image_eval_treeVersionSpace_eq_mistakeBound_versionSpace`, `image_eval_versionSpaceFinset_eq_pac_versionSpace` |
| Section 2.4 Exact halving score (L137–148) | `Papers.arxiv_2512_03971.card_splitZero_add_card_splitOne`, `max_split_eq_sub_exactScore`, `maximizes_exactScore_iff_minimizes_worstCase` |
| Section 2.5 Approximate counting with `ApproxMC` (L150–160) | `Papers.arxiv_2512_03971.IsEpsApprox`, `min_isEpsApprox`, `approx_optimal_query_ratio`, `approx_optimal_worstCase_decay`, `card_le_one_of_epsApprox_le_one` |
| Section 2.6 Geometric decay & logarithmic query bound (L162–172) | `Papers.arxiv_2512_03971.geometric_decay_step`, `geometric_decay_iter`, `exact_halving_iter_nat`, `exact_halving_query_bound_fullDecisionTree`, `query_bound_of_geometric_decay` |
| Section 3 Algorithms 1–2 (`\label{algo:high}`, L181–244) | `Papers.arxiv_2512_03971.samcal`, `samcal_queries_le_maxRounds`, `samcal_queries_nodup`, `samcal_queries_consistent`, `samcal_target_mem_versionSpace`, `samcal_uniqueTree_sound`, `samcal_funcEquivTree_sound`, `samcal_exhausted_all_inputs_funcEquiv` |
| Section 4.1–4.5 General CNF encoding (`\phi_{\mathrm{all}}`, L277–405) | `Papers.arxiv_2512_03971.phiSel`, `phiLeaf`, `phiRoot`, `phiProp`, `phiOracle`, `phiAll`, `phiAllExact`, `phiAll_sound`, `phiAll_complete`, `projectedModels_phiAll_card_eq_versionSpace`, `modelCountOn_phiAllExact_eq_card_versionSpace`, `modelCountOn_phiAll_zero_queries` |
| Algorithm 2 Two-copy SAT functional equivalence check (L231–235) | `Papers.arxiv_2512_03971.phiEquivCheck`, `phiEquivCheck_satisfiable_iff`, `phiEquivCheck_unsat_iff_functionalEquiv`, `computes_oracle_of_phiEquivCheck_unsat` |
| Section 5 Motivation example & Table 1 (`\label{tab:approx-results}`, L407–459) | `Papers.arxiv_2512_03971.hiddenTree`, `hiddenTree_eval`, `hiddenTree_table1_outputs`, `table1_versionSpace_cards`, `table1_unique_hiddenTree`, `table1_queries_exact_optimal` |
| Section 6 Table 2 hypothesis sizes & non-50% halving remark (L479–498, L551) | `Papers.arxiv_2512_03971.table2_hypothesis_sizes`, `table1_step3_halving_strictly_lt_half` |

## Formalization Notes

1. **Section 4.3 reachability propagation and projected vs. unprojected model counting (`main.tex:326–364`, `arXiv:2512.03971`)**:
   In Section 4.3, the paper states the reachability equivalences $R_{\mathrm{left}} \iff (R_u(x) \land x_i)$ and $R_{\mathrm{right}} \iff (R_u(x) \land \lnot x_i)$ (`main.tex:326–334`), and then writes the CNF propagation clauses $\phi_{\mathrm{prop-left}}$ and $\phi_{\mathrm{prop-right}}$ (`main.tex:338–364`) encoding only the forward implications $(S_{u,i} \land R_u(x) \land x_i) \implies R_{\mathrm{left}(u)}(x)$ and $(S_{u,i} \land R_u(x) \land \lnot x_i) \implies R_{\mathrm{right}(u)}(x)$.
   - For satisfiability and **projected** model counting over the structural tree variables $\{S_{u,i}, L_{v,c}\}$ (standard independent-support counting in `ApproxMC`), the one-directional encoding `phiAll` is both sound and complete, and its projected model count equals $|V_t|$ exactly (`Papers.arxiv_2512_03971.phiAll_sound`, `phiAll_complete`, `projectedModels_phiAll_card_eq_versionSpace`).
   - For **unprojected** model counting over all variables $\{S_{u,i}, L_{v,c}, R_w(x)\}$, omitting the converse reachability clauses allows unreached leaves whose label happens to match an observed output $y^*$ to set $R_v(x^*) \in \{0, 1\}$ freely. The compiling theorem `Papers.arxiv_2512_03971.modelCountOn_phiAll_ne_versionSpace_counterexample` demonstrates this on $d = 1, n = 1, \mathcal{Y} = \{0, 1\}$ with the single observation $(x = (1), y = 1)$: $|V_1| = 2$, whereas the unprojected model count `(phiAll ...).modelCountOn Finset.univ` is $3 \neq 2$.
   - Adding the converse propagation clauses `phiPropBack` realizes both directions of `main.tex:326–334` and yields `phiAllExact`, for which the unprojected model count `CNF.modelCountOn` equals $|V_t|$ for every depth $d$, feature count $n$, finite label set $\mathcal{Y}$, and query list (`Papers.arxiv_2512_03971.modelCountOn_phiAllExact_eq_card_versionSpace`).

2. **Section 4.2 leaf-labeling display notation (`main.tex:304`, `arXiv:2512.03971`)**:
   The display equation under paragraph `Constraint \phi_{leaf}` writes `\phi_{sel}` on the left-hand side (`main.tex:304`) before combining `\phi_{select} \land \phi_{leaf}` in Section 4.5 (`main.tex:390–392`). We name the two constraints `Papers.arxiv_2512_03971.phiSel` and `Papers.arxiv_2512_03971.phiLeaf` matching Sections 4.1, 4.2, and 4.5.

3. **Branching and node-indexing alignment (`main.tex:326–334, 426–435`)**:
   Following Section 4.3 ($x_i = 1$ branches left, $x_i = 0$ branches right) and Section 5.1 (1-based heap indexing of internal nodes `1, 2, 3` and leaves `[1, 0, 1, 0]`), `FullDecisionTree.mkNode i left right` maps `left` to `ifTrue` and `right` to `ifFalse` in `Cslib.DecisionTree.node i ifFalse ifTrue`. Under this convention, all 7 oracle outputs and all 8 version-space cardinalities in Table 1 (`432, 216, 108, 72, 35, 17, 9, 1`) match the paper verbatim.
