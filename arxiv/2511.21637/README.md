# Arctic Auctions, Linear Fisher Markets, and Rational Convex Programs

Lean 4 formalization of Vijay V. Vazirani's preprint *Arctic Auctions, Linear Fisher Markets, and Rational Convex Programs* (`arXiv:2511.21637`). Every compiled definition, lemma, and theorem across Sections 3–6 is formalized inside `namespace Papers.arxiv_2511_21637` and proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Arctic Auctions, Linear Fisher Markets, and Rational Convex Programs*
- **Author(s)**: Vijay V. Vazirani
- **Copyright**: Copyright © 2025 Vijay V. Vazirani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.21637 (`arXiv:2511.21637`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization directly builds on canonical carriers and lemmas from `Mathlib`, `Cslib`, and `CslibFrontier`:

- `CslibFrontier.GameTheory.Market.EisenbergGale` (`Cslib.GameTheory.Market.LinearFisherMarket.unitSupply`, `buyerUtility`, `bangPerBuck`, `linearUtility`, `expenditure`, `LinearFisherMarket.IsNonDegenerate`)
- `CslibFrontier.Foundations.Data.Nat.BinarySize` (`Nat.size` bit-length bounds)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution` (`Matrix.exists_int_nonneg_mulVec_eq` integer basic feasible solution bounds)
- `CslibFrontier.Foundations.Combinatorics.WeightedCut.RealCut` (`Cslib.WeightedCut.cutWeight`, `minRealCutBetween`, `exists_cutWeight_eq_minRealCutBetween`, `minRealCutBetween_le_cutWeight`, `cutWeight_union_add_cutWeight_inter_le_of_nonneg`)

## Module Structure

Root export module: `Papers/arxiv-2511.21637.lean`.

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Definitions 1–3 (`ArcticAuction`, `IsEquilibrium`, `mbpb`, `IsMbpbGood`, `convexObjective`, `IsArcticKKT`, `RatArcticAuction`, `ratBitSize`, `IsRationalConvexProgram`) |
| `ConvexProgram.lean` | Section 3: Lemma 1, Lemma 2, Theorem 1 (KKT characterization, global optimality, existence, and equilibrium price/utility uniqueness) |
| `RCP.lean` | Section 3 & §5 helper: Theorem 2 (`arcticConvexProgram_isRCP`) and spanning-tree equilibrium denominator bounds |
| `Network.lean` | Section 4: Definition 4 (`NetVertex`, `netCap`, `IsFeasibleBipFlow`, `IsMaxBipFlow`, `surplus`, `potential`, `SatisfiesInvariant`, `IsTightSet`, unique maximal min-cut) |
| `BalancedFlow.lean` | Section 4 & §5: Definition 5 (`IsBalancedFlow`), Property 1, bipartite Max-Flow Min-Cut, Lemma 3 (`inv_partial_return`), Lemma 4 (`surplus_decrease_potential_le`), Lemma 5 (`lem_DPSV_literal_counterexample`, `lem_DPSV`) |
| `Algorithm.lean` | Section 4: Algorithm 1 (`AlgState`, `alg_init_literal_counterexample`, `initState`), Theorem 3 (`alg_termination_correctness`), equilibrium domination bounds, and `price_raise_step` |
| `PhaseBounds.lean` | Section 5: phase traces (`PhaseType`, `NewEdgeIter`, `IterChain`, `PhaseStep`, `exists_phaseStep`), Lemma 6 (`typeI_phase_potential_drop`), Lemma 7 (`typeII_phase_count_le`), Lemma 8 (`typeIII_phase_potential_drop`) |
| `Scaling.lean` | Section 5: complete runs (`AlgRun`), uniform scaling invariance (`thm_time_rational_scaling_invariance`), and `phase_iters_exceed_n_counterexample` |
| `PostThreshold.lean` | Section 5: close-to-equilibrium threshold (`closeThreshold`) and lexicographic termination tail (`post_threshold_lex_decrease`, `exists_post_threshold_tail`) |
| `RunningTime.lean` | Section 5: Theorem 4 (`alg_running_time_int`, `alg_running_time_int_of_le`, `alg_running_time_rat`, `alg_running_time_rat_of_le`) |
| `MarginalCost.lean` | Section 6: Definition 6 (`MarginalCostMarket`), convex program `(eq.cost)`, §6.1 greedy algorithm, Theorem 5 (`exists_optimal_solution`), Theorem 6 (`costConvexProgram_isRCP`) |
| `Witnesses.lean` | Non-degenerate `2 × 2` intended-domain joint-hypothesis witnesses (`nonvacuity_arctic_equilibrium`, `nonvacuity_marginal_cost`) |

## Paper-to-Lean Coverage

All identifiers below reside in `namespace Papers.arxiv_2511_21637`.

| Paper item (`main.tex:line`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1 (`def.arctic`, `main.tex:481`) | `ArcticAuction`, `ArcticAuction.IsNonDegenerate`, `ArcticAuction.IsEquilibrium` |
| Note 1 (`note: rational`, `main.tex:495`) | `RatArcticAuction`, `RatArcticAuction.toArcticAuction` |
| Definition 2 (`def.bpb`, `main.tex:500`) | `ArcticAuction.bangPerBuck`, `ArcticAuction.mbpb`, `ArcticAuction.IsMbpbGood` |
| Lemma 1 (`lem.facts`, `main.tex:509`) | `ArcticAuction.IsEquilibrium.facts` |
| Convex Program `(1)` (`eq.arctic`, `main.tex:526`) | `ArcticAuction.convexObjective`, `ArcticAuction.IsPositiveUtilityPrimal`, `ArcticAuction.IsArcticKKT` |
| Lemma 2 (`lem.arctic`, `main.tex:548`) | `ArcticAuction.IsArcticKKT.facts` |
| Theorem 1 (`thm.arctic`, `main.tex:589`) | `ArcticAuction.IsArcticKKT.isEquilibrium`, `ArcticAuction.IsEquilibrium.isArcticKKT`, `ArcticAuction.isEquilibrium_iff_isMaxOn_convexObjective`, `ArcticAuction.IsNonDegenerate.exists_isEquilibrium`, `ArcticAuction.totalUtility_eq_of_isEquilibrium`, `ArcticAuction.price_eq_of_isEquilibrium` |
| Definition 3 (`def.RCP`, `main.tex:620`) | `ratBitSize`, `IsRationalConvexProgram` |
| Theorem 2 (`thm.RCP`, `main.tex:626`) | `RatArcticAuction.exists_rat_isArcticKKT`, `arcticConvexProgram_isRCP` |
| Definition 4 (`def.N`, `main.tex:655`) | `NetVertex`, `netCap`, `IsFeasibleBipFlow`, `IsMaxBipFlow`, `SatisfiesInvariant` |
| Definition 5 (`def.balanced`, `main.tex:668`) | `IsBalancedFlow`, `SatisfiesProperty1`, `isBalancedFlow_iff_isMaxFlow_and_property1` |
| Algorithm 1 (`alg.one`, `main.tex:690`) | `AlgState`, `initState`, `price_raise_step`, `PhaseStep`, `exists_phaseStep`, `AlgRun` |
| Lemma 3 (`lem.Inv-partial`, `main.tex:817`) | `inv_partial_return` |
| Theorem 3 (`thm.return`, `main.tex:833`) | `alg_termination_correctness`, `AlgRun.end_isEquilibrium` |
| Lemma 4 (`lem.surplus-decrease`, `main.tex:883`) | `surplus_decrease_potential_le` |
| Lemma 5 (`lem.DPSV`, `main.tex:948`) | `lem_DPSV` (with literal counterexample `lem_DPSV_literal_counterexample`) |
| Lemma 6 (`lem.No-I-phases`, `main.tex:958`) | `typeI_phase_potential_drop`, `typeI_phase_potential_drop_of_le`, `typeI_phase_potential_drop_zero_surplus` |
| Lemma 7 (`lem.TypeII-count`, `main.tex:1077`) | `typeII_phase_count_le` |
| Lemma 8 (`lem.No-III-phases`, `main.tex:1092`) | `typeIII_phase_potential_drop`, `typeIII_phase_potential_drop_of_le` |
| Theorem 4 (`thm.time`, `main.tex:1149`) | `alg_running_time_int`, `alg_running_time_int_of_le`, `alg_running_time_rat`, `alg_running_time_rat_of_le` |
| Definition 6 (`def.cost`, `main.tex:1273`) | `MarginalCostMarket`, `MarginalCostMarket.IsMarginalCostSolution` |
| Convex Program `(eq.cost)` (`main.tex:1290`) | `MarginalCostMarket.costConvexObjective`, `MarginalCostMarket.IsCostKKT` |
| Theorem 5 (`thm.cost`, `main.tex:1320`) | `MarginalCostMarket.exists_optimal_solution`, `MarginalCostMarket.greedyPrices`, `MarginalCostMarket.greedyReturn`, `MarginalCostMarket.greedyAllocation` |
| Theorem 6 (`thm.cost-RCP`, `main.tex:1350`) | `RatMarginalCostMarket`, `CostRatSolution`, `costConvexProgram_isRCP` |

## Formalization Notes

Three minor discrepancies in the compiled preprint (`arXiv:2511.21637`) were encountered during formalization. Each is documented with a compiling counterexample theorem proved under standard Lean axioms alongside the sharpened statement used in all downstream proofs:

1. **Direction of inequality in Lemma 5 (`lem.DPSV`, `main.tex:948–953`, `arXiv:2511.21637`):** The displayed inequality at `main.tex:952` writes $\|(a + \sigma, b_1 - \sigma_1, \dots, b_n - \sigma_n)\|^2 \le \|(a, b_1, \dots, b_n)\|^2 - \sigma^2$ under $a \ge b_i \ge 0$ and $\sum \sigma_l \le \sigma$. Because raising the largest coordinate $a$ and lowering the smaller coordinates $b_i$ increases rather than decreases the squared Euclidean norm, the two sides are reversed relative to Lemma 8.3 of Devanur–Papadimitriou–Saberi–Vazirani (2008). The literal display is refuted under all stated hypotheses by `Papers.arxiv_2511_21637.lem_DPSV_literal_counterexample`, and the corrected inequality $\|(a, b_1, \dots, b_n)\|^2 \le \|(a + \sigma, b_1 - \sigma_1, \dots, b_n - \sigma_n)\|^2 - \sigma^2$ is proved unconditionally in `Papers.arxiv_2511_21637.lem_DPSV` and used throughout the potential analysis.
2. **Initial price choice in Algorithm 1 (`alg.one`, `main.tex:695, 787`, `arXiv:2511.21637`):** Step 1 initializes $p_j \leftarrow (\min_i m_i) / m$ and `main.tex:787` states that this ensures $\alpha_i > 1$ for every buyer $i$. When $(\min_i m_i)/m \ge \max_j u_{ij}$ (for example, one buyer and one good with $m_1 = 10$ and $u_{11} = 1$, where $p_1 = 10$ exceeds the unique equilibrium price $p_1^* = 1$ and yields $\alpha_1 = 1/10 < 1$), Step 1 starts above equilibrium prices and violates both $\alpha_i > 1$ and the return condition of Theorem 3; this is witnessed by `Papers.arxiv_2511_21637.alg_init_literal_counterexample`. Initializing instead with $p_0 = \frac{1}{2}\min\bigl((\min_i m_i)/m,\, \min_i \max_j u_{ij}\bigr)$ (`Papers.arxiv_2511_21637.initState`) guarantees $\alpha_i > 1$ for every buyer, satisfies the Invariant, preserves $\Phi_0 \le (\sum_i m_i)^2$ (`Papers.arxiv_2511_21637.initState_potential_le`), and supports all subsequent results.
3. **Good count vs. buyer count and rational scaling in Section 5 (`lem.No-I-phases` `main.tex:958–989`, `lem.No-III-phases` `main.tex:1092–1130`, `thm.time` `main.tex:1149–1266`, `arXiv:2511.21637`):**
   - The proofs at `main.tex:988` and `main.tex:1103` bound the number of new-edge iterations per phase by $|J| \le n = |B|$, implicitly assuming $m = |G| \le n$. In general $|J| \le m$, and `Papers.arxiv_2511_21637.phase_iters_exceed_n_counterexample` exhibits a non-degenerate $n = 2$, $m = 3$ market whose first phase requires strictly more than $n = 2$ iterations. Also, at `main.tex:1126–1128`, the step $1 - 1/(16n) \le 1 - 1/(4n^3)$ requires $n \ge 2$ (for $n = 1$ a Type III phase drops $\Phi$ directly to $0$). We prove universal potential-drop factors valid for all $n, m \ge 1$ — $1 - 1/(4 n \max(n, m^2))$ for Type I phases (`Papers.arxiv_2511_21637.typeI_phase_potential_drop`, plus the sharper $1 - 1/(n m^2)$ when a buyer in $I$ reaches zero surplus in `Papers.arxiv_2511_21637.typeI_phase_potential_drop_zero_surplus`) and $1 - 1/(4 n m^2)$ for Type III phases (`Papers.arxiv_2511_21637.typeIII_phase_potential_drop`) — together with the exact $1 - 1/(4n^3)$ specializations under $m \le n$ (`Papers.arxiv_2511_21637.typeI_phase_potential_drop_of_le`, `Papers.arxiv_2511_21637.typeIII_phase_potential_drop_of_le`).
   - Theorem 4 (`main.tex:1152–1163`) states a phase bound $O(n^3(\log n + n\log U + \log M))$ for arbitrary rational inputs without the input bit-size $L$. Because Algorithm 1 trajectories and phase counts are invariant under uniform positive scaling $(m_i, u_{ij}) \mapsto (c m_i, c u_{ij})$ (`Papers.arxiv_2511_21637.thm_time_rational_scaling_invariance`), rational inputs can always be rescaled so that $M \le 1$ and $U \le 1$ without affecting the run, showing that rational-input bounds must depend on $L$. We prove the exact integer-input bounds in terms of $(n, m, U, M)$ (`Papers.arxiv_2511_21637.alg_running_time_int` and, under $m \le n$, `Papers.arxiv_2511_21637.alg_running_time_int_of_le`) and derive the corresponding polynomial rational-input bounds in terms of $(n, m, L)$ by clearing denominators (`Papers.arxiv_2511_21637.alg_running_time_rat` and, under $m \le n$, `Papers.arxiv_2511_21637.alg_running_time_rat_of_le`).
