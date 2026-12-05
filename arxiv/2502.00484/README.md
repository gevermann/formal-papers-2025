# Satisfactory Budget Division (`arXiv:2502.00484`)

A Lean 4 formalization of *Satisfactory Budget Division* by Laurent Gourvès, Michael Lampis,
Nikolaos Melissinos, and Aris Pagourtzis (`arXiv:2502.00484`), verified with zero `sorry` under
standard Lean axioms. Every declaration lives in `namespace Papers.arxiv_2502_00484` and is
re-exported by `Papers/arxiv_2502_00484.lean`.

## Source & Attribution

- **Title**: *Satisfactory Budget Division*
- **Author(s)**: Laurent Gourvès, Michael Lampis, Nikolaos Melissinos, Aris Pagourtzis
- **Copyright**: Copyright © 2026 Laurent Gourvès, Michael Lampis, Nikolaos Melissinos, Aris Pagourtzis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00484 (`arXiv:2502.00484`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The paper studies the division of a unit divisible budget across $m$ projects among $n$ agents,
where each agent $i$ submits nonnegative demands $\ell^i = (\ell^i_1, \dots, \ell^i_m)$ with
$\sum_{j=1}^m \ell^i_j \le 1$. Given a threshold $\tau$, an allocation $x \in \mathbb{R}_{\ge 0}^m$
satisfies agent $i$ when $|\{j \in [m] : x_j \ge \ell^i_j\}| \ge \tau$. The formalization covers
all sections and appendices of `arXiv:2502.00484`:

1. **Model and demand rounding (Section 1.2 & Appendix 7.1)**: real-valued instances, tight
   instances ($\sum_j \ell^i_j = 1$), $\tau$-covering (Definition 1), `ALL-AGENTS-SAT(τ)`
   (Definition 2), `MIN-BUDGET-SAT(τ)`, demand-valued rounding (Observation 1), the four-agent
   library example (Instance 1), and its impossibility for $\tau = m / 2$ (Observation 5).
2. **Maximum guaranteed fraction of satisfied agents (Section 2)**: pairwise half-covering
   (Lemma 1), the tight $(n + 1)/(2n)$ single-dictator lower bound for $\tau = m / 2$ (Theorem 1),
   the matching $(2n + 4)/(3n)$ (and $3/4$ for odd $m$) upper-bound constructions (Theorem 2),
   universal satisfaction for $\tau = 1$ (Proposition 1), and the extreme bounds $\rho \le 4/n$
   for $\tau = m - 1$ and $\rho = 1/n$ for $\tau = m$ (Section 2.2).
3. **Classes where all agents can be satisfied (Section 3 & Appendix 7.2)**: the even-to-odd
   project parity reduction for $\tau = m / 2$ (Observation 6), the constructive seven-region
   column coloring and balanced pairing theorem for $n = 3, \tau = m / 2$ together with its
   certified polynomial-time multi-tape Turing-machine solver (Theorem 3), the complete $(n, m)$
   characterization for $\tau = m - 1$ (Proposition 2, Instances 2 and 3, and Table 3), and the
   characterization for $\tau = m$ (Section 3.3) and $\tau = m / 2$ (Table 2, including the
   $3 \times 5$ example matrix).
4. **Computational complexity of satisfying all agents (Section 4 & Table 1)**: certified
   multi-tape Turing-machine complexity (via `Cslib` and `CslibFrontier`) under both standard
   binary rational encoding (`encRatBudgetInstance`) and Garey–Johnson unary numerical encoding
   (`encRatBudgetUnary`): membership in $\mathsf{P}$ for $\tau = 1$ and $\tau = m$, strong
   $\mathsf{NP}$-completeness of `ALL-AGENTS-SAT(m - 1)` (Theorem 4), the pseudopolynomial-time
   branching algorithm deciding tight `ALL-AGENTS-SAT(m - 1)` (Observations 2 and 3, Theorem 5,
   and non-strong-$\mathsf{NP}$-completeness unless $\mathsf{P} = \mathsf{NP}$), and strong
   $\mathsf{NP}$-completeness of tight `ALL-AGENTS-SAT(m - c)` for every fixed $c \ge 2$
   (Theorem 6).
5. **Minimum budget to satisfy all agents (Section 5 & Table 4)**: strong $\mathsf{NP}$-completeness
   and optimization $\mathsf{NP}$-hardness (even on tight instances) together with tight worst-case
   budget bounds for $\tau = m / 2$ (Theorems 7 and 8), $\tau = m - 1$ (Theorems 9 and 10),
   $\tau = 1$ (Theorem 11 and Section 5.3), and exact polynomial-time coordinatewise-maximum
   optimality and tight worst-case budget $n$ for $\tau = m$ (Section 5.3).
6. **Utilitarian maximum (Section 6 & Appendix 7.3)**: certified polynomial-time dynamic program
   maximizing total local satisfactions $f_{\mathrm{util}}(x) = \sum_{i, j} \mathbf{1}(x_j \ge
   \ell^i_j)$ over all real budget-feasible allocations, plus demand-valued maximizer existence for
   arbitrary real instances (Theorem 12).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_00484/Defs.lean` | Core model, Definitions 1–2, Observation 1, Instance 1, Observation 5 |
| `Papers/arxiv_2502_00484/GuaranteedFraction.lean` | Section 2: Lemma 1, Theorems 1–2, Proposition 1, Section 2.2 bounds |
| `Papers/arxiv_2502_00484/ThreeAgents.lean` | Section 3.1 & Appendix 7.2: Observation 6, 7-region coloring, Theorem 3 existence |
| `Papers/arxiv_2502_00484/SatisfyingAllClasses.lean` | Sections 3.1–3.3: Proposition 2, Instances 2–3, Tables 2–3, $3 \times 5$ example |
| `Papers/arxiv_2502_00484/MinimumBudget.lean` | Section 5 budget bounds: Theorems 8 and 10, Section 5.3 extremes (`τ = 1`, `τ = m`) |
| `Papers/arxiv_2502_00484/ComputationalModel.lean` | Binary/unary rational TM encodings, `ℚ ↔ ℝ` bridge, decision languages, `NP` membership |
| `Papers/arxiv_2502_00484/Hardness.lean` | Section 4 & Table 1: tractable `P` cases (`τ = 1`, `τ = m`), Theorems 4 and 6 |
| `Papers/arxiv_2502_00484/MinBudgetHardness.lean` | Section 5 & Table 4 hardness: Theorems 7, 9, and 11 (decision & optimization) |
| `Papers/arxiv_2502_00484/PolyTimeAlgorithms.lean` | Theorem 3 certified polynomial-time 3-agent solver (`solveThreeAgentsHalf`) |
| `Papers/arxiv_2502_00484/Utilitarian.lean` | Appendix 7.3 Theorem 12 polynomial-time utilitarian DP & non-vacuity witnesses |
| `Papers/arxiv_2502_00484/ResidualPartition.lean` | Section 4.2 Observations 2–3 and branching subproblem structure |
| `Papers/arxiv_2502_00484/PseudopolyAllButOne.lean` | Section 4.2 Theorem 5 certified pseudopolynomial-time decider for tight `τ = m - 1` |

## Mapping of Paper Results to Lean Declarations

| Source item (`techreport.tex`) | Lean declaration(s) in `Papers.arxiv_2502_00484` |
| :--- | :--- |
| Observation 1 (L227) | `BudgetDivisionInstance.roundToDemands_spec`, `BudgetDivisionInstance.exists_demand_valued_solution`, `BudgetDivisionInstance.exists_attains_minTotalBudget` |
| Instance 1 (L246) | `libraryInstance`, `libraryInstance_isTight`, `libraryExampleAlloc`, `libraryInstance_exampleAlloc_spec` |
| Definition 1 (L358) | `coverCount`, `Covers` |
| Lemma 1 (L361) | `covers_half_pair`, `BudgetDivisionInstance.demand_covers_half_pair` |
| Theorem 1 (L385) | `exists_dictator_half`, `tightDictatorInstance`, `dictator_half_bound_and_tight` |
| Theorem 2 (L401) | `upperBoundHalfInstance`, `upperBoundHalfInstance_satisfiedCount_le`, `upperBoundHalfInstance_attained`, `exists_instance_half_upper_bound` |
| Proposition 1 (L656) | `satisfiesAll_one_of_totalBudget_eq_one`, `allAgentsSat_one` |
| Section 2.2 `τ = m - 1`, `τ = m` (L669–677) | `allButOneCyclicInstance_satisfiedCount_le_four`, `exists_dictator_satisfies_one`, `allProjectsDistinctInstance_satisfiedCount_le_one` |
| Theorem 3 (L704, L1523) | `allAgentsSat_half_three_agents`, `solveThreeAgentsHalf`, `computableInPolyTime_solveThreeAgentsHalf`, `solveThreeAgentsHalf_spec`, `threeAgents_half_exists_and_polyTime` |
| Section 3.1 Table 2 & `3 × 5` example (L718–764) | `allAgentsSat_half_le_three_agents`, `allAgentsSat_half_le_two_projects`, `exists_not_allAgentsSat_half_ge_four_three`, `threeByFiveExampleInstance_reshuffled_spec` |
| Instance 2 (L781) | `noCoverFourInstance`, `noCoverFourInstance_isTight`, `not_allAgentsSat_noCoverFourInstance` |
| Proposition 2 (L789) | `allAgentsSat_allButOne_two_four` |
| Instance 3 (L800) | `noCoverFiveInstance`, `noCoverFiveInstance_isTight`, `not_allAgentsSat_noCoverFiveInstance` |
| Sections 3.2–3.3 Table 3 & `τ = m` (L808–819) | `forall_allAgentsSat_allButOne_iff`, `forall_allAgentsSat_all_iff` |
| Definition 2 & Table 1 `P` cases (L825–832) | `BudgetDivisionInstance.AllAgentsSat`, `AllAgentsSatOne`, `AllAgentsSatAll`, `allAgentsSatOne_mem_P`, `allAgentsSatAll_mem_P` |
| Theorem 4 (L847) | `reduceVCToAllButOne`, `computableInPolyTime_reduceVCToAllButOne`, `reduceVCToAllButOne_mem_iff`, `allAgentsSatAllButOne_strongly_npComplete`, `allAgentsSatAllButOne_npComplete` |
| Theorem 5 (L864) | `decideTightAllButOne`, `computableInPolyTime_decideTightAllButOne`, `decideTightAllButOne_eq_true_iff`, `tightAllAgentsSatAllButOne_unary_mem_P`, `P_eq_NP_of_tightAllAgentsSatAllButOne_strongly_npComplete` |
| Observation 2 (L894) | `residualBudget`, `residualDemand`, `sum_residualDemand_ge_residualBudget` |
| Observation 3 (L948) | `greedyResidualPartition`, `IsGoodResidualPartition`, `existsUnique_expensive_of_not_goodResidualPartition` |
| Theorem 6 (L1035) | `reduceVCToTightAllBut`, `computableInPolyTime_reduceVCToTightAllBut`, `reduceVCToTightAllBut_mem_iff`, `tightAllAgentsSatAllBut_strongly_npComplete`, `tightAllAgentsSatAllBut_npComplete`, `allAgentsSatAllBut_strongly_npComplete` |
| Theorem 7 (L1237) | `reduceISToMinBudgetHalf`, `computableInPolyTime_reduceISToMinBudgetHalf`, `reduceISToMinBudgetHalf_mem_iff`, `tightMinBudgetSatHalf_strongly_npComplete`, `P_eq_NP_of_polyTime_minBudget_half` |
| Theorem 8 (L1301) | `uniformTwoDivAlloc`, `uniformTwoDiv_satisfiesAll_half`, `exists_tight_instance_minBudget_half_ge`, `minBudget_half_universal_and_lower` |
| Theorem 9 (L1366) | `reduceVCToMinBudgetAllButOne`, `computableInPolyTime_reduceVCToMinBudgetAllButOne`, `reduceVCToMinBudgetAllButOne_mem_iff`, `tightMinBudgetSatAllButOne_strongly_npComplete`, `P_eq_NP_of_polyTime_minBudget_allButOne` |
| Theorem 10 (L1377) | `uniformHalfAlloc`, `uniformHalf_satisfiesAll_allButOne`, `exists_tight_instance_minBudget_allButOne_ge`, `minBudget_allButOne_universal_and_lower` |
| Theorem 11 (L1400) | `reduceVCToMinBudgetOne`, `computableInPolyTime_reduceVCToMinBudgetOne`, `reduceVCToMinBudgetOne_mem_iff`, `tightMinBudgetSatOne_strongly_npComplete`, `P_eq_NP_of_polyTime_minBudget_one` |
| Section 5.3 & Table 4 bounds (L1413–1426) | `exists_tight_instance_not_satisfiesAll_one_of_budget_lt_one`, `colMaxAlloc_optimal_all`, `minBudget_all_universal_and_tight`, `computableInPolyTime_minBudgetAll`, `minBudgetSatAll_mem_P` |
| Observation 5 (L1479) | `not_allAgentsSat_libraryInstance`, `not_allAgentsSat_libraryInstance_half` |
| Observation 6 (L1501) | `dropLastProject`, `extendByZero`, `satisfies_extendByZero_half`, `even_projects_of_odd_projects_half` |
| Theorem 12 (L1773) | `utilitarianOpt`, `computableInPolyTime_utilitarianOpt`, `utilitarianOpt_spec`, `exists_utilitarian_maximizer` |

## Formalization Notes

- **Verification outcome**: All definitions, observations, lemmas, propositions, theorems,
  instances, and summary table entries in `arXiv:2502.00484` verified cleanly as stated without
  mathematical discrepancies.
- **Computational complexity model**: Existential, extremal, and structural results are formalized
  over arbitrary real demand matrices (`BudgetDivisionInstance n m` over `ℝ`). All polynomial-time
  algorithms (Theorems 3, 12, and the $\tau = 1, m$ cases), the pseudopolynomial-time algorithm
  (Theorem 5), and all strong $\mathsf{NP}$-completeness and optimization $\mathsf{NP}$-hardness
  results (Theorems 4, 6, 7, 9, 11) are formalized as certified multi-tape Turing-machine theorems
  using `Cslib` and `CslibFrontier` (`Turing.MultiTapeTM.ComputableInPolyTime`, `Cslib.Complexity.P`,
  `Cslib.Complexity.NP`, and `Cslib.Complexity.NPComplete`, reducing from `VertexCover` and
  `IndependentSet`) on rational instances evaluated via their exact real-valued semantics
  `RatBudgetInstance.toRealInstance` (linked by Observation 1). Strong $\mathsf{NP}$-completeness
  and pseudopolynomial time are captured by the Garey–Johnson unary numerical encodings
  `encRatBudgetUnary` and `encMinBudgetUnary`.
