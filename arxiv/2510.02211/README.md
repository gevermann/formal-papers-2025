# Formalization of *Bounds on the propagation radius in power domination* (`arXiv:2510.02211`)

## Formalization Notes

The following three small-case discrepancies were identified in the compiled LaTeX source of Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux, *Bounds on the propagation radius in power domination* (`arXiv:2510.02211`, dated 2026-01-20; file `Bounds_on_the_propagation_radius_in_power_domination.tex`). Each item below is accompanied by a compiling Lean counterexample satisfying the source's assumptions and a sharp amended theorem proved under standard Lean axioms.

### 1. Boundary case $n = 2$ in Proposition 3.2

- **Source location**: `Bounds_on_the_propagation_radius_in_power_domination.tex`, lines 161–167 (`arXiv:2510.02211`).
- **Note**: Proposition 3.2 states that if $G = K_n - M$ where $M$ is a perfect matching, then $\mathrm{rad}_p(G) = n - \delta(G)$. Its proof picks $S = \{v\}$, observes $N[v] = V(G) \setminus \{u\}$ where $uv \in M$, and concludes that the unique unmonitored vertex $u$ is monitored in the next step. For $n = 2$, however, $G = K_2 - M \cong \overline{K_2}$ has two isolated vertices and no edges, so $N[v] = \{v\}$ does not propagate to $u$. Consequently $\gamma_p(G) = 2$, $\delta(G) = 0$, and $\mathrm{rad}_p(G) = 1 \neq 2 = n - \delta(G)$.
- **Lean counterexample**: `Papers.arxiv_2510_02211.erratum_prop_attainobsbound_fin2` in `Papers/arxiv_2510_02211/UpperBoundsGammaOne.lean`.
- **Formalized statement**: For every finite graph $G = K_n - M$ of order $n \ge 3$ (hence every even order $n \ge 4$) where $M$ is a perfect matching of $K_n$, $\delta(G) = n - 2$, $\gamma_p(G) = 1$, and $\mathrm{rad}_p(G) = 2 = n - \delta(G)$ (`Papers.arxiv_2510_02211.propagationRadius_sdiff_perfectMatching_eq_card_sub_minDegree`).

### 2. Case $k = 3$ in Case 1 of the proof of Theorem 3.5

- **Source location**: `Bounds_on_the_propagation_radius_in_power_domination.tex`, lines 223–233 (`arXiv:2510.02211`).
- **Note**: In Case 1 ($\delta = 2$) of the proof of Theorem 3.5, the family $G(2, k)$ is defined for $k \ge 3$, and the proof asserts that none of $\{z\}$, $\{u_1\}$, $\{v_1\}$ is a power dominating set of $G(2, k)$, concluding $\mathrm{rad}_p(G(2, k)) = 2k$. At $k = 3$, however, $\{v_1\}$ is a power dominating set of $G(2, 3)$: $P^1(\{v_1\}) = \{v_1, x, y, v_2, u_2\}$, after which $v_2 \to v_3$, $v_3 \to u_3$, $u_2 \to u_1$, and $x \to z$ monitor the entire graph in $5$ steps. Thus $\mathrm{rad}_p(G(2, 3)) = 5 < 6 = 2 \cdot 3 = n - \delta - 1$.
- **Lean counterexample**: `Papers.arxiv_2510_02211.erratum_g2Graph_three_v1_isPowerDominatingSet`, `Papers.arxiv_2510_02211.erratum_g2Graph_three_v1_propagationRadiusOf`, and `Papers.arxiv_2510_02211.erratum_g2Graph_three_propagationRadius` in `Papers/arxiv_2510_02211/SharpnessGammaOne.lean`.
- **Formalized statement**: For all $k \ge 4$, $v_3$ has two unmonitored neighbors $v_4$ and $u_4$ at step 2, so $\{v_1\}$ stalls at step 2 and $\mathrm{rad}_p(G(2, k)) = 2k = n - \delta - 1$ holds as stated (`Papers.arxiv_2510_02211.propagationRadius_g2Graph_eq_card_sub_minDegree_sub_one`). Because this still yields infinitely many graphs for $\delta = 2$, the statement of Theorem 3.5 itself holds unmodified (`Papers.arxiv_2510_02211.infinite_sharp_graphs_of_two_le_minDegree`).

### 3. Exception $G \cong P_4$ in Theorem 6.4

- **Source location**: `Bounds_on_the_propagation_radius_in_power_domination.tex`, lines 980–996 (`arXiv:2510.02211`).
- **Note**: Under Section 6's standing assumptions ($G = (C \sqcup I, E)$ is a connected split graph with nonempty $C$ and $I$ and maximum clique $G[C]$), Theorem 6.4 states $\mathrm{rad}_p(G) \le \frac{n - 3\gamma_p(G)}{2} + 1$. In lines 994–996, the proof reduces to the case where some vertex of $C$ has at least two neighbors in $I$ by observing that otherwise $\mathrm{rad}_p(G) \le 2$. That reduction misses the case where $\mathrm{rad}_p(G) = 2$ while $\frac{n - 3\gamma_p(G)}{2} + 1 < 2$: specifically, the 4-vertex path $P_4$ satisfies all standing assumptions of Section 6 with split partition $C = \{1, 2\}$ (a maximum clique of size $\omega(P_4) = 2$) and $I = \{0, 3\}$, and has $n = 4$, $\gamma_p(P_4) = 1$, and $\mathrm{rad}_p(P_4) = 2 > \frac{4 - 3 \cdot 1}{2} + 1 = \frac{3}{2}$.
- **Lean counterexample**: `Papers.arxiv_2510_02211.erratum_split_graph_pathGraph_four` in `Papers/arxiv_2510_02211/SplitGraphs.lean`.
- **Formalized statement**: Under Section 6's standing assumptions, $P_4$ is the unique exception: for every finite connected split graph $G = (C \sqcup I, E)$ with nonempty $C$ and $I$, $G[C]$ a maximum clique, and $G \not\cong P_4$ (`IsEmpty (G ≃g pathGraph 4)`), both $2(\mathrm{rad}_p(G) - 1) + 3\gamma_p(G) \le n$ and $\mathrm{rad}_p(G) \le \frac{n - 3\gamma_p(G)}{2} + 1$ hold (`Papers.arxiv_2510_02211.two_mul_rad_sub_one_add_three_mul_le_of_isSplitPartition`, `Papers.arxiv_2510_02211.rat_propagationRadius_le_of_isSplitPartition`). The bound also holds without excluding $P_4$ whenever some vertex of $C$ has at least two neighbors in $I$ (`two_mul_rad_sub_one_add_three_mul_le_of_exists_two_le`) or whenever $\mathrm{rad}_p(G) \ge 3$ (`two_mul_rad_sub_one_add_three_mul_le_of_isSplit`, `rat_propagationRadius_le_of_isSplit`).

## Source & Attribution

- **Title**: *Bounds on the propagation radius in power domination*
- **Author(s)**: Imran Allie, Brandon du Preez, Dean Reagon, Adriana Roux
- **Copyright**: Copyright © 2026 Imran Allie, Brandon du Preez, Dean Reagon, Adriana Roux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.02211 (`arXiv:2510.02211`, dated 2026-01-20); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of every definition, remark, observation, lemma, proposition, theorem, corollary, and sharpness construction in *Bounds on the propagation radius in power domination* (`arXiv:2510.02211`).

All definitions and theorems are stated on canonical `SimpleGraph` carriers (`Mathlib.Combinatorics.SimpleGraph.*`, `TauCeti.Combinatorics.SimpleGraph.CycleGraph`, `PaperLib.Combinatorics.GrundyDomination.ZeroForcing`, `PaperLib.Combinatorics.StructuralDecomposition.Modular`, and `PaperLib.Combinatorics.StructuralDecomposition.Split`) inside `namespace Papers.arxiv_2510_02211`, and re-exported through `Papers/arxiv_2510_02211.lean`.

Three boundary discrepancies in the source preprint (at $K_2 - M$ in Proposition 3.2, at $k = 3$ in Case 1 of the proof of Theorem 3.5, and at $P_4$ in Theorem 6.4) are documented with compiling Lean counterexamples and sharp amended statements in `## Formalization Notes`. Several results (Theorem 5.2, Theorem 7.1, and Corollary 7.2) are proved in slightly greater generality without requiring connectivity; in the rational division form of Corollary 7.2 (`rat_div_le_propagationRadius`), `1 ≤ G.maxDegree` is stated explicitly to guard the denominator $\gamma_p(G)\cdot\Delta(G) > 0$.

## Section-to-Module Mapping

| Paper section | Source labels & constructions | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 2 (Preliminaries) | `\label{def_powerdomination}`, `\label{def_propagation_radius}` | `Papers/arxiv_2510_02211/Preliminaries.lean` | `powerDomSeq`, `powerDomClosure`, `IsPowerDominatingSet`, `powerDominationNumber`, `liveSet`, `ncard_liveSet_anti`, `propagationRadiusOf`, `propagationRadius`, `IsOptimalPowerDominatingSet`, `IsExternalPrivateNeighbor` |
| Section 2 & 3 (Reversals, Twin Lemma, Fig. 1) | `\label{lem:reversal}`, `\label{fig_example}` | `Papers/arxiv_2510_02211/ForcingReversals.lean` | `IsCompleteForcingSeq`, `IsMaximalForcingChain`, `IsZeroForcingReversal`, `IsZeroForcingReversal.isZeroForcingSet`, `IsZeroForcingReversal.symm`, `IsPowerDominatingSet.setClosedNeighborSet_inter_pair_nonempty`, `figOneGraph` |
| Section 3 & 4 (Upper bounds for $\gamma_p = 1$ & regular sharpness) | `\label{obs}`, `\label{fig:extremal_regular_graphs}` | `Papers/arxiv_2510_02211/UpperBoundsGammaOne.lean` | `IsMinimumPowerDominatingSet.propagationRadius_le_card_sub_ncard_add_one`, `propagationRadius_le_card_sub_minDegree`, `propagationRadius_top_eq_card_sub_minDegree`, `propagationRadius_sdiff_perfectMatching_eq_card_sub_minDegree`, `erratum_prop_attainobsbound_fin2`, `propagationRadius_le_card_sub_minDegree_sub_one`, `regularSharpGraph`, `exists_isRegularOfDegree_propagationRadius_eq` |
| Section 3 (Sharpness for $\delta = 2$) | `\label{thm_upperboundexample}` (Case 1), `\label{fig:g_2_example}` | `Papers/arxiv_2510_02211/SharpnessGammaOne.lean` | `g2Graph`, `minDegree_g2Graph`, `propagationRadius_g2Graph_eq_card_sub_minDegree_sub_one`, `erratum_g2Graph_three_propagationRadius` |
| Section 3 (Sharpness for $\delta \ge 3$ & main sharpness theorem) | `\label{thm_upperboundexample}` (Cases 2 & 4), `\label{fig:g_4_example}` | `Papers/arxiv_2510_02211/SharpnessGammaOneHigh.lean` | `g3Graph`, `gDeltaGraph`, `propagationRadius_g3Graph_eq_card_sub_minDegree_sub_one`, `propagationRadius_gDeltaGraph_eq_card_sub_minDegree_sub_one`, `infinite_sharp_graphs_of_two_le_minDegree` |
| Section 5 (Upper bounds for $\gamma_p > 1$) | `\label{rem:excess}`, `\label{fig:tc_ti_tr}` | `Papers/arxiv_2510_02211/UpperBoundsGammaGeTwo.lean` | `excess`, `IsOptimalPowerDominatingSet.propagationRadius_eq_card_sub_excess`, `isOptimalPowerDominatingSet_iff_forall_excess_le`, `propagationRadius_le_of_two_le_powerDominationNumber` |
| Section 5 (Sharpness for $\gamma_p > 1$ & join lemma) | $D(k)$, $F(\delta)$ | `Papers/arxiv_2510_02211/SharpnessGammaGeTwo.lean` | `dGraph`, `propagationRadius_dGraph_eq_upperBound`, `powerDominationNumber_and_propagationRadius_join`, `fGraph`, `propagationRadius_fGraph_eq_upperBound` |
| Section 6 (Split graphs) | `\label{rem:split_i_vertex}`, `\label{thm:split_graph}` | `Papers/arxiv_2510_02211/SplitGraphs.lean` | `closedNeighborSet_subset_of_isSplitPartition_of_mem_right_of_adj`, `exists_isOptimalPowerDominatingSet_subset_setNeighborSet`, `propagationRadius_le_cliqueNum_sub_add_one_of_isSplit`, `two_mul_rad_sub_one_add_three_mul_le_of_isSplitPartition`, `rat_propagationRadius_le_of_isSplitPartition`, `erratum_split_graph_pathGraph_four` |
| Section 6 (Split-graph sharpness) | $S(p, g)$ | `Papers/arxiv_2510_02211/SplitGraphSharpness.lean` | `splitSharpGraph`, `isSplitPartition_splitSharpGraph`, `cliqueNum_splitSharpGraph`, `powerDominationNumber_splitSharpGraph`, `propagationRadius_splitSharpGraph`, `splitSharpGraph_attains_split_bound` |
| Section 7 (Sharp lower bound) | `\label{thm:lower_bound_g}`, $H(\Delta, \gamma_p, \mathrm{rad}_p)$ | `Papers/arxiv_2510_02211/LowerBounds.lean` | `card_le_powerDominationNumber_mul_rad_mul_maxDegree_add_one`, `rat_div_le_powerDominationNumber`, `card_sub_powerDominationNumber_le`, `rat_div_le_propagationRadius`, `lowerSharpGraph`, `lowerSharpGraph_attains_lower_bound` |

## Verification

Build and check the entire paper formalization via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2510_02211'
lake exe axioms --module 'Papers.arxiv_2510_02211'
```
