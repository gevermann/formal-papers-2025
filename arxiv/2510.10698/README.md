# Improved Weighted Maximin Share Guarantees for Indivisible Chores (`arXiv:2510.10698`)

## Source & Attribution

- **Title**: *Improved Weighted Maximin Share Guarantees for Indivisible Chores*
- **Author(s)**: Masoud Seddighin, Saeed Seddighin
- **Copyright**: Copyright © 2025 Masoud Seddighin, Saeed Seddighin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10698 (`arXiv:2510.10698`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, lemmas, algorithms, and theorems of Masoud Seddighin and Saeed Seddighin, *Improved Weighted Maximin Share Guarantees for Indivisible Chores* (`arXiv:2510.10698`; compiled manuscript title: *Fair Assignment of Indivisible Chores to Asymmetric Agents*), in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All cited external base bounds used in Section 5—the two-agent `(√3 + 1) / 2`-`WMMS` guarantee of Wang, Li, and Lu (2024) and the symmetric `15 / 13`-`MMS` (3 agents) and `20 / 17`-`MMS` (4 agents) guarantees of Huang and Segal-Halevi (2023)—are also proved unconditionally from scratch under standard Lean axioms.

The formalization builds directly on the canonical upstream indivisible-division carriers `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` and `Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation` from `CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`.

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2510_10698`) | Description |
| :--- | :--- | :--- |
| Equations `eq:1`, `eq:2` (`main.tex:248–257`) | `mms`, `wmms`, `IsAlphaWMMS` | Unweighted `MMS` and weighted `WMMS` definitions and `α`-`WMMS` predicate. |
| Definition `def:best` (`main.tex:398–404`) | `bestApprox`, `bestApprox_mem_achievableFactors`, `exists_bestApprox_wmms` | Optimal approximation factor `ℱ(w)` and attainment over finite allocations. |
| Lemma `lemma:1` (`main.tex:266–281`) | `lemma_sorted_chores` | Reduction to the sorted-chores (identical-orderings) setting. |
| Lemma `lemma:2` (`main.tex:285–294`) | `lemma_entitlement_divisible` | Factor-2 reduction to entitlement-divisible instances. |
| Lemma `lemma:3` (`main.tex:306–311`) | `lemma_chore_cost_bound` | Safety Measure 2 single-chore cost bound `V_i({b_s}) ≤ w_{minp}`. |
| Lemma `lemma:4` (`main.tex:322–335`) | `lemma_half_removal` | Half-entitlement elimination (or complete assignment) per moving-knife round. |
| Algorithm `algorithm:layered` (`main.tex:346–384`) | `layeredMovingKnife_isTenWMMS` | Layered Moving-Knife Algorithm giving a `10`-`WMMS` assignment on sorted, divisible instances. |
| Theorem `theorem:main` (`main.tex:387–389`) | `theorem_main`, `bestApprox_le_twenty` | Unconditional `20`-`WMMS` guarantee for every asymmetric chore division instance. |
| Lemma `red1` (`main.tex:434–443`) | `lemma_group_reduction` | Chore-oblivious grouping / representative entitlement reduction (Equation `eq:group`). |
| Lemma `red2` (`main.tex:489–494`) | `lemma_symmetric_reduction` | Asymmetric-to-symmetric ratio bound `(max_i w_i / min_i w_i) · ℱ(1/n, …, 1/n)`. |
| Theorem `thm:3agent` (`main.tex:524–528`) | `threeAgentConst`, `bestApprox_three_le`, `theorem_three_agents` | Exact `(13 + 13√3 + √(2236 + 1898√3)) / 52`-`WMMS` (`≈ 2.1122`-`WMMS`) guarantee for 3 agents. |
| Theorem `thm:4agents` (`main.tex:602–606`) | `fourAgentFn`, `existsUnique_fourAgentConst`, `fourAgentConst`, `bestApprox_four_le`, `theorem_four_agents` | Unique root `c ≈ 2.5404` of `1/x + 20/(17x²) + 40/(17x²(2x/(√3+1) - 1)) = 1` and `c`-`WMMS` guarantee for 4 agents. |

## Module Structure

- `Papers/arxiv_2510_10698/Defs.lean`: Entitlement vectors (`Entitlements`), `mms`, `wmms`, `IsAlphaWMMS`, `IsSortedChores`, scaling/relabeling/permutation API, `bestApprox`, and the trivial base cases `bestApprox_one` and `bestApprox_two_uniform`.
- `Papers/arxiv_2510_10698/Reductions.lean`: Sorted-chores reduction (`lemma_sorted_chores`) and entitlement-divisible rounding reduction (`lemma_entitlement_divisible`).
- `Papers/arxiv_2510_10698/MovingKnife.lean`: Layered Moving-Knife Algorithm (`RoundState`, `knifeStep`, `knifeRun`), Lemmas `lemma:3` and `lemma:4`, `10`-`WMMS` on normalized instances, and Theorem `theorem:main` (`20`-`WMMS`).
- `Papers/arxiv_2510_10698/TwoAgentBound.lean`: Unconditional proof of the cited two-agent `(√3 + 1) / 2`-`WMMS` bound (`exists_two_agent_wmms`, `bestApprox_two_weighted_le`).
- `Papers/arxiv_2510_10698/RelaxedFFD.lean`: Single-agent `RelaxedFFD` structure, multi-agent FFD reduction (`multiAgentFFD_reduction`), pruning, singleton-bin elimination, and universal cardinality bounds.
- `Papers/arxiv_2510_10698/RelaxedFFDHelpers.lean`: Structural obstruction lemmas for `|B_{n-1}| ∈ {3, 4}` shared between 3-agent and 4-agent FFD analyses.
- `Papers/arxiv_2510_10698/SymmetricFFD.lean`: Proof of `relaxedFFD_three_le` for all `α ≥ 15 / 13` and the symmetric 3-agent `15 / 13`-`MMS` bound (`exists_three_uniform_wmms`).
- `Papers/arxiv_2510_10698/FourAgentFFD.lean`: Proof of `relaxedFFD_four_le` at `α = 20 / 17` and the symmetric 4-agent `20 / 17`-`MMS` bound (`exists_four_uniform_wmms`).
- `Papers/arxiv_2510_10698/ChoreOblivious.lean`: Lemmas `red1` and `red2`, Theorems `thm:3agent` and `thm:4agents`, numerical root brackets (`threeAgentConst_bounds`, `fourAgentConst_bounds`), and non-degenerate joint-hypothesis witnesses (`nonvacuity_main_results`).
- `Papers/arxiv_2510_10698.lean`: Root export module re-exporting all submodules under `namespace Papers.arxiv_2510_10698`.

## Scope & Modeling Notes

- **Zero-`WMMS` edge case**: Before scaling agent costs so that `WMMS_i = w_i`, instances in which some agent `i₀` satisfies `WMMS_{i₀} = 0` are discharged directly by assigning all chores to `i₀` (`exists_isAlphaWMMS_of_wmms_eq_zero`).
- **Exposition clarifications in proofs**: In Section 4 (`main.tex:317,377`), the prose definition of `minp'` writes `smallest index i` and `∑_{j > minp}`, whereas the immediately following analysis (`main.tex:336`) uses the largest `i < minp` with `∑_{i ≤ j < minp} w_j ≥ ∑_{j ≥ minp} w_j`; `MovingKnife.lean` formalizes the intended threshold (`nextMinp`). In Case 1 of Theorem `thm:4agents` (`main.tex:631,643`), deriving Equation `case1eq3` uses the `(√3 + 1) / 2` branch of the minimum in Equation `eq:assum2` rather than the `w_4 / w_3` branch displayed in Equation `eq:assum21`; both branches follow from `eq:assum2` and are proved in `ChoreOblivious.lean`.
- **Non-theorem empirical illustrations**: The concluding random-sampling discussion for `3 ≤ n ≤ 10` (`main.tex:661`) and the illustrative simplex heatmap (`Figure 1`, `main.tex:590–597`, whose image file is not bundled in the arXiv source) are empirical/visual remarks rather than mathematical theorems and are not formalized.
