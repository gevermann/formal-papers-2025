# Variable Aggregation-Based Formulations for Pumped Storage Hydro in Day-Ahead Unit Commitment (`arXiv:2510.07751v1`)

## Formalization Notes

The notes below record two formula discrepancies identified during the formalization of Shaoze Li, Junhao Wu, and Zhibin Deng, *"Variable aggregation-based formulations for pumped storage hydro model in the day-ahead unit commitment problem"* (`arXiv:2510.07751v1`, submitted `2025-10-09`, compiled LaTeX source `PSH_ieee.tex` preceding `\end{document}` at line 820). Both discrepancies admit formal Lean counterexamples under the paper's standing assumptions and straightforward repairs that preserve all equivalence theorems.

---

### 1. Omitted Nonnegativity on Integer Unit-Mode Counts in Equation `(19)` and Linking Coefficient in Equation `(34)`

#### Source Location

- Section 3.1, Equation `(19)` (`\label{eq19}`, `PSH_ieee.tex` lines 313–319), defining the aggregated PSH feasible set $\mathcal{S}'_r$.
- Section 3.2, Equation `(34)` (`\label{eq34}`, `PSH_ieee.tex` lines 561–573), instantiating $\mathcal{S}'_r$ for $n_r = 3$ identical PSH units with parameters from Table 1 and Table 2.

#### Note

1. **Unconstrained sign of $\mathbf{U}_r \in \mathbb{Z}^{3T}$ in Equation `(19)`**:
   Equation `(19)` specifies $\mathbf{U}_r = \{U^{\mathrm{gen}}_{r,t}, U^{\mathrm{pump}}_{r,t}, U^{\mathrm{off}}_{r,t}\}_{t \in \mathcal{T}} \in \mathbb{Z}^{3T}$ without explicit nonnegativity bounds $U^{\mathrm{gen}}_{r,t}, U^{\mathrm{pump}}_{r,t}, U^{\mathrm{off}}_{r,t} \ge 0$.
   - When unit operating intervals have strictly positive width ($\underline{p}^{\mathrm{gen}}_r < \bar{p}^{\mathrm{gen}}_r$ and $\underline{p}^{\mathrm{pump}}_r < \bar{p}^{\mathrm{pump}}_r$, such as `[100, 200]` MW and `[195, 205]` MW in Table 1), the inequalities $\underline{p}^{\mathrm{pump}}_r U^{\mathrm{pump}}_{r,t} \le P^{\mathrm{pump}}_{r,t} \le \bar{p}^{\mathrm{pump}}_r U^{\mathrm{pump}}_{r,t}$ force $U^{\mathrm{pump}}_{r,t} \ge 0$, and $U^{\mathrm{pump}}_{r,t} \le n_r w^{\mathrm{pump}}_{r,t}$ together with $w^{\mathrm{pump}}_{r,t} + w^{\mathrm{gen}}_{r,t} \le 1$ forces $U^{\mathrm{pump}}_{r,t} + U^{\mathrm{gen}}_{r,t} \le n_r$, making $U^{\mathrm{off}}_{r,t} = n_r - U^{\mathrm{gen}}_{r,t} - U^{\mathrm{pump}}_{r,t} \ge 0$ automatic (proved in `Papers.arxiv_2510_07751.table1_isLiteralAggregated_iff_isAggregated`).
   - However, when a fixed-speed pumping unit has $\underline{p}^{\mathrm{pump}}_r = \bar{p}^{\mathrm{pump}}_r$ (or a fixed-output generating unit has $\underline{p}^{\mathrm{gen}}_r = \bar{p}^{\mathrm{gen}}_r$), the interval constraint reduces to $P^{\mathrm{pump}}_{r,t} = \underline{p}^{\mathrm{pump}}_r U^{\mathrm{pump}}_{r,t}$, which is satisfied for negative integers $U^{\mathrm{pump}}_{r,t} < 0$ alongside $U^{\mathrm{pump}}_{r,t} \le n_r w^{\mathrm{pump}}_{r,t}$ ($w^{\mathrm{pump}}_{r,t} = 0$) and $U^{\mathrm{off}}_{r,t} = n_r - U^{\mathrm{gen}}_{r,t} - U^{\mathrm{pump}}_{r,t} > n_r$. Such solutions have negative mode counts and negative pumping power and cannot be recovered from any standard schedule in $\mathcal{S}_r$.

2. **Linking coefficient `4` instead of $n_r = 3$ and omitted $U^{\mathrm{off}}_{r,t} \ge 0$ in Equation `(34)`**:
   For the $3$-unit example in Equation `(34)`, lines 567–568 print
   $$U^{\mathrm{pump}}_{r,t} \le 4 w^{\mathrm{pump}}_{r,t}, \qquad U^{\mathrm{gen}}_{r,t} \le 4 w^{\mathrm{gen}}_{r,t}$$
   with coefficient `4` instead of $n_r = 3$, while still omitting $U^{\mathrm{off}}_{r,t} \ge 0$. Even with the strict-width Table 1 bounds (`[100, 200]` MW and `[195, 205]` MW), setting $U^{\mathrm{pump}}_{r,0} = 4, w^{\mathrm{pump}}_{r,0} = 1, U^{\mathrm{off}}_{r,0} = -1, P^{\mathrm{pump}}_{r,0} = 800$ satisfies every constraint of Equation `(34)` while requiring four active units in a three-unit plant.

#### Formal Lean Counterexamples

- `Papers.arxiv_2510_07751.exists_literalAggregated_not_recoverable` in [CaseStudiesAndErrata.lean](Papers/arxiv_2510_07751/CaseStudiesAndErrata.lean) (and `exists_literalAggregated_not_feasible` in [AggregatedPsh.lean](Papers/arxiv_2510_07751/AggregatedPsh.lean)): constructs a $3$-unit fixed-speed-pumping plant (`pGenMin = 100`, `pGenMax = 200`, `pPumpMin = 200`, `pPumpMax = 200`, `alpha = beta = 0.9`) with Table 2 reservoir bounds over $T = 3$ periods and trajectory $U^{\mathrm{pump}} = (-1, 1, 0)$, $U^{\mathrm{off}} = (4, 2, 3)$, $P^{\mathrm{pump}} = (-200, 200, 0)$, $\mathrm{soc} = (2600, 2600, 2420, 2600)$, proving that it satisfies literal Equation `(19)` (`IsLiteralAggregatedPshFeasible`) yet violates `IsAggregatedPshFeasible` and cannot be the aggregation of any standard schedule in $\mathcal{S}_r$.
- `Papers.arxiv_2510_07751.exists_literalEx34_not_recoverable` in [CaseStudiesAndErrata.lean](Papers/arxiv_2510_07751/CaseStudiesAndErrata.lean): on the exact Table 1 and Table 2 parameters over $T = 3$ periods, constructs $U^{\mathrm{pump}} = (4, 0, 0)$, $U^{\mathrm{gen}} = (0, 4, 0)$, $U^{\mathrm{off}} = (-1, -1, 3)$, $P^{\mathrm{pump}} = (800, 0, 0)$, $P^{\mathrm{gen}} = (0, 800, 0)$, $\mathrm{soc} = (2600, 2600, 3320, 2600)$, proving that it satisfies literal Equation `(34)` (`IsLiteralEx34AggregatedFeasible`) yet is infeasible for $3$ units and unrecoverable from any $3$-unit standard schedule.

#### Amended Statement

Conjoin explicit nonnegativity $U^{\mathrm{gen}}_{r,t}, U^{\mathrm{pump}}_{r,t}, U^{\mathrm{off}}_{r,t} \ge 0$ ($\mathbf{U}_r \in \mathbb{Z}_{\ge 0}^{3T}$) in Equation `(19)` (formalized as `IsAggregatedPshFeasible`), and use coefficient $n_r = 3$ alongside $U^{\mathrm{off}}_{r,t} \ge 0$ in Equation `(34)`. Under this repair, `isAggregatedPshFeasible_iff_exists_standard` and `ucStandard_iff_ucAggregated` hold without restriction on unit operating interval widths.

---

### 2. Misprinted Binary Selectors in the Pumping Upper Bounds of Equation `(35)`

#### Source Location

- Section 3.2, Equation `(35)` (`\label{eq35}`, `PSH_ieee.tex` lines 575–590, specifically lines 580–582), instantiating the presolved formulation $\mathcal{S}''_r$ for $n_r = 3$ identical Table 1 PSH units.

#### Note

For $n_r = 3$ identical Table 1 units, the three active generating intervals $[100, 200]$, $[200, 400]$, and $[300, 600]$ merge into $k'_r = 1$ interval $[100, 600]$ with a single binary indicator $z^{\mathrm{gen}}_{r,t,1}$, whereas the three active pumping intervals $[195, 205]$, $[390, 410]$, and $[585, 615]$ are strictly separated ($k_r = 3$) with binary indicators $z^{\mathrm{pump}}_{r,t,1}, z^{\mathrm{pump}}_{r,t,2}, z^{\mathrm{pump}}_{r,t,3}$.

In Equation `(35)` (`PSH_ieee.tex` lines 580–582), the upper bounds of the three pumping disaggregation constraints are printed with generating selectors $z^{\mathrm{gen}}_{r,t,1}$, $z^{\mathrm{gen}}_{r,t,2}$, and $z^{\mathrm{gen}}_{r,t,3}$ instead of pumping selectors $z^{\mathrm{pump}}_{r,t,1}$, $z^{\mathrm{pump}}_{r,t,2}$, and $z^{\mathrm{pump}}_{r,t,3}$:
$$195 z^{\mathrm{pump}}_{r,t,1} \le X^{\mathrm{pump}}_{r,t,1} \le 205 z^{\mathrm{gen}}_{r,t,1}, \quad 390 z^{\mathrm{pump}}_{r,t,2} \le X^{\mathrm{pump}}_{r,t,2} \le 410 z^{\mathrm{gen}}_{r,t,2}, \quad 585 z^{\mathrm{pump}}_{r,t,3} \le X^{\mathrm{pump}}_{r,t,3} \le 615 z^{\mathrm{gen}}_{r,t,3}.$$
Besides referencing non-existent variables $z^{\mathrm{gen}}_{r,t,2}$ and $z^{\mathrm{gen}}_{r,t,3}$ (since $k'_r = 1$), coupling $X^{\mathrm{pump}}_{r,t,1} \le 205 z^{\mathrm{gen}}_{r,t,1}$ with $z^{\mathrm{gen}}_{r,t,1} = w^{\mathrm{gen}}_{r,t}$ and plant-level mutual exclusivity $w^{\mathrm{pump}}_{r,t} + w^{\mathrm{gen}}_{r,t} \le 1$ prevents the plant from ever entering pumping mode: if $w^{\mathrm{pump}}_{r,t} = 1$, then $w^{\mathrm{gen}}_{r,t} = 0$, forcing $z^{\mathrm{gen}}_{r,t,1} = 0$, $195 z^{\mathrm{pump}}_{r,t,1} \le X^{\mathrm{pump}}_{r,t,1} \le 0$, and hence $z^{\mathrm{pump}}_{r,t,1} = 0$; combined with $z^{\mathrm{pump}}_{r,t,2} = z^{\mathrm{pump}}_{r,t,3} = 0$, this forces $w^{\mathrm{pump}}_{r,t} = \sum_{i=1}^3 z^{\mathrm{pump}}_{r,t,i} = 0$.

#### Formal Lean Counterexample & Proof

- `Papers.arxiv_2510_07751.literalEx35_pumping_impossible` in [CaseStudiesAndErrata.lean](Papers/arxiv_2510_07751/CaseStudiesAndErrata.lean): proves universally over any horizon $T$, reservoir parameters, and initial powers that every solution of literal Equation `(35)` (`IsLiteralEx35PresolvedFeasible`) satisfies `sol.wPump t = 0` for all $t \in \mathrm{Fin}\,T$.

#### Amended Statement

Replace the right-hand-side selectors $z^{\mathrm{gen}}_{r,t,i}$ in lines 580–582 with the pumping selectors $z^{\mathrm{pump}}_{r,t,i}$ ($205 z^{\mathrm{pump}}_{r,t,1}$, $410 z^{\mathrm{pump}}_{r,t,2}$, $615 z^{\mathrm{pump}}_{r,t,3}$), matching general Equation `(27)` (formalized as `IsEx35PresolvedFeasible`). Theorems `exists_ex35_pumping_feasible` and `exists_ex35_pumping_feasible_two_period` in [CaseStudiesAndErrata.lean](Papers/arxiv_2510_07751/CaseStudiesAndErrata.lean) exhibit concrete pumping schedules on the Table 2 reservoir with `sol.wPump 0 = 1` that satisfy `IsEx35PresolvedFeasible` while giving a counterexample to `IsLiteralEx35PresolvedFeasible`.

## Source & Attribution

- **Title**: *Variable aggregation-based formulations for pumped storage hydro model in the day-ahead unit commitment problem*
- **Author(s)**: Shaoze Li, Junhao Wu, Zhibin Deng
- **Copyright**: Copyright © 2025 Shaoze Li, Junhao Wu, Zhibin Deng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07751 (`arXiv:2510.07751v1`, submitted 2025-10-09, compiled LaTeX source `PSH_ieee.tex`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes the mathematical formulations, equivalence theorems, interval-merging algorithm and compactness bounds, illustrative examples, and benchmark unit/reservoir parameters from Li, Wu, and Deng (`arXiv:2510.07751v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Covered analytical and structural content (`PSH_ieee.tex`, Sections 2–3, Tables 1–3, Equations `(1)`–`(44)`, and Appendix)**:
  1. **Standard individual-unit PSH formulation and 3-bin thermal unit commitment (`Section 2` & `Appendix`)**: individual PSH operating bounds, plant-level pumping/generating mutual exclusivity, state-of-charge (SOC) balance recursion, equivalence between tightened SOC constraints (`Equation (8)`) and direct SOC bounds (`Equation (7)`), strict LP relaxation tightening over the weak-SOC LP relaxation, 3-bin thermal generator constraints (`Equation (36)`–`(41)`), quadratic-linear production costs (`Equation (44)`), and system-wide day-ahead unit commitment (`Equation (11)`).
  2. **Aggregated PSH formulation for identical units (`Section 3.1`)**: aggregate mode-count and power projection (`Equation (12)`), aggregated PSH constraints (`Equations (13)`–`(19)` repaired with explicit integer mode-count nonnegativity), constructive individual-unit schedule recovery (`Equations (20)`–`(21)`), exact per-period and horizon-wide symmetry-breaking fiber cardinalities $\prod_{t} \binom{n_r}{U^{\mathrm{pump}}_{r,t} + U^{\mathrm{gen}}_{r,t}}$, and feasible-set and objective-value equivalence for day-ahead unit commitment (`Equation (22)`).
  3. **Presolved PSH formulation via interval merging (`Section 3.2`)**: enumeration of the $2^{n_r} - 1$ active unit operating patterns (`Equation (24)`), characterization of realizable aggregate pumping/generating load sets $\mathcal{P}^{\mathrm{pump}}_r$ and $\mathcal{P}^{\mathrm{gen}}_r$ as unions of closed intervals (`Equations (25)`, `(28)`), greedy interval-merging sweep (`Algorithm 1`) producing a strictly separated chain $l'_1 \le u'_1 < l'_2 \le u'_2 < \dots < l'_{k'} \le u'_{k'}$ (`Proposition 1`), worst-case $2^{n_r} - 1$ bound and linear $k_r \le n_r$ compactness bound when units share a common operating point (`Equation (33)`), exact MILP interval-selector encoding (`Equations (27)`, `(30)`), and feasible-set and objective-value equivalence with standard PSH and day-ahead unit commitment under partial symmetric structure (`Equations (31)`–`(32)`).
  4. **Illustrative 3-unit examples and case-study parameters (`Section 3.2` & `Section 4.2`)**: verified parameter models and merged-interval bounds for `Tables 1–3` and `Equations (34)`–`(35)`, standing-assumption counterexamples and repairs for source formula discrepancies, and a non-degenerate multi-unit, multi-period unit commitment schedule simultaneously feasible in all three formulations.
- **Computational solver benchmarks (`Section 4`, `Tables 4–5`, `Figures 1–2`)**: Gurobi 10.0 wall-clock runtimes and branch-and-bound node counts on external DS1 thermal instances are empirical solver experiments in the source paper; their mathematical mechanisms (symmetry-breaking fiber cardinalities and merged-interval compactness bounds) and the `Table 3` nonidentical PSH unit parameters are proved in Lean, while empirical solver runtimes are not modeled.

## Module Map

- `arxiv-2510.07751.lean`: Top-level umbrella module re-exporting all paper modules.
- [StandardPsh.lean](Papers/arxiv_2510_07751/StandardPsh.lean): Standard individual-unit PSH formulation (`IsStandardPshFeasible`), SOC tightening (`isStandardPshFeasible_iff_weakSoc`, `exists_relaxed_weakSoc_not_tight`), 3-bin thermal unit formulation (`IsThermalUnitFeasible`), and standard unit commitment (`IsStandardUcFeasible`, `ucTotalCost`).
- [AggregatedPsh.lean](Papers/arxiv_2510_07751/AggregatedPsh.lean): Variable-aggregated PSH model (`aggregatePshVars`, `IsAggregatedPshFeasible`), schedule recovery (`exists_standard_of_isAggregatedPshFeasible`), symmetry-breaking fiber cardinalities (`card_periodModeFiber`, `card_scheduleModeFiber`), and UC equivalence (`ucStandard_iff_ucAggregated`, `ucStandard_objImage_eq_ucAggregated`).
- [PresolvedPsh.lean](Papers/arxiv_2510_07751/PresolvedPsh.lean): Active operating modes (`card_activeUnitModes`), greedy interval merging (`mergedPumpIntervals`, `mergedGenIntervals`), common-point linear compactness (`length_mergedPumpIntervals_le_card_of_common_point`, `length_mergedGenIntervals_le_card_of_common_point`), MILP indicator encoding (`PresolvedIntervalConstraint`), and presolved PSH/UC equivalence (`exists_presolved_iff_exists_standard`, `ucStandard_iff_ucPresolved`, `ucStandard_objImage_eq_ucPresolved`), backed by reusable greedy interval merging in `Merge.lean` (`Interval.lean`).
- [CaseStudiesAndErrata.lean](Papers/arxiv_2510_07751/CaseStudiesAndErrata.lean): `Tables 1–3` parameter sets and interval-count bounds, compiling counterexamples and repairs for `Equations (19)`, `(34)`, and `(35)`, and the joint 3-formulation unit commitment witness `exists_nontrivial_uc_feasible_all_three`.
- [`## Formalization Notes`](#formalization-notes): Detailed mathematical analysis and formal Lean verification of the two source formula discrepancies in `arXiv:2510.07751v1`.
