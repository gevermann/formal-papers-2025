# Dynamic Less-Than-Truckload Transportation Planning in Hyperconnected Hub Networks with Multi-Carrier Operations (`arXiv:2506.10290`)

Lean 4 formalization of the mathematical model, structural network properties, operational scenario hierarchy, and numerical table checks from Section 3 and Section 4 of Tiankuo Zhang, Jingze Li, and Benoit Montreuil, *Dynamic Less-Than-Truckload Transportation Planning in Hyperconnected Hub Networks with Multi-Carrier Operations*.

## Formalization Notes

Compiled source audited: `paper__1_.tex` (Tiankuo Zhang, Jingze Li, and Benoit Montreuil, *Dynamic Less-Than-Truckload Transportation Planning in Hyperconnected Hub Networks with Multi-Carrier Operations*, `arXiv:2506.10290`, lines 1–176 up to `\end{document}`; note that `arxiv_metadata.json` is not present in the staged source directory, so no `vN` revision suffix is recorded locally).

Two statement discrepancies appear in the printed formulation of Section 3 (`lines 70 and 72`) relative to the paper's definitions and modeling intent (`lines 50–61`). Both are proved with compiling Lean counterexamples on admissible instances in [`MultiCarrierModel.lean`](Papers/arxiv_2506_10290/MultiCarrierModel.lean).

### 1. Terminal Truck Bound Uses $\mathcal{H}^+(n, T)$ Instead of $\mathcal{H}^-(n, T)$ (Equation (5), line 72)

- **Source location**: `paper__1_.tex`, line 72 (Equation (5)).
- **Printed statement**:
  $$\sum_{a \in \mathcal{A}^-(n, T) \cup \mathcal{H}^+(n, T)} Y_{sa} \ge m_{sn}^T, \quad \forall s \in \mathcal{S},\, n \in \mathcal{N}.$$
- **Note**: By definition of the time-expanded network (`line 50`), holding arcs connect $(n, t)$ to $(n, t + 1)$ inside $\mathcal{N} = \mathcal{N}^P \times \{0, 1, \dots, T\}$. At the final planning instant $t = T$, $(n, T + 1) \notin \mathcal{N}$, so the outgoing holding arc set $\mathcal{H}^+(n, T)$ is identically empty (`HyperconnectedLTL.holdingOutArcs_horizon_eq_empty` in [`TimeExpandedNetwork.lean`](Papers/arxiv_2506_10290/TimeExpandedNetwork.lean)). Consequently, the literal constraint (`HyperconnectedLTL.IsFinalFleetBoundedLiteral`) omits trucks already at hub $n$ prior to $T$ and remaining there via $\mathcal{H}^-(n, T)$ (`HyperconnectedLTL.isFinalFleetBoundedLiteral_iff_no_holding`), requiring all $m_{sn}^T$ trucks to arrive on moving arcs $\mathcal{A}^-(n, T)$ at the exact final instant $T$. (Note also that Equations (4)–(6) index $n \in \mathcal{N}$ vs physical hubs $n \in \mathcal{N}^P$ from line 59.)
- **Compiling counterexample**: `HyperconnectedLTL.erratum1_holding_at_horizon_counterexample` constructs an admissible 2-hub instance `erratum1Problem` ($T = 2$, single carrier with $1$ truck initially at hub $0$, $m_{0,1}^T = 1$, and commodity $0$ due at $(1, 1)$) together with schedule `erratum1Schedule` (moving the truck and commodity along $((0, 0), (1, 1))$ and holding the truck along $((1, 1), (1, 2))$). This schedule satisfies the repaired feasibility predicate `IsFeasibleSchedule`, violates `IsFinalFleetBoundedLiteral`, and in fact **no** schedule satisfies `IsFeasibleScheduleLiteral` on `erratum1Problem`.
- **Formalized statement**: Replace $\mathcal{H}^+(n, T)$ by $\mathcal{H}^-(n, T)$ over physical hubs $n \in \mathcal{N}^P$ (`HyperconnectedLTL.IsFinalFleetBounded`):
  $$\sum_{a \in \mathcal{A}^-(n, T) \cup \mathcal{H}^-(n, T)} Y_{sa} \ge m_{sn}^T, \quad \forall s \in \mathcal{S},\, n \in \mathcal{N}^P.$$

### 2. Capacity Constraint Omits Commodity Volume $v_k$ (Equation (3), line 70)

- **Source location**: `paper__1_.tex`, line 70 (Equation (3)).
- **Printed statement**:
  $$\sum_{k \in \mathcal{K}} X_{ka} \le \sum_{s \in \mathcal{S}} v^{\max} Y_{sa}, \quad \forall a \in \mathcal{A}.$$
- **Note**: Line 59 defines $v_k$ as the volume of commodity $k$ and $v^{\max}$ as the uniform truck volume capacity. Because $X_{ka} \in \{0, 1\}$ is binary (`line 61`), the printed left-hand side $\sum_{k \in \mathcal{K}} X_{ka}$ counts the number of commodities on arc $a$ rather than their aggregate volume $\sum_{k \in \mathcal{K}} v_k X_{ka}$, leaving $v_k$ unused in Equations (1)–(6). The literal and volume-weighted constraints agree when every commodity has unit volume (`HyperconnectedLTL.isArcCapacityFeasible_iff_literal_of_unit_volume`), and diverge in both directions otherwise.
- **Compiling counterexamples**:
  - *Overloading* (`HyperconnectedLTL.erratum2_overloading_counterexample`): On `erratum2OverloadProblem` (two strictly less-than-truckload commodities with $v_0 = v_1 = 2 < 3 = v^{\max}$), consolidating both on a single truck (`erratum2OverloadSchedule`) satisfies `IsArcCapacityFeasibleLiteral` and every other literal constraint ($1 + 1 = 2 \le 3$) while overloading the truck ($2 + 2 = 4 \not\le 3$, violating `IsArcCapacityFeasible`).
  - *Underpacking* (`HyperconnectedLTL.erratum2_underpacking_counterexample`): On `erratum2UnderpackProblem` (two commodities with $v_0 = v_1 = 1/2$ and $v^{\max} = 1$), consolidating both on one truck (`erratum2UnderpackSchedule`) satisfies the repaired `IsFeasibleSchedule` ($1/2 + 1/2 = 1 \le 1$) yet violates `IsArcCapacityFeasibleLiteral` ($1 + 1 = 2 \not\le 1$).
- **Formalized statement**: Include $v_k$ on the left-hand side (`HyperconnectedLTL.IsArcCapacityFeasible`):
  $$\sum_{k \in \mathcal{K}} v_k X_{ka} \le \sum_{s \in \mathcal{S}} v^{\max} Y_{sa}, \quad \forall a \in \mathcal{A}.$$

### Formalization Note on Section 4 Prose Rounding (Line 97)

- Section 4 (`line 97`) describes Scenario 2 vs Scenario 1 total trip hour reduction (`411` vs `581`) as `30%` and total emission reduction (`406.17` vs `430.77`) as `5%`. In exact arithmetic (`table1_percentage_summary` in [`ScenariosAndCaseStudy.lean`](Papers/arxiv_2506_10290/ScenariosAndCaseStudy.lean)), $1 - 411/581 \approx 29.26\%$ and $1 - 406.17/430.77 \approx 5.71\%$; all nine `Average Trip Hour` table entries agree with `Total Hours / Total Trips` within $0.0036 < 0.005$ (`table1_totals_and_avg_check`). Because these prose percentages sit within $1\%$ (`< 1/100`) as informal summary rounding rather than false mathematical claims, no formalization note is filed for Table 1.

## Source & Attribution

- **Title**: *Dynamic Less-Than-Truckload Transportation Planning in Hyperconnected Hub Networks with Multi-Carrier Operations*
- **Authors**: Tiankuo Zhang, Jingze Li, Benoit Montreuil
- **Copyright**: Copyright © 2025 the author(s), retained under the source Creative Commons license (no separate publisher copyright line appears in `paper__1_.tex`, which states Proceedings of the IISE Annual Conference & Expo 2025).
- **Source**: [arXiv:2506.10290](https://arxiv.org/abs/2506.10290) (`math.OC`, publication date `2025-06-12`; staged at `paper__1_.tex`, lines 1–176 up to `\end{document}`). Because `arxiv_metadata.json` is not present in the staged source directory, no `vN` revision suffix is recorded locally.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The underlying source paper is licensed as-is without representations or warranties of any kind (see Section 5 of the [CC BY 4.0 legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), and this formalization is provided on the same basis.
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint. Mathematical statements and proofs have been translated into Lean 4, and the two typographical discrepancies documented in `## Formalization Notes` have been repaired in the main model predicate while preserving the literal printed equations for comparison. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Scope Boundary

- **Formalized**: Complete Section 3 time-expanded hub network definition (`lines 50–58`), Figure 1 verification, Section 3 optimization formulation (`lines 59–74`, Equations (1)–(6)), directed acyclicity and topological ordering, arc-flow cut conservation, fleet conservation and unit-time hub inventory trajectory bridge, Section 4 scenario hierarchy (`Scenarios 1–3`, `line 85`), Hours-of-Service round-trip bound (`line 85`), strict scenario separation witnesses (`S1 ⊊ S2 ⊊ S3`), and exact rational arithmetic verification of Table 1 (`lines 97–119`).
- **Not reconstructed from external raw inputs**: The eastern U.S. simulation case study (`18` hubs, `120` arcs, `82` FAF commodity requests, ATRI/Uber Freight cost rates, Environmental Defense Fund ton-mile emission parameters, and the underlying hub coordinates for Figures 2–4) is described qualitatively without raw numerical tables or figure asset files in the staged source directory. Accordingly, Table 1's reported KPIs and cited percentages are formalized and verified directly as exact rational data (`CaseStudyScenario`, `CaseStudyCarrier`, `table1Cost`, `table1Hours`, `table1Trips`, `table1AvgTripHour`, `table1Emission`), rather than re-computed by solving the empirical instance from external datasets.

## Module Overview

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [`arxiv-2506.10290.lean`](Papers/arxiv_2506_10290/) | Umbrella module | Re-exports all three sub-modules |
| [`TimeExpandedNetwork.lean`](Papers/arxiv_2506_10290/TimeExpandedNetwork.lean) | Section 3 (`lines 50–58`), Figure 1 | `HyperconnectedLTL.PhysicalNetwork`, `HyperconnectedLTL.IsWellFormedPhysicalNetwork`, `HyperconnectedLTL.timedNodes`, `HyperconnectedLTL.movingArcs`, `HyperconnectedLTL.holdingArcs`, `HyperconnectedLTL.timedArcs`, `HyperconnectedLTL.holdingOutArcs_horizon_eq_empty`, `HyperconnectedLTL.isAcyclic_timeExpandedDigraph`, `HyperconnectedLTL.exists_linearOrder_timeExpandedDigraph`, `HyperconnectedLTL.sum_timedDivergence_eq_zero`, `HyperconnectedLTL.sum_timedDivergence_subset_eq`, `HyperconnectedLTL.fig1Network`, `HyperconnectedLTL.card_timedNodes_fig1Network`, `HyperconnectedLTL.card_timedArcs_fig1Network` |
| [`MultiCarrierModel.lean`](Papers/arxiv_2506_10290/MultiCarrierModel.lean) | Section 3 (`lines 59–74`), Equations (1)–(6) | `HyperconnectedLTL.LTLProblem`, `HyperconnectedLTL.IsAdmissibleLTLProblem`, `HyperconnectedLTL.LTLSchedule`, `HyperconnectedLTL.totalCost`, `HyperconnectedLTL.IsCommodityFlowConserved`, `HyperconnectedLTL.IsArcCapacityFeasible`, `HyperconnectedLTL.IsInitialFleetMatched`, `HyperconnectedLTL.IsFinalFleetBounded`, `HyperconnectedLTL.IsTruckFlowConserved`, `HyperconnectedLTL.IsFeasibleSchedule`, `HyperconnectedLTL.IsOptimalSchedule`, `HyperconnectedLTL.cut_flow_commodity_eq_one`, `HyperconnectedLTL.sum_finalTrucks_eq_sum_initTrucks`, `HyperconnectedLTL.sum_minFinalTrucks_le_sum_initTrucks`, `HyperconnectedLTL.isInventoryTrajectory_hubTruckInventory`, `HyperconnectedLTL.erratum1_holding_at_horizon_counterexample`, `HyperconnectedLTL.erratum2_overloading_counterexample`, `HyperconnectedLTL.erratum2_underpacking_counterexample`, `HyperconnectedLTL.exists_isOptimalSchedule_fig1Network` |
| [`ScenariosAndCaseStudy.lean`](Papers/arxiv_2506_10290/ScenariosAndCaseStudy.lean) | Section 4 (`lines 76–126`), Table 1 | `HyperconnectedLTL.IsCarrierRestrictedArc`, `HyperconnectedLTL.IsGatewayCrossRegionalArc`, `HyperconnectedLTL.IsDirectOriginRelaySchedule`, `HyperconnectedLTL.IsScenario1Feasible`, `HyperconnectedLTL.IsScenario2Feasible`, `HyperconnectedLTL.IsScenario3Feasible`, `HyperconnectedLTL.isScenario2Feasible_of_isScenario1Feasible`, `HyperconnectedLTL.isScenario3Feasible_of_isScenario2Feasible`, `HyperconnectedLTL.totalCost_le_of_isOptimalScenario2Schedule_of_isScenario1Feasible`, `HyperconnectedLTL.totalCost_le_of_isOptimalScenario3Schedule_of_isScenario2Feasible`, `HyperconnectedLTL.hoS_roundTrip_lt_eleven`, `HyperconnectedLTL.exists_scenario2_not_scenario1_fin3`, `HyperconnectedLTL.exists_scenario3_not_scenario2_fin4`, `HyperconnectedLTL.table1_totals_and_avg_check`, `HyperconnectedLTL.table1_percentage_summary`, `HyperconnectedLTL.table1_carrier_monotonicity` |
