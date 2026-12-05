# Integrated Airline Fleet and Crew Recovery through Local Search (`arXiv:2505.04274`)

Lean 4 formalization of the mathematical model, constraints, directed local search operators, SoftMin candidate selection, and Appendix A tail recovery mixed-integer program from:

> Philip de Bruin, Marjan van den Akker, Kunal Kumar, Lisanne Heuseveldt,  
> *Integrated Airline Fleet and Crew Recovery through Local Search*,  
> `arXiv:2505.04274` (2025), <https://arxiv.org/abs/2505.04274>.

All formalized definitions, theorems, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2505_04274`.

## Formalization Notes

The following formalization notes record two notational discrepancies in Appendix A of Philip de Bruin, Marjan van den Akker, Kunal Kumar, and Lisanne Heuseveldt, *Integrated Airline Fleet and Crew Recovery through Local Search* (`arXiv:2505.04274`, `7_tail_mip.tex`).

### 1. Predecessor/Successor Summation Range in Flow Conservation and Assignment Equations

- **Source location**: `7_tail_mip.tex`, lines 6–10 and Appendix A, Eqs. (4), (7), and (8) (`arXiv:2505.04274`).
- **Note**: Lines 6 and 10 define $V$ as the set of activity nodes ($F$, $M$, and reserve activities) and extend the network $G = (V, A)$ with source and sink nodes $s$ and $t$. While Eqs. (5)–(6) sum over outgoing arcs $(s, f) \in A$ from $s$ and incoming arcs $(f, t) \in A$ into $t$, the inner predecessor and successor summations in Eq. (4) (flow conservation at $f \in V$), Eq. (7) (flight/maintenance assignment), and Eq. (8) (fixed maintenance assignment) write $f' \in V$ rather than summing over all network nodes $V \cup \{s, t\}$. Under the literal $f' \in V$ range, no path starting at $s$ or ending at $t$ can satisfy flow conservation at its first or last activity, and Eq. (7) forces $y_f = 1$ (cancelling every flight) and $y_m = 1$ (contradicting $y_m = 0$ for fixed maintenance).
- **Lean counterexamples**: Formalized in [`Papers/arxiv_2505_04274/TailMIP.lean`](Papers/arxiv_2505_04274/TailMIP.lean) via `LiteralVOnlyFlow` and proved in:
  - `exists_two_flight_chain_literalVOnly_infeasible` (1-tail, 2-flight chain $s \to f_0 \to f_1 \to t$),
  - `exists_maintenance_chain_literalVOnly_infeasible` (1-tail, 1-maintenance chain $s \to m_0 \to t$),
  - `exists_one_flight_literalVOnly_forces_cancel` (1-tail, 1-flight chain $s \to f_0 \to t$ forced to $y_{f_0} = 1$).
- **Formalized statement**: Summing predecessor and successor arcs over the full extended vertex set `Bool ⊕ (F ⊕ M)` (comprising `Scheduling.sourceNode`, `Scheduling.sinkNode`, and `V = F ⊕ M`) in `IsTailMipFlow`, `IsTailMipFlightAssign`, and `IsTailMipMaintenance` (`Papers/arxiv_2505_04274/TailMIP.lean`), which restores exact equivalence with tail-only schedules (`tailMip_extract_chains_and_tail_feasibility` and `tailMipFeasible_of_tailSchedule` in [`Papers/arxiv_2505_04274/TailMIPChains.lean`](Papers/arxiv_2505_04274/TailMIPChains.lean)).

### 2. Unbound Tail Index $r$ in Fixed Maintenance Constraint Eq. (8)

- **Source location**: `7_tail_mip.tex`, lines 47–54 and Appendix A, Eq. (8) (`arXiv:2505.04274`).
- **Note**: Line 47 denotes the assigned tail of maintenance activity $m \in M$ by $t \in T$ (colliding with the sink node $t$ introduced on line 10), line 48 refers to tail $r$, and Eq. (8) writes $\sum_{f' \in V, (f', m) \in A} x_{f'm, r} = 1 \;\forall m \in M$ without binding $r$ to the prescribed tail $m_t$. If $r$ is read as universally quantified over all $r \in T$, then whenever $\lvert T \rvert \ge 2$ and $\lvert M \rvert \ge 1$, summing over $r \in T$ yields total incoming flow $\lvert T \rvert \ge 2$ into $m$, contradicting Eq. (7) ($y_m + \sum_{r \in T} \sum_u x_{um, r} = 1$ with $y_m = 0$).
- **Lean counterexample**: Formalized in [`Papers/arxiv_2505_04274/TailMIP.lean`](Papers/arxiv_2505_04274/TailMIP.lean) via `LiteralEq8Unbound` and proved in `exists_literalEq8Unbound_infeasible` (2-tail, 1-maintenance instance).
- **Formalized statement**: Binding `r = (inst.maint m).tail` in the third conjunct of `IsTailMipMaintenance` (`Papers/arxiv_2505_04274/TailMIP.lean`).

## Source & Attribution

- **Title**: *Integrated Airline Fleet and Crew Recovery through Local Search*
- **Author(s)**: Philip de Bruin, Marjan van den Akker, Kunal Kumar, Lisanne Heuseveldt
- **Acknowledgements (Source Paper)**: Marc Paelinck (acknowledged in `main.tex` for sharing knowledge and insights on crew scheduling).
- **Copyright**: Copyright © 2025 Philip de Bruin, Marjan van den Akker, Kunal Kumar, Lisanne Heuseveldt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.04274 (`arXiv:2505.04274`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source preprint introduces an integrated airline fleet and crew disruption recovery model (Section 3), a directed simulated annealing local search algorithm with rotation-based neighbour operators and SoftMin candidate selection (Section 4), an empirical benchmark study on KLM European network instances (Section 5), and a connection-network mixed-integer programming (MIP) formulation for tail-only recovery (Appendix A).

This formalization covers the mathematical definitions, feasibility constraints, objective functionals, structural invariance theorems, exactness/sharpness results, and constructive separating examples across Sections 3–5 and Appendix A under standard Lean axioms; Section 5's empirical runtime and KPI tables on proprietary KLM network instances are outside the scope of formal proof.

## Module Structure

| Module | Source Section | Summary of Formalized Content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2505_04274/Defs.lean`](Papers/arxiv_2505_04274/Defs.lean) | Section 3 (Eq. (1), Fig. 1), Section 5.3 | Domain types (`FlightInfo`, `TailInfo`, `CrewInfo`, `MaintenanceInfo`, `PaxConnectionInfo`, `RecoveryInstance`, `RecoverySchedule`), operational and Non-Performance Cost functionals (`totalCost`, `nonPerformanceCost`, `totalCost_eq_operational_add_npc`), punctuality delay cost (`punctualityDelayCost_monotone`), swap-penalized cost (`swapPenalizedCost`), and the 8-flight, 2-aircraft, 3-crew reference schedule (`klmFigure1Instance`, `klmFigure1Schedule`). |
| [`Papers/arxiv_2505_04274/ProblemModel.lean`](Papers/arxiv_2505_04274/ProblemModel.lean) | Section 3 (`(C1)`–`(C7)`), Section 4 (lines 11–15) | Operational constraints `(C1)`–`(C7)` (`NoOverlap`, `RestAndDutyCompliant`, `CrewCertified`, `AircraftAuthorized`, `MaintenanceFixed`, `CompleteAssignment`, `LocationConsistent`), linear violation penalties (`totalOverlapViolation`, `dutyRestViolation`) with exactness equivalences, Figure 1 feasibility (`klmFigure1Schedule_isFeasible`), Figure 2 overlap (`klmFigure1DelayedSchedule_overlap`), and the delay cost non-monotonicity theorem (`exists_feasible_larger_delay_strictly_cheaper`). |
| [`Papers/arxiv_2505_04274/LocalSearch.lean`](Papers/arxiv_2505_04274/LocalSearch.lean) | Section 4 (Alg. 1, Table 1, Eq. (2)), Section 5.2 | Simulated annealing acceptance probability (`saAcceptProb`) and temperature/cost monotonicity, relaxed penalized objective (`penalizedCost_eq_totalCost_iff`), directed issue detection (`hasIssue`, `not_hasIssue_of_feasible`) and Table 1 operator lookup (`allowedNeighbours`), hub rotations (`IsHubRotation`, `IsHubRoundTrip`) and neighbour operators (`swapTailRotations`, `swapBothRotations`, `moveTailRotation`) preserving `(C7)` and cross-type `(C3)`, Figure 2 extended swap recovery (`klmFigure1_extendedSwap_isFeasible`), SoftMin candidate distribution (`softMinProb`, `sum_softMinProb_eq_one`, `softMinProb_lt_iff`), and the naive-vs-integrated separation theorem (`exists_disruption_naive_infeasible_localSearch_feasible`). |
| [`Papers/arxiv_2505_04274/TailMIP.lean`](Papers/arxiv_2505_04274/TailMIP.lean) | Appendix A (Eqs. (3)–(12)) | Connection-network tail recovery MIP objective (`tailMipObjective_eq_totalCost`) and constraints (`IsTailMipFlow`, `IsTailMipFlightAssign`, `IsTailMipMaintenance`, `IsTailMipTurnaroundBigM`, `IsTailMipPaxBigM`, `IsTailMipFeasible`), turnaround Big-$M$ exactness and sharp threshold witness (`exists_tailMipTurnaroundBigM_sharp`), passenger connection Big-$M$ optimality (`tailMipPaxBigM_optimal_zero_when_unbroken`), and counterexamples for the literal $V$-only summation and unbound tail quantifier in Eqs. (4), (7), and (8). |
| [`Papers/arxiv_2505_04274/TailMIPChains.lean`](Papers/arxiv_2505_04274/TailMIPChains.lean) | Appendix A (`7_tail_mip.tex`) | Canonical airport-continuity connection network (`tailMipConnectionArcs`), forward chain extraction from unit flows (`tailMip_extract_chains_and_tail_feasibility`), converse schedule-to-MIP equivalence (`tailMipFeasible_connectionArcs_of_tailSchedule`), and KLM Figure 1 tail MIP feasibility (`klmFigure1Schedule_isTailMipFeasible`). |
| [`Papers/arxiv_2505_04274.lean`](Papers/arxiv_2505_04274/) | All | Public umbrella module re-exporting `Defs`, `ProblemModel`, `LocalSearch`, `TailMIP`, and `TailMIPChains`. |

## Source Notes

Two minor notational discrepancies in Appendix A (`7_tail_mip.tex`, `arXiv:2505.04274`) regarding predecessor/successor summation ranges and maintenance tail binding in Eqs. (4), (7), and (8) are documented with formal counterexamples and amended formulations in `## Formalization Notes`.
