# Urgent Samples in Clinical Laboratories: Stochastic Batching to Minimize Patient Turnaround Time

Lean 4 formalization of:

> Antonin Novak, Andrzej Gnatowski, and Premysl Sucha,
> *Urgent Samples in Clinical Laboratories: Stochastic Batching to Minimize Patient Turnaround Time*,
> `arXiv:2512.06820v2`, *Health Care Management Science* **29**, 16 (2026),
> DOI `10.1007/s10729-026-09756-8`.

All declarations live in `namespace Papers.arxiv_2512_06820` and are checked under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero unproved placeholders and zero
external axioms or open conjectures. The formalized source is the staged LaTeX manuscript
`main_arxiv.tex`
(`arXiv:2512.06820v2`).

## Source & Attribution

- **Title**: *Urgent Samples in Clinical Laboratories: Stochastic Batching to Minimize Patient Turnaround Time*
- **Author(s)**: Antonin Novak, Andrzej Gnatowski, Premysl Sucha
- **Copyright**: Copyright © 2026 Antonin Novak, Andrzej Gnatowski, Premysl Sucha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06820 (`arXiv:2512.06820v2`); DOI: https://doi.org/10.1007/s10729-026-09756-8; Health Care Manag Sci 29, 16 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

**Formalized:**
- Core domain model: three-tier urgency order (`routine < statim < vital`), sample lifecycle
  timings (`arrival`, `completion`, `patientTAT`, `labTAT`, `waitTime`), parallel analyzer
  method estimation, Beckman Coulter DxA 5000 parameters (`N = 56`, `δ = 900` s), and 24-hour
  constants (Section 3, Table 1).
- Deterministic timing identities (Figure 2.1), virtual due-date tardiness reduction at `β = 0`
  (Section 5.3), fixed-schedule waiting bound (`< δ`, Section 5.5), the exact
  five-sample Figure 3.2 comparison (`720` s vs. `2520` s buffer wait), and day-by-day
  decoupling theorems for total and maximum patient TAT (Section 5.4).
- Discrete-event simulation (DES) control actions (Section 4.1, Figure 4.1), priority-FIFO batch
  filling with size and no-inversion optimality, the threshold-based (`2` min / `4` min,
  Section 4.2) and look-ahead `(a)–(c)` (Section 4.3) dispatch policies, and the analytical failure
  witnesses from Figures 4.2 and 4.3 including bimodal transport uncertainty (`q > 3 / 7`).
- Continuous piecewise-linear empirical CDF interpolation bridged to `StieltjesFunction ℝ` and its
  induced Borel probability measure on `ℝ`, instantiated on the 43-knot `ortjip` empirical ward data
  (Figure 4.4, `cdf_ortjip.txt`), together with the two-batch stochastic MIQP Equations
  `(4.1)–(4.24)` (Section 4.4), unconditional feasibility, DES controller coupling, a
  waiting-vs-dispatch witness on `ortjip`, and a counterexample witness for Equation `(4.15)`.
- Offline perfect-knowledge MILP Equations `(A.1)–(A.8)` (Appendix A.1) bidirectional schedule
  equivalence at `B = |J|`, counterexamples for the printed `B = min(|J|, ⌊86400 / δ⌋)` batch bound
  (`Fin 5377` and `Fin 97`), exactness of the three-stage hierarchical schema (Section 4.5,
  Algorithm 1), and global lexicographic verification of the Table 6 / Figure A.1 solutions
  (Appendix A.3).
- Repaired minimax-TAT binary-search algorithm (Appendix A.2, Algorithm 2, Equation `(A.9)`) backed
  by Condotta's feasibility algorithm, `O(|ι|² · log₂ UB)` Condotta-step complexity, `≤ 1` s and
  exact integer-timing minimax optimality, exact Table 6 `d'_j` verification, and constructive
  counterexamples for all four statement discrepancies in the printed pseudocode.

**Outside formal proof scope:**
- Empirical benchmarks over the 100-month enriched university-hospital dataset, kernel density
  estimation fits, and Julia 1.11.5 / ConcurrentSim / Gurobi 11 runtime figures (Section 5,
  Tables 3–5, Figures 5.1–5.5).
- Qualitative clinical motivation, literature survey, managerial insights, and future research
  discussion (Sections 1, 2, 5.6, 6, and 7).

## Module Overview

All public declarations are exported in `namespace Papers.arxiv_2512_06820`:

| Source section(s) | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 3, Table 1, Sections 4.1 & 4.4, Appendix A | [`Defs.lean`](Papers/arxiv_2512_06820/Defs.lean) | `Priority`, `LabSample`, `dxA5000Spec`, `DESState`, `DispatchAction`, `PiecewiseLinearCdf`, `StochasticMIQPVars`, `OfflineMILPVars` |
| Section 3, Figures 2.1 & 3.2, Sections 5.3–5.5 | [`ProblemStatement.lean`](Papers/arxiv_2512_06820/ProblemStatement.lean) | `patientTAT_eq_decomp`, `sampleTardiness_zero_eq_patientTAT`, `fixedGridNext_mem_Ico`, `fixedScheduleExWitness`, `multiday_sum_decoupling`, `multiday_max_decoupling`, `multiday_decoupling_witness` |
| Sections 4.1–4.3, Figures 4.1–4.3 | [`OnlinePolicies.lean`](Papers/arxiv_2512_06820/OnlinePolicies.lean) | `selectPriorityFifoBatch`, `selectPriorityFifoBatch_no_inversion`, `thresholdStep`, `lookAheadStep`, `thresholdEarlyLaunchWitness`, `centrifugeLateBimodalWitness` |
| Section 4.4, Figure 4.4, Equations `(4.1)–(4.24)`, `cdf_ortjip.txt` | [`StochasticMIQP.lean`](Papers/arxiv_2512_06820/StochasticMIQP.lean) | `evalPiecewiseLinearCdf`, `stieltjes_evalPiecewiseLinearCdf`, `isProbabilityMeasure_evalPiecewiseLinearCdf`, `ortjipCdfMinutes`, `ortjipCdfSeconds`, `IsStochasticMIQPFeasible`, `exists_isStochasticMIQPFeasible`, `miqpOnlineAction`, `stochasticMIQP_ortjip_wait_witness`, `stochasticMIQP_softDeadlineSum_counterexample` |
| Section 4.5, Algorithm 1, Appendix A.1, Equations `(A.1)–(A.8)`, Appendix A.3 (Table 6, Figure A.1) | [`OfflineMILP.lean`](Papers/arxiv_2512_06820/OfflineMILP.lean) | `IsOfflineMILPFeasible`, `IsOfflineMILPFeasible.toSampleSchedule`, `IsSampleScheduleFeasible.toOfflineMILPVars`, `offlineMILP_batchBound_infeasible`, `offlineMILP_batchBound_suboptimal`, `isFrozenExtensionFeasible_iff_of_minTotalTAT`, `hierarchical_three_stage_exactness`, `table6_vital_both_optimal`, `table6_hierarchical_solutions_verified`, `table6Sol1_lexicographically_optimal` |
| Appendix A.2, Algorithm 2, Equation `(A.9)`, Appendix A.3 (Table 6) | [`MaxTATAlgorithm.lean`](Papers/arxiv_2512_06820/MaxTATAlgorithm.lean) | `initDeadline`, `repairedMaxTatDeadline`, `isDeadlineFeasible_repairedMaxTatDeadline_iff`, `repairedInitUB`, `condottaMaxTatSearch`, `condottaMaxTatTotalCondottaSteps_le`, `condottaMaxTatSearch_spec`, `condottaMaxTatSearch_exact_of_int`, `table6_maxTAT_deadlines_verified` |
| Appendix A.2, Algorithm 2, Equation `(A.9)` discrepancy witnesses | [`MaxTATErrata.lean`](Papers/arxiv_2512_06820/MaxTATErrata.lean) | `printedMaxTatDeadline`, `printedClampedMaxTatDeadline`, `printedInitUB`, `printedBinarySearchLoop`, `alg2_binarySearchDirection_counterexample`, `alg2_missingDelta_counterexample`, `alg2_prevStageClamping_counterexample`, `alg2_upperBound_counterexample` |

## Formalization Notes

Six repairable statement discrepancies between the printed formulations in
`main_arxiv.tex` (`arXiv:2512.06820v2`, compiled through
`\end{document}` at line 1721) and the intended optimization models and algorithms are formalized
with constructive counterexamples on genuine `LabSample` records, `dxA5000Spec` (`N = 56`,
`δ = 900` s), and `ortjipCdfSeconds`, alongside their repaired formulations and downstream proofs:

1. **Stochastic MIQP transiting soft-deadline constraint sums over all `\overline{V_t}`**
   (`main_arxiv.tex:848`, Section 4.4, Equation `(4.15)`, `arXiv:2512.06820v2`).
   The printed inequality writes an inner sum `\sum_{j \in \overline{V_t}}` inside the per-sample
   constraint `\forall j \in \overline{V_t}`, summing the expected completion times of all
   transiting vital samples rather than only sample `j`. The counterexample
   `Papers.arxiv_2512_06820.stochasticMIQP_softDeadlineSum_counterexample` (in
   [`StochasticMIQP.lean`](Papers/arxiv_2512_06820/StochasticMIQP.lean)) constructs a nonempty available vital set `V_t`
   and two strictly transiting vital samples governed by `ortjipCdfSeconds` under `dxA5000Spec`
   with `t = 3839`, `sb0 = 0`, and `D = 5100`, showing that a zero-slack feasible solution under
   the repaired per-sample constraint `Papers.arxiv_2512_06820.IsStochasticMIQPFeasible` is
   infeasible under the literal double-sum predicate
   `Papers.arxiv_2512_06820.IsPrintedStochasticMIQPFeasible`, which inflates the MIQP objective
   by at least `9956 * M` for every `M > 0`.

2. **Offline MILP batch-count bound `|\mathcal{B}| = \min\{|\mathcal{J}|, \lfloor 86400 / \delta \rfloor\}`**
   (`main_arxiv.tex:1476-1479`, Appendix A.1, `arXiv:2512.06820v2`).
   Even when all samples arrive within `[0, 86400)`, capping the batch count at
   `\lfloor 86400 / \delta \rfloor = 96` (for `δ = 900` s on `dxA5000Spec`) can cause both
   infeasibility and strict suboptimality:
   - `Papers.arxiv_2512_06820.offlineMILP_batchBound_infeasible` ([`OfflineMILP.lean`](Papers/arxiv_2512_06820/OfflineMILP.lean))
     exhibits `5377 = 96 * 56 + 1` regular daily samples arriving at `t = 0` that are feasible at
     `B = 5377` but strictly infeasible at `printedMaxBatches = 96` for every Big-`M`.
   - `Papers.arxiv_2512_06820.offlineMILP_batchBound_suboptimal` ([`OfflineMILP.lean`](Papers/arxiv_2512_06820/OfflineMILP.lean))
     exhibits `97` regular daily samples arriving in `[0, 86400)` whose `B = 97` optimum improves
     on every feasible `96`-batch MILP solution by at least `898` s.
   Setting `B = |\mathcal{J}|` yields an exact bidirectional equivalence between
   `Papers.arxiv_2512_06820.IsOfflineMILPFeasible` and
   `Papers.arxiv_2512_06820.IsSampleScheduleFeasible` via
   `Papers.arxiv_2512_06820.IsOfflineMILPFeasible.toSampleSchedule` and
   `Papers.arxiv_2512_06820.IsSampleScheduleFeasible.toOfflineMILPVars`.

3. **Algorithm 2 binary-search update branches are reversed**
   (`main_arxiv.tex:1529-1533`, Appendix A.2, Algorithm 2, `arXiv:2512.06820v2`).
   Minimizing `c` over a monotone feasibility predicate requires `UB ← c` when feasible and
   `LB ← c + 1` when infeasible; the printed branches move in the opposite direction.
   `Papers.arxiv_2512_06820.alg2_binarySearchDirection_counterexample`
   ([`MaxTATErrata.lean`](Papers/arxiv_2512_06820/MaxTATErrata.lean)) shows that the printed loop
   `Papers.arxiv_2512_06820.printedBinarySearchLoop` terminates at an infeasible `c ≤ 43350` on
   `Fin 2801` (true optimum `46200` s) and diverges upward to `86400` s on `Fin 57` (true optimum
   `2100` s). The repaired search `Papers.arxiv_2512_06820.condottaMaxTatSearch` delegates to
   `Scheduling.binarySearchMin` and is verified in
   `Papers.arxiv_2512_06820.condottaMaxTatSearch_spec` and
   `Papers.arxiv_2512_06820.condottaMaxTatSearch_exact_of_int`.

4. **Algorithm 2 deadline formula and Equation `(A.9)` omit `+ δ`**
   (`main_arxiv.tex:1527`, `main_arxiv.tex:1537`, `main_arxiv.tex:1552`, `main_arxiv.tex:1571-1588`,
   Appendix A.2, Algorithm 2, Equation `(A.9)`, `arXiv:2512.06820v2`).
   Since `\mathrm{TAT}_j = \hat{\tau}_j + \omega_j + \delta + p_j`, enforcing `\mathrm{TAT}_j \le c`
   requires subtracting `\delta + p_j + \hat{\tau}_j` rather than `p_j + \hat{\tau}_j` (the Table 6
   values at `main_arxiv.tex:1620-1625` already reflect the `+\delta` subtraction, as verified in
   `Papers.arxiv_2512_06820.table6_maxTAT_deadlines_verified`).
   `Papers.arxiv_2512_06820.alg2_missingDelta_counterexample`
   ([`MaxTATErrata.lean`](Papers/arxiv_2512_06820/MaxTATErrata.lean)) shows that on `Fin 57` at `c = 1200`,
   `Papers.arxiv_2512_06820.printedMaxTatDeadline` accepts a 2-batch schedule whose true maximum
   patient TAT is `≥ 2100 > 1200`, whereas the repaired deadline
   `Papers.arxiv_2512_06820.repairedMaxTatDeadline` rejects `c = 1200`.

5. **Algorithm 2 loop clamps previous-stage samples `j \in \mathcal{P}`**
   (`main_arxiv.tex:1526-1528`, `main_arxiv.tex:1536-1538`, Appendix A.2, Algorithm 2,
   `arXiv:2512.06820v2`).
   Applying the threshold clamp across all `j \in \mathcal{J}` rather than only newly scheduled
   samples `j \in \mathcal{J} \setminus \mathcal{P}` contradicts the accompanying prose
   (`main_arxiv.tex:1546-1547`) and Table 6 (`main_arxiv.tex:1620-1625`), and can make feasible
   extensions infeasible. `Papers.arxiv_2512_06820.alg2_prevStageClamping_counterexample`
   ([`MaxTATErrata.lean`](Papers/arxiv_2512_06820/MaxTATErrata.lean)) constructs `113` `vital` samples in `\mathcal{P}`
   plus `1` `statim` sample under `dxA5000Spec` where `c = 1200` is optimal under
   `Papers.arxiv_2512_06820.repairedMaxTatDeadline` but infeasible under
   `Papers.arxiv_2512_06820.printedClampedMaxTatDeadline` both with and without the `+\delta`
   repair.

6. **Algorithm 2 initial upper bound `UB` omits `p_j + \hat{\tau}_j`**
   (`main_arxiv.tex:1523`, Appendix A.2, Algorithm 2, `arXiv:2512.06820v2`).
   Initializing `UB \gets \max_{j \in \mathcal{J}}\{d'_j - \hat{a}_j\}` yields `UB = 86400`, which
   omits `\hat{\tau}_j + p_j` and can exclude feasible daily extensions whose optimal patient TAT
   lies in `(86400, 86400 + \hat{\tau}_j + p_j]`.
   `Papers.arxiv_2512_06820.alg2_upperBound_counterexample`
   ([`MaxTATErrata.lean`](Papers/arxiv_2512_06820/MaxTATErrata.lean)) constructs `5376` `vital` samples in `\mathcal{P}`
   plus `1` `statim` sample (`\tau = 1200`, `p = 300`) where `printedInitUB = 86400` is infeasible
   while `Papers.arxiv_2512_06820.repairedInitUB = 87900` reaches the optimal `TAT = 87600` s.

Minor notational details handled cleanly in the formalization without affecting mathematical
validity: Equation `(4.4)` (`main_arxiv.tex:837`) writes `V` for `V_t`; Equation `(4.8)`
(`main_arxiv.tex:841`) writes `r_j` without a hat for `\hat{r}_j`; `main_arxiv.tex:1586`
writes `x_j` for the waiting time `\omega_j`; and for Table 6 Solution 2's routine sample `j = 6`
(`main_arxiv.tex:1625`), `\max\{0, c - (\delta + p_6 + \hat{\tau}_6)\} = 0` holds identically for
all `0 \le c \le 3600`, so binary search returns `c = 0` with the same deadline `d'_6 = 3300` s
(`55` min), verified in `Papers.arxiv_2512_06820.table6_maxTAT_deadlines_verified`.
