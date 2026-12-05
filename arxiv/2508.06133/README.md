# LLM Serving Optimization with Variable Prefill and Decode Lengths

Lean 4 formalization of *LLM Serving Optimization with Variable Prefill and Decode Lengths* by
Meixuan Wang, Yinyu Ye, and Zijie Zhou (`arXiv:2508.06133v5`).

## Formalization Scope

Every compiled mathematical definition, lemma, theorem, algorithm, and illustrative example of
`arXiv:2508.06133v5` is formalized inside `namespace Papers.arxiv_2508_06133` under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms,
and no unproved conjecture hypotheses:

- **Core model & `Sorted-F` factor-$40$ approximation guarantee (`model.tex`, `algorithm.tex`,
  `proof.tex`, `proofappend.tex`)**: The offline KV-cache scheduling model (`Request`, `Instance`,
  `Instance.IsValid`, `Instance.peakMem`, `Schedule`, `Schedule.IsFeasible`, `Schedule.tel`,
  `Instance.optTel`, `approxRatio`), dynamic (`Instance.IsBatchFeasible`) and static peak-memory
  (`Instance.IsPeakSumFeasible`) Phase 1 selection using $F(\mathcal{X}) = (\sum_{r_i \in
  \mathcal{X}} o_i) / |\mathcal{X}|^2$, Algorithm 1 (Phase 1 + Phase 2 ordered continuous
  admission), output balance (Lemma 3.1: `lemma_output_balance`, `lemma_output_balance_static`,
  establishing $\bar{o} \ge \frac{b}{2b-1} o_{\max} > \frac{1}{2} o_{\max}$ and
  $\frac{|\mathcal{X}|}{D(\mathcal{X})} \le \frac{1}{F(\mathcal{X})} <
  \frac{2|\mathcal{X}|}{D(\mathcal{X})}$), serial comparison (Lemma 4.1: `lemma_sf_serial`,
  `lemma_sf_serial_static`, proving initiation bounds $T_k = \sum_{h<k} D_h$ and
  $\mathrm{TEL}(\textup{Sorted-F}; \mathcal{I}) \le \sum_{k=1}^K N_k D_k \le 2 H$),
  deadline-bounded batching (Lemma 4.2: `lemma_sf_deadline`), residual-set lower bound
  (Lemma 4.3: `lemma_sf_lower_bound`, `lemma_sf_lower_bound_static`, proving $q_k(t) f_k \le 5 t$
  and $\mathrm{TEL}(\textup{OPT}; \mathcal{I}) \ge H / 20$), and Theorem 4.1 (`thm_cr`,
  `thm_cr_static`, `thm_cr_both`, proving $\mathrm{TEL} \le 40\,\mathrm{TEL}(\textup{OPT};
  \mathcal{I})$ and $\mathrm{AR} \le 40$ for both dynamic synchronous-feasibility and static
  peak-memory Phase 1 selection).
- **Negative results, examples & online lower bound (`model.tex`, `appendmodel.tex`,
  `algorithm.tex`, `appendalg.tex`, `Extension.tex`)**: Unbounded approximation ratios for `MC-SF`
  (Theorem 2.1: `thm_benchmark_family`, `thm_benchmark_ratio`, `thm_benchmark`) and `MC-SF_2`
  (Theorem 10.1: `thm_benchmark2_family`, `thm_benchmark2_ratio`, `thm_benchmark2`), illustrative
  Example 3.1 (`exp1Instance`, `exp1_mcSF_tel`, `exp1_sortedF_tel`) and Example 11.1 (`exp2Instance`,
  `exp2_fMetric_comparison`, `exp2_fMetric_comparison_le`), and Theorem 6.1 (Competitive Ratio
  Lower Bound under uniform prefill $s_i = s$, `Extension.tex`, citing Jaillet et al.:
  `thm_online_competitive_lower_bound`, `thm_online_competitive_lower_bound_ratio`, with
  non-vacuity witness `onlineCausalAlg_nonvacuity_witness` for `IsCausalOnlineAlg`).
- **$\mathrm{NP}$-hardness (Theorem 2.2, `model.tex`, `appendmodel.tex`)**: Both the paper's
  restricted 3-Partition reduction (`ThreePartitionReduction.lean`:
  `RestrictedThreePartition.hasSolution_iff_exists_tel`,
  `RestrictedThreePartition.hasSolution_iff_optTel`) and an unconditional `Computability.IsNPHard`
  theorem (`NPHardness.lean`: `thm_latencynp`) for the binary-encoded TEL decision language via an
  explicit deterministic polynomial-time Karp reduction (`posPartitionToLLM`,
  `posPartitionToLLM_mem_iff`) from `Computability.posPartitionLanguage`.
- **Practical Phase 1 algorithms, prediction uncertainty & IP/LP formulations (`approximation.tex`,
  `approximationappend.tex`, `Extension.tex`, `extensionappend.tex`)**: Exact static DP
  (`Instance.exactDPBatch_spec`, `Instance.exactDPSchedule_isFeasible`,
  `Instance.exactDPSchedule_thm_cr` with $\mathrm{AR} \le 40$, and `exactDP_vs_dynamic_gap`
  illustrating the conservative inner-approximation tradeoff in Section 5), Local Swap Search
  (`Instance.localSwapSearch_spec`, `localSwap_rankSum_bound`, `localSwap_numSwaps_le`), Quantile
  Greedy Selection (`Instance.quantileGreedySelect_isPeakSumFeasible`,
  `Instance.quantileGreedySelect_nonempty`), adaptive output length refinement (Section 5.5:
  `PredictionBounds`, `PredictionBounds.upperInstance_schedule_isFeasible`,
  `orderedEvictStep_terminates_feasible`), Lemma 14.1 (`extensionappend.tex`, Sufficient
  completion horizon: `optSchedule_completionTime_le_sum_o`,
  `exists_optSchedule_completionTime_le_sum_o`, `Instance.optimalIP_eq_optTel`), `Optimal-IP`
  schedule equivalence (`ipSolution_iff_schedule` over $\mathcal{T}_i = \{0, \dots, \bar{T} - o_i\}$),
  `Relaxed-LP` lower bound (`Instance.relaxedLP_le_optimalIP`, `Instance.relaxedLP_le_optTel`),
  consistency area bound (`schedule_tel_ge_area_bound`), `Sorted-LP` (`Instance.sortedLPSchedule`),
  and `LP-Swap` (`Instance.lpSwapSchedule`).
- **Empirical evaluations**: Sections `Numerical.tex`, `appendnumerical.tex`, and Appendix F.2 of
  `extensionappend.tex` report empirical benchmarks and plots rather than mathematical claims.

## Formalization Notes

- **Phase 1 exact selection variants (Theorem 4.1)**: Both the dynamic synchronous-feasibility
  candidate family (`Instance.IsBatchFeasible`, `thm_cr`) and the static peak-memory candidate
  family (`Instance.IsPeakSumFeasible`, `thm_cr_static`) are formalized, along with the computable
  capacity-indexed exact DP (`Instance.exactDPSchedule_thm_cr`), all proved against the dynamic
  offline optimum `Instance.optTel` under standard Lean axioms.
- **Unconditional $\mathrm{NP}$-hardness (Theorem 2.2)**: Appendix B's reduction from restricted
  3-Partition is formalized directly (`ThreePartitionReduction.lean`), and `NPHardness.lean`
  additionally closes the full complexity statement `Computability.IsNPHard` unconditionally via
  a polynomial-time reduction from `Computability.posPartitionLanguage`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2508_06133.lean` | Top-level umbrella re-exporting all modules |
| `Papers/arxiv_2508_06133/Defs.lean` | Core model, `Instance`, `Schedule`, feasibility, `tel`, `optTel`, `fMetric`, `IsOptimalBatch`, `IsOptimalStaticBatch`, `approxRatio` |
| `Papers/arxiv_2508_06133/Phase1.lean` | Phase 1 batch construction of `Sorted-F` (dynamic and static), partition/disjointness, $F$-monotonicity, decode-length ordering |
| `Papers/arxiv_2508_06133/Phase2.lean` | Phase 2 continuous-batching prefix admission, earliest-start characterization, dynamic and static `Sorted-F` feasibility |
| `Papers/arxiv_2508_06133/SortedFTransformations.lean` | Lemma 3.1 (`lemma_output_balance`, `lemma_output_balance_static`), Lemma 4.1 (`lemma_sf_serial`, `lemma_sf_serial_static`) |
| `Papers/arxiv_2508_06133/ApproximationRatio.lean` | Lemma 4.2 (`lemma_sf_deadline`), Lemma 4.3 (`lemma_sf_lower_bound`, `lemma_sf_lower_bound_static`), Theorem 4.1 (`thm_cr`, `thm_cr_static`, `thm_cr_both` with factor $40$) |
| `Papers/arxiv_2508_06133/NegativeResults.lean` | `MC-SF` and `MC-SF_2` policies, Theorem 2.1 (`thm_benchmark`), Theorem 10.1 (`thm_benchmark2`) |
| `Papers/arxiv_2508_06133/OnlineAndExamples.lean` | Example 3.1 (`exp1Instance`), Example 11.1 (`exp2Instance`), online arrival model, Theorem 6.1 (`thm_online_competitive_lower_bound`) |
| `Papers/arxiv_2508_06133/ThreePartitionReduction.lean` | Restricted 3-Partition reduction and optimal-TEL equivalence (Theorem 2.2, Appendix B) |
| `Papers/arxiv_2508_06133/NPHardness.lean` | Binary encoding, polynomial-time Karp reduction from `posPartitionLanguage`, Theorem 2.2 (`thm_latencynp`) |
| `Papers/arxiv_2508_06133/AlgorithmsAndLP.lean` | Exact static DP (`exactDPSchedule_thm_cr`), Local Swap, Quantile Greedy, `Sorted-F + A_min`, Lemma 14.1, `Optimal-IP`, `Relaxed-LP`, `Sorted-LP`, `LP-Swap` |

## Source & Attribution

- **Title**: *LLM Serving Optimization with Variable Prefill and Decode Lengths*
- **Author(s)**: Meixuan Wang, Yinyu Ye, Zijie Zhou
- **Copyright**: Copyright © 2026 Meixuan Wang, Yinyu Ye, Zijie Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.06133 (`arXiv:2508.06133v5`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
