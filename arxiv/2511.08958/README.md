# Formalization of `arXiv:2511.08958v1`: Space-Efficient and Output-Sensitive Algorithms for the Longest Common Bitonic Subsequence

This directory contains a Lean 4 (`v4.36.0`) formalization of the compiled LaTeX manuscript (`main.tex`) of `arXiv:2511.08958v1` (*Space-Efficient and Output-Sensitive Algorithms for the Longest Common Bitonic Subsequence* by Md. Tanzeem Rahat and Md. Manzurul Hasan) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

> **Scope and Version Note**: All definitions, algorithms, proofs, repairs, and disproofs below target the compiled manuscript `main.tex` of `arXiv:2511.08958v1` (*Space-Efficient and Output-Sensitive Algorithms for the Longest Common Bitonic Subsequence* by Md. Tanzeem Rahat and Md. Manzurul Hasan; a later arXiv revision was retitled *"The Longest Common Bitonic Subsequence: Match-Sensitive Algorithms and Conditional Hardness"* with an additional co-author). Every sound claim in Sections 1–3 is formalized with `sorry`-free proofs (with sharp repairs where literal pseudocode requires a fix, documented in `## Formalization Notes`); two key claims in Section 2.6 (`LCBS_Rolling`, Lemma 2 at `main.tex:725-731` and Theorem 2 at `main.tex:739-742`) are refuted with formal counterexamples (`## Refuted Key Results`), their strictly dependent Proposition 2 (`main.tex:768-772`) is omitted, and a verified `O(min(n, m))`-space streaming companion is provided alongside an offline CDQ `O(M)`-space companion for Section 3.

## Source & Attribution

- **Title**: *Space-Efficient and Output-Sensitive Algorithms for the Longest Common Bitonic Subsequence*
- **Author(s)**: Md. Tanzeem Rahat, Md. Manzurul Hasan
- **Copyright**: Copyright © 2025 Md. Tanzeem Rahat and Md. Manzurul Hasan
- **Source**: https://arxiv.org/abs/2511.08958v1 (`arXiv:2511.08958v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Two key claims in Section 2.6 (`LCBS_Rolling`, Algorithm 4, `main.tex:689-772`) are false as stated for the literal pseudocode under all standing hypotheses (`LinearOrder α`, `n ≥ m ≥ 1`):

- **Lemma 2 (`main.tex:725-731`, `arXiv:2511.08958v1`)**: while the forward-pass invariant holds (`Papers.arxiv_2511_08958.lcisSweepPrefix_eq_incLenCol`), the reversed-pass invariant is refuted by `Papers.arxiv_2511_08958.rolling_reverse_lemma_refuted` (witnessed by `Papers.arxiv_2511_08958.rolling_reverse_lemma_refuted_off_by_one` at `i_r = 0` on `A = [1], B = [1]` and `Papers.arxiv_2511_08958.rolling_reverse_lemma_refuted_index_order` on `A = [1, 2], B = [2, 1]`, showing `down[j]` tracks `B[m - 1 - j]` rather than `B[j]`).
- **Theorem 2 (`main.tex:739-742`, `arXiv:2511.08958v1`)**: literal Algorithm 4 (`LCBS_Rolling`) is refuted by `Papers.arxiv_2511_08958.lcbsRollingLiteral_refuted` (witnessed in both directions by `Papers.arxiv_2511_08958.lcbsRollingLiteral_refuted_underestimate` and `Papers.arxiv_2511_08958.lcbsRollingLiteral_refuted_overestimate`). Non-vacuity of the standing hypotheses is verified in `Papers.arxiv_2511_08958.rolling_standing_hypotheses_nonvacuous`. In addition, line 27 of Algorithm 4 (`main.tex:719`) invokes `Reconstruct_Rec`, which is not defined in `main.tex`.

Downstream results not formalized (depend on refuted Lemma 2 and Theorem 2): Proposition 2 (`main.tex:768-772`, linear-space time and space bounds).

As a constructive companion showing that the stated `Θ(nm)`-time, `Θ(min(n, m))`-space length bound is genuinely achievable, `RollingLinearSpace.lean` formalizes `Papers.arxiv_2511_08958.lcbsLinearSpace` and proves `lcbsLinearSpace_correct` (`ret = lcbsLength A B`) and `lcbsLinearSpace_time_space` (`time = n * m + min(n, m)` and `peakSpace = 2 * min(n, m)`).

## Formalization Notes

1. **Algorithms 1–2 `inc`/`parent` update guard (Lemma 1 and Theorem 1, `main.tex:448-471, 566-576`, `arXiv:2511.08958v1`)**:
   In literal Algorithm 1 (`LCISLengths`, `main.tex:455-462`), writing `inc[(i, j)]` and `parent[(i, j)]` is nested inside `if best + 1 > dp[j]`. Whenever a later match `(i, j)` achieves the same length `best + 1 = dp[j]` as an earlier match in column `j`, `(i, j)` is omitted from `inc`, so Algorithm 2 can fail to pair the increasing prefix with the decreasing suffix at a shared peak. `QuadraticDPLiteral.lean` formalizes this literal behavior and witnesses the failure on both a minimal input (`lcisLengthsLiteral_missing_match`, `lcbsLiteral_incorrect_const` on `A = [2, 2], B = [2]`) and a non-degenerate input (`lcbsLiteral_incorrect_nontrivial` on `A = [1, 3, 3, 2], B = [1, 3, 2]`, where literal Algorithm 2 returns `2` instead of `3`). Recording `inc[(i, j)]` and `parent[(i, j)]` on every match `A[i] = B[j]` (while keeping the strict `best + 1 > dp[j]` guard on `dp[j]` and `dpI[j]`) repairs both Algorithm 1 and Algorithm 2; `QuadraticDP.lean` proves the repaired Lemma 1 (`lcisLengths_spec`), Theorem 1 (`lcbsQuadratic_spec`), and Corollary 1 (`lcbs_quadratic_corollary`).

2. **Proposition 1 space lower-bound witness (`main.tex:597-626`, `arXiv:2511.08958v1`)**:
   Two points arise in the space lower-bound argument of Proposition 1:
   - For literal Algorithm 1, because `inc` only receives an entry when `dp[j]` strictly increases and `dp[j] ≤ j + 1`, the table `inc` has size at most `∑_{j=0}^{m-1} (j + 1) ≤ m²` regardless of `n` (`lcisLengthsLiteral_inc_length_le`, `lcisLengthsLiteral_inc_length_singleton_right`), so literal Algorithm 1 does not use `Ω(nm)` lookup-table space when `n ≫ m`.
   - The proof text at `main.tex:614` cites strictly increasing identical sequences `A = B = (1, 2, …, n)` as producing `Ω(n²)` matching pairs, whereas strictly increasing identical sequences match only on the diagonal `i = j` and have exactly `n` matches (`strictlyIncreasing_match_card`).
   For repaired Algorithm 2 (`lcbsQuadratic`), `lcbsQuadratic_time_space` proves `2nm ≤ time ≤ 3nm + 2n` and `peakSpace ≤ 4nm + 4m`, and `lcbsQuadratic_worstCase_space` proves the sharp `2nm ≤ peakSpace` lower bound using constant sequences `List.replicate n 0` and `List.replicate m 0`, where all `nm` pairs match.

3. **Section 2.6 `LCBS_Rolling` refutation and streaming companion (`main.tex:689-772`, `arXiv:2511.08958v1`)**:
   As detailed in `## Refuted Key Results`, literal Algorithm 4 (`lcbsRollingLiteral`) evaluates `up[j] + down[j] - 1` before updating `down` for row `i_r` (an off-by-one bug), compares unmirrored column `j` of `up` with `down[j]` from `B^r` (which tracks `B[m - 1 - j]`), and reads the already-completed full-prefix `up[j]` across all rows of `A` rather than prefix `0..i` (allowing overestimation when `A` repeats values). We formalize the literal algorithm, verify its forward half (`lcisSweepPrefix_eq_incLenCol`), prove the disproofs (`rolling_reverse_lemma_refuted`, `lcbsRollingLiteral_refuted`, `rolling_reverse_lemma_refuted_off_by_one`, `rolling_reverse_lemma_refuted_index_order`, `lcbsRollingLiteral_refuted_underestimate`, `lcbsRollingLiteral_refuted_overestimate`) and non-vacuity witness (`rolling_standing_hypotheses_nonvacuous`), omit the dependent Proposition 2 (`main.tex:768-772`), and provide the verified linear-space streaming companion `lcbsLinearSpace` (`lcbsLinearSpace_correct`, `lcbsLinearSpace_time_space`).

4. **Section 3 Theorem 4 preprocessing and 2-D range-tree space (`main.tex:850, 1139-1159`, `arXiv:2511.08958v1`)**:
   - **Matched-value coordinate compression**: Line 10 of Algorithm 5 (`main.tex:850`) sorts `A ∪ B` to compress values, which takes `O((n + m) log(n + m))` time and exceeds `O((n + m) log n)` when `m ≫ n`. In `SparsePreproc.lean`, `sparsePreproc` sorts only `A` (in `O(n log n)`), binary-searches `B` against `A` via `Cslib.Algorithms.Lean.lowerBound` (in `O(m log n)`), and ranks only the `M` matched values (in `O(M log M)`), establishing the stated `O((n + m) log(n + 2) + M log²(M + 2))` time bound unconditionally (`sparsePreproc_spec`, `lcbsSparseDAG_time_space`).
   - **2-D range-tree `Θ(M log M)` space vs. CDQ `O(M)`-space companion**: The space analysis at `main.tex:1157-1158` states `O(M)` auxiliary space for the 2-D range-tree passes. However, a static 2-D range tree duplicates each point across all `O(log M)` outer tree levels: `rangeTree2D_space_lower_bound` proves that on `2^k` diagonal points `(0, 0), …, (2^k - 1, 2^k - 1)`, the 2-D range tree stores exactly `(k + 1) * 2^k` inner keys (`Θ(M log M)`). Accordingly, `lcbsSparseDAG_time_space` proves `O(n + M log(M + 2))` space for the 2-D range-tree implementation, while `SparseDAGCDQ.lean` replaces the 2-D range tree with offline CDQ divide-and-conquer over the same `sparsePreproc A B` vertices using a single reusable 1-D `SegTree1D` (`≤ 2M` nodes), proving in `sparseDAG_cdq_pass_spec` and `lcbsSparseDAG_cdq_time_space` that both `O((n + m) log(n + 2) + M log²(M + 2))` time AND `≤ 8M` (`O(M)`) DAG-pass auxiliary space (`≤ 4n + 8M` total) are simultaneously achieved.

## Upstream Library Reuse

| Upstream Module | Declarations Reused | Role in `Papers.arxiv_2511_08958` |
| --- | --- | --- |
| `Cslib.Algorithms.Lean.TimeM` | `TimeM`, `TimeM.mk`, `LawfulMonad`, `TimeM.ret_bind`, `TimeM.time_bind` | Time- and space-instrumented monadic algorithms via `TimeM Resource α` |
| `Cslib.Algorithms.Lean.MergeSort.MergeSort` | `mergeSort`, `mergeSort_correct`, `mergeSort_time`, `IsSorted` | `O(k log k)` sorting in `SparsePreproc`, `SparseDAG`, and `SparseDAGCDQ` |
| `CslibFrontier.Algorithms.Lean.Query.BinarySearch` | `lowerBound`, `lowerBound_spec` | Binary search over sorted `A` (`SparsePreproc`) and inner range-tree arrays (`RangeTree2D`) |
| `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort` | `DFS.IsTopologicalOrder` | Formal topological-order certificate for Lemma 3 (`SparsePreproc`) |

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2511_08958.lean` | Public package re-export umbrella |
| `Papers/arxiv_2511_08958/Defs.lean` | `Resource` monoid, `IsBitonic`, `IsCommonBitonicSubseq`, `lcbsLength`, `MatchPos`, `incEdge`/`decEdge`, `incLenEndingAt`/`decLenStartingAt`/`bitLenEndingAt`, `incLenCol`/`decLenCol`/`bitLenCol`, peak decomposition `lcbsLength_eq_sup_peak`, running example (`exampleA`, `exampleB`, `lcbsLength_example`) |
| `Papers/arxiv_2511_08958/QuadraticDPLiteral.lean` | Literal Algorithms 1–2 (`lcisLengthsLiteral`, `lcbsLiteralLength`), match-omission counterexamples, `strictlyIncreasing_match_card`, literal `inc`-size upper bound |
| `Papers/arxiv_2511_08958/QuadraticDP.lean` | Repaired Algorithms 1–3 (`lcisLengths`, `reconstruct`, `lcbsQuadratic`), `lcisLengths_spec`, `lcbsQuadratic_spec`, `lcbsQuadratic_time_space`, `lcbsQuadratic_worstCase_space`, `lcbs_quadratic_corollary` |
| `Papers/arxiv_2511_08958/RollingLinearSpace.lean` | Literal Algorithm 4 (`lcbsRollingLiteral`), forward invariant `lcisSweepPrefix_eq_incLenCol`, formal disproofs (`rolling_reverse_lemma_refuted_*`, `lcbsRollingLiteral_refuted_*`), non-vacuity witness, sound `O(min(n, m))`-space streaming companion `lcbsLinearSpace` |
| `Papers/arxiv_2511_08958/RangeTree2D.lean` | Verified 1-D segment tree `SegTree1D`, static coordinate-compressed 2-D range tree `RangeTree2D` (`query2D`, `update2D`), `Θ(M log M)` space lower bound `rangeTree2D_space_lower_bound` |
| `Papers/arxiv_2511_08958/SparsePreproc.lean` | Section 3.1 match enumeration and coordinate compression (`sparsePreproc`, `sparsePreproc_spec`) and Lemma 3 (`sparseDAG_topo_forward`, `sparseDAG_topo_backward`) |
| `Papers/arxiv_2511_08958/SparseDAG.lean` | Section 3.2–3.5 Algorithm 5 (`lcbsSparseDAG`), Lemma 4 (`sparseDAG_forward_dp`, `sparseDAG_backward_dp`), Theorem 3 (`lcbsSparseDAG_correct`), Theorem 4 (`lcbsSparseDAG_time_space`) |
| `Papers/arxiv_2511_08958/SparseDAGCDQ.lean` | Offline CDQ divide-and-conquer companion (`sparseDAG_cdq_pass`, `lcbsSparseDAG_cdq`, `sparseDAG_cdq_pass_spec`, `lcbsSparseDAG_cdq_correct`, `lcbsSparseDAG_cdq_time_space`) achieving `O(M)` DAG-pass auxiliary space |

## Claim-to-Declaration Coverage (`main.tex`)

| Paper Item (`main.tex`) | Status | Lean Declaration(s) |
| --- | --- | --- |
| Defs: Bitonic subsequence, LCBS (`main.tex:259-293`) | Formalized | `IsBitonic`, `IsCommonBitonicSubseq`, `lcbsLength`, `isGreatest_lcbsLength`, `lcbsLength_example` |
| Lemma 1: Alg. 1 LCIS invariant (`main.tex:566-568`) | Repaired (Note 1) | `lcisLengthsLiteral_missing_match` (literal disproof); `lcisLengths_spec` (repaired) |
| Theorem 1: Alg. 2 LCBS correctness (`main.tex:574-576`) | Repaired (Note 1) | `lcbsLiteral_incorrect_const`, `lcbsLiteral_incorrect_nontrivial` (literal disproofs); `lcbsQuadratic_spec` (repaired) |
| Proposition 1: Tight time–space bounds (`main.tex:597-604`) | Repaired (Note 2) | `lcisLengthsLiteral_inc_length_le`, `strictlyIncreasing_match_card`; `lcbsQuadratic_time_space`, `lcbsQuadratic_worstCase_space` |
| Corollary 1: `Θ(nm)` time & space (`main.tex:629-631`) | Formalized | `lcbs_quadratic_corollary` |
| Lemma 2: Alg. 4 rolling invariants (`main.tex:725-731`) | Forward proved; Reverse refuted | `lcisSweepPrefix_eq_incLenCol`; `rolling_reverse_lemma_refuted`, `rolling_reverse_lemma_refuted_off_by_one`, `rolling_reverse_lemma_refuted_index_order` |
| Theorem 2: Alg. 4 correctness (`main.tex:739-742`) | Refuted (+ companion) | `lcbsRollingLiteral_refuted`, `lcbsRollingLiteral_refuted_underestimate`, `lcbsRollingLiteral_refuted_overestimate`, `rolling_standing_hypotheses_nonvacuous`; companion `lcbsLinearSpace_correct` |
| Proposition 2: Alg. 4 linear-space bounds (`main.tex:768-772`) | Omitted (downstream of refuted) | Companion `lcbsLinearSpace_time_space` proves `nm + min(n, m)` time & `2 * min(n, m)` space |
| Lemma 3: Topological processing order (`main.tex:1073-1078`) | Formalized | `sparseDAG_topo_forward`, `sparseDAG_topo_backward` |
| Lemma 4: Exact DP values (`main.tex:1091-1097`) | Formalized | `sparseDAG_forward_dp`, `sparseDAG_backward_dp` |
| Theorem 3: Global optimality (`main.tex:1110-1112`) | Formalized | `lcbsSparseDAG_correct` (and CDQ companion `lcbsSparseDAG_cdq_correct`) |
| Theorem 4: Sparse-DAG complexity (`main.tex:1139-1159`) | Formalized (+ space note & CDQ companion) | `lcbsSparseDAG_time_space`, `rangeTree2D_space_lower_bound`; CDQ companion `sparseDAG_cdq_pass_spec`, `lcbsSparseDAG_cdq_time_space` |
