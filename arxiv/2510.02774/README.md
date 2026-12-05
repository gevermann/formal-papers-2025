# GRNND: A GPU-Parallel Relative NN-Descent Algorithm (`arXiv:2510.02774`)

## Source & Attribution

- **Title**: *GRNND: A GPU-Parallel Relative NN-Descent Algorithm for Efficient Approximate Nearest Neighbor Graph Construction*
- **Author(s)**: Xiang Li, Qiong Chang, Yun Li, Jun Miyazaki
- **Copyright**: Copyright © 2025 Xiang Li, Qiong Chang, Yun Li, Jun Miyazaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.02774 (`arXiv:2510.02774`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the mathematical definitions, equations, all six algorithms, and algorithmic correctness, invariant, confluence, and structural properties from Sections 1–3 of `arXiv:2510.02774` (`main.tex`):

- **Table 1 & Section 2.1 (`main.tex:160-194`)**: Dataset embeddings in `EuclideanSpace ℝ (Fin D)` and general `[PseudoMetricSpace X]`, directed proximity graphs (`Digraph V`), undirected Relative Neighborhood Graphs (`SimpleGraph V`), and Recall@k accuracy.
- **Equation (1) & Algorithms 1–2 (`main.tex:195-270`)**: Pairwise RNG criterion (`rngRetain`), Euclidean `> 60°` angular separation, sequential `UPDATE_NEIGHBORS` (RNG invariant, closest-neighbor retention, redirection specification, RNG-minimal edge retention), and `RNN-Descent` (exact `T₁ * T₂` inner / `T₁ - 1` reverse round counts, loop-freeness, and dynamic-pool overflow beyond `R`).
- **Equation (2) & Algorithms 3–4 (`main.tex:276-418, 511-525`)**: Disordered neighbor propagation (strict edge-length descent, closest-neighbor survival, exhaustive-pair weak RNG property), fixed-capacity double-buffered pools (`FixedPool`, `DoubleBuffer`, read/write isolation, bounded out-degree `≤ R`), GPU interleaving-invariance / confluence (`updateNeighborsParallel_interleaving_distMultiset_eq`, `updateNeighborsParallel_interleaving_entryFinset_eq`), nearest-neighbor monotonicity, Section 3.6 reverse-edge sampling (`sampleCount_lt_of_lt_one`), full `GRNND` end-to-end invariant preservation, synchronous sorted trap vs. disordered exploration witnesses, and a concrete non-degenerate intended-domain witness in `EuclideanSpace ℝ (Fin 2)`.
- **Algorithms 5–6 (`main.tex:419-510`)**: 32-lane strided partitioning, butterfly `_shfl_down` reduction and exactness of `WARP_DISTANCE` (`warpDistance_eq_dist`) on `EuclideanSpace ℝ (Fin D)`, `BitVec 32` `_ballot` deduplication (`warpDedupMask_ne_zero_iff`), butterfly `warp_max` reduction, three concrete counterexamples to literal lines 23–26 of Algorithm 6, repaired `WARP_INSERT` with strict Lyapunov descent (`warpInsert_sumDist_lt_of_full`), and top-`R` batch-insertion confluence.

**Empirical benchmark scope**: Section 4 (`main.tex:526-1277`) reports empirical GPU/CPU construction-time and QPS–recall measurements on SIFT1M, DEEP1M, and GIST1M across NVIDIA RTX 4090 and RTX 6000 Ada hardware; those experimental timings and plots are not formal mathematical claims and are outside the scope of this formalization.

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2510_02774` and are re-exported by `Papers/arxiv_2510_02774.lean`:

| Module | Source reference (`main.tex`) | Key Lean declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2510_02774/Defs.lean` | Table 1 (`L160–182`), Sec. 2.1 (`L193`), Eq. (1) (`L216–221`), Eq. (2) (`L363–370`), Sec. 3.5 (`L511–518`) | `rngRetain`, `rngRetain_iff_max_lt`, `rngRetain_euclidean_inner_lt`, `relativeNeighborhoodGraph`, `IsRngNeighborhood`, `recallAtK`, `disorderedRedirectCond`, `disorderedRedirect_strict_descent`, `disorderedRedirect_iff_not_rngRetain_of_ne`, `closerPair`, `fartherPair`, `FixedPool`, `DoubleBuffer` |
| `Papers/arxiv_2510_02774/WarpDistance.lean` | Sec. 3.4, Alg. 5 (`\label{alg:warp_distance}`, `L421–441`) | `laneStrideList`, `warpSqDiffPartial`, `shflDownStep`, `warpReduceSumWith`, `warpReduceSum`, `warpDistance`, `warpDistance_eq_dist`, `warpDistance_work_sum`, `warpDistance_lane_load_le`, `warpBallot`, `warpBallot_ne_zero_iff`, `lowestSetLane` |
| `Papers/arxiv_2510_02774/WarpInsert.lean` | Sec. 3.4, Alg. 6 (`\label{alg:warp_insert}`, `L456–509`) | `warpDedupMask`, `warpDedupMask_ne_zero_iff`, `warpReduceMax`, `laneLocalArgmax`, `warpReduceMax_laneLocalArgmax_eq_maxDist`, `warpInsert`, `warpInsert_of_full_lt`, `warpInsert_sumDist_lt_of_full`, `warpInsert_minDist_le`, `warpInsertList`, `IsTopRPool`, `warpInsertList_distMultiset_eq_of_toFinset_eq`, `warpInsertList_entryFinset_eq_of_toFinset_eq` |
| `Papers/arxiv_2510_02774/RnnDescent.lean` | Sec. 2.2, Alg. 1 (`\label{alg:rnn_descent}`, `L196–213`), Alg. 2 (`\label{alg:update_neighbors}`, `L243–265`) | `prepareCandidates`, `updateNeighbors`, `updateNeighbors_isRngNeighborhood`, `updateNeighbors_euclidean_inner_lt`, `updateNeighbors_closest_retained`, `updateNeighbors_redirect_spec`, `updateNeighbors_retains_rng_minimal`, `rnnDescent`, `rnnDescentDigraph`, `rnnDescent_round_counts`, `rnnDescent_preserves_loopFree`, `rnnDescent_dynamic_pool_can_exceed_cap` |
| `Papers/arxiv_2510_02774/Grnnd.lean` | Sec. 3.1–3.6, Alg. 3 (`\label{alg:grnnd}`, `L322–344`), Alg. 4 (`\label{alg:update_neighbors_parallel}`, `L374–400`) | `evalVertexPairs`, `survivingNeighbors_closest_survives`, `survivingNeighbors_weak_rng_of_exhaustive`, `updateNeighborsParallel`, `updateNeighborsParallel_read_write_disjoint`, `updateNeighborsParallelWithOps_preserves_invariants`, `updateNeighborsParallel_interleaving_distMultiset_eq`, `updateNeighborsParallel_interleaving_entryFinset_eq`, `updateNeighborsParallel_nearest_neighbor_monotone`, `sampleCount`, `sampleCount_lt_of_lt_one`, `reverseEdgeSampling`, `grnnd`, `grnndDigraph`, `grnnd_preserves_invariants`, `grnnd_intended_domain_nonvacuity` |

## Formalization Notes

1. **Algorithm 6 Stage 3 (`\label{alg:warp_insert}`, `main.tex:483-496`, `arXiv:2510.02774`)**:
   In the pseudocode of Algorithm 6 lines 23–26 (`main.tex:492-496`), after overwriting each lane's `max_dist` with `warp_max(max_dist)`, the replacement guard checks `d(n_close, n_far) < max_dist ∧ tid == rep_idx` and writes to `pool_close[tid]`. Three discrepancies arise relative to the prose specification at `main.tex:458, 503` (which notes that both max-reduction and ballot operations are used to locate the farthest neighbor and replace it):
   - *Missing `local_max == global_max` check*: for `R = 2`, every lane `tid < 2` satisfies `tid == rep_idx`, causing both lanes to overwrite their slots with `n_far`, breaking deduplication and evicting the closer neighbor (`Papers.arxiv_2510_02774.warpInsertLiteral_duplicates_and_evicts_closest_counterexample`).
   - *Slot indexing when `R > 32`*: even after adding `local_max == global_max`, whenever `R > 32` (as in the paper's `R ∈ {40, 48, 64, 96, 128}` settings) and the unique farthest neighbor lies at index `≥ 32`, `tid == rep_idx` is false for all `tid ∈ {0, ..., 31}` and no replacement occurs (`Papers.arxiv_2510_02774.warpInsertLiteral_fails_above_warpWidth_counterexample`).
   - *Multi-lane tie-breaking*: when two distinct lanes both attain `global_max`, both lanes overwrite their `rep_idx` slots unless a single winning lane is elected (`Papers.arxiv_2510_02774.warpInsertLiteral_tie_duplicates_counterexample`).

   Our repaired `Papers.arxiv_2510_02774.warpInsert` follows the prose at `main.tex:458, 503`: it computes `globalMax` via `warpReduceMax`, elects a single winning lane via `warpBallot (local_max == global_max)` and `lowestSetLane`, and writes `cand` into `pool[rep_idx]`. All Stage 1–3 invariants, strict `sumDist` descent, and top-`R` confluence theorems are proved for `warpInsert`.

2. **Equidistant ties between Algorithm 2 (`≤`) and Equation (2) / Algorithm 4 (`<`) (`main.tex:254, 366, 383`, `arXiv:2510.02774`)**:
   Algorithm 2 (`main.tex:254`) redirects candidate `n` when `d(n, n') ≤ d(v, n)` (exact negation of Equation (1)), whereas Equation (2) and Algorithm 4 (`main.tex:366, 383`) use strict inequality `d(n_i, n_j) < max(d(v, n_i), d(v, n_j))`. Away from equidistant ties `d(n₁, n₂) = max(d(v, n₁), d(v, n₂))`, the two criteria are equivalent (`Papers.arxiv_2510_02774.disorderedRedirect_iff_not_rngRetain_of_ne`); on an equilateral triangle in `EuclideanSpace ℝ (Fin 2)`, Algorithm 2 prunes while Equation (2) retains (`Papers.arxiv_2510_02774.equilateral_tie_discrepancy_counterexample`). Accordingly, exhaustive pairwise evaluation in Algorithm 4 satisfies the weak RNG inequality (`Papers.arxiv_2510_02774.survivingNeighbors_weak_rng_of_exhaustive`), upgrading to strict Equation (1) whenever distances are tie-free.

3. **Distinct pairs and tie-breaking in Algorithm 4 (`main.tex:365, 381`, `arXiv:2510.02774`)**:
   Evaluating a self-pair `(n, n)` with `n ≠ v` triggers `d(n, n) = 0 < d(v, n)`, falsely marking `n ← ⊥` and emitting a self-loop (`Papers.arxiv_2510_02774.self_pair_eviction_witness`). Requiring distinct pairs (`ValidPairSchedule`) and a consistent vertex-order tie-breaker (`closerPair` / `fartherPair` with `[LinearOrder V]`) guarantees loop-freeness and nearest-neighbor distance monotonicity across all rounds (`Papers.arxiv_2510_02774.grnnd_preserves_invariants`).
