# Layered Graph Drawing with Few Gaps and Few Crossings (`arXiv:2502.20896`)

## Source & Attribution

- **Title**: *Layered Graph Drawing with Few Gaps and Few Crossings*
- **Author(s)**: Alexander Dobler, Jakob Roithinger
- **Copyright**: Copyright © 2025 Alexander Dobler, Jakob Roithinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.20896 (`arXiv:2502.20896`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, structural lemmas, approximation algorithms,
exact ILP formulation, and algorithmic remarks of *Layered Graph Drawing with Few Gaps and Few
Crossings* (`arXiv:2502.20896`) in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

The paper studies two variants of the One-Sided Crossing Minimization problem (`OSCM`) in two-layer
bipartite graphs `G = (V₁ ⊔ V₂, E)` where layer `V₂` is partitioned into real vertices `V₂^r` and
degree-1 dummy vertices `V₂^dm`:

- **OSCM-SG** (Side-Gap OSCM, Problem 1): minimize edge crossings over layer-2 permutations whose
  dummy nodes form at most two gaps positioned on the far left and far right of `V₂`.
- **OSCM-kG** (`k`-Gap OSCM, Problem 2): minimize edge crossings over layer-2 permutations having
  at most `k` maximal consecutive runs (gaps) of dummy nodes.

Runtime bounds are instrumented explicitly using `Cslib.Algorithms.Lean.TimeM`, and the bipartite
graph representation bridges directly to `Mathlib`'s `SimpleGraph.IsBipartiteWith`. Section 5
(`main.tex:317-449`) reports empirical Python/Gurobi experiments with no new theorems; its
referenced theoretical 3-approximation bounds for the median heuristic (`main.tex:352, 355`) are
proved unconditionally from first principles.

## Module Structure

- `Papers/arxiv_2502_20896/Defs.lean`: permutations `PermList`, two-layer bipartite (multi)graphs
  `TwoLayerGraph`, `SimpleGraph` bipartite bridge (`toSimpleGraph_isBipartiteWith`), pairwise and
  total crossing counts (`vertexPairCrossings`, `crossings`), and crossing decompositions.
- `Papers/arxiv_2502_20896/Gaps.lean`: run/gap counting (`countTrueRuns`, `gapCount`), side-gap
  characterization (`IsSideGapPerm`, `isSideGapPerm_iff_exists_split`), optima (`optOSCM`,
  `optOSCMSideGap`, `optOSCMKGaps`), and algorithm interfaces (`OSCMAlgorithm`,
  `OSCMSideGapAlgorithm`, `OSCMKGapsAlgorithm`).
- `Papers/arxiv_2502_20896/DummyOrdering.lean`: **Lemma 1** (`lemma_ordvirt`) and in-place dummy
  sorting (`exists_sortedDummy_le`).
- `Papers/arxiv_2502_20896/SideGaps.lean`: **Theorem 1** (`thm_oscmsg`), Algorithm `ℬ` for
  OSCM-SG (`sideGapAlg`), and the exact-OSCM specialization (`exact_oscmsg_of_exact_oscm`).
- `Papers/arxiv_2502_20896/KGapsDP.lean`: slot decomposition (`splitByReal`, `interleaveSlots`),
  the repaired dynamic program (`dpVal`, `buildKGapsPerm`, `kGapsAlg`), and the counterexample for
  the literal DP recurrence (`literal_dp_recurrence_counterexample`).
- `Papers/arxiv_2502_20896/KGapsContraction.lean`: multigraph gap contraction and expansion
  (`contractedGraph`, `expandContractedPerm`, `crossings_expandContractedPerm_eq`), **Theorem 2**
  (`thm_oscmkg`), the simple-graph distinct-neighbor specialization, and the simple-contraction
  crossing-undercount witness (`simple_contraction_fails_crossing_preservation`).
- `Papers/arxiv_2502_20896/Heuristics.lean`: unconditional proof of the Eades–Wormald (1994)
  3-approximation bound and dummy-independence of the median heuristic (`medianAlg`),
  dummy-independence of the barycenter heuristic (`barycenterAlg`), 3-approximation corollaries
  for OSCM-SG and OSCM-kG, proof that no exact OSCM algorithm is dummy-independent, and
  non-degenerate joint-hypothesis witnesses.
- `Papers/arxiv_2502_20896/ILP.lean`: exactness of the repaired ILP formulation (`ilp:oscmkg`,
  `ilp_exact_optOSCMKGaps`) and formalization-note witnesses for the literal ILP transitivity,
  empty-dummy `k = 0`, and side-gap wording notes.
- `Papers/arxiv_2502_20896.lean`: top-level umbrella module re-exporting all submodules.

## Main Results

All declarations live in `namespace Papers.arxiv_2502_20896`.

| Paper Reference (`main.tex`) | Mathematical Statement | Lean Declaration |
| --- | --- | --- |
| Section 2 (`main.tex:182-194`) | Two-layer graphs, crossings, gaps, side-gap permutations | `TwoLayerGraph`, `crossings`, `gapCount`, `IsSideGapPerm` |
| Problem 1 (`main.tex:196-198`) | OSCM-SG optimum & algorithm interface | `optOSCMSideGap`, `OSCMSideGapAlgorithm` |
| Problem 2 (`main.tex:199-201`) | OSCM-kG optimum & algorithm interface | `optOSCMKGaps`, `OSCMKGapsAlgorithm` |
| Lemma 1 (`lemma:ordvirt`, `main.tex:205-208`) | Swapping an inverted pair of degree-1 dummy nodes strictly decreases crossings (preserving `gapCount` and `IsSideGapPerm`) | `lemma_ordvirt`, `exists_sortedDummy_le` |
| Theorem 1 (`thm:oscmsg`, `main.tex:226-240`) | Any `O(f(n, m))`-time `α`-approx for OSCM yields an `O(f(n, m) + m)`-time `α`-approx for OSCM-SG | `sideGapAlg`, `sideGapAlg_hasSimpleApproxRatio`, `sideGapAlg_hasApproxRatio`, `thm_oscmsg` |
| Section 3 remark (`main.tex:242`) | Exact OSCM yields exact OSCM-SG; median heuristic yields 3-approx for OSCM-SG | `exact_oscmsg_of_exact_oscm`, `medianSideGaps_three_approx` |
| Definition 1 (`def:dummy-ind`, `main.tex:246-249`) | Dummy-independent OSCM algorithms; median and barycenter are dummy-independent | `OSCMAlgorithm.IsDummyIndependent`, `medianAlg_isDummyIndependent`, `barycenterAlg_isDummyIndependent` |
| Theorem 2 (`thm:oscmkg`, `main.tex:252-272`) | Any dummy-independent `O(f(n, m))`-time `α`-approx for OSCM yields an `O(f(n, m) + |V₂^r| · |V₂^dm|² · k)`-time `α`-approx for OSCM-kG | `kGapsAlg`, `kGapsAlg_hasApproxRatio`, `thm_oscmkg`, `kGapsAlg_hasSimpleApproxRatio_distinctDummyNeighbors` |
| Section 4–5 (`main.tex:242, 352, 355`) | Median heuristic is a 3-approx on multigraphs, giving 3-approx for OSCM-SG and OSCM-kG | `medianAlg_hasApproxRatio_three`, `medianSideGaps_three_approx`, `medianKGaps_three_approx` |
| Section 4 remark (`main.tex:280`) | No exact OSCM algorithm (`α = 1`) is dummy-independent | `not_isSimpleDummyIndependent_of_exact`, `not_isDummyIndependent_of_exact` |
| ILP 1 (`ilp:oscmkg`, `main.tex:292-316`) | Exactness of repaired ILP formulation for OSCM-kG | `IsRepairedILPFeasible`, `ilp_sound`, `ilp_complete`, `ilp_exact_optOSCMKGaps` |

## Formalization Notes

During formalization of `arXiv:2502.20896` (`main.tex`), four
minor typographical or edge-case discrepancies were identified and clarified with repaired
statements and explicit Lean witnesses (all proved under standard Lean axioms):

1. **Side-gap definition wording (`main.tex:194`)**: Section 2 literally defines a side gap as a
   gap that *"contains the leftmost or rightmost dummy nodes in $\pi_2$"*, which would classify any
   permutation with at most two gaps as a side-gap permutation even when real nodes lie outside the
   gaps. Section 1 (`main.tex:143`), the proof of Theorem 1 (`main.tex:232, 236`), and Section 5
   (`main.tex:429`) clarify that the intended definition requires each gap to contain the leftmost
   or rightmost *node* of $\pi_2$ ($\pi_2 = D_L \star R \star D_R$). We formalize the intended
   definition (`IsSideGapPerm`) and verify that the two notions differ on `[r₀, d₁, r₂, d₃, r₄]`
   in `Papers.arxiv_2502_20896.literal_sidegap_wording_differs_from_sidegap`.
2. **Dynamic programming transition in the proof of Theorem 2 (`main.tex:264-267`)**: The printed
   recurrence writes `DP[g, i, j] = min_{0 ≤ j' ≤ j} [DP[g - 1, i, j'] + ...]`, leaving the
   real-node index `i` unchanged across recursive calls so that dummy nodes are only placed at
   slot `i` (after all `i` real nodes). We formalize the intended recurrence (`dpVal`) by taking
   the minimum of skipping slot `i + 1` (`DP[g, i, j]`) and placing a slice `D[j'..j)` at slot
   `i + 1` (`min_{0 ≤ j' ≤ j} [DP[g - 1, i, j'] + sliceCrossings(i + 1, j', j)]`), which
   preserves the stated `O(|V₂^r| · |V₂^dm|² · k)` running time and achieves exact optimality.
   The counterexample `Papers.arxiv_2502_20896.literal_dp_recurrence_counterexample` shows that
   the literal recurrence evaluates `DP[1, 1, 1] = 1` on a 2-vertex instance whose optimal 1-gap
   solution has `0` crossings.
3. **Parallel edges under gap contraction in the proof of Theorem 2 (`main.tex:271`)**:
   Contracting a gap containing multiple dummy nodes that share the same neighbor in `V₁` produces
   parallel edges in the contracted graph `G'`. Simply deduplicating parallel edges strictly
   undercounts crossings (`1 < 2`), as witnessed by
   `Papers.arxiv_2502_20896.simple_contraction_fails_crossing_preservation`. Modeling `G'` as a
   two-layer multigraph with additive edge multiplicities (`contractedGraph`) preserves crossing
   counts identically (`crossings_expandContractedPerm_eq`). Accordingly, Theorem 2 (`thm_oscmkg`)
   holds unconditionally for any dummy-independent `α`-approximation OSCM algorithm on two-layer
   multigraphs (such as `medianAlg`), and also holds for simple-graph OSCM algorithms whenever all
   dummy nodes have pairwise distinct bottom-layer neighbors
   (`kGapsAlg_hasSimpleApproxRatio_distinctDummyNeighbors`).
4. **Transitivity and empty-dummy edge case in ILP 1 (`main.tex:297, 300`)**:
   - Constraint `(3)` at `main.tex:297` is printed as `x_{ij} + x_{jk} + x_{ik} ≤ 3`, which holds
     identically for all binary variables `x ∈ {0, 1}` and permits directed 3-cycles. On a simple
     `9 × 3` bipartite graph with three real vertices, the directed 3-cycle `x_{01} = x_{12} =
     x_{20} = 1` satisfies every literal constraint of `ilp:oscmkg` with objective `12`, whereas
     every valid permutation has at least `13` crossings
     (`Papers.arxiv_2502_20896.literal_ilp_transitivity_counterexample`). Replacing the
     constraint with the standard 3-cycle elimination inequality `x_{ij} + x_{jk} + x_{ki} ≤ 2`
     (equivalently `x_{ij} + x_{jk} - x_{ik} ≤ 1`) restores transitivity.
   - Constraint `(6)` at `main.tex:300` is printed as `∑_{(v_i, v_j) ∈ N} g_{ij} ≤ k - 1`, which
     evaluates to `0 ≤ -1` (infeasible) when `V₂^dm = ∅` and `k = 0`, even though every
     permutation has `0 ≤ 0` gaps
     (`Papers.arxiv_2502_20896.literal_ilp_empty_dummy_zero_gaps_infeasible`). Guarding the
     constant term as `(1 if V₂^dm ≠ ∅ else 0) + ∑_{(u, v) ∈ N} g_{uv} ≤ k` coincides with the
     printed constraint whenever `V₂^dm ≠ ∅` (`repaired_gap_count_iff_paper_of_nonempty`) and
     handles the `V₂^dm = ∅, k = 0` case cleanly.
