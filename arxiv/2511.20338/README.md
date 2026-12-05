# Maintaining Bipartite Colourings on Temporal Graphs on a Budget

Lean 4 formalization of *Maintaining Bipartite Colourings on Temporal Graphs on a Budget*
(`arXiv:2511.20338`) by Duncan Adamson, George B. Mertzios, and Paul G. Spirakis.

## Source & Attribution

- **Title**: *Maintaining Bipartite Colourings on Temporal Graphs on a Budget*
- **Author(s)**: Duncan Adamson, George B. Mertzios, Paul G. Spirakis
- **Copyright**: Copyright © 2025 Duncan Adamson, George B. Mertzios, Paul G. Spirakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20338 (`arXiv:2511.20338`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

All definitions, reductions, combinatorial invariants, polynomial-time Turing-machine certificates,
and uniform Word-RAM algorithms in `arXiv:2511.20338` are formalized inside
`namespace Papers.arxiv_2511_20338` under standard Lean axioms without `sorry` or custom axioms:

1. **Non-bipartite hardness (Section 2.1)**: `NP`-hardness of `C-TRec` and `TRec` for `C ≥ 3`
   (**Observation 1**), and `NP`-hardness of deciding zero recolouring cost even when every vertex
   has degree at most `1` in every snapshot (**Proposition 1**), proved via polynomial-time
   multi-tape Turing-machine reductions from `Cslib.Complexity.KColoring`.
2. **Bipartite hardness and inapproximability transfer (Section 3)**: `NP`-hardness of `MinUnCut`
   via duality with `Cslib.Complexity.MaxCut`, exact gadget correctness (**Lemma 1**), and
   `NP`-hardness of lifetime-`2` `2-TRec` on snapshots that are disjoint unions of paths
   (**Theorem 1**). The constant-factor inapproximability transfer of Theorem 1 is formalized
   unconditionally as an exact (`1`-factor) polynomial-time approximation-preserving reduction
   (`theorem_1_approxPreservingReducible`, `theorem_1_constApprox_transfer`), so any
   polynomial-time constant-factor approximation for lifetime-`2` path-disjoint `2-TRec` yields a
   polynomial-time constant-factor approximation for `MinUnCut` (linking directly to Khot 2002's
   Unique Games Conjecture inapproximability of `MinUnCut` without axiomatizing UGC).
3. **Approximation reduction (Section 4)**: construction of the auxiliary static graph `α(𝒢)` on
   `n * T` vertices, exact monochromatic-edge preservation (**Lemma 2**), factor-`2` rounding back
   to a proper temporal sequence `2`-colouring (**Lemma 3**), and a polynomial-time
   approximation-preserving reduction (`theorem_2_approxPreservingReducible`,
   `theorem_2_approximating_budget_transfer`, `theorem_2_polyTime_transfer`) lifting any
   `ρ(m)`-approximation algorithm for `MinUnCut` to a `2 * ρ(n * T)`-approximation algorithm for
   always-bipartite `2-TRec` (**Theorem 2**; applying this transfer to the cited
   `O(√(log m))`-approximation of Agarwal et al. 2005 and `Õ(m³)`-time SDP algorithm of Arora et
   al. 2005 / 2007 recovers the paper's `O(√(log(nT)))` bound without axiomatizing those external
   algorithms).
4. **Fixed-parameter tractable Word-RAM algorithms (Section 5)**: both the abstract dynamic program
   (`FPTAlgorithm`) and fully certified uniform flat Word-RAM programs over
   `Cslib.WordRAM.Basis.exact` with explicit instruction-count bounds:
   - **Observation 2**: uniform Word-RAM enumeration of all `2 ^ c` proper `2`-colourings of a
     bipartite graph with `c ≤ k` connected components in `O((n + |E| + 1) · 2^k)` instructions in
     general (`observation_2_wordRAM`), sharpening to exact `O(|E| · 2^k)` when every vertex has
     positive degree (`observation_2_wordRAM_no_isolated`).
   - **Lemma 4**: uniform Word-RAM computation of a single DP entry `B[ψ, t]` from the precomputed
     previous column in `O(n · 2^k)` instructions (`lemma_4_dpEntry_wordRAM`,
     `lemma_4_dpEntry_wordRAM_pos`).
   - **Algorithm 1 & Theorem 3**: uniform Word-RAM program `fptTemporalProg` computing the exact
     minimum recolouring cost `𝒢.minCost Bool` in `O(T · |E(U(𝒢))| · 2^k + n · T · 2^(2k))`
     instructions (`theorem_3_fpt_wordRAM`).
   - **Algorithm 2 & Proposition 2**: backtracking reconstruction (`reconstructDP`,
     `proposition_2_reconstruct_wordRAM`) outputting an optimal proper temporal sequence
     `2`-colouring in memory within the same `O(T · |E(U(𝒢))| · 2^k + n · T · 2^(2k))` Word-RAM
     instruction bound.

## Results Mapping

| Paper Item | Source Location (`main.tex`) | Lean Declaration (`Papers.arxiv_2511_20338.*`) | Module |
| --- | --- | --- | --- |
| Observation 1 | `main.tex:186–188` | `observation_1_CTRec_npHard`, `observation_1_TRec_npHard` | `NonBipartiteHardness.lean` |
| Proposition 1 (`prop:deg_plus_one`) | `main.tex:192–205` | `proposition_1_zeroCost_degOne_npHard`, `maxSnapshotDegree_toEdgeSnapshots_le_one` | `NonBipartiteHardness.lean` |
| Lemma 1 (`lem:SAT_gadget_is_correct`) | `main.tex:266–290` | `lemma_1_gadget_correct`, `minCost_mucGadget_eq_minUnCutCost`, `mucToTRec_mem_twoTRecPaths_iff` | `BipartiteHardness.lean` |
| Theorem 1 (`thm:alw-bip_hardness`) | `main.tex:227–231` | `theorem_1_twoTRecPaths_npHard`, `theorem_1_CTRec_two_npHard`, `theorem_1_approxPreservingReducible`, `theorem_1_constApprox_transfer` | `BipartiteHardness.lean` |
| Lemma 2 (`lem:colouring_to_auxilary_graph`) | `main.tex:387–401` | `lemma_2_auxColoring_monoEdgeCount`, `lemma_2_colouring_to_auxiliary_graph` | `Approximation.lean` |
| Lemma 3 (`lem:auxilary_graph_to_bipartite`) | `main.tex:403–422` | `cost_repairedTemporalColoring_le`, `lemma_3_auxiliary_graph_to_bipartite` | `Approximation.lean` |
| Theorem 2 (`thm:approximating_budget`) | `main.tex:425–434` | `minUnCutCost_auxiliaryGraph_le_minCost`, `minCost_le_two_mul_minUnCutCost_auxiliaryGraph`, `theorem_2_approxPreservingReducible`, `theorem_2_approximating_budget_transfer`, `theorem_2_polyTime_transfer` | `Approximation.lean`, `ApproximationPolyTime.lean` |
| Observation 2 (`obs:getting_all_colourings`) | `main.tex:443–446` | `card_properColoringsFinset`, `observation_2_wordRAM`, `observation_2_wordRAM_no_isolated` | `FPTAlgorithm.lean`, `FPTWordRAMEnum.lean` |
| Lemma 4 (`lem:table_B`) | `main.tex:478–487` | `dpTable`, `dpTable_succ`, `lemma_4_dpEntry_wordRAM`, `lemma_4_dpEntry_wordRAM_pos` | `FPTAlgorithm.lean`, `FPTWordRAMDP.lean` |
| Algorithm 1 (`alg:bipartite_colour`) | `main.tex:489–511` | `dpTable`, `minDP`, `minDP_eq_minCost`, `fptTemporalProg` | `FPTAlgorithm.lean`, `FPTWordRAMSteps.lean` |
| Theorem 3 (`thm:fpt`) | `main.tex:527–535` | `minDP_eq_minCost`, `theorem_3_fpt_wordRAM` | `FPTAlgorithm.lean`, `FPTWordRAM.lean` |
| Proposition 2 (`prop:getting_the_colouring_from_b`) | `main.tex:540–549` | `cost_reconstructDP_eq_minCost`, `reconstructDP_isMinCost`, `proposition_2_reconstruct_wordRAM` | `FPTAlgorithm.lean`, `FPTWordRAM.lean` |
| Algorithm 2 (`alg:get_colour`) | `main.tex:551–574` | `dpPredecessor`, `backtrackAt`, `reconstructDP`, `backtrackStep`, `fptTemporalProg` | `FPTAlgorithm.lean`, `FPTWordRAMSteps.lean` |

## Module Structure

- `Papers/arxiv_2511_20338.lean`: root barrel module re-exporting all submodules.
- `Papers/arxiv_2511_20338/Defs.lean`: core temporal-graph, colouring-cost, `MinUnCut`, and
  encoded complexity/optimization definitions.
- `Papers/arxiv_2511_20338/NonBipartiteHardness.lean`: Observation 1 and Proposition 1.
- `Papers/arxiv_2511_20338/BipartiteHardness.lean`: `MinUnCut` `NP`-hardness, Lemma 1, and
  Theorem 1.
- `Papers/arxiv_2511_20338/Approximation.lean`: auxiliary graph `α(𝒢)`, Lemma 2, Lemma 3, and the
  `2`-factor optimum sandwich.
- `Papers/arxiv_2511_20338/ApproximationPolyTime.lean`: polynomial-time construction/rounding of
  `α(𝒢)` and Theorem 2 approximation transfer.
- `Papers/arxiv_2511_20338/FPTAlgorithm.lean`: combinatorial DP table `dpTable`, `minDP`, and
  backtracking reconstruction `reconstructDP`.
- `Papers/arxiv_2511_20338/FPTWordRAMLayout.lean`: CSR input encodings, Word-RAM workspace layouts,
  and exact `2 ^ c` doubling subroutine.
- `Papers/arxiv_2511_20338/FPTWordRAMBFS.lean`: linear-time bipartite CSR BFS component and
  `2`-colouring discovery on the Word-RAM.
- `Papers/arxiv_2511_20338/FPTWordRAMEnum.lean`: Gray-code-free bit-enumeration of all `2 ^ c`
  proper `2`-colourings and Observation 2 on the Word-RAM.
- `Papers/arxiv_2511_20338/FPTWordRAMDP.lean`: Hamming-distance DP transition and Lemma 4 on the
  Word-RAM.
- `Papers/arxiv_2511_20338/FPTWordRAMSteps.lean`: snapshot loop, final-column minimum, backtracking
  steps, and `Realizes` proof for `fptTemporalProg`.
- `Papers/arxiv_2511_20338/FPTWordRAMPhase1.lean`: Phase 1 snapshot-loop correctness and amortized
  query bound.
- `Papers/arxiv_2511_20338/FPTWordRAM.lean`: Phase 3 backtracking correctness, Theorem 3, and
  Proposition 2 on the Word-RAM.
- `Papers/arxiv_2511_20338/Witnesses.lean`: unconditional non-degenerate witnesses exercising all
  headline theorems on concrete graphs (`P₃`, `K₃`, and a lifetime-`2` `3`-vertex temporal graph
  with minimum cost `1`).

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Coloring`, `SimpleGraph.IsBipartite`,
  `SimpleGraph.IsAcyclic`, `SimpleGraph.ConnectedComponent`, `SimpleGraph.interedges`, and
  `hammingDist`.
- **Cslib & CslibFrontier**: `Cslib.Complexity.{Graph, KColoring, KColoring_npHard,
  ThreeColoring_npHard, MaxCut, MaxCut_npHard, NPHard, PolyTimeReducible,
  ApproxPreservingReducible, OptimizationProblem}`,
  `Turing.MultiTapeTM.ComputableInPolyTime`, `Cslib.WordRAM.{Program, Runs, step, State, Data,
  Fits, InputFits}`, `Cslib.WordRAM.Realization.{Realizes, Memory, iterate}`, and
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.{fillRange, copyRange}`.
