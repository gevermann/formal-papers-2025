# Fast and Simple Densest Subgraph with Predictions (`arXiv:2505.12600`)

Lean 4 (`v4.36.0`) formalization of the mathematical theorems, propositions, examples, and
deterministic linear-time Word-RAM algorithms in Thai Bui, Luan Nguyen, and Hoa T. Vu,
*"Fast and Simple Densest Subgraph with Predictions"* (`arXiv:2505.12600`).

All mathematical results in Sections 1 and 2 are proved unconditionally with zero `sorry` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and
zero extra axioms. Section 3 (`main.tex:503-609`, empirical evaluation on Twitch ego-networks and
Figures 3–5) consists of experimental measurements rather than mathematical claims and is outside
the scope of formal proof.

## Source & Attribution

- **Title**: *Fast and Simple Densest Subgraph with Predictions*
- **Author(s)**: Thai Bui, Luan Nguyen, Hoa T. Vu
- **Copyright**: Copyright © 2025 Thai Bui, Luan Nguyen, Hoa T. Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.12600 (`arXiv:2505.12600`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Formalized Results

Every declaration lives in `namespace Papers.arxiv_2505_12600` and is re-exported by
`Papers/arxiv-2505.12600.lean`.

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2505_12600.*`) | Notes |
| :--- | :--- | :--- |
| Undirected & directed densities, vertex scores, partial solutions (`main.tex:149-156, 232-235, 252, 385, 393`) | `inducedEdgeCount`, `subgraphDensity`, `IsDensestSubgraph`, `cliqueDensity`, `IsCliqueDensestSubgraph`, `undirectedScore`, `directedEdges`, `directedDensity`, `IsDirectedDensestSubgraph`, `directedOutScore`, `directedInScore`, `IsTopKSubset` | `subgraphDensity` is bridged to `PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree` (`subgraphDensity_eq_inducedAverageDegree_div_two`, `isDensestSubgraph_iff_maxAverageDegree`). |
| Figure 1 / complete bipartite pitfall (`fig:1`, `main.tex:164-192`) | `completeBipartiteGraph`, `completeBipartite_right_density_zero`, `completeBipartite_univ_isDensest`, `figure1_pitfall_K25` | Proves that `S = Y` in `K_{2, 5}` is a `(1 - 2/7)`-partial solution with density `0`, whereas Algorithm 1 recovers `H* = K_{2, 5}` of density `10 / 7`. |
| Proposition 1 (`prop:size-of-S-bar`, `main.tex:315-325`) | `prop_size_of_s_bar` | `|E(H* \ S)| ≤ ε |E(H*)|`. |
| Algorithm 1 & Theorem 1 (`alg:1`, `theorem:greedy-alg-for-simple-variant-of-dsp`, `main.tex:201-208, 250-259, 330-359`) | `algorithm1_edge_count_lower`, `algorithm1_density_lower_sharp`, `algorithm1_density_lower`, `theorem_undirected_densest_subgraph`, `undirectedProgram`, `undirectedProgram_computesListInTime`, `theorem1_wordRAM_end_to_end`, `theorem1_wordRAM_time_O_m` | Proves both the sharp `(1 - ε)^2 / (1 + ε)` bound and the `(1 - 3ε)` bound (for all `ε < 1`), binding the top-`k` augmentation `S ∪ U`, plus a deterministic `Cslib.WordRAM` program running in `≤ 19 m + 46 n + 65` instructions (`≤ 111 m + 65` without isolated vertices). |
| Proposition 2 (`prop:bound-on-the-number-of-inbetween-edges`, `main.tex:370-381`) | `prop_bound_inbetween_edges` | `|E(S*₁ \ S₁, S*₂ \ S₂)| ≤ √(ε₁ ε₂) |E(S*₁, S*₂)|`. |
| Algorithm 2 & Theorem 2 (`alg:dds`, `theorem:greedy-alg-for-directed-variant-of-dsp`, `main.tex:216-224, 383-446`) | `algorithm2_edge_count_lower`, `algorithm2_density_lower_sharp`, `algorithm2_density_lower`, `theorem_directed_densest_subgraph`, `directedProgram`, `directedProgram_computesListInTime`, `theorem2_wordRAM_end_to_end`, `theorem2_wordRAM_time_O_m` | Establishes the explicit `(1 - 3 · max ε₁ ε₂)` approximation factor (strengthening `1 - O(ε)`), binding `(S₁ ∪ U₁, S₂ ∪ U₂)`, plus a deterministic `Cslib.WordRAM` counting-sort implementation running in `≤ 19 m + 92 n + 125` instructions (`≤ 203 m + 125` without isolated vertices, improving the paper's `O(m + n log n)` proof sketch to `O(m + n)`). |
| Section 2.3 & Theorem 3 / Main result 2 (`theorem:greedy-alg-for-simple-variant-of-dsp-different-density`, `main.tex:232-239, 449-500`) | `prop_clique_density_s_bar`, `clique_edge_sq_lower`, `clique_density_subset_case`, `algorithm1_clique_density_lower_sharp`, `algorithm1_clique_density_lower`, `theorem_clique_densest_subgraph`, `theorem3_wordRAM_end_to_end`, `theorem3_wordRAM_time_O_m` | Proves the missed-edge bound `|E(H* \ S)| ≤ √ε |E(H*)|`, the `S ⊆ H*` case, the sharp `((1 - 2 √ε)(1 - ε) / (1 + ε))` bound, the `(1 - 3 √ε)` bound for all `ε < 1`, binding `S ∪ U`, and end-to-end linear-time Word-RAM execution via `undirectedProgram`. |
| Joint non-vacuity witnesses | `theorem1_nonvacuous_witness`, `theorem2_nonvacuous_witness`, `theorem3_nonvacuous_witness` | Concrete finite graphs (`K_4 ⊔ K_1`, directed `K_{4, 4}`, `K_{10} ⊔ K_1`) where all hypotheses hold simultaneously with strictly nonempty missed and false-positive vertex sets and positive approximation ratios. |

## Module Layout

- `Papers/arxiv-2505.12600.lean`: Root export module.
- `Papers/arxiv-2505.12600/Defs.lean`: Graph density objectives, optimality structures, vertex
  scores, `IsTopKSubset`, bridge to `PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree`, and
  shared cardinality and algebraic lemmas.
- `Papers/arxiv-2505.12600/Undirected.lean`: Section 2.1 (Proposition 1, Algorithm 1, Theorem 1),
  Figure 1 complete bipartite pitfall `K_{2, 5}`, and Theorem 1 non-vacuity witness.
- `Papers/arxiv-2505.12600/Directed.lean`: Section 2.2 (Proposition 2, Algorithm 2, Theorem 2) and
  Theorem 2 non-vacuity witness.
- `Papers/arxiv-2505.12600/CliqueDensity.lean`: Section 2.3 (clique-notion density `g(S) = |E(S)|^2 / |S|`,
  Theorem 3) and Theorem 3 non-vacuity witness.
- `Papers/arxiv-2505.12600/WordRAMTopK.lean`: Deterministic `O(n)` `Cslib.WordRAM` counting-sort
  top-`k` augmentation subroutine verified against `Cslib.Algorithms.CountingSort.position`.
- `Papers/arxiv-2505.12600/WordRAMUndirected.lean`: Deterministic `O(m + n)` (and `O(m)` without
  isolated vertices) Word-RAM program for Algorithm 1 and end-to-end Theorems 1 and 3.
- `Papers/arxiv-2505.12600/WordRAMDirected.lean`: Deterministic `O(m + n)` (and `O(m)` without
  isolated vertices) Word-RAM program for Algorithm 2 and end-to-end Theorem 2.

## Upstream Libraries Used

- **Mathlib**: `SimpleGraph`, `Digraph`, `Finset`, `Real.sqrt`, `Nat.floor`.
- **PaperLib**: `PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree` (`inducedAverageDegree`,
  `maxAverageDegree`, `exists_inducedAverageDegree_eq_maxAverageDegree`).
- **CslibFrontier**: `CslibFrontier.Algorithms.Sorting.Counting` (`Cslib.Algorithms.CountingSort.position`,
  `position_bijective`, `position_lt_key`) and `CslibFrontier.Computability.WordRAM.*`
  (`Cslib.WordRAM.Code`, `Program`, `ExecWithin`, `ExecutesList`, `Program.ComputesListInTime`,
  `logWidth`, `fits_of_lt_pow`).

## Scope & Implementation Notes

- **Rounding of the augmentation budget**: Using integer floor `k = ⌊(ε / (1 - ε)) |S|⌋₊` (clamped
  to `min n k` in the Word-RAM input) preserves both `|H* \ S| ≤ k` (since `|H* \ S|` is a natural
  number) and `k ≤ (ε / (1 - ε)) |S|`, avoiding any rounding slack.
- **Word-RAM runtime**: Because every vertex score is an integer in `{0, …, n}`, both
  `undirectedProgram` and `directedProgram` use exact counting sort (`topKAugmentCode`) rather than
  comparison sorting, executing deterministically in `O(m + n)` Word-RAM instructions (and hence
  `O(m)` whenever the input graph has no isolated vertices so `n ≤ 2 m`) at every logarithmic word
  width `w ≥ logWidth 3 (m + n + 2)`.
- **Generality**: `theorem_undirected_densest_subgraph`, `theorem_directed_densest_subgraph`, and
  `theorem_clique_densest_subgraph` hold for all real `ε < 1` (and `ε₁, ε₂ < 1`), strictly
  generalizing the paper's `0 < ε ≤ 1 / 2` and `ε₁, ε₂ < 1 / 2` ranges, and directly bind the
  greedy top-`k` augmentation (`S ∪ U` and `(S₁ ∪ U₁, S₂ ∪ U₂)`).
- **Experimental section**: Section 3 (`sec:experiments`, Twitch ego-network evaluation) reports
  empirical benchmarks rather than mathematical theorems and is not formalized.

## Formalization Notes

- **Author & version metadata**: The arXiv metadata and Lean module headers list three authors
  (`Thai Bui`, `Luan Nguyen`, `Hoa T. Vu`), whereas the bundled `main.tex` source lists only
  `Thai Bui` and `Hoa T. Vu` in `\author{...}` and does not record an explicit arXiv version
  suffix (`v1`/`v2`). The publication year in `formalization.yaml` is aligned to `2025` to match
  `arXiv:2505.12600` (May 2025) and the `2025` copyright year in `README.md` and the Lean module
  headers.
