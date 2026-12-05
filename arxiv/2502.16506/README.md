# ShareDP: Finding `k` Disjoint Paths for Multiple Vertex Pairs

Lean 4 formalization of the problem definitions, split-graph augmenting-path theory, implicit merged split-graph, combined bidirectional BFS, and end-to-end `ShareDP` algorithm from Zhiqiu Yuan, Youhuan Li, Lei Zou, and Linglin Yang, *ShareDP: Finding k Disjoint Paths for Multiple Vertex Pairs* (`arXiv:2502.16506`).

## Source & Attribution

- **Title**: *ShareDP: Finding k Disjoint Paths for Multiple Vertex Pairs*
- **Author(s)**: Zhiqiu Yuan, Youhuan Li, Lei Zou, Linglin Yang
- **Copyright**: Copyright © 2025 Zhiqiu Yuan, Youhuan Li, Lei Zou, Linglin Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.16506 (`arXiv:2502.16506`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies the **Batch `k`-Disjoint Paths** problem on a directed graph `G = (V, E)`: given a parameter `k` and a batch `Q` of source-target vertex pairs `(s_q, t_q)`, return for each query `q ∈ Q` up to `k` distinct, pairwise internally vertex-disjoint simple directed `s_q`–`t_q` paths (finding `k` paths whenever `k` exist, and the maximum possible number otherwise).

Rather than running an independent split-graph augmenting-path search per query, `ShareDP` maintains an **implicit merged split-graph** over the original graph `G` using five query-set maps (`nexthops`, `prehops`, `isPinner`, `isS`, `isT`), executes **combined bidirectional BFS** with bitset/query-set propagation across all queries simultaneously, applies **batched edge-cancellation updates**, and extracts the final disjoint paths for every query from `isS` and `nexthops`.

### Upstream Libraries Reused

The formalization builds directly on canonical `Mathlib` and `CslibFrontier` graph and network-flow carriers and theorems:

- `Mathlib.Combinatorics.Digraph.Basic`: `Digraph`
- `CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity`: `Digraph.IsDipath`, `Digraph.InternallyDisjoint`, `Digraph.ArcDisjoint`, `Digraph.IsVertexCut`
- `CslibFrontier.Algorithms.Lean.MaxFlow.Basic`: `Cslib.Algorithms.Lean.MaxFlow.Network`, `Network.Flow`, `pathArcs`, `IsAugmentingPath`, `augment`, `value_augment`, `isMaxFlow_iff_not_exists_augmentingPath`
- `CslibFrontier.Algorithms.Lean.MaxFlow.Menger`: `Cslib.Algorithms.Lean.MaxFlow.exists_internallyDisjoint_iff_forall_isVertexCut`

### Module Architecture

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2502_16506.Defs` | Core definitions for `k`-disjoint paths (`IsIntermediate`, `IsPInner`, `IsKDisjointPaths`, `HasKDisjointPaths`, `BatchQuery`, `IsBatchKDPResult`) and split-graph structures (`SplitVertex`, `unitSplitNetwork`, `IsUnitVertexFlow`, `fullSplitDigraph`, `collapsedSplitDigraph`, `toggleEdge`, `crossArcs`, `augmentEdges`). |
| `Papers.arxiv_2502_16506.SplitGraph` | Embedding of unit vertex flows into `unitSplitNetwork` (`toSplitFlow`, `toSplitFlow_value`), exact equivalence between `fullSplitDigraph` dipaths and max-flow augmenting paths (`isDipath_fullSplitDigraph_iff_isAugmentingPath`), and constructive bijection of augmenting paths between the paper's collapsed split-graph (`collapsedSplitDigraph`) and `fullSplitDigraph` (`exists_collapsedSplitDigraph_dipath_iff_fullSplitDigraph`). |
| `Papers.arxiv_2502_16506.Augmentation` | Preservation of `IsUnitVertexFlow` and `+1` flow-value increment under sequential edge-cancellation augmentation (`augmentEdges_isUnitVertexFlow_and_value`), permutation invariance (`foldl_toggleEdge_eq_augmentEdges_of_perm`), multiplicity bound (`count_crossArcs_le_two`), constructive path extraction (`extractPathsOfList`, `extractPaths`, `extractPaths_isKDisjointPaths`), single-query completeness (`exists_fullSplitDigraph_dipath_iff_hasKDisjointPaths_succ`, `exists_collapsedSplitDigraph_dipath_iff_hasKDisjointPaths_succ`), and Menger duality (`hasKDisjointPaths_iff_forall_isVertexCut`). |
| `Papers.arxiv_2502_16506.MergedGraph` | Implicit merged split-graph state (`MergedSplitState`, `initMergedState`, `queryEdges`, `IsValidMergedState`), query-set neighbor retrieval (`mergedOutNeighbors`, `mergedInNeighbors`, `collapsedMergedOutNeighbors`) with exact per-query projection theorems (`mem_mergedOutNeighbors_iff`, `mem_mergedInNeighbors_iff`, `mem_collapsedMergedOutNeighbors_iff`), and batched edge-cancellation updates (`batchToggleEdge`, `refreshPinnerOfList`, `batchAugmentOfList`, `batchAugmentOfList_spec`). |
| `Papers.arxiv_2502_16506.ShareDP` | Combined bidirectional BFS (`BiBFSState`, `initBiBFS`, `forwardWave`, `backwardWave`, `sharedBiBFSOfList`, `reconstructPath`) with soundness, completeness, and batch-sharing equivalence (`sharedBiBFSOfList_sound`, `sharedBiBFSOfList_complete`, `sharedBiBFSOfList_isSome_iff`), plus the full computable `shareDPOfList` and polymorphic `shareDP` algorithms with end-to-end correctness, completeness, and Menger duality (`shareDPStateOfList_spec`, `shareDPOfList_satisfies_batchKDP`, `shareDP_satisfies_batchKDP`, `shareDP_sound`, `shareDP_length_eq_iff`, `shareDP_length_eq_iff_forall_isVertexCut`). |
| `Papers.arxiv_2502_16506.Examples` | Concrete non-degenerate intended-domain witnesses: an 8-vertex 3-query multi-pair graph (`demoGraph`, `demoQueries`) exercising the Suurballe edge-reversal trap (`demoTrapFlow_augment_and_extract`), vertex cuts (`demoQueries_exact_counts`), and batch `shareDP` execution (`shareDP_demo_spec`, `demo_validMergedState_nonvacuous`), plus a 7-vertex residual 3-cycle witness (`cycleWitness_augment_and_extract`). |
| `Papers.arxiv_2502_16506` | Root re-export module. |

### Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2502_16506`.

| Paper Section / Component (`main.tex`) | Lean Declaration(s) |
| --- | --- |
| Sec. 2 (`sec:problemdef`, `main.tex:226-241`): Intermediate & `$P$-inner` vertices, `k`-disjoint paths, Batch `k`DP | `IsIntermediate`, `IsPInner`, `pathSetVertices`, `pathSetEdges`, `IsKDisjointPaths`, `HasKDisjointPaths`, `BatchQuery`, `IsBatchKDPResult`, `isKDisjointPaths_iff_internallyDisjoint_and_arcDisjoint` |
| Sec. 4 (`sec:splitgraph`, `main.tex:286-291`): Split-graph `𝒢_{G, P}` and residual equivalence | `SplitVertex`, `unitSplitNetwork`, `IsUnitVertexFlow`, `fullSplitDigraph`, `enterNode`, `collapsedSplitDigraph`, `toSplitFlow`, `isDipath_fullSplitDigraph_iff_isAugmentingPath`, `exists_collapsedSplitDigraph_dipath_iff_fullSplitDigraph` |
| Sec. 4 (`main.tex:293-330`): Iterative augmenting-path baseline, edge cancellation, path extraction, completeness | `toggleEdge`, `augmentEdges`, `augmentEdges_isUnitVertexFlow_and_value`, `extractPathsOfList`, `extractPaths`, `extractPaths_isKDisjointPaths`, `exists_fullSplitDigraph_dipath_iff_hasKDisjointPaths_succ`, `exists_collapsedSplitDigraph_dipath_iff_hasKDisjointPaths_succ`, `hasKDisjointPaths_iff_forall_isVertexCut` |
| Sec. 5.1–5.2 (`sec:approach_algo`, `main.tex:374-384`): Implicit merged split-graph (`nexthops`, `prehops`, `isPinner`, `isS`, `isT`) and query-set neighbor retrieval | `MergedSplitState`, `initMergedState`, `queryEdges`, `IsValidMergedState`, `mergedOutNeighbors`, `mergedInNeighbors`, `collapsedMergedOutNeighbors`, `mem_mergedOutNeighbors_iff`, `mem_mergedInNeighbors_iff`, `mem_collapsedMergedOutNeighbors_iff` |
| Sec. 5.2 & Alg. 1 (`main.tex:385-396, 610-642`): Combined bidirectional BFS & path reconstruction | `BiBFSState`, `initBiBFS`, `forwardExpandEdge`, `forwardExpandFrontier`, `forwardWave`, `backwardExpandEdge`, `backwardExpandFrontier`, `backwardWave`, `sharedBiBFSLoop`, `sharedBiBFSOfList`, `reconstructPath`, `sharedBiBFSOfList_sound`, `sharedBiBFSOfList_complete`, `sharedBiBFSOfList_isSome_iff` |
| Alg. 1 (`main.tex:643-644`): Batched edge-cancellation update of merged split-graph | `batchToggleEdge`, `refreshPinnerOfList`, `batchAugmentOfList`, `batchAugmentOfList_spec` |
| Alg. 1 (`alg:shareDP`, `main.tex:601-647`): Complete `ShareDP` algorithm and end-to-end correctness | `shareDPIterOfList`, `shareDPStateOfList`, `shareDPOfList`, `shareDP`, `shareDPStateOfList_spec`, `shareDPOfList_satisfies_batchKDP`, `shareDP_satisfies_batchKDP`, `shareDP_sound`, `shareDP_length_eq_iff`, `shareDP_length_eq_iff_forall_isVertexCut` |

## Formalization Notes

1. **Algorithmic paper structure**: `arXiv:2502.16506` is a graph-algorithms and systems paper without numbered theorem or lemma environments; its compiled LaTeX source (`main.tex`) specifies the Batch `k`DP problem (Section 2), the split-graph construction and augmenting-path baseline (Section 4), the implicit merged split-graph and combined bidirectional BFS design (Section 5), and `Algorithm 1: ShareDP` (Appendix A). The formalization encodes these data structures and algorithms directly and proves their full mathematical correctness, completeness, batch-projection equivalence, and Menger vertex-cut duality.
2. **Omitted appendix sub-procedure listings**: The prose in `main.tex` references `Alg.~\ref{alg:get_nbr}` (`main.tex:380`) and `Alg.~\ref{alg:expandFrontier}` (`main.tex:393, 626`), whose standalone pseudocode blocks are not present in the staged `arXiv:2502.16506` LaTeX source. Both operations are completely specified by the text of Section 5.2 (`main.tex:374-396`) and Algorithm 1 (`main.tex:601-647`), and are formalized directly from those compiled descriptions as `mergedOutNeighbors`, `mergedInNeighbors`, `collapsedMergedOutNeighbors`, `forwardExpandFrontier`, and `backwardExpandFrontier`.
3. **Residual cycles under split-graph edge cancellation**: Applying symmetric-difference edge cancellation (`main.tex:643`) along a valid split-graph augmenting path preserves unit vertex capacity and increments the `s`–`t` flow value by `1`, but can leave a disconnected directed cycle of length at least `3` in the active edge set. The invariant `IsUnitVertexFlow` accommodates such residual cycles directly, and `extractPathsOfList` / `extractPaths` (following `isS` and `nexthops` as in `main.tex:646`) ignores disconnected cycles while extracting the exact `flowValue s F` internally vertex-disjoint simple `s`–`t` paths. The concrete 7-vertex witness `cycleWitness_augment_and_extract` in `Examples.lean` demonstrates this behavior explicitly.
4. **Standard non-degeneracy hypotheses**: Every query pair is assumed to satisfy `(qs q).src ≠ (qs q).tgt` (`hqs`), matching the standard setting of internally vertex-disjoint simple paths. The end-to-end correctness and completeness theorems (`shareDP_satisfies_batchKDP`, `shareDP_sound`, `shareDP_length_eq_iff`) hold even when the direct arc `((qs q).src, (qs q).tgt)` is present in `G`; only the vertex-cut Menger characterization (`shareDP_length_eq_iff_forall_isVertexCut` and `hasKDisjointPaths_iff_forall_isVertexCut`) assumes `¬ G.Adj s t`, since a direct `s`–`t` edge cannot be blocked by removing intermediate vertices.
