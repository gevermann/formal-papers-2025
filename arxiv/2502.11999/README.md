# Algorithm Engineering of SSSP With Negative Edge Weights (`arXiv:2502.11999`)

Lean 4 formalization of the mathematical definitions, subroutines, main theoretical bound, and
benchmark instance constructions from *Algorithm Engineering of SSSP With Negative Edge Weights*
(`arXiv:2502.11999`) by Alejandro Cassis, Andreas Karrenbauer, André Nusser, and Paolo Luigi
Rinaldi.

## Source & Attribution

- **Title**: *Algorithm Engineering of SSSP With Negative Edge Weights*
- **Author(s)**: Alejandro Cassis, Andreas Karrenbauer, André Nusser, Paolo Luigi Rinaldi
- **Copyright**: Copyright © 2025 Alejandro Cassis, Andreas Karrenbauer, André Nusser, Paolo Luigi Rinaldi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11999 (`arXiv:2502.11999`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formal mathematical definition, lemma, algorithmic correctness claim, and instance
construction property in Sections 2–4 and Appendices A–B of `arXiv:2502.11999` is formalized and
proved unconditionally under standard Lean axioms. Section 5 (`Experiments`) reports empirical C++
benchmark measurements, runtime regressions, and plots, which are experimental evaluations rather
than mathematical theorems and are not formalized.

## Upstream Reuse

The formalization builds directly on canonical upstream adjacency-list graph and algorithm
developments without duplicating them:

- `CslibFrontier.Algorithms.Lean.BellmanFord.Basic` (`Walk`, `walkWeight`, `IsShortestDist`,
  `NegCycleReachable`, `bellmanFord`, `bellmanFord_eq_none_iff`,
  `isShortestDist_of_bellmanFord_eq_some`, `exists_nodup_walk_le`)
- `CslibFrontier.Algorithms.Lean.DFS.Basic`, `TopologicalSort`, `SCC` (`Edge`,
  `StronglyConnected`, `sccs`, `IsSCCCondensation`, `isSCCCondensation_sccs`, `indexComponents`,
  `IsSCCCondensation.indexComponents_eq_iff`, `IsSCCCondensation.indexComponents_lt_of_edge`)

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_11999/Defs.lean` | Graph operations (`G[C]`, `G_{≥ 0}`, `G^in`, `G^out`), balls, boundaries, `diam(G_{≥ 0})`, SSSP with Negative Weights, potentials, cycle mean, restricted graphs, and `κ(G)` |
| `Papers/arxiv_2502_11999/Johnson.lean` | Johnson's Trick (all three properties), implicit super-source potential, complete negative-weight SSSP solver, and restricted-graph cycle-mean / negative-cycle theorems |
| `Papers/arxiv_2502_11999/Subroutines.lean` | Executable implementations and correctness proofs for Algorithms 1–4 (`LazyDijkstra`, `FixDAGEdges`, `Decompose`, `RestrictedSSSP`), termination, negative-cycle detection, and `κ(G) + 1`-round bound |
| `Papers/arxiv_2502_11999/DiameterBound.lean` | Lemma 1 (`lem:diam_ub`: `κ(G) ≤ diam(G_{≥ 0})`), baseline bounds `|V|` and `|E^-|`, and concrete 5-vertex non-vacuity and strict-improvement witness |
| `Papers/arxiv_2502_11999/Instances.lean` | Appendix A generators (DAG augmentation, `RANDOM RESTRICTED`, `USA` potential shifts) and Appendix B `BAD` graph families (edge counts, acyclicity, restrictedness) |
| `Papers/arxiv_2502_11999.lean` | Root umbrella re-exporting all five modules |

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2502_11999` |
| :--- | :--- |
| Setting: `G[C]`, `G_{≥ 0}`, `G^in`, `B^{dir}_{≥ 0}(v,r)`, `∂B` (`L198-206`) | `inducedSubgraph`, `nonnegGraph`, `reverseGraph`, `Direction`, `directedGraph`, `nonnegDist`, `nonnegBall`, `ballBoundary`, `nonnegDiam` |
| Definition: SSSP with Negative Weights (`L209-211`) | `HasNegCycle`, `IsSSSPNegResult`, `solveSSSPNeg`, `solveSSSPNeg_spec` |
| Valid potentials & Johnson's Trick Facts 1–3 (`L212-220`) | `IsValidPotential`, `reweight`, `exists_validPotential_iff_not_hasNegCycle`, `reweight_preserves_walk_le`, `isShortestDist_reweight_iff`, `reconstruct_shortestDist` |
| Cycle mean & Definition: Restricted graphs (`L224-230`) | `cycleMean`, `IsSimpleCycle`, `HasMinCycleMeanGeOne`, `IsRestricted`, `hasMinCycleMeanGeOne_iff_closedWalk`, `IsRestricted.noNegCycle` |
| Implicit super-source potential (`L253-255`) | `superSourceAdj`, `implicitSourcePotential`, `implicitSourcePotential_eq_none_iff`, `implicitSourcePotential_spec` |
| Algorithm 1: `LazyDijkstra` (`alg:lazy_dijkstra`, `L241, 267-283, 426-428`) | `dijkstraPhase`, `dijkstraPhase_spec`, `lazyDijkstra`, `lazyDijkstra_spec`, `lazyDijkstra_eq_none_iff`, `lazyDijkstra_terminates_in_kappa_rounds` |
| Algorithm 2: `FixDAGEdges` (`alg:fix_dag_edges`, `L292-304, 397-400, 514`) | `minReweighted`, `fixDAGEdges`, `fixDAGEdges_spec`, `fixDAGEdges_isValidPotential`, `fixDAGEdges_sccs_isValidPotential`, `fixDAGEdges_acyclic_isValidPotential` |
| Algorithm 3: `Decompose` (`alg:decompose`, `L323-344`) | `removeCutEdges`, `DecomposeOutput`, `lightVertices`, `decomposeFromBalls`, `decomposeFromBalls_spec` |
| Algorithm 4: `RestrictedSSSP` (`alg:restricted_bcf`, `L241-243, 346-363, 420`) | `restrictedSSSP`, `restrictedSSSP_spec_full`, `restrictedSSSP_eq_none_iff`, `restrictedSSSP_spec`, `fixDAGEdges_after_recursive_sccs` |
| Parameter `κ(G)` and bounds `|V|`, `|E^-|` (`L382, 408-409, 448`) | `negEdgeCount`, `kappa`, `kappa_le_card`, `kappa_lt_card`, `totalNegEdges`, `kappa_le_totalNegEdges` |
| **Lemma 1 (Diameter upper bound)** (`lem:diam_ub`, `L450-468`) | `lemma_diam_ub`, `kappa_le_nonnegDiamNat`, `kappa_le_nonnegDiam_of_minCycleMean`, `kappa_le_min_card_diam`, `kappa_le_min_card_diam_negEdges`, `witnessGraph_nonvacuity` |
| Appendix A.1: Augmented `BAD` instances (`L718-742`) | `augmentDAG`, `augmentDAG_hasMinCycleMeanGeOne`, `augmentDAG_isRestricted` |
| Appendix A.2: `RANDOM RESTRICTED` generation (`L756-766`) | `randomRestrictedAdj`, `randomRestricted_isRestricted` |
| Appendix A.3: `USA` potential-shift construction (`L767-773`) | `usaShiftedAdj`, `usaShifted_edge_bounds`, `usaShifted_one_isRestricted` |
| Appendix B: `BAD-BFCT`, `BAD-GOR`, `BAD-RD`, `BAD-RDB`, `BAD-DFS` (`L792-1004`) | `badBFCT`, `badBFCT_acyclic`, `badBFCT_isRestricted`, `badBFCT_edgeCount`, `badGOR`, `badGOR_acyclic`, `badGOR_not_isRestricted`, `badGOR_edgeCount`, `badRD`, `badRDRestricted`, `badRDGen_acyclic`, `badRDRestricted_isRestricted`, `badRDGen_edgeCount`, `badRDB`, `badRDBRestricted`, `badRDBGen_acyclic`, `badRDBRestricted_isRestricted`, `badRDBGen_edgeCount`, `badDFS`, `badDFS_acyclic`, `badDFS_isRestricted`, `badDFS_edgeCount` |
