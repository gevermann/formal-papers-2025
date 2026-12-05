# An Improved Approximation Algorithm for the Capacitated Arc Routing Problem

Lean 4 (`v4.36.0`) formalization of Jingyang Zhao and Mingyu Xiao, *An Improved Approximation
Algorithm for the Capacitated Arc Routing Problem* (`arXiv:2508.05471v1`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
megatheorem axioms.

## Source & Attribution

- **Title**: *An Improved Approximation Algorithm for the Capacitated Arc Routing Problem*
- **Author(s)**: Jingyang Zhao, Mingyu Xiao
- **Copyright**: Copyright © 2025 Jingyang Zhao, Mingyu Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.05471v1 (`arXiv:2508.05471v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Design

This formalization covers all definitions, algorithms, lemmas, claims, theorems, remarks, and
numerical Table 1 values of the paper (`arXiv:2508.05471v1`) for unit-demand (equal-demand)
metric CARP with vehicle capacity $k \ge 1$ on finite vertex-disjoint customer edges
$E^* \subseteq \binom{V}{2}$ with depot $v_0$ (`none : Option V`).

- **Matching subroutine & running time:** Mirroring
  `CslibFrontier.Algorithms.Lean.TSP.Christofides`, Algorithm 1 and the Section 6 single-tour
  algorithm are formalized both parametrically (`carpAlgorithmWith`, `single_tour_H1With_approx_ratio`,
  accepting any exact minimum-cost perfect matching subroutine satisfying `IsMinPerfectMatchingOn`)
  and unconditionally (`carpAlgorithm`, `single_tour_H1_approx_ratio`, instantiated with the verified
  exhaustive solver `minPerfectMatchingReal`). Because Edmonds' $O(n^3)$ blossom algorithm is not
  formalized in `Mathlib` or `CslibFrontier`, the formalization certifies solution feasibility and
  approximation ratios rather than polynomial running-time complexity.

## Formalization Notes

- **Proof architecture for Lemma 7 & Theorem 1:** All theorem, lemma, and claim statements in
  the paper hold unconditionally for all $k \ge 1$. In `Analysis.lean`, rather than moving `min`
  inside the sum over tours in Eq. (4) or arguing piecewise linearity at fixed $\alpha$, we prove
  Lemma 7 and Theorem 1 directly via the exact Lagrangian convex combination
  $\lambda(k) f(\vec{\alpha}) + (1 - \lambda(k)) g(\vec{\alpha})$ with
  $\lambda(k) = \frac{2(2k\tilde{l} - \tilde{l}^2 - \tilde{l} - k + 1)}{(k - 1)(4\tilde{l} - 1)} \in (0, 1)$
  for $k \ge 2$, which bounds every tour simultaneously through two nonnegative rearrangement
  identities at $\tilde{l}$ and $\tilde{l} + 1$.
- **Lemma numbering in Sections 5 and 6:** In Section 5, Lemma 6 is restated using a custom
  display macro that prints "Lemma 6" while advancing LaTeX's internal lemma counter to 8. As a
  result, the Section 6 lemma ($c(H_1) \le \mathrm{OPT} + 2\,\mathrm{MST} - 2c(E^*)$) compiles as
  **Lemma 9**, and we refer to it as Lemma 9 below.

## Upstream Library Reuse

All new declarations live in `namespace Papers.arxiv_2508_05471` and build directly on:

- **`CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph`** (`WeightedEdge`, `edgePartition`,
  `edgePartitionFrom`, `IsAcyclic`, `IsAcyclicFrom`, `kruskalLoop`, `kruskalLoop_isAcyclic`,
  `kruskalLoop_numComponents`, `kruskalLoop_min_weight`, `totalWeight`, `sortEdges`) for the
  constrained minimum spanning tree $T_{\mathrm{MST}}$ (`SpanningTree.lean`) and component
  connection $F$ (`RPP.lean`).
- **`CslibFrontier.Algorithms.Lean.Euler.Hierholzer`** (`hierholzer`, `hierholzer_isEulerian`,
  `IsEulerianTrail`, `degree`, `even_card_odd_degree`, `EdgeReachable`) for Eulerian tours in
  `H₁` and `H₂` (`RPP.lean`).
- **`CslibFrontier.Algorithms.Lean.Graph.PerfectMatching`** (`endpoints`, `toUndirected`,
  `IsPerfectMatching`) for minimum-cost perfect matchings (`Matching.lean`, `RPP.lean`).
- **`CslibFrontier.Algorithms.Lean.List.ConsecutivePairs`** (`List.consecutivePairs` and walk
  append/sublist lemmas) for metric walk costs and shortcutting (`Defs.lean`, `Shortcutting.lean`).
- **`Mathlib`** (`SimpleGraph.IsTree`, `SimpleGraph.Connected`, `Sym2`, `Finset`, `Real.sqrt`,
  `Asymptotics.IsTheta`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2508_05471.lean`](Papers/arxiv_2508_05471/) | Public umbrella re-exporting all 8 submodules. |
| [`Defs.lean`](Papers/arxiv_2508_05471/Defs.lean) | `CARPInstance`, `IsUnitDemand`, `IsTour`, `IsRPPTour`, `IsCanonicalTour`, `IsValidCARPSolution`, `IsCanonicalSolution`, `optRPPCost`, `optCARPCost`, `delta`, `customersCost`, `mstCost`, `mstTourCost`. |
| [`Shortcutting.lean`](Papers/arxiv_2508_05471/Shortcutting.lean) | `E*`-preserving canonical shortcutting (`shortcutTourPairs`), optimal canonical RPP/CARP existence, and Lemma 2. |
| [`JITP.lean`](Papers/arxiv_2508_05471/JITP.lean) | Shift-averaging split algorithm (`chunkByShift`, `jitpCanonical`, `jitp`) and Lemma 1. |
| [`Matching.lean`](Papers/arxiv_2508_05471/Matching.lean) | `IsMinPerfectMatchingOn`, `minPerfectMatchingReal`, half-tour matching bound, and metric $T$-join matching lemma. |
| [`SpanningTree.lean`](Papers/arxiv_2508_05471/SpanningTree.lean) | Kruskal constrained MST (`constrainedMST`, `totalWeight_mstAllEdges_eq_mstCost`), path-tree helper, and Lemma 5. |
| [`RPP.lean`](Papers/arxiv_2508_05471/RPP.lean) | RPP tours `rppTourH1` / `rppTourH2`, Algorithm 1 (`carpAlgorithmWith` / `carpAlgorithm`), Lemmas 3, 4, and 9. |
| [`TourBounds.lean`](Papers/arxiv_2508_05471/TourBounds.lean) | Cyclic tour vertex indexing, parameters `tourAlpha` / `tourBeta`, Claims 1–4, and Lemma 6. |
| [`Analysis.lean`](Papers/arxiv_2508_05471/Analysis.lean) | `tau`, `eta`, `lTilde`, `approxRatio`, `optRatioSup`, Lagrangian bound, Lemma 7, Theorem 1, Section 6 single-tour theorem, asymptotics, Remark 1, Table 1, and `Fin 6` non-vacuity witness. |

## Paper-to-Lean Correspondence

All declarations below are in `namespace Papers.arxiv_2508_05471`.

| Paper item (`arXiv:2508.05471v1`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (CARP) | `CARPInstance`, `CARPInstance.IsUnitDemand`, `CARPInstance.IsValidCARPSolution` | `Defs.lean` |
| Property (5) (Section 2) | `CARPInstance.IsCanonicalSolution.pairwise_inter_vertices` | `Defs.lean` |
| Lemma 1 (JITP cost bound) | `CARPInstance.jitp_isValid`, `CARPInstance.solCost_jitp_le` | `JITP.lean` |
| Algorithm 1 (CARP approximation algorithm) | `CARPInstance.carpAlgorithmWith`, `CARPInstance.carpAlgorithm`, `CARPInstance.carpAlgorithm_isValid` | `RPP.lean` |
| Lemma 2 (OPT lower bounds) | `CARPInstance.two_div_capacity_mul_delta_le_opt`, `CARPInstance.optRPPCost_le_optCARPCost` | `Shortcutting.lean` |
| Lemma 3 (Upper bound on $H_1$) | `CARPInstance.walkCost_rppTourH1With_le`, `CARPInstance.walkCost_rppTourH1_le` | `RPP.lean` |
| Lemma 4 (Upper bound on $H_2$) & Eqs. (1)–(3) | `CARPInstance.walkCost_rppTourH2With_le_sum`, `CARPInstance.customersCost_add_matchingCost_le_opt`, `CARPInstance.totalWeight_connectWeightedEdges_le`, `CARPInstance.walkCost_rppTourH2With_le`, `CARPInstance.walkCost_rppTourH2_le` | `RPP.lean` |
| Lemma 5 (Tour decomposition of $\delta$ and $\mathrm{MST}$) | `CARPInstance.delta_eq_sum_canonical`, `CARPInstance.customersCost_eq_sum_canonical`, `CARPInstance.mstCost_le_sum_mstTourCost` | `SpanningTree.lean` |
| Lemma 6 (Per-tour parameter bounds; restated in Section 5) | `CARPInstance.exists_tour_params`, `CARPInstance.mstTourCost_le_one_sub_max_half_tourAlpha` | `TourBounds.lean` |
| Claims 1–4 (Section 5 odd/even tour bounds) | `CARPInstance.claim1_odd_mst`, `CARPInstance.claim2_odd_delta`, `CARPInstance.claim3_even_mst`, `CARPInstance.claim4_even_delta` | `TourBounds.lean` |
| Lemma 7 & Eq. (13) (Max-min ratio bound) | `CARPInstance.solCost_carpAlgorithmWith_le_optRatioSup`, `CARPInstance.solCost_carpAlgorithm_le_optRatioSup`, `sSup_min_fObj_gObj_eq_optRatioSup` | `Analysis.lean` |
| Theorem 1 (Main approximation ratio) | `optRatioSup_eq_approxRatio`, `CARPInstance.carpAlgorithmWith_approx_ratio`, `CARPInstance.carpAlgorithm_approx_ratio` | `Analysis.lean` |
| Asymptotics & Jansen comparison (Sections 1.2 & 4) | `approxRatio_lt_jansen`, `five_halves_sub_approxRatio_bounds`, `five_halves_sub_approxRatio_isTheta` | `Analysis.lean` |
| Remark 1 (CVRP special case) | `lHat`, `cvrpRatio`, `remark1_cvrp_ratio` | `Analysis.lean` |
| Table 1 (Approximation ratios for $k = 2,\dots,8$) | `approxRatio_two`, `approxRatio_three`, `approxRatio_four`, `approxRatio_five`, `approxRatio_six`, `approxRatio_seven`, `approxRatio_eight` | `Analysis.lean` |
| Section 6 Lemma 9 (Single-tour $H_1$ bound) & single-tour ratio | `CARPInstance.walkCost_rppTourH1With_le_rpp2_bound`, `CARPInstance.walkCost_rppTourH1_le_rpp2`, `CARPInstance.single_tour_H1With_approx_ratio`, `CARPInstance.single_tour_H1_approx_ratio` | `RPP.lean`, `Analysis.lean` |
| Joint non-vacuity witness | `sampleCARPInstance`, `theorem1_nonvacuous_witness` | `Analysis.lean` |
