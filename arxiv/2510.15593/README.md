# Temporal Graph Reconfiguration for Always-Connected Graphs

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of:

> Paul Sievers, George Skretas, and Georg Tennigkeit,
> *Temporal Graph Reconfiguration for Always-Connected Graphs*, `arXiv:2510.15593`.

Every compiled definition, lemma, and theorem in `main.tex` is formalized in `namespace Papers.arxiv_2510_15593`, including the characterization of reconfigurability via changeability, the `2 M²` sequence-length bound and `O(M³)` work bound, the complexity-theoretic membership `LCR ∈ P` in `Cslib.Complexity`, and the NP-hardness of `LCSR` even for temporal graphs of lifetime `T = 2` via a polynomial-time Karp reduction from `VertexCover`. Two subtle proof-level discrepancies in the compiled preprint (`Cross` allowing `e' = e`, and literal mirroring in `lm:difference` when `T ≥ 3`) are witnessed on concrete always-connected temporal graphs and sharply repaired without weakening any headline result; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Temporal Graph Reconfiguration for Always-Connected Graphs*
- **Author(s)**: Paul Sievers, George Skretas, Georg Tennigkeit
- **Copyright**: Copyright © 2025 Paul Sievers, George Skretas, Georg Tennigkeit (the compiled source TeX retains the unedited LIPIcs template placeholder `\Copyright{Jane Open Access and Joan R. Public}` at `main.tex:68`).
- **Source**: https://arxiv.org/abs/2510.15593 (`arXiv:2510.15593`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2510_15593` and are re-exported by `Papers/arxiv_2510_15593.lean`:

- `Papers/arxiv_2510_15593/Defs.lean`: Temporal graphs `TemporalGraph V T`, `AlwaysConnected`, `IsBridge`, `IsNonBridge`, single-edge relabeling `RelabelStep`, `ValidStep`, `ValidReconfSeq`, `seqLength`, `Reconfigurable`, `SameEdgeMultiplicity`, `edgeCount`, `diffEdges`, and `diffCount`.
- `Papers/arxiv_2510_15593/ReachabilityPartition.lean`: Reachability components `reachComp`, crossing edges `IsCrossingEdge`, Lemma `lm:cut_edges`, and Lemma `lm:reachability_partition_unchanged`.
- `Papers/arxiv_2510_15593/Changeability.lean`: `k`-changeability (`CanTurnNonBridgeIn`, `IsKChangeable`, `IsChangeable`, `IsUnchangeable`), Lemma `lm:reach_part_change`, Lemma `lm:continuity`, Lemma `lm:change` (`strictCross`, `changeLevel`, `changeAlgorithmWork_le`, `exists_isChangeChain`, `applyOps_chainToOps_spec`), and the same-edge crossing witness `TemporalGraph.same_edge_cross_relabel_invalid_example`.
- `Papers/arxiv_2510_15593/DecisionAlgorithm.lean`: Repaired Lemma `lm:difference` (`decreaseDifference_exists`, `differenceAlgorithmWork_le`), Theorem `thm:main_result` (`reconfigurable_iff_all_diff_changeable`, `exists_validReconfSeq_length_le_two_mul_diff_mul_edgeCount`, `exists_validReconfSeq_length_le_two_mul_sq`, `mainAlgorithmWork_le`), the parallel-mirroring counterexample `TemporalGraph.literal_difference_algorithm_counterexample`, and the unreconfigurable non-vacuity witness `TemporalGraph.nonVacuity_unreconfigurable_example`.
- `Papers/arxiv_2510_15593/Complexity.lean`: Binary-encoded decision problems `LCR` and `LCSR`, executable decider `decideLCR`, correctness `decideLCR_eq_true_iff`, polynomial-time computability `computableInPolyTime_decideLCR`, and `LCR_mem_P : LCR ∈ Cslib.Complexity.P encLCRInstance`.
- `Papers/arxiv_2510_15593/HardnessGadget.lean`: Normalized input graphs `NormalizedGraph`, Section 4 gadget `GadgetVertex` on `3 n + 7 m` vertices (`gadgetGraph₁`, `gadgetGraph₂`), always-connectedness proofs, and the forward direction `VC ⇒ LCSR` (`NormalizedGraph.exists_validReconfSeq_of_vertexCover`).
- `Papers/arxiv_2510_15593/HardnessReverse.lean`: Reverse direction `LCSR ⇒ VC` (`NormalizedGraph.exists_vertexCover_of_validReconfSeq`) and full combinatorial equivalence `NormalizedGraph.exists_vertexCover_iff_exists_reconfSeq_le`.
- `Papers/arxiv_2510_15593/Hardness.lean`: Explicit polynomial-time Karp reduction `vertexCoverToLCSR`, standing properties (`vertexCoverToLCSR_lifetime`, `vertexCoverToLCSR_alwaysConnected`), reduction correctness (`vertexCoverToLCSR_mem_iff`), polynomial-time computability (`computableInPolyTime_vertexCoverToLCSR`), and Section 4 NP-hardness (`LCSR_npHard`, `LCSR_lifetime_two_npHard`).

## Upstream Library Reuse

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.IsBridge`, `SimpleGraph.deleteEdges`, `SimpleGraph.ConnectedComponent`, `Sym2`, `Finset`, `Fintype`, `Nat.card`.
- **`Cslib` / `CslibFrontier`**: Multi-tape Turing machine complexity classes and reductions (`Cslib.Complexity.P`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.VertexCover`, `Cslib.Complexity.VertexCoverInstance`, `Cslib.Complexity.VertexCover_npHard`), polynomial-time combinators (`Turing.MultiTapeTM.ComputableInPolyTime`), and binary encodings (`encNat`, `encPair`, `encList`, `encUnary`).

## Formalization Map

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2510_15593.*`) | Module |
| :--- | :--- | :--- |
| Temporal graph, snapshots, always-connected, bridges, edge relabeling, valid reconfiguration sequence, multiplicity, difference (§2, `main.tex:167-179`) | `TemporalGraph`, `TemporalGraph.edges`, `TemporalGraph.AlwaysConnected`, `TemporalGraph.IsBridge`, `TemporalGraph.IsNonBridge`, `TemporalGraph.RelabelStep`, `TemporalGraph.ValidStep`, `TemporalGraph.ValidReconfSeq`, `TemporalGraph.seqLength`, `TemporalGraph.Reconfigurable`, `TemporalGraph.SameEdgeMultiplicity`, `TemporalGraph.edgeCount`, `TemporalGraph.diffEdges`, `TemporalGraph.diffCount` | `Defs.lean` |
| Definition: Reachability Partition & Crossing Edge (§3, `main.tex:196-205`) | `TemporalGraph.reachComp`, `TemporalGraph.disjoint_reachComp`, `TemporalGraph.union_reachComp_eq_univ`, `TemporalGraph.natCard_connectedComponent_deleteEdges_bridge`, `TemporalGraph.IsCrossingEdge` | `ReachabilityPartition.lean` |
| Lemma `lm:cut_edges`: Bridges and Reachability Partition (`main.tex:215-230`) | `TemporalGraph.relabel_turns_bridge_to_nonBridge_iff` | `ReachabilityPartition.lean` |
| Lemma `lm:reachability_partition_unchanged`: Reachability Partition invariant (`main.tex:234-253`) | `TemporalGraph.reachComp_relabel_eq_of_isBridge`, `TemporalGraph.isCrossingEdge_relabel_iff_of_isBridge`, `TemporalGraph.reachComp_eq_of_validReconfSeq_isBridge`, `TemporalGraph.isCrossingEdge_iff_of_validReconfSeq_isBridge` | `ReachabilityPartition.lean` |
| Definition: `$k$-Changeable Edge` (`main.tex:279-281`) | `TemporalGraph.CanTurnNonBridgeIn`, `TemporalGraph.IsKChangeable`, `TemporalGraph.IsChangeable`, `TemporalGraph.IsUnchangeable` | `Changeability.lean` |
| Lemma `lm:reach_part_change`: Reachability Partition and `$k$-changeability` (`main.tex:294-304`) | `TemporalGraph.isKChangeable_succ_iff`, `TemporalGraph.isKChangeable_succ_iff_strict` | `Changeability.lean` |
| Lemma `lm:continuity`: Continuity of Changeable Edges (`main.tex:308-317`) | `TemporalGraph.unchangeable_of_partition` | `Changeability.lean` |
| Lemma `lm:change`: `$\Change$` is computable in Polynomial-Time (`main.tex:321-343`) | `TemporalGraph.strictCross`, `TemporalGraph.changeLevel`, `TemporalGraph.mem_changeLevel_iff`, `TemporalGraph.isKChangeable_lt_edgeCount`, `TemporalGraph.changeAlgorithmWork_le`, `TemporalGraph.exists_isChangeChain`, `TemporalGraph.applyOps_chainToOps_spec` | `Changeability.lean` |
| Lemma `lm:difference`: Sequence for decreasing difference (`main.tex:349-367`) | `TemporalGraph.decreaseDifference_exists`, `TemporalGraph.differenceAlgorithmWork_le` | `DecisionAlgorithm.lean` |
| Theorem `thm:main_result`: Finding a reconfiguration sequence in polynomial-time (`main.tex:263-266, 371-381`) | `TemporalGraph.reconfigurable_iff_all_diff_changeable`, `TemporalGraph.exists_validReconfSeq_length_le_two_mul_diff_mul_edgeCount`, `TemporalGraph.exists_validReconfSeq_length_le_two_mul_sq`, `TemporalGraph.mainAlgorithmWork_le`, `decideLCR`, `decideLCR_eq_true_iff`, `computableInPolyTime_decideLCR`, `LCR_mem_P` | `DecisionAlgorithm.lean`, `Complexity.lean` |
| Section 4 Construction & `VC ⇒ LCSR` (`main.tex:394-444`) | `NormalizedGraph`, `GadgetVertex`, `NormalizedGraph.gadgetGraph₁`, `NormalizedGraph.gadgetGraph₂`, `NormalizedGraph.gadgetGraph₁_alwaysConnected`, `NormalizedGraph.gadgetGraph₂_alwaysConnected`, `NormalizedGraph.exists_validReconfSeq_of_vertexCover` | `HardnessGadget.lean` |
| Section 4 `LCSR ⇒ VC` & equivalence (`main.tex:446-471`) | `NormalizedGraph.exists_vertexCover_of_validReconfSeq`, `NormalizedGraph.exists_vertexCover_iff_exists_reconfSeq_le` | `HardnessReverse.lean` |
| Section 4 Theorem: `LCSR` is NP-hard, even for lifetime `$T = 2$` (`main.tex:386-390`) | `LCSR`, `vertexCoverToLCSR`, `vertexCoverToLCSR_lifetime`, `vertexCoverToLCSR_alwaysConnected`, `vertexCoverToLCSR_mem_iff`, `computableInPolyTime_vertexCoverToLCSR`, `polyTimeReducible_VertexCover_LCSR`, `polyTimeReducible_VertexCover_LCSR_lifetime_two`, `LCSR_npHard`, `LCSR_lifetime_two_npHard` | `Complexity.lean`, `Hardness.lean` |

## Formalization Notes

1. **Excluding same-edge self-crossings in `Cross` (`main.tex:202, 321, 329, 340`, `arXiv:2510.15593`).**
   The definition of crossing edge at `main.tex:202` and `Cross(e, t)` at `main.tex:321` does not exclude the case `e' = e` (the same static edge present at a different timestamp `t' ≠ t`). When `(e, t)` is a bridge and `(e, t')` is a non-bridge, `{u, v}` trivially has one endpoint in `Comp(u, e, t)` and the other in `Comp(v, e, t)`, yet relabeling `(e, t') → (e, t)` is not a valid simple-graph edge relabeling because `(e, t)` is already present in snapshot `t`. This is witnessed by `Papers.arxiv_2510_15593.TemporalGraph.same_edge_cross_relabel_invalid_example` (`Changeability.lean`) on the 3-vertex, 2-snapshot always-connected graph `TemporalGraph.sameEdgeCrossWitnessGraph`. Consequently, back-reference reconstruction in Lemma `lm:change` (`main.tex:329, 340`) requires restricting `Cross` to strict crossings with `e' ≠ e` (`TemporalGraph.strictCross`, equivalently `e' ∉ 𝒢(t)`), proved in `isKChangeable_succ_iff_strict`, `mem_changeLevel_iff`, and `applyOps_chainToOps_spec` while preserving the `O(M²)` work bound (`changeAlgorithmWork_le`). Meanwhile, the existential statement of Lemma `lm:reach_part_change` itself still holds as written (`isKChangeable_succ_iff`), because any cycle in `𝒢'(t')` witnessing that `(e, t')` is a non-bridge also contains a distinct non-bridge edge `e'' ≠ e` crossing the reachability partition of `(e, t)`.

2. **Parallel-edge mirroring in Lemma `lm:difference` (`main.tex:351-367`, `arXiv:2510.15593`).**
   In the proof of Lemma `lm:difference`, the algorithm applies the exact relabeling sequence `(𝒢₁⁰, …, 𝒢₁ᵏ)` turning a minimum-level differing edge `(e, t) ∈ ℰ₁ \ ℰ₂` into a non-bridge directly to `𝒢₂`. When `T ≥ 3` and some static edge `e'` has multiplicity `≥ 2`, a relabeling step `(e', t') → (e', t'')` that is valid on `𝒢₁ʲ` can collide with an edge `(e', t'')` that is already present in `𝒢₂ʲ`, so applying the identical step to `𝒢₂ʲ` is invalid. This is witnessed by `Papers.arxiv_2510_15593.TemporalGraph.literal_difference_algorithm_counterexample` (`DecisionAlgorithm.lean`) on the 3-vertex, 3-snapshot always-connected pair `(diffCounterexampleG1, diffCounterexampleG2)` with identical edge multiplicities, where both differing edges are `1`-changeable bridges yet neither `1`-step sequence can be mirrored onto `𝒢₂`. The proof is cleanly repaired in `TemporalGraph.decreaseDifference_exists`: at the first step `j < k` where the target edge `(e', t'')` is already present in `𝒢₂ʲ`, applying only the prefix `(𝒢₁⁰, …, 𝒢₁ʲ⁺¹)` to `𝒢₁` and `(𝒢₂⁰, …, 𝒢₂ʲ)` to `𝒢₂` already decreases `δ` by `1` (since `(e', t') ∈ ℰ₁ʲ ∩ ℰ₂ʲ` is moved to `(e', t'') ∈ ℰ₂ʲ \ ℰ₁ʲ`), preserving `seqLength s₁ + seqLength s₂ ≤ 2 M`, the `2 M²` overall sequence-length bound (`exists_validReconfSeq_length_le_two_mul_sq`), and the `O(M²)` / `O(M³)` work bounds (`differenceAlgorithmWork_le`, `mainAlgorithmWork_le`).

3. **Subscript typo in Section 4 Item 4 (`main.tex:412`, `arXiv:2510.15593`).**
   Item 4 of the hardness construction writes `({e_{ab}^2, u_v'}, 2)` and `({e_{ab}^2, v_u'}, 2)` for an edge `{u, v} ∈ E`; the intended vertex is `e_{uv}^2` (as used consistently in the reverse proof at `main.tex:455` and illustrated in Figure 4.1). `HardnessGadget.lean` and `Hardness.lean` use `e_{uv}^2`.

## Non-Vacuity Witnesses

- `TemporalGraph.same_edge_cross_relabel_invalid_example` (`Changeability.lean`): concrete 3-vertex, 2-snapshot always-connected graph with a bridge and a non-bridge.
- `TemporalGraph.literal_difference_algorithm_counterexample` (`DecisionAlgorithm.lean`): concrete 3-vertex, 3-snapshot always-connected reconfigurable pair with equal edge multiplicities and differing bridges.
- `TemporalGraph.nonVacuity_unreconfigurable_example` (`DecisionAlgorithm.lean`): concrete 4-vertex, 2-snapshot always-connected pair (Figure 1.2 style) with equal edge multiplicities that admits no valid reconfiguration sequence.
- `vertexCoverToLCSR_alwaysConnected` and `vertexCoverToLCSR_lifetime` (`Hardness.lean`): every output of the Karp reduction `vertexCoverToLCSR` is a concrete always-connected temporal graph pair of lifetime `T = 2`.
