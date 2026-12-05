# Approximating Directed Minimum Cut and Arborescence Packing via Directed Expander Hierarchies (`arXiv:2512.05300`)

Lean 4 formalization of *Approximating Directed Minimum Cut and Arborescence Packing via Directed Expander Hierarchies* by Yonggang Jiang, Yaowei Long, Thatchaphol Saranurak, and Benyu Wang (`arXiv:2512.05300`).

All combinatorial, structural, probabilistic (`PMF`), flow-cut duality, and oracle-instance-size theorems of the paper are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero raw axioms, and zero megatheorem axioms. Both the conditional arborescence-packing dichotomy assuming Directed Expander Routing (`conj:ExpanderRouting`, Theorem 5.2 / Theorem 1.2) and an unconditional combinatorial corollary discharging `conj:ExpanderRouting` via Raghavan–Thompson randomized rounding (`κ(n) = 2 + 2 · ln(n² + 1)`) are formalized. Word-RAM $m^{1+o(1)}$ running-time assertions (which rely on external black-box max-flow, expander-decomposition, and expander-routing implementations) are captured via their exact combinatorial complexity bounds (hierarchy depth $L \le \lfloor \log_2(n^2 W) \rfloor + 1$, exact per-level contracted instance edge count $\sum_C (|E[C]| + |E^-(C)|) = |E(G)|$, and total chain demand size $|D_i| \le i \cdot |E(G)|$).

## Source & Attribution

- **Title**: *Approximating Directed Minimum Cut and Arborescence Packing via Directed Expander Hierarchies*
- **Author(s)**: Yonggang Jiang, Yaowei Long, Thatchaphol Saranurak, Benyu Wang
- **Copyright**: Copyright © 2025 Yonggang Jiang, Yaowei Long, Thatchaphol Saranurak, Benyu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.05300 (`arXiv:2512.05300`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2512_05300` and are re-exported by [`Papers/arxiv_2512_05300.lean`](Papers/arxiv_2512_05300/).

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2512_05300.Defs` | Weighted digraphs, cuts, SCCs, topological condensation order, arborescence packings, simple paths, demands, routings, weak flow expansion, expander hierarchies (Section 2, Definition 3.1). |
| `Papers.arxiv_2512_05300.FlowCut` | Path concatenation, induced subdigraphs, Lemma 2.1 (`lemma:CutExpansion`), cut expansion, product demands, Farkas LP duality for multicommodity flow. |
| `Papers.arxiv_2512_05300.RegionGrowing` | Directed Leighton–Rao discrete region growing and product multicommodity flow-cut gap. |
| `Papers.arxiv_2512_05300.TwoHopRouting` | Two-hop routing reduction lifting SCC-wise cut expansion to component-constrained flow expansion. |
| `Papers.arxiv_2512_05300.ExpanderHierarchy` | Potential-function directed expander decomposition (Theorem 3.2) and expander hierarchy construction (Theorem 3.4). |
| `Papers.arxiv_2512_05300.ApproxMinCut` | Candidate chain (Definition 4.1), Theorem 4.2, contracted max-flow/min-cut instances, degree-weighted sampling (Claim 4.3), Algorithm 1, Theorem 1.1 (`thm:cut`), and `counterexample_internal_edge_sampling`. |
| `Papers.arxiv_2512_05300.PackingFlow` | Unit-capacity flow path decomposition, Lemma 5.3 (`lemma:PackingFlow`), integral demands/routings, `DirectedExpanderRoutingProp` (`conj:ExpanderRouting`), and unconditional randomized rounding (`directedExpanderRouting_holds_log`). |
| `Papers.arxiv_2512_05300.ArborescencePacking` | Coloring-to-arborescence extraction, level invariants, base/ending/inductive steps, Lemma 5.4 (`lemma:RepsectingDemand`), Theorem 5.2 (`thm:ArboPackingDetailed`), Theorem 1.2 (`thm:pack`), and joint non-vacuity witness `witness_arborescencePacking_nonvacuous`. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2512_05300.*`) |
| :--- | :--- |
| Global vs. $s$-rooted min-cut reduction (`main.tex:187,250`) | `WeightedDigraph.globalMinCut_eq_min_rootedMinCut_reverse`, `WeightedDigraph.rootedMinCut_deleteIncoming_eq` |
| SCC condensation & laminarity (`main.tex:252,311`) | `sccs`, `exists_topologicalSCCOrder`, `sccOf_deleteEdges_subset_of_subset`, `sccOf_eq_singleton_of_no_inEdges` |
| Arborescence packing & cut certification (`main.tex:218,265`) | `IsArborescencePacking`, `rootedMinCut_mul_congestion_ge`, `not_exists_unit_arborescencePacking_of_small_cut` |
| Demands, routings, weak flow expansion (`main.tex:269–277`) | `SimplePath`, `Demand`, `Routing`, `CanRoute`, `IsFlowExpanding` |
| Lemma 2.1 (`lemma:CutExpansion`, `main.tex:279–286`) | `flowExpansion_implies_cutExpansion` |
| Definition 3.1 (`def:hier`, `main.tex:306–309`) | `ExpanderHierarchy`, `ExpanderHierarchy.IsExpanding` |
| Theorem 3.2 (`thm:DirectedED`, `main.tex:314–325`) | `exists_cutExpanderDecomposition`, `exists_directedExpanderDecomposition` |
| Theorem 3.4 (`thm:ExpanderHierarchy`, `main.tex:336–365`) | `expanderHierarchy_of_edStep`, `exists_expanderHierarchy`, `exists_expanderHierarchy_unweighted` |
| Algorithm 1 (`alg:apxcut`, `main.tex:376–390`) | `degSamplePMF`, `componentMinCut`, `contractedNetwork`, `exists_maxFlow_eq_componentMinCut`, `approxRootedMinCutPMF` |
| Per-level contracted instance size (`main.tex:440`) | `sum_induced_add_inEdges_sccs_eq` |
| Definition 4.1 (`main.tex:396–400`) | `firstIntersectingSCC`, `candidateSet`, `candidateComp`, `candidateChain_props` |
| Theorem 4.2 (`main.tex:402–413`) | `inCutSize_candidate_le`, `inCutSize_candidate_le_of_lt_induced` |
| Claim 4.3 (`main.tex:428–434`) | `sampling_hit_prob_ge` |
| Theorem 1.1 (`thm:cut`, `main.tex:209–215,439–441`) | `approxRootedMinCut_of_hierarchy`, `approxRootedMinCut_weighted`, `approxRootedMinCut_unweighted` |
| Directed Expander Routing (`conj:ExpanderRouting`, `main.tex:455–462`) | `IntegralDemand`, `IntegralRouting`, `DirectedExpanderRoutingProp`, `directedExpanderRouting_holds_log` |
| Coloring-to-packing reduction (`main.tex:481–486`) | `exists_outArborescence_of_reachable`, `exists_arborescencePacking_of_coloring` |
| Level invariants, Base & Ending Cases (`main.tex:494–527`) | `criticalInEdges`, `criticalInDeg`, `LevelInvariants`, `baseCase_invariants_or_smallCut`, `endingCase_coloring_of_topInvariants` |
| Lemma 5.3 (`lemma:PackingFlow`, `main.tex:567–575`) | `packingNetwork`, `exists_pathDecomposition_of_unitFlow`, `packingFlow_dichotomy` |
| Lemma 5.4 (`lemma:RepsectingDemand`, `main.tex:587–601`) | `chainDemandPairs`, `totalChainDemand_spec` |
| Level transition `i - 1 → i` (`main.tex:530–640`) | `levelStep_invariants_or_smallCut` |
| Theorem 5.2 (`thm:ArboPackingDetailed`, `main.tex:471–479`) | `packingCongestionBound`, `arborescencePacking_detailed` |
| Theorem 1.2 (`thm:pack`, `main.tex:222–231`) | `arborescencePacking_or_smallCut`, `arborescencePacking_or_smallCut_unconditional` |
| Joint non-vacuity witness (`K₄`, `s = 0`, `k = 2`) | `witness_arborescencePacking_nonvacuous` |

## Upstream Libraries Reused

- **`CslibFrontier.Foundations.Combinatorics.Digraph.Branching`**: `Digraph`, `Digraph.reverse`, `Digraph.IsOutArborescence`, `Digraph.outParentDigraph`, `Digraph.isOutArborescence_outParentDigraph_iff`.
- **`CslibFrontier.Algorithms.Lean.DFS.SCC`**: `Cslib.Algorithms.Lean.DFS.sccs`, `Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs`.
- **`CslibFrontier.Algorithms.Lean.MaxFlow.Basic`**: `Cslib.Algorithms.Lean.MaxFlow.Network`, `Network.Flow`, `Network.exists_maxFlow_eq_minCut`, `pathArcs`, `loopErase`, `sum_pathArcs_sign`, `Flow.value_eq_netFlow_across_cut`.
- **`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`**: `Matrix.not_exists_nonneg_mulVec_eq_iff`.
- **`CslibFrontier.Probability.{Product,PMF.Event,Chernoff}`**: `Cslib.Probability.PMF.pi`, `toOuterMeasure_apply_toReal`, `toOuterMeasure_toReal_add_compl`, `toOuterMeasure_toReal_pos_iff`, `mem_support_pi_iff`, `Cslib.Probability.PMF.pi_sum_ge_le_exp`.
- **`Mathlib`**: `PMF`, `Finset`, `Fintype`, `Real.log`, `Real.exp`, `ENNReal`, `Nat.log`, `Nat.find`.

## Formalization Notes

1. **Vertex sampling distribution in Algorithm 1 vs. Claim 4.3 (`main.tex:376,384,428–434`, `arXiv:2512.05300`)**:
   Algorithm 1 describes sampling a uniform edge from internal edges $E_i[C]$ and choosing a random endpoint, whereas the proof of Claim 4.3 (`main.tex:433`) uses sampling each vertex $v \in C$ with probability proportional to its degree $\deg_{E_i}(v)$ in $E_i$ (which includes boundary edges of $E_i$ incident to $C$). When all $E_i$-degree of $T_i$ comes from boundary edges outside $E_i[C]$, uniform internal-edge endpoint sampling hits $T_i$ with probability $0$ even though $\mathrm{vol}_{E_i}(T_i) \ge \mathrm{vol}_{E_i}(C_i)/2$. This discrepancy is witnessed under standard Lean axioms by the 5-vertex digraph theorem `Papers.arxiv_2512_05300.counterexample_internal_edge_sampling`. Using the degree-proportional sampling distribution `degSamplePMF` (matching `main.tex:433`), Claim 4.3 (`sampling_hit_prob_ge`) and Theorem 1.1 (`approxRootedMinCut_weighted`, `approxRootedMinCut_unweighted`) hold unconditionally with hitting probability at least $1 - (1/2)^r$.

2. **Top-level component indexing in Definition 4.1 and Theorem 4.2 (`main.tex:396–405`, `arXiv:2512.05300`)**:
   Definition 4.1 initializes $T_L = T$ and constructs $(C_i, T_i)$ for $L > i \ge 0$, leaving $C_L \in [G]$ undefined when $G$ is not strongly connected, while Theorem 4.2 refers to $C_k$ for all $k > i$ (including $k = L$). The formalization initializes $T_{L+1} = T$ and applies the same topological-first-SCC step for $L \ge i \ge 0$, so $C_L \in [G]$ is always defined and $T_L = T \cap C_L$. In addition, `inCutSize_candidate_le` establishes Theorem 4.2 under the sharper volume condition $\mathrm{vol}_{E_k}(T_k) \le \mathrm{vol}_{E_k}(C_k)/2$ (matching the proof at `main.tex:410`), and `inCutSize_candidate_le_of_lt_induced` derives the literal `< |E_k[C_k]|/2` statement as an immediate corollary.

3. **Expansion parameter range and unconditional discharge of Directed Expander Routing (`conj:ExpanderRouting`, `main.tex:455–462`, `arXiv:2512.05300`)**:
   The congestion guarantee $\kappa_{\mathrm{route}} \cdot \alpha / \phi$ assumes the standard expander-decomposition range $0 < \phi \le 1$ (without $\phi \le 1$, a single terminal edge in a dense graph such as $K_n$ can be $(n - 1)$-flow-expanding while any integral routing of a unit demand pair incurs integer congestion at least $1$, forcing $\kappa_{\mathrm{route}} \ge n - 1$). Under $0 < \phi \le 1$, `DirectedExpanderRoutingProp` is kept as an explicit `Prop` hypothesis in `arborescencePacking_detailed` and `arborescencePacking_or_smallCut` to mirror the conditional statement of Theorem 5.2, and is simultaneously proved unconditionally under standard Lean axioms with $\kappa(n) = 2 + 2 \ln(n^2 + 1)$ via randomized rounding (`directedExpanderRouting_holds_log`), yielding `arborescencePacking_or_smallCut_unconditional`.

4. **Minor notational clarifications and complexity scope (`arXiv:2512.05300`)**:
   Minor typographical slips in `main.tex` are resolved in accordance with the proofs: initial total edge weight $\mathbf{c}(E_1) \le m W \le n^2 W$ (`main.tex:354`, written $nW$), distributing $Y$-colors over edges in $E_Y$ (`main.tex:550`, written $Y$), level-$i$ incoming degree $|E_i^-(v)|$ (`main.tex:600`, written $|E^-(v)|$), $C_{i-1,u}$ in the Case-$Y$ induction (`main.tex:626`, written $C_{i-1,v'}$), and the natural parameter guard $\kappa_{\mathrm{route}} / \phi \ge 1$ used in the Invariant 3 inequality (`main.tex:638`). Word-RAM $m^{1+o(1)}$ time bounds (which invoke external black-box max-flow, expander-decomposition, and expander-routing algorithms) are formalized via the exact combinatorial size bounds `L ≤ Nat.log 2 (n² W) + 1`, `sum_induced_add_inEdges_sccs_eq`, and `totalChainDemand_spec`.
