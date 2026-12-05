# A Heuristic Alternating Direction Method of Multipliers Framework for Distributed and Centralized Tree-Constrained Optimization

Lean 4 formalization of the mathematical models, decompositions, combinatorial projection reductions, and optimality/feasibility theorems from Yacine Mokhtari, *A Heuristic Alternating Direction Method of Multipliers Framework for Distributed and Centralized Tree-Constrained Optimization: Applications to Hop-Constrained Spanning Tree Multicommodity Flow Design* (`arXiv:2508.11078`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Yacine Mokhtari, *A Heuristic Alternating Direction Method of Multipliers Framework for Distributed and Centralized Tree-Constrained Optimization: Applications to Hop-Constrained Spanning Tree Multicommodity Flow Design* (`arXiv:2508.11078`, submitted 2026-03-08, `interacttfssample.tex`), together with the corresponding Lean 4 theorems and compiling counterexamples.

### 1. Unit Hypercube $[0,1]^m$ vs. Convex Hull of Spanning Tree Indicators (Section 1.1, line 93)

- **Source statement**: Section 1.1 defines $\tilde{\mathcal{Z}} = [0,1]^m$ and states that $\tilde{\mathcal{Z}}$ "denotes the convex hull of $\mathcal{Z}$", where $\mathcal{Z} \subset \{0,1\}^m$ is the set of indicator vectors of spanning trees (undirected case) or rooted arborescences (directed case).
- **Note**: For any finite graph $G = (\mathcal{V}, \mathcal{E})$ with $|\mathcal{V}| \ge 2$, every indicator vector in $\mathcal{Z}$ has coordinate sum $|\mathcal{V}| - 1$, so $\mathrm{conv}(\mathcal{Z})$ is contained in the hyperplane $\{w \in [0,1]^m : \sum_e w_e = |\mathcal{V}| - 1\}$ and is strictly smaller than $[0,1]^m$.
- **Formalization & counterexamples**:
  - `Papers.arxiv_2508_11078.convexHull_spanningTreeIndicatorSet_subset_unitCube` proves $\mathrm{conv}(\mathcal{Z}) \subseteq [0,1]^m$.
  - `Papers.arxiv_2508_11078.zero_notMem_convexHull_spanningTreeIndicatorSet` and `Papers.arxiv_2508_11078.convexHull_spanningTreeIndicatorSet_ssubset_unitCube` prove $\mathbf{0} \in [0,1]^m \setminus \mathrm{conv}(\mathcal{Z})$ and $\mathrm{conv}(\mathcal{Z}) \subsetneq [0,1]^m$ whenever $2 \le |\mathcal{V}|$.
  - `Papers.arxiv_2508_11078.allOnes_notMem_convexHull_spanningTreeIndicatorSet_top_fin_three` proves on $K_3$ that $\mathbf{1} \in [0,1]^3 \setminus \mathrm{conv}(\mathcal{Z})$ (coordinate sum $3 \neq 2$).

### 2. Local Agent Constraints $\Sigma^i$ vs. Aggregate Constraint $\sum_i g^i \le 0$ (Section 2.3, `\label{distributed}` vs. `\label{local-constraints}`)

- **Source statement**: Problem `\eqref{distributed}` imposes the global sum constraint $\sum_{i \in \mathcal{V}} g^i(\boldsymbol{x}, \boldsymbol{z}) \le \boldsymbol{0}_q$, while the distributed ADMM update `\eqref{distr1}` restricts each agent $i$ to $\Sigma^i = \{(\boldsymbol{x}, \boldsymbol{w}) \in \mathcal{X} \times [0,1]^m : g^i(\boldsymbol{x}, \boldsymbol{w}) \le \boldsymbol{0}_q\}$.
- **Note**: At consensus $\boldsymbol{x}^i = \boldsymbol{x}$, $\boldsymbol{w}^i = \boldsymbol{w}$, restricting each agent to $\Sigma^i$ enforces the intersection $\bigcap_{i \in \mathcal{V}} \Sigma^i$ ($g^i(\boldsymbol{x}, \boldsymbol{w}) \le \boldsymbol{0}_q$ for every $i$), which is strictly smaller than the aggregate feasible set $\sum_{i \in \mathcal{V}} g^i(\boldsymbol{x}, \boldsymbol{w}) \le \boldsymbol{0}_q$ whenever local constraint components have opposing signs across agents.
- **Formalization & counterexample**:
  - `Papers.arxiv_2508_11078.inter_localSigma_subset_sumConstraintFeasible` proves $\bigcap_{i \in \mathcal{V}} \Sigma^i \subseteq \{(\boldsymbol{x}, \boldsymbol{w}) : \sum_i g^i(\boldsymbol{x}, \boldsymbol{w}) \le \boldsymbol{0}_q\}$ for nonempty finite $\mathcal{V}$.
  - `Papers.arxiv_2508_11078.exists_sumConstraintFeasible_not_mem_localSigma` constructs a two-agent instance where $(\boldsymbol{x}, \boldsymbol{w})$ satisfies $g^0(\boldsymbol{x}, \boldsymbol{w}) + g^1(\boldsymbol{x}, \boldsymbol{w}) = 0 \le 0$ while $g^0(\boldsymbol{x}, \boldsymbol{w}) = 1 > 0$, so $(\boldsymbol{x}, \boldsymbol{w}) \notin \Sigma^0$.

### 3. Incident-Arc Multiplicity in Neighborhood Sums (Section 2.3, `\label{distributed1}`–`\label{distributed4}`, and Appendix, lines 1276–1289)

- **Source statement**: Eliminating the edge-splitting variables $\boldsymbol{t}^{ij}, \boldsymbol{s}^{ij}$ sums out-neighbor terms over $j \in N^+(i)$ and in-neighbor terms over $j \in N^-(i)$, writing the combined sum as $\sum_{j \in N^-(i) \cup N^+(i)} (\cdot)$, and Remark 2.3 (line 360) deduces the undirected algorithm by setting $N^-(i) = N^+(i) = N(i)$ and doubling the $\frac{\rho}{2}$ and $\frac{1}{2}$ prefactors to $\rho$ and $1$.
- **Note**: The set-union sum $\sum_{j \in N^-(i) \cup N^+(i)} (\cdot)$ equals $\sum_{j \in N^+(i)} (\cdot) + \sum_{j \in N^-(i)} (\cdot)$ if and only if $N^-(i) \cap N^+(i) = \emptyset$ (oriented digraphs); on bidirectional pairs $(i,j),(j,i) \in \mathcal{A}$ (and in particular on bidirected undirected graphs where $N^-(i) = N^+(i) = N(i)$), the set-union sum omits a factor of $2$.
- **Formalization & counterexample**:
  - `Papers.arxiv_2508_11078.incidentSum_eq_union_of_isOriented` proves equality with $\sum_{j \in N^-(i) \cup N^+(i)}$ on oriented digraphs.
  - `Papers.arxiv_2508_11078.incidentSum_toDigraph_eq_two_mul` proves that summing over out-neighbors plus in-neighbors on the bidirected digraph of an undirected graph yields $2 \sum_{j \in N(i)} (\cdot)$, reconciling Remark 2.3.
  - `Papers.arxiv_2508_11078.exists_union_vs_incident_sum_discrepancy` exhibits a two-vertex bidirected graph where the incident-arc sum is $2$ while the union sum is $1$.

### 4. Dual Rescaling Factor $\rho$ in Primal Subproblems (Section 2.3 `\label{distr1}`, Section 3.3 `\label{dist-start}`, and Appendix, lines 1291–1296)

- **Source statement**: After dividing all dual multipliers by $\rho > 0$ ($\tilde{\boldsymbol{\mu}}^i = \boldsymbol{\mu}^i / \rho$, $\tilde{\boldsymbol{\nu}}^i = \boldsymbol{\nu}^i / \rho$, $\tilde{\boldsymbol{\xi}}^i = \boldsymbol{\xi}^i / \rho$), the scaled primal subproblems `\eqref{distr1}` and `\eqref{dist-start}` write $(\boldsymbol{\nu}_k^i)^\top \boldsymbol{x}^i + (\boldsymbol{\xi}_k^i)^\top \boldsymbol{w}^i$ without a prefactor $\rho$.
- **Note**: Dividing the unscaled augmented Lagrangian by $\rho > 0$ yields $\rho \bigl((\tilde{\boldsymbol{\nu}}_k^i)^\top \boldsymbol{x}^i + (\tilde{\boldsymbol{\xi}}_k^i)^\top \boldsymbol{w}^i\bigr)$ alongside $\frac{\rho}{2}\|\cdot\|^2$; omitting $\rho$ changes the subproblem minimizer whenever $\rho \neq 1$ and $\tilde{\boldsymbol{\nu}}_k^i \neq \mathbf{0}$ or $\tilde{\boldsymbol{\xi}}_k^i \neq \mathbf{0}$.
- **Formalization & counterexample**:
  - `Papers.arxiv_2508_11078.isMinOn_distLocalObjUnscaled_iff_scaled` proves equivalence with the $\rho$-scaled linear dual term.
  - `Papers.arxiv_2508_11078.exists_missing_rho_scaled_subproblem_discrepancy` exhibits an explicit instance with $\rho = 2$ where omitting $\rho$ shifts the unique minimizer from $x = -1/2$ to $x = -1/4$.

### 5. Flow Conservation Sign Convention and Bidirected Index Notation (Section 3.1 `\label{eq:MCF_flow_conservation}` and Section 3.2 `\label{eq:constraint6}`)

- **Source statement**: Constraint `\eqref{eq:MCF_flow_conservation}` (lines 455–460) writes net inflow minus outflow $\sum_{j \in N^-(i)} y_{ji}^f - \sum_{j \in N^+(i)} y_{ij}^f$ equal to $+1$ at $i = O(f)$, $-1$ at $i = D(f)$, and $0$ otherwise (implicitly assuming $O(f) \neq D(f)$ in the three-case display). In Section 3.2, line 512 writes $u_{ij}^f \in [0,1]$ for $(i,j) \in \mathcal{E}$ instead of $(i,j) \in \mathcal{A}$, while line 539 (`\Sigma`) states $u \in [0,1]^{2m|F|}$.
- **Discrepancy & formalization**: Under the inflow-minus-outflow convention with $+1$ at $O(f)$ and $-1$ at $D(f)$, a binary arc-flow vector routes a directed path from $D(f)$ to $O(f)$; reversing every dart ($y^f_a \mapsto y^f_{a.\mathrm{symm}}$) swaps $(O, D)$ with $(D, O)$ while preserving edge activation, the hop bound $d$, $\{0,1\}$ integrality, and undirected tree distances (`Papers.arxiv_2508_11078.isMcfFeasible_reverse_flow_iff` and `Papers.arxiv_2508_11078.isMcfFeasible_iff_spanningTree_dist_le` in `HopMcfModel.lean`). In `HopMcfAdmm.lean`, `mcfRelaxedSigma` indexes $u^f$ over `G.Dart` ($2m$ bidirected arcs) in accordance with line 539.

## Source & Attribution

- **Title**: *A Heuristic Alternating Direction Method of Multipliers Framework for Distributed and Centralized Tree-Constrained Optimization: Applications to Hop-Constrained Spanning Tree Multicommodity Flow Design*
- **Author(s)**: Yacine Mokhtari
- **Copyright**: Copyright © 2026 Yacine Mokhtari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.11078 (`arXiv:2508.11078`, submitted 2026-03-08); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, and supporting theorems are formalized inside `namespace Papers.arxiv_2508_11078` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- Section 4 reports empirical benchmark runs (Erdős–Rényi random graphs and `B-HCMST` instances compared against the commercial solver Gurobi); the algebraic optimality-gap definition is formalized in `HopMcfAdmm.lean`, while empirical solver benchmark tables and external plots are outside formal proof scope.
- Several minor convention and scaling discrepancies in the source preprint are documented with compiling formal counterexamples and sharp statements in `## Formalization Notes`.

## Module Map

| Module | Source Coverage (`interacttfssample.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2508_11078.lean`](Papers/arxiv_2508_11078/) | Root umbrella | Re-exports all six formalization modules |
| [`SpanningTreePolytope.lean`](Papers/arxiv_2508_11078/SpanningTreePolytope.lean) | Sec. 1.1, Sec. 2.1.1, Sec. 3.1 | `spanningTreeIndicatorSet`, `isMinOn_inner_spanningTreeIndicatorSet_iff`, `kruskal_isMinOn_spanningTreeIndicatorSet`, `satisfiesSubtourElimination_zero_one_iff`, `mem_convexHull_spanningTreeIndicatorSet_iff_basePolytope`, `convexHull_spanningTreeIndicatorSet_ssubset_unitCube` |
| [`ArborescenceProjection.lean`](Papers/arxiv_2508_11078/ArborescenceProjection.lean) | Sec. 1.1, Sec. 2.1.2, Sec. 2.2 | `isRootedArborescence_card_eq`, `existsUnique_arrowWalk_of_isRootedArborescence`, `arborescenceIndicatorSet`, `isMinOn_inner_arborescenceIndicatorSet_iff`, `isMinOn_norm_sq_sub_add_arborescenceIndicatorSet_iff`, `isRootedArborescence_digraph_iff_isRootedTree` |
| [`CentralizedAdmm.lean`](Papers/arxiv_2508_11078/CentralizedAdmm.lean) | Sec. 1.1, Sec. 2.2 (`\label{AA1}`–`\label{AA3}`), Sec. 2.4 | `minlpFeasibleSet`, `relaxedSigma`, `convex_relaxedSigma`, `convexOn_central_primal_subproblem`, `isMinOn_centralAugLagrangian_iff_scaled`, `isMinOn_norm_sq_sub_add_iff_inner`, `centralized_admm_z_update_iff_mst`, `centralized_admm_z_update_iff_mwra`, `centralResidual`, `isFeasible_of_isCentralAdmmStep_of_centralResidual_eq_zero` |
| [`DistributedAdmm.lean`](Papers/arxiv_2508_11078/DistributedAdmm.lean) | Sec. 2.3 (`\label{distributed}`, `\label{distr1}`–`\label{distributed4}`), Sec. 2.4, Appendix | `localSigma`, `sumConstraintFeasible`, `distConsensusLag`, `isMinOn_t_subproblem_iff_eq`, `isMinOn_s_subproblem_iff_eq`, `appendixEdgeDualSeq_invariant`, `distConsensusLag_decouple_eq`, `isMinOn_distLocalObjUnscaled_iff_scaled`, `convexOn_distLocalObjScaled`, `distributed_admm_z_update_iff_mst`, `distributed_admm_z_update_iff_mwra`, `distResidual`, `distFixedPoint_feasible_and_consensus` |
| [`HopMcfModel.lean`](Papers/arxiv_2508_11078/HopMcfModel.lean) | Sec. 3.1 (`\label{eq:MCF}`, `\label{eq:MCF_obj}`–`\label{eq:MCF_binary}`) | `dartInflowMinusOutflow`, `IsMcfFlowConservation`, `IsMcfEdgeActivation`, `IsMcfHopBound`, `IsMcfFeasible`, `isMcfFeasible_reverse_flow_iff`, `isMcfFeasible_iff_spanningTree_hopBounded`, `isMcfFeasible_iff_spanningTree_dist_le`, `isMinOn_mcfObjective_mcfFeasibleSet_iff` |
| [`HopMcfAdmm.lean`](Papers/arxiv_2508_11078/HopMcfAdmm.lean) | Sec. 3.2 (`\label{eq:objective2}`–`\label{cent-end}`), Sec. 3.3 (`\label{Q1}`–`\label{dist-end}`), Sec. 4 | `mcfRelaxedSigma`, `convex_mcfRelaxedSigma`, `convexOn_centralMcfPrimalObj`, `centralMcf_y_update_iff_threshold`, `centralMcf_fixedPoint_feasible`, `sum_distMcfLocalObj_eq_mcfObjective`, `convex_distMcfLocalSigma`, `convexOn_distMcfSubproblemObj`, `distMcf_consensus_mem_mcfRelaxedSigma`, `distMcf_consensus_fixedPoint_feasible`, `admmOptimalityGap` |
