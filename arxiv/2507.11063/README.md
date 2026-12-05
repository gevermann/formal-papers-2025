# A Distance Metric for Mixed Integer Programming Instances (`arXiv:2507.11063v1`)

## Source & Attribution

- **Title**: *A Distance Metric for Mixed Integer Programming Instances*
- **Author(s)**: Gwen Maudet, Grégoire Danoy
- **Copyright**: Copyright © 2025 Gwen Maudet, Grégoire Danoy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11063 (`arXiv:2507.11063v1`); arXiv cs.LG / math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, normalized representations, metric-space theorems, scale-invariance properties, greedy transport heuristic bounds, and evaluation retrieval accuracy definitions of `arXiv:2507.11063v1` (Sections 3.1–3.4 and Section 4), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **MILP Formulation & Feature Classifications (Sections 3.1–3.2)**: Standard inequality MILP instances (`MILPInstance`), mixed-integer feasible sets (`MILPInstance.feasibleSet`), and discrete feature alphabets $\mathcal{C}(v) = \{B, I, C\}$ (`VarClass`), $\mathcal{C}(w) = \{-1, 1, \mathbb{R} \setminus \{-1, 1\}\}$ (`WeightClass`), and $\mathcal{C}(b) = \{0, 1, \mathbb{R} \setminus \{0, 1\}\}$ (`RhsClass`).
- **Normalized Instance Representation (Section 3.3)**: Size-normalized constraints (`NormConstraint`) and normalized MILP instances (`NormMILPInstance`) on finitely supported probability measures (`OptimalTransport.FiniteProbMeasure`), exact empirical proportion formulas $p_c(\hat{w}, \hat{v}, i) = n(\hat{w}, \hat{v}, i) / n_i$ and $p_{\mathbf{P}}(\mathbf{P}, c_i) = m_i / m$, and invariance under uniform replication of variables within a constraint and of constraints within an instance.
- **Hierarchical Distance Metrics (Section 3.4, Theorems 1–3)**:
  - **Theorem 1** (`ScaledWeightVarPair.instMetricSpace`): For $\alpha > 0$ and $\beta > 0$, $d_{w,v}((\hat{w}_j, \hat{v}_k), (\hat{w}_l, \hat{v}_o)) = \alpha \mathbbm{1}(\hat{w}_j \neq \hat{w}_l) + \beta \mathbbm{1}(\hat{v}_k \neq \hat{v}_o)$ defines a `MetricSpace` on $\mathcal{C}(w) \times \mathcal{C}(v)$.
  - **Theorem 2** (`MetricNormConstraint.instMetricSpace`): For $\alpha, \beta, \gamma > 0$, the optimal transport constraint distance $d_c$ equals the finite $1$-Wasserstein distance over `(WeightClass × VarClass, d_{w,v})` plus $\gamma \mathbbm{1}(t(b_q) \neq t(b_r))$, attains its minimum on the constraint transport polytope, and defines a `MetricSpace` on normalized constraints.
  - **Theorem 3** (`MetricNormMILPInstance.instMetricSpace`): For $\alpha, \beta, \gamma, \zeta > 0$, the instance distance $d_{\mathbf{P}}$ equals the finite $1$-Wasserstein distance over `(NormConstraint, d_c)` plus $\zeta d_c(c_0(\mathbf{P}_s), c_0(\mathbf{P}_t))$, attains its minimum on the instance transport polytope, defines a `MetricSpace` on normalized MILP instances, vanishes under uniform constraint replication, and strictly separates distinct feasible MILP instances (`knapsackExample` and `continuousBoundExample`).
- **Greedy Matching Heuristic & Retrieval Accuracy (Sections 3.4 & 4)**: Iterative minimum-cost greedy transport coupling (`greedyCoupling`), coupling feasibility (`isCoupling_greedyCoupling`), support-size bound (`greedyCoupling_support_card_le`), upper-bound guarantees $d_c \leq d_c^{\mathrm{greedy}}$ and $d_{\mathbf{P}} \leq d_{\mathbf{P}}^{\mathrm{greedy}}$, and top-$k$ nearest-neighbor retrieval accuracy bounds (`topKAccuracy`). Empirical benchmark tables on the external StrIPLIB and MIPLIB datasets (Section 4) are outside the scope of this formalization.

## Module Structure

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2507_11063.lean` | Root | Public exports for the formalization |
| `Papers/arxiv_2507_11063/MILPFormulation.lean` | §§3.1–3.2 (`\eqref{MILP_def}`) | MILP formulation, feasible sets, feature classes, indicator |
| `Papers/arxiv_2507_11063/NormalizedRepresentation.lean` | §3.3 (`\eqref{MILP_compact}`) | Normalized constraints/instances, empirical proportions, replication invariance |
| `Papers/arxiv_2507_11063/PairAndConstraintDistance.lean` | §3.4 (Theorems 1–2) | Pair metric $d_{w,v}$, constraint metric $d_c$, Wasserstein equivalence, attainment |
| `Papers/arxiv_2507_11063/InstanceDistance.lean` | §3.4 (Theorem 3) | Instance metric $d_{\mathbf{P}}$, Wasserstein equivalence, attainment, separation examples |
| `Papers/arxiv_2507_11063/GreedyHeuristic.lean` | §§3.4 & 4 | Iterative greedy matching heuristic, upper bounds, top-$k$ retrieval accuracy |
