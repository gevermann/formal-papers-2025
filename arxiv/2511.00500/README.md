# Formalization of `arXiv:2511.00500`

Lean 4 formalization of Anqi Dong, Karl Henrik Johansson, and Johan Karlsson, *"Optimization of continuous-flow over traffic networks with fundamental diagram constraints"* (`arXiv:2511.00500`, 2025-11-01; `main.tex` title: *"Optimal transport control of network flow under Fundamental Diagram constraints"*), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview & Scope

This formalization covers all mathematical definitions, formulations, propositions, remarks, and algorithmic optimality and convergence theorems of `arXiv:2511.00500`:

1. **Preliminaries (`Preliminaries.lean`, Section 2)**: Benamou–Brenier continuous kinetic energy and action, weak solutions of the continuity equation $\partial_t \rho + \nabla_x \cdot m = 0$, dynamical squared 2-Wasserstein distance, displacement interpolation, Greenshields fundamental diagram velocity and flux (nonnegativity, peak flux $v_0 \hat{\rho} / 4$ at $\hat{\rho} / 2$, concavity, strict concavity), classical and weak Lighthill–Whitham–Richards (LWR) conservation law solutions, and fundamental-diagram-constrained optimal transport on $\mathbb{R}^n$.
2. **Discrete Time Discretization & Matrix/Slack Formulation (`DiscreteFormulation.lean`, Sections 3 & 4)**: Midpoint edge density discretization, discrete midpoint action vs. block-diagonal kinetic energy $\mathcal{J}(\boldsymbol{\rho}, \mathbf{m}) = \frac{1}{2}\mathbf{m}^\top W(\boldsymbol{\rho})\mathbf{m}$, positive definiteness of $W(\boldsymbol{\rho})$, discrete continuity $\mathbf{D}\mathbf{m} = \Delta\boldsymbol{\rho}$, admissible fundamental diagram set $\mathcal{K}_{\mathrm{FD}}(\boldsymbol{\rho})$, and equivalence between the eliminated and consensus-slack optimization problems.
3. **Graph-Based Optimal Transport with Fundamental Diagram Constraints (`ContinuousNetworkFD.lean`, Section 3)**: Directed graph incidence operators $D$ and $D^\top$, vertex probability simplex $\mathcal{P}(\mathcal{G})$, continuous-flow graph kinetic action, edgewise Greenshields capacity constraints, existence of finite-action minimizers on connected networks, uniqueness of the optimal pair under finite action (`proposition1_unique_finiteMinimizer`), and a connected 4-vertex infinite-action non-uniqueness witness (see `## Formalization Notes`).
4. **Multi-Commodity, Time-Varying Fundamental Diagrams & Line Network (`MultiCommodityAndTimeVarying.lean`, Sections 3 & 5.1)**: Multi-commodity continuous-flow extension with shared edge capacities, Remark 1 time-varying fundamental diagram existence and uniqueness, and the Section 5.1 30-node directed line network benchmark (`v_0 = 3`, $\hat{\rho} = 0.15$).
5. **ADMM Splitting Algorithm (`ADMMAlgorithm.lean`, Section 4.1)**: Augmented Lagrangian formulation, bridge to `PaperLib.Optimization.ADMM`, sparse symmetric positive definite momentum update (`eq:update-m`), and elementwise Greenshields hypograph projection (`eq:update-q`) identified with Euclidean nearest-point projection.
6. **Density Subproblem (`ADMMDensitySubproblem.lean`, Section 4.1)**: Strictly convex $\boldsymbol{\rho}$-update subproblem (`eq:update-rho`) and block-tridiagonal first-order optimality equivalence.
7. **Dual Updates, Algorithm 1 & Fixed-Point KKT Optimality (`ADMMConvergence.lean`, Section 4.1)**: Dual ascent updates (`eq:update-dual`), Algorithm 1 (`alg:admm`), joint convexity of the discrete kinetic objective and feasible set, and fixed-point KKT global optimality theorems.
8. **Saddle-Point Characterization & $O(1/N)$ Ergodic Rate (`ADMMErgodicRate.lean`, Section 4.1)**: ADMM Lagrangian saddle-point characterization at fixed points, $O(1/N)$ ergodic convergence rate (`admm_fixedDensity_ergodic_rate`), and a concrete non-vacuity witness on the 3-vertex path graph (`path3_admm_fixedPoint_nonvacuity`).

Sections 5.2–5.3 of the paper present empirical numerical simulations (an Athens planar road subgraph with $n = 291$ nodes and $m = 614$ directed edges and CVX solver convergence plots); those simulation plots are non-theorem empirical illustrations outside the theorem inventory, whereas the underlying optimization model, ADMM algorithm, and Section 5.1 line-network construction are formalized in full.

## Module Map

- [`Papers/arxiv-2511.00500.lean`](Papers/arxiv_2511_00500/): Top-level umbrella importing all modules of the formalization.
- [`Papers/arxiv-2511.00500/Preliminaries.lean`](Papers/arxiv_2511_00500/Preliminaries.lean): Section 2 dynamical OT, Greenshields fundamental diagram, LWR model, and FD-constrained OT on $\mathbb{R}^n$.
- [`Papers/arxiv-2511.00500/DiscreteFormulation.lean`](Papers/arxiv_2511_00500/DiscreteFormulation.lean): Section 3 midpoint time discretization and Section 4 block-diagonal weight matrices, admissible FD sets, and slack equivalence.
- [`Papers/arxiv-2511.00500/ContinuousNetworkFD.lean`](Papers/arxiv_2511_00500/ContinuousNetworkFD.lean): Section 3 continuous-flow network OT, Problem 1 existence and uniqueness, and infinite-action non-uniqueness witness.
- [`Papers/arxiv-2511.00500/MultiCommodityAndTimeVarying.lean`](Papers/arxiv_2511_00500/MultiCommodityAndTimeVarying.lean): Section 3 multi-commodity and time-varying FD extensions (Remark 1) and Section 5.1 30-node line network benchmark.
- [`Papers/arxiv-2511.00500/ADMMAlgorithm.lean`](Papers/arxiv_2511_00500/ADMMAlgorithm.lean): Section 4.1 augmented Lagrangian, sparse SPD momentum update, and Greenshields hypograph projection.
- [`Papers/arxiv-2511.00500/ADMMDensitySubproblem.lean`](Papers/arxiv_2511_00500/ADMMDensitySubproblem.lean): Section 4.1 strictly convex density subproblem and block-tridiagonal gradient optimality.
- [`Papers/arxiv-2511.00500/ADMMConvergence.lean`](Papers/arxiv_2511_00500/ADMMConvergence.lean): Section 4.1 dual updates, Algorithm 1, joint convexity, and fixed-point KKT global optimality.
- [`Papers/arxiv-2511.00500/ADMMErgodicRate.lean`](Papers/arxiv_2511_00500/ADMMErgodicRate.lean): Section 4.1 ADMM saddle-point characterization, $O(1/N)$ ergodic convergence rate, and 3-vertex path non-vacuity witness.
- `## Formalization Notes`: Finite-action hypothesis required in Proposition 1 (`prop:unique`).

## Reusable Library Modules (`PaperLib/`)

Supporting paper-independent network transport theory is organized in `PaperLib/Optimization/DynamicNetworkTransport/`:

- `PaperLib/Optimization/DynamicNetworkTransport/NetworkIncidence.lean`: Directed graph incidence, gradient, divergence, and time-step difference operators.
- `PaperLib/Optimization/DynamicNetworkTransport/KineticAction.lean`: Perspective kinetic energy, joint convexity, and equality characterization.
- `PaperLib/Optimization/DynamicNetworkTransport/ContinuousTraj.lean`: Absolutely continuous vertex trajectories and time-varying capacity bounds.
- `PaperLib/Optimization/DynamicNetworkTransport/ContinuousFlow.lean`: Admissible continuous network flows and convex closure.
- `PaperLib/Optimization/DynamicNetworkTransport/ContinuousWeakLSC.lean`: Weak lower semicontinuity of continuous network kinetic action.
- `PaperLib/Optimization/DynamicNetworkTransport/ContinuousUniqueness.lean`: Existence and uniqueness of finite-action minimizers and infinite-action non-uniqueness construction.
- `PaperLib/Optimization/DynamicNetworkTransport/ConnectedNetworkFlow.lean`: Positive-density trajectory construction and finite-action feasibility on connected networks.

## Formalization Notes

Reference source: Anqi Dong, Karl Henrik Johansson, and Johan Karlsson, *"Optimization of continuous-flow over traffic networks with fundamental diagram constraints"* (`arXiv:2511.00500`, 2025-11-01; `main.tex`).

### 1. Finite-Action Hypothesis in Proposition 1 (`prop:unique`, `main.tex:273-276`)

- **Compiled location**: `main.tex`, Section 3 (`sec:graph-trans`), Assumption 1 (`ass:existence`, lines 267–269) and Proposition 1 (`prop:unique`, lines 273–276, proof lines 279–321).
- **Note**: Assumption 1 requires only the existence of at least one admissible pair $(\rho, m)$ with $\rho : [0,1] \to \mathcal{P}(\mathcal{G})$ and $m \in L^2([0,1], \mathbb{R}_{\ge 0}^m)$ satisfying the continuity equation $\dot\rho(t) = D^\top m(t)$, endpoint constraints $\rho(0) = \rho_0$, $\rho(1) = \rho_1$, and capacity bounds $0 \le m(t, e_\ell) \le \mathcal{Q}_{e_\ell}(\bar\rho_{e_\ell}(t))$, without requiring the kinetic action $\int_0^1 \mathbf{L}(\rho(t), m(t))\,dt$ to be finite. Because $\mathbf{L}(\rho, m)$ divides by $\rho(t, v_i)$ and $\rho(t, v_j)$, when every admissible trajectory has infinite kinetic action (`+∞`), the strict midpoint convexity inequality (`eq:conv-ineq`, line 307) degenerates to `∞ ≤ ∞` and fails to force $m^{(1)} = m^{(2)}$ almost everywhere.
- **Counterexample**: Formalized in [`Papers.arxiv_2511_00500.problem1_infiniteAction_nonuniqueness_witness`](Papers/arxiv_2511_00500/ContinuousNetworkFD.lean) (built on `Optimization.exists_two_infiniteAction_minimizers_continuousFlows` in `PaperLib/Optimization/DynamicNetworkTransport/ContinuousUniqueness.lean`). On a connected 4-vertex directed path network with strictly positive Greenshields parameters $(v_0, \hat{\rho})$ and endpoint distributions $\rho_0, \rho_1 \in \mathcal{P}(\mathcal{G})$ concentrated at opposite ends so that an intermediate vertex has zero density throughout $[0, 1]$, Assumption 1 holds (every admissible flow has kinetic action `⊤`), yet two distinct admissible pairs are global minimizers of Problem 1.
- **Formalization**: Adding the hypothesis that at least one admissible pair has finite kinetic action (`continuousNetworkAction < ⊤`) restores strict midpoint convexity on finite-action minimizers and yields uniqueness of the optimal pair $(\rho^\star, m^\star)$ on $[0, 1]$ (with $m^\star$ unique almost everywhere in time and $\rho^\star$ unique everywhere on $[0, 1]$), formalized in [`Papers.arxiv_2511_00500.proposition1_unique_finiteMinimizer`](Papers/arxiv_2511_00500/ContinuousNetworkFD.lean).

## Source & Attribution

- **Title**: *Optimization of continuous-flow over traffic networks with fundamental diagram constraints*
- **Author(s)**: Anqi Dong, Karl Henrik Johansson, Johan Karlsson
- **Copyright**: Copyright © 2025 Anqi Dong, Karl Henrik Johansson, Johan Karlsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00500 (`arXiv:2511.00500`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
