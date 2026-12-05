# Endpoint-Explicit Differential Dynamic Programming via Exact Resolution (`arXiv:2503.03897v1`)

Lean 4 formalization of Maria Parilli, Sergi Martinez, and Carlos Mastalli, *"Endpoint-Explicit Differential Dynamic Programming via Exact Resolution"* (`arXiv:2503.03897v1`, IEEE International Conference on Robotics and Automation, 2025).

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2503_03897` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2503_03897.lean`](Papers/arxiv_2503_03897/): Root module re-exporting all submodules.
- [`Papers/arxiv_2503_03897/AbstractSaddlePoint.lean`](Papers/arxiv_2503_03897/AbstractSaddlePoint.lean): Section II (`sec:abstract-solution`, `sec:abstract_schur_complement`, `sec:abstract_nullspace`, Eqs. 1–9). Defines the equality-constrained quadratic program objective, Lagrangian, KKT stationarity/feasibility predicate (`IsEqualityQPKKT`), and block saddle-point system (`isEqualityQPKKT_iff_saddlePoint`), proves strict quadratic optimality (`qpObjective_lt_of_isEqualityQPKKT_of_posDef`), exact Schur-complement resolution and uniqueness (`schurResolution_isEqualityQPKKT`, `schurResolution_unique`), nullspace kernel orthogonality (`bNull_eq_zero_of_schurComplement1_mul_eq_zero`), and multiplier-space range-space resolution for rank-deficient constraints (`rangeSpaceResolution_isEqualityQPKKT`).
- [`Papers/arxiv_2503_03897/OptimalControlKKT.lean`](Papers/arxiv_2503_03897/OptimalControlKKT.lean): Sections III and III-A (`eq:constrained-oc`, `eq:terminal-constrained-KKT`, `eq:constrained-saddle-matrices`, Eqs. 10–12). Formalizes finite-horizon linearized optimal control problem data (`OCLinearizationData`), the full terminal-constrained KKT system (`IsTerminalConstrainedKKT`), the endpoint-unconstrained KKT system (`IsUnconstrainedOCKKT`), the matrix sensitivity KKT system (`IsEndpointDepOCKKT`), the banded block saddle-point matrix `ocKKTMatrix` and endpoint Jacobian `ocEndpointMat`, their equivalence (`isTerminalConstrainedKKT_iff_saddlePoint`), and the endpoint selection identities `B ŵ = r_{x_N} δx̂_N` and `B W̌ = r_{x_N} δX_{c_N}` (`ocEndpointMat_mulVec_pack`, `ocEndpointMat_mul_packSensitivity`).
- [`Papers/arxiv_2503_03897/EndpointIndependentRiccati.lean`](Papers/arxiv_2503_03897/EndpointIndependentRiccati.lean): Section III-B (`sec:unconstrained_search_dir`, Algorithm 1 `algo:backwarpass`, Eqs. 13–22). Formalizes stagewise Riccati condensation (`riccati_condensation_iff`), Q-function blocks (`qXX`, `qXU`, `qUX`, `qUU`, `qX`, `qU`), exact stagewise policy resolution across forward dynamics (`forwardPolicy_isStagewisePolicySolver`), inverse-dynamics Schur complement (`invSchurPolicy_isStagewisePolicySolver`), and inverse-dynamics nullspace factorization (`invNullPolicy_isStagewisePolicySolver`), quadratic value-function updates (`deltaVHatApprox_eq`), the stagewise Riccati bridge (`vHatXX_mulVec_add_vHatX_eq`), and Algorithm 1 soundness (`algoBackwardPass_solves_unconstrainedKKT`).
- [`Papers/arxiv_2503_03897/EndpointDependentRiccati.lean`](Papers/arxiv_2503_03897/EndpointDependentRiccati.lean): Sections III-C and III-D (Algorithms 2 and 3 `alg:updatebackwardpass` and `alg:computeDirection`, Eqs. 23–38). Formalizes endpoint-dependent Q-Jacobians (`qXC`, `qUC`), stagewise endpoint-dependent policies across all three factorizations (`forwardPolicy_isEndpointDepPolicySolver`, `invSchurPolicy_isEndpointDepPolicySolver`, `invNullPolicy_isEndpointDepPolicySolver`), Algorithm 2 soundness for `A W̌ = Bᵀ` (`algoUpdateBackwardPass_solves_endpointDepKKT`), full-rank and rank-deficient endpoint Lagrange multipliers (`endpointMultiplierFullRank`, `endpointMultiplierRangeSpace`), Algorithm 3 soundness for the full terminal-constrained KKT system (`algoComputeDirection_fullRank_solves_terminalConstrainedKKT`, `algoComputeDirection_rangeSpace_solves_terminalConstrainedKKT`), the corrected total value-function expansion (`deltaVTotalApprox_eq`), and a non-degenerate horizon-2 double-integrator instantiation (`exampleOCDataN2_solves_terminalConstrainedKKT`).
- `## Formalization Notes`: Mathematical discrepancies in `arXiv:2503.03897v1` and their adjusted formulations.

## Scope

All mathematical formulations, algorithms, and derivations in Sections II and III of `arXiv:2503.03897v1` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section IV reports numerical benchmarks and robotics simulations (aerial manipulation, quadruped/humanoid pose and gymnastics maneuvers, and MPC trials) that evaluate empirical solver performance and contain no mathematical theorems.

## Formalization Notes

Mathematical discrepancies identified in Maria Parilli, Sergi Martinez, and Carlos Mastalli, *"Endpoint-Explicit Differential Dynamic Programming via Exact Resolution"* (`arXiv:2503.03897v1`, `main.tex`), together with compiling counterexamples and exact repairs in `Papers/arxiv_2503_03897/`.

### 1. Total Value-Function Combination (`eq:value-func-cont-total`, `main.tex:625–628`)

- **Source statement**: In `eq:value-func-cont-total` (`main.tex:625–628`), the paper writes the combined value-function coefficients for $\delta\mathbf{u} = \delta\hat{\mathbf{u}} - \delta\widecheck{\mathbf{U}}_c \boldsymbol{\beta}^+$ as
  $$\Delta\mathcal{V}_{1,2} = \Delta\widehat{\mathcal{V}}_{1,2} + {\boldsymbol{\beta}^+}^\top \Delta\widecheck{\mathcal{V}}_{1,2} \boldsymbol{\beta}^+, \qquad \mathcal{V}_{x_1, x_2} = \widehat{\mathcal{V}}_{x_1, x_2} + {\boldsymbol{\beta}^+}^\top \widecheck{\mathcal{V}}_{x_1, x_2} \boldsymbol{\beta}^+.$$
- **Note**: Substituting $\delta\mathbf{u} = -(\hat{\boldsymbol{\pi}} - \widecheck{\boldsymbol{\pi}}_c \boldsymbol{\beta}^+) - \widehat{\boldsymbol{\Pi}}\delta\mathbf{x}$ together with the endpoint-shifted Q-gradients $\mathbf{Q}_x^{\mathrm{tot}} = \widehat{\mathbf{Q}}_x - \mathbf{Q}_{xc}\boldsymbol{\beta}^+$ and $\mathbf{Q}_u^{\mathrm{tot}} = \widehat{\mathbf{Q}}_u - \mathbf{Q}_{uc}\boldsymbol{\beta}^+$ into the quadratic Q-model produces affine terms in $\boldsymbol{\beta}^+$:
  1. For the gradient parts, $\mathcal{V}_{x_1} = \widehat{\mathcal{V}}_{x_1} - \widecheck{\mathcal{V}}_{xc_1}\boldsymbol{\beta}^+$ and $\mathcal{V}_{x_2} = \widehat{\mathcal{V}}_{x_2} - \widecheck{\mathcal{V}}_{xc_2}\boldsymbol{\beta}^+$ are linear in $\boldsymbol{\beta}^+$ with a minus sign (whereas ${\boldsymbol{\beta}^+}^\top \widecheck{\mathcal{V}}_{xc_{1,2}}\boldsymbol{\beta}^+$ is not a vector in $\mathbb{R}^{n_x}$ when $n_x \ne 1$).
  2. For the constant parts, expanding quadratic products of $(\hat{\boldsymbol{\pi}} - \widecheck{\boldsymbol{\pi}}_c \boldsymbol{\beta}^+)$ yields linear cross-terms in $\boldsymbol{\beta}^+$:
     $$\Delta\mathcal{V}_1 = \Delta\widehat{\mathcal{V}}_1 - 2{\boldsymbol{\beta}^+}^\top \widecheck{\boldsymbol{\pi}}_c^\top \mathbf{Q}_{uu}\hat{\boldsymbol{\pi}} + {\boldsymbol{\beta}^+}^\top \Delta\widecheck{\mathcal{V}}_{c_1}\boldsymbol{\beta}^+,$$
     $$\Delta\mathcal{V}_2 = \Delta\widehat{\mathcal{V}}_2 + {\boldsymbol{\beta}^+}^\top (\widecheck{\boldsymbol{\pi}}_c^\top \widehat{\mathbf{Q}}_u + \mathbf{Q}_{uc}^\top \hat{\boldsymbol{\pi}}) + {\boldsymbol{\beta}^+}^\top \Delta\widecheck{\mathcal{V}}_{c_2}\boldsymbol{\beta}^+,$$
     where $\Delta\widecheck{\mathcal{V}}_{c_2} = -\widecheck{\boldsymbol{\pi}}_c^\top \mathbf{Q}_{uc}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2503_03897.paperTotalValueFormula_counterexample` (`Papers/arxiv_2503_03897/EndpointDependentRiccati.lean`) constructs an instance with $n_x = n_u = n_r = 1$, $\mathbf{Q}_{uu} = 1$, $\hat{\boldsymbol{\pi}} = 1$, $\widecheck{\boldsymbol{\pi}}_c = 1$, and $\boldsymbol{\beta}^+ = 1$, where the true constant term is $\Delta\mathcal{V}_1 = 0$ while $\Delta\widehat{\mathcal{V}}_1 + {\boldsymbol{\beta}^+}^\top \Delta\widecheck{\mathcal{V}}_{c_1}\boldsymbol{\beta}^+ = 2$.
  - `deltaVTotal1`, `deltaVTotal2`, `vTotalX1`, `vTotalX2`, and `deltaVTotalApprox_eq` (`Papers/arxiv_2503_03897/EndpointDependentRiccati.lean`) formalize the exact expansion.

### 2. Value-Function Curvature Formula (`eq:value-func-cont-unconstrained`, `main.tex:394`) and Forward-Dynamics Transpose Notation (`main.tex:396`)

- **Source statement**: `eq:value-func-cont-unconstrained` (`main.tex:394`) writes $\mathcal{V}_{xx} = \mathbf{Q}_{xx} - 2\mathbf{Q}_{xu}\widehat{\boldsymbol{\Pi}} + \widehat{\boldsymbol{\Pi}}^\top \mathbf{Q}_{uu}\widehat{\boldsymbol{\Pi}}$, and line 396 omits the transpose on $\hat{\boldsymbol{\pi}}^\top \mathbf{Q}_u$.
- **Discrepancy & Repair**: When stagewise equality constraints $\mathbf{h}_x \ne 0$ are active, $\mathbf{Q}_{xu}\widehat{\boldsymbol{\Pi}}$ need not be symmetric; the symmetric Riccati curvature update is $\mathcal{V}_{xx} = \mathbf{Q}_{xx} - \mathbf{Q}_{xu}\widehat{\boldsymbol{\Pi}} - \widehat{\boldsymbol{\Pi}}^\top \mathbf{Q}_{ux} + \widehat{\boldsymbol{\Pi}}^\top \mathbf{Q}_{uu}\widehat{\boldsymbol{\Pi}}$ (`vHatXX` in `Papers/arxiv_2503_03897/EndpointIndependentRiccati.lean`), which reduces to $\mathbf{Q}_{xx} - \mathbf{Q}_{xu}\mathbf{Q}_{uu}^{-1}\mathbf{Q}_{ux}$ when $\mathbf{h}_x = 0, \mathbf{h}_u = 0$ (`forward_vHatXX_eq`). The forward-dynamics simplification $\Delta\widehat{\mathcal{V}}_1 = \hat{\boldsymbol{\pi}}_u^\top \mathbf{Q}_u$ is proved in `forward_deltaVHat1_eq` (and the corresponding endpoint-dependent identity $\Delta\widecheck{\mathcal{V}}_{c_1} = \widecheck{\boldsymbol{\pi}}_{u_c}^\top \mathbf{Q}_{uc}$ in `forward_deltaVCheck1_eq`).

### 3. Indefiniteness of the Optimal Control KKT Matrix (`eq:constrained-saddle-matrices`, `main.tex:286–296` vs. `main.tex:137`)

- **Source statement**: Section II (`main.tex:137`) assumes $\mathbf{A} \in \mathbb{S}_{++}^{n_w}$, whereas Section III-A (`eq:constrained-saddle-matrices`, `main.tex:286–296`) identifies $\mathbf{A}$ with the full banded optimal control KKT matrix of Eq. (12).
- **Discrepancy & Repair**: Because Eq. (12) places zero diagonal blocks on the dynamics costate rows ($\boldsymbol{\xi}^+$) and stagewise constraint multiplier rows ($\boldsymbol{\gamma}^+$), `ocKKTMatrix D` is symmetric (when $\mathcal{L}_{xx}, \mathcal{L}_{uu}$ are symmetric and $\mathcal{L}_{xu}^\top = \mathcal{L}_{ux}$) but indefinite (`¬ (ocKKTMatrix D).PosDef`). All optimal control resolution theorems in `EndpointIndependentRiccati.lean` and `EndpointDependentRiccati.lean` are proved directly under invertibility of the stagewise/terminal Schur complements without assuming `A.PosDef`.

### 4. Minor Typographical Notes in `main.tex`

- `main.tex:149–150`: The `(primal feasibility)` and `(dual feasibility)` annotations on the two KKT equations are swapped.
- `main.tex:226`: States *"even when the Schur complement is invertible"* where *"singular / rank-deficient"* is intended.
- `main.tex:272, 299, 331`: Writes $\bar{\mathbf{f}}_k$ for the stage-$k$ dynamics defect $\mathbf{f}_k(\mathbf{x}_k, \mathbf{u}_k) \ominus \mathbf{x}_{k+1}$ (`D.fBar k`).
- `main.tex:504`: Writes matrix dimension $(n_u + n_r) \times 2n_r$ in place of $(n_u + n_h) \times n_r$.

## Source & Attribution

- **Title**: Endpoint-Explicit Differential Dynamic Programming via Exact Resolution
- **Authors**: Maria Parilli, Sergi Martinez, Carlos Mastalli
- **Copyright**: Copyright © 2025 Maria Parilli, Sergi Martinez, Carlos Mastalli
- **Source**: [https://arxiv.org/abs/2503.03897](https://arxiv.org/abs/2503.03897) (`arXiv:2503.03897v1`, IEEE International Conference on Robotics and Automation, 2025)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: Distributed under CC BY 4.0 without warranties of any kind (see Section 5 of the CC BY 4.0 Public License at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: Adapted work (AI-generated Lean 4 formalization and documentation translated and adapted from the original preprint).
- **Non-Endorsement**: No endorsement by the original authors is implied.
