# Adjoint-Based Optimization of the Rayleigh–Bénard Instability with Melting Boundary

Lean 4 formalization of Tomas Fullana, Alejandro Quirós Rodríguez, Vincent Le Chenadec, and Taraneh Sayadi, *"Adjoint-based optimization of the Rayleigh-Bénard instability with melting boundary"* (`arXiv:2503.23831v1`).

## Source & Attribution

- **Title**: *Adjoint-based optimization of the Rayleigh-Bénard instability with melting boundary*
- **Author(s)**: Tomas Fullana, Alejandro Quirós Rodríguez, Vincent Le Chenadec, Taraneh Sayadi
- **Copyright**: Copyright © 2025 Tomas Fullana, Alejandro Quirós Rodríguez, Vincent Le Chenadec, Taraneh Sayadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23831 (`arXiv:2503.23831v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The paper studies optimal control of a solid–liquid phase-change system heated from below (Rayleigh–Bénard convection coupled with a melting interface tracked via a signed-distance level-set function $\phi$). To avoid differentiating the full Navier–Stokes equations, the authors derive an *incomplete continuous adjoint problem* in which the forward fluid velocity field $\mathbf{u}$ is treated as a known parameter, retaining only the adjoint thermal advection–diffusion equations and a moving-interface adjoint level-set transport equation.

All formalized definitions, PDE and boundary-condition predicates, differential-geometric surface transport theorems, finite-difference numerical scheme properties, continuous adjoint first-variation identities, L-BFGS curvature updates, and boundary actuator parametrizations are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

**Scope boundary**: The numerical PDE simulations and empirical convergence curves reported in Section 4 (`Ra = 10^4` and `Ra = 10^5` adaptive quadtree runs in Basilisk) are computational experiments rather than deductive mathematical theorems and are not simulated in Lean; all analytical regime inequalities (`Ra_eff < Ra_c` vs. `Ra_eff > Ra_c`), L-BFGS algorithmic properties, and actuator target identities from Section 4 are formalized and proved.

## Section-to-Module Mapping

| Paper Section (`arXiv:2503.23831v1`) | Lean Module | Key Declarations |
|---|---|---|
| **Appendix A**: Surface Calculus (Theorem A, Theorem B, Corollary 1 / Corollary B) | `Papers.arxiv_2503_23831.ShapeCalculus` | `signedDistance`, `unitNormal`, `PeriodicCurve2D`, `MovingPeriodicCurve2D`, `meanCurvature`, `tangentialDiv`, `hasDerivAt_curveIntegral_normalPerturbation` (Theorem A), `hasDerivAt_movingCurveIntegral` (Theorem B), `integral_movingCurve_ibp` (Corollary 1 / Corollary B) |
| **Section 2**: Governing Equations & Numerical Discretization (Forward Problem `(FP)`, Stefan condition, upwind velocity extension, Mikula semi-implicit scheme) | `Papers.arxiv_2503_23831.ForwardProblem` | `prandtlNumber`, `rayleighNumber`, `stefanNumber`, `effectiveRayleighNumber`, `criticalRayleighNumber`, `benchmark_subcritical_ra1e4`, `benchmark_supercritical_ra1e5`, `IsForwardSolution`, `stefan_normal_velocity_equiv`, `upwindStep2D_convex_bounds`, `div_smul_field_product_rule`, `mikulaImplicitOperator_injective` |
| **Section 3**: Optimization & Incomplete Continuous Adjoint (cost functional `J`, Minimization Problem `(MP)`, Lagrange functional `L`, first-variation identities, Adjoint Problem `(AP)`) | `Papers.arxiv_2503_23831.AdjointProblem` | `CostWeights`, `trackingCostFunctional`, `IsOptimalControl`, `AdjointFields`, `IsAdjointSolution`, `time_ibp_with_terminal_cost`, `spatial_ibp_with_dirichlet_multiplier`, `advection_ibp_1d`, `lagrangian_levelSet_interface_ibp`, `hasDerivAt_control_lagrangian` |
| **Section 4**: L-BFGS Method & Boundary Actuators (Algorithm 1, actuator basis 1, actuator basis 2) | `Papers.arxiv_2503_23831.OptimizationControl` | `bfgsInverseUpdate`, `bfgsInverseUpdate_secant`, `bfgsInverseUpdate_isSymmetric`, `bfgsInverseUpdate_posDef`, `bfgsSearchDirection_descent`, `lbfgsInverseHessian_posDef`, `LBFGSStoppingCriteria`, `basisOneActuator`, `basisOneActuator_case1_bounds`, `basisTwoActuator`, `basisTwoActuator_periodic`, `basisTwoActuator_case2Target` |
| **Barrel Entry Point** | `Papers.arxiv_2503_23831` | Re-exports all four modules and proves `rayleigh_benard_melting_adjoint_summary` and `appendixA_shape_calculus_summary` |

## Formalization Notes

- **Corollary 1 / Corollary B naming**: In the LaTeX source (`RB.tex`), the `Corollary` environment reuses the `theorem` counter (`\renewcommand*{\thelemma}{\Alph{theorem}}`), so the third statement in Appendix A (Corollary 1) renders as `Corollary B` in the compiled PDF. Both names are noted in the documentation for `integral_movingCurve_ibp`.
- **Theorem A integration domain (`ShapeCalculus.lean`)**: In `RB.tex`, Theorem A prints `\int_D` for the boundary integral domain `\int_\Gamma` used in Section 3. `hasDerivAt_curveIntegral_normalPerturbation` integrates over the boundary curve `Γ`.
- **Forward system `(FP.e)` (`ForwardProblem.lean`)**: In `RB.tex`, display equation `(FP.e)` duplicates `(FP.d)` without the convection term `u · ∇T_L` in the same liquid domain `Ω_L(t)`. `IsForwardSolution` retains the convection-diffusion law `(FP.d)` consistent with the Lagrangian and adjoint `(AP.b)`.
- **Adjoint system `(AP.g)` and `(AP.i)` (`AdjointProblem.lean`)**: In `RB.tex`, `(AP.i)` prints `β_4` as a typographical misprint for the control weight `β_3` defined in the cost functional and used in the control gradient equation and Algorithm 1; similarly `(AP.g)` prints `+∂_t ψ + div(ψ v)` and `[∇Θ^I]^S_L · n` in place of the derived conservation law `-∂_t ψ = ∇ψ · v + ψ div_Γ v + |∇φ|⁻¹ (∂T/∂n) Θ^I` and multiplier `Θ^I = -[∇Θ]^S_L · n`. `IsAdjointSolution` and `hasDerivAt_control_lagrangian` use the derived forms and `β_3`.
- **Algorithm 1 memory update (`OptimizationControl.lean`)**: In `RB.tex`, the memory-push step of Algorithm 1 prints `{s^{l-m}, s^{l-m}}` for the secant curvature pair `{s^{k-1}, g^{k-1}}` with `g^{k-1} = ∇J^k - ∇J^{k-1}`. The rank-two inverse-Hessian update (`bfgsInverseUpdate`, `lbfgsInverseHessian`) is formalized with the standard secant pair `(s, y)`.
- **Auxiliary PDE solution predicates (`IsForwardSolution`, `IsAdjointSolution`)**:
  - `IsForwardSolution` encodes the bulk PDEs, initial conditions, Dirichlet temperature boundary conditions, and Stefan interface jump conditions of `(FP)` with `St = 1`, while omitting the no-slip velocity boundary conditions (`u = 0` on `y = 0` and `Γ(t)`), lateral `b`-periodicity in `x`, and ambient regularity assumptions.
  - `IsAdjointSolution` encodes the reverse-time adjoint thermal PDEs, terminal conditions, homogeneous Neumann outer-boundary conditions, and interface/level-set adjoint laws `(AP.a)`–`(AP.h)`, while leaving the auxiliary outer-boundary Dirichlet multipliers `AdjointFields.adjDirichletSolid` and `AdjointFields.adjDirichletLiquid` unconstrained (their identification `Θ^D = Θ` is proved separately in `spatial_ibp_with_dirichlet_multiplier`), omitting the `κ (φ^f - φ_d)^2` curvature term in `(AP.h)` (retaining the `∂/∂n` term via `normalDeriv`), and without a formal theorem bridging `IsOptimalControl` to `IsAdjointSolution`.
