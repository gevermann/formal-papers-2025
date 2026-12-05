# Heat Conduction with Phase Change in Permafrost Modules of Vegetation Models

Lean 4 formalization of the mathematical model, finite element space-time discretization, nonlinear algebraic formulation, spectral/piecewise-affine well-posedness theory, and Katzenelson root-finding algorithm from David Hötten, Jenny Niebsch, Ronny Ramlau, and Walter Zulehner (`arXiv:2504.02475v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Heat Conduction with Phase Change in Permafrost Modules of Vegetation Models*
- **Author(s)**: David Hötten, Jenny Niebsch, Ronny Ramlau, Walter Zulehner
- **Copyright**: Copyright © 2025 David Hötten, Jenny Niebsch, Ronny Ramlau, Walter Zulehner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.02475 (`arXiv:2504.02475v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, theorems, and algorithmic properties in Sections 2–5 and Appendices A–B of `arXiv:2504.02475v1` under standard Lean axioms:

- **Section 2 (Mathematical Model)**: The 1D vertical soil-column spacetime domain $G = (0, D) \times (0, T)$, spatially heterogeneous frozen/mushy/unfrozen parameters, the classical two-phase Stefan problem with moving phase boundary $X(t)$, the piecewise affine enthalpy-to-temperature constitutive map $\beta(e, x)$, the phase-dependent thermal conductivity $k(u, x)$, continuity of the flux potential $k(\beta(e, x), x)\beta(e, x)$ across phase transitions, and the weak enthalpy formulation.
- **Section 3 (Discretization)**: The trapezoidal time-cutoff test function $\chi_\varepsilon(t)$, the $\varepsilon \to 0^+$ time-restricted weak identity, the $\theta$-method semi-discrete problem, 1D $P_1$ Lagrange hat basis functions on a subdivided mesh, the nodal interpolation operator $\Pi_h$, the lumped discrete inner product $(f, g)_h$ via the composite trapezoid rule, and the fully discrete space-time scheme.
- **Section 4 & Appendix A (System of Nonlinear Equations)**: The rectangular and square diagonal lumped mass matrices $\tilde{M}_h$ and $M_h$, the elementwise discrete heat flux $Q_j(\gamma)$ and its exact integral representation across sign changes (equation (4.5), proved in Appendix A), the assembled nonlinear flux operators $F$, $F^n$, and $\mathcal{B}$, equivalence of the fully discrete step with the nonlinear algebraic system, and the explicit Euler ($\theta = 0$) update and uniqueness.
- **Section 5 & Appendix B (Solving the Nonlinear System)**:
  - *Piecewise affine theory (`PaperLib.NumericalAnalysis.NonlinearEquations.PiecewiseAffine`)*: Leading principal minors, continuous piecewise affine maps (Scholtes 2012), and the Fujisawa–Kuh global homeomorphism theorem (Fujisawa and Kuh 1972).
  - *Tridiagonal spectral theory*: Positive diagonal similarity symmetrization and Gantmacher–Krein real and simple spectrum for tridiagonal matrices with negative off-diagonals, Gershgorin strict positivity of eigenvalue real parts under strict diagonal dominance, and column-decoupling positivity of all leading principal minors.
  - *Implicit system well-posedness*: Decomposition of $\mathbb{R}^\kappa$ into $3^\kappa$ box-shaped phase polyhedra $P_z$, exact piecewise affine formula for $F^n \circ \mathcal{B}$ on each $P_z$, strict column diagonal dominance and leading principal minor positivity of cell Jacobians $J_z = \Delta t^{-1} M_h + \theta A(z)$, global homeomorphism of the implicit residual map $\Phi$, and existence and uniqueness of solutions to the implicit time step for $\theta \in [0, 1]$ and $s^{n+1} \neq 0$.
  - *Katzenelson solver*: Closed-cell affine extension, Newton step residual contraction $\Phi(x + \lambda v) = (1 - \lambda)\Phi(x)$, polyhedral boundary-exit step bounds, finite-step termination in at most $3^\kappa$ iterations on non-degenerate trajectories, and the Appendix B discrete Katzenelson step and residual stopping criterion.

Empirical numerical experiments and global LPJmL climate simulation runs in Sections 6–8 are outside the scope of this formalization.

## Module Structure

| Source Section | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 | [`Papers/arxiv_2504_02475/EnthalpyModel.lean`](Papers/arxiv_2504_02475/EnthalpyModel.lean) | `spacetimeDomain`, `SoilThermalData`, `IsClassicalStefanSolution`, `enthalpyTemp`, `thermalCond`, `continuous_thermalCond_mul_enthalpyTemp`, `IsWeakEnthalpySolution` |
| Section 3.1 | [`Papers/arxiv_2504_02475/TimeDiscretization.lean`](Papers/arxiv_2504_02475/TimeDiscretization.lean) | `timeCutoff`, `weak_timeCutoff_identity`, `weak_time_restricted_identity`, `IsTimeDiscreteStep` |
| Section 3.2 | [`Papers/arxiv_2504_02475/Discretization.lean`](Papers/arxiv_2504_02475/Discretization.lean) | `SpatialMesh`, `hatBasis`, `interpVh`, `lumpedInner`, `lumpedInner_eq_trapezoid`, `DiscreteSoilData`, `IsFullyDiscreteStep` |
| Section 4 & Appendix A | [`Papers/arxiv_2504_02475/NonlinearSystem.lean`](Papers/arxiv_2504_02475/NonlinearSystem.lean) | `tildeMassMatrix`, `massMatrix`, `elementFlux`, `integral_elemThermalCond_mul_deriv_eq`, `fluxOp`, `nodalBeta`, `stepFluxOp`, `isFullyDiscreteStep_iff_nonlinearSystem`, `explicitEuler_isFullyDiscreteStep`, `explicitEuler_unique` |
| Section 5.1 | [`Papers/arxiv_2504_02475/MatrixSpectralTheory.lean`](Papers/arxiv_2504_02475/MatrixSpectralTheory.lean) | `charpoly_splits_of_tridiag_neg`, `rootMultiplicity_charpoly_eq_one_of_tridiag_neg`, `re_pos_of_hasEigenvalue_of_isStrictlyColDiagDominant`, `IsColumnSignCoupledTridiag`, `leadingPrincipalMinor_pos_of_specialTridiag` |
| Section 5.2 | [`Papers/arxiv_2504_02475/ImplicitSystem.lean`](Papers/arxiv_2504_02475/ImplicitSystem.lean) | `implicitSystemMap`, `PhaseZone`, `phasePolyhedron`, `fluxZoneMatrix`, `stepFluxOp_nodalBeta_eq_on_phasePolyhedron`, `isPiecewiseAffine_implicitSystemMap`, `implicitJacobian`, `leadingPrincipalMinor_implicitJacobian_pos`, `implicitSystemHomeomorph`, `existsUnique_isFullyDiscreteStep` |
| Section 5.3 & Appendix B | [`Papers/arxiv_2504_02475/KatzenelsonSolver.lean`](Papers/arxiv_2504_02475/KatzenelsonSolver.lean) | `katzenelsonNewtonDir`, `katzenelson_step_residual_scale`, `katzenelsonBoundExit`, `KatzenelsonTolerances`, `katzenelsonAlgStep`, `IsKatzenelsonTrajectory`, `katzenelsonTrajectory_steps_le_three_pow` |
| Umbrella Export | [`Papers/arxiv_2504_02475.lean`](Papers/arxiv_2504_02475/) | Re-exports all modules in `Papers.arxiv_2504_02475` |

## Formalization Notes

- **Theorem 5.6 (boundary flux vector sign)**: In the statement of Theorem 5.6 in `arXiv:2504.02475v1`, the piecewise affine identity is written as $F^n \circ \mathcal{B}(\eta) = A(z)[\eta - b(z)] + c^n$ with $c^n := [r_1^{\operatorname{sgn}(s^n)} s^n, 0, \dots, 0]^T$, whereas the accompanying proof derives $A(z)[\eta - b(z)] - c^n$ from $Q_1([s^n; \gamma]) = (k_1(\gamma_1)\gamma_1 - k_1(s^n)s^n)/h_1$. In `Papers/arxiv_2504_02475/ImplicitSystem.lean`, `bdryFluxVec` incorporates the negative sign in its first coordinate (`-(elemThermalCond d i s / m.elemSize i) * s`) so that `stepFluxOp_nodalBeta_eq_on_phasePolyhedron` holds as $A(z)[\eta - b(z)] + \mathrm{bdryFluxVec}(s)$, consistent with the paper's proof.
- **Proposition 5.5 (column diagonal dominance)**: The strict diagonal dominance assumption in Proposition 5.5 is formalized as strict *column* diagonal dominance (`IsStrictlyColDiagDominant`), matching the column-wise off-diagonal sign-coupling condition and the Section 5.2 cell Jacobians $J_z = \Delta t^{-1} M_h + \theta A(z)$.
- **Theorem 5.7 (surface enthalpy uniqueness for $s^{n+1} = 0$)**: Consistent with Remark 2 in Section 4 of the preprint, the interior enthalpy vector $\eta^{n+1}$ and full temperature vector $\gamma^{n+1}$ are uniquely determined for all $s^{n+1} \in \mathbb{R}$ (`existsUnique_implicitSystemMap_eq_zero`, `isFullyDiscreteStep_interior_unique`), while uniqueness of the surface enthalpy entry $\tilde{\eta}_0^{n+1}$ holds under $s^{n+1} \neq 0$ (`existsUnique_isFullyDiscreteStep`).
