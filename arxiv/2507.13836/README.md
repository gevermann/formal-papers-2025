# Newton's Method for Nonlinear Mappings into Vector Bundles, Part II: Application to Variational Problems

Lean 4 formalization of `arXiv:2507.13836v1` (`arXiv:2507.13836v1`) inside
`namespace Papers.arxiv_2507_13836` under standard Lean axioms.

## Formalization Notes

The notes below record one minor formula discrepancy encountered while formalizing Laura Weigl, Ronny
Bergmann, and Anton Schiela, *"Newton's method for nonlinear mappings into vector bundles Part II:
Application to Variational Problems"* (`arXiv:2507.13836v1`, `arXiv:2507.13836v1`).

### 1. Omitted Flexural Stiffness Factor $\sigma(s)$ in the Inextensible Rod Connection Term

- **Source location**: `contentMain.tex`, Section 6.3 (*An
  Inextensible Elastic Rod*), unnumbered display on line 972 in
  `arXiv:2507.13836v1`.
- **Note**: On line 928, the rod model specifies a positive flexural stiffness
  $\overline{\sigma} > \sigma(s) \ge \underline{\sigma} > 0$, which weights the bending term both
  in the equilibrium equation `\eqref{eq:systemRod}` (line 947),
  $$\int_0^1 \sigma \langle \dot v, \dot{\phi}_v \rangle - \lambda(\phi_v)\,ds = 0,$$
  and in the Euclidean derivative $F'_{\mathbb{R}^9}(x)\,\delta x\,\phi$ (line 966). Evaluating
  the residual $F(x)$ on the connection test perturbation
  $\VTforward{x}'(x)\,\delta x\,\phi = (0, P'(v)\,\delta v\,\phi_v, 0)$ yields
  $$F(x)(\VTforward{x}'(x)\,\delta x\,\phi)
    = \int_0^1 \sigma(s)\,\langle \dot v, (P'(v)\,\delta v\,\phi_v)\dot{} \rangle
      - \lambda(P'(v)\,\delta v\,\phi_v)\,ds.$$
  In the unnumbered display on line 972, the factor $\sigma(s)$ multiplying
  $\langle \dot v, (P'(v)\,\delta v\,\phi_v)\dot{} \rangle$ is omitted:
  $$\int_0^1 \langle \dot v, (P'(v)\,\delta v\,\phi_v)\dot{} \rangle
    - \lambda(P'(v)\,\delta v\,\phi_v)\,ds.$$
  Note that in the numerical experiment immediately following on line 976, the authors set
  $\sigma \equiv 1$, for which the two expressions coincide identically.
- **Lean counterexample**: `Papers.arxiv_2507_13836.rodConnectionTerm_ne_without_stiffness` in
  `Papers/arxiv_2507_13836/InextensibleRod.lean` constructs a smooth inextensible rod configuration
  on $\mathbb{S}^2 \subset \mathbb{R}^3$ with $y(s) = (\sin s, 1 - \cos s, 0)$,
  $v(s) = \dot y(s) = (\cos s, \sin s, 0) \in \mathbb{S}^2$, homogeneous tangent perturbations
  $\delta v(s) = \phi_v(s) = s(1 - s)(0, 0, 1) \in T_{v(s)}\mathbb{S}^2$ vanishing at $s = 0$ and
  $s = 1$, constant flexural stiffness $\sigma(s) \equiv 2$ (satisfying
  $0 < 1 \le \sigma(s) < 3$), $\lambda \equiv 0$, and $\omega \equiv 0$. On this configuration,
  the true connection contribution evaluates to $-1/15$, whereas the unscaled expression on
  line 972 evaluates to $-1/30 \ne -1/15$ and does not satisfy the covariant derivative
  decomposition on line 960.
- **Formalized statement**: `Papers.arxiv_2507_13836.rodConnectionTerm` retains the stiffness
  factor $\sigma(s)$, `Papers.arxiv_2507_13836.hasDerivAt_rodResidual` proves the exact
  covariant derivative decomposition
  $Q^*_{F(x)} \circ F'(x)\,\delta x\,\phi = F'_{\mathbb{R}^9}(x)\,\delta x\,\phi + F(x)(\VTforward{x}'(x)\,\delta x\,\phi)$
  for general continuous $\sigma$, and `Papers.arxiv_2507_13836.rodConnectionTerm_one_eq_literal`
  recovers the line-972 expression when $\sigma \equiv 1$.

## Source & Attribution

- **Title**: *Newton's method for nonlinear mappings into vector bundles Part II: Application to variational problems*
- **Author(s)**: Laura Weigl, Ronny Bergmann, Anton Schiela
- **Copyright**: Copyright © 2025 Laura Weigl, Ronny Bergmann, Anton Schiela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.13836 (`arXiv:2507.13836v1`, `arXiv:2507.13836v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, lemmas, propositions, algorithmic
relations, embedded/submersed bundle formulas, finite-element discretizations, and variational
applications of `arXiv:2507.13836v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorem axioms.

- **Infinite-dimensional Banach generality (Sections 1–5)**: All differential-geometric and
  algorithmic results in Sections 1–5 are stated and proved on canonical `Mathlib` and `TauCeti`
  real Banach manifolds (`ModelWithCorners`, `ChartedSpace`, `IsManifold`) and Banach vector
  bundles (`TotalSpace`, `FiberBundle`, `VectorBundle`, `ContMDiffVectorBundle`) without
  finite-dimensionality assumptions. Dual vector bundles `DualBundle F E` use Mathlib's canonical
  continuous-linear-map bundle structure `TotalSpace (F →L[ℝ] ℝ) (fun y ↦ E y →L[ℝ] ℝ)` and
  coincide definitionally with `TauCeti.CotangentBundle` when `E` is the tangent bundle.
- **Variational applications and discretizations (Section 6)**: All analytical variational
  residuals, directional and covariant second derivatives, Moreau–Yosida semismoothness properties,
  piecewise-linear hat-basis discretizations, assembled Newton systems, block-tridiagonal sparsity
  properties, non-conservative force fields, boundary configurations, and curved `S²` manifold
  retractions in Section 6 are proved on `Mathlib` inner-product spaces, interval integrals, and
  the analytic 2-sphere manifold `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` (`𝓡 2`). As
  noted by the authors at the start of Section 6, PDE existence/convergence numerical analysis and
  empirical `Manopt.jl` convergence plots are outside the theoretical scope of the paper.

## Section-to-Module Mapping

| Paper Section (`contentMain.tex`) | Lean Module | Highlights |
|:--- |:--- |:--- |
| Section 2 (`\label{sec:Preliminaries}`, lines 41–130) | `Papers/arxiv_2507_13836/Preliminaries.lean` | Normed-space and manifold Newton-differentiability (`IsNewtonDifferentiableAt`, `IsManifoldNewtonDifferentiableAt` guarded on codomain chart sources), transition derivative rule (`coordChange_tangent_snd`), natural inclusion `\eqref{eq:defNaturalInclusion}` and trivialization product rule `\eqref{trivializationDerivative}` (`hasMFDerivAt_naturalInclusion`), vector transports and inverse transport derivatives (`IsVectorTransport`, `mfderiv_inv_comp_eq_neg_of_complete`). |
| Section 2 (`\label{sec:Preliminaries}`, lines 131–179) | `Papers/arxiv_2507_13836/Connections.lean` | Vertical and horizontal splittings (`isCompl_verticalSubspace_horizontalSubspace`), connection maps and trivialization connectors `\eqref{eq:Qtriv}` (`triv_connectionMap_apply`), fibrewise scaling homogeneity and Euler linearity (`isLinearConnectionMap_of_homogeneous_differentiableAt_zero`), back-transport consistency, smooth and semismooth primal Newton equations `\eqref{eq:NewtonEquationPrimal}` (`IsPrimalNewtonDirWrt`, `existsUnique_isPrimalNewtonDir_of_bijective`), and non-flat `ℝ²` witness. |
| Section 1 (`\eqref{eq:varLinear}`, `\eqref{eq:varVectorBundle}`) & Sections 3.1–3.5 (`\label{sec:NewtonDualVectorBundles}`, lines 182–289) | `Papers/arxiv_2507_13836/DualConnections.lean` | Dual bundles `DualBundle` and trivialization pairing `\eqref{eq:leTriv}` (`dualTriv_apply_primalTriv`), manifold variational problems and `C¹` cotangent differential `cotangentDiff`, dual connection maps (`\label{def:dualconnection}`, Proposition `\eqref{eq:Qstartriveq}`: `dualConnectionMap`, `dualConnectionMap_isConnectionMap`, `isDualConnectionPair_dualConnectionMap`), covariant product rule, smooth and semismooth dual Newton equations `\eqref{eq:NewtonEquationDual}` and `\eqref{eq:NewtonMapTriv}` (`dualNewtonOperatorWrt`, `IsDualNewtonDirWrt`), and `C¹` retractions (`IsRetraction`). |
| Section 3.5 (`\label{alg:Newton}`, lines 290–327) & Section 5 remark (lines 491–498) | `Papers/arxiv_2507_13836/VariationalNewton.lean` | Smooth and semismooth Algorithm 1 (`dualNewtonIterates`, `dualNewtonIteratesWrt`), equivalence of cotangent and Riemannian-gradient Newton steps (`isCotangentMinNewtonDir_iff_isRiemannianGradNewtonDir`), flat `ℝ²` witness, and curved `S²` (`𝓡 2`) tangential Levi-Civita connection instantiation (`isRieszCompatibleConnection_sphereTangentialConnection`, `sphereHeightObjective_cotangentMin_iff_riemannianGrad`). |
| Section 4 (`\label{sec:AffineCovariantDamping}`, lines 328–462) | `Papers/arxiv_2507_13836/AffineCovariantDamping.lean` | Algebraic Newton paths `\eqref{NewtonPath}` and tangency (`isPrimalNewtonDir_of_isAlgebraicNewtonPath`), covector back-transports and induced connections `\eqref{eq:dualconnection}`, Lemma `\ref{lem:VTconnection}` (`\eqref{eq:diffVtTriv}`: `connectorAt_transportPrimalConnection_eq_neg_back`, `connectorAt_transportPrimalConnection_eq_fwd`), Proposition `\ref{pro:propdual}` (`isDualConnectionPair_transportConnection`), Proposition `\ref{prop:computationDualConnection}` (`transportDualConnection_comp_mfderiv_apply`), simplified Newton equation `\eqref{eq:SimplifiedNewtonDual}`, affine covariance of `thetaRatio`, and Algorithm 2 with inner-loop finite termination (`exists_innerLoop_terminates`). |
| Section 5 (`\label{sec:CovDerivEmbedded}`, lines 466–567) | `Papers/arxiv_2507_13836/EmbeddedBundles.lean` | Orthogonal-projection transports and local bijectivity for `‖P_η - P_y‖ < 1` (`embeddedFwdTransportEquiv`), primal and dual connection formulas (`embedded_primalConnection_eq`, `embedded_dualConnection_eq`) and extension independence, submersed bundles `ker A(y)`, Lagrange multiplier existence/uniqueness/optimality (`lagrangeMultiplier_spec`, `lagrangeMultiplier_unique`, `restrictCovector_eq_zero_iff_lagrange`), unconditional Banach-codomain differentiability (`mdifferentiableAt_submersedFiber_starProjection`, `mdifferentiableAt_lagrangeMultiplier`), constrained dual connection `\eqref{eq:Qstarconstrained}` (`submersed_dualConnection_eq_lagrange`), Lagrangian Hessian `\eqref{eq:QstarconstrainedOpt}`, and `S²` submersion witness. |
| Section 1 (`\eqref{eq:Dirichlet}`, `\eqref{eq:GeodesicsVariational}`) & Section 6.1 (`\label{sec:ElasticGeodesics}`, lines 569–810) | `Papers/arxiv_2507_13836/ElasticGeodesics.lean` | Sphere projection and normalization retraction `\eqref{eq:pointwiseRetraction}` (`sphereOrthProj`, `sphereNormRetraction`), asymmetric winding force (`windingForce_not_symmetric_fderiv`), Dirichlet energy and continuous elastic geodesic covariant derivative `\eqref{eq:covariantDerivativeGeodesics}` (`hasDerivAt_elasticGeodesicResidual`), piecewise-linear hat basis `\eqref{eq:orthbasis}`, assembled Newton system `\eqref{eq:NewtonAb}`–`\eqref{eq:DiscretizationMatrix}`, block-tridiagonal sparsity (`assembledGeodesicMatrix_eq_zero_of_not_adjacent`), and discrete infinity norm. |
| Section 6.2 (`\label{sec:ObstacleProblemElasticGeodesics}`, lines 811–905) | `Papers/arxiv_2507_13836/ObstacleProblem.lean` | Curved `S²` manifold retraction (`isRetraction_sphereManifoldRetraction`), antipodal-jump non-Newton-differentiability witness (`not_isManifoldNewtonDifferentiableAt_sphere_antipodalJump`), Moreau–Yosida `posPart` Newton-differentiability (`isNewtonDifferentiableAt_posPart`), obstacle penalty energy and first variation (`hasDerivAt_obstaclePenaltyEnergy`), Euclidean and covariant second derivatives, north-pole cap specialization, and `C¹` curve Banach spaces (`C1Curve`, `TangentC1Curve`). |
| Section 6.2 (`\label{sec:ObstacleProblemElasticGeodesics}`, lines 846–872) | `Papers/arxiv_2507_13836/ObstacleOperators.lean` | Interval-integrability bounds and continuous linear first- and second-variation operators on `C1Curve` (`obstaclePenaltyDerivCLM`, `obstaclePenaltySecondDerivCLM`, `obstacleTransportedDerivCLM`, `obstacleCovariantSecondDerivCLM`). |
| Section 6.2 (`\label{sec:ObstacleProblemElasticGeodesics}`, lines 846–893) | `Papers/arxiv_2507_13836/ObstacleSemismooth.lean` | Genuine `IsNewtonDifferentiableAt` semismoothness across active/inactive transitions without non-contact assumptions (`isNewtonDifferentiableAt_obstaclePenaltyDerivCLM`, `isNewtonDifferentiableAt_obstacleTransportedDerivCLM`), north-pole cap specialization (`isNewtonDifferentiableAt_northPoleCap_transported`), and transverse cap-crossing `S²` curve witness (`capCrossingCurve`, `capCrossingCurve_contact`, `isNewtonDifferentiableAt_northPoleCap_capCrossing`). |
| Section 6.3 (`\label{sec:inextensibleRod}`, lines 909–1073) | `Papers/arxiv_2507_13836/InextensibleRod.lean` | Inextensible elastic rod pure/mixed formulations and covariant derivative (`hasDerivAt_rodResidual`), flexural-stiffness discrepancy check (`rodConnectionTerm_ne_without_stiffness`), and boundary data on `S²` (`rodInitV0_mem_sphere`, `rodInitV1_mem_sphere`). |
