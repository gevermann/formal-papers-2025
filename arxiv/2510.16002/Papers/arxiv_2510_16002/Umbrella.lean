module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González del Pino, Manuel Jesús
   Castro Díaz, Jorge Macías Sánchez, "Asymptotically well-balanced geostrophic reconstruction
   finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates",
   arXiv:2510.16002 (v1), https://arxiv.org/abs/2510.16002. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16002.AsymptoticWellBalanced
public import Papers.arxiv_2510_16002.EndToEndCWENO
public import Papers.arxiv_2510_16002.EndToEndMUSCL
public import Papers.arxiv_2510_16002.NumericalBenchmarks
public import Papers.arxiv_2510_16002.ThirdOrderAWBRemark
public import Papers.arxiv_2510_16002.TimeIntegrationAndCFL

/-!
# Asymptotically Well-Balanced Geostrophic Reconstruction Schemes for 2D Spherical NLSWE

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`, with
zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses) of Alejandro González
del Pino, Manuel Jesús Castro Díaz, and Jorge Macías Sánchez, *Asymptotically well-balanced
geostrophic reconstruction finite volumes numerical schemes for the 2D rotating NLSWE in spherical
coordinates* (`arXiv:2510.16002v1`, https://arxiv.org/abs/2510.16002).

## Scope

Every mathematical model, theorem, derivation, analytical construction, and numerical scheme
specification across Sections 1–5 of `arXiv:2510.16002v1` and Supplementary Materials `SM1`–`SM2`
(`anc/supplementary.pdf`) is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) strictly inside `namespace Papers.arxiv_2510_16002`:

- **Section 1 & Section 5 — Cartesian Rotating SWE, Jets & Benchmarks (`NumericalBenchmarks`)**:
  Cartesian rotating SWE residuals (`cartesianRotatingSWEResidual`,
  `cartesianRotatingSWETimeResidual`), meridional/zonal/oblique
  geostrophic jets `(1.3)`–`(1.5)`, Chertock stationary vortex (Section 5.1), smooth Gaussian hump
  numerical order test (Section 5.2), Galewsky mid-latitude planetary zonal jet (Section 5.3) with
  its `SM2` balanced height integral `(SM2.1)`–`(SM2.2)` and steady-solution proof, localized height
  perturbation and relative potential vorticity (Section 5.4), and NTHMP 2010 Gulf of Mexico
  analytic pressure disturbance bounds (Section 5.5).
- **Sections 2 & 4.1 — Spherical Rotating NLSWE (`SphericalNLSWE`)**: dimensional and dimensionless
  rotating NLSWE (`IsDimScalarSphericalSWESolution`, `IsCompactScalarSphericalSWESolution`,
  `IsVectorSphericalSWESolution`), conservative-pressure splitting, rotational invariance-like
  operators (`rotMatrix_mulVec_normalFlux`, `rotMatrix_mulVec_normalPressure`), asymptotic
  linearization, and spherical geostrophic equilibrium + meridional compatibility.
- **Section 3 & `SM1` — Path-Conservative Finite Volume Scheme (`FiniteVolumeScheme`,
  `ThirdOrderPerturbation`)**: 2D Cartesian longitude-latitude cells, 5- and 9-cell stencils,
  midpoint & 2-point Gauss quadrature via `PaperLib` `Quadrature.UnitRule` and
  `gaussLegendreUnitRule`, 1D PVM fluctuation `(SM1.1)`–`(SM1.2)`, 2D rotated fluctuation,
  semidiscrete operators (`semidiscreteRHSOrder2`, `semidiscreteRHSOrder3`), and uniform non-sonic
  perturbation bounds (`semidiscreteRHSOrder3_perturbation_bound`).
- **Section 4.2 & 4.2.1 — Well-Balanced Reconstruction (`WellBalancedReconstruction`)**: exact
  well-balancing (`IsExactlyWellBalanced`), 5-step well-balanced strategy (`wbFluctuations`,
  `wbReconstruct`), 2D MUSCL linear reconstruction, and 2D CWENO quadratic reconstruction built on
  shared `PaperLib` finite-volume carriers.
- **Sections 4.2.2 & 4.2.3 — Local Geostrophic Equilibria (`LocalGeostrophicEquilibrium`)**:
  second- and third-order null-divergence velocity fields, integrated free surfaces (`localEta2`,
  `localEta3`), 5-cell least-squares solver (`localCoeffs2`) with isotropic condition number `2`,
  third-order 2-point Gauss quadrature constant `localC3`, isotropic third-order normal-matrix
  spectral analysis showing condition-number quadrupling under mesh halving, and CWENO
  null-divergence projection (`cwenoDivFreeCoeffs3`).
- **Section 4.2.4 — Asymptotic Well-Balancing Theorem 1 & Remark 2 (`AsymptoticWellBalanced`,
  `EndToEndMUSCL`, `ThirdOrderAWBRemark`, `CWENOApproximation`, `CWENOWellBalancedBase`,
  `CWENOWellBalancedCell`, `EndToEndCWENO`)**: full-scheme water-at-rest exact well-balancing
  (Remark 1), proof chain `(4.12)`–`(4.18)` for Theorem 1, end-to-end 2nd-order
  MUSCL wiring (`awbOrder2_endToEnd_muscl_isBigO`) + Earth witness + literal Step 1/5 discrepancy,
  Remark 2 fixed-mesh $\mathcal{O}(\epsilon\Delta\varphi^2)$ Coriolis residual
  (`awbOrder3_fixedMesh_not_isBigO_sq`), three sharp third-order repairs, and end-to-end 3rd-order
  CWENO mesh-coupled wiring (`awbOrder3_endToEnd_cweno_meshCoupled_isBigO`) with Earth witness.
- **Sections 3 & 5 — Time Integration, CFL & Scheme Comparison (`TimeIntegrationAndCFL`)**: TVD
  RK2/RK3 SSP bounds built on `PaperLib` time integrators, global spherical CFL condition, and
  `Geos-NAWB2`/`Geos-NAWB3` vs. `Geos-AWB2`/`Geos-AWB3` comparisons.

Four source-level mathematical/typographical discrepancies in `arXiv:2510.16002v1` (sign of the
second bracket in Section 4.2.3's constant $C$, fixed-mesh Coriolis quadrature residual in
Section 4.2.4 Remark 2, missing `exp` in Section 5.3's $e_n$, and literal Step 1 / Step 5
$p_0^a \neq 0$ / fixed-mesh North-South neighbor jump behavior) are witnessed with compiling
counterexamples and documented alongside sharp repairs in `Papers/arxiv_2510_16002/README.md`
(`## Formalization Notes`).
Empirical GPU runtime simulation plots and converged $L^1$ error tables in Sections 5.1–5.5 are
computational experiments rather than deductive claims.
-/

@[expose] public section

namespace Papers.arxiv_2510_16002

end Papers.arxiv_2510_16002
