# On the Compatibility Conditions of Finite Deformations

Lean 4 formalization of Balázs Pere, *"On the compatibility conditions of finite deformations"* (`arXiv:2509.10525v1`).

## Source & Attribution

- **Title**: *On the compatibility conditions of finite deformations*
- **Author(s)**: Balázs Pere
- **Copyright**: Copyright © 2025 Balázs Pere (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10525 (`arXiv:2509.10525v1`); arXiv physics.class-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv-2509.10525.lean` — Root umbrella importing the five modules below.
- `Papers/arxiv-2509.10525/LoopCompatibility.lean` — Reference and deformed closed-loop line integrals (Eqs. (2), (3), (4)), total-differential deformation-gradient characterization (Eq. (5)), radial and star-convex Poincaré potential reconstruction from vanishing right tensor curl, and rectangular Stokes theorem (Eqs. (6), (8)).
- `Papers/arxiv-2509.10525/CurvilinearFrames.lean` — Dual curvilinear coordinate frames `DualFrame3` (covariant and reciprocal basis vectors), metric and reciprocal metric matrices, coordinate partial-derivative operators on vector and matrix fields, Christoffel symbols of the second kind (`christoffelSecond`), agreement with `TauCeti.Manifold.christoffelOfJet`, and the explicit cylindrical coordinate system witness (`cylindricalDualFrame`).
- `Papers/arxiv-2509.10525/CurvilinearCurvature.lean` — Curvilinear expansion of the double-curl bracket `doubleCurlBracket` (Eq. (7)), surface-element contraction identity against `curvilinearSurfaceElement` (Eq. (9)), equivalence between `christoffelRiemann` and `TauCeti.Manifold.riemannOfJet`, integral compatibility identities, and vanishing of the Christoffel–Riemann curvature on smooth coordinate frames and cylindrical coordinates.
- `Papers/arxiv-2509.10525/LinearizedCompatibility.lean` — Linearized Riemann curvature (`linearizedRiemannCov`, `linearizedRiemann`, Eq. (10)), double-curl incompatibility operator `incompatibilityCurl` (Eq. (11)), agreement with `Elasticity.saintVenantCompatibility` (Eq. (1)), pullback/pushforward line-element identities for Cauchy–Green metrics (`Ḡ = C`, `ḡ = b⁻¹`), and recovery of the Green–Lagrange and Saint–Venant compatibility equations.
- `Papers/arxiv-2509.10525/NonlinearWitness.lean` — Explicit 3D inhomogeneous warping-bending deformation field `u(x) = ((1/2) x₀ x₁² + x₁ x₂, 0, 0)` demonstrating vanishing Saint–Venant incompatibility of the linear strain Hessian (`∇ × ∂²A × ∇ = 0`), strict non-vanishing for the quadratic and Green–Lagrange strain Hessians (`∇ × ∂²E × ∇ ≠ 0`), and exact vanishing of the full nonlinear `riemannOfJet` curvature via Christoffel cancellation.
- `## Formalization Notes` — Formalization notes (`None.`).
