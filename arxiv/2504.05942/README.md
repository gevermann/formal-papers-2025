# Higher-Order Meshless Schemes for Hyperbolic Equations (`arXiv:2504.05942`)

Lean 4 formalization of the mathematical constructions, stability and positivity results,
polynomial reproduction theorems, and MOOD/WENO properties from Klaas Willems, Axel Klar, and
Giovanni Samaey, *Higher-Order Meshless Schemes for Hyperbolic Equations* (`arXiv:2504.05942`).

## Formalization Notes

Formalization of `main.tex` (`arXiv:2504.05942`) revealed three
formula discrepancies in displayed equations. Each is verified by a concrete counterexample and
repaired in `Papers/arxiv_2504_05942/Errata.lean` under standard Lean axioms.

### 1. Missing Solution Jump Factor in 2D Tangential Midpoint Flux (`main.tex:263`, eq. `(16)` / `eq:sFlux`)

- **Compiled text**: Equation `(16)` (`eq:sFlux`) writes
  $$(\vec{a} \cdot \hat{s}_{ij}) u_{ij} = (\vec{a} \cdot \hat{s}_{ij}) \frac{u_i + u_j}{2} - \mathrm{sign}(\bar{\beta}_{ij}) \frac{|\vec{a} \cdot \hat{s}_{ij}|}{2},$$
  omitting the factor $(u_j - u_i)$ on the second (diffusive) term.
- **Note**: On a constant state $u_i = u_j = 1$ with $\vec{a} \cdot \hat{s}_{ij} = 1$ and
  $\bar{\beta}_{ij} = 1$, eq. `(16)` evaluates to $1 - \frac{1}{2} = \frac{1}{2} \neq 1$, and
  substituting eq. `(16)` into eq. `(14)` (`eq:PraveenDivergence2`) leaves an inhomogeneous
  constant term instead of producing eq. `(17)` (`main.tex:266`).
- **Repair & Lean verification**: Multiplying the diffusive term by $(u_j - u_i)$ (`tangentMidpointFlux`
  in `Papers/arxiv_2504_05942/FirstOrder.lean`) restores constant-state consistency and yields
  eq. `(17)` identically (`chandrashekar2DRhs_eq_flux_divergence`). Disproofs of the printed formula
  are formalized in `erratum_eq17_sFlux_constant_state` and
  `erratum_eq17_sFlux_nonvanishing_const_divergence` (`Papers/arxiv_2504_05942/Errata.lean`).

### 2. Weight Subscript in 2D MLS Cross-Moment Sum (`main.tex:96-97`, eqs. `(7)`–`(8)` / `eq:2Dalfaij`–`eq:2Dbetaij`)

- **Compiled text**: In the numerators of $\alpha_{ij}$ and $\beta_{ij}$ (`eq:2Dalfaij` and
  `eq:2Dbetaij`), the cross-moment factor is written
  $\left(\sum_{k \in \mathcal{C}_i} w_{ij} \Delta y_{ik} \Delta x_{ik}\right)$ with fixed weight
  $w_{ij}$ inside the $k$-summation rather than $w_{ik}$.
- **Note**: When stencil weights $w_{ik}$ are non-constant across $k \in \mathcal{C}_i$, the
  printed expressions fail to solve the 2D weighted least-squares normal equations (`main.tex:85-92`)
  and fail affine reproduction $\sum_{j \in \mathcal{C}_i} \alpha_{ij} \Delta y_{ij} = 0$.
- **Repair & Lean verification**: Replacing $w_{ij}$ by $w_{ik}$ inside the $k$-sum (`mls2DSxy`,
  `mls2DAlpha`, `mls2DBeta` in `Papers/arxiv_2504_05942/Defs.lean`) recovers the normal equations
  (`mls2DDeriv_normalEq`) and exact affine reproduction (`mls2DDeriv_affine`). Concrete 2-neighbour
  counterexamples for the printed formula are proved in `erratum_eq7_eq8_weight_index` and
  `erratum_eq7_alpha_dy_nonzero` (`Papers/arxiv_2504_05942/Errata.lean`).

### 3. Left-Hand-Side Subscript in 2D Neighbor Midpoint Reconstruction (`main.tex:333`, eq. `(39)` / `eq:2DMUSCLmidpointRec2`)

- **Compiled text**: Equation `(39)` (`eq:2DMUSCLmidpointRec2`) writes $\bar{u}_{ij}$ on the
  left-hand side for the quadratic Taylor expansion from neighbour $j$:
  $$\bar{u}_{ij} = u_j - \frac{\Delta x_{ij}}{2}\partial_x \tilde{u}_j - \frac{\Delta y_{ij}}{2}\partial_y \tilde{u}_j + \frac{\Delta x_{ij}^2}{8}\partial_{xx}\tilde{u}_j + \frac{\Delta y_{ij}^2}{8}\partial_{yy}\tilde{u}_j + \frac{\Delta x_{ij}\Delta y_{ij}}{4}\partial_{xy}\tilde{u}_j,$$
  duplicating the symbol $\bar{u}_{ij}$ defined in eq. `(38)` (`eq:2DMUSCLmidpointRec1`).
- **Note**: On cubic data $u(x, y) = x^3$ with $(x_i, y_i) = (0, 0)$ and
  $(x_j, y_j) = (2, 0)$ (so $(u_i, \partial_x u_i, \partial_{xx} u_i) = (0, 0, 0)$ and
  $(u_j, \partial_x u_j, \partial_{xx} u_j) = (8, 12, 12)$), eq. `(38)` gives $0$ while eq. `(39)`
  gives $2$ (with exact midpoint value $u(1, 0) = 1$), so both equations cannot define the same
  quantity $\bar{u}_{ij}$.
- **Repair & Lean verification**: Following the 1D notation in eqs. `(22)` and `(24)`
  (`eq:1DMUSCLmidpointRec1` and `eq:1DMUSCLmidpointRec2`), eq. `(39)` defines the neighbour-side
  reconstruction $\bar{u}_{ji}$ (`muscl2DReconRight` in `Papers/arxiv_2504_05942/HigherOrder.lean`),
  verified in `erratum_eq36_2d_muscl_rhs_label` (`Papers/arxiv_2504_05942/Errata.lean`).

## Source & Attribution

- **Title**: *Higher-Order Meshless Schemes for Hyperbolic Equations*
- **Author(s)**: Klaas Willems, Axel Klar, Giovanni Samaey
- **Copyright**: Copyright © 2025 Klaas Willems, Axel Klar, Giovanni Samaey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05942 (`arXiv:2504.05942`); DOI: https://doi.org/10.1007/s10915-025-03124-4; Journal of Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, schemes, algebraic identities, positivity and discrete maximum
principle proofs, quadratic polynomial exactness theorems, and MOOD/WENO properties in Sections 2–4
of `main.tex` are formalized inside `namespace Papers.arxiv_2504_05942`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5
consists of empirical Julia simulation plots and runtime benchmarks, which are outside the scope of
deductive theorem proving.

## Module Structure

- `Papers/arxiv_2504_05942.lean`: Root export module importing all four submodules.
- `Papers/arxiv_2504_05942/Defs.lean`: Gaussian weights (`eq:WeightFunction`), distance-threshold
  neighbourhood stencils (`section:GFDMIntro`), 1D and 2D Moving Least Squares (MLS) normal
  equations (`main.tex:85-92`), closed-form Cramer coefficients (`eq:2Dalfaij`–`eq:2Dbetaij`),
  Cauchy–Schwarz solvability for non-collinear stencils (`main.tex:98`), variational optimality
  (`eq:minLeastSquares`), affine polynomial reproduction, and a bridge to
  `MovingLeastSquares.stdError`.
- `Papers/arxiv_2504_05942/FirstOrder.lean`: 1D upwind meshless scheme and forward Euler discrete
  maximum principle and positivity under the 1D CFL condition (`section:FirstOrder1D`,
  `eq:1DCFLCondition`); 2D rotated-frame divergence identity (`eq:PraveenDivergence1`–`eq:PraveenDivergence2`),
  upwind normal and diffusive tangential midpoint fluxes (`eq:nFlux`–`eq:sFlux`), and 2D forward
  Euler discrete maximum principle and positivity under the 2D CFL condition (`section:FirstOrder2D`).
- `Papers/arxiv_2504_05942/HigherOrder.lean`: 1D and 2D meshless MUSCL quadratic midpoint
  reconstructions (`eq:1DMUSCLGradient`–`eq:1DMUSCLmidpointRec2`, `eq:2DMUSCLmidpointRec1`–`eq:2DMUSCLmidpointRec2`),
  exactness on quadratic polynomials, non-positivity witness for unlimited 1D MUSCL (`main.tex:297`),
  MOOD strict and relaxed discrete maximum principles (`eq:DMP`, `eq:RelaxedDMP`), the improved
  `u2` curvature criterion (`eq:MOODu3A`–`eq:MOODu4B`) with its ratio bound in `[0, 1]` and
  negation invariance (`section:MUSCLMOOD`), and 1D/2D meshless WENO convex combinations
  (`section:WENO`, `eq:1DWENOCoeff`) built on `NumericalAnalysis.wenoRecon`.
- `Papers/arxiv_2504_05942/Errata.lean`: Concrete counterexamples and amended formulations for
  three formula discrepancies in `main.tex` (see `## Formalization Notes`).
