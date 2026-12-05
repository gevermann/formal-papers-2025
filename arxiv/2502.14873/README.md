# Well-posedness and trivial solutions to inverse eigenstrain problems

Lean 4 formalization of `arXiv:2502.14873v1` (*Well-posedness and trivial solutions to inverse
eigenstrain problems* by Christopher Wensrich, Sean Holman, William Lionheart, Vladimir Luzin,
Dylan Cuskelly, Oliver Kirstein, and Filomena Salvemini).

## Formalization Notes

The notes below record three typographical slips identified in Section 5 of the compiled TeX source
(`manuscript.tex`, `arXiv:2502.14873v1`) during formalization,
together with compiling Lean 4 counterexamples under the paper's standing assumptions and the
amended statements proved in [`Axisymmetric.lean`](Papers/arxiv_2502_14873/Axisymmetric.lean).

### 1. Missing Poisson Weighting Factors in Axisymmetric Zero-Traction Boundary Condition

- **Source location**: `manuscript.tex`, Section 5.1, Equation (20), line 331.
- **Printed statement**:
  $$\left[\frac{\mathrm{d}U_r}{\mathrm{d}r} + \frac{U_r}{r}\right]_{r=R} = \left[(1-\nu)\epsilon_{rr}^* + \nu\epsilon_{\theta\theta}^* + \nu(\epsilon_{zz}^* - \bar{\epsilon}_{zz})\right]_{r=R}.$$
- **Note**: Under the paper's cylindrical Hooke's law, Equation (15)
  (`manuscript.tex:296`), $\sigma_{rr} = \frac{E}{(1+\nu)(1-2\nu)}\big((1-\nu)(\frac{\mathrm{d}U_r}{\mathrm{d}r} - \epsilon_{rr}^*) + \nu(\frac{U_r}{r} - \epsilon_{\theta\theta}^*) + \nu(\bar{\epsilon}_{zz} - \epsilon_{zz}^*)\big)$. Setting $\sigma_{rr}(R) = 0$ for $E > 0$ and $\nu \in (-1, \frac{1}{2})$ yields $(1-\nu)\frac{\mathrm{d}U_r}{\mathrm{d}r} + \nu\frac{U_r}{r}$ on the left-hand side rather than $\frac{\mathrm{d}U_r}{\mathrm{d}r} + \frac{U_r}{r}$. (When $U_r = \alpha r + U_p$ as in `manuscript.tex:410`, $(1-\nu)\alpha + \nu\alpha = \alpha$, so line 410 itself is unaffected.)
- **Counterexample and formalization**:
  - Counterexample (`erratum_zeroTraction_counterexample` in [`Axisymmetric.lean`](Papers/arxiv_2502_14873/Axisymmetric.lean)):
    With $E = 1$, $\nu = 1/4$, $R = 1$, $U_r(r) = \frac{7}{3}r - \frac{4}{3}r^2$ ($U_r(0) = 0$),
    $\bar{\epsilon}_{zz} = 0$, and $\epsilon^* = 0$, the radial traction vanishes ($\sigma_{rr}(1) = 0$),
    yet $U_r'(1) + U_r(1)/1 = 2/3 \ne 0$.
  - Adjusted formulation (`axisym_zeroRadialStress_iff` in [`Axisymmetric.lean`](Papers/arxiv_2502_14873/Axisymmetric.lean)):
    $$\sigma_{rr}(R) = 0 \iff (1-\nu) U_r'(R) + \nu \frac{U_r(R)}{R} = (1-\nu)\epsilon_{rr}^*(R) + \nu\epsilon_{\theta\theta}^*(R) + \nu(\epsilon_{zz}^*(R) - \bar{\epsilon}_{zz}).$$

### 2. Index Shift in Particular-Solution Polynomial Coefficients $\alpha_i$

- **Source location**: `manuscript.tex`, Section 5.3, unnumbered
  display at line 404.
- **Printed statement**: For $U_p = \sum_{i=1}^{l+1} \alpha_i r^{l+1-i}$ and $b = \sum_{i=1}^{l-1} b_i r^{l-1-i}$,
  $$\alpha_i = \begin{cases} 0 & \text{for } i = l \text{ or } l + 1, \\ \dfrac{b_i}{(l-i)^2 - 1} & \text{otherwise.} \end{cases}$$
- **Note**: Applying the radial operator $L_{\mathrm{ax}}(r^k) = \frac{\mathrm{d}^2(r^k)}{\mathrm{d}r^2} + \frac{1}{r}\frac{\mathrm{d}(r^k)}{\mathrm{d}r} - \frac{r^k}{r^2} = (k^2 - 1) r^{k-2}$ to the exponent $k = l + 1 - i$ produces $(l + 1 - i)^2 - 1 = (l - i)(l - i + 2)$ in the denominator, not $(l - i)^2 - 1$ (which also divides by zero at $i = l - 1$).
- **Counterexample and formalization**:
  - Counterexample (`erratum_particularCoeff_counterexample` in [`Axisymmetric.lean`](Papers/arxiv_2502_14873/Axisymmetric.lean)):
    For $l = 2$ and $1$-based index $i = 1$ ($i \ne l, l+1$), $(l - i)^2 - 1 = 0$, whereas
    $(l + 1 - i)^2 - 1 = 3$ and $U_p(r) = \frac{1}{3} r^2$ satisfies $L_{\mathrm{ax}}(U_p)(r) = 1$.
  - Adjusted formulation (`axisymParticularPoly` and `axisym_particular_solves_ode` in
    [`Axisymmetric.lean`](Papers/arxiv_2502_14873/Axisymmetric.lean)): $\alpha_i = \frac{b_i}{(l + 1 - i)^2 - 1}$ for
    $1 \le i \le l - 1$ ($0$-based $0 \le i \le l - 2$) and $\alpha_i = 0$ otherwise.

### 3. Coefficient Formula in Polynomial Axisymmetric Null-Space Relation

- **Source location**: `manuscript.tex`, Section 5.3, unnumbered
  display at line 433.
- **Printed statement**: For $\epsilon_{rr}^* = \sum_{i=1}^l f_i r^{l-i}$ and $\epsilon_{\theta\theta}^* = \sum_{i=1}^l g_i r^{l-i}$,
  $$f_i = \left(l - i + 2 - \frac{1}{l - i}\right) g_i \quad \text{and} \quad h_i = 0 \text{ for } i \ne l.$$
- **Note**: Substituting $\epsilon_{\theta\theta}^*(r) = \sum_{i=1}^l g_i r^{l-i}$ into the null-space relation $\epsilon_{rr}^*(r) = \frac{\mathrm{d}}{\mathrm{d}r}\big(r\epsilon_{\theta\theta}^*(r)\big) = \frac{\mathrm{d}}{\mathrm{d}r}\sum_{i=1}^l g_i r^{l-i+1}$ gives $f_i = (l - i + 1) g_i$ for all $1 \le i \le l$, matching the dual orthogonal-complement formula $g_i = (l - i + 1) f_i$ printed five lines later in Equation (25) (`manuscript.tex:438`). The printed expression $(l - i + 2 - \frac{1}{l - i}) g_i$ disagrees whenever $l - i \ne 1$ and divides by zero at $i = l$.
- **Counterexample and formalization**:
  - Counterexample (`erratum_polyNullCoeff_counterexample` in [`Axisymmetric.lean`](Papers/arxiv_2502_14873/Axisymmetric.lean)):
    For $l = 3$ and $1$-based index $i = 1$ ($i \ne l$), $\epsilon_{\theta\theta}^*(r) = r^2$ ($g_1 = 1$)
    has $\frac{\mathrm{d}}{\mathrm{d}r}(r \cdot r^2) = 3 r^2$, requiring $f_1 = (3 - 1 + 1) \cdot 1 = 3$,
    whereas $(3 - 1 + 2 - \frac{1}{3 - 1}) \cdot 1 = \frac{7}{2} \ne 3$.
  - Adjusted formulation (`axisym_poly_null_relation` in [`Axisymmetric.lean`](Papers/arxiv_2502_14873/Axisymmetric.lean)):
    $f_i = (l - i + 1) g_i$ ($0$-based: $f_i = (l - i) g_i$ for $0 \le i < l$).

## Source & Attribution

- **Title**: Well-posedness and trivial solutions to inverse eigenstrain problems
- **Authors**: Christopher Wensrich, Sean Holman, William Lionheart, Vladimir Luzin, Dylan Cuskelly,
  Oliver Kirstein, Filomena Salvemini
- **Identifier**: `arXiv:2502.14873v1` (<https://arxiv.org/abs/2502.14873>)
- **Copyright**: Copyright © 2025 the author(s).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty disclaimer**: As stated in CC BY 4.0 Section 5 (<https://creativecommons.org/licenses/by/4.0/legalcode>),
  the work is provided without warranties of any kind ("as-is", without representations or
  warranties of any kind, express or implied).
- **Adaptation & modification notice**: This directory (`Papers/arxiv_2502_14873/` and
  `Papers/arxiv_2502_14873.lean`) is an AI-generated Lean 4 formalization adapted from the source
  preprint `arXiv:2502.14873v1`. All mathematical definitions, equations, and proofs have been
  translated into formal Lean 4 code, with three typographical formula corrections in Section 5
  documented in `## Formalization Notes`.
- **Non-endorsement**: No endorsement of this adaptation by the original authors or by arXiv is implied.

## Scope

- Every theorem and lemma in `Papers/arxiv_2502_14873/` is proved unconditionally under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
  axioms.
- **Experimental / numerical scope**: Sections 6.2 and 7.2 report neutron-diffraction measurements
  from the KOWARI diffractometer on ancient Roman bronze medical probes (RD Milns Antiquities
  Museum) and an additively manufactured Inconel 718 sample, together with numerical Tikhonov
  least-squares fits (`manuscript.tex:443-595, 650-757`); all analytical definitions, governing
  equations, boundary conditions, null-space characterizations, polynomial constraints, and
  tomographic reconstruction identities used in those sections are formalized.

## Module Map

- [`Papers/arxiv_2502_14873.lean`](Papers/arxiv_2502_14873/): Umbrella module re-exporting all five
  submodules below under `namespace Papers.arxiv_2502_14873`.
- [`ContinuumOps.lean`](Papers/arxiv_2502_14873/ContinuumOps.lean): 3D Euclidean vector/tensor operators (`Vec3`, `Tensor3`,
  `tensorContract`, `tensorMulVec`, `outerProd`, `partialDeriv`, `symmGrad`, `tensorDiv`, `vecDiv`),
  commutativity of mixed second partial derivatives (`partialDeriv_comm`), and symmetric linear
  elasticity laws (`ElasticityLaw`, `isotropicElasticityLaw`, `identityElasticityLaw`).
- [`DomainDivergence.lean`](Papers/arxiv_2502_14873/DomainDivergence.lean): Bounded open 3D divergence domains (`DomainFlux`),
  concrete rectangular boxes (`boxDomainFlux`), tensor integration by parts
  (`integral_tensorContract_symmGrad_eq`), and the stress-balance theorem (`averageStress_eq_zero`).
- [`EigenstrainNullSpace.lean`](Papers/arxiv_2502_14873/EigenstrainNullSpace.lean): Forward eigenstrain boundary-value
  problem (`SolvesForwardEigenstrain`), infinitesimal rigid-body characterization (`cross3`,
  `rigidBody_of_symmGrad_eq_zero_on_convex`), null-space identification ($\ker \mathcal{F} =
  \mathrm{im}\,\nabla_s$), Saint-Venant compatibility (`saintVenantOp`), Beltrami–Maxwell stress
  functions (`beltramiOp`, `maxwellTensor`), elastic-energy orthogonal decomposition
  (`energyInnerProd`, `range_null_decomp_unique`), the trivial inverse solution
  $\epsilon^{*\perp_C} = -S : \sigma$ (`trivial_solution_solves_inverse_problem`), and the
  Helmholtz PDE characterization (`helmholtz_decomp_bvp_iff`).
- [`Axisymmetric.lean`](Papers/arxiv_2502_14873/Axisymmetric.lean): Cylindrical axisymmetric Hooke's law, radial
  Euler–Cauchy equilibrium equation (`axisym_equilibrium_iff_govEq`), zero radial surface traction
  (`axisym_zeroRadialStress_iff`), cylindrical $L^2$ orthogonal complement
  (`axisym_orth_complement_innerProd_eq_zero`), polynomial particular and homogeneous solutions
  (`axisym_particular_solves_ode`, `axisym_twoByTwo_solution`), polynomial null and orthogonal-complement
  constraints (`axisym_poly_null_relation`, `axisym_poly_orth_constraints`), and compiling
  counterexamples for the three Section 5 misprints (`erratum_*_counterexample`).
- [`CubeAndTomography.lean`](Papers/arxiv_2502_14873/CubeAndTomography.lean): Symmetric cubic Maxwell bubble construction
  (`symmetricCubeFlux`, `cubeBubble3D`, `cubicMaxwellTensor`), exact six-face zero-traction and
  equilibrium proof (`cube_bubble_maxwell_isEquilibriumStress`), elementary symmetric polynomials
  (`elemSymm1`, `elemSymm2`, `order24_maxwell_basis_count`), Longitudinal Ray Transform
  (`longitudinalRayTransform`, `lrt_symmGrad_eq_zero`), back-projection (`backProjection`),
  solenoidal eigenstrain recovery (`neg_solenoidal_strain_solves_eigenstrain_bvp`), and the
  Inconel-718 unit-cube joint non-vacuity witness (`slm_cube_nonvacuous_witness`).
