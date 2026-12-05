# A Structure-Preserving Lagrangian Discontinuous Galerkin Method Using Flux and Slope Limiting

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Joshua Vedral, Nathaniel Morgan, Dmitri Kuzmin, and Jacob Moore, *A
structure-preserving Lagrangian discontinuous Galerkin method using flux and slope limiting*,
`arXiv:2510.25395` (`math.NA`, 2025).

## Formalization Notes

During the formalization of Joshua Vedral, Nathaniel Morgan, Dmitri Kuzmin, and Jacob Moore,
*A structure-preserving Lagrangian discontinuous Galerkin method using flux and slope limiting*
(`arXiv:2510.25395`, `lanl_paper_new.tex`), three typographical
discrepancies were identified in displayed equations. Each item below cites the compiled source
location in `arXiv:2510.25395`, provides a compiling Lean counterexample on a concrete stencil,
and records the amended statement formalized in `Papers.arxiv_2510_25395`.

---

### 1. Nodal Riemann Velocity Normalization (Section 4, eq. (4.3))

- **Compiled source statement**: Rearranging the subface Riemann force
  $\mathbf{F}_{cps_f}^* = a_{cps_f}\mathbf{n}_{cps_f}\boldsymbol{\sigma}_{l_{cp}} + \mu_{cps_f} a_{cps_f}(\mathbf{u}_p^* - \mathbf{u}_{l_{cp}})$
  and imposing nodal momentum balance
  $\sum_{\omega_c \in \mathcal{C}(p)} \sum_{s_f \in \mathcal{SF}(c,p)} \mathbf{F}_{cps_f}^* = 0$
  (eq. (4.2)), eq. (4.3) writes
  $$\mathbf{u}_p^* = \sum_{\omega_c \in \mathcal{C}(p)} \sum_{s_f \in \mathcal{SF}(c,p)} \frac{\mu_{cps_f} a_{cps_f} \mathbf{u}_{l_{cp}} - a_{cps_f} \mathbf{n}_{cps_f} \boldsymbol{\sigma}_{l_{cp}}}{\mu_{cps_f} a_{cps_f}},$$
  placing the denominator $\mu_{cps_f} a_{cps_f}$ inside the double summation rather than dividing
  the summed numerator by the total nodal impedance weight
  $W_p = \sum_{\omega_c \in \mathcal{C}(p)} \sum_{s_f \in \mathcal{SF}(c,p)} \mu_{cps_f} a_{cps_f}$
  outside the sum.
- **Counterexample (`Papers/arxiv_2510_25395/RiemannSolver.lean`)**: On a 1D two-subface vertex
  stencil (`Fin 2`, single subface per cell) with $\mu_{cps_f} = 1$, $a_{cps_f} = 1$, uniform
  corner velocity $u_{l_{cp}} = 1$, and zero stress $\boldsymbol{\sigma}_{l_{cp}} = 0$, the
  literal sum-of-quotients (`literalRiemannVelocity`) evaluates to $2 \neq 1$, violating
  uniform-flow preservation (`literalRiemannVelocity_ne_uniform`) and yielding net nodal force
  $2 \neq 0$ (`literalRiemannForce_sum_ne_zero`).
- **Formalized statement**: Defining
  $$\mathbf{u}_p^* = \frac{\sum_{\omega_c \in \mathcal{C}(p)} \sum_{s_f \in \mathcal{SF}(c,p)} \bigl(\mu_{cps_f} a_{cps_f} \mathbf{u}_{l_{cp}} - a_{cps_f} \mathbf{n}_{cps_f} \boldsymbol{\sigma}_{l_{cp}}\bigr)}{\sum_{\omega_c \in \mathcal{C}(p)} \sum_{s_f \in \mathcal{SF}(c,p)} \mu_{cps_f} a_{cps_f}}$$
  (`nodalRiemannVelocity`) restores uniform-flow invariance (`nodalRiemannVelocity_uniform_zeroStress`,
  `nodalRiemannVelocity_uniform_isotropic`), exact nodal momentum conservation
  (`nodalRiemannForce_sum_eq_zero`), and exact nodal total-energy conservation
  (`nodalRiemannEnergy_sum_eq_zero`) whenever $W_p \neq 0$.

---

### 2. Stray `= 0` in Subcell Surface-Integral Identity (Section 5.1, eq. (5.3))

- **Compiled source statement**: Rewriting the boundary integral on a single element $\omega_c$ in
  terms of subcell fluxes, eq. (5.3) prints
  $$\int_{\partial\omega_c} \mathbb{H}^*(\mathbf{u}^*, \boldsymbol{\sigma}^*; \mathbf{n})\,\mathrm{d}s = \sum_{p \in \mathcal{P}(c)} \sum_{s_f \in \mathcal{SF}(c,p)} a_{cps_f} \mathbb{H}_{cps_f} \cdot \mathbf{n}_{cps_f} = 0.$$
  While the global sum of boundary fluxes over all elements vanishes in a conservative scheme, the
  boundary flux on an individual element $\omega_c$ is nonzero in general and drives the cell-average
  evolution in eq. (5.4).
- **Counterexample (`Papers/arxiv_2510_25395/Discretization.lean`)**: On a 1D element with a single
  node and subface having $a = 1$, outward normal $n = 1$, velocity $u_p = 1$, and pressure $p = 0$,
  the specific-volume component of $a_{cps_f}\mathbb{H}_{cps_f}\cdot\mathbf{n}_{cps_f}$ equals
  $-1 \neq 0$ (`subcellSurfaceFlux_ne_zero_witness`).
- **Formalized statement**: Dropping the stray `= 0` gives the standard subcell boundary flux sum
  $\sum_{p \in \mathcal{P}(c)} \sum_{s_f \in \mathcal{SF}(c,p)} a_{cps_f} \mathbb{H}_{cps_f} \cdot \mathbf{n}_{cps_f}$,
  used directly in `fvElementAvgStep_eq` (corresponding to eq. (5.4)).

---

### 3. Clipping Bounds in Clip-and-Scale Slope Limiting (Section 5.4, eq. (5.14))

- **Compiled source statement**: For the clip-and-scale limited nodal reconstruction
  $\mathbb{U}_j^* = \bar{\mathbb{U}}_{h,c} + \mathbb{H}_{c,j}^* / m_{c,j}$ (eq. (5.13)),
  eq. (5.14) writes the fluctuation bounds as
  $$\mathbb{H}_{c,j}^{\min}|_{1/\varrho} := \gamma_{c,j}\bigl(\mathbb{U}_{c,j}^{\min}|_{1/\varrho} - \mathbb{U}_j|_{1/\varrho}\bigr), \qquad \mathbb{H}_{c,j}^{\max}|_{1/\varrho} := \gamma_{c,j}\bigl(\mathbb{U}_{c,j}^{\max}|_{1/\varrho} - \mathbb{U}_j|_{1/\varrho}\bigr)$$
  with $\gamma_{c,j} = m_{c,j} / \Delta t$. Because $\mathbb{H}_{c,j}^*$ represents a fluctuation
  around the cell average $\bar{\mathbb{U}}_{h,c}$ scaled by $m_{c,j}$ (rather than a time-stepped
  flux increment scaled by $\gamma_{c,j} = m_{c,j}/\Delta t$), centering at $\mathbb{U}_j$ and
  multiplying by $1/\Delta t$ fails to enforce
  $\mathbb{U}_{c,j}^{\min}|_{1/\varrho} \le \mathbb{U}_j^*|_{1/\varrho} \le \mathbb{U}_{c,j}^{\max}|_{1/\varrho}$.
- **Counterexample (`Papers/arxiv_2510_25395/Limiting.lean`)**: On a two-node cell with masses
  $m_{c,0} = m_{c,1} = 1$, time step $\Delta t = 1/2$, nodal specific volumes $(u_0, u_1) = (1, 3)$
  (cell average $\bar{\nu} = 2$), and local bounds $[3/2, 5/2]$, the literal bounds in
  eq. (5.14) produce $u_0^* = 3 > 5/2$ and $u_1^* = 1 < 3/2$
  (`literalSlopeBounds_violates_Icc`).
- **Formalized statement**: Defining the fluctuation bounds relative to the cell average,
  $$H_{c,j}^{\min} = m_{c,j}\bigl(\mathbb{U}_{c,j}^{\min}|_{1/\varrho} - \bar{\mathbb{U}}_{h,c}|_{1/\varrho}\bigr), \qquad H_{c,j}^{\max} = m_{c,j}\bigl(\mathbb{U}_{c,j}^{\max}|_{1/\varrho} - \bar{\mathbb{U}}_{h,c}|_{1/\varrho}\bigr),$$
  guarantees local bound preservation
  $\mathbb{U}_{c,j}^{\min}|_{1/\varrho} \le \mathbb{U}_j^*|_{1/\varrho} \le \mathbb{U}_{c,j}^{\max}|_{1/\varrho}$
  (`clipAndScaleStateUpdate_specVol_mem_Icc`) as well as weighted cell-average conservation
  (`clipAndScaleStateUpdate_weighted_avg_specVol`).

## Source & Attribution

- **Title**: *A structure-preserving Lagrangian discontinuous Galerkin method using flux and slope limiting*
- **Author(s)**: Joshua Vedral, Nathaniel Morgan, Dmitri Kuzmin, Jacob Moore
- **Copyright**: Copyright © 2025 Joshua Vedral, Nathaniel Morgan, Dmitri Kuzmin, Jacob Moore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25395 (`arXiv:2510.25395`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Boundary Disclosures

Every formalizable mathematical definition, discrete conservation identity, multidirectional
Riemann solver property, Zalesak flux-corrected transport (FCT) bound and positivity guarantee,
clip-and-scale slope limiter property, geometric conservation law (GCL) consistency analysis, SSP-RK2
invariant-domain property, and analytical benchmark identity in Sections 2–8 and the Appendix of
`arXiv:2510.25395` (`lanl_paper_new.tex`) is formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on reusable numerical
analysis modules in `PaperLib.NumericalAnalysis`. Three explicit scope notes apply:

1. **Discrete and semi-discrete operator formulation**: Spatial DG weak forms, subcell finite-volume
   element-average updates, multidirectional nodal Riemann solvers, Zalesak FCT and clip-and-scale
   limiters, SSP-RK2 updates, and 1D/2D triangular and quadrilateral GCL identities are formalized
   at the discrete/semi-discrete algebraic level over general finite element, node, and subface
   index sets in $d$ spatial dimensions. Continuous Sobolev/manifold triangulation spaces and
   floating-point CFD simulations producing the plots in Section 8 (`Fig. 2`–`Fig. 5`) are outside
   scope; Section 8 is formalized via the exact analytical initial conditions, energy source terms,
   Rankine-Hugoniot shock relations, and post-limiting stabilization identities.
2. **Post-slope-limiting stabilization parameter $\beta_c$ (Section 8)**: Both the direct nodal
   state scaling $\mathbb{U}_j^{*,\mathrm{new}} = \beta_c \mathbb{U}_j^*$ (`meshStabilizedState`)
   and the cell-average-preserving slope damping
   $\bar{\mathbb{U}}_{h,c} + \beta_c(\mathbb{U}_j^* - \bar{\mathbb{U}}_{h,c})$ (`slopeDampedState`)
   are formalized, showing that $\beta_c = 1$ recovers $\mathbb{U}_j^*$ identically while
   $\beta_c \neq 1$ scales the mass-weighted cell average by $\beta_c$ under direct state scaling
   and preserves the cell average under slope damping.
3. **Formula clarifications (`## Formalization Notes`)**: Three typographical formula discrepancies in
   `arXiv:2510.25395` (eqs. (4.3), (5.3), and (5.14)) are
   documented in `## Formalization Notes` with compiling Lean counterexample witnesses and amended definitions
   and theorems.

## Module Overview & Source Correspondence

### Reusable Numerical Analysis Modules (`PaperLib.NumericalAnalysis`)

- `PaperLib.NumericalAnalysis.DiscontinuousGalerkin.FluxCorrectedTransport`: multidimensional
  Zalesak FCT flux sums ($P^+, P^-$), bound ratios ($R^+, R^-$), correction factors $\alpha_p$,
  local upper/lower bound preservation (`fctUpdate_le_upper`, `lower_le_fctUpdate`), global
  positivity preservation (`fctUpdate_nonneg`, `fctUpdate_pos`), and discrete conservation under
  shared nodal factors (`sum_fctUpdate_eq_of_nodal_zero`).
- `PaperLib.NumericalAnalysis.DiscontinuousGalerkin.SlopeLimiter`: conservative clip-and-scale
  slope limiting (`clipInterval`, `clipAndScaleFlux`, `clipAndScaleNode`), unconditional
  zero-sum preservation (`sum_clipAndScaleFlux_eq_zero`), weighted cell-average conservation
  (`weighted_avg_clipAndScaleNode`), and local bound preservation (`clipAndScaleNode_mem_Icc`).
- `PaperLib.NumericalAnalysis.TimeIntegration.SecondOrderSSP`: forward Euler (`forwardEulerStep`)
  and two-stage second-order SSP Runge-Kutta (`sspRK2Step`) time steps, Shu-Osher convex
  combination decomposition (`sspRK2Step_eq_convex_comb`), convex invariant-set preservation
  (`sspRK2Step_invariant_convex`), exact integration of time-affine right-hand sides
  (`sspRK2Step_affine_rhs`), and the quadratic forward-Euler truncation residual
  (`forwardEulerStep_affine_rhs_residual`).

### Paper Modules (`Papers.arxiv_2510_25395`)

| Source section & equations | Module (`Papers/arxiv_2510_25395/...`) | Main declarations |
|:--- |:--- |:--- |
| Section 2 (eqs. (2.1)–(2.2)), Section 3 (eqs. (3.4), (3.6), Remark 3.1), Section 5.1 (eqs. (5.1)–(5.4)) | `Discretization.lean` | `ConservedState`, `idealGasPressure`, `isotropicStress`, `lagrangianFlux`, `subcellFlux`, `dgSemiDiscreteElementSum_eq`, `dgSemiDiscreteGlobalSum_eq_zero`, `fvElementAvgStep_eq`, `subcellSurfaceFlux_ne_zero_witness` |
| Section 4 (eqs. (4.1)–(4.3)) | `RiemannSolver.lean` | `acousticImpedanceFactor`, `subfaceRiemannForce`, `nodalImpedanceWeight`, `nodalRiemannVelocity`, `nodalRiemannVelocity_uniform_zeroStress`, `nodalRiemannVelocity_uniform_isotropic`, `nodalRiemannForce_sum_eq_zero`, `nodalRiemannEnergy_sum_eq_zero`, `nodalRiemannDissipation_eq`, `nodalInternalEnergyDissipation_nonneg`, `literalRiemannVelocity_ne_uniform`, `literalRiemannForce_sum_ne_zero` |
| Section 5.2 (eqs. (5.5)–(5.7)), Section 5.3 (eqs. (5.8)–(5.12), Remark 5.1), Section 5.4 (eqs. (5.13)–(5.16)) | `Limiting.lean` | `hoTemporalAvgVel`, `hoTemporalAvgNormal`, `nodalAntidiffusiveFlux`, `fvCellAvg_high_eq_low_add_antidiffusive`, `nodalAntidiffusiveFlux_sum_eq_zero`, `fctCellAvgUpdate`, `fctCellAvgUpdate_global_conservation`, `zalesakSpecVolElemFactor`, `zalesakSpecVolNodalFactor`, `fctCellAvgUpdate_specVol_nonneg`, `fctCellAvgUpdate_specVol_pos`, `limitedMeshVelocity`, `fctCellAvgUpdate_specVol_eq_limitedMeshVelocity`, `clipAndScaleSpecVolFactor`, `clipAndScaleStateUpdate`, `clipAndScaleStateUpdate_specVol_mem_Icc`, `clipAndScaleStateUpdate_weighted_avg`, `literalSlopeBounds_violates_Icc` |
| Section 6 (eq. (6.1)), Appendix (triangular and quadrilateral GCL consistency) | `GCLConsistency.lean` | `gcl1DAlgebraicVolume`, `gcl1DGeometricVolume`, `gcl1D_consistent`, `gclSubcellVolumeRate`, `sspRK2_gcl_exact_of_affine`, `forwardEuler_gcl_residual_of_affine`, `triangleArea2D_eq_det`, `triangleGeometricVolumeChange_eq`, `triangleGCL_forwardEuler_translation`, `triangleGCL_forwardEuler_rotation_ne`, `triangleGCL_sspRK2_consistent`, `quadArea2D_eq_det`, `quadGeometricVolumeChange_eq`, `quadGCL_forwardEuler_translation`, `quadGCL_forwardEuler_rotation_ne`, `quadGCL_sspRK2_consistent` |
| Section 7, Section 8 | `TimeIntegrationAndBenchmarks.lean` | `dgEulerStage`, `dgSSPRK2Step`, `nodalPositionSSPRK2Step`, `convex_specVolNonnegCone`, `convex_specVolPosCone`, `dgSSPRK2Step_specVol_nonneg`, `dgSSPRK2Step_specVol_pos`, `dgSSPRK2Step_global_conservation`, `meshStabilizedState`, `slopeDampedState`, `taylorGreenPressure_pos`, `sedovOriginPressure_pos`, `nohShockSpeed_eq`, `nohDensityPlateau_eq`, `nohInitialVel_norm_sq`, `triplePointState` |
