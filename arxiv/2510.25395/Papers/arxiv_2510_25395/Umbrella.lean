module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Vedral, Nathaniel Morgan, Dmitri
   Kuzmin, Jacob Moore, "A structure-preserving Lagrangian discontinuous Galerkin method using
   flux and slope limiting", arXiv:2510.25395, https://arxiv.org/abs/2510.25395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25395.Discretization
public import Papers.arxiv_2510_25395.RiemannSolver
public import Papers.arxiv_2510_25395.Limiting
public import Papers.arxiv_2510_25395.GCLConsistency
public import Papers.arxiv_2510_25395.TimeIntegrationAndBenchmarks

/-!
# A Structure-Preserving Lagrangian Discontinuous Galerkin Method Using Flux and Slope Limiting

Formalization in Lean 4 (`v4.36.0-rc2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of:

> **Joshua Vedral, Nathaniel Morgan, Dmitri Kuzmin, and Jacob Moore**, *A structure-preserving
> Lagrangian discontinuous Galerkin method using flux and slope limiting*, `arXiv:2510.25395`
> (`math.NA`, 2025).
> Source: `https://arxiv.org/abs/2510.25395` (`lanl_paper_new.tex`),
> licensed under CC BY 4.0 (`https://creativecommons.org/licenses/by/4.0/`).

## Mathematical Scope

This formalization covers the mathematical definitions, discrete conservation laws, multidirectional
nodal approximate Riemann solver properties, Zalesak flux-corrected transport (FCT) positivity and
bound preservation, clip-and-scale slope limiting, geometric conservation law (GCL) consistency
analyses for 1D intervals, 2D triangles, and 2D straight-edged quadrilaterals, SSP-RK2 invariant
cones, and analytical benchmark identities in Sections 2–8 and the Appendix of `arXiv:2510.25395`,
built atop reusable numerical-analysis modules in
`PaperLib.NumericalAnalysis.DiscontinuousGalerkin` and
`PaperLib.NumericalAnalysis.TimeIntegration`. Section 8 numerical PDE simulations and plots on
discretized 2D/3D meshes are represented through their exact analytical initial data, source
terms, Rankine-Hugoniot relations, and post-limiting stabilization identities rather than
floating-point simulation runs.

## Main Declarations

- `Papers.arxiv_2510_25395.Discretization`: conserved Lagrangian state `ConservedState`,
  polytropic ideal-gas equation of state `idealGasPressure`, isotropic stress `isotropicStress`,
  Lagrangian/subcell flux tensors, element-level and global semi-discrete DG conservation
  (`dgSemiDiscreteElementSum_eq`, `dgSemiDiscreteGlobalSum_eq_zero`), and subcell finite-volume
  element-average evolution (`fvElementAvgStep_eq`).
- `Papers.arxiv_2510_25395.RiemannSolver`: directional acoustic impedance factor
  `acousticImpedanceFactor`, subface Riemann force `subfaceRiemannForce`, normalized nodal
  Riemann velocity `nodalRiemannVelocity`, uniform-flow preservation, exact nodal momentum and
  total-energy conservation (`nodalRiemannForce_sum_eq_zero`, `nodalRiemannEnergy_sum_eq_zero`),
  and semi-discrete Riemann entropy dissipation (`nodalRiemannDissipation_eq`,
  `nodalInternalEnergyDissipation_nonneg`).
- `Papers.arxiv_2510_25395.Limiting`: low/high-order temporal averages, nodal antidiffusive
  fluxes (`fvCellAvg_high_eq_low_add_antidiffusive`, `nodalAntidiffusiveFlux_sum_eq_zero`),
  flux-corrected cell-average updates (`fctCellAvgUpdate`, `fctCellAvgUpdate_global_conservation`),
  Zalesak specific-volume positivity (`fctCellAvgUpdate_specVol_nonneg`,
  `fctCellAvgUpdate_specVol_pos`), limited nodal mesh velocity equivalence
  (`fctCellAvgUpdate_specVol_eq_limitedMeshVelocity`), and clip-and-scale slope limiting
  (`clipAndScaleStateUpdate_specVol_mem_Icc`, `clipAndScaleStateUpdate_weighted_avg`).
- `Papers.arxiv_2510_25395.GCLConsistency`: 1D GCL consistency (`gcl1D_consistent`),
  exact SSP-RK2 integration of time-affine GCL rates (`sspRK2_gcl_exact_of_affine`), and exact
  algebraic-versus-geometric volume change formulas for 2D triangles and straight-edged
  quadrilaterals (`triangleGeometricVolumeChange_eq`, `triangleGCL_sspRK2_consistent`,
  `quadGeometricVolumeChange_eq`, `quadGCL_sspRK2_consistent`).
- `Papers.arxiv_2510_25395.TimeIntegrationAndBenchmarks`: SSP-RK2 updates for element states
  and nodal positions (`dgSSPRK2Step`, `nodalPositionSSPRK2Step`), convex specific-volume cones
  (`dgSSPRK2Step_specVol_nonneg`, `dgSSPRK2Step_specVol_pos`), global conservation
  (`dgSSPRK2Step_global_conservation`), post-limiting parameter $\beta_c$ (`meshStabilizedState`,
  `slopeDampedState`), and analytical properties of the 2D Taylor-Green vortex, 3D Sedov blast
  wave, 3D Noh problem, and 2D triple point problem.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes and Lean counterexample witnesses
addressing three typographical formula discrepancies in `arXiv:2510.25395` (`\label{eq:rievel}`,
and `\label{eq:locbounds}`).
-/

public section

namespace Papers.arxiv_2510_25395

end Papers.arxiv_2510_25395
