# Semi-Analytical Isogeometric Analysis for Thermal Simulation in Metal Additive Manufacturing

Lean 4 formalization of the mathematical formulations, analytical heat-source solutions,
variational decompositions, isoparametric isogeometric Galerkin discretizations, generalized
`θ`-method time-integration analysis, and trivariate NURBS quarter-cylinder benchmark geometry from
Yang Yang, Ye Ji, Matthias Möller, and Can Ayas, *"Efficient thermal simulation in metal additive
manufacturing via semi-analytical isogeometric analysis"* (`arXiv:2511.20432`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2511_20432`.

## Source & Attribution

- **Title**: *Efficient thermal simulation in metal additive manufacturing via semi-analytical isogeometric analysis*
- **Author(s)**: Yang Yang, Ye Ji, Matthias Möller, Can Ayas
- **Copyright**: Copyright © 2025 Yang Yang, Ye Ji, Matthias Möller, Can Ayas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20432 (`arXiv:2511.20432`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical definitions, analytical point-source formulas, boundary-value problem
  decompositions, weak Galerkin formulations, isoparametric NURBS transformations, mass/stiffness
  matrix properties, `θ`-method stability and Crank–Nicolson second-order consistency theorems, and
  quarter-cylinder NURBS geometry constructions in Sections 2–3 (`arXiv:2511.20432`) are
  formalized unconditionally under standard Lean axioms.
- Empirical timing measurements, finite-element mesh-generation benchmarks, and numerical contour
  plots reported in the numerical experiments of Section 3 are not included as formal theorems;
  the exact analytical benchmark parameters (`Ti-6Al-4V` material properties, quadratic NURBS
  quarter-cylinder control net and weights on `[0, 2]^3` outside the unit quarter-cylinder at
  `(2, 0)`, Jacobian determinant positivity, single-pulse laser source at
  `(2 - 1.1 √2 / 2, 1.1 √2 / 2, 2)`, offset-arc contour scan trajectories, relative error metric
  `E_r`, and normalized mesh-size scaling `h / r_0`) are formalized directly.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Governing heat equation & analytical point-source solution `T̃`) | `Papers/arxiv_2511_20432/PointSourceHeat.lean` | `ThermalMedium`, `thermalDiffusivity`, `ti6Al4VMedium`, `PointHeatSource`, `depositedEnergy`, `modifiedTime`, `pointSourceTemp`, `superposedSourceTemp`, `heat_conduction_iff_linear_heat`, `contDiff_pointSourceTemp_space`, `hasDerivAt_pointSourceTemp_time`, `heat_eq_pointSourceTemp`, `heat_eq_superposedSourceTemp`, `gradient_pointSourceTemp`, `pointSourceTemp_nonneg`, `pointSourceTemp_le_peak`, `integral_pointSourceTemp`, `normalDeriv_pointSourceTemp_eq_zero_of_plane` |
| Section 2.1–2.2 (Temperature decomposition `T = T̃ + T̂`, complementary BVP & weak form) | `Papers/arxiv_2511_20432/IsogeometricGalerkin.lean` | `normalHeatFlux`, `complementaryNeumannFlux`, `netHeatLossRate`, `netHeatLossRate_eq_zero_iff_complementaryFlux`, `top_normalDeriv_eq_zero_iff`, `heat_eq_reconstructed_iff_complementary`, `reconstructed_initial_eq_iff`, `weakFormResidual`, `box_green_first_identity`, `box_weak_form_of_strong_form` |
| Section 2.3 (Isogeometric discretization & isoparametric Jacobian) | `Papers/arxiv_2511_20432/IsogeometricGalerkin.lean` | `jacobianDet`, `isoparametric_grad_chain_rule`, `isoparametric_grad_inv_transpose`, `splineField`, `igaMassMatrix`, `igaStiffnessMatrix`, `igaLoadVector`, `igaMassMatrix_isSymm`, `igaStiffnessMatrix_isSymm`, `igaMassMatrix_posSemidef`, `igaStiffnessMatrix_posSemidef`, `igaMassMatrix_posDef`, `iga_galerkin_semi_discrete_system` |
| Section 2.4 (Time integration: generalized `θ`-method & Crank–Nicolson accuracy) | `Papers/arxiv_2511_20432/ThetaTimeIntegration.lean` | `thetaSystemLhs`, `thetaSystemRhs`, `theta_step_eq_linear_system`, `thetaSystemLhs_posDef`, `existsUnique_theta_step`, `theta_step_energy_identity`, `theta_step_energy_dissipation`, `theta_method_unconditional_stability`, `theta_method_multistep_stability`, `crankNicolson_energy_conserving_of_zero_stiffness`, `exists_forwardEuler_energy_growth`, `crankNicolson_second_order_truncation`, `reconstructedTemp_dirichlet_field` |
| Section 3.1–3.2 (Quarter-cylinder NURBS benchmark geometry, error metrics & contour scan) | `Papers/arxiv_2511_20432/QuarterCylinderNURBS.lean`, `Papers/arxiv_2511_20432/IsogeometricGalerkin.lean` | `xiKnotVector`, `etaKnotVector`, `zetaKnotVector`, `quarterCylinderArcCtrl`, `quarterCylinderOuterCtrl`, `quarterCylinderCtrl3D`, `quarterCylinderWeights`, `quarterCylinderTopSurface`, `quarterCylinderSolid`, `quarterCylinderArcPoint_on_circle`, `quarterCylinderSolid_mem_benchmark_domain`, `benchmarkLaserSource`, `quarterCylinderSolid_jacobianDet_pos`, `relativeTempError`, `normalizedElementSize`, `offsetArcPoint`, `contourScanSources_causal_truncation` |

## Formalization Notes

- **Initial condition for the analytical point-source field (Section 2.1, Eq. (11))**: The paper remarks that $\hat{T}(\mathbf{x}, 0) = T_c$ follows from $\tilde{T}(\mathbf{x}, 0) = 0$. When a point source has activation time $t^{(I)} = 0$ (as in Section 3.1), however, the modified time $\tau^{(I)} = t^{(I)} - r^2 / (8\alpha)$ is strictly negative, so $0 - \tau^{(I)} > 0$ and $\tilde{T}^{(I)}(\mathbf{x}, 0) > 0$. In the formalization, `superposedSourceTemp_zero_of_modifiedTime_nonneg` and `reconstructed_initial_eq_iff` explicitly require `0 ≤ modifiedTime` ($\tau^{(I)} \ge 0$) to ensure $\tilde{T}(\mathbf{x}, 0) = 0$, while `pointSourceTemp_pos_at_zero_of_activation_zero` establishes that `activationTime = 0` yields `0 < pointSourceTemp m s x 0`.
- **Domain and regularity scope for the weak-form derivation (Section 2.2, Eq. (12))**: While `weakFormResidual` is stated for general domains `V`, the strong-to-weak divergence-theorem derivation `box_weak_form_of_strong_form` (together with `box_green_first_identity`) is proved on 3D rectangular boxes `[a, b]` using Mathlib's box divergence theorem with explicit `C^2` regularity for the solution and `C^1` regularity for the test function, rather than on general curved domains.
- **Unit conventions in Section 3.1 vs. Section 3.2**: In `Papers/arxiv_2511_20432/QuarterCylinderNURBS.lean`, `contourScanSource` (Section 3.2) uses millimeter-scale units (`spotRadius = 2e-2` mm, scanning speed `v = 500` mm/s) matching the `[0, 2]^3` NURBS cube, whereas `singleLaserPulse` (Section 3.1) uses SI meters (`spotRadius = 2e-5` m).
