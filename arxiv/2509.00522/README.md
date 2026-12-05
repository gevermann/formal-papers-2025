# Stabilization Techniques for Immersogeometric Analysis of Plate and Shell Problems in Explicit Dynamics

Lean 4 formalization of *"Stabilization techniques for immersogeometric analysis of plate and shell problems in explicit dynamics"* (`arXiv:2509.00522v1`).

## Source & Attribution

- **Title**: *Stabilization techniques for immersogeometric analysis of plate and shell problems in explicit dynamics*
- **Author(s)**: Giuliano Guarino, Yannis Voet, Pablo Antolin, Annalisa Buffa
- **Copyright**: Copyright © 2025 Giuliano Guarino, Yannis Voet, Pablo Antolin, Annalisa Buffa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00522 (`arXiv:2509.00522v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in [`Papers/arxiv_2509_00522.lean`](Papers/arxiv_2509_00522/) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using shared canonical carriers from `Mathlib` and `PaperLib` (`ParametricSurface.invFirstFundForm`, `Matrix.deformationMatrix`, `Matrix.infinitesimalStrain`, `Elasticity.FourthOrderTensor`, `Elasticity.shearModulus`, `Elasticity.lameFirstParam`, `BSpline`, `Matrix.PosDef`, `Matrix.rowSum`, block positive-definiteness).

- **Analytical scope:** Formalizes Sections 1–4 and Appendices A–B in full, including differential shell geometry, Reissner–Mindlin kinematics and curvilinear strain reduction, Neumann-series thickness approximations, plane-stress reduction, thickness integration, consistent mass SPD theory, row-sum mass lumping (`lem: PD_cond` and its non-necessity/sharpness witnesses), local polynomial extension stabilization (1D cubic `C^2` and 2D quadratic `C^1` extension properties and sparsity containment), semi-discrete mass assembly, Kirchhoff zero-shear kinematics, and the analytical benchmark geometry and load identities of Section 5 (Examples 1–5).
- **Numerical simulation notes:** Section 5 compares numerical solutions computed in GeoPDEs (MATLAB/Octave) and reports $L^2$/$L^\infty$ error and CFL plots; those empirical finite-element simulation curves and the narrative Section 6 (*Conclusion*) are outside formal theorem proving.
- **Source discrepancy repaired:** A Case-1 parameter discrepancy in Appendix B.3 (`Article.tex:1191-1194`) regarding the 3D vs. plane-stress Lamé parameter $\lambda$ is refuted via a concrete counterexample (`paperLameFormula_planeStress_counterexample`) and repaired (`shellElasticityEffectiveCoeff_lameFirstParam`); see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [ShellGeometry.lean](Papers/arxiv_2509_00522/ShellGeometry.lean) | Sec. 2.1 (`Article.tex:140-215`) | `invFirstFundForm`, `invFirstFundForm_posDef`, `contravariantBasis`, tangent reconstruction, normal curvature extrema, `IsAdmissibleSlenderness`, `shellExtension`, `fderiv_shellExtension_single` |
| [ShellKinematics.lean](Papers/arxiv_2509_00522/ShellKinematics.lean) | Sec. 2.2, App. A (`Article.tex:217-285, 1042-1070`) | `covariantStrain_eq_half_inner_add`, `rmDisplacement`, `vecPartialDeriv_rmDisplacement`, `rmCovariantStrain_reduction` |
| [ShellReduction.lean](Papers/arxiv_2509_00522/ShellReduction.lean) | App. B.1, B.3 (`Article.tex:1096-1216`) | `det_volumeJacobian_eq_quadratic`, `det_surfaceFrame_sq_eq_det_firstFundForm`, `volumeJacobian_inv_eq_tsum`, remainder bounds `O(ξ₃²)`, `O(|ξ₃|)`, `approxElasticity_quadContract_planeStress` |
| [ShellVariational.lean](Papers/arxiv_2509_00522/ShellVariational.lean) | Sec. 2.3, App. B.2–B.5 (`Article.tex:286-318, 1119-1261`) | `paperLameFormula_planeStress_counterexample`, `shellElasticityEffectiveCoeff_lameFirstParam`, `quadContract_shellElasticityTensor_pos_of_youngPoisson`, `thickness_inertia_reduction`, `xi3InertiaCouplingMatrix_nonDiag_witness`, `thickness_internal_reduction`, `IsRMVariationalSolution` |
| [ConsistentMass.lean](Papers/arxiv_2509_00522/ConsistentMass.lean) | Sec. 1 CFL, Sec. 3 (`Article.tex:106-109, 324-370`) | `IsSemiDiscreteSolution`, `SatisfiesCFLCondition`, `posDef_dispMassMatrix`, `posDef_rotMassMatrix`, `posDef_consistentMassMatrix`, `posDef_coupledMassMatrix_of_posDef`, `exists_neg_rotMassBlock_entry_of_nonneg_basis` |
| [MassLumping.lean](Papers/arxiv_2509_00522/MassLumping.lean) | Sec. 3 (`Article.tex:370-422`, `lem: PD_cond`) | `rowSumLump`, `lumpedMassMatrix_eq_directSum`, `satisfiesAngleCond_iff_metricDiagGt`, `posDef_lumpedMassMatrix_of_angleCond`, `lumpedMassMatrix_angleCond_not_necessary`, `exists_not_posDef_lumpedMassMatrix_of_violated_angleCond` |
| [Stabilization.lean](Papers/arxiv_2509_00522/Stabilization.lean) | Sec. 4 (`Article.tex:432-463`, `1D_poly_ext.pdf`, `2D_poly_ext.pdf`) | `IsLargeElement`, `sparsity_pattern_containment_of_localExtension`, `dispMassBlock_stabilized_sparsity_subset`, `uniformCubicBSpline_eq_poly`, `uniformCubicExtension_neg_consistentMassEntry`, `tensorExtension_nonconforming_jump` |
| [ShellBenchmarks.lean](Papers/arxiv_2509_00522/ShellBenchmarks.lean) | Sec. 3 assembly, Sec. 5 Ex. 1–5 (`Article.tex:344-368, 465-1030`) | `rmInertiaBilinear_discrete_eq`, `exists_semiDiscreteSolution_and_cfl`, `rmShearStrain_kirchhoffRotation_eq_zero`, `fuselageParam_curvature_and_radius`, `fuselage_shell_joint_witness`, `rotatedPlate_kirchhoff_work_density_eq_deriv`, `bPillar_hasDerivAt_second` |

## Formalization Notes

All statements checked against the compiled source `Article.tex`
of Giuliano Guarino, Yannis Voet, Pablo Antolin, and Annalisa Buffa, *"Stabilization techniques for
immersogeometric analysis of plate and shell problems in explicit dynamics"* (`arXiv:2509.00522v1`).

### 1. Plane-Stress Elimination and 3D Lamé Constant (`Article.tex:1191-1194`)

- **Location:** Appendix B.3 (*Internal forces*), `Article.tex:1191-1194` (and downstream expression in Eq. (2.16) / `Article.tex:316` and `1210`).
- **Discrepancy:** Starting from the 3D isotropic elasticity tensor
  $$C^{ijkl} = \lambda g^{ij} g^{kl} + \mu (g^{ik} g^{jl} + g^{il} g^{jk})$$
  (`Article.tex:1152`), imposing the plane-stress condition $\sigma_{33} = 0$ eliminates $\epsilon_{33}$ (`Article.tex:1199-1206`) and yields the 2D shell elasticity tensor
  $$E^{\alpha\beta\gamma\delta} = \frac{2 \lambda \mu}{\lambda + 2 \mu} a^{\alpha\beta} a^{\gamma\delta} + \mu (a^{\alpha\gamma} a^{\beta\delta} + a^{\alpha\delta} a^{\beta\gamma})$$
  (`Article.tex:1210`). Immediately before this elimination, `Article.tex:1191-1194` states:
  > *"Imposing the plane stress assumption ($\sigma_{33}=0$) allows to eliminate $\epsilon_{33}$ from the equations and the Lamé constants in this context are given by $\lambda = \frac{E\nu}{1-\nu^2}$ and $\mu = \frac{E}{2(1+\nu)}$."*

  Here $\bar{\lambda} = \frac{E \nu}{1 - \nu^2}$ is already the *effective plane-stress* first Lamé parameter produced by eliminating $\sigma_{33} = 0$, whereas the unreduced 3D isotropic Lamé constant is
  $$\lambda_{3D} = \frac{E \nu}{(1 + \nu)(1 - 2\nu)}.$$
  Substituting $\lambda = \frac{E \nu}{1 - \nu^2}$ directly into $\frac{2 \lambda \mu}{\lambda + 2 \mu}$ double-counts the plane-stress reduction and evaluates to $\frac{E \nu}{1 + \nu}$ instead of $\frac{E \nu}{1 - \nu^2}$.
- **Formalized Counterexample and Sharp Repair (`Papers/arxiv_2509_00522/ShellVariational.lean`):**
  - `Papers.arxiv_2509_00522.paperLameFormula_planeStress_erratum`: proves under `E ≠ 0`, `ν ≠ 0`, `1 + ν ≠ 0`, `1 - ν^2 ≠ 0` that `shellElasticityEffectiveCoeff (paperPlaneStressLambda E nu) (Elasticity.shearModulus E nu) = E * nu / (1 + nu)` and is strictly unequal to `E * nu / (1 - nu ^ 2)`.
  - `Papers.arxiv_2509_00522.paperLameFormula_planeStress_counterexample`: verifies at the paper's benchmark values `E = 1`, `ν = 1/4` (Examples 1–4) that the double-reduced coefficient is `1 / 5 ≠ 4 / 15`.
  - `Papers.arxiv_2509_00522.shellElasticityEffectiveCoeff_lameFirstParam`: proves the sharp repair using `Elasticity.lameFirstParam E nu = E * nu / ((1 + nu) * (1 - 2 * nu))` and `Elasticity.shearModulus E nu = E / (2 * (1 + nu))`, recovering exact equality `shellElasticityEffectiveCoeff (Elasticity.lameFirstParam E nu) (Elasticity.shearModulus E nu) = E * nu / (1 - nu ^ 2)` and downstream elasticity SPD (`Papers.arxiv_2509_00522.quadContract_shellElasticityTensor_pos_of_youngPoisson`).

### 2. Other Sections

No further statement discrepancies were found in Sections 1–4, Section 5 analytical benchmark formulas, or Appendices A and B. Note that in Example 4 (`Article.tex:822`), the printed formula for `w_2(y)` contains `y_2 / a` rather than `y_2 / b`, which is formalized literally as written in `fuselageManufacturedSpatial`.
