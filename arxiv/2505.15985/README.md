# Fast-Wave Slow-Wave Spectral Deferred Correction Methods Applied to the Compressible Euler Equations

## Formalization Notes

The notes below record three minor statement discrepancies observed while formalizing the compiled LaTeX source `main_arxiv.tex` (`arXiv:2505.15985v1`) of Alex Brown, Joscha Fregin, Thomas Bendall, Thomas Melvin, Daniel Ruprecht, and Jemma Shipton, *Fast-wave slow-wave spectral deferred correction methods applied to the compressible Euler equations*. Each item below is accompanied by a machine-checked Lean counterexample on genuine atmospheric parameters and channel coordinates, together with the repaired analytical statement formalized in `Papers/arxiv_2505_15985/BenchmarkTests.lean`.

---

### 1. Vertical Factor in the Baroclinic Background Temperature Profile (`Section 3.4`)

- **Compiled source location (`arXiv:2505.15985v1`)**: `main_arxiv.tex`, Section 3.4, Equation `\label{eqn:baroclinic}` (line 519).
- **Note**:
  For the mid-latitude zonal jet $u(x, y, \eta) = -u_0 \sin^2(\pi y / L_y) \ln \eta \, \exp(-(\ln \eta / b)^2)$ and geopotential $\Phi(x, y, \eta)$ printed on lines 518 and 520, differentiating $\Phi$ with respect to $\eta$ gives
  \[
    \frac{\partial}{\partial \eta}\Bigl(\ln \eta \, e^{-(\ln \eta / b)^2}\Bigr)
    = -\frac{1}{\eta}\left(\frac{2}{b^2}(\ln \eta)^2 - 1\right) e^{-(\ln \eta / b)^2}.
  \]
  Line 519 prints the vertical polynomial factor as $\frac{2}{b^2}(\ln \eta)^2$, omitting the $-1$ term present in Ullrich, Reed, and Jablonowski (2015, Eq. 11). Without the $-1$ term, the printed temperature field `urjTempPaper` satisfies neither pressure-coordinate hydrostatic balance $\partial_\eta \Phi = -R_d T / \eta$ nor thermal wind balance $f_0 \partial_\eta u = (R_d / \eta) \partial_y T$ whenever $f_0 \ne 0$.
- **Lean counterexample**: `Papers.arxiv_2505_15985.urjTempPaper_violates_hydrostatic_and_thermal_wind` (`Papers/arxiv_2505_15985/BenchmarkTests.lean`), evaluated on the baroclinic channel parameters ($T_0 = 288\text{ K}$, $g = 9.80616\text{ m s}^{-2}$, $R_d = 287\text{ J kg}^{-1}\text{ K}^{-1}$, $\Gamma = 0.005\text{ K m}^{-1}$, $u_0 = 35\text{ m s}^{-1}$, $L_y = 6 \times 10^6\text{ m}$, $b = 2$) at $y = 1.5 \times 10^6\text{ m} \in (0, L_y)$ and $\eta = \exp(-2 / \sqrt{2}) \in (0, 1)$ for every $f_0 \ne 0$.
- **Formalized statement**: Restoring the vertical factor $\frac{2}{b^2}(\ln \eta)^2 - 1$ (`urjTempRepaired`) satisfies both pressure-coordinate hydrostatic balance and thermal wind balance identically across all $\eta > 0$ and all channel parameters (`Papers.arxiv_2505_15985.urjTempRepaired_hydrostatic_and_thermal_wind` in `Papers/arxiv_2505_15985/BenchmarkTests.lean`).

---

### 2. Geopotential-Height Newton Iteration (`Section 3.4`)

- **Compiled source location (`arXiv:2505.15985v1`)**: `main_arxiv.tex`, Section 3.4, line 525.
- **Note**:
  To invert the vertical relation $\Phi(x, y, \eta) = g z$ for the pressure coordinate $\eta$, line 525 prints the Newton update
  \[
    \eta^{k+1} = \eta^k - \frac{\Phi^k - g}{T_v^k - R_d / \eta^k}.
  \]
  Here the target geopotential $g z$ in the residual $\Phi^k - g z$ is printed as $g$ (missing the geometric height factor $z$), and the derivative $\partial_\eta \Phi = -R_d T / \eta$ is printed as $T_v^k - R_d / \eta^k$. At the lower boundary $z = 0$, $\eta = 1$, where $\Phi(x, y, 1) = 0 = g \cdot 0$ is already an exact solution, `urjNewtonStepPaper` steps away from $\eta = 1$ ($1 - (-9.80616) / (288 - 287) \ne 1$).
- **Lean counterexample**: `Papers.arxiv_2505_15985.urjNewtonStepPaper_not_fixed_at_surface` (`Papers/arxiv_2505_15985/BenchmarkTests.lean`), verified at the channel midline $y = L_y / 2 = 3 \times 10^6\text{ m}$, surface altitude $z = 0$, and surface pressure coordinate $\eta = 1$.
- **Formalized statement**: Using $\partial_\eta \Phi = -R_d T / \eta$ in Newton's method for $\Phi(x, y, \eta) - g z = 0$ yields $\eta^{k+1} = \eta^k + (\Phi^k - g z) \eta^k / (R_d T^k)$ (`urjNewtonStepRepaired`), whose fixed-point locus for $\eta > 0$, $R_d > 0$, $T > 0$ is precisely $\Phi = g z$ (`Papers.arxiv_2505_15985.urjNewtonStepRepaired_fixed_iff`), with uniqueness of the root $\eta \in (0, 1]$ guaranteed by strict monotonicity (`Papers.arxiv_2505_15985.strictAntiOn_urjGeopotential`, `Papers.arxiv_2505_15985.urjGeopotential_inversion_unique` in `Papers/arxiv_2505_15985/BenchmarkTests.lean`).

---

### 3. Sign in the Baroclinic Velocity Perturbation Radius (`Section 3.4`)

- **Compiled source location (`arXiv:2505.15985v1`)**: `main_arxiv.tex`, Section 3.4, line 534.
- **Note**:
  Line 534 prints the horizontal perturbation distance from $(x_c, y_c) = (2000\text{ km}, 2500\text{ km})$ as $r(x, y) = \sqrt{(x - x_c)^2 - (y - y_x)^2}$ (with a minus sign between the squared coordinate offsets rather than a plus sign, and $y_x$ for $y_c$). Whenever $|y - y_c| > |x - x_c|$ inside the channel $(0, 40000\text{ km}) \times (0, 6000\text{ km})$, the radicand $(x - x_c)^2 - (y - y_c)^2$ is strictly negative, and along the diagonal $y - y_c = \pm (x - x_c)$ it vanishes identically so the Gaussian perturbation $u'(x, y) = \exp(-(r / L_p)^2)$ would fail to decay away from $(x_c, y_c)$.
- **Lean counterexample**: `Papers.arxiv_2505_15985.urjPerturbRadicandPaper_neg_in_channel` (`Papers/arxiv_2505_15985/BenchmarkTests.lean`), demonstrating that at the interior channel point $(x, y) = (2000\text{ km}, 4000\text{ km})$ the printed radicand `urjPerturbRadicandPaper` equals $-(1500\text{ km})^2 < 0$ (admitting no real square root) and vanishes identically along $(x_c + \delta, y_c + \delta)$ for all $\delta \in \mathbb{R}$.
- **Formalized statement**: Using the Euclidean horizontal distance $r(x, y) = \sqrt{(x - x_c)^2 + (y - y_c)^2}$ (`urjPerturbRadiusRepaired`) ensures $u'(x, y) = \exp(-(r(x, y) / L_p)^2) \in (0, 1]$ everywhere with unique global maximum $1$ at $(x_c, y_c)$ (`Papers.arxiv_2505_15985.urjWindPerturbRepaired_mem_Ioc`, `Papers.arxiv_2505_15985.urjWindPerturbRepaired_eq_one_iff` in `Papers/arxiv_2505_15985/BenchmarkTests.lean`).

## Source & Attribution

- **Title**: *Fast-wave slow-wave spectral deferred correction methods applied to the compressible Euler equations*
- **Author(s)**: Alex Brown, Joscha Fregin, Thomas Bendall, Thomas Melvin, Daniel Ruprecht, Jemma Shipton
- **Copyright**: © Crown Copyright, Met Office; copyright © 2025 Alex Brown, Joscha Fregin, Thomas Bendall, Thomas Melvin, Daniel Ruprecht, Jemma Shipton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.15985 (`arXiv:2505.15985v1`, `main_arxiv.tex`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors, the Met Office, or copyright holders is implied.
- **Top-level Lean module**: `Papers.arxiv_2505_15985` (`Papers/arxiv_2505_15985.lean`)

## Mathematical Scope

This directory formalizes in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the analytical governing equations, compatible finite element spatial discretisation, zero-to-node fast-wave/slow-wave spectral deferred correction (FWSW-SDC) time discretisation, and analytical atmospheric benchmark configurations of `arXiv:2505.15985v1` (`Sections 2.1–2.4` and `Sections 3.1–3.4`). All paper-specific definitions and theorems live inside `namespace Papers.arxiv_2505_15985`, while the general collocation and FWSW-SDC theory is developed in `PaperLib.NumericalAnalysis.TimeIntegration.SplitSDC`.

Empirical PDE simulation experiments (PETSc Newton/GMRES/ASM linear algebra solves and Firedrake/Gusto mesh simulations reported in Figures 1–4) are outside the scope of this analytical formalization.

## Main Results

1. **Continuous Moist Compressible Euler Equations & Fast-Slow Splitting (`GoverningEquations.lean`, Section 2.1)**:
   - Formalizes three-dimensional `(2 + 1)` horizontal-vertical vector calculus, moist thermodynamic constants (`MoistGasConstants`, `earthGasConstants`), virtual dry potential temperature $\theta_{vd} = \theta(1 + R_v m_v / R_d)$, the divergence coupling factor $\mu$, and condensation/evaporation source terms satisfying $S_{m_v} + S_{m_c} = 0$ (`sourceMv_add_sourceMc`).
   - Proves exact equivalence between pressure-based and state-based Exner pressure $\Pi = (p / p_R)^\kappa = (\rho R_d \theta_{vd} / p_R)^{\kappa / (1 - \kappa)}$ (`exnerOfPressure_eq_exnerOfState`, `exnerOfState_eq_iff`).
   - Proves the fast-wave/slow-wave PDE splitting equivalence (`isMoistEulerSolution_iff_fast_slow`), material and flux conservation of total moisture $\rho(m_v + m_c)$ (`totalMoisture_material_conservation`, `totalMoisture_flux_conservation`), and smooth hydrostatic equilibrium on the $10\text{ km}$ tropospheric slab (`isDryEulerSolution_hydrostatic_earth`, `isMoistEulerSolution_hydrostatic_earth`).

2. **Compatible Finite Element Spatial Discretisation & SUPG Stabilization (`SpatialDiscretization.lean`, Section 2.2)**:
   - Constructs the anisotropic tensor-product polynomial spaces $(\mathbb{V}_u, \mathbb{V}_\rho, \mathbb{V}_\theta)$ on 2D quadrilateral and 3D hexahedral reference elements, proving exact finite-dimensional ranks, discrete de Rham divergence surjectivity (`map_polyDiv_velSpace2D`, `map_polyDiv_velSpace3D`, `compatible_cochain_div_surjective_and_split`), Charney–Phillips vertical velocity/temperature co-location (`velSpace3D_vert_mem_thetaSpace3D`, `vertLift3D_mem_velSpace3D`), and contravariant Piola normal flux invariance (`scalar_weighted_contravariantPiola_normal_flux`).
   - Formalizes interior/boundary facet jump, average, outer-product jump, and upwind trace operators (`upwind_scalar_jump_dissipation`, `tensorNormalJump_upwind_dissipation`), vertical SUPG test-function modification $\gamma^* = \gamma + \tau \hat{\mathbf{k}} \cdot \mathbf{u}\,\partial_z \gamma$ with $\tau = 1/\sqrt{15}$ (`supgTest_supgTau_stabilization_pos`), weak variational residuals (`weakMomResidual`–`weakMcResidual`), discrete dry-mass conservation (`weakRhoResidual_const_one`), and 3D hydrostatic equilibrium residual vanishing (`hydrostatic_earth_weakResiduals_twoLayerHexMesh3D`).

3. **Zero-to-Node FWSW-SDC Time Discretisation & Preconditioners (`PaperLib/NumericalAnalysis/TimeIntegration/SplitSDC.lean` & `TimeDiscretization.lean`, Sections 2.3–2.4)**:
   - Proves stage order $C(M+1)$, quadrature order $B(2M+2)$ / $B(2M+1)$ / $B(2M)$, stiff accuracy of right Gauss–Radau and Gauss–Lobatto collocation tableaus (`radauRightCollocation_isStifflyAccurate`, `lobattoCollocation_isStifflyAccurate`), and endpoint separation `gaussLegendreUnitNodes_last_lt_one` for Gauss–Legendre nodes.
   - Proves algebraic cancellation from preconditioned Richardson iteration to zero-to-node Gauss–Seidel sweeps (`preconditionedRichardson_iff`, `preconditionedSweep_nodal_iff`), fixed-point consistency and unique forward-substitution solvability of `(Q_Δ^imp, Q_Δ^exp)` FWSW-SDC sweeps (`isFWSWNodalSweep_self_iff_isCollocationSol`, `existsUnique_isFWSWNodalSweep`), and necessity of strict lower triangularity for the slow preconditioner (`not_isFWSWNodalSweep_self_of_isCollocationSol`).
   - Proves nilpotent sweep error propagation for explicit Euler (`pow_qDeltaEE_eq_zero`), Weiser's transpose-$LU$ preconditioner (`IsWeiserLU.pow_one_sub_inv_mul_eq_zero`), `MIN-SR-NS` for $N = 1, 2$ (`sq_collocation_matrix_sub_qDeltaMinSRNS_fin_two`), and `MIN-SR-FLEX` across all stage counts (`prod_one_sub_qDeltaMinSRFlex_inv_mul_collocation`), and connects Algorithm 1 (`sdcStep`) and `SDC(M, K)` temporal orders (`4, 6, 8` for Gauss–Legendre; `3, 5, 7` for Gauss–Radau) to `PrognosticFields`.

4. **Atmospheric Benchmark Test Cases & Source Repairs (`BenchmarkTests.lean`, Section 3)**:
   - Formalizes the Williamson spherical cosine-bell solid-body advection test (`solidBodyAdvection_pde`, `solidBodyAdvection_twelve_day_periodic`), the Skamarock–Klemp non-hydrostatic gravity-wave background and Table 2 refinement/CFL invariants (`gwBgTheta_brunt_vaisala`, `isDryEulerSolution_skamarock_klemp`, `gw_table_dyadic_refinement`, `gw_p1_cfl_const`), the Bryan–Fritsch moist rising thermal bubble (`exnerOfState_bubbleAdjustedRho`, `bubble_upward_buoyancy_accel_pos`), and the Ullrich–Reed–Jablonowski baroclinic channel wave (`urjGeopotential_geostrophic_balance`, `urjTempRepaired_hydrostatic_and_thermal_wind`, `urjGeopotential_inversion_unique`) together with counterexamples and repairs for three formula discrepancies in Section 3.4 (see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section | Informal Content | Lean Module(s) |
|:--- |:--- |:--- |
| Section 2.1 | Moist compressible Euler equations, thermodynamics, fast-slow splitting, hydrostatic balance | `Papers/arxiv_2505_15985/GoverningEquations.lean` |
| Section 2.2 | Compatible tensor-product FEM spaces, de Rham complex, facet traces, SUPG, weak residuals | `Papers/arxiv_2505_15985/SpatialDiscretization.lean` |
| Sections 2.3–2.4 | Zero-to-node FWSW-SDC theory, preconditioners (`IE`, `EE`, `LU`, `MIN-SR-NS`, `MIN-SR-FLEX`), Algorithm 1, solver parameters | `PaperLib/NumericalAnalysis/TimeIntegration/SplitSDC.lean`, `Papers/arxiv_2505_15985/TimeDiscretization.lean` |
| Section 3.1 | Williamson spherical cosine-bell solid-body advection | `Papers/arxiv_2505_15985/BenchmarkTests.lean` |
| Section 3.2 | Skamarock–Klemp non-hydrostatic gravity waves and convergence-table invariants | `Papers/arxiv_2505_15985/BenchmarkTests.lean`, `Papers/arxiv_2505_15985/TimeDiscretization.lean` |
| Section 3.3 | Bryan–Fritsch moist rising thermal bubble and buoyancy acceleration | `Papers/arxiv_2505_15985/BenchmarkTests.lean` |
| Section 3.4 | Ullrich–Reed–Jablonowski baroclinic wave, balance laws, and Section 3.4 formalization notes repairs | `Papers/arxiv_2505_15985/BenchmarkTests.lean`, `## Formalization Notes` |
