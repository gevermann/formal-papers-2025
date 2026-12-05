# Formalization of `arXiv:2508.17178v1`

## Formalization Notes

All source line numbers and `\label{...}` references refer to the staged source file `JCP.tex` (`arXiv:2508.17178v1`, initial preprint dated 2025-08-24; no `arxiv_metadata.json` file is present in the staged source directory). Every counterexample and amended theorem below is formally verified in Lean 4 under standard Lean axioms.

---

### 1. Theorem 4.3 (`\label{Th.4.3}`, L738–781): Mass Non-Conservation for Homogeneous Dirichlet Boundary Conditions

- **Source statement**: Claims discrete volume conservation $\mathcal{M}^n = \mathcal{M}^{n-1} = \mathcal{M}^0$ (composite trapezoidal mass `trapezoidalMass`) for the homogeneous-Dirichlet compact-difference scheme on $\mathring{\mathcal{U}}_h$, asserting that boundary terms vanish when taking the discrete inner product of $\mathcal{H} w$ with $1$.
- **Discrepancy and verified counterexample**: Homogeneous Dirichlet boundary conditions fix nodal values $u_0 = u_M = 0$ rather than normal fluxes, so $\delta_x^2 w$ and $\mathcal{H} w = \mathscr{A}^{-1} \delta_x^2 w$ generally carry nonzero discrete mass even on simple grids. In [`tfch_dirichlet_mass_not_conserved`](Papers/arxiv_2508_17178/SolvabilityAndMass.lean#L532), taking $[a, b] = [0, 1]$, $M = 2$ ($h = 1/2$), $N = 1$, $\alpha = 1/2$, $\kappa = 1/100$, $\varepsilon = 1/10$, and $u_{\mathrm{init}}(1/2) = 1$ (with $u_0^0 = u_2^0 = 0$) satisfies the unique-solvability threshold of Theorem 4.2, yet every solution `(u, v)` of `IsTFCHSchemeSolution` satisfies `trapezoidalMass h (u 1).1 ≠ trapezoidalMass h (u 0).1`.
- **Amended formalization**: Mass conservation is formally proved for the compact-difference TFCH scheme under **periodic** boundary conditions (`periodic_tfch_mass_conservation` via `IsPeriodicTFCHSchemeSolution` on `ZMod M`) and **homogeneous Neumann** boundary conditions (`neumann_tfch_trapezoidal_mass_conservation` via `IsNeumannTFCHSchemeSolution` and `trapezoidalMass` on `GridVec M`), in [`SolvabilityAndMass.lean`](Papers/arxiv_2508_17178/SolvabilityAndMass.lean#L649-L741).

---

### 2. Theorem 4.8 (`\label{Th.4.8}`, L998–1109) and Eq. (4.9)–(4.10) (`\label{eq.4.9}`–`\label{eq.4.10}`, L1020–1086)

#### 2(a). Boundary Step-Size Threshold Allows Zero Denominator (L1009, L1108)

- **Source statement**: Theorem 4.8 assumes the non-strict inequality $\tau_{\max} \le \bigl(\frac{2\varepsilon^2}{\kappa L^2 \Gamma(2-\alpha)}\bigr)^{1/\alpha}$, while the formula for $C_1$ in L1108 divides by $\bigl(c_0^{(n)} - \frac{\kappa L^2}{2\varepsilon^2}\bigr)^{1/2}$.
- **Discrepancy and verified counterexample**: Whenever $\tau_n = \tau_{\max} = \bigl(\frac{2\varepsilon^2}{\kappa L^2 \Gamma(2-\alpha)}\bigr)^{1/\alpha}$ (in particular on any uniform mesh at threshold equality), `c_0^{(n)} - κ * L ^ 2 / (2 * ε ^ 2) = 0`, verified in [`thm_4_8_boundary_denom_zero`](Papers/arxiv_2508_17178/ConvergenceAnalysis.lean#L104).
- **Formalization**: Strict inequality $\tau_{\max} < \bigl(\frac{2\varepsilon^2}{\kappa L^2 \Gamma(2-\alpha)}\bigr)^{1/\alpha}$ ensures `0 < kernelC mesh α n 0 - (κ * L ^ 2) / (2 * ε ^ 2)` for all $1 \le n \le N$ ([`kernelC_sub_kappa_pos`](Papers/arxiv_2508_17178/ErrorEquations.lean#L808)).

#### 2(b). Un-Summed Constant $C_1 \to 0$ and Step-Dependent Grönwall Weights (L1101–1108)

- **Source statement**: Applies Lemma 4.6 to `\label{eq.4.10}` without summing the forcing term over $1 \le j \le n$ or bounding the step-dependent weights $G^k$ uniformly over $n$, obtaining a constant $C_1$ in L1108 with only a single time-level prefactor $\bigl[\bigl(c_0^{(n)} - \frac{\kappa L^2}{2\varepsilon^2}\bigr)\bigl(\widetilde{c}_{n-1}^{(n)} + \frac{d_1^{(n)}}{\rho_n(1+\rho_n)}\bigr)\bigr]^{-1/2}$ alongside a pure $\tau_{\max}^{3-\alpha} + h^4$ rate.
- **Discrepancy and verified counterexample**: Because $c_0^{(n)} \asymp \tau_n^{-\alpha}$ on uniform meshes on $[0, 1]$ ($\tau_n = 1/N$), the paper's un-summed constant [`paperUnsummedC1Sq`](Papers/arxiv_2508_17178/ConvergenceAnalysis.lean#L120) scales as $\mathcal{O}(N^{-\alpha})$ and satisfies $C_1(N)^2 \to 0$ as $N \to \infty$. As proved in [`thm_4_8_unsummed_constant_counterexample`](Papers/arxiv_2508_17178/ConvergenceAnalysis.lean#L1254), on $[0, 1] \times [0, 1]$ with fixed $M = 2$ ($h = 1/2$), $\kappa = \varepsilon = 1$, linear Lipschitz reaction $f(y) = -\pi^2 y$ ($L = \pi^2$), and the stationary smooth PDE solution $u(x, t) = \sin(\pi x)$, for every $\alpha \in (0, 1)$ and every constant $C > 0$, all sufficiently fine uniform meshes satisfy the strict step-size threshold and admit a unique TFCH solution, yet the L1101–1108 bound with `paperUnsummedC1Sq` fails due to the nonzero fixed spatial truncation error. Furthermore, for general meshes $\tau_1^{2-\alpha}$ is not dominated by $\tau_{\max}^{3-\alpha}$ (and on the cubic mesh $\tau_1 \le \tau_{\max}^4 / T^3$ yields $\tau_1^{2-\alpha} \le \tau_{\max}^{5-3\alpha} T^{3\alpha-6} \tau_{\max}^{3-\alpha}$, whose prefactor depends on $T$), and the weights $G^k = G^{(n),k}$ in `\label{eq.4.10}` depend on $n$ with $G^{(n), n-1} / c_0^{(n)} \ge 1$.
- **Formalization**: [`repairedConvC1`](Papers/arxiv_2508_17178/ErrorEquations.lean#L836) sums the forcing prefactors over $1 \le j \le N$ and takes $\sup_{k < m \le N}$ of the normalized `convGWeight mesh α m k` weights, establishing [`tfch_convergence_from_eq_4_10`](Papers/arxiv_2508_17178/ErrorEquations.lean#L1051) with rate $\tau_1^{2-\alpha} + \tau_{\max}^{3-\alpha} + h^4$ on general meshes ($\rho_j \ge 1$) and [`tfch_cubic_mesh_convergence_from_eq_4_10`](Papers/arxiv_2508_17178/ErrorEquations.lean#L1161) on `cubicTemporalMesh` with explicit prefactor $(1 + \tau_{\max}^{5-3\alpha} T^{3\alpha-6})\tau_{\max}^{3-\alpha} + h^4$.

#### 2(c). Reaction Inner Product in Eq. (4.9) (L1047) and Coefficient Grouping in Eq. (4.10) (L1063)

- **Source proof steps**: In L1047, the bound $\kappa (\mathcal{H}(f(U^n)-f(u^n)), e^n) \le \kappa L |(\mathcal{H} e^n, e^n)|$ holds only for linear $f$ rather than general $L$-Lipschitz nonlinearities $|f(x) - f(y)| \le L |x - y|$. In L1063, the isolated difference $\widetilde{c}_0^{(n)} - \widetilde{c}_1^{(n)}$ is treated as nonnegative, whereas it can be negative (e.g., at $\alpha = 1/2, \rho_n = 1$).
- **Formalization**: [`error_inner_inequality_eq_4_9`](Papers/arxiv_2508_17178/ErrorEquations.lean#L480) applies $\mathscr{A}^{-1}$ first (`error_operator_eq_4_8`), uses symmetry of $\mathcal{H}$ (`compactLaplacianOp_symm`) and Cauchy–Schwarz to bound $\kappa (\mathcal{H}(f(U^n)-f(u^n)), e^n) = \kappa (f(U^n)-f(u^n), \mathcal{H} e^n) \le \kappa L \|e^n\| \|\mathcal{H} e^n\|$, and [`error_recursive_inequality_eq_4_10`](Papers/arxiv_2508_17178/ErrorEquations.lean#L703) absorbs $\kappa L \|e^n\| \|\mathcal{H} e^n\| - \kappa \varepsilon^2 \|\mathcal{H} e^n\|^2 \le \frac{\kappa L^2}{2\varepsilon^2} \|e^n\|^2$, groups the full $e^{n-1}$ coefficient $\widetilde{c}_0^{(n)} - \widetilde{c}_1^{(n)} + \theta c_0^{(n)} + \frac{\rho_n}{1+\rho_n} d_0^{(n)} > 0$ via `auxKernelJ_pos`, and applies `compactAvgInvOp_gridNorm_le` ($\|\mathscr{A}^{-1} r^n\| \le \frac{3}{2}\|r^n\|$) to the residual term.

---

### 3. Remark 2 (`\label{Re.2}`, L926–933): Fixed-Mesh $\alpha \to 1^-$ Limit of $\mathcal{E}^n$

- **Source statement**: Claims that as $\alpha \to 1^-$, $J_{n-k}^{(n)} \to 0$ and the modified discrete energy $\mathcal{E}^n$ degenerates to the original discrete free energy $E^n$.
- **Discrepancy and verified characterization**: While every history kernel satisfies $J_{n-k}^{(n)} \to 0$ as $\alpha \to 1^-$ ([`tendsto_auxKernelJ_one_left`](Papers/arxiv_2508_17178/EnergyDissipation.lean#L550)), the leading $n$-th diagonal term of $\mathcal{G}[\nabla_\tau u^n]$ in $\mathcal{E}^n$ converges on any fixed mesh ($n \ge 1$) to a BDF2-type quadratic term ([`tendsto_modifiedDiscreteEnergy_one_left`](Papers/arxiv_2508_17178/EnergyDissipation.lean#L583)):
  $$E^n + \frac{\rho_{n+1}^{3/2}}{2\kappa(1 + \rho_{n+1})\tau_n}\|\nabla_\tau u^n\|_{-\mathcal{H}}^2.$$
  As proved in [`bdf2_energy_correction_le_of_lipschitz`](Papers/arxiv_2508_17178/EnergyDissipation.lean#L643), this correction vanishes identically when $\nabla_\tau u^n = 0$, is strictly positive whenever $\nabla_\tau u^n \ne 0$ ($M \ge 2$, $\kappa, h > 0$), and vanishes at rate $\mathcal{O}(\tau_n)$ under temporal Lipschitz regularity $\|\nabla_\tau u^n\|_{-\mathcal{H}} \le C \tau_n$.

---

### 4. Minor Proof and Notational Clarifications

- **Proof of Lemma 2.2 (`\label{Le.2.2}`, L430–431)**: Because $\theta(\alpha)$ is defined using $\overline{\rho}$ in the denominator $1 + \overline{\rho}$ rather than $\rho^*(\alpha)$, the boundary value $q(\rho^*, \rho^*, \alpha)$ is strictly positive rather than $0$, justified by $\overline{\rho} < \rho^*(\alpha)$ from Remark 1 (`rhoBar_lt_stepRatioStar` and `stepRatioQ_pos_of_le` in [`StepRatioConstraint.lean`](Papers/arxiv_2508_17178/StepRatioConstraint.lean)).
- **Eq. (2.7) (L371) and Theorem 2.6 (`\label{Th.2.6}`, L566)**: The symbol $\partial_t^\alpha w(t_n)$ is written for the discrete L2 Caputo operator $\mathcal{D}_\tau^\alpha w^n$ (`discreteCaputoL2`), and `discrete_caputo_gradient_inequality_of_ratio_le` in [`GradientStructure.lean`](Papers/arxiv_2508_17178/GradientStructure.lean#L165) explicitly records the adjacent ratio bound $1 \le \rho_{n+1} \le \rho^*(\alpha)$ (automatic for $n < N$ under a mesh-wide assumption $1 \le \rho_k \le \rho^*(\alpha)$ for $2 \le k \le N$).
- **Consistency residual after auxiliary elimination (`\label{eq.3.2}`–`\label{eq.3.3}` vs `\label{eq.4.7}`)**: Eliminating the discrete chemical potential trace via $V_{\mathrm{disc}}^n = -\mathcal{H} U^n$ adds $\kappa \varepsilon^2 \delta_x^2 \mathscr{A}^{-1} r_v^n$ to the primal truncation residual in [`full_tfch_consistency_eq`](Papers/arxiv_2508_17178/ManufacturedAndGronwall.lean#L188), preserving $\mathcal{O}(\tau_1^{2-\alpha} + \tau_{\max}^{3-\alpha} + h^4)$ accuracy.
- **Lemma 4.6 (`\label{Le.4.6}`, L939–949)**: The dummy index typo $\sum_{j=0}^{n-1} y_k$ is formalised as $\sum_{k=0}^{n-1} y_k$, and $\widetilde{C} > 0$ is relaxed to $\widetilde{C} \ge 0$ in [`modified_discrete_gronwall`](Papers/arxiv_2508_17178/ManufacturedAndGronwall.lean#L510).

## Source & Attribution

- **Title**: *A Relaxed Step-Ratio Constraint for Time-Fractional Cahn--Hilliard Equations: Analysis and Computation*
- **Author(s)**: Shipeng Li, Hengfei Ding
- **Copyright**: Copyright © 2025 Shipeng Li, Hengfei Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17178 (`arXiv:2508.17178v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Note on staged source metadata*: The staged source directory (the source archive) contains `JCP.tex` (1,491 lines) and `SOURCE_LICENSE.txt` (`Publication Date: 2025-08-24`, `arXiv ID: 2508.17178`) without an `arxiv_metadata.json` file; all references track this initial `v1` preprint (`2025-08-24`).

---

## Scope

- **Namespace isolation**: All paper-specific types, definitions, lemmas, and theorems reside strictly inside `namespace Papers.arxiv_2508_17178` and are re-exported from [`Papers/arxiv_2508_17178.lean`](Papers/arxiv_2508_17178/).
- **Scope**: All analytical definitions, identities, lemmas, theorems, remarks, and analytical model verifications across Sections 1–5 of `JCP.tex` are formally proved. Empirical CPU-time/accuracy tables (`table.5.1`, `table.5.2`) and graphical plots (`fig:2.1`–`fig:2.2`, `Fig.5.1` / `fig:image1`–`fig:image2`, `Fig5`, `Fig9`) are numerical simulation outputs rather than formal mathematical theorems and are not formalized as empirical tables, whereas every analytical claim in Examples 5.1–5.5 (fractional derivative computation, cubic-mesh truncation rate, solvability/dissipation admissibility, Neumann mass positivity/conservation, and the degree-22 manufactured PDE solution) is formalized and proved.
- **Source discrepancies**: Verified mathematical discrepancies in Theorem 4.3, Remark 2, and Theorem 4.8—together with explicit Lean counterexamples and amended statements—are documented in `## Formalization Notes`.

---

## Canonical Shared Carriers Reused

- **Caputo & Riemann–Liouville fractional calculus** (`PaperLib.Analysis.SpecialFunctions.RiemannLiouville`): `MeasureTheory.caputoDeriv`, `MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.caputoDeriv_sub_rpow`.
- **Lagrange polynomial interpolation** (`Mathlib.LinearAlgebra.Lagrange`): `Lagrange.interpolate`.
- **1D finite-difference Laplacians & bilateral $\ell^2$ spaces**:
  - `Matrix.dirichletLaplacian1D`, `Matrix.poissonTridiag`, `Matrix.dstOneMatrix`, `Matrix.diffBidiagMatrix` (`PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian`)
  - `Matrix.neumannLaplacian1D` (`PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian`)
  - `Matrix.periodicLaplacian` (`PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian`)
  - `lp (fun _ : ℤ ↦ ℝ) 2` (`Mathlib.Analysis.Normed.Lp.lpSpace`)
- **Discrete Grönwall inequality** (`PaperLib.Analysis.Numerical.DiscreteGronwall`): `discrete_gronwall_exp_sum`.
- **Fourth-order compact Laplacian & Peano remainder (`PaperLib`)**:
  - [`PaperLib/NumericalAnalysis/FiniteDifference/CompactLaplacian.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteDifference/CompactLaplacian.lean)
  - Exports `Matrix.compactAvgMatrix`, `Matrix.compactNegLaplacian1D`, `Matrix.compactLaplacian1D`, spectral equivalence & Young interpolation inequalities, `NumericalAnalysis.compactSecondDiffWeight`, closed-interval and global $C^6$ Peano-kernel remainders (`h⁴ / 240`), and `NumericalAnalysis.compactAvgBilateralEquiv` with exact inverse norm `‖compactAvgBilateralEquiv.symm‖ = 3 / 2`.

---

## Paper Module Inventory & Source Cross-Reference

| Paper Reference (`JCP.tex`) | Lean Module | Key Declarations |
|---|---|---|
| Section 1, Eq. (1.1)–(1.3); Section 2 defs; Section 5.1 cubic mesh | [`TemporalDefs.lean`](Papers/arxiv_2508_17178/TemporalDefs.lean) | `cahnHilliardReaction`, `doubleWellPotential`, `ginzburgLandauEnergy`, `TemporalMesh`, `backDiff`, `linearLagrangePoly`, `quadLagrangePoly`, `kernelC`, `kernelD`, `kernelB`, `discreteCaputoL2`, `caputoTruncationError`, `rhoBar`, `splittingTheta`, `kernelCTilde`, `auxKernelJ`, `stepRatioAuxQ2`, `stepRatioStar`, `stepRatioQ`, `cubicTemporalMesh` |
| Lemma 2.2, Remark 1, Lemma 2.3, Section 5.1 mesh bounds | [`StepRatioConstraint.lean`](Papers/arxiv_2508_17178/StepRatioConstraint.lean) | `existsUnique_stepRatioStar`, `stepRatioQ_pos_of_lt`, `stepRatioQ_pos_of_le`, `rhoBar_lt_stepRatioStar`, `tendsto_stepRatioStar_zero_right`, `continuousOn_stepRatioStar`, `hasDerivAt_stepRatioStar`, `two_step_splitting_lower_bound`, `cubicTemporalMesh_ratio_bounds`, `cubicTemporalMesh_maxStep_bounds`, `cubicTemporalMesh_step_one_le_maxStep_pow` |
| Eq. (2.1)–(2.8) Lagrange & $\theta$-splitting identities | [`CaputoIdentities.lean`](Papers/arxiv_2508_17178/CaputoIdentities.lean) | `linearLagrangePoly_eval`, `quadLagrangePoly_eval`, `quadLagrangePoly_deriv_eval`, `discreteCaputoL2_one_eq_integral`, `discreteCaputoL2_eq_piecewise_quad_integral`, `discreteCaputoL2_one_eq_splitting`, `discreteCaputoL2_eq_splitting` |
| Theorem 2.1, Example 5.1 | [`CaputoTruncation.lean`](Papers/arxiv_2508_17178/CaputoTruncation.lean) | `abs_caputoTruncationError_one_le`, `abs_caputoTruncationError_of_two_le`, `abs_caputoTruncationError_le`, `example51Func`, `caputoDeriv_example51Func`, `abs_caputoTruncationError_example51Func_cubicMesh_le` |
| Lemma 2.4; integral representations & interior column dominance (Th. 2.5) | [`GradientIdentity.lean`](Papers/arxiv_2508_17178/GradientIdentity.lean) | `auxGradKernelA`, `gradQuadY_nonneg`, `gradQuadYR_nonneg`, `discrete_gradient_identity`, `discrete_gradient_pos_def`, `kernelC_eq_integral`, `kernelD_eq_bubble_integral`, `auxKernelJ_pos`, `kernelCTilde_pos`, `auxKernelJ_dominance_interior` |
| Theorem 2.5 (full monotonicity, column dominance, convexity) | [`KernelConvexity.lean`](Papers/arxiv_2508_17178/KernelConvexity.lean) | `auxKernelJ_mono`, `auxKernelJ_dominance`, `auxKernelJ_convex` |
| Theorem 2.6 | [`GradientStructure.lean`](Papers/arxiv_2508_17178/GradientStructure.lean) | `discreteGradFunctionalG_nonneg`, `discrete_caputo_gradient_inequality`, `discrete_caputo_gradient_inequality_of_ratio_le` |
| Section 3, Eq. (3.1)–(3.5), Section 4.1, Section 4.3 scheme & energies | [`SpatialDefs.lean`](Papers/arxiv_2508_17178/SpatialDefs.lean) | `spatialStep`, `spatialNode`, `GridVec`, `ZeroBoundaryGridVec`, `interiorVecEquiv`, `compactAvgOp`, `secondDiffOp`, `compactLaplacianOp`, `negCompactLaplacianInvOp`, `gridInner`, `gridNorm`, `diff1Norm`, `compactH1Norm`, `negHInvNorm`, `discreteFreeEnergy`, `discreteGradFunctionalGH`, `modifiedDiscreteEnergy`, `trapezoidalMass`, `IsReactionTFCHSchemeSolution`, `IsTFCHSchemeSolution` |
| Eq. (3.1)–(3.2), Lemma 4.1, Theorem 4.2, Theorem 4.3 (counterexample & repairs), Lemma 4.4 | [`SolvabilityAndMass.lean`](Papers/arxiv_2508_17178/SolvabilityAndMass.lean) | `compact_avg_second_deriv_grid_identity`, `abs_compact_avg_second_deriv_grid_error_le`, `compactH1Norm_sq_bounds`, `compactAvgOp_gridNorm_sq_bounds`, `existsUnique_tfch_step`, `tfch_scheme_unique_solvability`, `existsUnique_tfch_scheme_solution`, `tfch_dirichlet_mass_not_conserved`, `periodic_tfch_mass_conservation`, `neumann_tfch_trapezoidal_mass_conservation`, `compactLaplacianOp_symm`, `compactLaplacianOp_neg_semidef`, `negHInvInner_self_nonneg` |
| Eq. (3.3)–(3.4), Eq. (4.11), Lemma 4.6, Lemma 4.7, Example 5.5 | [`ManufacturedAndGronwall.lean`](Papers/arxiv_2508_17178/ManufacturedAndGronwall.lean) | `full_tfch_consistency_eq`, `abs_spatiotemporal_truncation_le`, `spatiotemporal_truncation_gridNorm_sq_le`, `modified_discrete_gronwall`, `bilateral_compactAvg_inv_norm`, `compactAvgInvOp_gridNorm_le`, `example52Init`, `example55ExactU`, `example55SourceG`, `example_5_5_exact_manufactured_solution` |
| Eq. (4.1)–(4.5), Theorem 4.5, Remark 2, Examples 5.2–5.4 | [`EnergyDissipation.lean`](Papers/arxiv_2508_17178/EnergyDissipation.lean) | `tfch_operator_evolution_eq_4_1`, `modified_energy_dissipation`, `tfch_unique_solvability_and_energy_dissipation`, `first_step_free_energy_decay`, `tendsto_auxKernelJ_one_left`, `tendsto_modifiedDiscreteEnergy_one_left`, `bdf2_energy_correction_le_of_lipschitz`, `example_5_2_3_4_joint_instantiation`, `example_5_4_neumann_mass_positive_conserved` |
| Eq. (4.7)–(4.10), amended Theorem 4.8 | [`ErrorEquations.lean`](Papers/arxiv_2508_17178/ErrorEquations.lean) | `convGWeight`, `convGWeight_nonneg`, `error_scheme_eq_4_7`, `error_step_one_bound`, `error_operator_eq_4_8`, `error_inner_inequality_eq_4_9`, `error_recursive_inequality_eq_4_10`, `kernelC_sub_kappa_pos`, `repairedConvC1`, `tfch_convergence_from_eq_4_10`, `tfch_cubic_mesh_convergence_from_eq_4_10` |
| Theorem 4.8 counterexamples | [`ConvergenceAnalysis.lean`](Papers/arxiv_2508_17178/ConvergenceAnalysis.lean) | `uniformTemporalMesh`, `thm_4_8_boundary_denom_zero`, `paperUnsummedC1Sq`, `thm_4_8_unsummed_constant_counterexample` |
