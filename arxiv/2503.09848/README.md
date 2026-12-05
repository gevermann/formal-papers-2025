# Formalization of `arXiv:2503.09848v2`

## Formalization Notes

Source: Giacomo Albi, Elisa Calzola, *A second-order numerical scheme for optimal control of non-linear Fokker--Planck equations and applications in social dynamics*, `arXiv:2503.09848v2` (`opinion_control_arxiv_v2.tex`).

All items below correspond to compiled expressions in `arXiv:2503.09848v2` and have compiling counterexamples and adjusted formulations in [`Papers/arxiv_2503_09848/ErrataCounterexamples.lean`](Papers/arxiv_2503_09848/ErrataCounterexamples.lean).

1. **Double-counted diffusion derivative in the Chang--Cooper Péclet weights (Section 3.2, unnumbered displays following Eq. (3.10), lines 424 and 429)**:
   - **Compiled statement**: Immediately after Eq. (3.9), the drift-diffusion coefficients are defined as $\mathcal{A}[f;\mathbf{u}](\mathbf{v},t) = -\mathcal{P}_1[f](\mathbf{v},t) - u_1(\mathbf{v},t) + \partial_{v_1}\mathcal{D}_1(\mathbf{v})$ and $\mathcal{B}[f;\mathbf{u}](\mathbf{v},t) = -\mathcal{P}_2[f](\mathbf{v},t) - u_2(\mathbf{v},t) + \partial_{v_2}\mathcal{D}_2(\mathbf{v})$, and the numerical fluxes in Eq. (3.10) are written as $\mathcal{F}^{(1)}_{i+1/2,j}[f] = \mathcal{A}_{i+1/2,j}[f]\tilde{f}_{i+1/2,j} + \mathcal{D}_1(\mathbf{v}_{i+1/2,j})\frac{f_{i+1,j}-f_{i,j}}{\Delta v_1}$. The subsequent display defines $\lambda_{i+1/2,j} = \frac{\Delta v_1(\mathcal{A}_{i+1/2,j}[f] + \partial_{v_1}\mathcal{D}_1(\mathbf{v}_{i+1/2,j}))}{\mathcal{D}_1(\mathbf{v}_{i+1/2,j})}$ (and analogously for $\lambda_{i,j+1/2}$), adding $\partial_{v_1}\mathcal{D}_1$ a second time.
   - **Counterexample and formalization**: When $\partial_{v_1}\mathcal{D}_1 \ne 0$, the extra $+\partial_{v_1}\mathcal{D}_1$ term prevents $\mathcal{F}^{(1)}_{i+1/2,j}$ from vanishing on the discrete Gibbs equilibrium $f_{i+1,j}/f_{i,j} = \exp(-\Delta v_1 \mathcal{A}_{i+1/2,j}/\mathcal{D}_1)$ (contradicting Remark 3.2, line 482, where $\lambda_{i+1/2} \approx \frac{\Delta v_1(\partial_v\mathcal{D} - \mathcal{P} - u)}{\mathcal{D}} = \frac{\Delta v_1 \mathcal{A}_{i+1/2,j}}{\mathcal{D}_1}$). In `ErrataCounterexamples.lean`, `erratum_double_counted_peclet_counterexample` exhibits a variable-diffusion interface with $\Delta v_1 = 1$, $\mathcal{D}_1 = 1$, $\partial_{v_1}\mathcal{D}_1 = 1$, $\mathcal{P}_1 = u_1 = 0$, $f_0 = 1$, and $f_1 = \mathrm{e}^{-1}$ where the double-counted flux is $(2\mathrm{e}^{-1} - 1)/(\mathrm{e}^2 - 1) \ne 0$, whereas `repair_peclet_weight_annihilates_gibbs` proves exact flux vanishing for $\lambda_{i+1/2,j} = \Delta v_1 \mathcal{A}_{i+1/2,j}/\mathcal{D}_1$.

2. **Grid origin typo $a_1$ instead of $a_k$ for $k = 2$ in Eq. (3.2) (Section 3, line 301)**:
   - **Compiled statement**: Eq. (3.2) writes $v_{k,i} = a_1 + \Delta v_k(i + 1/2)$ for $k = 1, 2$ on $\Omega_1 \times \Omega_2 = [a_1, b_1] \times [a_2, b_2]$.
   - **Counterexample and formalization**: Whenever $a_1 < a_2$, the $k = 2$ nodes can lie outside $\Omega_2$. On the social-media domain $\Omega_1 \times \Omega_2 = [-1, 1] \times [1, 40]$ of Section 4.3.2 (line 750) with $\Delta v_2 = 1$, `erratum_grid_origin_counterexample` verifies that $a_1 + \Delta v_2(0 + 1/2) = -1/2 \notin [1, 40]$, whereas `repair_grid_origin_mem_rect` and `repair_grid_origin_social_media_domain` show that $v_{k,i} = a_k + \Delta v_k(i + 1/2)$ lies strictly in $(a_1, b_1) \times (a_2, b_2)$ for all $0 \le i < N_{v_1}$ and $0 \le j < N_{v_2}$.

3. **Zero-flux boundary face index $N_{v_1} + 1/2$ and omitted `= 0` in Remark 3.2 (Section 3.2, line 472)**:
   - **Compiled statement**: Remark 3.2 writes $\mathcal{F}_{-\frac{1}{2},j} = \mathcal{F}_{N_{v_1}+\frac{1}{2},j}$ and $\mathcal{F}_{i,-\frac{1}{2}} = \mathcal{F}_{i,N_{v_2}+\frac{1}{2}} = 0$ for cells $i = 0, \dots, N_{v_1}-1$ and $j = 0, \dots, N_{v_2}-1$, omitting `= 0` on the horizontal flux condition and indexing the right boundary face as $N_{v_1} + 1/2$ rather than $(N_{v_1} - 1) + 1/2 = N_{v_1} - 1/2$.
   - **Counterexample and formalization**: `erratum_zero_flux_boundary_telescoping`, `erratum_periodic_flux_not_zero_flux`, and `erratum_ghost_face_index_mismatch` verify that $\sum_{i=0}^{N_{v_1}-1}(\mathcal{F}^{(1)}_{i+1/2,j} - \mathcal{F}^{(1)}_{i-1/2,j}) = \mathcal{F}^{(1)}_{N_{v_1}-1/2,j} - \mathcal{F}^{(1)}_{-1/2,j}$, so zero outflow and discrete mass conservation require $\mathcal{F}^{(1)}_{-1/2,j} = \mathcal{F}^{(1)}_{N_{v_1}-1/2,j} = 0$ and $\mathcal{F}^{(2)}_{i,-1/2} = \mathcal{F}^{(2)}_{i,N_{v_2}-1/2} = 0$ (`repair_zero_flux_boundary_conservation`).

4. **Omitted indicator symbol $\chi(\cdot)$ in the bivariate bounded-confidence kernel (Section 4.3.3, Eq. (4.7), line 854)**:
   - **Compiled statement**: Line 854 writes $P_1(v_1, v_2, v_1^*, v_2^*) = P_2(v_1, v_2, v_1^*, v_2^*) = \sqrt{(v_1 - v_1^*)^2 + (v_2 - v_2^*)^2} \le \Delta$ (a boolean inequality rather than its $\{0,1\}$-valued indicator $\chi(\sqrt{(v_1 - v_1^*)^2 + (v_2 - v_2^*)^2} \le \Delta)$, unlike lines 708 and 754 which explicitly write $\chi(\cdot)$).
   - **Formalization**: `repair_bivariate_kernel_indicator_mem` formalizes $P_1 = P_2 = \mathbf{1}_{\{\|\mathbf{v} - \mathbf{v}^*\|_2 \le \Delta\}}$ via `Set.indicator`, proving $\{0,1\}$-valuedness and symmetry.

## Source & Attribution

- **Title**: *A second-order numerical scheme for optimal control of non-linear Fokker--Planck equations and applications in social dynamics*
- **Author(s)**: Giacomo Albi, Elisa Calzola
- **Copyright**: Copyright © 2025 Giacomo Albi, Elisa Calzola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09848 (`arXiv:2503.09848v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical definitions, variational optimality conditions, numerical discretizations, structural stability and order properties, reduced-gradient iteration, and social-dynamics model specifications in `arXiv:2503.09848v2` (`opinion_control_arxiv_v2.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical floating-point CPU timings and convergence tables reported from laptop runs in Section 4 are outside the scope of formal theorem statements; every mathematical definition, analytical steady state, error metric, and model specification in Section 4 is formalized.

## Module Map

- [`Papers/arxiv_2503_09848.lean`](Papers/arxiv_2503_09848/): top-level umbrella re-exporting all six submodules under `namespace Papers.arxiv_2503_09848`.
- [`Papers/arxiv_2503_09848/ContinuumSystem.lean`](Papers/arxiv_2503_09848/ContinuumSystem.lean) *(Section 2, Remark 2.1)*:
  - Nonlocal interaction drift $\mathcal{P}_i[f]$ (Eq. (2.4)) and controlled drift $\mathcal{G}[f;\mathbf{u}]$ (Eq. (2.3)).
  - Convexity and zero membership of the $L^2(0,T;L^\infty(\Omega))$ admissible control ball $U$.
  - Uniformly elliptic diagonal diffusion $\mathcal{D}(\mathbf{v})$ (Eq. (2.5)) and quadratic tracking-control cost functional $\mathcal{J}(f,\mathbf{u})$ (Eq. (2.6)).
  - Divergence-form Fokker--Planck flux (Eq. (3.8)), zero-flux boundary condition (Eq. (2.2)), and mass conservation (Remark 2.1).
  - Skew-symmetric Fubini adjoint duality for $\mathcal{Q}_i[f,\psi]$ (Eq. (2.9)), Gâteaux variations of the Lagrangian (Eq. (2.7)), and equivalence with the coupled forward-backward optimality system (Eqs. (2.8), (2.9), (2.10)), including $\mathbf{u}(\mathbf{v},T) = 0$.
- [`Papers/arxiv_2503_09848/SemiLagrangian.lean`](Papers/arxiv_2503_09848/SemiLagrangian.lean) *(Section 3.1, Remark 4.1)*:
  - Cell-centered 2D uniform spatial grid $G_{\Delta v_1, \Delta v_2}$ (Eq. (3.2)) and interior containment.
  - Polynomial interpolation operator $\mathbb{I}^r$ interface, monotone bound preservation, and constructive piecewise-bilinear instantiation.
  - 9-point stochastic characteristic quadrature (Eqs. (3.4)–(3.6)): positivity, partition of unity, exact Gaussian moments up to order 5, and second-order weak Itô--Taylor consistency.
  - Orthogonal boundary projection $\pi^{\vec{n}}$ and inward reflection (Eq. (3.5)) with interior containment and $\mathcal{O}(\sqrt{\Delta t})$ displacement bound.
  - Backward semi-Lagrangian step (Eq. (3.6)), terminal condition $\pmb{\psi}^{N_T} = 0$, smooth-domain-of-dependence parameter (Remark 4.1), and discrete $L^\infty$ stability.
- [`Papers/arxiv_2503_09848/ChangCooper2D.lean`](Papers/arxiv_2503_09848/ChangCooper2D.lean) *(Section 3.2, Remark 3.2)*:
  - Two-stage IMEX Runge--Kutta Butcher tableau (Eqs. (3.12)–(3.14), line 468) verified against `PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta` (`HasSharedNodes`, `IsNodeConsistent`, `IsDIRKExplicit`, implicit `IsStifflyAccurate`, and `IsIMEXOrderTwo`).
  - Two-dimensional zero-flux Chang--Cooper spatial operator (Eqs. (3.9)–(3.10)) built on `PaperLib.NumericalAnalysis.ChangCooper.Basic`, proving Metzler off-diagonal nonnegativity, zero column sums, unconditional resolvent invertibility and positivity, and separable Gibbs equilibrium capture.
  - Two-stage IMEX-RK2 full update: exact equivalence with the partitioned stage system, unconditional discrete mass conservation for all $\Delta t \ge 0$, steady-state preservation, and nonnegativity preservation under the 2D diagonal CFL step bound $\Delta t \le \frac{\Delta v_1 \Delta v_2}{\kappa(\Delta v_1 + \Delta v_2)}$.
- [`Papers/arxiv_2503_09848/ReducedGradient.lean`](Papers/arxiv_2503_09848/ReducedGradient.lean) *(Section 3, Remark 3.1, Algorithm 1, Section 4 metrics)*:
  - Barzilai--Borwein step size (Eq. (3.1), Algorithm 1): nonnegativity, scale covariance, Cauchy--Schwarz upper bound, and least-squares secant optimality.
  - Reduced-gradient iteration (Algorithm 1): initialization, 500-iteration termination bound, and first-order stationarity at fixed controls (Remark 3.1).
  - Normalized $L^2$/$L^\infty$ error metrics (Eq. (4.1)) and mass-conservation/positivity diagnostics $f_{\min}, E_{\mathrm{int}}$.
- [`Papers/arxiv_2503_09848/SocialModels.lean`](Papers/arxiv_2503_09848/SocialModels.lean) *(Section 4)*:
  - 1D nonlocal opinion Fokker--Planck model (Section 4.1, Eq. (4.2)): conservation of mean opinion $m_v(t)$ and verification that the closed-form steady state $f^\infty(v)$ solves the stationary zero-flux ODE on $(-1,1)$.
  - 1D suboptimal control test (Section 4.2, Eq. (4.3)), 1D bounded-confidence consensus model (Section 4.3.1), 2D opinion-and-contacts model (Section 4.3.2, Eqs. (4.4)–(4.6)), and 2D bivariate opinion model (Section 4.3.3, Eq. (4.7)).
- [`Papers/arxiv_2503_09848/ErrataCounterexamples.lean`](Papers/arxiv_2503_09848/ErrataCounterexamples.lean):
  - Compiling counterexamples and adjusted formulations for the four compiled typographical/formula discrepancies cataloged in `## Formalization Notes`.
