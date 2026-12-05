# A Novel Splitting Method for Vlasov–Ampère (`arXiv:2505.16243v1`)

## Formalization Notes

The following minor typographical discrepancies were identified while formalizing James A. Rossmanith and Christine Vaughan, *A novel splitting method for Vlasov-Ampere* (`arXiv:2505.16243v1`, submitted 2025-05-22):

### 1. Unbound Modal Basis Index in the Interface Flux Formula (`arXiv:2505.16243v1`, `numerical_method.tex:47`)

- **Source statement**: In Section 3 of `arXiv:2505.16243v1` (`numerical_method.tex`, line 47), the modal interface flux vector $\underline{\gamma}_k^{(j \pm 1/2)}$ corresponding to spatial discontinuous Galerkin basis index $k$ is written as
  $$\underline{\gamma}_k^{\left(j \pm \frac{1}{2}\right)} = \underline{S}_\pm^{(j)} \left[\frac{1}{2} \sum_{m=1}^{M_O} \omega_m \psi_\ell(\xi_m) \beta_m^{\left(j \pm \frac{1}{2}\right)}\right],$$
  using $\psi_\ell(\xi_m)$ instead of $\psi_k(\xi_m)$ (with $\ell$ unbound).
- **Formalization resolution**: In `Papers.arxiv_2505_16243.modalInterfaceFlux` (`Papers/arxiv_2505_16243/NumericalMethod.lean`), the Legendre basis function $\psi_k(\xi_m)$ is indexed by the matching spatial modal index $k$.

### 2. Upwind Interface Flux Index Shift (`arXiv:2505.16243v1`, `numerical_method.tex:51–52`)

- **Source statement**: In Section 3 of `arXiv:2505.16243v1` (`numerical_method.tex`, lines 51–52), the Rusanov/upwind interface fluxes at quadrature point $\xi_m$ are written as
  $$\beta_m^{\left(j - \frac{1}{2}\right)} = \min(E(\xi_m), 0)\,\beta_-^{(j-1)} + \max(E(\xi_m), 0)\,\beta_+^{(j)}, \qquad \beta_m^{\left(j + \frac{1}{2}\right)} = \min(E(\xi_m), 0)\,\beta_-^{(j)} + \max(E(\xi_m), 0)\,\beta_+^{(j+1)}.$$
  When $E(\xi_m) > 0$, this evaluates to $E(\xi_m)\,\beta_+^{(j)}$ at $j - 1/2$ and $E(\xi_m)\,\beta_+^{(j+1)}$ at $j + 1/2$, which is shifted by $+1$ in the $\beta_+$ index relative to the $E \ge 0$ Taylor update in `numerical_method.tex` line 14 ($\underline{S}_+^{(j)} E \beta_+^{(j)} - \underline{S}_-^{(j)} E \beta_+^{(j-1)}$).
- **Formalization resolution**: Both the consistent upwind formulas (`consistentUpwindLowerFlux`, `consistentUpwindUpperFlux`) matching line 14 and the literal formulas (`paperUpwindLowerFlux`, `paperUpwindUpperFlux`) are defined in `Papers/arxiv_2505_16243/NumericalMethod.lean`, and `Papers.arxiv_2505_16243.upwindIndexShift_discrepancy` proves that they differ whenever $E(\xi_m) = 1 > 0$ and $\beta_+^{(j+1)} \ne \beta_+^{(j)}$. Note that telescoping global-moment conservation (`sum_modalProblemAStep_eq_self`) holds under both conventions.

### 3. Sign of the Electric-Field Velocity Derivative Term in the Manufactured PDE (`arXiv:2505.16243v1`, `examples.tex:33`)

- **Source statement**: In Section 4.1 of `arXiv:2505.16243v1` (`examples.tex`, line 33), the forced Vlasov equation is written with a plus sign on the electric acceleration term:
  $$f_{,t} + v f_{,x} + E f_{,v} = \psi(t, x, v),$$
  whereas the manufactured solution triple $(f, E, \psi)$ in `examples.tex` lines 40–45 satisfies the equation with a minus sign:
  $$f_{,t} + v f_{,x} - E f_{,v} = \psi(t, x, v),$$
  consistent with the electron charge convention in `introduction.tex` line 11.
- **Formalization resolution**: `Papers.arxiv_2505_16243.manufactured_satisfies_forcedVlasov` (`Papers/arxiv_2505_16243/NumericalExamples.lean`) proves that $(f, E, \psi)$ satisfies $f_{,t} + v f_{,x} - E f_{,v} = \psi(t, x, v)$ identically for all $(t, x, v) \in \mathbb{R}^3$, while `Papers.arxiv_2505_16243.manufactured_plus_sign_counterexample` proves that $f_{,t} + v f_{,x} + E f_{,v} \ne \psi(t, x, v)$ at $(t, x, v) = (0, \pi / 4, 0)$.

## Source & Attribution

- **Title**: *A novel splitting method for Vlasov-Ampere*
- **Author(s)**: James A. Rossmanith, Christine Vaughan
- **Copyright**: Copyright © 2025 James A. Rossmanith, Christine Vaughan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.16243 (`arXiv:2505.16243v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 (`v4.36.0`) formalization covers the mathematical definitions, derivations, propositions, discretization formulas, and analytical benchmark test setups in `arXiv:2505.16243v1` (submitted 2025-05-22). All declarations live in `namespace Papers.arxiv_2505_16243` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms or megatheorems.

- **Section 1 — 1D1V Vlasov–Ampère System & Classical Splitting (`Papers.arxiv_2505_16243.VlasovAmpere`)**:
  - Electron mass density $\rho(t, x) = \int_{-\infty}^{\infty} f(t, x, v)\,dv$, electron momentum density $\mathbb{M}_1(t, x) = \int_{-\infty}^{\infty} v f(t, x, v)\,dv$, and stationary background ion averages $\rho_0, J_0$.
  - Pointwise 1D1V Vlasov–Ampère PDE predicates, Gauss's law $E_{,x} = \rho_0 - \rho$, and classical Cheng–Knorr operator splitting.
  - Truncated-velocity continuity balance (`intervalIntegral_vlasov_zero_moment`), vanishing time derivative of the Gauss's law residual (`hasDerivAt_gaussResidual_zero`), time-propagation of Gauss's law (`gaussLaw_propagates`), and global charge conservation (`totalElectronCharge_const`).

- **Section 2 — Velocity-Band Discretization, 5-Moment Closure & Operator Splitting (`VelocityBands`, `MomentClosure`, `OperatorSplitting`)**:
  - Uniform velocity mesh $\Delta v = (V_{\max} - V_{\min}) / N_v$, band centers $v_j$, interfaces $v_{j \pm 1/2}$, local fluid moments $\mathbb{M}_\ell^{(j)}$, global moment sum decomposition (`globalMoment_eq_intervalIntegral`), and integration-by-parts derivation of the local moment balance equation (`localMoment_vlasov_balance`).
  - Five-moment spectral-element closure coefficients $A_{51}, \dots, A_{55}$, companion flux matrix $\underline{\underline{A}}^{(j)} \in \mathbb{R}^{5 \times 5}$, source vector $\underline{S}^{(j)}$, interface trace vectors $\underline{S}_\pm^{(j)}$, equivalence to the degree-5 shifted Legendre polynomial $P_5^{\mathrm{shifted}}$ (`monomial_five_sub_closure_eq_shiftedLegendre`), zero truncation error for polynomials of degree $\le 4$ (`momentClosure_exact_of_natDegree_le_four`), and constructive diagonalizability over $\mathbb{R}$ via the invertible Vandermonde matrix with five distinct real eigenvalues in $(v_{j-1/2}, v_{j+1/2})$ (`bandFluxMatrix_diagonalizable`).
  - Decomposition into inter-band coupling (**Problem A**) and intra-band hyperbolic/acceleration evolution (**Problem B**), telescoping cancellation across velocity bands under $f(V_{\min}) = f(V_{\max}) = 0$ (`sum_problemARHS_eq_zero_of_boundary_zero`), Strang operator splitting (`novelStrangStep`, built on `strangSplitStep`), exact invariance of all five global moments $\mathbb{M}_0, \dots, \mathbb{M}_4$ (`novelStrangStep_globalMoments_eq`, `novelStrangStep_iterate_preserves_globalMoments`), and a constructive two-band witness of nonzero local band commutator splitting error (`exists_band_commutator_splitting_error`).

- **Section 3 — Fourth-Order Taylor & Gauss–Legendre Modal DG Discretizations (`NumericalMethod`)**:
  - Dimensionless parameter $\kappa = 5 E \Delta t / \Delta v$, fourth-order Taylor interface flux $\beta_+^{(j)}$ and its binomial-difference identity (`taylorFluxPlus_eq_binomial_sum`), discrete telescoping global-moment conservation of the fourth-order Taylor update (`sum_problemATaylorStep_eq_self`), and Gauss–Legendre quadrature modal LxW-DG interface updates (`modalProblemAStep`, `sum_modalProblemAStep_eq_self`).

- **Section 4 — Analytical Benchmark Initial & Manufactured Solutions (`NumericalExamples`)**:
  - Forced Vlasov–Poisson manufactured solution (`manufacturedPDF`, `manufacturedEField`, `manufacturedForcing`): strict positivity, $2\pi$-periodicity in $x$, exact Gaussian mass density integral, Gauss's law (`manufactured_satisfies_gaussLaw`), and forced Vlasov identity (`manufactured_satisfies_forcedVlasov`).
  - Weak and strong Landau damping initial conditions (`landauInitialPDF`, `landauInitialEField`): positivity for $|\alpha| < 1$, $\rho(0, x) = 1 + \alpha \cos(kx)$, $\rho_0 = 1$ on $[-2\pi, 2\pi]$ at $k = 1/2$, $\mathbb{M}_1(0, x) = 0$, $J_0 = 0$, and Gauss's law (`landau_gaussLaw`).
  - Plasma sheath Maxwellian initial condition (`plasmaSheathInitialPDF`): positivity and exact zeroth, first, and second velocity moments ($\rho_0$, $0$, $\rho_0 \theta_0$).

Floating-point numerical experiment outputs (convergence Table 1 and simulation plots in Figures 1–3) are empirical computations and are not formalized.

## Module Structure

- `Papers/arxiv_2505_16243.lean`: root module re-exporting all formalization submodules.
- `Papers/arxiv_2505_16243/VlasovAmpere.lean`: 1D1V Vlasov–Ampère PDEs, Gauss's law, Cheng–Knorr splitting, and continuity/Gauss propagation.
- `Papers/arxiv_2505_16243/VelocityBands.lean`: velocity-band mesh geometry, local/global moments, and integration-by-parts balance equations.
- `Papers/arxiv_2505_16243/MomentClosure.lean`: 5-moment spectral-element closure, shifted Legendre exactness, and real diagonalizability of $\underline{\underline{A}}^{(j)}$.
- `Papers/arxiv_2505_16243/OperatorSplitting.lean`: Problem A / Problem B operator splitting, Strang splitting, global moment preservation, and local commutator error.
- `Papers/arxiv_2505_16243/NumericalMethod.lean`: 4th-order Taylor update and Gauss–Legendre modal LxW-DG interface discretization for Problem A.
- `Papers/arxiv_2505_16243/NumericalExamples.lean`: analytical verification of the manufactured, Landau damping, and plasma sheath test problems.
- `## Formalization Notes`: statement discrepancies and formalization notes for `arXiv:2505.16243v1`.
