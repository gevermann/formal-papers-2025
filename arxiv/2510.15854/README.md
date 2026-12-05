# Asymptotic-Preserving Conservative Semi-Lagrangian DG Schemes for the Vlasov-Poisson System

## Formalization Notes

All items below refer to the compiled LaTeX source of `arXiv:2510.15854v1` (*Asymptotic-preserving conservative semi-Lagrangian discontinuous Galerkin schemes for the Vlasov-Poisson system in the quasi-neutral limit*, Xiaofeng Cai, Linghui Kong, Dmitri Kuzmin, and Li Shan, 2025). Every discrepancy is accompanied by a compiling Lean verification on genuine mathematical carriers in `Papers/arxiv_2510_15854/WeakAPAndErrata.lean` and the corresponding amended statement in the main modules.

### 1. Sign in the Integrated Continuity Equation (`section2.tex`, lines 103 and 173)

- **Source location**: `arXiv:2510.15854v1`, `section2.tex`, proofs of Lemma 2.1 (line 103) and Lemma 2.2 (line 173).
- **Note**: From the continuity equation $\partial_t \rho + \partial_x(\rho u) = 0$ and time-invariance of $\partial_x(\rho u)$ (respectively $\partial_x(\rho u) + \lambda^2 \partial_t \partial_{xx}\phi$), integrating in $t$ yields
  $$\rho(x, t) = \rho(x, 0) - t\,\partial_x(\rho u)(x, 0)$$
  and
  $$\rho(x, t) - 1 = \lambda^2 \partial_{xx}\phi(x, t) + \bigl(\rho(x, 0) - 1 - \lambda^2 \partial_{xx}\phi(x, 0)\bigr) - t\bigl(\partial_x(\rho u)(x, 0) + \lambda^2 \partial_t \partial_{xx}\phi(x, 0)\bigr),$$
  with a minus sign before the linear-in-$t$ term. The printed intermediate equations at lines 103 and 173 carry a plus sign (`+ t ...`). Because the equivalence only depends on vanishing of the coefficient of $t$, the statements of Lemmas 2.1 and 2.2 themselves remain valid.
- **Lean witness**: `Papers.arxiv_2510_15854.errata_lemma2_sign_counterexample` constructs the smooth free-streaming shear profile `errataLinearShearProfile` with $\phi = 0$ solving both $\mathrm{RP}^0$ and $\mathrm{RP}^\lambda$ on $[-1, 1] \times [0, 1]$ with vanishing velocity boundary values, proving $\rho(0, 1) = \rho(0, 0) - \partial_x(\rho u)(0, 0)$ and $\rho(0, 1) \ne \rho(0, 0) + \partial_x(\rho u)(0, 0)$.
- **Amended formalization**: `Papers.arxiv_2510_15854.isQuasiNeutralVP1D_iff_wellPrepared_of_isReformulated` and `Papers.arxiv_2510_15854.isVP1D_iff_wellPrepared_of_isReformulatedVP1D` in `Papers/arxiv_2510_15854/ReformulatedVP.lean` prove both equivalences with the exact `-t` integration step.

### 2. Fourth-Derivative Coefficient in the Hermite Stencil (`section3.tex`, line 97)

- **Source location**: `arXiv:2510.15854v1`, `section3.tex`, proof of Theorem 3.1, Eq. (3.8) (line 97).
- **Note**: Eliminating $\partial_{ttt}\rho^{n+1/2}$ from the two Taylor expansions at $t^n = t^{n+1/2} - \Delta t / 2$ yields
  $$\partial_{tt}\rho^{n+1/2} = \frac{-24\rho^{n+1/2} + 24\rho^n + 8\Delta t\,\partial_t\rho^{n+1/2} + 4\Delta t\,\partial_t\rho^n}{\Delta t^2} + \frac{\Delta t^2}{48}\partial_{tttt}\rho^{n+1/2} + \mathcal{O}(\Delta t^3),$$
  since $24 / 384 - 4 / 48 = 1/16 - 1/12 = -1/48$. Line 97 prints $\frac{\Delta t^2}{192}\partial_{tttt}\rho^{n+1/2}$, which is smaller by a factor of $4$. The second-order $\mathcal{O}(\Delta t^2)$ accuracy statement of Theorem 3.1 remains valid.
- **Lean witness**: `Papers.arxiv_2510_15854.errata_hermite_fourth_coeff_counterexample` evaluates the exact defect on $g(t) = t^4$ at $t = 0$ for every $\Delta t > 0$, proving equality with $(\Delta t^2 / 48) g^{(4)}(0)$ and inequality with $(\Delta t^2 / 192) g^{(4)}(0)$.
- **Amended formalization**: `Papers.arxiv_2510_15854.hermiteSecondDerivStencil_sub_fourth_le`, `hermiteSecondDerivStencil_error_le`, `secondOrderDiscreteRPE_electricField_error_le`, and `secondOrderDiscreteRPE_potential_error_le` in `Papers/arxiv_2510_15854/SplittingAndRPE.lean`.

### 3. Finite-Time Factor in the Consistency Proof Constants (`section4.tex`, lines 118–120 and 136–139)

- **Source location**: `arXiv:2510.15854v1`, `section4.tex`, proof of Theorem 4.1 (lines 118–120 and 136–139).
- **Note**: After $N$ time steps with $T = N \Delta t$, summing the per-step remainder bounds gives
  $$(c_0 + \dots + c_{N-1}) \Delta t^2 \le N c_{\max} \Delta t^2 = T c_{\max} \Delta t,$$
  and summing the momentum-gradient bounds into the density estimate gives a factor $\frac{N(N-1)}{2}\Delta t^3 \le \frac{T^2}{2}\Delta t$ (or $\frac{N(N+1)}{2}\Delta t^3 = \frac{T(T+\Delta t)}{2}\Delta t$). In the proof, lines 118–120 and 136–139 define $C_2 = \max\{c_0, \dots, c_{N-1}\}$ and $C_1 = \max\{\bar{c}_0, \dots, \bar{c}_{N-1}\}$ without the finite-time factors $T$ and $T^2/2$, which fails whenever $T > 1$. The theorem statement itself (asserting $\Delta t$-independent constants $C_1, C_2$ at fixed finite time $T$) remains valid once $T$ is absorbed into $C_1, C_2$.
- **Lean witness**: `Papers.arxiv_2510_15854.errata_consistency_constant_time_factor` exhibits $N = 4$, $\Delta t = 1/2$, $T = 2$, $c = 1$, where $N c \Delta t^2 = 1 > 1/2 = c \Delta t$.
- **Amended formalization**: `Papers.arxiv_2510_15854.lieSemiDiscrete_consistency_error` in `Papers/arxiv_2510_15854/APConsistency.lean` proves the sharp finite-time bounds with explicit $\Delta t$-independent constants $C_1 = T \bar{c}_{\max}$ and $C_2 = (T + T^2 / 2) c_{\max}$.

### 4. Velocity-Boundary Term in the First Moment of $\mathcal{S}_{\mathbf{E}}^h$ (`section4.tex`, lines 235–240)

- **Source location**: `arXiv:2510.15854v1`, `section4.tex`, proof of Theorem 4.3, Eq. (4.6) (lines 235–240).
- **Note**: Summing $\int_{I_{v_i}^*} f_h^*(x, v)\,v\,\mathrm{d}v$ over $i = 1, \dots, N_v$ gives $\int_{v_{\min} - a}^{v_{\max} - a} f_h^*(x, v)\,v\,\mathrm{d}v$ with $a = \Delta t\,\partial_x\phi^{n+1}$. Because the linear factor $v$ is not $(v_{\max} - v_{\min})$-periodic, periodicity of $f_h^*$ alone produces an additional velocity-boundary flux term:
  $$\int_{\Omega_v} f_h^{n+1} v\,\mathrm{d}v = \int_{\Omega_v} f_h^* v\,\mathrm{d}v + \Delta t\,\partial_x\phi^{n+1}\int_{\Omega_v} f_h^*\,\mathrm{d}v - (v_{\max} - v_{\min})\int_{v_{\max} - a}^{v_{\max}} f_h^*\,\mathrm{d}v.$$
  The identity in Eq. (4.6) requires $f_h^*$ to vanish on the shifted velocity-boundary strip (matching compact velocity support inside the truncated domain $\Omega_v$), and does not hold under $v$-periodicity alone.
- **Lean witness**: `Papers.arxiv_2510_15854.errata_csldgStepV_first_moment_periodicity_counterexample` constructs the constant $v$-periodic tensor-product DG state $f_h^* = f_h^{n+1} \equiv 1$ on $[0, 1] \times [-1, 1]$ satisfying `IsCSLDGStepV` with $\Delta t = 1$, $\partial_x\phi^{n+1} \equiv 1$, for which the left-hand side of Eq. (4.6) is $0$ while the right-hand side is $2$.
- **Amended formalization**: `Papers.arxiv_2510_15854.csldgStepV_momentum_identity_with_boundary` proves the exact identity including the boundary flux term, and `csldgStepV_momentum_eq_of_boundary_vanish` / `csldgStepV_momentum_quotient_eq_zero` in `Papers/arxiv_2510_15854/StabilityAnalysis.lean` recover Eq. (4.6) when $f_h^*$ vanishes on the boundary strip.

### 5. Polytropic Pressure Exponent $\gamma$ in the Linearized $H_{\mathbf{E}}$ System (`section4.tex`, lines 255–265 and 313)

- **Source location**: `arXiv:2510.15854v1`, `section4.tex`, proof of Theorem 4.3, lines 255–265 and matrix $A$ on line 313.
- **Note**: For the polytropic closure $S = \rho u^2 + p(\rho)$ with $p(\rho) = \rho^\gamma$ ($\gamma > 1$), linearizing about the steady state $\rho = 1, u = 0$ yields $\frac{\mathrm{d}}{\mathrm{d}\rho}(\rho u^2 + \rho^\gamma)\big|_{\rho=1, u=0} = \gamma$, so the right-hand side of the linearized reformulated Poisson equation is $\gamma\,\partial_{xx}\rho^*$ and entry $(4, 1)$ of the matrix $A$ is $\gamma \Delta t$. Lines 262 and 313 omit the factor $\gamma$ (matching the isothermal case $\gamma = 1$). Notably, the characteristic polynomial and all four eigenvalues of $B^{-1} A$ are algebraically independent of $\gamma$, so the eigenvalue-modulus conclusion is unaffected.
- **Lean witness**: `Papers.arxiv_2510_15854.errata_polytropic_linearization_gamma_ne_one` verifies that the derivative of $r \mapsto r \cdot 0^2 + r^\gamma$ at $r = 1$ equals $\gamma \ne 1$ for every $\gamma > 1$.
- **Amended formalization**: `Papers.arxiv_2510_15854.IsLinearizedSemiDiscreteHE`, `vonNeumannMatrixA`, `linearizedSemiDiscreteHE_fourier_matrix_eq`, `charpoly_vonNeumannAmpMatrix`, and `vonNeumannAmpMatrix_eigenvalue_norm_le_one` in `Papers/arxiv_2510_15854/StabilityAnalysis.lean` carry general $\gamma \in \mathbb{R}$ throughout and establish the spectral bound uniformly in $\gamma$.

### 6. Jordan Block at $\mu = 1$ in the Amplification Matrix $B^{-1} A$ (`section4.tex`, lines 317–325)

- **Source location**: `arXiv:2510.15854v1`, `section4.tex`, proof of Theorem 4.3, lines 317–325.
- **Note**: The proof establishes the exact eigenvalue moduli $|\mu_1| = |\mu_2| = 1$ and $|\mu_3| = |\mu_4| = \sqrt{\frac{\lambda^4 + \lambda^2\Delta t^2}{(\lambda^2 + \Delta t^2)^2}} < 1$ of the $4 \times 4$ amplification matrix $B^{-1} A$, verifying the von Neumann spectral-radius condition $\rho(B^{-1} A) \le 1$ unconditionally. However, for a multi-component system, $\rho(B^{-1} A) \le 1$ is necessary but not sufficient for power-boundedness ($\|(B^{-1} A)^n\| \le C$) when an eigenvalue of modulus $1$ is defective. For every nonzero wavenumber $k \ne 0$ and $\gamma \ne 0$ (including $\gamma = 1$ as printed), $\mu = 1$ has algebraic multiplicity $2$ and a nontrivial $2 \times 2$ Jordan block:
  $$(B^{-1} A)^n \begin{pmatrix} 1 \\ 0 \\ \gamma \\ 0 \end{pmatrix} = \begin{pmatrix} 1 \\ n i k \gamma \Delta t \\ \gamma \\ 0 \end{pmatrix},$$
  so the momentum Fourier component grows linearly in $n$ as $n |k \gamma \Delta t|$ under repeated application of the frozen-$\rho^*$ linearized $H_{\mathbf{E}}$ operator.
- **Lean witness**: `Papers.arxiv_2510_15854.errata_vonNeumannAmpMatrix_jordan_growth` proves the exact closed-form $n$-step vector formula and linear norm growth $(n : \mathbb{R}) \cdot |k \gamma \Delta t|$ for all $\lambda, k, \gamma \in \mathbb{R}$, $\Delta t > 0$, and $n \in \mathbb{N}$.
- **Amended formalization**: `Papers.arxiv_2510_15854.charpoly_vonNeumannAmpMatrix`, `hasEigenvalue_vonNeumannAmpMatrix_iff`, `norm_vonNeumannEig3_lt_one`, `norm_vonNeumannEig4_lt_one`, and `vonNeumannAmpMatrix_eigenvalue_norm_le_one` in `Papers/arxiv_2510_15854/StabilityAnalysis.lean` state the sharp, valid spectral-radius von Neumann criterion $\|\mu\| \le 1$ for every eigenvalue $\mu$ of $B^{-1} A$.

## Source & Attribution

- **Title**: *Asymptotic-preserving conservative semi-Lagrangian discontinuous Galerkin schemes for the Vlasov-Poisson system in the quasi-neutral limit*
- **Author(s)**: Xiaofeng Cai, Linghui Kong, Dmitri Kuzmin, Li Shan
- **Copyright**: Copyright © 2025 Xiaofeng Cai, Linghui Kong, Dmitri Kuzmin, Li Shan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15854 (`arXiv:2510.15854v1`, submitted 2025-10-17); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every mathematical definition, lemma, theorem, and remark in Sections 2–4 of `arXiv:2510.15854v1`, organized strictly inside `namespace Papers.arxiv_2510_15854` and exported via `Papers/arxiv_2510_15854.lean`.

- **Empirical section**: Section 5 presents numerical simulations (Landau damping, two-stream instabilities, near-equilibrium, and bump-on-tail tests) and plots, which are computational benchmarks outside the scope of formal proof.
- **Discrepancies documented**: Six proof and statement discrepancies identified in the compiled LaTeX source of `arXiv:2510.15854v1` are recorded with compiling Lean counterexamples and sharp amended formulations in `## Formalization Notes` and `Papers/arxiv_2510_15854/WeakAPAndErrata.lean`.

## Module Structure

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 (VP, quasi-neutral VP, and reformulated VP systems; Lemma 2.1, Remark 2.1, Lemma 2.2) | `Papers/arxiv_2510_15854/ReformulatedVP.lean` | `debyeLength`, `dimlessDebyeLength`, `vpDensity`, `vpMomentum`, `vpKineticEnergy`, `vpMomentumTensor`, `IsVlasov1D`, `IsPoisson1D`, `IsVP1D`, `IsQuasiNeutralVP1D`, `IsReformulatedQuasiNeutralVP1D`, `IsReformulatedVP1D`, `continuity_eq_of_isVlasov1D`, `momentum_eq_of_isVlasov1D`, `eliminated_momentum_eq_of_isVlasov1D`, `IsQuasiNeutralVP1D.to_isReformulatedQuasiNeutralVP1D`, `isQuasiNeutralVP1D_iff_wellPrepared_of_isReformulated`, `IsVP1D.to_isReformulatedVP1D`, `isVP1D_iff_wellPrepared_of_isReformulatedVP1D` |
| Sec. 3.1 (Splitting subproblems $H_f$, $H_E$, Lie/Strang splittings, semi-discrete RPEs, Theorem 3.1) | `Papers/arxiv_2510_15854/SplittingAndRPE.lean` | `IsLinearSubproblemHf`, `IsNonlinearSubproblemHE`, `exactHfFlow`, `exactHEFrozenFlow`, `lieSplitStep`, `strangSplitStepVP`, `IsQuasiNeutralLimRPE`, `IsFirstOrderDiscreteRPE`, `isQuasiNeutralLimRPE_of_isFirstOrderDiscreteRPE_zero`, `IsSecondOrderDiscreteRPE`, `hermiteSecondDerivStencil`, `hermiteSecondDerivStencil_error_le`, `secondOrderDiscreteRPE_residual_bound`, `secondOrderDiscreteRPE_electricField_error_le`, `secondOrderDiscreteRPE_potential_error_le`, `secondOrderDiscreteRPE_quasiNeutral_electricField_error_le`, `secondOrderDiscreteRPE_quasiNeutral_potential_error_le` |
| Sec. 3.2, 3.4, 3.5 (1D conservative transport, Reynolds transport, CSLDG method, Lemma 3.1, positivity-preserving limiter, AP-CSLDG-1/2, Theorem 3.2) | `Papers/arxiv_2510_15854/CSLDGScheme.lean` | `PiecewisePolyDG`, `cellGaussNode`, `cellGaussWeight`, `IsConservativeTransport1D`, `IsAdjointCharTest`, `reynolds_transport_deriv_eq_zero`, `csldg1d_integral_conservation_of_conservativeTransport`, `IsCSLDGStep1D`, `csldg1d_local_mass_conservation`, `csldg1d_global_mass_conservation`, `ppScalingFactor`, `ppLimiterCell`, `ppLimiterCell_integral_eq`, `ppLimiterCell_lower_bound`, `ppLimiterCell_accuracy`, `TensorPolyDG`, `IsCSLDGStepX`, `IsCSLDGStepV`, `apCsldg1Step`, `apCsldg2Step`, `csldgStepX_mass_conservation`, `csldgStepV_mass_conservation`, `apCsldg1_particle_load_conservation`, `apCsldg2_particle_load_conservation` |
| Sec. 4.1–4.2 (Norms, well-prepared data, Definitions 4.1 & 4.2) | `Papers/arxiv_2510_15854/APDefs.lean` | `vpDensitySlice`, `vpMomentumSlice`, `vpMomentumTensorSlice`, `spatialL2Norm`, `phaseL2Norm`, `spatialL2Norm_add_le`, `spatialL2Norm_eq_eLpNorm_toReal`, `IsQuasiNeutralWellPrepared`, `IsAsymptoticPreservingOn`, `IsStrongAP`, `IsWeakAP`, `IsStrongAP.to_isWeakAP` |
| Sec. 4.3 (Consistency of semi-discrete Lie splitting, Theorem 4.1, Remark 4.1) | `Papers/arxiv_2510_15854/APConsistency.lean` | `taylor_shift_integral_remainder`, `IsLieSemiDiscreteStep`, `lieDensityRem`, `lieMomentumGradRem`, `lieSemiDiscrete_density_step_eq`, `lieSemiDiscrete_momentumGrad_norm_step`, `lieSemiDiscrete_density_diff_norm_step`, `lieSemiDiscrete_consistency_error`, `strangSemiDiscrete_momentumGrad_step_defect`, `strangSemiDiscrete_inconsistency_witness` |
| Sec. 4.4 (Stability of $\mathcal{S}_{\mathbf{f}}^h$ and $\mathcal{S}_{\mathbf{E}}^h$, Theorems 4.2 & 4.3) | `Papers/arxiv_2510_15854/StabilityAnalysis.lean` | `csldg1d_cell_l2_le`, `csldg1d_global_l2_le`, `csldgStepX_phaseL2Norm_le`, `csldgStepV_density_eq`, `csldgStepV_momentum_identity_with_boundary`, `csldgStepV_momentum_eq_of_boundary_vanish`, `polytropicMomentumFlux`, `IsNonlinearSemiDiscreteHE`, `IsLinearizedSemiDiscreteHE`, `fourierCoeff_periodic_deriv`, `fourierCoeff_periodic_deriv_two`, `vonNeumannMatrixB`, `vonNeumannMatrixA`, `linearizedSemiDiscreteHE_fourier_matrix_eq`, `vonNeumannAmpMatrix`, `charpoly_vonNeumannAmpMatrix`, `hasEigenvalue_vonNeumannAmpMatrix_iff`, `norm_vonNeumannEig3_lt_one`, `norm_vonNeumannEig4_lt_one`, `vonNeumannAmpMatrix_eigenvalue_norm_le_one` |
| Sec. 4.4 synthesis, non-equilibrium witness & discrepancy verifications | `Papers/arxiv_2510_15854/WeakAPAndErrata.lean` | `apCsldg1_isWeakAP`, `not_isQuasiNeutralWellPrepared_two_mul_smooth`, `lieSemiDiscrete_consistency_inhomogeneous_witness`, `errata_lemma2_sign_counterexample`, `errata_hermite_fourth_coeff_counterexample`, `errata_consistency_constant_time_factor`, `errata_csldgStepV_first_moment_periodicity_counterexample`, `errata_polytropic_linearization_gamma_ne_one`, `errata_vonNeumannAmpMatrix_jordan_growth` |

## Upstream Mathematical Libraries Used

The formalization states its definitions and theorems on canonical types and tools from `Mathlib`, `TauCeti`, and `PaperLib`:

- Interval integration, integration by parts, and `eLpNorm` from `Mathlib.MeasureTheory`
- Spatial Fourier coefficients on `AddCircle` from `Mathlib.Analysis.Fourier.AddCircle`
- Characteristic polynomials and eigenspaces from `Mathlib.LinearAlgebra.Matrix.Charpoly.Basic` and `Mathlib.LinearAlgebra.Eigenspace.Basic`
- Taylor remainder estimates and periodic derivatives from `TauCeti.Analysis.Calculus.Taylor.Basic` and `TauCeti.Analysis.Calculus.PeriodicDeriv`
- Gauss-Legendre quadrature rules from `PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto`
- Uniform 1D mesh nodes from `PaperLib.NumericalAnalysis.FiniteElement.GaussLobatto1D.Reference`
- Operator splitting combinators from `PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting`

## Verification

Build and audit the entry module with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2510_15854
```
