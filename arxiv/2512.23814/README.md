# Greedy Rational Approximation for Frequency-Domain Model Reduction of Parametric LTI Systems (`arXiv:2512.23814v1`)

Lean 4 formalization of the mathematical definitions, frequency-domain error bounds, parameter-affine decompositions, residual-based reduced-basis error estimators, Successive Constraint Method (SCM) and Natural-Norm SCM (NNSCM) stability surrogates, and benchmark PDE/LTI systems from:

> Filip Bělík, Yanlai Chen, and Akil Narayan, *Greedy Rational Approximation for Frequency-Domain Model Reduction of Parametric LTI Systems*, `arXiv:2512.23814v1` (`math.NA`, December 29, 2025).

## Scope

- **Verification status**: All modules compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**:
  - **Section 2 (Background)**: Time-domain LTI state and output trajectories (`LTI.stateTrajectory`, `LTI.outputTrajectory`), ODE satisfaction, Laplace–Fourier resolvent identities, numerical range, strict dissipativity, Hurwitz stability, Galerkin and Petrov–Galerkin projections, Galerkin preservation of strict dissipativity and Hurwitz stability, and the $\mathcal{H}_\infty$-to-$L^2(0, \infty)$ output error bound (Theorem 1).
  - **Section 3 (Weak Greedy Approximation in the Frequency Domain)**: Stationary frequency-domain transfer equations, $\mathcal{H}_\infty$ and $L^2(0, \infty)$ reduced-order error bounds (Section 3.1, Theorem 2), strong-greedy snapshot exactness, sectorial cones and sectorial matrices (Section 3.2), real-coefficient parameter-affine decompositions and multivariate polynomial-ratio transfer functions (Section 3.3), offline–online affine residual norm evaluation, residual-based upper-bound error estimator $\Delta_\Phi(P)$ and lower-bound stability surrogate, uniform singular-value norm equivalence, weak-greedy quasi-optimality (Section 3.4), and standard SCM and Natural-Norm SCM (NNSCM) variational lower/upper stability bounds (Section 3.5).
  - **Section 4 & Appendix A**: Frequency-subdomain partitioning (equation (40)), real-valued POD dimension bound $r \le 2 r_0$, finite-difference 2D Dirichlet Laplacian discretization, symmetric parabolic PDE, 3-parameter Penzl benchmark ($n = 1006$), vanishing diffusion PDE, time-fractional Caputo heat equation, and Algorithm 1 greedy enrichment invariants.
  - **Preprint motivation & numerical plots**: The unrefereed 2026 preprint estimate cited as motivation in Section 3.2 (equation (17)) is formalized as an explicit `Prop` predicate (`SectorialHInftyDecayHypothesis`) without introducing any axiom. Empirical simulation plots and solver timings in Section 4 (Figures 3–6, produced with `ModelOrderReductionToolkit.jl`, `Gurobi`, and `ARPACK`) lie outside theorem statements; all mathematical formulations, spectral/dissipativity bounds, and error certificates for the four benchmark models are formalized.
  - **Formalization notes**: Three minor statement discrepancies in `arXiv:2512.23814v1` are documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2512_23814` and are re-exported by [`Papers/arxiv_2512_23814.lean`](Papers/arxiv_2512_23814/):

- [`Papers/arxiv_2512_23814/Dissipativity.lean`](Papers/arxiv_2512_23814/Dissipativity.lean): Hermitian parts, numerical-range Rayleigh-quotient equivalence, Hurwitz stability, strict dissipativity, sectorial cones $\Sigma_m(i\omega)$ and sectorial matrices, Galerkin and Petrov–Galerkin projections, and variational extremal singular values.
- [`Papers/arxiv_2512_23814/AffineDecomposition.lean`](Papers/arxiv_2512_23814/AffineDecomposition.lean): Real-coefficient parameter-affine matrix/vector decompositions, imaginary-axis frequency lifts, Galerkin inheritance, and multivariate polynomial-ratio transfer functions over `MvPolynomial (Option (Fin d)) ℂ`.
- [`Papers/arxiv_2512_23814/LtiFrequencyDomain.lean`](Papers/arxiv_2512_23814/LtiFrequencyDomain.lean): Time-domain LTI convolutions and trajectories, Laplace–Fourier resolvent identities, $\mathcal{H}_\infty$-to-$L^2(0, \infty)$ output error bounds (Section 2.2 Theorem 1 and Section 3.1 Theorem 2), strong-greedy snapshot exactness, and Section 3.1 counterexamples.
- [`Papers/arxiv_2512_23814/ErrorEstimator.lean`](Papers/arxiv_2512_23814/ErrorEstimator.lean): Reduced-basis residual, offline–online affine residual Gram expansion, upper-bound error estimator $\Delta_\Phi(P)$, lower-bound stability surrogate, uniform singular-value norm-equivalence chain, and weak-greedy quasi-optimality.
- [`Papers/arxiv_2512_23814/SuccessiveConstraintMethod.lean`](Papers/arxiv_2512_23814/SuccessiveConstraintMethod.lean): Standard SCM and Natural-Norm SCM (NNSCM) variational bounds, Algorithm 1 enrichment invariants, frequency-subdomain partitioning, real-valued POD dimension bound $r \le 2 r_0$, and `SectorialHInftyDecayHypothesis`.
- [`Papers/arxiv_2512_23814/BenchmarkSystems.lean`](Papers/arxiv_2512_23814/BenchmarkSystems.lean): Centered 2D finite-difference Dirichlet Laplacian, symmetric parabolic PDE, 3-parameter Penzl benchmark ($n = 1006$), vanishing diffusion PDE, and time-fractional Caputo heat equation.

## Formalization Notes

The notes below record mathematical and notational discrepancies identified in the compiled LaTeX source (the source archive, `arXiv:2512.23814v1`) of Filip Bělík, Yanlai Chen, and Akil Narayan, *Greedy Rational Approximation for Frequency-Domain Model Reduction of Parametric LTI Systems*, together with their formalized counterexamples and adjusted formulations.

### 1. Missing Test-Basis Projection in the Galerkin Reduced-Order State Error Formula

- **Location**: `contents.tex`, Section 3.1, equation (15) (line 195).
- **Note**: Equation (15) writes the Galerkin reduced-order state error as
  $$\boldsymbol{e}_{\boldsymbol{\Phi}_k}(\boldsymbol{P}) = \boldsymbol{w}(\boldsymbol{P}) - \boldsymbol{\Phi}_k (\boldsymbol{\Phi}_k^* \boldsymbol{M}(\boldsymbol{P}) \boldsymbol{\Phi}_k)^{-1} \boldsymbol{b}(\boldsymbol{P}),$$
  omitting the left test-basis projection $\boldsymbol{\Phi}_k^*$ in front of $\boldsymbol{b}(\boldsymbol{P})$ (compare $\widetilde{\boldsymbol{b}}(\boldsymbol{P}) = \boldsymbol{\Phi}^* \boldsymbol{b}(\boldsymbol{P})$ in equation (12) and line 252). Without $\boldsymbol{\Phi}_k^*$, the product $(\boldsymbol{\Phi}_k^* \boldsymbol{M}(\boldsymbol{P}) \boldsymbol{\Phi}_k)^{-1} \boldsymbol{b}(\boldsymbol{P})$ is dimensionally mismatched whenever $r < n$, and even when $r = n$ and $\boldsymbol{\Phi}_k$ is unitary, snapshot exactness fails.
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2512_23814.LTI.erratum_galerkin_rom_error_missing_proj_counterexample` in [`LtiFrequencyDomain.lean`](Papers/arxiv_2512_23814/LtiFrequencyDomain.lean) constructs a strictly dissipative system on `Fin 2` ($A = -I_2$, $\omega = 0$, $M = I_2$, $b = (1, 0)^{\mathsf{T}}$) and unitary basis $\Phi = -I_2$ where $M^{-1} b$ lies in $\mathrm{range}(\Phi)$ and the true Galerkin error vanishes, whereas $M^{-1} b - \Phi (\Phi^* M \Phi)^{-1} b = (2, 0)^{\mathsf{T}} \neq 0$.
  - Repair: `Papers.arxiv_2512_23814.LTI.galerkinRomError` includes $\Phi^* b$, and `LTI.galerkinRomError_eq_zero_of_mem_range` proves snapshot exactness whenever $M^{-1} b \in \mathrm{range}(\Phi)$.

### 2. Biorthogonality Condition $\boldsymbol{\Psi}^* \boldsymbol{\Phi} = \boldsymbol{I}_r$ for Petrov–Galerkin Transfer-Function Bounds

- **Location**: `contents.tex`, Section 3.1, Theorem 2 (lines 160–183).
- **Note**: The theorem bounds the $\mathcal{H}_\infty$ error between the full-order LTI transfer function $\boldsymbol{H}(s; \boldsymbol{p}) = \boldsymbol{C}(\boldsymbol{p})(s\boldsymbol{I} - \boldsymbol{A}(\boldsymbol{p}))^{-1}\boldsymbol{B}(\boldsymbol{p})$ and the Petrov–Galerkin reduced-order LTI transfer function $\widetilde{\boldsymbol{H}}(s; \boldsymbol{p}) = \widetilde{\boldsymbol{C}}(\boldsymbol{p})(s\boldsymbol{I}_r - \widetilde{\boldsymbol{A}}(\boldsymbol{p}))^{-1}\widetilde{\boldsymbol{B}}(\boldsymbol{p})$ from a uniform bound on the stationary reduced system (12) with $\widetilde{\boldsymbol{M}}(\boldsymbol{P}) = \boldsymbol{\Psi}^*(s\boldsymbol{I} - \boldsymbol{A}(\boldsymbol{p}))\boldsymbol{\Phi}$. Identifying $\boldsymbol{\Psi}^*(s\boldsymbol{I} - \boldsymbol{A}(\boldsymbol{p}))\boldsymbol{\Phi}$ with $s\boldsymbol{I}_r - \boldsymbol{\Psi}^*\boldsymbol{A}(\boldsymbol{p})\boldsymbol{\Phi}$ requires biorthogonality $\boldsymbol{\Psi}^* \boldsymbol{\Phi} = \boldsymbol{I}_r$ (which holds automatically in the semiunitary Galerkin setting $\boldsymbol{\Psi} = \boldsymbol{\Phi}$, $\boldsymbol{\Phi}^* \boldsymbol{\Phi} = \boldsymbol{I}_r$).
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2512_23814.LTI.erratum_petrovGalerkin_non_biorthogonal_counterexample` in [`LtiFrequencyDomain.lean`](Papers/arxiv_2512_23814/LtiFrequencyDomain.lean) exhibits a strictly dissipative `Fin 2` system ($A = -I_2$, $B = (1, 0)^{\mathsf{T}}$, $C = (1, 0)$) and semiunitary matrices $\Phi = (1, 0)^{\mathsf{T}}$, $\Psi = (2^{-1/2}, 2^{-1/2})^{\mathsf{T}}$ ($\Psi^* \Phi = 2^{-1/2} \neq 1$) for which both full and reduced systems are strictly dissipative and Hurwitz-stable and the stationary error vanishes identically ($\varepsilon = 0$ for all $\omega \in \mathbb{R}$), yet $\|\boldsymbol{H} - \widetilde{\boldsymbol{H}}\|_{\mathcal{H}_\infty} > 0$.
  - Repair: `Papers.arxiv_2512_23814.LTI.hInftyNorm_pencilTransfer_sub_petrovGalerkin_le` and `LTI.norm_toLp_outputTrajectory_sub_petrovGalerkin_le` establish the sharp bounds under $\Psi^* \Phi = I_r$.

### 3. Gamma Prefactor $\frac{1}{\Gamma(1 - \alpha)}$ in the Caputo Time-Fractional Derivative

- **Location**: `contents.tex`, Section 4.5 (line 582).
- **Note**: The displayed definition of the Caputo-type time-fractional derivative for $\alpha \in (0, 1)$ is written as
  $$u_t^\alpha(t) = \frac{1}{1 - \alpha} \int_0^t \frac{u_t(s)}{(t - s)^\alpha}\,\mathrm{d}s$$
  with prefactor $\frac{1}{1 - \alpha}$ instead of $\frac{1}{\Gamma(1 - \alpha)}$, while line 584 applies the standard Caputo Laplace-transform identity $\mathcal{L}[u_t^\alpha](s) = s^\alpha U(s)$ under homogeneous initial conditions $u(0) = 0$.
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2512_23814.LTI.erratum_caputo_prefactor_counterexample` in [`BenchmarkSystems.lean`](Papers/arxiv_2512_23814/BenchmarkSystems.lean) evaluates both operators on $u(t) = 1 - e^{-t}$ ($u(0) = 0$) at $\alpha = \frac{1}{2}$ and $s = 1$, proving $\mathcal{L}[{}^C D_{0^+}^{1/2} u](1) = 1^{1/2}\mathcal{L}[u](1) = \frac{1}{2}$ whereas $\mathcal{L}[\mathrm{unnormalizedCaputoIntegral}\,(1/2)\,u](1) = \sqrt{\pi} \neq \frac{1}{2}$.
  - Repair: `Papers.arxiv_2512_23814.LTI.oneSidedLaplace_caputoDeriv_of_zero` proves $\mathcal{L}[{}^C D_{0^+}^\alpha u](s) = s^\alpha \mathcal{L}[u](s)$ for the standard Caputo derivative (`MeasureTheory.caputoDeriv`), and `LTI.unnormalizedCaputoIntegral_eq_mul_caputoDeriv` relates the two integrals by the factor $\frac{\Gamma(1 - \alpha)}{1 - \alpha}$.

### 4. Minor Notational Typographical Notes

- **Section 3.4 (`contents.tex`, line 279)**: The uniform regularity condition is written $0 < \sigma_{\text{min}}$ and $\sigma_{\text{max}} < \infty$, referring to the parameter-independent infimum and supremum $\sigma_{\text{inf}}$ and $\sigma_{\text{sup}}$ defined two lines above (line 277) and used in equation (22).
- **Section 3.5.2 (`contents.tex`, lines 368, 385, 391)**: The infimum domain in equations (31) and (34) is printed as $\boldsymbol{v} \in \mathbb{C} \setminus \{\boldsymbol{0}\}$ (for $\boldsymbol{v} \in \mathbb{C}^n \setminus \{\boldsymbol{0}\}$), and the denominators of equation (34) and line 391 omit the conjugate-transpose star on the first factor $\boldsymbol{M}(\overline{\boldsymbol{P}})^*$.

## Source & Attribution

- **Title**: *Greedy Rational Approximation for Frequency-Domain Model Reduction of Parametric LTI Systems*
- **Author(s)**: Filip Bělík, Yanlai Chen, Akil Narayan
- **Copyright**: Copyright © 2025 Filip Bělík, Yanlai Chen, Akil Narayan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.23814 (`arXiv:2512.23814v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
