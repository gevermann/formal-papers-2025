# Digital Twins: McKean--Pontryagin Control for Partially Observed Physical Twins

Lean 4 formalization of Manfred Opper and Sebastian Reich, *Digital Twins: McKean--Pontryagin Control for Partially Observed Physical Twins* (`arXiv:2510.00937v3`).

## Formalization Notes

The notes below record typographical and formula discrepancies observed in the compiled LaTeX source (`main_JCP_DT.tex`) of Manfred Opper and Sebastian Reich, *Digital Twins: McKean--Pontryagin Control for Partially Observed Physical Twins* (`arXiv:2510.00937v3`, 2026), together with the formalizations and counterexamples verifying each point in Lean 4 under standard Lean axioms.

### 1. Missing Minus Sign in the Empirical Open-Loop Control Formula (`\label{eq:empirical control}`, Section 4)

- **Source statement**: In Section 4 (`\label{sec:implementation}`, `main_JCP_DT.tex:455`), the empirical open-loop control is displayed as
  $$U_t^\ast = \frac{1}{M}\sum_{i=1}^M G(X_t^{(i)})^{\rm T} P_t^{(i)}.$$
- **Note**: In Section 3 (`\label{eq:openU}` and `\label{eq:openU2}`), the open-loop control minimizing the Hamiltonian $\mathcal{H}(x, p, u; \beta_t) = \int \big(\langle p, b(x) + G(x) u\rangle + c(x) + \frac{1}{2}\|u\|^2 + \dots\big)\,\mathrm{d}\pi_0$ with respect to $u$ carries a leading minus sign:
  $$U_t^\ast = -\int_{\mathbb{R}^{d_x}} G(X_t(a))^{\rm T} P_t(a)\,\pi_0(a)\,\mathrm{d}a.$$
  Integrating against the uniform empirical measure $\pi_0 = \frac{1}{M}\sum_{i=1}^M \delta_{X_t^{(i)}}$ therefore produces $U_t^\ast = -\frac{1}{M}\sum_{i=1}^M G(X_t^{(i)})^{\rm T} P_t^{(i)}$. Without the minus sign, the control moves in the ascent direction of the Hamiltonian rather than minimizing it.
- **Lean formalization**: `Papers/arxiv_2510_00937/ParticleImplementation.lean` defines both the literal unnegated formula (`empControlPaper`) and the sign-consistent formula (`empControlRepaired`), proves `empControlRepaired_eq_dtOpenLoopControl` and the exact quadratic excess cost identity `empIntegratedHamiltonian_empControlPaper_sub_repaired` (showing an excess Hamiltonian value of $2\|U_t^\ast\|^2$), and provides an explicit four-particle Lorenz-63 counterexample (`empControl_lorenz63_sign_counterexample`) satisfying all standing assumptions (`S.PosDef`, `R.PosDef` with $R = 0.0025$, injective particle states, $c \ge 0$, and $P_i = \psi(X_i)$).

### 2. Omitted Particle Superscript in the Empirical Cross-Covariance Display (Section 4)

- **Source statement**: In Section 4 (`\label{sec:implementation}`, `main_JCP_DT.tex:464`), the empirical cross-covariance matrix is written as
  $$C_t^{xh} = \frac{1}{M}\sum_{i=1}^M (X_t - m_t^x)(h(X_t) - m_t^h)^{\rm T}.$$
- **Note**: Unlike the surrounding particle averages in Section 4 (for $U_t^\ast$, $m_t^x$, $m_t^h$, and $C_t^{xx}$), the particle superscript $(i)$ is omitted from both occurrences of $X_t$ inside the sum over $i = 1, \dots, M$.
- **Lean formalization**: `Papers/arxiv_2510_00937/Defs.lean` (`empCrossCovMat`) and `Papers/arxiv_2510_00937/ParticleImplementation.lean` (`lawCrossCov_particleEmpMeasure`) index each particle $X^{(i)}$ explicitly inside the sum, recovering the exact cross-covariance of the empirical belief measure `particleEmpMeasure X`.

### 3. Linear Co-State Regression Matrix and Inverse State Covariance (`\label{eq:linear approximation}`, Section 4 & Section 5.3)

- **Source statement**: In Section 4 (`\label{eq:linear approximation}`, `main_JCP_DT.tex:494`), the affine co-state approximation is written as
  $$\Psi_t(x) \approx C_t^{xp}(x - m_t^x) + m_t^p,$$
  and in Section 5.3 (`\label{sec:num_L96}`, `main_JCP_DT.tex:673`), the directional co-state Jacobian is written as $D_x \psi_t(X_t)\dot{X}_t \approx C_t^{px}\dot{X}_t$.
- **Note**: By ordinary least-squares regression of $P_t$ on $X_t$ (minimizing $\frac{1}{M}\sum_{k=1}^M \|P_t^{(k)} - (A(X_t^{(k)} - m_t^x) + b)\|^2$), the unique minimizer when $C_t^{xx}$ is positive definite is $b_\ast = m_t^p$ and $A_\ast = C_t^{px}(C_t^{xx})^{-1}$, where $(C_t^{px})_{ij} = \frac{1}{M}\sum_{k=1}^M (P_t^{(k)} - m_t^p)_i (X_t^{(k)} - m_t^x)_j = (C_t^{xp})^{\rm T}_{ij}$. The display in `\label{eq:linear approximation}` omits $(C_t^{xx})^{-1}$ and swaps $C_t^{px}$ for $C_t^{xp}$, while Section 5.3 omits $(C_t^{xx})^{-1}$ (agreeing with $A_\ast$ when $C_t^{xx} = I$).
- **Lean formalization**: `Papers/arxiv_2510_00937/LocalizationAndLinearApprox.lean` formalizes both the literal displays (`linearApproxCostatePaper`, `linearApproxCostateDψPaper`) and the variational $L^2$-optimal regression (`linearApproxCostate`, `linearApproxCostateDψ`), proves exact quadratic completion (`empLinearRegMSE_sub_opt`), global uniqueness (`empLinearRegMSE_eq_opt_iff`), equivalence with `ProbabilityTheory.IsBestLinearPredictor` (`isBestLinearPredictor_centered_emp`), coincidence at $C_t^{xx} = I$ (`linearApproxCostateDψ_one_eq_paper`), and a non-degenerate 2D counterexample (`M = 4 > d_x = 2`, `(empStateCovMat X).PosDef`) where both $C^{xp}$ and $C^{px}$ have strictly larger MSE than $C^{px}(C^{xx})^{-1}$ (`linearApproxCostatePaper_not_opt_counterexample`).

### 4. Unsquared Euclidean Norm in the Lorenz-63 RMSE Diagnostic (Section 5.1)

- **Source statement**: In Section 5.1 (`main_JCP_DT.tex:587`), the root-mean-square estimation error is written as
  $$\mathrm{RMSE}_t := \sqrt{\frac{1}{3}\|X_t^\dagger - m_t^x\|}.$$
- **Note**: Taking the square root of the unsquared Euclidean norm $\|X_t^\dagger - m_t^x\|$ produces a fourth-root scaling $\|X_t^\dagger - m_t^x\|^{1/2}$ rather than the standard coordinate root-mean-square error $\sqrt{\frac{1}{3}\sum_{k=1}^3 (X_{t,k}^\dagger - m_{t,k}^x)^2} = \sqrt{\frac{1}{3}\|X_t^\dagger - m_t^x\|^2}$.
- **Lean formalization**: `Papers/arxiv_2510_00937/BenchmarkModels.lean` defines both the literal expression (`lorenz63RMSEFormula`) and the coordinate root-mean-square error (`lorenz63CoordRMSE`), and establishes their exact coincidence locus in `lorenz63RMSEFormula_eq_lorenz63CoordRMSE_iff`.

### 5. Minor Syntactic Parenthesis Omission in `\label{eq:interacting particle formulation}`b (Section 4)

- **Source statement**: In Section 4 (`main_JCP_DT.tex:445`), the controlled drift Jacobian term is displayed as $\big(D_x(b(X_t^{(i)}) + G(X_t^{(i)} U_t^\ast)\big)^{\rm T} P_t^{(i)}$, omitting the closing parenthesis after $X_t^{(i)}$ in $G(X_t^{(i)}) U_t^\ast$.
- **Lean formalization**: `Papers/arxiv_2510_00937/ParticleImplementation.lean` (`particleCostateVel`) evaluates `euclideanJacobianMat (twinControlledDrift b G uStar) (X i)` on $x \mapsto b(x) + G(x) U_t^\ast$.

### 6. Indexing Off-by-One in Piecewise-Linear Observation Interpolation (`\label{eq:obsc2}`, Section 2.1.1)

- **Source statement**: In Section 2.1.1 (`main_JCP_DT.tex:146-153`), the piecewise-linear continuous-time observation interpolation is displayed for $t \in [k_\ast \tau, (k_\ast + 1)\tau)$ as
  $$Y_t^\dagger = \sum_{k=1}^{k_\ast} \Delta Y_{k\tau}^\dagger + \frac{t - k_\ast \tau}{\tau} \Delta Y_{k_\ast \tau}^\dagger.$$
- **Note**: Starting the completed-interval sum at $k = 1$ up to $k_\ast$ omits the initial increment $\Delta Y_0^\dagger$ while prematurely including $\Delta Y_{k_\ast \tau}^\dagger$ at $t = k_\ast \tau$, introducing a jump discontinuity of $\Delta Y_{k_\ast \tau}^\dagger - \Delta Y_{(k_\ast - 1)\tau}^\dagger$ at positive grid knots $t = k_\ast \tau$. Indexing the completed intervals over $j \in \{0, \dots, k_\ast - 1\}$ yields a continuous interpolation on $[0, \infty)$.
- **Lean formalization**: `Papers/arxiv_2510_00937/FullyObservedAndEnKF.lean` defines both the literal display (`piecewiseLinearObsPaper`) and the continuous $0$-indexed interpolation (`piecewiseLinearObs`), proves continuity on $[0, \infty)$ (`continuousOn_piecewiseLinearObs_Ici`) and piecewise differentiability (`hasDerivAt_piecewiseLinearObs`), computes the exact knot discrepancy (`piecewiseLinearObsPaper_sub_piecewiseLinearObs_nat_mul`), and provides an explicit discontinuity counterexample (`piecewiseLinearObsPaper_not_continuousOn_counterexample`).

## Source & Attribution

- **Title**: *Digital Twins: McKean--Pontryagin Control for Partially Observed Physical Twins*
- **Author(s)**: Manfred Opper, Sebastian Reich
- **Copyright**: Copyright © 2026 Manfred Opper, Sebastian Reich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00937 (`arXiv:2510.00937v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, propositions, identities, and counterexamples in `Papers.arxiv_2510_00937` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no megatheorem axioms or `sorry`s.

### What is formalized

- **Differential operators, controlled physical twins, moments, and Hamiltonians (`Papers/arxiv_2510_00937/Defs.lean`)**:
  - Frobenius matrix inner product $A : B$, coordinate Jacobian $D_x F$, Euclidean divergence $\nabla_x \cdot F$, logarithmic score drift $\beta^{\mathrm{SOC}} = \frac{1}{2}\Sigma \nabla \log \pi$, Fokker--Planck and Liouville probability-flow equivalence, scalar and vector diffusion generators $\mathcal{L}_\beta$, and the third-order Schwarz-symmetry identity linking $\frac{1}{2}\nabla(\nabla \cdot (\Sigma \psi)) + (D_x \psi)^{\rm T}\beta$ to $\mathcal{L}_\beta \psi$ for conservative co-state fields $\psi = \nabla v$.
  - Controlled physical-twin SDE integral solutions (`SolvesTwinSDEOn`), infinite-horizon discounted running and expected costs (`twinRunningTotalCost`, `twinPathCost`, `twinExpectedCost`), certainty-equivalence control, and discrete/continuous observation models.
  - Measure-level and empirical $M$-particle moments (`lawMean`, `lawObsMean`, `lawCrossCov`, `lawStateCov`, `empMeanVec`, `empObsMeanVec`, `empCrossCovMat`, `empStateCovMat`), linear-observation covariance factorization $C^{xh} = C^{xx} H^{\rm T}$, and positive definiteness and invertibility under additive covariance inflation $C^{xx} + \sigma I$ ($\sigma > 0$).
  - Partially observed McKean--Pontryagin Hamiltonian density (`dtHamiltonianDensity`), label-integrated Hamiltonian (`dtIntegratedHamiltonian`), and open-loop control (`dtOpenLoopControl`).
- **Fully observed HJB, Bellman optimality, and EnKF/EnKBF (`Papers/arxiv_2510_00937/FullyObservedAndEnKF.lean`)**:
  - Optimal closed-loop control law $u_\ast(x) = -G(x)^{\rm T} \nabla_x v(x)$, quadratic completion of the HJB control Hamiltonian, forward HJB right-hand side bridged directly to `ProbabilityTheory.ellipticHamiltonian`, infinitesimal Bellman optimality consistency, and the fully observed reduced Hamiltonian density and McKean--Pontryagin evolution fields.
  - Piecewise-linear continuous-time interpolation `piecewiseLinearObs`, continuous-time EnKBF (`SolvesEnKBFOn`), and discrete-time mollified EnKF impulse ODE (`SolvesMollifiedEnKFJumpOn`) with ensemble-mean innovation identity.
- **Partially observed McKean--Pontryagin equations and Remark 3.1 (`Papers/arxiv_2510_00937/McKeanPontryagin.lean`)**:
  - Derivation of the continuous- and discrete-time partially observed McKean--Pontryagin state and co-state evolution equations from gradients of `dtHamiltonianDensity`, exact $\epsilon \to 0$ quasi-stationary cancellation to `stationaryCostateResidual` and `stationaryHJBRHS`, and Remark 3.1's innovation-only drift `dtInnovationOnlyDrift`, modified Hamiltonian `dtModifiedHamiltonianDensity` (including $+\frac{1}{2}(C^{xh} R^{-1} C^{hx}) : D_x \psi$), and modified stationary HJB `modifiedStationaryHJBRHS` (with modified diffusion $\Sigma + C_t^{xh} R^{-1} C_t^{hx}$).
- **Nadaraya--Watson regression and Schrödinger-bridge rate matrices (`Papers/arxiv_2510_00937/KernelAndBridge.lean`)**:
  - Vector-valued Gaussian Nadaraya--Watson co-state regression (`nwCostateReg`), partition-of-unity and convex-hull bounds, zero-bandwidth interpolation as $\delta \to 0^+$, $C^\infty$ regularity, exact Fréchet derivative, and compact-ball $O(|\Delta t|)$ remainder bounds for the directional finite-difference Jacobian (`nwDirectionalDiff`).
  - Mahalanobis squared norm, symmetric strictly positive Gaussian kernel matrix, existence and uniqueness of positive symmetric Sinkhorn scaling factors (`schrodingerScalingVec`), doubly stochastic coupling (`schrodingerBistochasticMat`), and symmetric zero-row/column-sum rate matrix (`schrodingerRateMat`) with graph-Laplacian Dirichlet-form negative semidefiniteness.
- **Linear approximations, Gaspari--Cohn localization, and multiplicative inflation (`Papers/arxiv_2510_00937/LocalizationAndLinearApprox.lean`)**:
  - Affine Gaussian score identity (`gradient_log_gaussianStateDensity`, `scoreDrift_gaussianStateDensity`), empirical state/co-state cross-covariances ($C^{xp}$ and $C^{px}$), unique global $L^2$ minimization at $A_\ast = C^{px}(C^{xx})^{-1}$, `ProbabilityTheory.IsBestLinearPredictor` bridge, fifth-order Gaspari--Cohn localization kernel and periodic localization matrix (`gaspariCohnLocMat`), Schur/Hadamard PSD/PD preservation, and multiplicative ensemble inflation bridged to `ProbabilityTheory.inflateEnsemble`.
- **Section 5.1 & 5.2 benchmark dynamical systems (`Papers/arxiv_2510_00937/BenchmarkModels.lean`)**:
  - Controlled Lorenz-63 system: real-analyticity, exact Jacobian and negative divergence $-(\sigma + 1 + b)$, equilibrium classification, positive unstable eigenvalue at the origin, global $C^1$ regularity and failure of $C^2$ regularity at $x = 0$ for the hinge-squared running cost, scalar second-component observation matrix $H = (0, 1, 0)$, and the control-saturation half-space barrier separating $|U_t| \le 100$ from $|U_t| \le 50$.
  - Controlled damped inverted pendulum: real-analyticity, exact Jacobian, global flow via global Lipschitzness, Hurwitz stability and mechanical energy dissipation at $(0, 0)$, saddle instability at $(\pi, 0)$, Kalman controllability and Hurwitz linear feedback stabilization, and strict convexity of the quadratic running cost.
- **Interacting-particle digital twin implementation (`Papers/arxiv_2510_00937/ParticleImplementation.lean`)**:
  - $M$-particle empirical belief-measure bridges, universal singularity of uninflated empirical state covariances when $M \le d_x$ versus strict positive definiteness under inflation $\sigma > 0$, quadratic optimality of the sign-consistent empirical open-loop control (`empControlRepaired`) with a four-particle Lorenz-63 counterexample (`empControl_lorenz63_sign_counterexample`), ensemble-mean EnKBF conservation, convergence of finite-difference co-state velocities as $\Delta t \to 0$, $\alpha = \Delta t$ forward Euler bistochastic co-state averaging with uniform norm stability, and joint parameter instantiations for the Lorenz-63 ($R = 0.0025$, $M \in \{100, 4\}$) and inverted pendulum ($M = 3$) models.
- **Section 5.3 controlled 40D Lorenz-96 digital twin (`Papers/arxiv_2510_00937/Lorenz96Model.lean`)**:
  - Periodic Lorenz-96 advection and forced-damped vector field, exact advective energy conservation, absorbing-ball dissipation, unforced trajectory energy decay, equilibria, $C^\infty$ smoothness, exact Jacobian, and constant negative divergence $-d_x$ ($-40 < 0$ at $d_x = 40$).
  - Quadratic stabilizing running cost ($\rho = 100$), alternating subsampling observation matrix ($20 \times 40$, $H H^{\rm T} = I_{20}$), scaled energy norm, Gaspari--Cohn localization ($r_{\mathrm{loc}} = 8$), multiplicative inflation ($\gamma_{\mathrm{inf}} = 1 + 0.1\,\Delta t$), and joint verification for the $M = 10$, $\varepsilon = 0.1$, $\Delta t = 0.001$ digital twin.

### Scope limitations

Consistent with the analytical and algorithmic scope of the preprint (Section 6), long-time well-posedness and ergodicity of the infinite-dimensional mean-field McKean--Vlasov PDEs, convergence rates of the iterative Marshall--Coifman Sinkhorn solver, and numerical trajectory/energy-norm plots (Figures 1–8) are not part of the formalization.

## Module Layout

- `Papers/arxiv_2510_00937.lean` — Top-level module re-exporting all eight submodules.
- `Papers/arxiv_2510_00937/Defs.lean` — Differential operators, physical twin SDE/costs, moments, covariance inflation, and Hamiltonian density.
- `Papers/arxiv_2510_00937/FullyObservedAndEnKF.lean` — Fully observed HJB, Bellman optimality, reduced McKean--Pontryagin system, piecewise-linear observations, and continuous/discrete EnKF.
- `Papers/arxiv_2510_00937/McKeanPontryagin.lean` — Partially observed continuous/discrete McKean--Pontryagin equations, $\epsilon \to 0$ limit, and Remark 3.1.
- `Papers/arxiv_2510_00937/KernelAndBridge.lean` — Gaussian Nadaraya--Watson regression, directional finite differences, and Schrödinger-bridge Sinkhorn scaling.
- `Papers/arxiv_2510_00937/LocalizationAndLinearApprox.lean` — Gaussian score identity, $L^2$-optimal affine co-state regression, Gaspari--Cohn localization, Hadamard PSD/PD preservation, and multiplicative inflation.
- `Papers/arxiv_2510_00937/BenchmarkModels.lean` — Controlled Lorenz-63 and damped inverted pendulum benchmark models.
- `Papers/arxiv_2510_00937/ParticleImplementation.lean` — Interacting-particle ODEs, forward Euler discretization, and Lorenz-63 / inverted pendulum instantiations.
- `Papers/arxiv_2510_00937/Lorenz96Model.lean` — 40-dimensional controlled Lorenz-96 system, Gaspari--Cohn localization, multiplicative inflation, and $M = 10$ digital twin instantiation.
- `## Formalization Notes` — Statement discrepancies and formalization notes relative to `arXiv:2510.00937v3`.
