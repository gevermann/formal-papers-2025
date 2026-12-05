# Stability of Jordan Recurrent Neural Network Estimator (`arXiv:2502.04551`)

## Formalization Notes

All citations below refer to the compiled LaTeX source `root.tex` (`arXiv:2502.04551`, *Stability of Jordan Recurrent Neural Network Estimator*, by Avneet Kaur, Ruikun Zhou, Jun Liu, and Kirsten Morris, 2025).

### 1. Discrete-time Lyapunov equation sign/variable typo (Section 3, Eq. (17))

- **Source statement**: Eq. (17) writes
  $$\mathcal{A}^T P \mathcal{A} - \mathcal{A} + Q = 0$$
  for a positive definite matrix $P$ and symmetric positive definite matrix $Q$.
- **Note**: The linear term is $-P$ rather than $-\mathcal{A}$ (Stein's discrete-time Lyapunov equation $\mathcal{A}^T P \mathcal{A} - P + Q = 0$). With $1 \times 1$ Schur-stable $\mathcal{A} = \frac{1}{2} I_1$ and $Q = I_1 \succ 0$, the printed equation $\frac{1}{4} P - \frac{1}{2} + 1 = 0$ forces $P = -2 I_1$, which is negative definite.
- **Formalization & counterexample**:
  - Counterexample: `Papers.arxiv_2502_04551.erratum_stein_typo_counterexample` in `Papers/arxiv_2502_04551/NonlinearNeuralLyapunov.lean`.
  - Amended theorem: `Papers.arxiv_2502_04551.linear_quadLyapunov_iss_step` and `Papers.arxiv_2502_04551.linear_jrn_isISSLyapunov` in `Papers/arxiv_2502_04551/LinearJRNStability.lean` use `Matrix.steinLinearMap 𝒜 P = Q` ($\mathcal{A}^T P \mathcal{A} - P + Q = 0$).

### 2. Input-gain norm exponent in the quadratic ISS-Lyapunov bound (Section 3, "Linear Systems")

- **Source statement**: Following Eq. (17), the paper states that the ISS-Lyapunov dissipation inequality holds with
  $$\gamma(x) = \left(\frac{2|\mathcal{A}^T P \mathcal{B}|^2}{\lambda_{\min}(Q)} + |\mathcal{B}^T P \mathcal{B}|^2\right) x^2.$$
- **Note**: In the quadratic expansion
  $$(\mathcal{A} e + \mathcal{B} x)^T P (\mathcal{A} e + \mathcal{B} x) - e^T P e = -e^T Q e + 2 e^T \mathcal{A}^T P \mathcal{B} x + x^T \mathcal{B}^T P \mathcal{B} x,$$
  the final term is bounded by $\|\mathcal{B}^T P \mathcal{B}\| \|x\|^2$ (first power of $\|\mathcal{B}^T P \mathcal{B}\|$, not squared). When $\|\mathcal{B}^T P \mathcal{B}\| < 1$, squaring makes the coefficient strictly too small: for $1 \times 1$ matrices $\mathcal{A} = 0$, $P = Q = I_1$, $\mathcal{B} = \frac{1}{2} I_1$, $e = 0$, and $x = 1$, $V(\mathcal{A} e + \mathcal{B} x) - V(e) = \frac{1}{4}$ whereas $\left(\frac{2|\mathcal{A}^T P \mathcal{B}|^2}{\lambda_{\min}(Q)} + |\mathcal{B}^T P \mathcal{B}|^2\right) \|x\|^2 = \frac{1}{16}$.
- **Formalization & counterexample**:
  - Counterexample: `Papers.arxiv_2502_04551.erratum_linear_gamma_sq_counterexample` in `Papers/arxiv_2502_04551/NonlinearNeuralLyapunov.lean`.
  - Amended theorem: `Papers.arxiv_2502_04551.linear_quadLyapunov_iss_step` in `Papers/arxiv_2502_04551/LinearJRNStability.lean` establishes the bound with `2 * ‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ ^ 2 / symmMinEig (Matrix.isHermitian_iff_isSymm.mp hQ.1) + ‖toEuclideanCLM (ℬᵀ * P * ℬ)‖`.

### 3. Time-index shift in the intermediate ISS bound inside the proof of Theorem 3.6 (Section 3)

- **Source statement**: In the proof of Theorem 3.6, the paper writes
  $$\|e^{(t)}(\eta, x)\| \le \beta_2(\|\eta\|, t) + \gamma(\|x^{(t)}\|)$$
  with the contemporaneous state norm $\|x^{(t)}\|$ rather than the causal prefix supremum $\max_{0 \le s < t} \|x^{(s)}\|$ (or $\sup_{s \ge 0} \|x^{(s)}\|$ as in Definition 3.4, Eq. (8)).
- **Note**: Because $e^{(t+1)} = g(e^{(t)}, x^{(t)})$, $e^{(1)}$ depends on $x^{(0)}$ rather than $x^{(1)}$. For the 1D discrete-time ISS system $x^{(t+1)} = 0$, $e^{(t+1)} = x^{(t)}$ with $\xi = 1$ and $\eta = 0$, $\|e^{(1)}\| = 1$ while $\beta_2(\|\eta\|, 1) + \gamma(\|x^{(1)}\|) = 0$. Theorem 3.6 itself remains completely valid under standard causal discrete-time ISS via half-time splitting.
- **Formalization & counterexample**:
  - Counterexample: `Papers.arxiv_2502_04551.erratum_instantaneous_iss_counterexample` in `Papers/arxiv_2502_04551/NonlinearNeuralLyapunov.lean`.
  - Amended theorem: `Papers.arxiv_2502_04551.cascade_isOriginGAS_of_isDiscreteISS` in `Papers/arxiv_2502_04551/CascadeStability.lean` proves Theorem 3.6 unconditionally under `IsDiscreteISS` (`prefixSupNorm u t`), while `cascade_isOriginGAS_of_isInstantaneousISS` also formalizes the direct three-term sum $\beta_1 + \beta_2 + \gamma \circ \beta_1$ when the instantaneous bound holds.

### 4. State-vs-error variable typo and region connective in the SMT falsification constraint (Section 3, Eq. (19))

- **Source statement**: Eq. (19) writes
  $$\left(\sum_{i=1}^{n} e_i^2 \le r_e \vee \sum_{i=1}^{n} x_i^2 \le r_x\right) \wedge \Bigl((V(x) - \alpha_1(|e|) \le 0) \vee (V(x) - \alpha_2(|e|) \ge 0) \vee (V(g(e,x)) - V(e) + \alpha_3(|e|) - \gamma(|x|) \ge 0)\Bigr).$$
- **Note**: In the second factor, $V(x)$ appears in place of $V(e)$ (compare Eq. (20), which correctly evaluates $V_\theta(e_i)$), and the valid verification domain is the intersection $\{\|e\|^2 \le r_e\} \cap \{\|x\|^2 \le r_x\}$ rather than a union.
- **Formalization**: `Papers.arxiv_2502_04551.issFalsificationFormula`, `issLyapunov_on_of_not_exists_falsification`, and `issRegionGlue` in `Papers/arxiv_2502_04551/NonlinearNeuralLyapunov.lean` formalize the corrected falsification formula on a verification region $\mathcal{R}$ and the inner/outer region gluing argument.

## Source & Attribution

- **Title**: *Stability of Jordan Recurrent Neural Network Estimator*
- **Author(s)**: Avneet Kaur, Ruikun Zhou, Jun Liu, Kirsten Morris
- **Copyright**: Copyright © 2025 Avneet Kaur, Ruikun Zhou, Jun Liu, Kirsten Morris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04551 (`arXiv:2502.04551v1`); arXiv math.OC, math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the mathematical definitions, error-dynamics derivations, input-to-state stability (ISS) analysis, linear and nonlinear Lyapunov characterizations, and analytical example verifications from Avneet Kaur, Ruikun Zhou, Jun Liu, and Kirsten Morris, *"Stability of Jordan Recurrent Neural Network Estimator"* (`arXiv:2502.04551`, 2025), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included in the formalization**:
  - Discrete-time noisy and noiseless nonlinear state-space models (Section 2, Eq. (1); Section 3, Eq. (3)).
  - Bias-free Jordan recurrent neural network (JRN) state estimator dynamics, comparison with Elman recurrent neural networks (ERN), and the exact nonlinear estimation error recurrence $e^{(t+1)} = g(e^{(t)}, x^{(t)})$ (Section 2, Eq. (2); Section 3, Eqs. (4)–(5)).
  - Class-$\mathcal{K}$, class-$\mathcal{K}_\infty$, and class-$\mathcal{KL}$ comparison functions, global asymptotic stability (GAS), discrete-time input-to-state stability (ISS), ISS-Lyapunov functions, and the cascade global asymptotic stability theorem (Section 3, Definitions 3.1–3.5 and Theorem 3.6).
  - Exact linear error dynamics $e^{(t+1)} = \mathcal{A} e^{(t)} + \mathcal{B} x^{(t)}$, Rayleigh eigenvalue bounds, the quadratic ISS-Lyapunov dissipation inequality for discrete-time Lyapunov solutions, and Schur-stability-to-ISS and cascade GAS theorems (Section 3, "Linear Systems", Eqs. (13)–(17)).
  - One-hidden-layer zero-bias square-activation neural Lyapunov functions, SMT falsification certificate soundness, inner/outer region gluing, empirical ISS-Lyapunov penalty loss properties (Section 3, "Nonlinear systems", Eqs. (18)–(20)), positive definiteness of the mass-spring-damper Lyapunov matrix $P$ (Section 5), and class-$\mathcal{K}_\infty$ parameters for the down-pendulum verification (Section 5).
- **Outside the scope of theorem formalization**:
  - Empirical dataset generation (SciPy RK-45 integration), PyTorch/Adam neural network training runs, and numerical RMSE tables (Section 4 and empirical benchmarks in Section 5).

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (Eqs. (1)–(2)) & Section 3 (Eqs. (3)–(5)) | `Papers/arxiv_2502_04551/EstimatorDynamics.lean` | `noisyStateTraj`, `noisyMeasTraj`, `noiselessStateTraj`, `jrnHiddenStep`, `jrnStateStep`, `jrnEstimateTraj`, `ernStateStep`, `jrnErrorMap`, `jrnErrorTraj`, `jrn_estimation_error_step`, `jrn_estimation_error_eq_jrnErrorTraj`, `cascadeTraj` |
| Section 3 (Definitions 3.1–3.5, Theorem 3.6) | `Papers/arxiv_2502_04551/CascadeStability.lean` | `IsClassK`, `IsClassKInf`, `IsClassKL`, `IsOriginGAS`, `isOriginGAS_of_classKL_bound`, `prefixSupNorm`, `IsDiscreteISS`, `IsInstantaneousISS`, `IsISSLyapunov`, `cascade_isOriginGAS_of_isDiscreteISS`, `cascade_isOriginGAS_of_isInstantaneousISS`, `jrn_cascade_isOriginGAS` |
| Section 3 ("Linear Systems", Eqs. (13)–(17)) & Section 5 | `Papers/arxiv_2502_04551/LinearJRNStability.lean` | `linearErrStateMat`, `linearErrInputMat`, `linear_jrnErrorMap_eq`, `quadLyapunov`, `quadLyapunov_bounds`, `linear_quadLyapunov_iss_step`, `linear_jrn_isISSLyapunov`, `linear_jrn_isDiscreteISS`, `linear_jrn_cascade_isOriginGAS`, `massSpringDamperP`, `massSpringDamperP_posDef` |
| Section 3 ("Nonlinear systems", Eqs. (18)–(20)), Section 5 & Formalization notes | `Papers/arxiv_2502_04551/NonlinearNeuralLyapunov.lean` | `neuralQuadLyapunov`, `issFalsificationFormula`, `issLyapunov_on_of_not_exists_falsification`, `isISSLyapunov_of_not_exists_falsification_univ`, `issRegionGlue`, `issLyapunovPenaltyLoss`, `issLyapunovPenaltyLoss_eq_zero_iff`, `downPendulumClassKInf_witness`, `erratum_stein_typo_counterexample`, `erratum_linear_gamma_sq_counterexample`, `erratum_instantaneous_iss_counterexample` |
| Top-level export | `Papers/arxiv_2502_04551.lean` | Public re-export of all four modules |
