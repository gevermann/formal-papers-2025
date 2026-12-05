# An Exact Quantile-Energy Equality for Terminal Halfspaces in Linear-Gaussian Control

This directory contains a complete Lean 4 formalization of Sandro Andric, *"An Exact Quantile-Energy Equality for Terminal Halfspaces in Linear-Gaussian Control with a Discrete-Time Companion, KL/Schrodinger Links, and High-Precision Validation"* (`arXiv:2510.17945v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three minor analytical discrepancies found during the Lean 4 formalization of Sandro Andric, *"An Exact Quantile-Energy Equality for Terminal Halfspaces in Linear-Gaussian Control with a Discrete-Time Companion, KL/Schrodinger Links, and High-Precision Validation"* (`arXiv:2510.17945v1`), together with their compiling Lean 4 counterexamples and amended statements.

---

### 1. Section 2.2 ("Numerical example (drone altitude gate)", `arXiv:2510.17945v1`, `main.tex:82–88`)

#### Source statement
For the 2D double-integrator system
$$A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}, \qquad B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}, \qquad \Sigma = \sigma^2 I_2, \qquad T = 1, \qquad w = \begin{bmatrix} 1 \\ 0 \end{bmatrix},$$
Section 2.2 states:
> *"With the stated numbers one typically gets $R_T^2(w) \approx 0.7$ and $E_{\min} \approx 0.31$ (dimensionless KL divergence)."*

#### Discrepancy and exact calculation
Since $A^2 = 0$, the state-transition matrix is $\Psi(T, s) = e^{(T - s) A} = \begin{bmatrix} 1 & T - s \\ 0 & 1 \end{bmatrix}$ and $M = B^\top \Sigma^{-1} B = \sigma^{-2} I_1$. Evaluating the integrals in `\eqref{eq:VT}`–`\eqref{eq:Wc}` (`ltiTerminalCovariance_drone_eq` and `ltiControllabilityGramian_drone_eq`) gives
$$V_T = \sigma^2 \begin{bmatrix} T + T^3/3 & T^2/2 \\ T^2/2 & T \end{bmatrix}, \qquad W_c^M = \sigma^2 \begin{bmatrix} T^3/3 & T^2/2 \\ T^2/2 & T \end{bmatrix}.$$
At $T = 1$, for the altitude direction $w = [1, 0]^\top$, $w^\top W_c^M w = \sigma^2 / 3$ and $w^\top V_1 w = 4\sigma^2 / 3$, so the exact reachability SNR is
$$R_1^2([1, 0]^\top) = \frac{1/3}{4/3} = \frac{1}{4} = 0.25 \ne 0.7.$$
The numerical value $0.7 = 7/10$ is instead the exact reachability SNR for the combined altitude-velocity direction $w_{11} = [1, 1]^\top$, for which $w_{11}^\top W_c^M w_{11} = (1/3 + 1 + 1)\sigma^2 = \frac{7}{3}\sigma^2$ and $w_{11}^\top V_1 w_{11} = (4/3 + 1 + 1)\sigma^2 = \frac{10}{3}\sigma^2$, yielding $R_1^2([1, 1]^\top) = 7/10 = 0.7$ (Section 6 Table 1 line 198 reports $0.7144735 \approx 5/7$).

#### Compiling Lean 4 counterexample and amended statements
In `Papers/arxiv_2510_17945/ContinuousControl.lean`:
- `Papers.arxiv_2510_17945.reachabilitySNR_drone_T_one_droneW`: proves `reachabilitySNR (ltiControllabilityGramian droneA droneB (effortMatrix droneB (droneSigma σ)) 1) (ltiTerminalCovariance droneA (droneSigma σ) 1) droneW = 1 / 4` for all $\sigma \ne 0$.
- `Papers.arxiv_2510_17945.reachabilitySNR_drone_T_one_droneW_ne_seven_tenths`: proves `reachabilitySNR (ltiControllabilityGramian droneA droneB (effortMatrix droneB (droneSigma σ)) 1) (ltiTerminalCovariance droneA (droneSigma σ) 1) droneW ≠ 7 / 10` for all $\sigma \ne 0$.
- `Papers.arxiv_2510_17945.reachabilitySNR_drone_T_one_w11`: proves `reachabilitySNR (ltiControllabilityGramian droneA droneB (effortMatrix droneB (droneSigma σ)) 1) (ltiTerminalCovariance droneA (droneSigma σ) 1) droneW11 = 7 / 10` for all $\sigma \ne 0$.

---

### 2. Section 7 ("Random initial conditions", `arXiv:2510.17945v1`, `main.tex:216`)

#### Source statement
In Section 7, the paragraph **"Random initial conditions"** states:
> *"If $X_0$ is random and independent of $W$, the result holds with $m_0$ replaced by $\mathbb{E}[w^\top \Psi(T, 0) X_0]$ and $V_T$ unchanged."*

#### Discrepancy and exact calculation
By linearity of the variation-of-constants solution
$$X_T = \Psi(T, 0) X_0 + \int_0^T \Psi(T, s) B u_s \, ds + \int_0^T \Psi(T, s) \Sigma^{1/2} \, dW_s,$$
when $X_0 \sim \mathcal{N}(m_0, \Sigma_0)$ is independent of the driving Brownian motion $W$, the covariance of $\Psi(T, 0) X_0$ adds to the process-noise terminal covariance $V_T$. The unconditional terminal covariance is therefore
$$\widetilde{V}_T = \Psi(T, 0) \Sigma_0 \Psi(T, 0)^\top + V_T,$$
which leaves $V_T$ unchanged if and only if $\Psi(T, 0) \Sigma_0 \Psi(T, 0)^\top = 0$ (i.e., when conditioning on $X_0$ or when $X_0$ is deterministic along $\Psi(T, 0)^\top w$).

#### Compiling Lean 4 counterexample and amended statement
In `Papers/arxiv_2510_17945/ContinuousControl.lean`:
- `Papers.arxiv_2510_17945.conv_map_multivariateGaussian_randomInitial`: proves that the convolution of the propagated Gaussian initial distribution `(multivariateGaussian m₀ S₀).map (Matrix.toEuclideanCLM (Ψ T 0))` with the terminal control/noise Gaussian law `multivariateGaussian (terminalMeanShift Ψ B T u) (terminalCovariance Ψ S T)` equals `multivariateGaussian ((Ψ T 0).toEuclideanLin m₀ + terminalMeanShift Ψ B T u) (randomInitialTerminalCovariance Ψ S₀ S T)`, where `randomInitialTerminalCovariance Ψ S₀ S T = Ψ T 0 * S₀ * (Ψ T 0)ᵀ + terminalCovariance Ψ S T`.
- `Papers.arxiv_2510_17945.randomInitialTerminalCovariance_drone_ne_terminalCovariance`: proves on the 2D drone system with initial covariance $\Sigma_0 = I_2$ and horizon $T = 1$ that `randomInitialTerminalCovariance (ltiTransition droneA) 1 (droneSigma σ) 1 ≠ terminalCovariance (ltiTransition droneA) (droneSigma σ) 1`.
- `Papers.arxiv_2510_17945.isLeast_controlEnergy_terminalHalfspace_randomInitial`: proves the repaired quantile-energy equality with $V_T$ replaced by $\widetilde{V}_T = \Psi(T, 0)\Sigma_0\Psi(T, 0)^\top + V_T$.

---

### 3. Appendix B ("Discrete-time derivation", `arXiv:2510.17945v1`, `main.tex:253`)

#### Source statement
In Appendix B, the derivation of Theorem 2 (`\ref{thm:disc}`) writes:
> *"For $X_{k+1} = A_d X_k + B_d U_k + \xi_k$, $\delta = \sum_k U_k^\top M^{-1} B_d^\top (A_d^{N-1-k})^\top w$."*

#### Discrepancy and exact calculation
Unrolling $X_{k+1} = A_d X_k + B_d U_k + \xi_k$ yields the terminal directional mean shift
$$\delta = w^\top \sum_{k=0}^{N-1} A_d^{N-1-k} B_d U_k = \sum_{k=0}^{N-1} U_k^\top B_d^\top (A_d^{N-1-k})^\top w = \sum_{k=0}^{N-1} U_k^\top M \bigl(M^{-1} B_d^\top (A_d^{N-1-k})^\top w\bigr).$$
The printed expression omits the $M$-metric factor $M$ and therefore carries an extraneous $M^{-1}$, failing whenever $M \ne I$. The final Theorem 2 statement and matched-filter achiever are unaffected once the $M$-weighted inner product $\langle U_k, M(M^{-1} B_d^\top (A_d^{N-1-k})^\top w)\rangle$ is used in Cauchy-Schwarz.

#### Compiling Lean 4 counterexample and amended statement
In `Papers/arxiv_2510_17945/DiscreteCompanion.lean`:
- `Papers.arxiv_2510_17945.appendixB_discreteShift_formula_ne_true_shift`: proves on $\mathbb{R}^1$ with $A_d = 1$, $B_d = 1$, $\Sigma_d = \frac{1}{2} I_1$ (so $M = B_d^\top \Sigma_d^{-1} B_d = 2 I_1 \succ 0$), $w = [1]$, $U_0 = [1]$, and $N = 1$ that the printed sum evaluates to $1 / 2$ whereas the true directional mean shift is $1$.
- `Papers.arxiv_2510_17945.discreteDirectionalMeanShift_eq_sum_inner_M`: proves the exact $M$-weighted identity $\sum_{k=0}^{N-1} \langle U_k, M (M^{-1} B_d^\top (A_d^{N-1-k})^\top w)\rangle = \delta_d(U)$.

## Source & Attribution

- **Title**: *An Exact Quantile-Energy Equality for Terminal Halfspaces in Linear-Gaussian Control with a Discrete-Time Companion, KL/Schrodinger Links, and High-Precision Validation*
- **Author(s)**: Sandro Andric
- **Copyright**: Copyright © 2025 Sandro Andric (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.17945 (`arXiv:2510.17945v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, propositions, lemmas, remarks, worked examples, and appendices of `arXiv:2510.17945v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without any custom axioms, megatheorems, or open-conjecture hypotheses. Section 6 reports empirical Monte Carlo numerical benchmarks from the companion Python script (`qeelgs_validate.py`); the analytical Van Loan Gramian block-exponential formulas (Section 6(i) and Appendix C) are formalized in `VanLoanZOH.lean`, and the analytical symmetric interval-event strictness property (Section 6 Table 1) is formalized in `HalfspaceSensitivity.lean`. Three minor analytical discrepancies found in the source preprint (Section 2.2 drone numerical value, Section 7 random initial covariance, and Appendix B extraneous $M^{-1}$ factor in the discrete shift display) are recorded with compiling Lean 4 counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Declarations |
|:--- |:--- |:--- |
| **Section 2.1 & Remark 1** (Dynamics, cost, Gramians, Moore-Penrose pseudoinverse $M^+$, reachability SNR) | `Papers/arxiv_2510_17945/Setup.lean` | `stdNormalCdf`, `stdNormalQuantile`, `moorePenrosePseudoInv`, `effortMatrix`, `mul_moorePenrosePseudoInv_mul_effortMatrix`, `ltiTransition`, `matrixIntervalIntegral`, `controlEnergy`, `terminalCovariance`, `controllabilityGramian`, `pseudoControllabilityGramian`, `reachabilitySNR`, `terminalMeanShift`, `directionalMeanShift`, `terminalStateLaw`, `terminalHalfspace`, `terminalHalfspaceProb`, `terminalHalfspaceProb_eq_iff_directionalMeanShift_eq` |
| **Section 2.2** (2D double-integrator drone altitude gate worked example) | `Papers/arxiv_2510_17945/ContinuousControl.lean` | `droneA`, `droneB`, `droneSigma`, `droneW`, `droneW11`, `ltiTransition_droneA`, `ltiTerminalCovariance_drone_eq`, `ltiControllabilityGramian_drone_eq`, `reachabilitySNR_drone_T_one_droneW`, `reachabilitySNR_drone_T_one_droneW_ne_seven_tenths`, `reachabilitySNR_drone_T_one_w11`, `drone_isLeast_controlEnergy_terminalHalfspace` |
| **Section 3 Theorem 1, Remark 1 & Appendix A** (Continuous-time quantile-energy equality on integrable and $L^2$ controls, matched-filter achiever, singular-$M$ extension, $M$-metric Cauchy-Schwarz) | `Papers/arxiv_2510_17945/ContinuousControl.lean` | `matchedFilterBeta`, `matchedFilterControl`, `pseudoMatchedFilterControl`, `minControlEnergyFormula`, `sq_directionalMeanShift_le_pseudoControllabilityGramian`, `sq_directionalMeanShift_le_controllabilityGramian`, `isLeast_controlEnergy_terminalHalfspace`, `isLeast_controlEnergy_terminalHalfspace_singular`, `isLeast_controlEnergy_terminalHalfspace_memLp`, `isLeast_controlEnergy_terminalHalfspace_singular_memLp`, `isLeast_controlEnergy_terminalHalfspace_lti_memLp`, `isLeast_controlEnergy_terminalHalfspace_lti_singular_memLp`, `sInf_controlEnergy_terminalHalfspace_eq`, `sInf_controlEnergy_terminalHalfspace_singular_eq` |
| **Section 3 Lemma 1** (1D and full multivariate Borell-Sudakov-Tsirelson halfspace extremality, strictness for non-halfspace measurable sets and projection events) | `Papers/arxiv_2510_17945/HalfspaceExtremality.lean` | `stdNormalPdf`, `halfspaceThreshold`, `gaussianReal_shift_prob_le_halfspace`, `gaussianReal_shift_prob_le_stdNormalCdf`, `gaussianReal_shift_prob_eq_halfspace_iff`, `multivariateGaussian_add_mean_real_le_stdNormalCdf`, `stdNormalCdf_le_multivariateGaussian_add_mean_real`, `abs_stdNormalQuantile_sub_le_of_multivariateGaussian_shift`, `multivariateGaussian_add_mean_real_eq_stdNormalCdf_iff`, `multivariateGaussian_add_mean_real_lt_stdNormalCdf_of_not_ae_halfspace`, `minControlEnergyFormula_le_controlEnergy_of_measurableSet`, `minControlEnergyFormula_lt_controlEnergy_of_not_ae_halfspace`, `minControlEnergyFormula_le_controlEnergy_of_generalProjectionEvent`, `minControlEnergyFormula_lt_controlEnergy_of_nonHalfspaceProjectionEvent` |
| **Section 6 Table 1 & Appendix D** (Symmetric interval strictness witness, exact differentiation under the integral sign, 1D and multivariate infinitesimal mean-shift sensitivity maximization) | `Papers/arxiv_2510_17945/HalfspaceSensitivity.lean` | `measureReal_gaussianReal_zero_one_Icc`, `gaussianReal_shift_Icc_lt_stdNormalCdf`, `integrable_score_gaussianReal`, `hasDerivAt_gaussianReal_shift_prob`, `setIntegral_score_halfspace_eq_stdNormalPdf`, `setIntegral_score_le_halfspace`, `setIntegral_score_lt_halfspace_of_diff_pos`, `integrable_multivariate_score`, `hasDerivAt_multivariateGaussian_shift_prob`, `setIntegral_multivariate_score_halfspace_eq`, `setIntegral_multivariate_score_le_halfspace`, `setIntegral_multivariate_score_eq_halfspace_iff`, `setIntegral_multivariate_score_lt_halfspace_of_not_ae_halfspace`, `deriv_multivariateGaussian_shift_prob_le_halfspace`, `deriv_multivariateGaussian_shift_prob_lt_halfspace_of_not_ae_halfspace` |
| **Section 4 Theorem 2 & Appendix B** (Discrete-time companion, explicit stochastic recursion and pushforward Gaussian law, discrete matched-filter optimality, Appendix B formalization note) | `Papers/arxiv_2510_17945/DiscreteCompanion.lean` | `discreteTerminalCovariance`, `discreteControllabilityGramian`, `discretePseudoControllabilityGramian`, `discreteControlEnergy`, `discreteTerminalStateLaw`, `discreteTerminalHalfspaceProb`, `discreteMatchedFilterControl`, `discretePseudoMatchedFilterControl`, `discreteStateRecursion`, `discreteStateRecursion_eq`, `map_discreteStateRecursion_eq_discreteTerminalStateLaw`, `sq_discreteDirectionalMeanShift_le_discretePseudoControllabilityGramian`, `isLeast_discreteControlEnergy_terminalHalfspace`, `isLeast_discreteControlEnergy_terminalHalfspace_singular`, `discreteDirectionalMeanShift_eq_sum_inner_M`, `appendixB_discreteShift_formula_ne_true_shift` |
| **Section 4, Section 6(i) & Appendix C** (Zero-order-hold discretization, exact continuous-to-discrete consistency, Van Loan block exponentials for $(A_d, B_d)$ and Gramians $V_T, W_c^M$) | `Papers/arxiv_2510_17945/VanLoanZOH.lean` | `zohA`, `zohB`, `zohSigma`, `piecewiseConstControl`, `discreteTerminalCovariance_zoh_eq_ltiTerminalCovariance`, `discreteTerminalMeanShift_zoh_eq_terminalMeanShift`, `discreteTerminalStateLaw_zoh_eq_terminalStateLaw`, `discreteTerminalHalfspaceProb_zoh_eq_terminalHalfspaceProb`, `mul_zohB_eq_sub_one_mul`, `zohB_eq_inv_mul_sub_one_mul`, `vanLoanBlock`, `exp_vanLoanBlock_eq`, `vanLoanCovBlockMatrix`, `exp_vanLoanCovBlockMatrix_eq`, `vanLoanCovBlock_gramian_eq_ltiTerminalCovariance`, `vanLoanCovBlock_gramian_eq_ltiControllabilityGramian`, `vanLoanCovBlock_gramian_eq_ltiPseudoControllabilityGramian` |
| **Section 2.1 Eq. (1) & Section 5 Proposition 1** (Path-space KL-energy identity for deterministic $L^2$ and progressive Novikov controls, Schrödinger bridge minimization, continuous-time SDE terminal law bridge) | `Papers/arxiv_2510_17945/PathSpaceKL.lean` | `controlGirsanovDrift`, `sum_sq_controlGirsanovDrift_eq`, `sum_sq_controlGirsanovDrift_sqrt_eq`, `controlledPathMeasure`, `klDiv_controlledPathMeasure_deterministic_memLp`, `toReal_klDiv_controlledPathMeasure_deterministic_memLp`, `klDiv_controlledPathMeasure_progressive_of_novikov`, `toReal_klDiv_controlledPathMeasure_progressive_of_novikov`, `isLeast_klDiv_controlledPathMeasure_terminalHalfspace_memLp`, `sInf_klDiv_controlledPathMeasure_terminalHalfspace_memLp_eq`, `isLeast_klDiv_controlledPathMeasure_terminalHalfspace_lti_memLp`, `sdeNoiseIntegral`, `sdeTerminalState`, `hasLaw_sdeNoiseIntegral`, `hasLaw_sdeTerminalState_eq_terminalStateLaw`, `hasLaw_uncontrolledSdeTerminalState_controlledPathMeasure`, `hasLaw_uncontrolledSdeTerminalState_controlledPathMeasure_lti` |
| **Section 7** (Trivial case $p_1 = p_0$, unreachability when $w^\top W_c^{M^+} w = 0$, $p_1 \to 0^+, 1^-$ divergence, repaired random initial condition $X_0 \sim \mathcal{N}(m_0, \Sigma_0)$) | `Papers/arxiv_2510_17945/ContinuousControl.lean` | `minControlEnergyFormula_self`, `terminalHalfspaceProb_eq_baseline_of_gramian_quadForm_eq_zero`, `tendsto_minControlEnergyFormula_nhdsGT_zero`, `tendsto_minControlEnergyFormula_nhdsLT_one`, `tendsto_minControlEnergyFormula_ratio_nhdsGT_zero`, `tendsto_minControlEnergyFormula_ratio_nhdsLT_one`, `randomInitialTerminalCovariance`, `conv_map_multivariateGaussian_randomInitial`, `randomInitialTerminalCovariance_drone_ne_terminalCovariance`, `isLeast_controlEnergy_terminalHalfspace_randomInitial` |
