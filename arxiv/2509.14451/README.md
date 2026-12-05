# Quasi-Monte Carlo Method for Linear Combination Unitaries via Classical Post-Processing (`arXiv:2509.14451`)

Lean 4 (`v4.36.0`) formalization of Yuya Kawamata, Kosuke Mitarai, and Keisuke Fujii,
*"Quasi-Monte Carlo Method for Linear Combination Unitaries via Classical Post-Processing"*
(`arXiv:2509.14451v2`), proving all mathematical results across Sections II–IV and Appendices A–C
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quasi-Monte Carlo Method for Linear Combination Unitaries via Classical Post-Processing*
- **Author(s)**: Yuya Kawamata, Kosuke Mitarai, Keisuke Fujii
- **Copyright**: Copyright © 2025–2026 Yuya Kawamata, Kosuke Mitarai, Keisuke Fujii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.14451 (`arXiv:2509.14451v2`, 2026 revision of the 2025 preprint)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every mathematical definition, quantum circuit identity, statistical
and numerical-integration error analysis, asymptotic rate comparison, and analytical application
representation in `main.tex` of `arXiv:2509.14451v2` (Sections II–IV and Appendices A–C)
unconditionally under standard Lean axioms. Three minor discrepancies in intermediate formulas of
`arXiv:2509.14451v2` are documented in [`## Formalization Notes`](#formalization-notes) with public
compiling counterexamples and sharp repairs proved in full. Empirical numerical simulation curves
and plots in Section IV (Figures 2–5) are experimental benchmarks outside formal theorem proving;
all analytical formulas, Hamiltonian/observable definitions, and convergence results in Section IV
are formalized.

## Module Structure

All declarations live in `namespace Papers.arxiv_2509_14451` and are re-exported by
`Papers/arxiv_2509_14451.lean`:

| Module | Paper Sections | Key Contents |
| :--- | :--- | :--- |
| `HadamardTest.lean` | Sec. II.A, App. A | Hyperrectangles, LCU-CPP trace identities, full Hadamard-test quantum circuit on `Cslib.Quantum.IsDensityMatrix` & `Cslib.Quantum.Gate.hadamardMatrix`, outcome distribution, sample mean, Chebyshev bound, MSE decomposition. |
| `MonteCarlo.lean` | Sec. II.B, App. B | Density measure `pdfMeasure`, Hadamard Markov kernel `hadamardSampleKernel`, MC estimator $\nu^{\mathrm{mc}}$, unbiasedness, exact variance decomposition $\mathrm{Var}[\nu^{\mathrm{mc}}] = C^{\mathrm{mc,ht}}/(MK) + C^{\mathrm{mc,ni}}/K$, constant bounds $0 \le C^{\mathrm{mc,ht}} \le 1$. |
| `TrapezoidRule.lean` | Sec. II.C, App. C | Composite $d$-dimensional Trapezoid Rule built on Mathlib's `trapezoidal_error_le_of_c2`, uniform-grid $\mathcal{O}(K^{-2/d})$ error bound, estimator $\nu^{\mathrm{tr}}$, exact variance, upper bound Eqs. (18)/(C13), MSE decomposition, and Eq. (C12) counterexample. |
| `HaltonDiscrepancy.lean` | Sec. III.A | Radical inverse $\phi_b(n)$, Halton sequence with pairwise coprime bases (`primeHaltonBases`), elementary-box equidistribution via `Nat.chineseRemainderOfList`, star discrepancy $D^*$, and unconditional proof of $D^*(K) = \mathcal{O}((\log K)^d / K)$. |
| `MixedPartials.lean` | Sec. III.A | Open/closed hyperrectangles, face embeddings & integrals, recursive mixed partial derivatives, algebraic closure ($1 - g^2$), coordinatewise $C^1$ chain rule, and Hardy–Krause variation $V_{\mathrm{HK}}$. |
| `KoksmaHlawka.lean` | Sec. III.A | Hlawka's identity and Koksma–Hlawka inequality on $[0, 1]^d$, smooth inverse-CDF existence and exact invariance $V_{\mathrm{HK}}(h \circ \Phi; [0, 1]^d) = V_{\mathrm{HK}}(h; V)$, weighted Koksma–Hlawka bound on general hyperrectangles $V$, Halton QMC error rate, and Eqs. (25)–(26) counterexamples. |
| `QuasiMonteCarlo.lean` | Sec. III.B, III.C | QMC estimator $\nu^{\mathrm{qmc}}$, exact expectation, Halton bias bound, variance decomposition and sub-leading bound, MSE analysis, and all Section III.C asymptotic rate, Cauchy–Schwarz domain-volume, $M = 1$, and $M \to \infty$ comparisons. |
| `Applications.lean` | Sec. II.A (Ex. 1–2), Sec. IV.A | Spectral functional calculus for Hermitian matrices, unitarity of $e^{-itA}$, Gaussian filter Fourier representation, microcanonical ensemble ($d = 1$), ground-state estimation ($d = 2$), $\tau \to \infty$ ground-state ratio convergence, and 1D periodic Heisenberg Hamiltonian & $Z_0 Z_1$ correlator on `Cslib.Quantum.{pauliX, pauliY, pauliZ}`. |
| `MatrixInverse.lean` | Sec. II.A (Ex. 3), Sec. IV.B | Exact 1D $z$-integral, spectral-norm truncation error bound for repaired $H^{-1}$ Fourier integral, explicit $\varepsilon$-accuracy cutoffs, Eq. (47) sign counterexample, Green's function density normalization, and 4D linear-system solver convergence to $A^{-1} O A^{-1}$. |
| `Witnesses.lean` | Verification | Concrete non-degenerate 2D quantum witness (`joint_lcu_cpp_nonvacuity_witness`) jointly satisfying every hypothesis of the MC, Trapezoid Rule, and QMC main theorems. |

## Overview & Formalized Results

| Source Location | Mathematical Statement | Lean Declaration (`Papers.arxiv_2509_14451.*`) |
| :--- | :--- | :--- |
| Sec. II.A Eqs. (1)–(2) | $\mathrm{Tr}(F\rho) = \int_V f(\mathbf{t})\,\mathrm{Re}[\mathrm{Tr}(G(\mathbf{t})\rho)]\, d\mathbf{t}$ and bounds $[-1, 1]$ | `trace_lcu_eq_integral`, `re_trace_lcu_eq_integral`, `trace_lcu_eq_ofReal_integral_re`, `re_trace_unitary_mul_densityMatrix_mem_Icc` |
| App. A Eqs. (A1)–(A6) | Hadamard test circuit probabilities $(1 \pm x)/2$, mean $x$, variance $(1 - x^2)/M$, Chebyshev bound | `hadamardTest_prob_plusOne`, `hadamardTest_prob_minusOne`, `hadamardSampleMean_expectation`, `hadamardSampleMean_variance`, `hadamardSampleMean_chebyshev` |
| Sec. II.B Eqs. (12)–(15), App. B | MC estimator unbiasedness, exact variance $C^{\mathrm{mc,ht}}/(MK) + C^{\mathrm{mc,ni}}/K$, MSE, $0 \le C^{\mathrm{mc,ht}} \le 1$ | `mcEstimator_expectation`, `mcEstimator_variance`, `mcEstimator_lcu_analysis`, `mcHtConst_bounds` |
| Sec. II.C Eqs. (16)–(21), App. C | Trapezoid Rule $d$-D error $\mathcal{O}(K^{-2/d})$, unbiased expectation on $T_{\mathbf{K}}(fg)$, exact variance, upper bound, MSE | `trapezoidRuleND_error_le`, `trapezoidRuleND_error_le_uniform`, `trapezoidEstimator_expectation`, `trapezoidEstimator_variance_eq`, `trapezoidEstimator_variance_le`, `trapezoidEstimator_mse` |
| Sec. III.A Eqs. (22)–(27) | Halton star discrepancy $D^*(K) = \mathcal{O}((\log K)^d/K)$, Hlawka identity, weighted Koksma–Hlawka bound on $V$, QMC error rate | `halton_starDiscrepancy_le_const_mul_log_pow_div`, `halton_starDiscrepancy_isBigO`, `hlawka_identity_unitCube`, `koksma_hlawka_unitCube`, `hardyKrauseVariation_comp_invCDF`, `koksma_hlawka_weighted`, `qmc_halton_error_le`, `qmc_halton_error_isBigO` |
| Sec. III.B Eqs. (28)–(40) | QMC estimator expectation, Halton bias bound, variance decomposition, and MSE | `qmcEstimator_expectation`, `qmcEstimator_bias_halton_le`, `qmcEstimator_bias_halton_isBigO`, `qmcEstimator_variance_eq`, `qmcEstimator_variance_halton_sub_leading_isBigO`, `qmcEstimator_mse`, `qmcEstimator_lcu_analysis` |
| Sec. III.C (`main.tex` lines 365–414) | Asymptotic comparisons (QMC vs MC for all $d$; Trapezoid vs QMC for $d = 1, 2$ vs $d \ge 3$), Cauchy–Schwarz volume bound $1 \le |V|\int_V f^2$, $M = 1$ & $M \to \infty$ regimes | `qmc_rate_isLittleO_mc`, `trapezoid_rate_isLittleO_qmc_one`, `trapezoid_rate_isLittleO_qmc_two`, `qmc_rate_isLittleO_trapezoid_of_three_le`, `cauchySchwarz_volume_mul_integral_sq`, `qmc_bias_sq_isLittleO_inv_K`, `qmc_mse_tendsto_bias_sq_as_M_atTop`, `trapezoid_mse_tendsto_bias_sq_as_M_atTop` |
| Sec. II.A Ex. 1, Eqs. (3)–(5) | Microcanonical ensemble ($d = 1$) Gaussian filter LCU representation | `microcanonicalPdf_integral_eq_one`, `gaussian_filter_fourier_rep`, `microcanonical_lcu_representation`, `isDensityMatrix_maximallyMixedState` |
| Sec. II.A Ex. 2, Eqs. (6)–(8) & Sec. IV.A, Eqs. (41)–(46) | Ground-state estimation ($d = 2$), $\tau \to \infty$ ratio limit, 1D periodic Heisenberg Hamiltonian, $Z_0 Z_1$ observable | `groundStatePdf_integral_eq_one`, `groundState_lcu_representation`, `groundStateFilter_ratio_tendsto`, `heisenbergHamiltonian_isHermitian`, `twoSiteZCorrelator_isHermitian`, `twoSiteZCorrelator_mem_unitaryGroup` |
| Sec. II.A Ex. 3, Eqs. (9)–(11) & Sec. IV.B, Eqs. (47)–(51) | Matrix-inverse Fourier truncation bound & $\varepsilon$-cutoffs, Green's function density normalization, 4D linear-system solver convergence to $A^{-1} O A^{-1}$ | `matrixInv_fourier_repaired_truncation_bound`, `matrixInv_fourier_eps_truncation`, `greenFunctionPdf_integral_eq_one`, `linearSystemPdf_integral_eq_one`, `linearSystem_lcu_eq_product`, `linearSystem_lcu_tendsto` |

## Formalization Notes

During formalization of `arXiv:2509.14451v2`, three minor discrepancies in intermediate expressions
were identified; each is verified by a public counterexample theorem under standard Lean axioms
and resolved by a sharp repair proved unconditionally:

1. **Boundary-weight discrepancy in Appendix C Eq. (C12) (`main.tex` line 956)**:
   In the derivation of the Trapezoid Rule variance, the squared weights satisfy
   $\omega_{\mathbf{k}}^2 \le \omega_{\mathbf{k}}$ with strict inequality $\omega_{\mathbf{k}}^2 =
   1/4 < 1/2 = \omega_{\mathbf{k}}$ on boundary faces. Consequently, replacing $\omega_{\mathbf{k}}^2$
   by $\omega_{\mathbf{k}}$ introduces a negative discrepancy of order $-\Theta(\Delta / K^{1/d})$
   rather than $\mathcal{O}(\Delta / K^{2/d})$ as written in Eq. (C12). The public counterexample
   `Papers.arxiv_2509_14451.trapezoidVariance_boundary_discrepancy_counterexample` proves that
   for $d = 1$, $V = [0, 1]$, uniform $f \equiv 1$, $g \equiv 0$, and $M = 1$,
   $$\mathrm{Var}[\nu^{\mathrm{tr}}] - \Delta \int_0^1 f(t)^2 (1 - g(t)^2)\, dt
     = -\frac{\Delta}{2(K - 1)}$$
   for every $K \ge 2$. Because this discrepancy is nonpositive, the stated variance upper bound
   in Section II.C Eq. (18) and Appendix C Eq. (C13) holds unconditionally and is proved in
   `Papers.arxiv_2509_14451.trapezoidEstimator_variance_le`.

2. **Domain-anchoring and reference-measure formulation in Section III.A Eqs. (25)–(26)
   (`main.tex` lines 276–287)**:
   Equations (25) and (26) state the Hardy–Krause variation $V_{\mathrm{HK}}$ on a general
   hyperrectangle $V = \prod_{j=1}^d [a_j, b_j]$ by anchoring omitted coordinates at
   $\mathbf{1} = (1, \dots, 1)$ instead of the upper corner $\mathbf{b} = (b_1, \dots, b_d)$, and
   state the star discrepancy $D^*(K)$ for density-transformed points $\mathbf{t}_k^{\mathrm{qmc}}
   \sim f$ using Lebesgue volume $\mathrm{Vol}(J')$ instead of the probability measure $\mu_f(J')$
   (or equivalently pulling back to $[0, 1]^d$ via the inverse CDF map $\Phi$). Two public
   counterexamples document the literal formulas:
   - `Papers.arxiv_2509_14451.hardyKrause_anchor_one_counterexample`: on $V = [2, 3]^2$ with
     $h(x) = x_0$, anchoring at $\mathbf{1}$ evaluates $h$ outside $V$ and yields total variation
     $0$ even though $h$ varies by $1$ across $V$.
   - `Papers.arxiv_2509_14451.starDiscrepancy_lebesgue_counterexample`: on $V = [0, 2]$ with
     uniform density $p = 1/2$, comparing empirical counts against Lebesgue length $\mathrm{Vol}([0, 2])
     = 2$ forces $\sup_{J'} |\#\{k : t_k \in J'\}/K - \mathrm{Vol}(J')| \ge 1$ for every finite point
     set.

   The sharp repair anchors $V_{\mathrm{HK}}(h; V)$ at the upper corner $\mathbf{b}$
   (`hardyKrauseVariation`) and pushes forward unit-cube QMC points via smooth inverse marginal
   CDFs $\Phi(\mathbf{x}) = (\phi_1(x_1), \dots, \phi_d(x_d))$. Theorem
   `Papers.arxiv_2509_14451.hardyKrauseVariation_comp_invCDF` proves exact invariance
   $V_{\mathrm{HK}}(h \circ \Phi; [0, 1]^d) = V_{\mathrm{HK}}(h; V)$, yielding the weighted
   Koksma–Hlawka inequality `Papers.arxiv_2509_14451.koksma_hlawka_weighted` and all Section
   III.B QMC bounds unconditionally (without requiring the heuristic scaling assumption in
   Section III.A, `main.tex` line 289).

3. **Sign of the prefactor in Section IV.B Eq. (47) (`main.tex` line 513)**:
   For any $\lambda \in \mathbb{R} \setminus \{0\}$,
   $$\int_{-\infty}^{\infty} z e^{-z^2/2} e^{-iy\lambda z}\, dz = -i\sqrt{2\pi}\, y\lambda e^{-y^2\lambda^2/2},$$
   so multiplying by the literal Eq. (47) prefactor $-i/\sqrt{2\pi}$ yields
   $-y\lambda e^{-y^2\lambda^2/2}$, whose integral over $y \in [0, \infty)$ is $-1/\lambda$.
   Theorem `Papers.arxiv_2509_14451.matrixInv_fourier_sign_counterexample` proves that for
   $H = I_1$, the literal Eq. (47) integral converges to $-I_1 \ne I_1 = H^{-1}$. Replacing the
   prefactor by $+i/\sqrt{2\pi}$ (`matrixInvTruncatedRepaired`) yields the exact spectral-norm
   truncation bound `Papers.arxiv_2509_14451.matrixInv_fourier_repaired_truncation_bound`
   ($\le b e^{-y_c^2 / (2b^2)} + \sqrt{2/\pi}\, y_c e^{-z_c^2 / 2}$) and explicit $\varepsilon$-
   accuracy cutoff theorem `Papers.arxiv_2509_14451.matrixInv_fourier_eps_truncation` matching
   Section IV.B (`main.tex` line 516). Note that in Section II.A Example 3 (Eqs. (9)–(11)), the two copies of
   $H^{-1}$ square the prefactor, $(+i/\sqrt{2\pi})^2 = (-i/\sqrt{2\pi})^2 = -1/(2\pi)$, so
   Example 3 is exact as written (`Papers.arxiv_2509_14451.linearSystem_lcu_tendsto`).
