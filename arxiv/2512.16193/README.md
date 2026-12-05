# Emergence of Higher-Order Interactions in Systems of Coupled Kuramoto Oscillators with Time Delay

Lean 4 formalization of the analytical derivations, reductions, stability criteria, and bifurcation results in `arXiv:2512.16193v2` (`main_PRE.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference: Narumi Fujii, Keisuke Taga, Riccardo Muolo, Bob Rink, Hiroya Nakao, *Emergence of higher-order interactions in systems of coupled Kuramoto oscillators with time delay*, `arXiv:2512.16193v2` (DOI: `10.1103/s2n5-4ps2`), `main_PRE.tex`.

1. **Uninstantiated mode index $m$ in the $m = 1$ Fourier equation (`main_PRE.tex`, Appendix C, Eq. (C4))**:
   - **Printed statement**: Eq. (C4) specializes the Fourier mode hierarchy to $m = 1$ on the left-hand side ($\partial P_1(\omega, t)/\partial t$), while retaining $-im\omega P_1(\omega, t)$ with $m$ uninstantiated on the right-hand side.
   - **Resolution**: Setting $m = 1$ yields $-i\omega P_1(\omega, t) - \frac{1}{2}(P_2(\omega, t) G - G^*)$, formalized in `Papers.arxiv_2512_16193.fourierMode_continuity_ode_one` (`Papers/arxiv_2512_16193/OttAntonsen.lean`).

2. **Sign of the Lorentzian width parameter $\gamma$ in the complex $z_1$ evolution equation (`main_PRE.tex`, Appendix C, Eq. (C12))**:
   - **Printed statement**: Under the paper's Fourier series convention $P(\theta, \omega, t) = \frac{1}{2\pi}\sum_{m=-\infty}^{\infty} P_m(\omega, t) e^{im\theta}$ with $P_m(\omega, t) = \alpha(\omega, t)^m$ ($m \ge 1$, Eq. (C6)), evaluating $z_1(t) = \overline{\alpha(\omega_0 - i\gamma, t)} e^{-i(\omega_0 - i\gamma)\tau}$ (Eq. (C10)) at the lower-half-plane pole $\omega_c = \omega_0 - i\gamma$ yields complex frequency $i\omega_c = i\omega_0 + \gamma$ and delay exponents $e^{\mp i(\omega_0 - i\gamma)\tau}$, whereas Eq. (C12) prints $i\omega_0 - \gamma$ and $e^{\mp i(\omega_0 + i\gamma)\tau}$ (which correspond to the opposite Fourier-index convention $P_{-m} = \alpha^m$ of Ott and Antonsen (2008)). Both expressions agree in the identical-oscillator limit $\gamma \to 0^+$ (Eq. (10) / Eq. (C13)).
   - **Resolution**: `Papers.arxiv_2512_16193.lorentzian_z1_exact_ode` formalizes the exact evolution equation for $z_1(t) = \overline{\alpha}(t) e^{-i(\omega_0 - i\gamma)\tau}$ derived from Eqs. (C7), (C10), and (C11), `Papers.arxiv_2512_16193.appendixA3_eqA21_sign_discrepancy` provides a concrete compiling witness at $\omega_0 = 0, \gamma = 1, \epsilon = 0, \tau = 1, z_1 = 1$, and `Papers.arxiv_2512_16193.tendsto_lorentzian_z1_ode_zero` proves convergence to Eq. (10) as $\gamma \to 0^+$.

## Source & Attribution

- **Title**: *Emergence of higher-order interactions in systems of coupled Kuramoto oscillators with time delay*
- **Author(s)**: Narumi Fujii, Keisuke Taga, Riccardo Muolo, Bob Rink, Hiroya Nakao
- **Copyright**: Copyright © 2025 Narumi Fujii, Keisuke Taga, Riccardo Muolo, Bob Rink, Hiroya Nakao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.16193 (`arXiv:2512.16193v2`); DOI: https://doi.org/10.1103/s2n5-4ps2; arXiv nlin.AO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All analytical definitions, derivations, and theorems in `main_PRE.tex` (Sections II–IV and Appendices A–D) are formalized in `namespace Papers.arxiv_2512_16193` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms:

1. **Models and Order Parameters (`Papers.arxiv_2512_16193.Models`)**:
   - Time-delayed pairwise Kuramoto ODE right-hand side (`delayKuramotoRHS`, Eq. (1)).
   - Second-order frequency-difference interaction kernels $f_1(\omega_l, \omega_k)$ and $f_2(\omega_l, \omega_k)$ (`freqKernelSin`, `freqKernelCos`, Eqs. (4)–(5)) and effective second-order higher-order Kuramoto system (`secondOrderKuramotoRHS`, Eq. (3)).
   - Identical-oscillator reduction with Kuramoto–Sakaguchi pairwise lag $\omega_0 \tau$ and $(2, -1, -1)$ three-body coupling of strength $\epsilon^2 \tau$ (`identicalHigherOrderRHS`, Eq. (6)).
   - Two-oscillator phase-difference ODE (`twoOscillatorPhaseDiffRHS`, Eq. (7)), lagged complex order parameters $z_m$ (`laggedOrderParam`, Eq. (8), built on `Dynamics.kuramotoMeanField`), mean-field complex forcing $H_j$ (`meanFieldCouplingField`, `meanFieldApproxRHS`, Eq. (9)), reduced Ott--Antonsen complex ODE (`identicalOrderParamODE`, Eq. (10)), equivalent polar $(R, \Psi)$ ODEs (`orderParamAmpRHS`, `orderParamPhaseRHS`, derived from Eq. (10); the explicit polar Eqs. (12)–(13) of `v1` are omitted in `main_PRE.tex`, which performs the linear stability analysis directly in complex coordinates in Appendix D), and normalized Lorentzian frequency density (`lorentzianDensity`, bridged to `ProbabilityTheory.cauchyPDFReal`).

2. **Second-Order Perturbative Expansion (`Papers.arxiv_2512_16193.PerturbativeExpansion`)**:
   - Exact power-series expansions of $f_1$ and $f_2$ (`hasSum_freqKernelSin`, `hasSum_freqKernelCos`) and the complex-exponential Taylor series summation with explicit $M$-th partial sum remainder bound (`appendixA1_series_identity`, `appendixA1_partial_sum_bound`, Appendix A).
   - A priori first-, second-, and third-derivative bounds along solutions of the delayed Kuramoto system (`delay_phase_firstOrder_bound`, `delay_phase_secondDeriv_bound`), yielding the quantitative $O(\epsilon^3 + \epsilon^2 \tau^3 \Omega_{\max}^2)$ approximation theorem (`delayKuramoto_secondOrder_approx`) and exact $\epsilon^0, \epsilon^1, \epsilon^2$ Taylor-jet coefficient matching (`delayKuramoto_analytic_jet_coeff`).
   - Exact reduction of `secondOrderKuramotoRHS` to `identicalHigherOrderRHS` for constant natural frequencies $\omega_j = \omega_0$ (`secondOrderKuramotoRHS_const_freq`, Eq. (6)).

3. **Two-Oscillator Reduction & Finite-$N$ Mean-Field Rewrite (`Papers.arxiv_2512_16193.TwoOscillatorAndMeanField`)**:
   - Exact $N = 2$ phase-difference reduction for $\phi = \theta_0 - \theta_1$ (`twoOscillator_phaseDiff_eq`, Eq. (7)), equilibrium classification (`twoOscillator_equilibrium_iff`, `twoOscillator_exists_interior_equilibrium`), linear stability thresholds (`twoOscillator_zero_linearlyStable_iff`, `twoOscillator_pi_linearlyStable_iff`), bistability equivalence $|(2 / (\epsilon \tau)) \cos(\omega_0 \tau)| < 1$ (`twoOscillator_bistable_iff`, Fig. 1), and infinitely many open bistability windows in $\tau$ (`twoOscillator_periodic_bistability_windows`).
   - Complex-exponential kernel identity (`appendixA2_exact_identity`), unconstrained double-sum rewrite of `meanFieldApproxRHS` (`meanFieldApproxRHS_eq_double_sum`, Eqs. (8)–(9)), $O(1/N)$ diagonal self-coupling bound (`meanFieldApprox_self_term_bound`), and heterogeneous finite-$N$ approximation bound (`meanFieldApprox_error_bound`, `meanFieldApprox_const_freq_error`, Appendix B).

4. **Ott--Antonsen Manifold Reduction (`Papers.arxiv_2512_16193.OttAntonsen`)**:
   - Continuum continuity equation, spatial integration by parts, and Fourier mode ODE hierarchy (`integral_neg_deriv_flux_mul_exp`, `fourierMode_continuity_ode`, `fourierMode_continuity_ode_one`, Appendix C, Eqs. (C1)–(C6)).
   - Invariance of the Ott--Antonsen manifold $P_m = \alpha^m$ ($m \ge 1$) and forward invariance of the open unit disk $\|\alpha(t)\| < 1$ (`ottAntonsen_manifold_invariance`, `ottAntonsen_unitDisk_invariant`, Eqs. (C6)–(C9)).
   - Contour-integral Cauchy residue evaluation in the lower half-plane for the Lorentzian frequency distribution (`integral_lorentzian_lowerHalfPlane`, `lorentzian_z1_z2_closure`, proving $z_2 = z_1^2$, Eqs. (C10)–(C11)), exact reduced $z_1$-ODE (`lorentzian_z1_exact_ode`), identical-oscillator limit $\gamma \to 0^+$ (`tendsto_lorentzian_z1_ode_zero`, Eq. (10) / Eq. (C13)), and polar $(R, \Psi)$ ODE equivalence (`polar_orderParam_ode_equivalence`, equivalent polar form of Eq. (10); explicit polar Eqs. (12)–(13) from `v1` are omitted in `main_PRE.tex`).

5. **Stability, Bistability & Bifurcations (`Papers.arxiv_2512_16193.StabilityBifurcation`)**:
   - Complete classification of nonnegative equilibria $R \ge 0$ into $R = 0$, $R = 1$, and $R = \tilde{R} = \sqrt{-(2 / (\epsilon \tau)) \cos(\omega_0 \tau) + \cos(2 \omega_0 \tau)}$ (`nonneg_fixedPoint_iff`, Sec. IV and Appendix D).
   - Linear stability criteria for $R = 0$ (`incoherent_linearlyStable_iff`, Eq. (11)) and $R = 1$ (`synchronized_linearlyStable_iff`, Eq. (12)), linear instability of the interior branch $\tilde{R} \in (0, 1)$ (`interiorFixedPoint_not_linearlyStable`, Appendix D), bistability equivalence $0 < \tilde{R}^2 < 1$ (`bistable_iff_interiorRootSq`, Fig. 3), and positivity of the cubic $R^3$ coefficient at the pitchfork threshold (`subcritical_pitchfork_cubic_pos`).
   - Explicit bifurcation thresholds and rigorous bounds $0.12 < \varepsilon_{\mathrm{SN}} < 0.13$ and $0.27 < \varepsilon_{\mathrm{PF}} < 0.28$ at $\omega_0 = \pi / 2, \tau = 2.8$ (`saddleNodeThreshold_bounds`, `pitchforkThreshold_bounds`, `benchmark_regime_incoherent_only`, `benchmark_regime_bistable`, `benchmark_regime_synchronized_only`, Fig. 2(a)), plus $2\pi / \omega_0$-periodicity in $\tau$ and periodic repetition of synchrony-only, bistable, and incoherence-only intervals (`stability_periodic_in_tau`, `periodic_synchrony_only_interval`, `periodic_bistable_interval`, `periodic_incoherence_only_interval`, Fig. 2(b)).

Direct numerical ODE/DDE time-stepping trajectories in Figs. 2 and 3(b) are empirical simulations rather than theorem statements; all analytical curves, stability boundaries, and bifurcation regimes shown in Figs. 1–3 are formalized in the modules above.

## Module Map

| Module | File | Role |
|:--- |:--- |:--- |
| `Papers.arxiv_2512_16193` | `Papers/arxiv_2512_16193.lean` | Umbrella export module |
| `Papers.arxiv_2512_16193.Models` | `Papers/arxiv_2512_16193/Models.lean` | Core ODE vector fields, kernels $f_1, f_2$, order parameters $z_m$, polar ODEs, Lorentzian density |
| `Papers.arxiv_2512_16193.PerturbativeExpansion` | `Papers/arxiv_2512_16193/PerturbativeExpansion.lean` | Series expansions of $f_1, f_2$, second-order approximation bound, Taylor-jet matching, identical-frequency reduction |
| `Papers.arxiv_2512_16193.TwoOscillatorAndMeanField` | `Papers/arxiv_2512_16193/TwoOscillatorAndMeanField.lean` | $N = 2$ phase-difference reduction and bistability; finite-$N$ complex order-parameter error bounds |
| `Papers.arxiv_2512_16193.OttAntonsen` | `Papers/arxiv_2512_16193/OttAntonsen.lean` | Continuity PDE, Fourier hierarchy, Ott--Antonsen manifold, Cauchy residue closure, polar $(R, \Psi)$ ODEs |
| `Papers.arxiv_2512_16193.StabilityBifurcation` | `Papers/arxiv_2512_16193/StabilityBifurcation.lean` | Equilibria, linear stability Eqs. (11)–(12), pitchfork/saddle-node thresholds, $\tau$-periodic regimes |
