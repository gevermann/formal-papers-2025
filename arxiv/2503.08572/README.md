# Effects of Inertia on the Asynchronous State of a Disordered Kuramoto Model

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all analytical definitions, equations, and mathematical propositions in Yagmur Kati, Ralf Toenjes, and Benjamin Lindner, *"Effects of inertia on the asynchronous state of a disordered Kuramoto model"* (`arXiv:2503.08572v1`).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX source (`Kuramoto_Model_Inertia.tex`, `arXiv:2503.08572v1`) of Yagmur Kati, Ralf Toenjes, and Benjamin Lindner, *"Effects of inertia on the asynchronous state of a disordered Kuramoto model"*, together with their formal counterexamples and corrected formulations in Lean 4.

### 1. Time Rescaling in Section 2.1 vs. Appendix A (Section 2.1, p. 2, line 74)

- **Source text**: Section 2.1 states that rescaling time by $\tau = k/\gamma$ and dividing the equation of motion (Eq. (1)) by $\gamma$ sets both the effective friction coefficient and the heterogeneity coupling strength to $1$.
- **Note**: Substituting $t = \tau \bar{t}$ into $m \ddot{\theta}_\ell = \gamma(\omega_\ell - \dot{\theta}_\ell) + \sum_j J_{\ell j}\sin(\theta_j - \theta_\ell)$ gives
  $$\frac{m}{\tau^2}\theta_\ell''(\bar{t}) = \frac{\gamma}{\tau}(\tau\omega_\ell - \theta_\ell'(\bar{t})) + \sum_j J_{\ell j}\sin(\theta_j(\bar{t}) - \theta_\ell(\bar{t})).$$
  With $\tau = k/\gamma$ and division by $\gamma$, the damping coefficient becomes $1/\tau = \gamma/k$ and the heterogeneous coupling strength becomes $k/\gamma$, neither of which equals $1$ when $\gamma \ne k$. The unique choice making both coefficients equal to $1$ (after dividing by $k$) is $\tau = \gamma/k$, as derived in Appendix A (`app:rescaling`, line 370).
- **Formalization**:
  - Counterexample: [`section21_rescaling_counterexample`](Papers/arxiv_2503_08572/Dynamics.lean) ($\gamma = 2, k = 1, m = 1, N = 2$).
  - Sharp equivalence: [`isInertialKuramotoSolution_timeRescale_iff`](Papers/arxiv_2503_08572/Dynamics.lean).

### 2. Omitted $1/T$ Factor in the Empirical Mean Spectrum (Section 2.2, Eq. (7), line 116)

- **Source text**: Eq. (7) defines the sample-averaged finite-time power spectrum as
  $$S(\omega, T) = \frac{1}{N} \sum_{\ell=1}^N \lvert \tilde{x}_\ell(\omega, T) \rvert^2.$$
- **Note**: Eq. (5) defines the single-oscillator finite-time power spectrum with the normalization factor $1/T$, namely $S_\ell(\omega, T) = T^{-1}\mathbb{E}[\lvert \tilde{x}_\ell(\omega, T)\rvert^2]$, so that $S_\ell(\omega, T)$ converges to the stationary spectral density as $T \to \infty$. Without the factor $1/T$, Eq. (7) grows linearly in $T$ rather than matching the ensemble mean $N^{-1}\sum_{\ell=1}^N S_\ell(\omega, T)$ of Eq. (6).
- **Formalization**:
  - Counterexample: [`empiricalMeanSpectrum_missing_inv_T_counterexample`](Papers/arxiv_2503_08572/SpectralCorrelation.lean) ($T = 2, N = 1, \theta_0(t) = 0$).
  - Corrected definition and scaling relation: [`empiricalMeanSpectrum`](Papers/arxiv_2503_08572/SpectralCorrelation.lean) and [`inv_mul_empiricalMeanSpectrum`](Papers/arxiv_2503_08572/SpectralCorrelation.lean).

### 3. Omitted Complex Conjugation in Network Noise Autocorrelation (Section 3, Eq. (10), line 136)

- **Source text**: Eq. (10) writes the two-time expectation of the complex local mean field $\zeta_\ell(t)$ as $\langle \zeta_\ell(t)\zeta_\ell(t')\rangle$ without complex conjugation on $\zeta_\ell(t)$, while equating it to $(k^2 + K^2/N) C_0(t' - t)$ where $C_0(t' - t) = \langle e^{-i\theta_j(t)} e^{i\theta_j(t')}\rangle$.
- **Note**: Because $\zeta_\ell(t) = \sum_j J_{\ell j} e^{i\theta_j(t)}$, the unconjugated product $\zeta_\ell(t)\zeta_\ell(t')$ contains $e^{i(\theta_j(t) + \theta_j(t'))}$, which vanishes for phase-shift-invariant asynchronous states rather than reducing to the stationary autocorrelation $C_0(t' - t) = \langle \overline{e^{i\theta_j(t)}} e^{i\theta_j(t')}\rangle$. Complex conjugation $\overline{\zeta_\ell(t)}$ is required on the first factor.
- **Formalization**:
  - Counterexample: [`unconjugated_localMeanField_mul_counterexample`](Papers/arxiv_2503_08572/SpectralCorrelation.lean).
  - Corrected algebraic identity and expectation formula: [`conj_complexLocalMeanField_mul_complexLocalMeanField`](Papers/arxiv_2503_08572/SpectralCorrelation.lean) and [`expectation_conj_complexLocalMeanField_mul_of_indep`](Papers/arxiv_2503_08572/SpectralCorrelation.lean).

### 4. Omitted $(2\pi)^{-1}$ Normalization in the Inverse Fourier Transform (Section 4.2, Eq. (18), line 208)

- **Source text**: Eq. (18) states $S(\omega) = \int_{-\infty}^\infty C(\tau) e^{i\omega\tau}\,d\tau$ alongside the inverse transform $C(\tau) = \int_{-\infty}^\infty S(\omega) e^{-i\omega\tau}\,d\omega$ without a $(2\pi)^{-1}$ factor.
- **Note**: In angular frequency $\omega$, Plancherel/Fourier inversion requires $C(\tau) = (2\pi)^{-1} \int_{-\infty}^\infty S(\omega) e^{-i\omega\tau}\,d\omega$; omitting $(2\pi)^{-1}$ overcounts $C(0)$ by a factor of $2\pi$.
- **Formalization**:
  - Counterexample: [`wienerKhinchin_twoPi_normalization_counterexample`](Papers/arxiv_2503_08572/SpectralCorrelation.lean) ($C(\tau) = e^{-|\tau|}$, $S(\omega) = 2 / (1 + \omega^2)$).
  - Normalized pair: [`wienerKhinchinSpectrum`](Papers/arxiv_2503_08572/SpectralCorrelation.lean) and [`wienerKhinchinInverse`](Papers/arxiv_2503_08572/SpectralCorrelation.lean).

### 5. Inverted Rescaling Prefactors in Section 4.2 Eq. (20) and Appendix A Eqs. (A3)–(A5) (lines 250, 378–391)

- **Source text**: Using the dimensionless time $\bar{t} = t / \tau$ with $\tau = \gamma / k$, Section 4.2 (Eq. (20), line 250) and Appendix A (Eqs. (A3)–(A5), lines 378–391; sequentially Eqs. (29)–(31)) write the dimensional quantities in terms of dimensionless quantities as
  $$\tau_C = \frac{k}{\gamma}\bar{\tau}_C, \qquad \Delta\omega = \frac{\gamma}{k}\Delta\bar{\omega}, \qquad \sigma_\omega = \frac{\gamma}{k}\bar{\sigma}_\omega.$$
- **Note**: Since $t = (\gamma/k)\bar{t}$, dimensional time intervals scale by $\tau = \gamma/k$ (so $\tau_C = (\gamma/k)\bar{\tau}_C$ and $\hat{\tau}_C = (\gamma/k)\hat{\bar{\tau}}_C$), while dimensional frequencies and frequency disorder widths scale inversely by $\tau^{-1} = k/\gamma$ (so $\Delta\omega = (k/\gamma)\Delta\bar{\omega}$ and $\sigma_\omega = (k/\gamma)\bar{\sigma}_\omega$), preserving the dimensionless product $\Delta\omega \cdot \tau_C = \Delta\bar{\omega} \cdot \bar{\tau}_C$. (Note that the axis labels in Fig. 4(a)–(b) correctly use $\Delta\omega = (k/\gamma)\Delta\bar{\omega}$ and $\tau_C = (\gamma/k)\bar{\tau}_C$.)
- **Formalization**:
  - Counterexamples: [`rescaling_prefactor_counterexample`](Papers/arxiv_2503_08572/SpectralCorrelation.lean) and [`frequencyDisorder_rescaling_counterexample`](Papers/arxiv_2503_08572/Dynamics.lean).
  - Corrected rescaling theorems: [`absCorrelationTime_rescale`](Papers/arxiv_2503_08572/SpectralCorrelation.lean), [`signedCorrelationTime_rescale`](Papers/arxiv_2503_08572/SpectralCorrelation.lean), [`isSpectralWidthAtRatio_rescale_iff`](Papers/arxiv_2503_08572/SpectralCorrelation.lean), [`spectralWidth_mul_absCorrelationTime_invariant`](Papers/arxiv_2503_08572/SpectralCorrelation.lean), and [`frequencyDisorder_rescale`](Papers/arxiv_2503_08572/Dynamics.lean).

### 6. Swapped Correlation-Time Labels in Figure 3 Caption (Section 4.2, line 225)

- **Source text**: The caption of Fig. 3 refers to $\tau_C$ as Eq. (17) and $\hat{\tau}_C$ as Eq. (19), whereas the main text defines the signed correlation time $\hat{\tau}_C$ in Eq. (17) (line 202) and the absolute correlation time $\tau_C$ in Eq. (19) (line 216).
- **Formalization**: Definitions [`signedCorrelationTime`](Papers/arxiv_2503_08572/SpectralCorrelation.lean) (Eq. (17)) and [`absCorrelationTime`](Papers/arxiv_2503_08572/SpectralCorrelation.lean) (Eq. (19)) follow the main text equations.

## Source & Attribution

- **Title**: *Effects of inertia on the asynchronous state of a disordered Kuramoto model*
- **Author(s)**: Yagmur Kati, Ralf Toenjes, Benjamin Lindner
- **Copyright**: Copyright © 2025 Yagmur Kati, Ralf Toenjes, Benjamin Lindner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.08572 (`arXiv:2503.08572v1`); arXiv nlin.CD (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv-2503.08572.lean`](Papers/arxiv_2503_08572/): Root umbrella importing all three submodules below.
- [`Papers/arxiv-2503.08572/Dynamics.lean`](Papers/arxiv_2503_08572/Dynamics.lean):
  - Coupled inertial disordered Kuramoto equations of motion (`IsInertialKuramotoSolution`, Eq. (1)), co-rotating frame invariance and zero-mean frequency reduction (`isInertialKuramotoSolution_coRotating_iff`, `exists_zero_mean_coRotating_frame`), and disorder covariance identities (`randomCouplingMatrix`, `expectation_scaledFrequency_mul`, `expectation_randomCouplingMatrix_mul`, Eqs. (2)–(3)).
  - Complex local mean field $\zeta_\ell(t)$ and equivalent unit-damping formulation (`complexLocalMeanField`, `isInertialKuramotoSolution_unitDamping_iff_localMeanField`, `complexLocalMeanField_randomCoupling_eq`, Eqs. (4), (8)–(9)).
  - Kuramoto order parameter frame invariance, bounds in $[0, 1]$, and $O(1/\sqrt{N})$ asynchronous expectation identity (`kuramotoOrderParam_coRotating`, `kuramotoOrderParam_mem_Icc`, `expectation_kuramotoOrderParam_sq_uncorrelated`).
  - Exact dimensionless time-rescaling equivalence (`isInertialKuramotoSolution_timeRescale_iff`, Appendix A), corrected frequency-disorder rescaling (`frequencyDisorder_rescale`), and counterexamples to the inverted Section 2.1 / Eq. (A5) prefactors (`section21_rescaling_counterexample`, `frequencyDisorder_rescaling_counterexample`).
- [`Papers/arxiv-2503.08572/SpectralCorrelation.lean`](Papers/arxiv_2503_08572/SpectralCorrelation.lean):
  - Phase pointer $x(t) = e^{i\theta(t)}$, finite-time and asymptotic power spectra (`finiteTimeFourierTransform`, `finiteTimePowerSpectrum`, `powerSpectrum`, Eq. (5)), ensemble and empirical mean spectra (`populationMeanSpectrum`, `empiricalMeanSpectrum`, Eqs. (6)–(7)), and a counterexample showing the missing $1/T$ factor in Eq. (7) (`empiricalMeanSpectrum_missing_inv_T_counterexample`).
  - Network noise autocorrelation $\mathbb{E}[\overline{\zeta_\ell(t)}\zeta_\ell(t')] = (k^2 + K^2/N) C_0(t' - t)$ (`conj_complexLocalMeanField_mul_complexLocalMeanField`, `expectation_conj_complexLocalMeanField_mul_of_indep`, Eqs. (10)–(12)) and a counterexample demonstrating why conjugation on $\zeta_\ell(t)$ is required in Eq. (10) (`unconjugated_localMeanField_mul_counterexample`).
  - Iterative mean-field (IMF) self-consistency (`IsIMFSelfConsistentSpectrum`, Eq. (13)), effective single-oscillator dynamics (`IsEffectiveIMFOscillatorSolution`, `isInertialKuramotoSolution_unitDamping_implies_effectiveIMF`, Eq. (14)), and Gaussian surrogate Fourier noise variance (`surrogateFourierNoise`, `expectation_surrogateFourierNoise_normSq_div`, Eq. (15)).
  - Spectral width at relative height $\alpha$, signed correlation time $\hat{\tau}_C$, absolute correlation time $\tau_C$, Wiener--Khinchin Fourier identities, comparison inequalities $\hat{\tau}_C \le \tau_C$ (`IsSpectralWidthAtRatio`, `signedCorrelationTime`, `absCorrelationTime`, `wienerKhinchinSpectrum`, `wienerKhinchinInverse`, `signedCorrelationTime_le_absCorrelationTime`, Eqs. (16)–(19)), and exact rescaling laws (`absCorrelationTime_rescale`, `signedCorrelationTime_rescale`, `isSpectralWidthAtRatio_rescale_iff`, `spectralWidth_mul_absCorrelationTime_invariant`, Eq. (20)).
- [`Papers/arxiv-2503.08572/LyapunovAnalysis.lean`](Papers/arxiv_2503_08572/LyapunovAnalysis.lean):
  - Intensive Kolmogorov--Sinai entropy $h_{\mathrm{KS}} / N$ (`intensiveKSEntropy`, Eq. (21)), nonnegativity, monotonicity, and rescaling (`intensiveKSEntropy_rescale`).
  - Full $2N$-dimensional network tangent dynamics (`tangentCouplingCoeff`, `IsInertialKuramotoTangentSolution`, `isInertialKuramotoTangentSolution_iff_cos`, `isInertialKuramotoTangentSolution_const_shift`, `fullTangentJacobian`, Eq. (22)), phase-space contraction rate $\mathrm{tr}(A) = -N / m$ (`trace_fullTangentJacobian`), and QR local/asymptotic Lyapunov exponent sum rules (`IsQRTangentStep`, `localLyapunovExponent`, `lyapunovExponent`, `sum_localLyapunov_eq_of_isQRTangentStep`, `lyapunovExponent_rescale_of_tendsto`, Eqs. (23)–(24)).
  - Single-oscillator tangent dynamics (`IsSingleOscillatorTangentSolution`, `singleOscillatorJacobian`, Eq. (25)), Jacobian trace $-m^{-1}$, and the upper/lower exponent sum identity forcing $\tilde{\lambda}_{\mathrm{low}} \le -(2m)^{-1} < 0$ (`singleOscillator_lower_lyapunov_neg`).
  - Forced tracer trajectory stability equation (`IsForcedTracerSolution`, Eq. (26)), reference trajectory identity (`reference_isForcedTracerSolution`), and linearization derivative identity (`hasDerivAt_tracerForcing`).

## Scope

- All mathematical definitions, equations, identities, inequalities, and rescaling laws in Sections 1–5 and Appendix A of `arXiv:2503.08572v1` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical integration plots, empirical parameter-fitting curves, and qualitative phenomenological commentary in Sections 3–5 (such as numerical observations of chaos vs. frozen/quasiperiodic regimes across $(m, \sigma_\omega)$ parameter scans) are non-theorem simulation findings and are outside the scope of formal deductive proof.
- Minor typographical and normalization discrepancies in `arXiv:2503.08572v1` (inverted dimensional/dimensionless rescaling prefactors, omitted $1/T$ in Eq. (7), omitted complex conjugation in Eq. (10), omitted $(2\pi)^{-1}$ in Eq. (18), and swapped figure caption labels) are documented with formal counterexamples and corrected statements in `## Formalization Notes`.
