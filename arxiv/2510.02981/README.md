# Symbol Timing Synchronization and Signal Detection for Ambient Backscatter Communication

Lean 4 formalization of the mathematical system model, maximum-likelihood symbol timing offset (STO) estimation, STO compensation, energy-detection threshold, and bit error rate (BER) analysis in **Yuxin Li, Guangyue Lu, Yinghui Ye, Zehui Xiong, and Liqin Shi**, *Symbol Timing Synchronization and Signal Detection for Ambient Backscatter Communication* (`arXiv:2510.02981v1`).

## Formalization Notes

The following three minor statement discrepancies were noted in the compiled LaTeX source (`TO_conference.tex`) of Yuxin Li, Guangyue Lu, Yinghui Ye, Zehui Xiong, and Liqin Shi, *Symbol Timing Synchronization and Signal Detection for Ambient Backscatter Communication* (`arXiv:2510.02981v1`, 2025-10-03). Each has a straightforward repair that preserves the architecture and conclusions of the paper.

### 1. Symbol Length Notation in the Second Variance Estimator (Eq. (12))

- **Source location**: `arXiv:2510.02981v1`, Section III-B (`TO_conference.tex`, line 207, Eq. `(12)`).
- **Note**: Setting the second partial derivative in Eq. `(10)` (`TO_conference.tex`, line 196) to zero yields the closed-form maximum-likelihood estimate over the post-transition pilot segment $n \in \{n_0 + 1, \dots, N_p\}$:
  $$\hat{\sigma}_2^2 = \frac{1}{L (N_p - n_0)} \sum_{l=1}^{L} \sum_{n = n_0 + 1}^{N_p} \lvert y_l(n) \rvert^2.$$
  Eq. `(12)` instead prints $N$ (the data-symbol sample length from Section II) in place of the pilot bit sample length $N_p$ in both the prefactor $\frac{1}{L(N - n_0)}$ and the upper summation limit $n = n_0 + 1, \dots, N$, even though the pilot matrix $\mathbf{Y}_{L \times N_p}$ has width $N_p$ and Section IV uses $N_p = 30$ alongside $N \in \{50, 100\}$. Using $N \neq N_p$ in the denominator fails the stationary condition of Eq. `(10)` and yields strictly lower log-likelihood than the true MLE.
- **Lean witness**: `eq12_printed_N_ne_stationary_point` and `eq12_simulation_parameters_witness` (`Papers/arxiv-2510.02981/STOEstimation.lean`) explicitly verify this discrepancy on the Section IV parameter values ($L = 30$, $N_p = 30$, $N = 50$, $n_0 = 10$).
- **Formalized statement**: `varianceMLE2` (`Papers/arxiv-2510.02981/STOEstimation.lean`), proved to be the unique global second-coordinate maximizer in `snd_partial_eq_zero_iff` and `pilotReducedLogLikelihood_le_at_varianceMLE`.

### 2. Omitted `n₀ = 1` Candidate for `τ = -1` in the Transition Search Set (Eq. (14) & Algorithm 1)

- **Source location**: `arXiv:2510.02981v1`, Section III-B (`TO_conference.tex`, line 220 Eq. `(14)` and line 239 Algorithm 1).
- **Note**: Under the paper's transition definition (`TO_conference.tex`, line 144 and Fig. 4) and standing window constraint $N_p > 2\lvert \tau \rvert$ (line 112), an early timing offset $\tau < 0$ induces transition index $n_0 = \lvert \tau \rvert$, while a delayed offset $\tau > 0$ induces $n_0 = N_p - \lvert \tau \rvert$. In particular, for any $N_p \ge 4$ (including Section IV's $N_p = 30$), $\tau = -1$ satisfies $N_p > 2\lvert -1 \rvert$ and produces $n_0 = 1$. However, Eq. `(14)` and Algorithm 1 restrict the maximization domain to $n_0 \in \{2, 3, \dots, N_p - 1\}$, excluding $n_0 = 1$ (while keeping $n_0 = N_p - 1$ for $\tau = +1$). Consequently, every candidate in $\{2, \dots, N_p - 1\}$ maps to $\hat{\tau} \le -2$ or $\hat{\tau} \ge 1$, so the restricted estimator can never output $\hat{\tau} = -1$.
- **Lean witness**: `paperMLEEstimator_ne_neg_one` (`Papers/arxiv-2510.02981/STOEstimation.lean`) proves that for every $N_p \ge 4$ and every pilot matrix $Y \in \mathbb{C}^{L \times N_p}$, `paperMLEEstimator Y ≠ -1` while `trueTransitionOfSTO Np (-1) = 1 ∉ paperCandidateSet Np`.
- **Formalized statement**: Extending the candidate search domain to `fullCandidateSet Np = {1, ..., N_p - 1}` yields `estimatedTransitionFull` and `fullMLEEstimator` (`Papers/arxiv-2510.02981/STOEstimation.lean`), for which `stoFromTransition_trueTransitionOfSTO` and `ae_eventually_fullMLEEstimator_ambc_eq` prove exact recovery of every nonzero $\tau$ satisfying $2\lvert \tau \rvert < N_p$ (including $\tau = -1$).

### 3. Shift Sign in STO Compensation (Eq. (15))

- **Source location**: `arXiv:2510.02981v1`, Section III-C (`TO_conference.tex`, line 262, Eq. `(15)`).
- **Note**: Throughout Section II-A (`TO_conference.tex`, line 98, Fig. 2) and Section III-B (Eqs. `(3)`–`(4)`, Fig. 4), an early sampling offset $\tau < 0$ includes $\lvert \tau \rvert$ leading samples from the preceding symbol $B(k - 1)$ and a delayed sampling offset $\tau > 0$ includes $\lvert \tau \rvert$ trailing samples from the following symbol $B(k + 1)$, corresponding to $y^{\mathrm{STO}}(n) = y^{\mathrm{ideal}}(n + \tau)$. With estimation error $\varepsilon = \tau - \hat{\tau}$ (line 258), compensating the STO-distorted stream to achieve residual offset $\varepsilon$ requires shifting by $-\hat{\tau}$:
  $$y^{\mathrm{comp}}(n) = y^{\mathrm{STO}}(n - \hat{\tau}) = y^{\mathrm{ideal}}(n + \tau - \hat{\tau}) = y^{\mathrm{ideal}}(n + \varepsilon).$$
  Eq. `(15)` instead prints $y^{\mathrm{comp}}(n) = y^{\mathrm{STO}}(n + \hat{\tau})$, which produces $y^{\mathrm{ideal}}(n + \tau + \hat{\tau})$ and doubles any nonzero timing offset when $\hat{\tau} = \tau$.
- **Lean witness**: `stoCompensatePrinted_doubles_offset_counterexample` (`Papers/arxiv-2510.02981/SignalDetection.lean`) constructs an alternating OOK received stream with any nonzero $\tau$ satisfying $2\lvert \tau \rvert \le N$ and proves that at exact estimation $\hat{\tau} = \tau$, `stoCompensate` recovers the ideal window identically whereas `stoCompensatePrinted` shifts by $2\tau$ and incurs adjacent-symbol interference.
- **Formalized statement**: `stoCompensate` (`Papers/arxiv-2510.02981/SignalDetection.lean`) with `stoCompensate_stoShiftedStream` and `stoCompensate_exact`, connected end-to-end to `AmBCChannel` and MLE recovery in `stoCompensate_transmittedSignal_eq_residual` and `ae_eventually_compensated_ambc_ber_eq_edIdealBER` (`Papers/arxiv-2510.02981/BERAnalysis.lean`).

## Source & Attribution

- **Title**: *Symbol Timing Synchronization and Signal Detection for Ambient Backscatter Communication*
- **Author(s)**: Yuxin Li, Guangyue Lu, Yinghui Ye, Zehui Xiong, Liqin Shi
- **Copyright**: Copyright © 2025 Yuxin Li, Guangyue Lu, Yinghui Ye, Zehui Xiong, Liqin Shi (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2510.02981](https://arxiv.org/abs/2510.02981) (`arXiv:2510.02981v1`, posted 2025-10-03); arXiv `cs.IT` / `math.IT` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2510.02981.lean` and `Papers/arxiv-2510.02981/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions and theorems are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions. All paper-specific declarations live inside `namespace Papers.arxiv_2510_02981`.

- **Formalized analytical content**:
  - **Complex Gaussian channel & STO pilot architecture (`SystemModel`)**: scalar circularly symmetric complex Gaussian measures $\mathcal{CN}(0, v)$ on $\mathbb{C}$ (exact Lebesgue density, complex scaling, independent addition, second moments, exponential squared-modulus law, and equivalence with `TauCeti.Probability.properComplexGaussianMeasure`), the ambient backscatter channel (`AmBCChannel`) and ideal on-off keying (OOK) received signal distributions (Eqs. (1)–(2)), discrete-time STO window overlap, adjacent-symbol transition errors, and strict majority domination for $|\tau| > N / 2$ (Section II-A, Remark 1, Fig. 2), and the three-phase backscatter device frame with $L$ alternating `(0, 1)` pilot pairs producing the two-segment complex Gaussian pilot matrix law (Section III-A–B, Eqs. (3)–(6), Figs. 3–4).
  - **Maximum-likelihood STO estimation (`STOEstimation`)**: joint likelihood in product and exponential form with unit Lebesgue normalization (Eq. (7)), reduced log-likelihood (Eq. (8)), partial derivatives and strict global variance maximizers over $(0, \infty)^2$ (Eqs. (9)–(12)), concentrated profile log-likelihood and joint global optimality over candidate transition points (Eqs. (13)–(14), Algorithm 1), deterministic argmax transition and STO estimators over both `{2, ..., N_p - 1}` and `{1, ..., N_p - 1}`, exact inverse recovery under $2 |\tau| < N_p$, finite-sample MAE, strict global maximality of the population Kullback–Leibler contrast, and almost-sure exact recovery of the true transition index and $\tau$ as $L \to \infty$.
  - **STO compensation & detection thresholds (`SignalDetection`)**: timing compensation $y^{\mathrm{comp}}(n) = y^{\mathrm{STO}}(n - \hat{\tau})$ leaving residual offset $\varepsilon = \tau - \hat{\tau}$ (Eq. (15)), the energy test statistic $\Gamma = \sum |y(n)|^2$, exact `gammaMeasure` and two-Gamma convolution laws under residual timing mismatch, both the Gaussian-approximation energy-detection threshold $T^{\mathrm{ED}}$ (Eq. (16), characterized as the unique positive root of the Gaussian equal-density quadratic) and the exact Gamma maximum-likelihood / minimum-BER threshold $T^{\mathrm{ED}\ast}$, mean-separation bounds, and the punctured diagonal limit as $P_1 \to P_0$.
  - **Energy detection rule, BER, & end-to-end pipeline (`BERAnalysis`)**: the decision rule (Eq. (17)), closed-form false-alarm, miss, and equiprobable BER formulas in terms of `TauCeti.regularizedGamma`, strict global BER optimality of `edOptimalThreshold`, non-asymptotic stochastic monotonicity in mismatch count $m$, $N \to \infty$ vanishing ideal BER vs. uncompensated STO error floor above $1/4 - \delta$, fixed-$N$ high-contrast limit as $P_0 \to 0^+$, end-to-end convergence of the MLE-compensated energy detector BER to the ideal BER over the physical OOK model, and a joint Section IV complex-Gaussian benchmark witness ($L = N_p = 30$, $N = 50$, $\tau = \pm 10$).
- **Empirical / numerical material outside formal theorem scope**:
  - Monte Carlo simulation curves averaged over $10^5$ Rayleigh/complex-Gaussian channel trials in Section IV (Figs. 5–7), whose underlying analytical consistency, mismatch degradation, and asymptotic BER properties are proved rigorously.

## Section-to-Module Mapping

| Paper Section (`arXiv:2510.02981v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-2510.02981.lean` | Re-exports all four modules below |
| §II Eqs. (1)–(2), §II-A Remark 1 (Figs. 1–2), §III-A & §III-B Eqs. (3)–(6) (Figs. 3–4) | `Papers/arxiv-2510.02981/SystemModel.lean` | `circularComplexGaussian`, `AmBCChannel`, `idealReceivedSample`, `hasLaw_idealReceivedSample`, `transmittedSignal`, `stoWindowSample`, `majority_mismatch_of_half_lt_abs_sto_neg`, `bdPilotFrameBits`, `stoTransitionIndex`, `pilotWindowSampleSTO`, `pilotMatrixMeasure`, `hasLaw_pilotMatrixSTO` |
| §III-B Eqs. (7)–(14), Algorithm 1 (`table1`), & §IV MAE | `Papers/arxiv-2510.02981/STOEstimation.lean` | `pilotLikelihoodProd_eq_pilotLikelihood`, `integral_pilotLikelihood_eq_one`, `pilotReducedLogLikelihood_le_at_varianceMLE`, `varianceMLE1`, `varianceMLE2`, `profileLogLikelihood`, `pilotLikelihood_le_joint_paper`, `pilotLikelihood_le_joint_full`, `stoFromTransition_trueTransitionOfSTO`, `stoMAE`, `populationProfileContrast_lt_true`, `ae_eventually_fullMLEEstimator_ambc_eq` |
| §III-C Eqs. (15)–(16) | `Papers/arxiv-2510.02981/SignalDetection.lean` | `stoShiftedStream`, `stoCompensate`, `stoCompensate_exact`, `energyStatistic`, `hasLaw_energyStatistic_gammaMeasure`, `mixedEnergyLaw`, `hasLaw_energyStatistic_mismatched`, `edThreshold`, `edOptimalThreshold`, `edThreshold_iff_gaussianEqualDensity`, `gammaPDFReal_eq_iff_eq_edOptimalThreshold`, `tendsto_edThreshold_diag` |
| §III-C Eq. (17), §IV (Figs. 5–7), & End-to-End Integration | `Papers/arxiv-2510.02981/BERAnalysis.lean` | `edDecision`, `edIdealBER_eq_regularizedGamma`, `measureReal_edDecision_ne_eq_edIdealBER`, `edIdealBER_optimal`, `edAverageAdjacentBER_mono_of_le`, `tendsto_edIdealBER_edThreshold_atTop`, `eventually_edAverageAdjacentBER_ge_atTop`, `ae_eventually_compensated_ambc_ber_eq_edIdealBER`, `sectionIV_benchmark_witness`, `ambc_full_pipeline_benchmark` |

See `## Formalization Notes` for three minor statement discrepancies noted during formalization of `arXiv:2510.02981v1`.
