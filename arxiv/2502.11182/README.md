# Stacked Intelligent Metasurface-Based Transceiver Design for Near-Field Wideband Systems (`arXiv:2502.11182v1`)

Lean 4 formalization of Qingchao Li, Mohammed El-Hajjar, Chao Xu, Jiancheng An, Chau Yuen, and Lajos Hanzo, *"Stacked Intelligent Metasurface-Based Transceiver Design for Near-Field Wideband Systems"* (`arXiv:2502.11182v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Qingchao Li, Mohammed El-Hajjar, Chao Xu, Jiancheng An, Chau Yuen, and Lajos Hanzo, *"Stacked Intelligent Metasurface-Based Transceiver Design for Near-Field Wideband Systems"*, `arXiv:2502.11182v1`. Each item cites the exact compiled location in `arXiv:2502.11182v1` and points to the corresponding formal counterexample and adjusted formulation in `Papers/arxiv_2502_11182/`.

### 1. Zero-Spacing Inter-Layer Power Gain Normalization (Section II-B, eq. (4))

- **Compiled location**: Section II-B, eq. (4), together with Section IV Theorem 3 and Appendix B eq. (51).
- **Note**: Eq. (4) defines the inter-layer diffraction power gain
  $$\beta_{n_2, n_1}^{(l)} = \frac{1}{4\pi} \iint_{\mathcal{D}_{n_1}^{(l-1)}} \frac{d_l}{\left((x_{n_2}^{(l)} - x)^2 + (y_{n_2}^{(l)} - y)^2 + d_l^2\right)^{3/2}} \, \mathrm{d}x \, \mathrm{d}y,$$
  with prefactor $\frac{1}{4\pi}$ (full-sphere solid angle normalization), while Theorem 3 and Appendix B eq. (51) assert that $\lim_{d_l \to 0^+} \beta_{n_2, n_1}^{(l)} = \delta_{n_2, n_1}$ (unit diagonal limit). Because the solid angle subtended by an open planar rectangle containing $(x_{n_1}^{(l)}, y_{n_1}^{(l)})$ from height $d_l > 0$ approaches $2\pi$ (one hemisphere) as $d_l \to 0^+$, eq. (4) with prefactor $\frac{1}{4\pi}$ converges to $\frac{1}{2}\delta_{n_2, n_1}$, whereas the half-space Rayleigh–Sommerfeld normalization $\frac{1}{2\pi}$ yields $\delta_{n_2, n_1}$.
- **Formal verification**:
  - `tendsto_interLayerPowerGain_nhdsGT_zero` in `Papers/arxiv_2502_11182/SystemModel.lean` proves that eq. (4) with prefactor $\frac{1}{4\pi}$ converges to $\frac{1}{2}$ for $n_2 = n_1$ and $0$ for $n_2 \ne n_1$.
  - `tendsto_interLayerPowerGainHalfSpace_nhdsGT_zero` in `Papers/arxiv_2502_11182/SystemModel.lean` proves that the half-space normalized gain (`interLayerPowerGainHalfSpace`, prefactor $\frac{1}{2\pi}$) converges to $\delta_{n_2, n_1}$, restoring eq. (51) and Theorem 3.

### 2. Von Mises Phase-Error Variance Equality vs. Asymptotic (Section III Theorem 1 & Appendix A)

- **Compiled location**: Section III Theorem 1 (immediately following eq. (16)) and Appendix A (immediately following eq. (48)).
- **Note**: The text states that when the SIM phase tuning error follows the von Mises distribution $\widetilde{\theta}_n^{(l)} \sim \mathcal{VM}(0, \varpi_{\mathrm{p}})$, the phase-error variance satisfies $\sigma_{\mathrm{p}}^2 = \mathbb{E}[\widetilde{\theta}_n^{(l)2}] = \frac{1}{\varpi_{\mathrm{p}}}$ as an exact equality. While $\lim_{\varpi_{\mathrm{p}} \to +\infty} \varpi_{\mathrm{p}}\,\mathbb{E}[\widetilde{\theta}_n^{(l)2}] = 1$ holds asymptotically as $\varpi_{\mathrm{p}} \to +\infty$, exact equality $\mathbb{E}[\widetilde{\theta}_n^{(l)2}] = \frac{1}{\varpi_{\mathrm{p}}}$ fails at finite $\varpi_{\mathrm{p}} > 0$: since $\widetilde{\theta}_n^{(l)}$ is supported on $[-\pi, \pi]$, its second moment satisfies $\mathbb{E}[\widetilde{\theta}_n^{(l)2}] < \pi^2$ for every $\varpi_{\mathrm{p}} \ge 0$, which strictly violates $\mathbb{E}[\widetilde{\theta}_n^{(l)2}] = \frac{1}{\varpi_{\mathrm{p}}}$ for all $0 < \varpi_{\mathrm{p}} \le \frac{1}{\pi^2}$.
- **Formal verification**:
  - `integral_sq_vonMisesPhaseError_lt_pi_sq` in `Papers/arxiv_2502_11182/PhaseErrorModels.lean` proves $\mathbb{E}[\widetilde{\theta}^2] < \pi^2$ for all $\varpi_{\mathrm{p}} \ge 0$ (counterexample to exact equality to $\frac{1}{\varpi_{\mathrm{p}}}$ for $0 < \varpi_{\mathrm{p}} \le \frac{1}{\pi^2}$).
  - `tendsto_mul_integral_sq_vonMisesPhaseError_atTop` in `Papers/arxiv_2502_11182/PhaseErrorModels.lean` proves the exact asymptotic $\lim_{\varpi_{\mathrm{p}} \to +\infty} \varpi_{\mathrm{p}}\,\mathbb{E}[\widetilde{\theta}^2] = 1$.

### 3. Omission of $\xi^{2(L+1)}$ in Average User Spectral Efficiency (Section IV, eq. (43))

- **Compiled location**: Section IV, eq. (43).
- **Note**: Substituting the mean channel $\overline{\mathbf{h}}_u^{(k)} = \xi^{L+1}\mathbf{F}_k^{(0)\mathrm{H}}\overline{\mathbf{A}}^{(k)\mathrm{H}}\mathbf{g}_u^{(k)}$ (Theorem 1, eq. (14)) into the achieved MMSE spectral efficiency formula eq. (39) produces a numerator factor $\xi^{2(L+1)}\rho_u^{(k)}$:
  $$R_u = \frac{1}{K}\sum_{k=1}^K \log_2\!\left(1 + \xi^{2(L+1)}\rho_u^{(k)}\mathbf{g}_u^{(k)\mathrm{H}}\overline{\mathbf{A}}^{(k)}\mathbf{S}^{(k)}\left(\mathbf{Q}_u^{(k)} + \sigma_w^2\mathbf{I}_M\right)^{-1}\mathbf{S}^{(k)\mathrm{H}}\overline{\mathbf{A}}^{(k)\mathrm{H}}\mathbf{g}_u^{(k)}\right).$$
  Eq. (43) omits the factor $\xi^{2(L+1)}$ in the numerator (while retaining $\xi^{2(L+1)}$ inside $\mathbf{Q}_u^{(k)}$), which is inconsistent with eq. (39) whenever $\xi^2 < 1$ and $\rho_u^{(k)} > 0$, $\mathbf{S}^{(k)\mathrm{H}}\overline{\mathbf{h}}_u^{(k)} \ne \mathbf{0}$.
- **Formal verification**:
  - `avgUserSpectralEfficiency_eq` in `Papers/arxiv_2502_11182/PerformanceAnalysis.lean` proves the exact identity with $\xi^{2(L+1)}$ present.
  - `counterexample_eq30_omits_xi_sq` in `Papers/arxiv_2502_11182/PerformanceAnalysis.lean` constructs an explicit concrete instance ($K = 1, U = 1, L = 0, N = 1, M = 1, \xi = 1/2, \rho = 1, \sigma_w^2 = 3/4$) where `avgUserSpectralEfficiency` equals $\log_2(7/6) < \log_2(5/3) = \text{avgUserSpectralEfficiencyLiteral}$.

### 4. Non-Monotonicity of Algorithm 1 Rank-1 Update in the Multi-User Regime (Section III-A, eqs. (31)–(34) & Algorithm 1)

- **Compiled location**: Section III-A, eqs. (31)–(34) and Algorithm 1.
- **Note**: In Algorithm 1, updating layer $l$ replaces the diagonal phase-shift matrix $\overline{\mathbf{\Theta}}^{(l)}$ with $\mathrm{diag}(\mathbf{e}_1^{\mathrm{H}}/\|\mathbf{e}_1\|)$, where $\mathbf{e}_1$ is the principal eigenvector of the Hermitian matrix $\mathbf{Z}_{\mathrm{c}}^{(l)\mathrm{H}}\mathbf{Z}_{\mathrm{c}}^{(l)}$. While this step maximizes the relaxed quadratic form $\mathbf{x}^{\mathrm{H}}\mathbf{Z}_{\mathrm{c}}^{(l)\mathrm{H}}\mathbf{Z}_{\mathrm{c}}^{(l)}\mathbf{x}$ over unit-norm vectors $\mathbf{x} \in \mathbb{C}^N$, projecting onto the unit-modulus torus $|\theta_n^{(l)}| = 1$ via entrywise normalization does not necessarily preserve or increase the objective $\sum_{u=1}^U \|\ddot{\mathbf{h}}_{\mathrm{c},u}^{(l)\mathrm{H}}\mathbf{Diag}(\boldsymbol{\theta})\ddot{\mathbf{v}}_{\mathrm{c},u}^{(l)}\|^2$ in the multi-user case ($U \ge 2$) when $\mathrm{rank}(\mathbf{Z}_{\mathrm{c}}^{(l)}) \ge 2$, nor is entrywise phase normalization defined where $e_{1,n} = 0$.
- **Formal verification**:
  - `singleUser_phaseAlign_optimal`, `sumPathGain_alg1SingleUserSweep_mono`, and `tendsto_sumPathGain_alg1SingleUserSweep` in `Papers/arxiv_2502_11182/HolographicOptimization.lean` prove exact global layer optimality, monotone objective ascent, and convergence in the rank-1 ($U = 1, M = 1$) case.
  - `counterexample_multiuser_rank1_nonmono` in `Papers/arxiv_2502_11182/HolographicOptimization.lean` constructs an explicit rank-2 two-user instance ($U = 2, N = 3$, with $\boldsymbol{\mu} = (-1, 1, 6)^{\mathrm{T}}$) where entrywise phase projection of a principal eigenvector strictly decreases the objective from $36$ to $32$.

### 5. Active-Set Positivity Condition in Iterative Waterfilling (Section III-B, eqs. (40)–(42))

- **Compiled location**: Section III-B, eqs. (40)–(42).
- **Note**: Eq. (40) writes the user power sharing ratio on subcarrier $k$ as $p_u^{(t)} = \left[\varrho^{(t-1)} - \frac{1}{g_u^{(k)}}\right]^+$ and eq. (42) substitutes $\varrho^{(t-1)} = \frac{1}{U}\left(1 + \sum_{u=1}^U \frac{1}{g_u^{(k)}}\right)$ directly into eq. (40) over all $U$ users. Eq. (42) satisfies the power constraint $\sum_{u=1}^U p_u^{(t)} = 1$ if and only if all $U$ users are active at the water level ($\frac{1}{g_u^{(k)}} < \varrho^{(t-1)}$ for every $u \in \{1, \dots, U\}$); when some user satisfies $\frac{1}{g_u^{(k)}} \ge \varrho^{(t-1)}$, the closed-form formula eq. (42) yields $\sum_{u=1}^U \left[\varrho^{(t-1)} - \frac{1}{g_u^{(k)}}\right]^+ > 1$, violating $\sum_{u=1}^U p_u^{(t)} = 1$.
- **Formal verification**:
  - `sum_iterWaterfillingStep_eq_one_of_pos`, `one_lt_sum_iterWaterfillingStep_of_exists_lt`, and `iterWaterfillingStep_isMaxOn_sumRate` in `Papers/arxiv_2502_11182/DigitalBeamforming.lean` prove exact unit-sum normalization and KKT optimality under the active-set positivity condition, prove strict budget violation ($\sum_{u=1}^U p_u^{(t)} > 1$) whenever any user lies below the water level, and link the general multi-user solution to `Optimization.waterfillingAlloc`.

### 6. Exponent Sign in Zero-Spacing Cascaded Beamformer & Typographical Slips (eqs. (12), (45), (46), (52))

- **Compiled location**: Section III eq. (12), Section IV eqs. (45)–(46), and Appendix B eq. (52).
- **Note**:
  1. In Section IV eq. (46) and Appendix B eq. (52), the diagonal entries of $\mathbf{\Xi}_k$ are printed with an overall minus sign outside the parenthesis:
     $$\exp\!\left(-\jmath\left(\overline{\theta}_n^{(0)} + \sum_{l=1}^L \left(\overline{\theta}_n^{(l)} - \frac{2\pi}{\lambda_k}\left\|\mathbf{p}_n^{(l)} - \mathbf{p}_n^{(l-1)}\right\|\right)\right)\right).$$
     Because each phase-shift matrix $\overline{\mathbf{\Theta}}^{(l)}$ carries $+\jmath\overline{\theta}_n^{(l)}$ (eq. (5)) while each inter-layer diffraction coefficient $f_{n,n}^{(l,k)}$ carries $-\jmath\frac{2\pi}{\lambda_k}\|\mathbf{p}_n^{(l)} - \mathbf{p}_n^{(l-1)}\|$ (eq. (3)), the exact product $\overline{\mathbf{\Theta}}^{(L)}\mathbf{F}_k^{(L)}\cdots\overline{\mathbf{\Theta}}^{(0)}$ has $+\jmath$ outside the parenthesis:
     $$\exp\!\left(+\jmath\left(\overline{\theta}_n^{(0)} + \sum_{l=1}^L \left(\overline{\theta}_n^{(l)} - \frac{2\pi}{\lambda_k}\left\|\mathbf{p}_n^{(l)} - \mathbf{p}_n^{(l-1)}\right\|\right)\right)\right).$$
  2. In Section III eq. (12), the inter-user interference sum writes $\sqrt{\rho_u^{(k)}}$ instead of $\sqrt{\rho_{u'}^{(k)}}$.
  3. In Section IV eq. (45), the second term inside $\mathbf{Q}_{k,u}$ is printed as $\mathbf{g}_{u'}^{(k)}\mathbf{g}_{u'}$ without the Hermitian transpose $^{\mathrm{H}}$ on the second factor.
- **Formal verification**:
  - `appendixB_diagChannelProduct`, `appendixB_beamformer`, `appendixB_mean`, `appendixB_cov`, and `theorem3_zeroSpacing_rate` in `Papers/arxiv_2502_11182/ZeroSpacingLimit.lean` prove the exact zero-spacing limit with the $+\jmath$ sign in $\mathbf{\Xi}_k$ and Hermitian transpose $\mathbf{g}_{u'}^{(k)\mathrm{H}}$ in $\mathbf{Q}_{k,u}$, and `receivedSignal_decomp` in `Papers/arxiv_2502_11182/DigitalBeamforming.lean` proves the four-term decomposition of eq. (12) with $\sqrt{\rho_{u'}^{(k)}}$.

## Source & Attribution

- **Title**: *Stacked Intelligent Metasurface-Based Transceiver Design for Near-Field Wideband Systems*
- **Author(s)**: Qingchao Li, Mohammed El-Hajjar, Chao Xu, Jiancheng An, Chau Yuen, Lajos Hanzo
- **Copyright**: Copyright © 2025 Qingchao Li, Mohammed El-Hajjar, Chao Xu, Jiancheng An, Chau Yuen, Lajos Hanzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11182 (`arXiv:2502.11182v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2502_11182` and are re-exported by [`Papers/arxiv_2502_11182.lean`](Papers/arxiv_2502_11182/):

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`SystemModel.lean`](Papers/arxiv_2502_11182/SystemModel.lean) | Section II-A–II-C, III | Subcarrier frequencies/wavelengths (Section II-A–II-B), 3D SIM geometry `SimGeometry`, exact rectangular-aperture Rayleigh–Sommerfeld solid angle & zero-spacing limits (eqs. (2)–(6)), cascaded holographic beamformer (eq. (7)), near-field user channel (eq. (8)), mutual coupling matrix (eq. (13)). |
| [`PhaseErrorModels.lean`](Papers/arxiv_2502_11182/PhaseErrorModels.lean) | Section II-B, Appendix A | Uniform and von Mises phase-error probability measures (`TauCeti.Probability.uniformMeasure`, `TauCeti.Probability.vonMisesAngleMeasure`), characteristic functions $\xi = \mathbb{E}[e^{j\tilde{\theta}}]$, second moments, and eqs. (47)–(48). |
| [`ChannelStatistics.lean`](Papers/arxiv_2502_11182/ChannelStatistics.lean) | Section III, Theorem 1 | Baseband channel vector $\mathbf{h}_u^{(k)}$ (eq. (9)), backward layer noise covariance recursion $\mathbf{\Phi}_k^{(l)}$ (Theorem 1, following eq. (16)), and proof of the mean channel $\overline{\mathbf{h}}_u^{(k)}$ (Theorem 1, eq. (14)). |
| [`ChannelCovarianceProof.lean`](Papers/arxiv_2502_11182/ChannelCovarianceProof.lean) | Theorem 1, Appendix A | Second-moment induction (Appendix A), covariance matrix $\mathbf{C}_u^{(k)}$ proof (Theorem 1, eq. (15)), uniform/von Mises instantiations, and i.i.d. product phase-error law. |
| [`HolographicOptimization.lean`](Papers/arxiv_2502_11182/HolographicOptimization.lean) | Section III-A | Problems P1/P2a/P2b/P3a/P3b (eqs. (19)–(34)), Algorithm 1 layer-by-layer optimization, rank-1 coherent phase-alignment optimality, monotone ascent & convergence, and multi-user rank-1 non-monotonicity counterexample. |
| [`DigitalBeamforming.lean`](Papers/arxiv_2502_11182/DigitalBeamforming.lean) | Section III-B | Multi-user wideband SINR and spectral efficiency (eqs. (17)–(18)), MMSE digital precoder optimality via generalized Rayleigh quotient (eqs. (35)–(39)), and iterative waterfilling (eqs. (40)–(42)) connected to `Optimization.waterfillingAlloc`. |
| [`PerformanceAnalysis.lean`](Papers/arxiv_2502_11182/PerformanceAnalysis.lean) | Section IV | Average spectral efficiency $R_u$ (eq. (43)) and $\xi^{2(L+1)}$ omission counterexample, Theorem 2 high-SNR saturation limit (eq. (44)), Remark 1, and intended-domain multi-user near-field witness. |
| [`ZeroSpacingLimit.lean`](Papers/arxiv_2502_11182/ZeroSpacingLimit.lean) | Section IV, Appendix B | Appendix B diagonal product $\mathbf{\Xi}_k$, mean, and covariance limits (eqs. (51)–(54)), Theorem 3 zero-spacing rate limit (eqs. (45)–(46)) and topological convergence as $d_l \to 0^+$, and Remark 2 phase non-uniqueness & layer-count degradation. |

## Key Theorem Correspondence

- **Theorem 1 (eqs. (14)–(16), Appendix A)**:
  - Mean channel eq. (14): `theorem1_mean`, `theorem1_row_mean` (`ChannelStatistics.lean`)
  - Layer noise recursion (Theorem 1, following eq. (16)): `channelNoiseMatrix_last`, `channelNoiseMatrix_step`, `channelNoiseMatrix_posSemidef` (`ChannelStatistics.lean`)
  - Covariance matrix eq. (15): `theorem1_secondMoment`, `theorem1_covariance`, `theorem1_uniform_covariance`, `theorem1_vonMises_covariance` (`ChannelCovarianceProof.lean`)
- **Section III-A Holographic Beamformer Optimization (Problems P1–P3b, Algorithm 1)**:
  - Equivalence P3a $\leftrightarrow$ P3b (eqs. (31)–(34)): `prob3a_eq_prob3b` (`HolographicOptimization.lean`)
  - Single-user layer phase-alignment optimality & Algorithm 1 convergence: `singleUser_phaseAlign_optimal`, `sumPathGain_alg1SingleUserSweep_mono`, `tendsto_sumPathGain_alg1SingleUserSweep` (`HolographicOptimization.lean`)
  - Multi-user rank-1 counterexample: `counterexample_multiuser_rank1_nonmono` (`HolographicOptimization.lean`)
- **Section III-B Digital Precoding & Power Allocation (Problem P4)**:
  - MMSE digital precoder optimality (eqs. (38)–(39)): `mmsePrecoder_sinr_eq`, `generalizedRayleighQuotient_le`, `mmsePrecoder_optimal` (`DigitalBeamforming.lean`)
  - Iterative waterfilling (eqs. (40)–(42)): `iterWaterfillingStep_eq_waterfillingAlloc`, `sum_iterWaterfillingStep_eq_one_of_pos`, `iterWaterfillingStep_isMaxOn_sumRate` (`DigitalBeamforming.lean`)
- **Section IV Performance Analysis (Theorems 2–3, Remarks 1–2, Appendix B)**:
  - Average spectral efficiency (eq. (43)): `avgUserSpectralEfficiency_eq`, `counterexample_eq30_omits_xi_sq` (`PerformanceAnalysis.lean`)
  - Theorem 2 high-SNR saturation limit (eq. (44)) & Remark 1: `theorem2_highSNR_limit`, `remark1_highSNR_ceiling` (`PerformanceAnalysis.lean`)
  - Theorem 3 zero-spacing limit (eqs. (45)–(46), Appendix B eqs. (51)–(54)) & Remark 2: `appendixB_beamformer`, `appendixB_mean`, `appendixB_cov`, `theorem3_zeroSpacing_rate`, `tendsto_sumRate_zeroSpacing`, `remark2_phase_nonuniqueness`, `remark2_layer_degradation` (`ZeroSpacingLimit.lean`)

## Scope

- **Coverage**: All mathematical definitions, propositions, theorems, remarks, algorithms, and appendices in `arXiv:2502.11182v1` (Sections II–IV and Appendices A–B) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section V consists solely of empirical Monte Carlo simulation plots illustrating the analytical formulas and is outside the scope of mathematical theorem formalization.
- **Formalization notes**: Six mathematical discrepancies in `arXiv:2502.11182v1` (the $\frac{1}{4\pi}$ vs. $\frac{1}{2\pi}$ zero-spacing normalization in eq. (4), the exact vs. asymptotic $\frac{1}{\varpi_{\mathrm{p}}}$ von Mises variance in Theorem 1 / Appendix A, the omitted $\xi^{2(L+1)}$ factor in eq. (43), multi-user rank-1 non-monotonicity in Algorithm 1, the active-set positivity condition for eqs. (40)–(42), and the outer $+\jmath$ exponent sign in eqs. (46)/(52)) are documented with formal counterexamples and repairs in `## Formalization Notes`.
