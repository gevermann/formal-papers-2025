# Spectral Efficiency Expression for the Non-Linear Schrödinger Channel in the Low Noise Limit Using Scattering Data

Lean 4 formalization of Pavlos Kazakopoulos and Aris L. Moustakas, *"Spectral Efficiency Expression for the Non-Linear Schrödinger Channel in the Low Noise Limit Using Scattering Data"*, `arXiv:2502.17702v1` (`Phys. Rev. E 113, 014112, 2026`). All declarations live in `namespace Papers.arxiv_2502_17702` and all theorems are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Spectral Efficiency Expression for the Non-Linear Schrödinger Channel in the Low Noise Limit Using Scattering Data*
- **Author(s)**: Pavlos Kazakopoulos, Aris L. Moustakas
- **Copyright**: Copyright © 2025 Pavlos Kazakopoulos, Aris L. Moustakas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.17702 (`arXiv:2502.17702v1`); DOI: https://doi.org/10.1103/f58x-rkmh; Phys. Rev. E 113, 014112, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The analytical developments of Sections 2–6 and Appendices A–B of `arXiv:2502.17702v1` are formalized under standard Lean axioms without additional axioms:

- **Formalized**: NLSE PDE rescaling and physical scales, bandlimited sinc kernel, inverse localization length asymptotics, Table 1 parameters, continuous and discrete Ablowitz–Ladik Zakharov–Shabat symmetries, Wronskian first-order perturbation, spectral derivative equation, 1-soliton exact solution and $L^2$ energy, Appendix A white-noise covariance integrals (with finite-mode and full-$L^2(\mathbb{R}; \mathbb{C})$ proper complex Gaussian witnesses), block-shear Gordon–Haus covariance and Schur-complement determinant factorizations, Section 6 non-propagating span reduction, canonical coordinate invariance of mutual information and differential entropy, conjugate-augmented Gaussian differential entropy, permutation-orbit mutual-information bounds (Appendix B) and low-noise asymptotic squeeze, complex Hermitian Minkowski and matrix-Jensen inequalities, multivariate Gaussian maximum-entropy theorem, Shannon upper bound, Gaussian-input lower bound, single-amplifier invariance, unbounded power growth without Gordon–Haus coupling, and high-power Gordon–Haus collapse ($\mathrm{SE}(P) + \log_2 P \to \mathrm{const}$ and $\mathrm{SE}(P) \to -\infty$).
- **Out of scope**: Numerical symplectic modified Ablowitz–Ladik integrations producing Figures 1–2 (Section 6) and the cited external white-Gaussian Zakharov–Shabat eigenvalue density $N = BT / 2$ from Kazakopoulos and Moustakas (2008).

Six minor algebraic/prefactor discrepancies found during formalization of `arXiv:2502.17702v1` are documented in [Formalization Notes](#formalization-notes) with compiling counterexamples and repaired theorems in [Errata.lean](Papers/arxiv_2502_17702/Errata.lean).

## Module Map

| Source Section | Module | Key Declarations |
| :--- | :--- | :--- |
| Secs. 2.1, 5, 6 (Table 1) | [ChannelModel.lean](Papers/arxiv_2502_17702/ChannelModel.lean) | `nlseResidual_rescaledField`, `canonical_scaling_satisfies`, `mul_canonicalRescaledAmpDist_eq`, `bandlimitedDelta`, `invLocLength`, `tendsto_invLocLength_sub_atTop`, `table1Beta2`–`table1Attenuation` |
| Secs. 2.2–2.3, 5, 6 | [ZakharovShabat.lean](Papers/arxiv_2502_17702/ZakharovShabat.lean) | `IsZSEigenpair`, `IsZSEigenpair.conj`, `IsZSEigenDeriv`, `zs_firstOrder_dlam_eq`, `oneSolitonPotential`, `isZSEigenpair_oneSoliton`, `isDiscreteALEigen_neg_z_iff`, `discreteAL_dof_count`, `soliton_count_le_of_energy_bound`, `measurePreserving_withDensity_exp_neg_mul_of_invariant` |
| Secs. 3, 6, Appendix A | [CovarianceStructure.lean](Papers/arxiv_2502_17702/CovarianceStructure.lean) | `IsProperWhiteNoiseCov`, `exists_isProperWhiteNoiseCov`, `covLambda1`–`covLambdaMu2`, `covLambda_oneSoliton_witness`, `ampCov_eq_fromBlocks`, `det_ampCov_of_jacobian_dof`, `totalCov_eq_conj`, `noPropTotalCov_eq_conj_reduced`, `det_noPropReducedCov_schur`, `noPropReducedCov_channel_nonvacuity` |
| Sec. 4, Appendix B | [PermutationChannel.lean](Papers/arxiv_2502_17702/PermutationChannel.lean) | `mutualInfo_map_equiv`, `multivariateDiffEntropy_eq_gaussianNoiseEntropyBits`, `mutualInfo_orderedJointMeasure_eq`, `mutualInfo_orbitJointMeasure_eq`, `orbitChannel_mutualInfo_le_ordered`, `mutualInfo_lower_bound_of_noisyHamiltonian`, `twoSolitonOrbitWitness`, `lowNoise_mutualInfo_squeeze` |
| Secs. 4.1–4.2, 5, 6 | [SpectralEfficiencyBounds.lean](Papers/arxiv_2502_17702/SpectralEfficiencyBounds.lean) | `minkowski_totalCov_bound`, `gaussianNoiseEntropyBits_totalCov_ge`, `gaussianMaxEntropy_of_secondMoment_le`, `shannon_spectralEfficiency_upper_bound`, `integral_complex_re_det_rpow_le`, `gaussianLowerBound_se_le`, `solSpectralEfficiency_noPropTotalCov_one`, `tendsto_solSpectralEfficiency_noGHMeanCov_atTop`, `tendsto_solSpectralEfficiency_noPropTotalCov_add_logb_atTop`, `tendsto_solSpectralEfficiency_noPropTotalCov_atBot` |
| Compiled discrepancies | [Errata.lean](Papers/arxiv_2502_17702/Errata.lean) | `erratum_minkowski_exponent`, `erratum_schur_transpose_vs_conjTranspose`, `erratum_gaussianLowerBound_half`, `erratum_table1_rescaledAmpDist_factor_two`, `erratum_covRho2_stray_conj`, `erratum_noiseVariance_dB_vs_Np` |

## Verification

Build and check the umbrella module with Lake:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2502_17702
```

## Formalization Notes

All discrepancies below refer to the compiled text of `nlse_cap_sub_18_02_25.tex` (`arXiv:2502.17702v1`, prior to `\end{document}`). Each item has a compiling witness counterexample on genuine positive-definite/square-integrable carriers paired with its sharp repaired theorem in [Errata.lean](Papers/arxiv_2502_17702/Errata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Dimensional Exponent in $\det(\mathcal{S}_k)$ and Minkowski Inequality (Eq. (23) and Eq. (45))

- **Source location (`arXiv:2502.17702v1`)**: `nlse_cap_sub_18_02_25.tex`, Eq. (23) (line 334) and Section 4.1, Eq. (45) (lines 515–520).
- **Discrepancy**: Because the signal has $M$ complex ($2M$ real) degrees of freedom, the conjugate-augmented scattering covariance matrices $\mathcal{S}_k = \epsilon^2 \mathcal{M}^k$ and $\mathcal{S} = \sum_{k=1}^K \mathcal{S}_k$ have size $2M \times 2M$. With $|\det J_k| = 1$, $\det(\mathcal{S}_k) = (\epsilon^2)^{2M} = \epsilon^{4M}$, rather than $\epsilon^{2M}$ written in Eq. (23) (line 334). Correspondingly, the Minkowski determinant inequality applies with exponent $1/(2M)$ rather than $1/M$ in Eq. (45):
  $$\det(\mathcal{S})^{1/(2M)} = \det\!\left(\sum_{k=1}^K \mathcal{S}_k\right)^{1/(2M)} \ge \sum_{k=1}^K \det(\mathcal{S}_k)^{1/(2M)} = K \epsilon^2.$$
  For $\epsilon \notin \{0, \pm 1\}$ and $M > 0$, using exponent $1/M$ gives $\sum_{k=1}^K \det(\mathcal{S}_k)^{1/M} = K \epsilon^4 \ne K \epsilon^2$, and $\det(\mathcal{S})^{1/M}$ can even be strictly smaller than $K \epsilon^2$. Because Eq. (42) (line 492) writes $h_G(\mathcal{S}) = \frac{1}{2} \log_2 \det(\mathcal{S}) + M \log_2(\pi e)$, the repaired $1/(2M)$ exponent still yields $\frac{1}{2M}\log_2 \det(\mathcal{S}) \ge \log_2(K \epsilon^2)$ and preserves Eq. (47).
- **Lean witness & repair**: `erratum_minkowski_exponent` ([Errata.lean](Papers/arxiv_2502_17702/Errata.lean)), `det_ampCov_of_jacobian_dof` and `det_ampCov_factor_two_ne` ([CovarianceStructure.lean](Papers/arxiv_2502_17702/CovarianceStructure.lean)), and `minkowski_totalCov_bound` and `minkowski_totalCov_erratum_ne` ([SpectralEfficiencyBounds.lean](Papers/arxiv_2502_17702/SpectralEfficiencyBounds.lean)).

### 2. Transpose vs. Conjugate Transpose in the Schur Block $\mathcal{X}^k$ (Eq. (27))

- **Source location (`arXiv:2502.17702v1`)**: `nlse_cap_sub_18_02_25.tex`, Section 3.2, Eq. (27) (lines 373–400).
- **Discrepancy**: Expanding $\mathcal{M}^k = \mathcal{S}_{\mathrm{shear}}(\mathcal{D}^k) \mathcal{M}^{0k} \mathcal{S}_{\mathrm{shear}}(\mathcal{D}^k)^\dagger$ as a Hermitian block matrix requires subtracting the Hermitian product $\mathcal{B}_{21} [\mathcal{M}^{0k}_{\lambda\lambda}]^{-1} \mathcal{B}_{21}^\dagger$, where $\mathcal{B}_{21} = [(\mathcal{M}^{0k}_{\lambda\mu})^T,\, (\mathcal{M}^{0k}_{\lambda\rho})^T]^T$. Line 400 in Eq. (27) writes the ordinary transpose $(\cdot)^T$ instead of the conjugate transpose $(\cdot)^\dagger$, which in general fails to make $\mathcal{X}^k$ Hermitian and breaks $\mathcal{M}^k = \mathcal{S}_{\mathrm{shear}} \mathcal{M}^{0k} \mathcal{S}_{\mathrm{shear}}^\dagger$ whenever $\mathcal{B}_{21}$ has non-real entries.
- **Lean witness & repair**: `erratum_schur_transpose_vs_conjTranspose` ([Errata.lean](Papers/arxiv_2502_17702/Errata.lean)), `ampCov_eq_fromBlocks` and `det_ampCov_eq_schur` ([CovarianceStructure.lean](Papers/arxiv_2502_17702/CovarianceStructure.lean)).

### 3. Spurious Factor $1/2$ in the Gaussian-Input Lower Bound (Eq. (49))

- **Source location (`arXiv:2502.17702v1`)**: `nlse_cap_sub_18_02_25.tex`, Section 4.2, Eq. (49) (lines 550–554).
- **Discrepancy**: With $h(U_{\mathrm{gauss}}) = M \log_2(\pi e)$, $h_G(\mathbb{E}[\mathcal{S}]) = \frac{1}{2}\log_2 \det(\mathbb{E}[\mathcal{S}]) + M \log_2(\pi e)$, $\epsilon^2 = \sigma^2 B / P$, and $\mathbb{E}[\mathcal{S}] = K \epsilon^2 \left(\frac{1}{K}\sum_{k=1}^K \mathbb{E}[\mathcal{M}^k]\right)$ of size $2M \times 2M$, dividing $h(U_{\mathrm{gauss}}) - h_G(\mathbb{E}[\mathcal{S}])$ by $M = BT$ gives
  $$\frac{1}{M}\big(h(U_{\mathrm{gauss}}) - h_G(\mathbb{E}[\mathcal{S}])\big) = \log_2\!\left(\frac{P}{K B \sigma^2}\right) - \frac{1}{2M} \log_2 \det\!\left(\frac{1}{K}\sum_{k=1}^K \mathbb{E}[\mathcal{M}^k]\right).$$
  Eq. (49) (line 553) places a spurious prefactor $1/2$ on the leading linear term $\log_2(P/(KB\sigma^2))$, matching neither the Section 4.1 linear limit $\log_2(P/(KB\sigma^2))$ nor the Section 6 expression $\mathrm{SE} \approx \log_2(\mathrm{SNR})$ (where also $2M = 4N$ in the pure-soliton case gives $1/(4N)$).
- **Lean witness & repair**: `erratum_gaussianLowerBound_half` ([Errata.lean](Papers/arxiv_2502_17702/Errata.lean)), `gaussianLowerBound_se_le` and `gaussianLowerBound_erratum_ne` ([SpectralEfficiencyBounds.lean](Papers/arxiv_2502_17702/SpectralEfficiencyBounds.lean)).

### 4. Omitted Factor $1/2$ in $K L_s$ and High-Power Asymptotic Prefactor (Line 678 and Eq. (56))

- **Source location (`arXiv:2502.17702v1`)**: `nlse_cap_sub_18_02_25.tex`, Section 6.1, Eq. (56) (lines 678–683), compared with Section 2.1 (lines 166 and 194).
- **Discrepancy**: From $\ell^{-1} = \gamma R / 2$ (line 166) and $D = P / (R B t_s) = 1$ with $\beta_2 / (2 t_s^2) = \gamma R / 2$, one gets $R = \gamma P^2 / (\beta_2 B^2)$ and $\ell^{-1} = (\gamma P)^2 / (2 \beta_2 B^2)$, so $K L_s = K L / \ell = K L (\gamma P)^2 / (2 \beta_2 B^2)$. Line 678 and Eq. (56) omit the denominator factor $2$, writing $K L_s = K L (\gamma P)^2 / (\beta_2 B^2)$. Including the exact factor $2$ yields the high-power asymptotic constant $\log_2\!\left(\frac{2\beta_2 B^2}{K \sigma^2 B L \gamma^2}\right)$ (together with the Gordon–Haus sample-variance and determinant terms).
- **Lean witness & repair**: `erratum_table1_rescaledAmpDist_factor_two` ([Errata.lean](Papers/arxiv_2502_17702/Errata.lean)), `mul_canonicalRescaledAmpDist_eq` and `canonicalRescaledAmpDist_factor_two_ne` ([ChannelModel.lean](Papers/arxiv_2502_17702/ChannelModel.lean)), and `tendsto_solSpectralEfficiency_noPropTotalCov_add_logb_atTop` ([SpectralEfficiencyBounds.lean](Papers/arxiv_2502_17702/SpectralEfficiencyBounds.lean)).

### 5. Stray Complex Conjugate in $\mathcal{M}^{0k}_{\rho 2,\xi\xi'}$ (Appendix A, Line 760)

- **Source location (`arXiv:2502.17702v1`)**: `nlse_cap_sub_18_02_25.tex`, Appendix A, line 760.
- **Discrepancy**: Computing $\mathbb{E}[\delta\rho^0_\xi \delta\rho^0_{\xi'}]$ from Eq. (13) using $\mathbb{E}[w_k(t) w_k^*(t')] = \epsilon^2 \delta(t - t')$ and $\mathbb{E}[w_k(t) w_k(t')] = 0$ yields
  $$\mathcal{M}^{0k}_{\rho 2, \xi\xi'} = \int \frac{\phi_{2\xi,k}(t)^2 \phi_{1\xi',k}(t)^2 + \phi_{1\xi,k}(t)^2 \phi_{2\xi',k}(t)^2}{a^2(\xi) a^2(\xi')} \, dt.$$
  Line 760 writes $\phi_{2\xi',k}^*(t)^2$ with a stray conjugate on the second term in the numerator.
- **Lean witness & repair**: `erratum_covRho2_stray_conj` ([Errata.lean](Papers/arxiv_2502_17702/Errata.lean)), `covRho2` and `covRho2_erratum_ne` ([CovarianceStructure.lean](Papers/arxiv_2502_17702/CovarianceStructure.lean)).

### 6. Attenuation-Unit Formula Mismatch Between Section 2.1 and Table 1 (Line 159 vs. Line 616)

- **Source location (`arXiv:2502.17702v1`)**: `nlse_cap_sub_18_02_25.tex`, Section 2.1 (line 159) and Section 6 (`tab:parameters`, lines 614–616).
- **Discrepancy**: Line 159 specifies $\sigma^2 = n_{sp} E_{ph}(g - 1)$ with $\log_{10} g = 0.1\,\alpha_{loss} L$, giving $g = 10^{0.1\,\alpha_{loss} L}$ for $\alpha_{loss}$ in dB/km, whereas Table 1 (lines 614–616) gives $\alpha_{loss} = 0.2\,\mathrm{dB/km}$ alongside $\sigma^2 = n_{sp} E_{ph}(e^{\alpha_{loss} L} - 1)$ (which treats $\alpha_{loss}$ as a Nepers/km coefficient without converting $\mathrm{dB/km} \to \mathrm{Np/km}$). Evaluated directly at Table 1's $\alpha_{loss} = 0.2$ and $L = 100$, the two formulas differ strictly ($10^{2} - 1 = 99 < e^{20} - 1$).
- **Lean witness**: `erratum_noiseVariance_dB_vs_Np` ([Errata.lean](Papers/arxiv_2502_17702/Errata.lean)), `noiseVarianceFromLoss` and `noiseVarianceExp` ([ChannelModel.lean](Papers/arxiv_2502_17702/ChannelModel.lean)).
