# Self-Similar Bridge between Regular and Critical Regions (`arXiv:2503.23386v1`)

Lean 4 (`v4.36.0`) formalization of **V. I. Yukalov, E. P. Yukalova, and D. Sornette**, *"Self-Similar Bridge between Regular and Critical Regions"*, [`arXiv:2503.23386v1`](https://arxiv.org/abs/2503.23386) (*Physics* 7 (2025) 9).

## Formalization Notes

The notes below record the statement and typographical discrepancies identified while formalizing **V. I. Yukalov, E. P. Yukalova, and D. Sornette**, *"Self-Similar Bridge between Regular and Critical Regions"*, [`arXiv:2503.23386v1`](https://arxiv.org/abs/2503.23386) (`self_sim_bridge_Arxiv.tex`, lines 1–1849). Each mathematical discrepancy is accompanied by a compiling Lean counterexample and a proved amended statement.

---

### 1. Missing Critical-Point Scale Factor `x_c ^ α` in Equations `\label{A7}` and `\label{B5}`

- **Source location (`arXiv:2503.23386v1`)**: Section 2, Equations `\label{A5}`–`\label{A7}` (`self_sim_bridge_Arxiv.tex`, lines 296–310), and Section 3, Equation `\label{B5}` (`self_sim_bridge_Arxiv.tex`, lines 446–449).
- **Note**: Given the factor approximant
  $$f_k^*(x) = a_0 \prod_{j=1}^{N_k} (1 + A_j x)^{n_j}$$
  with $A_m = \min_j A_j < 0$, $n_m < 0$, $x_c = |A_m|^{-1}$, and $\alpha = |n_m| = -n_m$, factoring out $|A_m| = x_c^{-1}$ from $1 + A_m x = |A_m|(x_c - x)$ gives
  $$(1 + A_m x)^{n_m} = \left(x_c^{-1}(x_c - x)\right)^{-\alpha} = x_c^{\alpha} (x_c - x)^{-\alpha}.$$
  Consequently, as $x \to x_c^-$, $(x_c - x)^{\alpha} f_k^*(x)$ converges to
  $$C_k = a_0 x_c^{\alpha} \prod_{j \ne m} (1 + A_j x_c)^{n_j},$$
  rather than the expression $a_0 \prod_{j \ne m} (1 + A_j x_c)^{n_j}$ written in Equation `\label{A7}`, which omits the factor $x_c^{\alpha}$ whenever $x_c \ne 1$.
- **Lean counterexample**: [`Papers.arxiv_2503_23386.erratum_A7_counterexample`](Papers/arxiv_2503_23386/FactorApproximantsCritical.lean) and [`Papers.arxiv_2503_23386.erratum_A7_counterexample_tendsto`](Papers/arxiv_2503_23386/FactorApproximantsCritical.lean) instantiate $k = 2$ ($N_2 = 1$), $a_0 = 1$, $A_0 = -2$, and $n_0 = -1$ ($x_c = 1/2$, $\alpha = 1$), verifying all critical-point hypotheses and proving $(x_c - x)^{\alpha} f_2^*(x) \to 1/2$ as $x \to (1/2)^-$, whereas the unscaled expression evaluates to $1 \ne 1/2$.
- **Amended formalization**: [`Papers.arxiv_2503_23386.repairedCriticalAmplitude`](Papers/arxiv_2503_23386/FactorApproximantsCritical.lean), [`Papers.arxiv_2503_23386.critical_factorization`](Papers/arxiv_2503_23386/FactorApproximantsCritical.lean), and [`Papers.arxiv_2503_23386.tendsto_critical_amplitude`](Papers/arxiv_2503_23386/FactorApproximantsCritical.lean).

---

### 2. Minimal-Information Quadratic `a₂ → 0` Limit in Equations `\label{A8}`–`\label{A10}`

- **Source location (`arXiv:2503.23386v1`)**: Section 2, Equations `\label{A8}`–`\label{A10}` (`self_sim_bridge_Arxiv.tex`, lines 317–338).
- **Note**: Matching the single-factor approximant $f^*(x) = a_0 (1 + A x)^n$ ($a_0 \ne 0$) up to second order to $a_0 + a_1 x + a_2 x^2$ at $x = 0$ imposes the training conditions $a_0 n A = a_1$ and $\frac{1}{2} a_0 n(n - 1) A^2 = a_2$. Eliminating $n$ yields the exact consistency relation
  $$a_2 = \frac{a_1^2}{2 a_0} - \frac{a_1}{2} A.$$
  When $a_0 \ne 0$ and $a_1 \ne 0$ are fixed, sending $a_2 \to 0$ forces
  $$A = \frac{a_1}{a_0} - \frac{2 a_2}{a_1} \longrightarrow \frac{a_1}{a_0} \ne 0, \qquad n \longrightarrow 1,$$
  reducing $f^*(x)$ to the linear polynomial $a_0 + a_1 x$ rather than sending $A \to 0$. The limit $A \to 0$ producing the exponential approximant $f^*(x) = a_0 \exp((a_1 / a_0) x)$ in Equation `\label{A10}` occurs instead as $a_2 \to \frac{a_1^2}{2 a_0}$ (or by sending $A \to 0$ directly with $n = a_1 / (a_0 A)$).
- **Lean counterexample**: [`Papers.arxiv_2503_23386.erratum_A8_a2_zero_limit`](Papers/arxiv_2503_23386/FactorApproximantsCritical.lean) and [`Papers.arxiv_2503_23386.erratum_A8_tendsto_a2_zero`](Papers/arxiv_2503_23386/FactorApproximantsCritical.lean) prove that for any $a_0 \ne 0$ and $a_1 \ne 0$, setting $a_2 = 0$ uniquely forces $A = a_1 / a_0 \ne 0$ and $n = 1$, and that $a_1 / a_0 - 2 a_2 / a_1 \to a_1 / a_0 \ne 0$ as $a_2 \to 0$.
- **Amended formalization**: [`Papers.arxiv_2503_23386.quadratic_training_consistency`](Papers/arxiv_2503_23386/FactorApproximantsCritical.lean), [`Papers.arxiv_2503_23386.repaired_A8_limit`](Papers/arxiv_2503_23386/FactorApproximantsCritical.lean), and [`Papers.arxiv_2503_23386.tendsto_exponential_limit`](Papers/arxiv_2503_23386/FactorApproximantsCritical.lean).

---

### 3. Missing Complex Conjugation in the Bilateral Fourier Expansion `\label{4}`

- **Source location (`arXiv:2503.23386v1`)**: Section 4, display preceding Equation `\label{4}` and Equation `\label{4}` (`self_sim_bridge_Arxiv.tex`, lines 513–525).
- **Note**: For $x > 0$ and $\omega \in \mathbb{R}$, taking the real part of the one-sided complex series $\sum_{n=0}^{\infty} A_n x^{i n \omega}$ satisfies
  $$\operatorname{Re} \sum_{n=0}^{\infty} A_n x^{i n \omega} = \operatorname{Re} A_0 + \sum_{n=1}^{\infty} \left(\frac{A_n}{2} x^{i n \omega} + \frac{A_n^*}{2} x^{-i n \omega}\right),$$
  so the bilateral Fourier coefficients are $B_0 = \operatorname{Re} A_0$, $B_n = A_n / 2$, and $B_{-n} = A_n^* / 2$ for $n \ge 1$ (consistent with the Hermitian condition $B_n^* = B_{-n}$ stated later at line 674 of the source). Defining $B_0 = A_0$ and $B_n = B_{-n} = A_n / 2$ without complex conjugation fails whenever $\operatorname{Im} A_0 \ne 0$ or $\operatorname{Im} A_n \ne 0$.
- **Lean counterexample**: [`Papers.arxiv_2503_23386.erratum_4_counterexample`](Papers/arxiv_2503_23386/LogPeriodicBridge.lean) takes $A_0 = 0$, $A_1 = i$, $A_n = 0$ ($n \ge 2$), $\omega = 1$, and $x = e^{\pi / 2} > 0$, proving that the un-conjugated bilateral series sums to $0$, whereas $\operatorname{Re} \sum_{n=0}^{\infty} A_n x^{i n \omega} = -1 \ne 0$.
- **Amended formalization**: [`Papers.arxiv_2503_23386.re_oneSidedLogSeries_eq_bilateral`](Papers/arxiv_2503_23386/LogPeriodicBridge.lean) using [`Real.bilateralLogFourierCoeff`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FunctionalEquation/DiscreteScaleInvariance.lean).

---

### 4. Missing Signed Amplitude Factor in the Harmonic Phase-Shift Identity `\label{28}`

- **Source location (`arXiv:2503.23386v1`)**: Section 4, Equations `\label{27}`–`\label{28}` (`self_sim_bridge_Arxiv.tex`, lines 730–747).
- **Note**: Combining the first-harmonic quadrature terms in Equation `\label{27}` for $b \ne 0$ with $\varphi = \arctan(c / b)$ yields
  $$a + b \cos(\omega \ln x) - c \sin(\omega \ln x) = a + \frac{b}{|b|} \sqrt{b^2 + c^2} \cos(\omega \ln x + \arctan(c / b)).$$
  Equation `\label{28}` writes the cosine amplitude as $b$ instead of $(b / |b|) \sqrt{b^2 + c^2}$, which agrees only when $c = 0$ and $b > 0$.
- **Lean counterexample**: [`Papers.arxiv_2503_23386.erratum_28_counterexample`](Papers/arxiv_2503_23386/SingleModeLogBridge.lean) evaluates at $a = 0$, $b = 1$, $c = 1$, $\omega = 1$, $x = 1$, proving $a + b\cos(\omega \ln x) - c\sin(\omega \ln x) = 1$, whereas $a + b\cos(\omega \ln x + \arctan(c/b)) = \sqrt{2}/2 \ne 1$.
- **Amended formalization**: [`Papers.arxiv_2503_23386.threeModeLogProfile_eq_phaseShift`](Papers/arxiv_2503_23386/SingleModeLogBridge.lean) using [`Real.cos_sub_sin_eq_sign_sqrt_cos_add_arctan`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FunctionalEquation/DiscreteScaleInvariance.lean).

---

### 5. Index-Set Typographical Discrepancy in Equation `\label{A2}`

- **Source location (`arXiv:2503.23386v1`)**: Section 2, piecewise definition of $N_k$ following Equation `\label{A2}` (`self_sim_bridge_Arxiv.tex`, lines 275–281).
- **Typographical discrepancy**: The second case of $N_k$ prints $(k + 1) / 2$ for $k = 3, 4, \ldots$ instead of the odd indices $k = 3, 5, \ldots$ (which would overlap at $k = 4$, where the even branch $k / 2 = 2$ applies).
- **Formalization**: [`Papers.arxiv_2503_23386.factorCount`](Papers/arxiv_2503_23386/FactorApproximants.lean) defines `N_k = k / 2` for even `k` and `(k + 1) / 2` for odd `k` (`factorCount_two_mul` and `factorCount_two_mul_add_one`).

## Source & Attribution

- **Title**: *Self-Similar Bridge between Regular and Critical Regions*
- **Author(s)**: V. I. Yukalov, E. P. Yukalova, D. Sornette
- **Copyright**: Copyright © 2025 V. I. Yukalov, E. P. Yukalova, D. Sornette (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23386 (`arXiv:2503.23386v1`); Physics 7 (2025) 9
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all mathematical constructions, identities, limits, critical-point predictions, and random-phase ensemble properties across **Sections 2, 3, and 4** of `arXiv:2503.23386v1` (Equations `(A1)`–`(A10)`, Equations `(B1)`–`(B5)`, Table 1, Equations `(1)`–`(4)`, Equations `(6)`–`(32)`, and Figures 1–12). Sections 1 (Introduction) and 5 (Conclusion) are narrative prose without mathematical theorem statements.
- **Table 1 Higher Orders (`k = 6, 7, 8, 9`)**: For `k = 2, 3, 4, 5`, `HardDiskClosedForms` constructs explicit real-parameter factor approximants (`hardDisk_k2_factorApproximant` through `hardDisk_k5_real_moments`) matching the Newton logarithmic cumulants `logCumulant hardDiskB m` and Maclaurin derivatives up to order `k`. For general orders `k` (including `k = 6, 7, 8, 9`, where the full Hankel characteristic polynomial has complex conjugate root pairs alongside its dominant negative real root `A_c < 0`), `HardDiskHankelBridge` constructs the exact Hankel characteristic polynomial `hardDiskHankelPoly k` and Lagrange residue exponent `hardDiskResidueExponent k A_c` directly from `logCumulant hardDiskB` and proves the general determinant orthogonality (`hankelCoeff_orthogonal`) and Lagrange moment-matching theorems (`hankel_moment_matching`, `odd_hankel_moment_matching`), while `HardDiskHankelTable` proves via the Intermediate Value Theorem and Lipschitz bounds (`table1_critical_predictions`) that `|A_c|⁻¹` and `hardDiskResidueExponent k A_c` lie within `5 × 10⁻⁴` of all Table 1 entries for `k = 2, ..., 9`.
- **Source Discrepancies**: Five mathematical and typographical discrepancies in `arXiv:2503.23386v1` are documented in `## Formalization Notes`, four with compiling Lean counterexamples (`erratum_A7_counterexample`, `erratum_A8_a2_zero_limit`, `erratum_4_counterexample`, `erratum_28_counterexample`) and amended theorems.

## Module Architecture

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2503_23386.lean`](Papers/arxiv_2503_23386/) | Umbrella export | Re-exports all paper modules and `PaperLib.Analysis.FunctionalEquation.DiscreteScaleInvariance` |
| [`Papers/arxiv_2503_23386/FactorApproximants.lean`](Papers/arxiv_2503_23386/FactorApproximants.lean) | Section 2 (`(A1)`–`(A3)`) | `fractalTransform`, `IsApproxCascade`, `IsApproxFlow`, `lie_ode_of_isApproxFlow`, `scalingFlow`, `truncatedExpansion`, `factorCount`, `factorApproximant`, `trainingCondition_iff` |
| [`Papers/arxiv_2503_23386/FactorApproximantsCritical.lean`](Papers/arxiv_2503_23386/FactorApproximantsCritical.lean) | Section 2 (`(A4)`–`(A10)`) | `criticalPoint`, `criticalExponent`, `repairedCriticalAmplitude`, `tendsto_critical_amplitude`, `large_variable_critical_identity`, `quadratic_training_consistency`, `repaired_A8_limit`, `tendsto_exponential_limit`, `tendsto_factorApproximant_of_a2` |
| [`Papers/arxiv_2503_23386/HardDiskVirialBridge.lean`](Papers/arxiv_2503_23386/HardDiskVirialBridge.lean) | Section 3 (`(B1)`–`(B5)`) | `compressibilityFactor`, `virialCompressibilityPartial`, `virialCompressibilitySeries`, `packingFraction`, `hardDisk_closePacking_fraction`, `reducedVirialCoeff`, `hardDiskB`, `logCumulant`, `iteratedDeriv_factorApproximant_eq_logCumulant` |
| [`Papers/arxiv_2503_23386/HardDiskClosedForms.lean`](Papers/arxiv_2503_23386/HardDiskClosedForms.lean) | Section 3 (`(B5)`, `k = 2..5`) | `hardDisk_k2_factorApproximant`, `hardDisk_k3_factorApproximant`, `hardDiskK4A`, `hardDiskK4N`, `hardDisk_k4_real_moments`, `hardDiskK5A`, `hardDiskK5N`, `hardDisk_k5_real_moments` |
| [`Papers/arxiv_2503_23386/HardDiskHankelBridge.lean`](Papers/arxiv_2503_23386/HardDiskHankelBridge.lean) | Section 3 (`(B5)` Hankel theory) | `hardDiskHankelPoly`, `hardDiskResidueExponent`, `hankelCoeff_orthogonal`, `hardDiskHankel_orthogonal`, `hankel_moment_matching`, `odd_hankel_moment_matching` |
| [`Papers/arxiv_2503_23386/HardDiskHankelTable.lean`](Papers/arxiv_2503_23386/HardDiskHankelTable.lean) | Section 3 (Table 1, `k = 2..9`) | `table1Xc`, `table1Alpha`, `table1_critical_predictions` |
| [`Papers/arxiv_2503_23386/LogPeriodicBridge.lean`](Papers/arxiv_2503_23386/LogPeriodicBridge.lean) | Section 4 (`(1)`–`(4)`, `(6)`–`(23)`) | `rgDecimationMap`, `freeEnergy_telescoping_decimation`, `freeEnergy_eq_tsum_decimation`, `freeEnergy_approx_decimation_bound`, `re_oneSidedLogSeries_eq_bilateral`, `HasLogDerivAt`, `gellMannLow_powerLaw_logPeriodic`, `relativeCriticalVar`, `normalizedObservable`, `dsi_logPeriodic_factorization`, `dsi_tendsto_zero_critical` |
| [`Papers/arxiv_2503_23386/SingleModeLogBridge.lean`](Papers/arxiv_2503_23386/SingleModeLogBridge.lean) | Section 4 (`(24)`–`(30)`, Figs. 1–5) | `criticalAsympPartial`, `selfSimilarExpBridge`, `tendsto_selfSimilarExpBridge_zero`, `selfSimilarExpBridge_sub_linear_bound`, `threeModeLogProfile_eq_phaseShift`, `singleModeBridge`, `fig1_crossing_points`–`fig5_parameter_b_spread` |
| [`Papers/arxiv_2503_23386/MultiModeCondensation.lean`](Papers/arxiv_2503_23386/MultiModeCondensation.lean) | Section 4 (`(31)`–`(32)`, Fig. 6) | `multiModeTerm`, `multiModeProfilePartial`, `multiModeProfile`, `multiModeBridge`, `summable_multiModeTerm`, `multiModeProfile_tail_bound`, `multiModeProfilePartial_cauchy_bound`, `fig6_to_10_stabilization_N70`, `tsum_geometric_cos_eq_poissonKernel`, `multiModeProfile_const_phase`, `modeCondensation_resonance_values` |
| [`Papers/arxiv_2503_23386/MultiModeSensitivity.lean`](Papers/arxiv_2503_23386/MultiModeSensitivity.lean) | Section 4 (Figs. 7–10) | `fig7_phase_relocation`, `fig8_negative_a_monotonicity`, `fig9_exponent_growth_rate`, `fig10_omega_mode_density` |
| [`Papers/arxiv_2503_23386/RandomPhaseEnsemble.lean`](Papers/arxiv_2503_23386/RandomPhaseEnsemble.lean) | Section 4 (Figs. 11–12) | `gaussianPhaseMeasure`, `iidGaussianPhases`, `iidGaussianPhases_multiModeProfile_mean`, `iidGaussianPhases_multiModeProfile_variance`, `iidGaussianPhases_multiModeBridge_jensen`, `fig11_fig12_noise_comparison` |
| [`PaperLib/Analysis/FunctionalEquation/DiscreteScaleInvariance.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FunctionalEquation/DiscreteScaleInvariance.lean) | Reusable DSI & RG foundation | `Real.IsDiscreteScaleInvariant`, `Real.dsiExponent`, `Real.dsiPeriodicProfile`, `Real.isDiscreteScaleInvariant_iff_exists_periodic`, `Real.tendsto_nhdsWithin_zero_of_isDiscreteScaleInvariant_of_continuousOn`, `Real.rgDecimation_telescoping`, `Real.rgDecimation_eq_tsum`, `Real.bilateralLogFourierCoeff`, `Complex.re_tsum_cpow_eq_bilateral`, `Real.cos_sub_sin_eq_sign_sqrt_cos_add_arctan` |
