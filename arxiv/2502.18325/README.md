# A Unified Bayesian Perspective for Conventional and Robust Adaptive Filters

Lean 4 formalization of Leszek Szczecinski, Jacob Benesty, and Eduardo Vinicius Kuhn,
*A Unified Bayesian Perspective for Conventional and Robust Adaptive Filters* (`arXiv:2502.18325v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor algebraic discrepancies identified in the compiled LaTeX source
(`main.tex`, `arXiv:2502.18325v1`) during formalization in Lean 4.

### 1. Laplace ($\beta = 1$) Step Size and Regularization Factor-of-2 Inversion

- **Compiled locations**:
  - `main.tex`, lines 651–655, Eq. `(48)` (`\eqref{signed.LMS}`):
    $$\mu = \frac{\overline{v}}{\sqrt{2}\sigma_\eta}.$$
  - `main.tex`, lines 666–669, Eq. `(50)` (`\eqref{tau.beta=1}`):
    $$\tau = \sigma_\eta \sqrt{2}.$$
- **Source definitions**:
  - Eq. `(39)` (`\eqref{kappa}`, line 555) defines $\kappa(\beta) = \sqrt{\Gamma(1/\beta)/\Gamma(3/\beta)}$,
    giving $\kappa(1) = \sqrt{\Gamma(1)/\Gamma(3)} = \sqrt{1/2} = 1/\sqrt{2}$ (`ggdScaleRatio_one`).
  - Eq. `(44)` (`\eqref{SG.Gen.Gaussian}`, line 599) defines
    $\mu = \frac{\beta \overline{v}}{[\sigma_\eta \kappa(\beta)]^\beta}$, and Eq. `(47)`
    (`\eqref{fixed.variance.Gen.Gaussian.tau}`, line 615) defines
    $\tau = \frac{[\sigma_\eta \kappa(\beta)]^\beta}{\beta}$.
- **Note**: Substituting $\beta = 1$ and $\kappa(1) = 1/\sqrt{2}$ into Eqs. `(44)` and `(47)`
  yields
  $$\mu = \frac{\overline{v}}{\sigma_\eta (1/\sqrt{2})} = \frac{\sqrt{2}\,\overline{v}}{\sigma_\eta},
    \qquad
    \tau = \sigma_\eta \kappa(1) = \frac{\sigma_\eta}{\sqrt{2}},$$
  rather than $\overline{v} / (\sqrt{2}\sigma_\eta)$ and $\sigma_\eta \sqrt{2}$ (each differs by a
  factor of $2$ from inverting $\kappa(1) = 1/\sqrt{2}$).
- **Formalization & Counterexample**:
  - `Papers.arxiv_2502_18325.ggdRegParam_one` and `Papers.arxiv_2502_18325.sgWeightUpdate_laplace`
    in `Papers/arxiv_2502_18325/GeneralizedGaussian.lean` formalize the exact formulas
    $\tau = \sigma_\eta / \sqrt{2}$ and $\mu = \sqrt{2}\,\overline{v}/\sigma_\eta$.
  - `Papers.arxiv_2502_18325.laplace_sign_error_factor_counterexample`
    (`Papers/arxiv_2502_18325/GeneralizedGaussian.lean`) provides a compiling witness at
    $\sigma_\eta = 1$, $\overline{v} = 1$, $x = (1) \in \mathbb{R}^1$, and $e_t = 1$ proving
    `ggdRegParam 1 1 = 1 / Real.sqrt 2 ≠ 1 * Real.sqrt 2` and
    `sgWeightUpdate 0 x 1 (ggdCurvature 1 (1 * ggdScaleRatio 1) 1) 1 = (Real.sqrt 2) • x ≠ (1 / Real.sqrt 2) • x`.

## Source & Attribution

- **Title**: *A Unified Bayesian Perspective for Conventional and Robust Adaptive Filters*
- **Author(s)**: Leszek Szczecinski, Jacob Benesty, Eduardo Vinicius Kuhn
- **Copyright**: Copyright © 2025 Leszek Szczecinski, Jacob Benesty, Eduardo Vinicius Kuhn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.18325 (`arXiv:2502.18325v1`); arXiv cs.IR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2502_18325` and are re-exported by
[`Papers/arxiv_2502_18325.lean`](Papers/arxiv_2502_18325/):

- [`Papers/arxiv_2502_18325/Defs.lean`](Papers/arxiv_2502_18325/Defs.lean): State-space Gaussian transition density
  (`gaussianTransitionPDFReal`), predicted covariance (`predictedCovMatrix`), unnormalized
  posterior and log-posterior objectives (`unnormPosterior`, `logPosteriorObj`), quadratic
  minorizer and surrogate (`quadMinorizer`, `quadSurrogateObj`), approximate Kalman filter (AKF)
  and iterative gain-multiplier updates (`predError`, `prelimKalmanGain`, `predSecondMoment`,
  `gainMultiplier`, `akfWeightUpdate`, `akfCovUpdate`, `iterAKFWeight`, `iterAKFMultiplier`),
  covariance-constrained adaptive filter updates (`vKF`, `sKF`, `fKF`, `NLMS`, `SG`), generalized
  Gaussian densities and curvatures (`ggdScaleRatio`, `ggdPDFReal`, `ggdLogLik`, `ggdCurvature`,
  `ggdRegParam`), and acoustic evaluation metrics (`outputSNRdB`, `misalignment`,
  `asymptoticCoordVar`).
- [`Papers/arxiv_2502_18325/BayesianKalman.lean`](Papers/arxiv_2502_18325/BayesianKalman.lean): Formalizes Sections 2.1–2.3:
  - Chapman–Kolmogorov Gaussian prediction integral (`gaussianTransition_integral_eq`) and
    unnormalized posterior factorization (`unnormPosterior_eq_mul_gaussian`,
    `log_unnormPosterior_eq`, `unnormPosterior_gaussian_eq_const_mul_gaussian`).
  - Quadratic surrogate completion of squares and unique global optimality of the AKF weight
    update (`quadSurrogateObj_sub_eq`, `quadSurrogateObj_le_akfWeightUpdate`,
    `quadSurrogateObj_eq_iff_eq_akfWeightUpdate`).
  - Sherman–Morrison precision inverse, positive definiteness of the posterior covariance, and
    exact agreement with general matrix Kalman filter gain and measurement-update covariance
    (`inv_precision_eq_akfCovUpdate`, `akfCovUpdate_posDef`, `kalmanFilterGain_oneRow_eq`,
    `kalmanMeasUpdateCov_oneRow_eq`).
  - Non-strict and strict minorization–maximization ascent (`logPosteriorObj_ge_of_minorizes`,
    `logPosteriorObj_gt_of_minorizes`), single-iteration ($I = 0$) equivalence (`iterAKFWeight_one`),
    invariance under constant curvature (`iterAKFWeight_const`), and trajectory monotonicity
    (`logPosteriorObj_iterAKFWeight_step`, `logPosteriorObj_iterAKFWeight_mono`).
- [`Papers/arxiv_2502_18325/CovarianceSimplifications.lean`](Papers/arxiv_2502_18325/CovarianceSimplifications.lean):
  Formalizes Sections 2.4–2.5:
  - Lemma 1: KL divergence projection objective (`gaussianKLObjective`,
    `gaussianKL_eq_sub_const`) and unique optimality of the diagonal projection
    $\mathrm{diag}(\mathrm{diag}(V))$ (`gaussianKLObjective_diagonal_ge`,
    `gaussianKLObjective_diagonal_eq_iff`) and isotropic projection $(\mathrm{Tr}(V)/M)\,I_M$
    (`gaussianKLObjective_scalar_ge`, `gaussianKLObjective_scalar_eq_iff`,
    `trace_div_eq_sum_diag_div`).
  - Derivations of `vKF`, `sKF`, `fKF`, large-variance limit `NLMS` ($\overline{v} \to \infty$),
    and stochastic gradient (`SG`) ascent (`vkf_from_akf`, `skf_from_akf`, `fkf_from_akf`,
    `tendsto_fkfWeightUpdate_nlms`, `hasFDerivAt_quadMinorizer_compose`, `sgWeightUpdate_eq_grad`).
  - Gaussian noise specializations ($h_t = v_\eta^{-1}$) recovering `LMS`, regularized `NLMS`,
    broadband Kalman filter, and diagonal-variance Kalman filter (`sgWeightUpdate_gaussian`,
    `fkfWeightUpdate_gaussian`, `skfWeightUpdate_gaussian`, `vkfWeightUpdate_gaussian`,
    `vkf_const_eq_skf`).
- [`Papers/arxiv_2502_18325/GeneralizedGaussian.lean`](Papers/arxiv_2502_18325/GeneralizedGaussian.lean): Formalizes
  Section 3, Appendix A, and the analytical identities of Section 4:
  - Generalized Gaussian density positivity, symmetry, unit normalization, and variance
    $v_\eta = (c / \kappa(\beta))^2$ (`ggdPDFReal_pos`, `ggdPDFReal_even`, `ggdPDFReal_integrable`,
    `integral_ggdPDFReal_eq_one`, `integral_sq_mul_ggdPDFReal`), plus Laplace ($\beta = 1$) and
    Gaussian ($\beta = 2$) specializations (`ggdScaleRatio_one`, `ggdPDFReal_one`,
    `ggdRegParam_one`, `ggdScaleRatio_two`, `ggdPDFReal_two`, `ggdVariance_two`,
    `ggdCurvature_two`).
  - Appendix A global and strict quadratic minorization of
    $-\lvert e / c\rvert^\beta$ for $\beta \in (0, 2]$ (`quadMinorizer_ggd_self`,
    `quadMinorizer_ggd_neg_self`, `hasDerivAt_quadMinorizer_eq_ggdLogLik`,
    `appendixA_tangent_sandwich`, `quadMinorizer_le_ggdLogLik`, `quadMinorizer_lt_ggdLogLik`).
  - Generalized Gaussian and Laplace ($\beta = 1$) sign-error filter derivations
    (`sgWeightUpdate_ggd`, `fkfWeightUpdate_ggd`, `fkfWeightUpdate_ggd_singular`,
    `skfWeightUpdate_ggd`, `skfVarUpdate_ggd`, `gainMultiplier_ggd_ratio`, `gainMultiplier_ggd`,
    `sgWeightUpdate_laplace`, `fkfWeightUpdate_laplace`, `fkfWeightUpdate_laplace_singular`,
    `skfWeightUpdate_laplace`, `skfVarUpdate_laplace`, `gainMultiplier_laplace`, and the
    counterexample `laplace_sign_error_factor_counterexample`).
  - Section 4 evaluation identities (`noiseVar_of_outputSNRdB`, `misalignment_nonneg`,
    `misalignment_eq_zero_iff`, `regParam_div_asymptoticCoordVar`).

## Mathematical Scope

- All mathematical definitions, derivations, Lemma 1, and Appendix A
  minorization theorems in `arXiv:2502.18325v1` are formalized and
  proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Section 4 presents two Monte Carlo acoustic system-identification
  simulation examples (Tables 1–2 and Figs. 3–5); its analytical definitions (output SNR,
  normalized misalignment, and Footnote 2 asymptotic coordinate variance) are formalized in Lean,
  while the empirical simulation plots and parameter-grid tables are outside formal proof scope.
- Two minor factor-of-2 typos in the Laplace ($\beta = 1$) formulas (`\eqref{signed.LMS}` and
  `\eqref{tau.beta=1}`) are documented with a compiling counterexample in
  `## Formalization Notes`.
