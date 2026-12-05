# Regularized Zero-Inflated Bernoulli Regression Model (`arXiv:2502.16574v1`)

Lean 4 formalization of Mouhamed Ndoye and Aba Diop, *"Regularized zero-inflated Bernoulli
regression model"*, `arXiv:2502.16574v1` (`stat.ME`, 2025).

> **Refutation Disclosure:** In `arXiv:2502.16574v1`, finite-sample Condition **C3**
> (`main.tex:283`) fails unconditionally for every ZIBerRM observation law, and the central claim
> Theorem 1 (`\label{th1}`, `main.tex:290-292`) fails in both directions under the paper's
> stated hypotheses—both verbatim with the additive $n$-scaled penalty (`main.tex:130`,
> `\label{foncpen}`, `main.tex:141-142`) and even after repairing the penalty sign (`-`),
> normalizing the tuning rate ($\lambda_n / n \to 0$ with $\lambda_n \to \infty$), and weakening
> **C3** to its asymptotic spectral analogue `AsymptoticConditionC3`. This package formalizes all
> sound definitions and results across Sections 2–5 (`Models`, `Asymptotic theory`, `Asymptotic
> results`, and `A simulation study`; Section 6 `\section{Real data application}` at
> `main.tex:701` is empty, and Section 7 `\section{Discussion and perspectives}` at
> `main.tex:704-710` contains no formal mathematical claims), commits standard-Lean-axioms-only
> disproof theorems for Condition **C3** and both directions of Theorem 1 (plus a
> standing-hypotheses non-vacuity witness), and proves sharp sufficient conditions for penalized
> MLE consistency under explicit Kullback–Leibler identifiability.

## Source & Attribution

- **Title**: *Regularized zero-inflated Bernoulli regression model*
- **Author(s)**: Mouhamed Ndoye, Aba Diop
- **Copyright**: Copyright © 2025 Mouhamed Ndoye, Aba Diop (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.16574 (`arXiv:2502.16574v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

The following compiled claims of `arXiv:2502.16574v1` are proved false under all standing and
local hypotheses using standard Lean axioms only:

- **Condition C3 (`main.tex:283`, `arXiv:2502.16574v1`)**:
  `Papers.arxiv_2502_16574.not_conditionC3_of_dim_gt_two` proves finite-sample positive
  definiteness of $-\ddot{l}_1(\theta_0)$ at $n = 1$ fails whenever $p + q > 2$, and
  `Papers.arxiv_2502_16574.not_conditionC3_of_ziber_law` proves `ConditionC3` fails for
  **every** ZIBerRM observation law (all $p, q \ge 1$) via
  `Papers.arxiv_2502_16574.not_posDef_neg_exactHessianMatrix_one_one_zero` at $Y_1 = 0$.
- **Theorem 1 verbatim `+ n * P` objective (`\label{th1}`, `main.tex:290-292`,
  `arXiv:2502.16574v1`)**: `Papers.arxiv_2502_16574.not_theorem1_verbatim_objective` refutes
  Theorem 1 under the paper's verbatim additive $n$-scaled objective (`main.tex:130`, `main.tex:141-142`, $l_n + n P_{\mathrm{LASSO}}$) and all standing
  hypotheses (`p = q = 2`, $\theta_0 \neq 0$, intercept $X_{i1} = Z_{i1} = 1$, `ConditionC1`,
  `ConditionC2`, `AsymptoticConditionC3`, `IsKLIdentifiableOn`, $\lambda_n = \sqrt{n} \to \infty$,
  `VanishingNormalizedPenalty`): every compact-box maximizer satisfies
  $1 < \mathrm{dist}(\hat{\theta}_n(\omega), \theta_0)$ for all $n \ge 1$ and $\omega$.
- **Theorem 1 `"only if"` direction (`\label{th1}`, `main.tex:290-292`, `arXiv:2502.16574v1`)**:
  `Papers.arxiv_2502_16574.consistent_without_minEigenvalue_tendsto_counterexample` refutes the
  `"only if"` direction under **C1**, **C2**, **C5**, $\theta_0 \neq 0$, intercept $1$, and
  strict KL identifiability: $\lambda_{\min}(I_n(\theta_0)) = 0$ identically for all $n, \omega$,
  yet the LASSO MLE converges almost surely to $\theta_0$.
- **Theorem 1 `"if"` direction after sign, rate, and asymptotic-C3 repairs (`\label{th1}`,
  `main.tex:290-292`, `arXiv:2502.16574v1`)**:
  `Papers.arxiv_2502_16574.not_theorem1_if_direction_under_c1_c2_c5_asymptoticC3` refutes the
  `"if"` direction for LASSO, Ridge, and block-separable Elastic-Net **even after** repairing the
  penalty sign (`-`), normalizing the penalty rate (`VanishingNormalizedPenalty` with
  $\lambda_{\beta,n} = \sqrt{n+1} \to \infty$ and $\lambda_{\gamma,n} = 2\sqrt{n+1} \to \infty$),
  and replacing finite-sample **C3** with `AsymptoticConditionC3` (both expected Fisher matrix and
  negative Hessian): with shared covariates $X = Z$, both compact-box and global penalized MLEs
  satisfy $1/5 \le \mathrm{dist}(\hat{\theta}_n(\omega), \theta_0)$ for all $n, \omega$.

All sound definitions, equations, and criteria across Sections 2–5 of `main.tex` are formalized;
Section 6 (`\section{Real data application}`, `main.tex:701`) is empty and Section 7
(`\section{Discussion and perspectives}`, `main.tex:704-710`) contains no formal mathematical
statements, so no downstream results depend on refuted Condition **C3** or Theorem 1.

## Module Map

Root aggregator: `Papers/arxiv_2502_16574.lean` exports the 9 modules below under
`namespace Papers.arxiv_2502_16574`:

1. `Papers/arxiv_2502_16574/Models.lean` — Section 2.1 ZIBerRM mixture/PMF (`m1`, `m2`, `m3`),
   mean and variance formulas, logistic links, single-observation and sample log-likelihoods
   (`key3`), continuity, and parameter space `ParamSpace p q`.
2. `Papers/arxiv_2502_16574/Penalties.lean` — Section 2.2 penalties (`lassoPenalty`,
   `ridgePenalty`, `elasticNetPenalty`, `sepElasticNetPenalty`, `penaltyTerm`), Remark 1
   (`bicCriterion`), Section 5.2 Monte Carlo and population error metrics (`empiricalBias`,
   `empiricalRMSE`, `estimatorBias`, `estimatorRMSE`), global/compact penalized MLE existence,
   shrinkage bounds, and verbatim additive objective counterexamples.
3. `Papers/arxiv_2502_16574/ScoreHessian.lean` — Section 3.1 design matrices (`designMatrixW`),
   exact score vector (`exactScoreVec`) and derivative identities, exact Hessian matrix
   (`exactHessianMatrix`), expected Fisher information (`expectedFisherMatrix`), scalar Bartlett
   identities, rank-deficiency lemmas, and counterexamples to the printed score and Hessian
   expressions.
4. `Papers/arxiv_2502_16574/Identifiability.lean` — Measurable observation carrier `ObsTuple`,
   global Lipschitz U-SLLN bounds via `PaperLib.Statistics.Asymptotic.UniformSLLN`, conditional
   KL divergence, design-support identifiability criteria, finite witness constructors, and
   unidentifiability sharpness examples (`X = Z` swap symmetry and intercept confounding).
5. `Papers/arxiv_2502_16574/Asymptotics.lean` — Penalized score equations (`ridgeMLE_score_eq_zero`),
   KKT subgradient conditions, regularity conditions `ConditionC1`, `ConditionC2`, `spectralNorm`
   (**C4**), `ConditionC3` and its unconditional refutations (`not_conditionC3_of_dim_gt_two`,
   `not_conditionC3_of_ziber_law`), `VanishingNormalizedPenalty` (**C5**), and general M-estimator
   consistency under explicit KL identifiability (`ae_tendsto_penalizedMLE_of_isKLIdentifiableOn`,
   `ae_tendsto_lassoMLE_of_isKLIdentifiableOn`).
6. `Papers/arxiv_2502_16574/FisherAsymptotics.lean` — Matrix Bartlett identities
   (`integral_designMatrixW_mulVec_exactScoreVec_eq_zero`,
   `integral_neg_exactHessianMatrix_eq_expectedFisherMatrix`), asymptotic regularity condition
   `AsymptoticConditionC3`, and `asymptoticConditionC3_of_popFisher_posDef` (establishing
   `AsymptoticConditionC3` for both expected Fisher and negative Hessian matrices from positive
   definiteness of $I_1(\theta_0)$).
7. `Papers/arxiv_2502_16574/SharpnessWitnesses.lean` — Expected Fisher eigenvalue growth
   (`minEigenvalue_expectedFisherMatrix_tendsto_atTop`), unnormalized $n$-scaled penalty
   inconsistency (`unnormalizedPenalty_inconsistent_counterexample`), joint standing-hypotheses
   non-vacuity witness (`exists_ziber_standing_hypotheses_witness`), and `ConditionC1` +
   `ConditionC2` unidentifiability witnesses.
8. `Papers/arxiv_2502_16574/SingularFisherCounterexample.lean` — Real-analytic identifiability
   on the curved covariate trajectory (`singularFisher_identifiability`) and the `"only if"`
   refutation `consistent_without_minEigenvalue_tendsto_counterexample`.
9. `Papers/arxiv_2502_16574/Theorem1Refutation.lean` — Definitive refutations
   `not_theorem1_verbatim_objective` and
   `not_theorem1_if_direction_under_c1_c2_c5_asymptoticC3`.

## Formalization Notes

All references below cite compiled lines of `main.tex`
(`arXiv:2502.16574v1`). Empirical simulation plots (`cap1`–`cap6`, `main.tex:654-695`) are
commented out (`%`) in `main.tex` and excluded from compilation; Section 6
(`\section{Real data application}`, `main.tex:701`) is empty, and Section 7
(`\section{Discussion and perspectives}`, `main.tex:704-710`) contains no formal mathematical
claims.

1. **Penalized objectives, signs, and scaling (`main.tex:130, 141-142, 154, 161, 167, 169-174`)**:
   - `main.tex:130` defines $\mathcal{P}(\theta, \lambda) = n\left(\sum_{i=1}^p
     p(\lambda_\beta, |\beta_i|) + \sum_{j=1}^q p(\lambda_\gamma, |\gamma_i|)\right)$ and Eq.
     (`\label{foncpen}`, `main.tex:141-142`) writes $lp_n(\theta) = l_n(\theta) +
     \mathcal{P}(\theta, \lambda)$ (with an additive sign `+` instead of `-`), whereas Eq.
     (`\label{flasso}`, `main.tex:154`), Eq. (`\label{fridge}`, `main.tex:161`), and Eq.
     (`\label{fenet}`, `main.tex:167`) retain `+` while omitting the factor $n$. `Penalties.lean`
     formalizes both verbatim additive (`verbatimPenalizedLogLikelihood`) and repaired subtractive
     (`penalizedLogLikelihood`) objectives, proving unboundedness above on $\mathrm{ParamSpace}\ 1\ 1$
     (`not_exists_max_verbatimLassoLogLikelihood`, `not_exists_max_verbatimRidgeLogLikelihood`,
     `not_exists_max_verbatimElasticNetLogLikelihood`), compact-box boundary preference under the
     $n$-scaled additive objective (`not_consistent_verbatimScaledLasso_on_compact`), and
     population inconsistency under fixed unnormalized $n P$ scaling
     (`unnormalizedPenalty_inconsistent_counterexample`), while
     `Papers.arxiv_2502_16574.not_theorem1_verbatim_objective` refutes Theorem 1 under the
     verbatim `+ n * P` objective of `\label{foncpen}`.
   - Minor index/prose slips in Section 2.2: `main.tex:130` writes $\gamma_i$ instead of $\gamma_j$;
     `main.tex:159` refers to the Ridge $L_2^2$ penalty as `"L_1 norm"`; Remark 1
     (`main.tex:169-174`, BIC at `main.tex:172`) has a trailing `+` (and $\gamma_i$ for $\gamma_j$)
     in the BIC formula (`bicCriterion`).
2. **Score and Hessian formulas (`main.tex:215-226, 262-267`)**:
   - The printed scalar partial derivatives ($\dot{lp}_{\beta_i}$, $\dot{lp}_{\gamma_i}$, and
     auxiliary functions $f_i, g_i, h_i, k_i, Q_i$ at `main.tex:215-226`) and Hessian weights
     ($D_{1,ii}, D_{2,ii}, D_{0,ii}$ at `main.tex:262-267`) do not match the true derivatives of
     `logLikelihood`: the $\beta$-score contains a sign/auxiliary-term discrepancy
     (`verbatim_score_ne_deriv_counterexample`), the $\gamma$-score contains a misprinted
     denominator/factor (`verbatim_gamma_score_ne_deriv_counterexample`), and the $(2,2)$ Hessian
     diagonal weight gives $1/2 \neq 1/4$ (`verbatim_hessian_ne_exact_counterexample`).
   - `ScoreHessian.lean` and `FisherAsymptotics.lean` formalize the exact derivatives
     (`hasDerivAt_logLikelihood_beta_eq_designMatrixW_mulVec`,
     `hasDerivAt_logLikelihood_gamma_eq_designMatrixW_mulVec`,
     `hasDerivAt_secondPartial_logLikelihood_eq_exactHessianMatrix`), the exact negative Hessian
     (`exactHessianMatrix`), the expected Fisher matrix (`expectedFisherMatrix`), and both the
     scalar and matrix Bartlett identities (`integral_designMatrixW_mulVec_exactScoreVec_eq_zero`,
     `integral_neg_exactHessianMatrix_eq_expectedFisherMatrix`), while `single_obs_exactHessian_indefinite_counterexample`
     shows that $-\ddot{l}_1(\theta)$ can be indefinite at $Y_1 = 0$.
3. **Finite-sample Condition C3 (`main.tex:283`)**:
   - Condition **C3** requires $-\ddot{l}_n(\theta_0)$ to be positive definite and
     $\lambda_{\max}(I_n)/\lambda_{\min}(I_n) < c_2$ for all $n \ge 1$ a.s. At $n = 1$,
     `Papers.arxiv_2502_16574.not_conditionC3_of_dim_gt_two` proves this fails whenever
     $p + q > 2$ (by rank $\le 2$), and `Papers.arxiv_2502_16574.not_conditionC3_of_ziber_law`
     proves it fails for **every** ZIBerRM observation law (even $p = q = 1$), since $Y_1 = 0$
     occurs with positive probability and
     `Papers.arxiv_2502_16574.not_posDef_neg_exactHessianMatrix_one_one_zero` shows
     $-\ddot{l}_1(\theta)$ is never positive definite when $Y_1 = 0$. `AsymptoticConditionC3`
     captures the asymptotic analogue and is established from population Fisher positive
     definiteness in `asymptoticConditionC3_of_popFisher_posDef`.
4. **Theorem 1 (`\label{th1}`, `main.tex:290-292`)**:
   - No proof of Theorem 1 appears in `main.tex`. As formalized in `Theorem1Refutation.lean` and
     `SingularFisherCounterexample.lean`, Theorem 1 fails under the verbatim `+ n * P` objective
     (`Papers.arxiv_2502_16574.not_theorem1_verbatim_objective`), and both directions fail under
     the paper's assumptions even after repairing the penalty sign, adding
     `VanishingNormalizedPenalty` ($\lambda_n / n \to 0$ with $\lambda_n \to \infty$), and
     replacing **C3** with `AsymptoticConditionC3`. The `"only if"` direction fails because strict
     KL identifiability can hold even when $I_n(\theta_0)$ is singular
     (`Papers.arxiv_2502_16574.consistent_without_minEigenvalue_tendsto_counterexample`), and the
     `"if"` direction fails because **C1**, **C2**, and `AsymptoticConditionC3` do not rule out
     global non-identifiability such as the shared-covariate swap symmetry
     $(\beta, \gamma) \mapsto (-\gamma, -\beta)$
     (`Papers.arxiv_2502_16574.not_theorem1_if_direction_under_c1_c2_c5_asymptoticC3`).
   - Adding explicit global KL identifiability (`IsKLIdentifiableOn`) yields strong consistency
     (`ae_tendsto_penalizedMLE_of_isKLIdentifiableOn`, `ae_tendsto_lassoMLE_of_isKLIdentifiableOn`),
     verified non-vacuous by `exists_ziber_standing_hypotheses_witness`.
