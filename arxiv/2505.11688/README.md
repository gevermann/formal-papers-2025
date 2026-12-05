# Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks (`arXiv:2505.11688v3`)

A Lean 4 formalization of the mathematical definitions, assumptions, lemmas, and theorems in Jihun Kim, Yuchen Fang, and Javad Lavaei, *On the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks* (`arXiv:2505.11688v3`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *On the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks*
- **Author(s)**: Jihun Kim, Yuchen Fang, Javad Lavaei
- **Copyright**: Copyright © 2026 Jihun Kim, Yuchen Fang, Javad Lavaei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.11688 (`arXiv:2505.11688v3`); arXiv math.OC (staged `example_paper.tex`, updated `2026-06-30`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalized definitions, assumptions, intermediate lemmas, remarks, main upper bounds (Theorem 3.1, Theorem D.10), general `ℓ_α` (`1 ≤ α ≤ 2`, `2 ≤ α`), `ℓ_1`, and `ℓ_∞` estimator comparisons (Remark 3.4), and minimax lower bounds (Theorem 3.5) from the compiled LaTeX source (`example_paper.tex`, `arXiv:2505.11688v3`) live in `namespace Papers.arxiv_2505_11688`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms. All hypotheses in the main estimation and lower-bound frameworks are jointly witnessed on concrete non-degenerate contractive systems with nonzero adversarial attacks (`Papers.arxiv_2505_11688.exists_contractive_exciting_attacked_witness`, `Papers.arxiv_2505_11688.exists_concrete_tanh_l2Estimator_error_le`, `Papers.arxiv_2505_11688.exists_concrete_signedLogAct_l2Estimator_error_le`, `Papers.arxiv_2505_11688.exists_minimax_lower_bound`).

The empirical simulation plots and MOSEK solver runs in Section 4 (`Experiment 1`–`3`, `Figure 2`) and Appendix F (`Figure 3`) are numerical experiments rather than mathematical theorems and are not executed in Lean; however, both activation families used there (`Real.tanh` and `sgn(x) * log(|x| + 1)`) are proved to satisfy the `(C, L, ρ)`-contractive input-output assumption (`Papers.arxiv_2505_11688.isContractiveIOModel_tanh`, `Papers.arxiv_2505_11688.isContractiveIOModel_signedLogAct`), and both recurrent neural-network architectures are instantiated end-to-end against Theorem 3.1 in `ConcreteExamples.lean`.

## Formalization Notes

Four statement discrepancies in the compiled source (`example_paper.tex`, `arXiv:2505.11688v3`) are resolved with compiling counterexamples and repaired formalizations in `namespace Papers.arxiv_2505_11688`:

1. **Directional vs. Euclidean-norm sub-Gaussian norms (Definition B.4 and Lemma D.2 in `example_paper.tex`)**:
   Definition B.4 asserts that a random vector $w \in \mathbb{R}^d$ with directional sub-Gaussian norm $\|w\|_{\psi_2} = \gamma$ also satisfies $\|\|w\|_2\|_{\psi_2} = \gamma$ via $w^T \frac{w}{\|w\|_2} = \|w\|_2$. Because the supremum in Eq. (28) ranges over *deterministic* unit vectors $x \in \mathbb{R}^d$ whereas $w / \|w\|_2$ depends on the sample outcome, the sharp general relation is $\|w\|_{\psi_2} \le \|\|w\|_2\|_{\psi_2} \le \sqrt{d}\,\|w\|_{\psi_2}$ (`Papers.arxiv_2505_11688.vecPsi2Norm_le_psiOrliczNorm_norm`, `Papers.arxiv_2505_11688.psiOrliczNorm_norm_le_sqrt_mul_vecPsi2Norm`).
   - *Counterexamples*: `Papers.arxiv_2505_11688.exists_fin_two_vecPsi2Norm_lt_psiOrliczNorm_norm` (uniform 2D Rademacher vector with $\sqrt{2 / \log 3} < \sqrt{2 / \log 2}$) and `Papers.arxiv_2505_11688.exists_hasDirSubgaussianInputs_psiOrliczNorm_inputWindow_gt` (i.i.d. 2D Rademacher controls exceeding $\sqrt{\tau + 1}\,\sigma_u$).
   - *Repaired formalization*: `Assumptions.lean` separates Euclidean-norm (`HasNormSubgaussianInputs`, `HasNormSubgaussianDisturbances`) from directional (`HasDirSubgaussianInputs`, `HasDirSubgaussianDisturbances`) hypotheses, proves exact equivalence in dimension $1$, and establishes both the norm-bounded Theorem 3.1 (`Papers.arxiv_2505_11688.prob_isL2Estimator_error_le`) and the dimension-explicit directional specialization (`Papers.arxiv_2505_11688.prob_isL2Estimator_error_le_directional`).

2. **Omitted attack-probability hypothesis (Lemma D.5 and Theorem D.8 in `example_paper.tex`)**:
   Both formal statements list only Assumption 2.4 (`IsExcitingBasis`) and Assumption 2.5 (`HasNormSubgaussianInputs`), omitting Assumption 2.8 (`HasBoundedAttackProb`) even though $p$ and $p < \frac{1}{2\tau}$ appear in Eq. (43), Eq. (44), and the time-horizon and lower-margin bounds of Theorem D.8. Without Assumption 2.8, constant attacks $w_t \equiv 1$ satisfy all stated hypotheses (taking $p = 0 < \frac{1}{2\tau}$) while forcing $\bm{W}_t^{(\tau)} \neq 0$ for all $t \ge \tau$ and making the signed margin sum strictly negative everywhere.
   - *Counterexamples*: `Papers.arxiv_2505_11688.exists_neg_signedMarginSum_without_attackProb` and `Papers.arxiv_2505_11688.exists_neg_signedMarginSum_forall_without_attackProb`.
   - *Repaired formalization*: `Papers.arxiv_2505_11688.prob_signedMarginSum_ge_fixed`, `Papers.arxiv_2505_11688.prob_signedMarginSum_ge_fixed_of_lt`, `Papers.arxiv_2505_11688.prob_signedMarginSum_ge_uniform`, and `Papers.arxiv_2505_11688.exists_prob_signedMarginSum_ge_uniform` include `HasBoundedAttackProb` (Assumption 2.8) explicitly.

3. **Inverted logarithmic inequality in the consecutive attack-free run bound (proof of Theorem 3.5 in `example_paper.tex`)**:
   The proof notes $-\log(1 - x) < 2x$ for $x = \frac{1}{2\tau + 1} \in (0, \frac{1}{2})$ and divides by $2x$ to claim $\frac{\log(T/\delta)}{-\log(1 - 1/(2\tau+1))} \ge \tau \log(T/\delta)$ and $\mathbb{P}(M_T < \tau \log(T/\delta)) \ge 1 - \delta$. Because dividing by a larger positive quantity produces a *smaller* quotient, the union-bound threshold $T(1 - \frac{1}{2\tau+1})^l < \delta$ requires $l > \frac{\log(T/\delta)}{-\log(1 - 1/(2\tau+1))} > (\tau + \frac{1}{2})\log(T/\delta)$ rather than $\tau \log(T/\delta)$.
   - *Counterexample*: `Papers.arxiv_2505_11688.exists_bernoulli_prob_maxAttackFreeRun_lt_tau_log_lt` ($\tau = 1$, $T = 10$, $\delta = 10 e^{-10} \in (0, 1]$, where $\mathbb{P}(M_T < 10) = 1 - (2/3)^{10} < 1 - \delta$).
   - *Repaired formalization*: `Papers.arxiv_2505_11688.prob_maxAttackFreeRun_lt_ge` proves $M_T < (2\tau + 1)\log(T/\delta) + 1$ and `Papers.arxiv_2505_11688.prob_maxAttackFreeRun_lt_four_mul_ge` proves $M_T < 4\tau(\log(T/\delta) + 1)$ with probability at least $1 - \delta$, preserving the $\Omega(\tau \log(T/\delta))$ scaling needed for Theorem 3.5.

4. **Non-contractivity of the piecewise-`tanh` state map (proof of Theorem 3.5 in `example_paper.tex`)**:
   In the proof of Theorem 3.5, the alternative system inserts $\beta(\rho(x + u + w))$ with $\beta(x) = \tanh(x)/\tanh(1)$ on $|x| \le 1$ and $\beta(x) = x$ otherwise. Because $\beta'(0) = 1 / \tanh(1) > 1$, iterating $x \mapsto \beta(\rho(x + u + w))$ expands small neighborhoods around $0$ faster than $\rho^k$, violating Eq. (4) (Assumption 2.1) for every $C > 0$.
   - *Counterexample*: `Papers.arxiv_2505_11688.not_isContractiveIOModel_paperPiecewiseTanh`.
   - *Repaired formalization*: `Papers.arxiv_2505_11688.exists_scalar_two_point_lower_bound` and `Papers.arxiv_2505_11688.exists_minimax_lower_bound` place the piecewise nonlinearity (`max x 0` vs. `x`) in the $L$-Lipschitz readout `g` over fixed linear contractive dynamics `x ↦ ρ (x + u + w)` (`C = 1`), matching Eq. (18)–(19) and establishing the $\Omega(\rho^\tau L / \lambda)$ minimax lower bound under all standing assumptions.

## Module Map

- [Papers/arxiv-2505.11688.lean](Papers/arxiv_2505_11688/): Root umbrella importing all 16 paper modules.
- [SubGaussian.lean](Papers/arxiv_2505_11688/SubGaussian.lean): Scalar `ψ₂`/`ψ₁` Orlicz characterizations (Definition B.1, Lemma B.5), moment bounds, centering (Lemma B.2), zero-mean MGF and Hoeffding tail inequalities, and independent centered sum bounds (Lemma B.3).
- [SubGaussianVector.lean](Papers/arxiv_2505_11688/SubGaussianVector.lean): Conditional `ψ₂` regularity (`HasCondPsi2`), Azuma–Hoeffding concentration, directional vector `ψ₂` norm (Definition B.4), sharp `√d` norm comparison, and a 2D Rademacher separation witness.
- [Dynamics.lean](Papers/arxiv_2505_11688/Dynamics.lean): Disturbed rollout on `Dynamics.stateRollout`, `(C, L, ρ)`-contractive input-output models (Assumption 2.1), linear equivalence (Remark 2.2), and contractive `Real.tanh` and `signedLogAct` neural-network instantiations.
- [Separation.lean](Papers/arxiv_2505_11688/Separation.lean): Finite-memory output separation (Lemma 2.3), Borel measurability, deterministic state-norm horizon sums, `inputWindow`, `basisMap`, and `approxError`.
- [Estimator.lean](Papers/arxiv_2505_11688/Estimator.lean): Deterministic `ℓ₂`-norm estimator (Eq. (12)), minimizer existence, exact recovery (Theorem 3.3, Theorem D.1), perturbation bound (Eq. (17)), Frobenius-sphere covering (Lemma D.7), and `ℓ₁`/`ℓ₂`/`ℓ_∞` vector comparisons (Remark 3.4).
- [Assumptions.lean](Papers/arxiv_2505_11688/Assumptions.lean): Persistently exciting Lipschitz bases (Assumption 2.4), `conditionRatio` `ν`, Euclidean-norm vs. directional sub-Gaussian inputs (Assumption 2.5), causal input-output filtrations `ioSigmaAlgebra`/`ioTrimmedFiltration`, and conditional sub-Gaussian disturbances (Assumption 2.6).
- [AttackModel.lean](Papers/arxiv_2505_11688/AttackModel.lean): `Bernoulli(p)` attack probability (Assumption 2.8, Remark 2.9), stride-window independence assembly, and joint non-vacuity witness `exists_contractive_exciting_attacked_witness`.
- [ResidualBounds.lean](Papers/arxiv_2505_11688/ResidualBounds.lean): Uniform Frobenius-norm perturbation concentration (Lemma D.6) and state-norm / past-state residual horizon concentration (Lemma D.9).
- [PointwiseMargin.lean](Papers/arxiv_2505_11688/PointwiseMargin.lean): Window Orlicz bounds (Lemma D.2), uniform `ν ≥ 1/√2` lower bound (Lemma D.4), expected margin (Lemma D.3), fixed-direction margin concentration (Lemma D.5), and counterexamples for directional scaling and omitted `HasBoundedAttackProb`.
- [UniformMargin.lean](Papers/arxiv_2505_11688/UniformMargin.lean): Uniform Frobenius-sphere signed margin concentration (Theorem D.8), exact recovery under zero past-state and approximation residuals, directional input corollary, and uniform attack-rate counterexample.
- [MainTheorem.lean](Papers/arxiv_2505_11688/MainTheorem.lean): Explicit, big-`O`, unshifted `log (1/δ)`, selector, and directional main `ℓ₂`-estimator bounds (Theorem 3.1, Theorem D.10).
- [LpNormComparison.lean](Papers/arxiv_2505_11688/LpNormComparison.lean): Coordinate `ℓ_α` (`1 ≤ α ≤ 2`, `2 ≤ α`) and `ℓ_∞` norms, `√r` dimension-penalty inequalities, minimizer existence, and deterministic estimator error bounds (Remark 3.4).
- [EstimatorComparison.lean](Papers/arxiv_2505_11688/EstimatorComparison.lean): High-probability `√r`-inflated Frobenius estimation error bounds for `ℓ_α` (`1 ≤ α ≤ 2` and `2 ≤ α`), `ℓ_1`, and `ℓ_∞` estimators (Remark 3.4).
- [ConcreteExamples.lean](Papers/arxiv_2505_11688/ConcreteExamples.lean): End-to-end concrete instantiations of Theorem 3.1 for both `Real.tanh` and unbounded `signedLogAct` contractive RNN architectures (Eq. (20) and Appendix F).
- [AttackFreeRuns.lean](Papers/arxiv_2505_11688/AttackFreeRuns.lean): Consecutive attack-free run tail bounds, the run-length scaling counterexample, and the piecewise-`tanh` non-contractivity disproof.
- [LowerBound.lean](Papers/arxiv_2505_11688/LowerBound.lean): Two-point Le Cam indistinguishability and full `1 - δ` minimax lower bounds (Theorem 3.5).
