# Formalization of `arXiv:2504.20096v1`: AdaFisher and Fisher Information Analysis

## Formalization Notes

The following discrepancies were identified between the compiled LaTeX source of `arXiv:2504.20096v1` and what holds mathematically under the stated hypotheses. Each item cites the exact compiled location in the source archive, records a compiling Lean 4 counterexample satisfying the preprint's assumptions, and describes the adjusted formulations formalized under standard Lean axioms.

### 1. Kronecker vs. Hadamard Product and `|T|` Scaling in Normalization-Layer EFIM Proof

- **Source location**: `supplements/Appendix_A.tex`, lines 21–31 (proof of Proposition A.0.1 / `prop:proposition_normalization` in `chapters/Chapter_3.tex`, lines 77–85).
- **Note**:
  1. For scale parameters $\nu_i \in \mathbb{R}^{C_i}$, line 21 approximates $\mathbb{E}[(\sum_x h_x \odot s_x)(\sum_{x'} h_{x'} \odot s_{x'})^\top]$ by $\mathbb{E}[\sum_x (h_x h_x^\top) \otimes (s_x s_x^\top)]$ and line 22 rewrites this as $(\frac{1}{|\mathcal{T}_i|} \sum_x h_x h_x^\top) \otimes (\frac{1}{|\mathcal{T}_i|} \sum_x s_x s_x^\top)$. Since $h_x, s_x \in \mathbb{R}^{C_i}$, the true gradient covariance is $C_i \times C_i$ and uses the elementwise Hadamard product $(h_x h_x^\top) \odot (s_x s_x^\top)$ rather than the $C_i^2 \times C_i^2$ Kronecker product $\otimes$. Moreover, summing over $x \in \mathcal{T}_i$ under spatial uncorrelatedness scales the Hadamard product of averages by $|\mathcal{T}_i|$ (for sum-over-$\mathcal{T}_i$ loss) or $|\mathcal{T}_i|^{-1}$ (for mean-over-$\mathcal{T}_i$ loss), rather than canceling $|\mathcal{T}_i|$.
  2. For shift parameters $\beta_i \in \mathbb{R}^{C_i}$, line 30 writes $\mathbb{E}[(\sum_x s_x)(\sum_{x'} s_{x'})^\top] = \mathbf{1}\mathbf{1}^\top \otimes (\frac{1}{|\mathcal{T}_i|} \sum_x s_x s_x^\top)$, which again has dimension $C_i^2 \times C_i^2$ instead of $C_i \times C_i$ and omits the factor $|\mathcal{T}_i|$.
- **Counterexample**: [`normLayer_appendix_kronecker_scaling_counterexample`](Papers/arxiv_2504_20096/NormalizationLayer.lean) exhibits a `2`-channel, `2`-position normalization layer (`C = Fin 2`, `T = Fin 2`) under a probability measure satisfying exact K-FAC independence, spatial uncorrelatedness, and constant empirical Kronecker factors `H_bar, S_bar`, proving that the Kronecker product has dimension `4 × 4` (versus `2 × 2`) and that even with Hadamard product `⊙` replacing `⊗`, both the per-sample sum and exact expectations differ from `H_bar ⊙ S_bar` and `normShiftKF (Fin 2) ⊙ S_bar` by a factor of `|T| = 2`.
- **Formalization**: `prop_normalization_layer_efim` formalizes the paper's empirical Kronecker-factor definitions (`normScaleKF`, `normShiftKF`, `normGradKF`), while `vecMulVec_mul_eq_hadamard`, `hadamard_eq_diagSubmatrix_kronecker`, `normScale_expected_grad_outer_eq_card_smul_hadamard`, `normScale_expected_mean_grad_outer_eq_inv_card_smul_hadamard`, and `normShift_expected_grad_outer_eq_card_smul_hadamard` establish the exact Hadamard, diagonal-submatrix Kronecker, and `|T|`-scaled expectation identities.

### 2. Step-Size Stability and Preconditioner-Weighted Numerator in Convex Convergence

- **Source location**: `chapters/Chapter_4.tex`, lines 88–92 (`prop:convex-case`) and `supplements/Appendix_A.tex`, lines 70–74.
- **Note**: Proposition 4.3.1 states that for $\tilde{F}_D^{(t)} = \mathcal{H}_{D}'^{(t)} \otimes \mathcal{S}_D'^{(t)} + \lambda \mathbf{I}$ and an $L$-smooth convex objective $J$, the iteration $\theta^{(t+1)} = \theta^{(t)} - \alpha (\tilde{F}_D^{(t)})^{-1} \nabla J(\theta^{(t)})$ satisfies
  $$J(\theta^{(k)}) - J(\theta^*) \le \frac{\|\theta^{(0)} - \theta^*\|_2^2}{2 \alpha k}$$
  for every fixed step size $\alpha \le 1 / L$. Two independent issues arise:
  1. Since $\lambda_{\min}(\tilde{F}_D^{(t)}) = \lambda$ (default $\lambda = 0.001$), preconditioning scales gradients by up to $\lambda^{-1}$; stability requires $0 < \alpha \le \lambda / L$ (as reflected by $\hat{\eta} = \alpha / \beta$ in `Appendix_A.tex` lines 88–95), whereas $\alpha = 1 / L$ can diverge.
  2. Even when $0 < \alpha \le \min(\lambda / L, 1 / L)$ and factors are constant, the unscaled Euclidean numerator $\|\theta^{(0)} - \theta^*\|_2^2 / (2 \alpha k)$ can fail when $\tilde{F}_D \succ \mathbf{I}$; the natural invariant numerator is the $P_0$-metric distance $\langle \theta^{(0)} - \theta^*, P_0 (\theta^{(0)} - \theta^*) \rangle$ (bounded above by $(1 + \lambda)\|\theta^{(0)} - \theta^*\|_2^2$).
- **Counterexamples**:
  - [`prop_convex_case_unscaled_stepsize_counterexample`](Papers/arxiv_2504_20096/ConvexConvergence.lean) (`Fin 2 × Fin 2`, $1$-strongly convex and $1$-smooth $J(\theta) = \frac{1}{2}\|\theta\|_2^2$, $\lambda = 1/1000$, $\alpha = 1 \le 1/L$) diverges exponentially (`999 ^ k ≤ ‖θ_k‖`) and violates the $O(1/k)$ inequality at $k = 1$.
  - [`prop_convex_case_unscaled_numerator_counterexample`](Papers/arxiv_2504_20096/ConvexConvergence.lean) (`Fin 2 × Fin 2`, $1$-smooth convex Huber objective, $\lambda = 3$, $L = 1$, $\alpha = 1 \le \min(\lambda/L, 1/L)$) violates $\|\theta_0\|_2^2 / (2 \alpha k) \ge J(\theta_k) - J(0)$ at $k = 4$.
- **Formalization**: `prop_convex_case_stronglyConvex_converges`, `prop_convex_case_sublinear_rate`, `prop_convex_case_constKF_rate`, and their multi-layer extensions (`blockAdaFisher_stronglyConvex_converges`, `blockAdaFisher_convex_sublinear_rate`) prove linear and `O(1/k)` convergence under `0 < α ≤ lam / L` (and Loewner-nonincreasing preconditioners) with exact `P₀`-weighted and `(1 + lam)`-scaled numerators.

### 3. Strict `β < 1`, `η > 0`, and `c_min` Normalization Factors in Non-Convex Stochastic Convergence

- **Source location**: `chapters/Chapter_4.tex`, lines 96–106 (`prop:non-convex`) and `supplements/Appendix_A.tex`, lines 98–150 (`eq:gradient_bound`, `eq:upper_bound2`, `eq:bound_1`, `eq:bound_2`).
- **Note**:
  1. The hypothesis $\beta^{(t)} \le \beta \le 1$ permits $\beta = 1$ (and no explicit positivity $\eta > 0$ is stated on $\eta^{(t)} = \eta / \sqrt{t}$). At $\beta = 1$ (with $m^{(0)} = 0$, Algorithm 1) or at $\eta = 0$, the momentum or step size vanishes identically, freezing $\theta^{(t)} = \theta^{(0)}$ while the right-hand side decays as $O((1 + \log T)/\sqrt{T})$.
  2. In `Appendix_A.tex` lines 110–137 (`eq:upper_bound2`–`eq:bound_1`), the proof tacitly assumes $\|\tilde{F}_D^{(t)}\|_2 \ge 1$ and drops factors of $c_{\min}^{-1}$ (for `efficientFIM`, $c_{\min} = \lambda$, e.g. $\lambda = 0.001$) in the constants multiplying $C_1, C_2, C_3$, and omits $\eta$ in the prefactor of `eq:bound_2` (line 147).
- **Counterexamples**:
  - [`prop_nonconvex_beta_eq_one_counterexample`](Papers/arxiv_2504_20096/NonConvexCounterexamples.lean) constructs a $2$-smooth bounded-below non-convex objective $J(\theta_0, \theta_1) = 1 - \cos \theta_0 + \frac{1}{2}\sin^2 \theta_1$ on `Fin 2 × Fin 1` with `efficientFIM` preconditioners (`1/2 ≤ F_D < 2`), $\eta_0 = 1$, and $\beta^{(t)} = 1$, where $\|\nabla J(\theta^{(t)})\|_2^2 = 1$ for all $t$, violating the $O((1 + \log T)/\sqrt{T})$ bound for every choice of constants $C_1, C_2, C_3, C_4$.
  - [`prop_nonconvex_eta_zero_counterexample`](Papers/arxiv_2504_20096/NonConvexCounterexamples.lean) is an auxiliary stall boundary check at $\eta_0 = 0$ (where $\tilde{F}_D / \eta$ would degenerate, complementing the primary refutation above) exhibiting the same stall even when $\beta^{(t)} = 1/2 < 1$.
- **Formalization**: `prop_nonconvex_general_diag`, `prop_nonconvex_adaFisher_efficientFIM`, `prop_nonconvex_adaFisher_biasCorrected`, and the Appendix A step lemmas `adaFisher_weighted_grad_upper_bound` through `adaFisher_lhs_lower_bound` prove the sharp $O((1 + \log T)/\sqrt{T})$ bounds under `β_max < 1`, `0 < η₀`, and exact `c_min > 0` (specializing to `c_min = lamReg` for `efficientFIM`).

## Source & Attribution

- **Title**: *Towards Practical Second-Order Optimizers in Deep Learning: Insights from Fisher Information Analysis*
- **Author(s)**: Damien Martins Gomes
- **Copyright**: Copyright © 2025 Damien Martins Gomes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.20096 (`arXiv:2504.20096v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100% of the compiled mathematical definitions, algorithms, propositions, and proofs** of `arXiv:2504.20096v1` (Chapters 2–4 and Appendix A.1) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems.

- Three statement discrepancies in the compiled preprint—concerning Hadamard vs. Kronecker scaling in the proof of Proposition 3.3.1 / A.0.1, step-size and metric scaling in Proposition 4.3.1, and strict `β < 1`, `η > 0`, and `c_min` normalization bounds in Proposition 4.3.2—are documented with compiling counterexamples and proved adjusted formulations in `## Formalization Notes`.
- Chapters 1, 5, 6, 7 and Appendix A.2–A.3 consist of introductory motivation, empirical image classification / language modeling benchmarks, ablation plots, PCA loss-surface visualization pipelines, and concluding commentary containing no mathematical theorems, propositions, or lemmas.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2504.20096.lean` | Umbrella re-export | Public exports of all six paper modules |
| `Papers/arxiv-2504.20096/Defs.lean` | Chapter 2, Sections 3.1–3.2 | `empiricalMean`, `empiricalSecondMoment`, `fisherMatrix_eq_expected_score_outer`, `hasFDerivAt_layer_*`, `kfac_indep_block_fim_eq_kronecker`, `ggnMatrix`, `ekfac_eigenbasis_factorization`, `IsConvexFn`, `gershgorin_eigenvalue_mem_rowDisk`, `matrixDFT`, `matrixSNR` |
| `Papers/arxiv-2504.20096/NormalizationLayer.lean` | Section 3.3 (`prop:proposition_normalization`), Appendix A.1 | `normLayerOut`, `hasFDerivAt_normLayer_*`, `normScaleKF`, `normShiftKF`, `normGradKF`, `prop_normalization_layer_efim`, `normScale_expected_grad_outer_eq_card_smul_hadamard`, `normShift_expected_grad_outer_eq_card_smul_hadamard`, `normLayer_appendix_kronecker_scaling_counterexample`, `fcActDiagKF`, `convActDiagKF`, `emaKF` |
| `Papers/arxiv-2504.20096/EfficientFisher.lean` | Section 3.3 (`prop:proposition1`, `eq:FIMDiag`), Sections 4.1–4.2 (`alg:adaFisher1`, `eq:distributedkf`) | `covMatrix_eq_diagPart_of_pairwise_indepFun`, `diagMin`, `diagMax`, `minMaxDiag`, `minMaxDiag_eq_inv_sqrt_congruence`, `efficientFIM`, `blockEfficientFIM`, `relative_inv_perturbation_le`, `AdaFisherHyperparams`, `AdaFisherLayerState`, `adaFisherStep`, `adaFisherWStep`, `distributedKFAvg`, `distributedEfficientFIM` |
| `Papers/arxiv-2504.20096/ConvexConvergence.lean` | Section 4.3 (`prop:convex-case`), Appendix A.1 (`eq:upper_bound1`) | `adaFisherGradStep`, `adaFisherDecrementSq`, `adaFisher_smooth_step_decrement_le`, `prop_convex_case_stronglyConvex_converges`, `prop_convex_case_sublinear_rate`, `prop_convex_case_constKF_rate`, `blockAdaFisher_convex_sublinear_rate`, `prop_convex_case_unscaled_stepsize_counterexample`, `prop_convex_case_unscaled_numerator_counterexample`, `adaFisher_convex_anisotropic_witness` |
| `Papers/arxiv-2504.20096/NonConvexConvergence.lean` | Section 4.3 (`prop:non-convex`), Appendix A.1 (`eq:upper_bound2`, `eq:bound_1`, `eq:bound_2`, `eq:gradient_bound`) | `adaFisher_weighted_grad_upper_bound`, `adaFisher_c1_harmonic_term_le`, `adaFisher_c2_l1_variation_le`, `adaFisher_c3_l2_variation_le`, `adaFisher_combined_rhs_le`, `adaFisher_lhs_lower_bound`, `prop_nonconvex_general_diag`, `prop_nonconvex_adaFisher_efficientFIM`, `prop_nonconvex_adaFisher_biasCorrected` |
| `Papers/arxiv-2504.20096/NonConvexCounterexamples.lean` | Section 4.3 (`prop:non-convex` boundary counterexamples & witnesses) | `prop_nonconvex_beta_eq_one_counterexample`, `prop_nonconvex_eta_zero_counterexample`, `adaFisher_nonconvex_stochastic_witness` |

Shared reusable optimization theory built alongside this formalization lives in `PaperLib/Optimization/FirstOrder/PreconditionedGradient.lean`, `PaperLib/Optimization/FirstOrder/StochasticDiagPrecond.lean`, and `PaperLib/Optimization/FirstOrder/StochasticDiagConvergence.lean`, reusing Fisher information, matrix Loewner/perturbation, smoothness, and Adam foundations across `Mathlib`, `TauCeti`, and `PaperLib`.
