# Formalization of `arXiv:2503.13764v1` — Effective Dimension Aware Fractional-Order Stochastic Gradient Descent for Convex Optimization Problems

## Formalization Notes

All references below are to the compiled LaTeX source `root.tex` of `arXiv:2503.13764v1`.

### 1. Gamma Lower Bound and Offset-Power Exponent in Assumption 5 (`root.tex:338`)

- **Source statement**: In Section 3.1, Assumption 5 (`root.tex:338`), the paper states that for $\alpha_j \in (0, 1]$ and $\|\theta_t^j - \theta_{t-1}^j\| \le R_\Delta$:
  1. $1 \le \Gamma(2 - \alpha_j) \le 1.6$ with $c_\Gamma = \Gamma(2) = 1$ and $C_\Gamma = \Gamma(1) = 1$;
  2. $C_\Delta = (\delta + R_\Delta)^{1 - \alpha_{j,\max}}$ upper-bounds $(\|\theta_t^j - \theta_{t-1}^j\| + \delta)^{1 - \alpha_j}$, where $\alpha_{j,\max} = \max_{j,t} \alpha_j$.
- **Note**:
  1. By log-convexity of $\Gamma$ on $(0, \infty)$ (`Bohr–Mollerup`), $\Gamma$ attains its minimum on $[1, 2]$ in the interior near $1.4616$, and $\Gamma(3/2) = \sqrt{\pi}/2 \approx 0.8862 < 1$. Thus $1 \le \Gamma(2 - \alpha_j)$ fails for $\alpha_j \in (0, 1)$, and $\Gamma(2 - \alpha_j) \le 1$ holds throughout $[1, 2]$ instead of $1 \le \Gamma(2 - \alpha_j)$.
  2. When $\delta + R_\Delta > 1$, the map $\alpha \mapsto (\delta + R_\Delta)^{1 - \alpha}$ is decreasing in $\alpha$, so its maximum over $\alpha \in [\alpha_{\min}, \alpha_{\max}]$ occurs at $\alpha_{\min}$ rather than $\alpha_{\max}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2503_13764.not_one_le_gamma_two_sub_alpha` (`Counterexamples.lean`) disproves $\forall \alpha \in (0, 1],\, 1 \le \Gamma(2 - \alpha)$ at $\alpha = 1/2$.
  - `Papers.arxiv_2503_13764.not_rpow_le_rpow_one_sub_alpha_max` (`Counterexamples.lean`) exhibits $\delta = 1, R_\Delta = 1, r = 1, \alpha = 0, \alpha_{\max} = 1$, where $(r + \delta)^{1 - \alpha} = 2 > 1 = (\delta + R_\Delta)^{1 - \alpha_{\max}}$.
- **Formalized statement**:
  - `gamma_two_sub_alpha_bounds` (`CaputoAndAlgorithm.lean`) proves $\frac{1}{2} \le \Gamma(2 - \alpha) \le 1$ for all $\alpha \in (0, 1]$.
  - `fractional_offset_power_bounds` (`CaputoAndAlgorithm.lean`) proves $\min(1, \delta) \le (r + \delta)^{1 - \alpha} \le \max(1, \delta + R_\Delta)$ for all $\delta > 0$, $0 \le r \le R_\Delta$, and $\alpha \in (0, 1]$ (without $\alpha_{\min}$ or $\alpha_{\max}$ parameters), yielding `effectiveLayerStepSize_mem_Icc`.

### 2. Elementary Power Inequality and Determinant Moment Step in Lemma 1 (`root.tex:426–429`)

- **Source statement**: In the proof of Lemma 1 (`root.tex:426–429`), the paper asserts:
  1. $(1 + x)^{d_j} \le 1 + x^{d_j}$ for $x \ge 0$;
  2. $\mathbb{E}_\theta[(1 + \varepsilon^{-\xi} \sqrt{\lambda_{\max}})^{d_j}] \le (1 + \varepsilon^{-\xi} \mathbb{E}_\theta[\sqrt{\lambda_{\max}}])^{d_j}$.
- **Note**:
  1. For $d_j \ge 2$ and $x > 0$, $(1 + x)^{d_j} > 1 + x^{d_j}$ by the binomial expansion (e.g., $(1 + 1)^2 = 4 > 2 = 1 + 1^2$).
  2. For $d_j \ge 2$, the function $u \mapsto (1 + \varepsilon^{-\xi} u)^{d_j}$ is convex rather than concave on $[0, \infty)$, so Jensen's inequality runs in the opposite direction ($\mathbb{E}[X^{d_j}] \ge (\mathbb{E}[X])^{d_j}$).
- **Formalized statement**:
  - Under standing Assumption 6 ($\|g^j(\theta^t)\| \le G + \sigma$), `trace_emaFisherMatrix_le` (`BoundsAndDescent.lean`) proves the pointwise deterministic trace bound $\operatorname{Tr}(\widehat{F}_j(\theta^t)) \le (G + \sigma)^2$. Assuming the pointwise deterministic trace bound `∀ j ω, (Fhat j ω).trace ≤ (G + σ) ^ 2`, `twoSed_measure_bound` (`BoundsAndDescent.lean`) establishes the uniform upper bound
    $$d_\zeta^j(\varepsilon) \le \max_k \left( \zeta d_k + (1 - \zeta) \frac{d_k \log(1 + \varepsilon^{-\xi} (G + \sigma))}{\xi \log(1/\varepsilon)} \right)$$
    validly via `det_one_add_smul_psdMatrixSqrt_le_pow` and integral monotonicity (`integral_mono`).

### 3. Suboptimality-vs-Gradient Inequality and Error-Bound Requirement in Theorem 3 (`\label{thm:main_conv}`, `root.tex:510–593`)

- **Source statement**: Theorem 3 (`\label{thm:main_conv}`, `root.tex:510–593`) states that under convexity, $L$-smoothness, and bounded gradients alone, $\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f(\theta^\star)] = \mathcal{O}(1/\sqrt{T})$ as $T \to \infty$, using in `root.tex:577` the step:
  $$\sum_{t=1}^T \mathbb{E}[f(\theta^t) - f(\theta^\star)] \le C_1 \sum_{t=1}^T \mathbb{E}\left[\sum_j \eta_t^j \|\nabla^j f(\theta^t)\|^2\right].$$
- **Note**:
  1. Equation (`root.tex:577`) is false in general: at any point where $\|\nabla f(\theta)\|$ is small relative to $f(\theta) - f(\theta^\star)$ (or for small step sizes $\eta_t^j$), the left-hand side strictly exceeds the right-hand side.
  2. Even for deterministic gradient descent with step sizes $\eta_t \asymp t^{-1/2}$, convexity, $L$-smoothness, and $\|\nabla f\| \le G$ alone cannot yield a uniform $\mathcal{O}(1/\sqrt{T})$ objective-value rate without either a Polyak–Łojasiewicz / strong-convexity error bound or an explicit bound on the initial distance $\mathbb{E}[\|\theta^1 - \theta^\star\|^2]$ (together with a $(1 + \log T)/\sqrt{T}$ numerator from $\sum_{t=1}^T \mu_t^2 \le \mu_0^2(1 + \log T)$): starting at $\theta^1 = (2 \mu_0 (C_\Delta / c_\Gamma) + 1)\sqrt{T}$ on the $1$-smooth convex bounded-gradient pseudo-Huber objective $f(\theta) = \sqrt{\|\theta\|^2 + 1} - 1$, each step moves by at most $\eta_t \le \mu_0 (C_\Delta / c_\Gamma)$, so $\min_{1 \le s \le T} (f(\theta^s) - f(0)) \ge \sqrt{T + 1} - 1 \to \infty$.
- **Lean counterexamples**:
  - `Papers.arxiv_2503_13764.not_sum_suboptimality_le_weighted_grad_norm_sq` (`Counterexamples.lean`) disproves `root.tex:577` at $T = 1$ on `LayerParamSpace (fun _ : Fin 1 ↦ 1)` using $f(\theta) = \sqrt{\|\theta\|^2 + 1} - 1$.
  - `Papers.arxiv_2503_13764.not_suboptimality_uniform_in_init_dist` (`Counterexamples.lean`) constructs for every $T \ge 2$ an exact gradient-descent trajectory of $f(\theta) = \sqrt{\|\theta\|^2 + 1} - 1$ satisfying the step-size bracket whose minimum objective gap over $1 \le s \le T$ is at least $\sqrt{T + 1} - 1$.
- **Amended formulations (`Convergence.lean`)**:
  - `min_expected_grad_norm_sq_bound`: Under the paper's standing assumptions, proves the stationarity rate $\min_{1 \le s \le T} \mathbb{E}[\|\nabla f(\theta^s)\|^2] = \mathcal{O}((1 + \log T)/\sqrt{T})$.
  - `min_expected_suboptimality_pl`: Under the Polyak–Łojasiewicz / strong-convexity error bound $\frac{1}{2}\|\nabla f(\theta)\|^2 \ge \mu_{\mathrm{PL}}(f(\theta) - f_\star)$, proves $\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f_\star] = \mathcal{O}((1 + \log T)/\sqrt{T})$.
  - `min_expected_suboptimality_uniform_lyapunov`: Under general convexity with uniform layer step sizes $\eta_t^j = \eta_t$ and bounded initial distance $\mathbb{E}[\|\theta^1 - \theta_\star\|^2]$, proves $\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f_\star] = \mathcal{O}((1 + \log T)/\sqrt{T})$ via Euclidean Lyapunov telescoping.

## Source & Attribution

- **Title**: *Effective Dimension Aware Fractional-Order Stochastic Gradient Descent for Convex Optimization Problems*
- **Author(s)**: Mohammad Partohaghighi, Roummel Marcia, YangQuan Chen
- **Copyright**: Copyright © 2025 Mohammad Partohaghighi, Roummel Marcia, YangQuan Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.13764 (`arXiv:2503.13764v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all theoretical definitions, algorithmic update rules, propositions, lemmas, and convergence theorems of `arXiv:2503.13764v1` (`Section 2` and `Section 3`) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`2.1`–`2.2`, `Algorithm 1`)**: Caputo fractional derivative (`Def. 5`), adaptive layerwise fractional order $\alpha^j = \alpha_0 - \beta d_\zeta^j(\varepsilon) / d_{\max}$, Fisher Information Matrix (`Def. 1`), Empirical Fisher Information Matrix (`Def. 2`), Normalized Fisher Information Matrix (`Def. 3`), spectral determinant identity $\det(I + c F^{1/2}) = \prod_i (1 + c \sqrt{\lambda_i})$, Two-Scale Effective Dimension (`2SED`, `Def. 4`), Lower 2SED, and the 2SEDFOSGD update rule (`Algorithm 1`).
- **Section 3.1 (`Assumptions 1–7`)**: Smoothness, convexity, step-size schedule $\mu_t = \mu_0 / \sqrt{t}$ and its summation bounds (`Assumption 7`), and corrected Gamma / offset-power brackets (`Assumption 5`).
- **Section 3.2 (`Proposition 1`, `Lemma 1`, `Lemma 2`)**: Iterate step bound (`Proposition 1`), exponential moving average (EMA) Fisher trace/spectral bounds and sharp 2SED upper bound (`Lemma 1`), and one-step conditional and total expectation descent inequalities (`Lemma 2`).
- **Section 3.3 (`Theorem 3`, `\label{thm:main_conv}`)**: Telescoped weighted gradient-norm sum, stationarity convergence rate $\min_{1 \le s \le T} \mathbb{E}[\|\nabla f(\theta^s)\|^2] = \mathcal{O}((1 + \log T)/\sqrt{T})$, Polyak–Łojasiewicz / strong-convexity objective-gap rate $\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f_\star] = \mathcal{O}((1 + \log T)/\sqrt{T})$, general convex Lyapunov objective-gap bound under uniform layer step sizes, and asymptotic vanishing.
- **Empirical benchmarks (`Section 4`)**: Numerical experiments (MNIST, CIFAR-10, ImageNet, Rosenbrock, Rastrigin) are empirical evaluations and are out of scope.

Where three intermediate inequalities or proof steps in `arXiv:2503.13764v1` (`Assumption 5`, `Lemma 1`, and `Theorem 3` (`\label{thm:main_conv}`)) do not hold as stated, both formal Lean counterexamples on genuine carriers and sharp amended theorems are included; see `## Formalization Notes`.

## Module Map

| Source Section (`root.tex` in `arXiv:2503.13764v1`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 2.2, Defs. 1–4 (`lines 157–256`) | [`FisherAnd2SED.lean`](Papers/arxiv_2503_13764/FisherAnd2SED.lean) | `fisherInformationMatrix`, `empiricalFisherMatrix`, `normalizedFisherMatrix`, `psdMatrixSqrt`, `det_one_add_smul_psdMatrixSqrt_eq_prod`, `twoScaleEffectiveDim`, `lowerTwoScaleEffectiveDim` |
| Sec. 2.1, Def. 5, Alg. 1, Assump. 5 (`lines 125–156, 258–340`) | [`CaputoAndAlgorithm.lean`](Papers/arxiv_2503_13764/CaputoAndAlgorithm.lean) | `caputoDeriv`, `adaptiveFractionalOrder`, `baseStepSize`, `effectiveLayerStepSize`, `gamma_two_sub_alpha_bounds`, `fractional_offset_power_bounds`, `LayerParamSpace`, `IsTwoSedFosgdTrajectory` |
| Sec. 3.1–3.2, Assump. 7, Prop. 1, Lemmas 1–2 (`lines 343–507`) | [`BoundsAndDescent.lean`](Papers/arxiv_2503_13764/BoundsAndDescent.lean) | `sum_baseStepSize_le`, `sum_baseStepSize_ge`, `sum_baseStepSize_sq_le`, `bounded_iterates`, `emaFisherMatrix`, `twoSed_measure_bound`, `condExp_descent_lemma`, `expected_descent_lemma` |
| Sec. 3.3, Theorem 3 (`\label{thm:main_conv}`, `lines 510–593`) | [`Convergence.lean`](Papers/arxiv_2503_13764/Convergence.lean) | `weighted_grad_norm_sq_sum_bound`, `min_expected_grad_norm_sq_bound`, `min_expected_suboptimality_pl`, `one_step_convex_lyapunov_bound`, `min_expected_suboptimality_uniform_lyapunov`, `tendsto_const_add_log_div_sqrt_sub_one_zero` |
| Counterexamples & non-vacuity (`lines 338, 510–593`) | [`Counterexamples.lean`](Papers/arxiv_2503_13764/Counterexamples.lean) | `not_one_le_gamma_two_sub_alpha`, `not_rpow_le_rpow_one_sub_alpha_max`, `not_sum_suboptimality_le_weighted_grad_norm_sq`, `not_suboptimality_uniform_in_init_dist`, `exists_nondegenerate_twoSedFosgd_pl_witness` |
| Umbrella export | [`../arxiv-2503.13764.lean`](Papers/arxiv_2503_13764/) | Re-exports all five modules under `Papers.arxiv_2503_13764` |
