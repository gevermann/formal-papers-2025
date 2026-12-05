# Formalization of *An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization Problems*

Lean 4 formalization of the mathematical definitions, theorems, examples, and convergence analysis from Barsha Shaw and Md Abu Talhamainuddin Ansary, *An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization Problems* (`arXiv:2507.07674v1`).

## Formalization Notes

The notes below record verified mathematical discrepancies in the compiled source `AOCFGD.tex` (`arXiv:2507.07674v1`) encountered during formalization. Each entry cites the exact compiled source location, describes the discrepancy, provides a compiling Lean 4 counterexample satisfying all standing assumptions of the paper, and identifies the sharp amended statement proved in this formalization (all inside `namespace Papers.arxiv_2507_07674`).

### 1. Quadratic Taylor Smoothing Identity (Section 2, Lemma 1, lines 113–125)

- **Source location**: `AOCFGD.tex` (`arXiv:2507.07674v1`), Section 2, Lemma 1, lines 113–125.
- **Note**: Lemma 1 defines the smoothed quadratic Taylor model ${}_c f_{1,\alpha,\beta}(x) = f_1(c) + \nabla f_1(c)^\top (x - c) + \frac{1}{2} C_{2,\alpha,\beta}(x - c)^\top H_1(c)(x - c)$ (scaling the entire Hessian $H_1(c)$ by $C_{2,\alpha,\beta}$) and writes ${}^C_c \nabla^\alpha_x f_{1,\alpha,\beta}(x)$ on the left-hand side of the identity (lines 118–122).
  1. The normalized right-hand side $\mathrm{diag}({}^C_c\nabla^\alpha_x I(x))^{-1}\bigl[{}^C_c\nabla^\alpha_x f_1(x) + \beta\,\mathrm{diag}(|x - c|){}^C_c\nabla^{1+\alpha}_x f_1(x)\bigr]$ equals the ordinary gradient $\nabla (f_{1,\text{diag}})(x)$ rather than the fractional gradient ${}^C_c \nabla^\alpha_x f_{1,\alpha,\beta}(x)$.
  2. For a general symmetric Hessian $H_1(c)$, the smoothing factor $C_{2,\alpha,\beta} = \frac{1}{2 - \alpha} + \beta$ scales only the diagonal entries of $H_1(c)$, leaving off-diagonal entries unscaled.
  3. Because the normalization $\mathrm{diag}({}^C_c\nabla^\alpha_x I(x))^{-1}$ divides each coordinate $i$ by ${}^C_c D^\alpha_{x_i}(x_i) = |x_i - c_i|^{1-\alpha}/\Gamma(2-\alpha)$ (which vanishes when $x_i = c_i$), the smoothed Caputo gradient quadratic identities require $\alpha \in (0, 1)$ together with the off-anchor hypothesis `∀ i, x i ≠ c i`.
- **Counterexamples**:
  - `Papers.arxiv_2507_07674.caputoGrad_paperSmoothedTaylorObj_ne_smoothedCaputoGrad` in [FractionalTaylor.lean](Papers/arxiv_2507_07674/FractionalTaylor.lean) (dimension $1$, $f_1(x) = \frac{1}{2} x^2$, $\alpha = 1/2$, $\beta = 0$, $c = 0$, $x = 1$).
  - `Papers.arxiv_2507_07674.smoothedCaputoGrad_ne_gradient_paperSmoothedTaylorObj_nonDiag` in [FractionalTaylor.lean](Papers/arxiv_2507_07674/FractionalTaylor.lean) (dimension $2$ with $H_1$ having off-diagonal entry $1$, $\alpha = 1/2$, $\beta = 1$, $c = 0$, $x = (1, 1)$).
- **Amended statements** (all assuming $\alpha \in (0, 1)$ and `∀ i, x i ≠ c i`): `Papers.arxiv_2507_07674.smoothedCaputoGrad_quadraticTaylorObj`, `Papers.arxiv_2507_07674.smoothedCaputoGrad_eq_gradient_diagTikhonovTaylorObj` (exact diagonal-scaled Hessian identity for general symmetric $H$), `Papers.arxiv_2507_07674.smoothedCaputoGrad_eq_gradient_paperSmoothedTaylorObj_of_isDiag` (exact agreement when $H$ is diagonal), and `Papers.arxiv_2507_07674.smoothedCaputoGrad_eq_gradient_of_tikhonovWeight_eq_zero` (exact recovery of the classical gradient when $\gamma_{\alpha,\beta} = 0$) in [FractionalTaylor.lean](Papers/arxiv_2507_07674/FractionalTaylor.lean).

### 2. Lower Bound on the Tikhonov Sequence $\gamma_s$ (Section 2, line 134)

- **Source location**: `AOCFGD.tex` (`arXiv:2507.07674v1`), lines 132–135.
- **Note**: For $\alpha_s \in (0, 1]$ and $\beta_s \in \bigl[\frac{1 - \alpha_s}{2 - \alpha_s}, \infty\bigr)$, line 134 defines $\gamma_s = \beta_s - \frac{1 - \alpha_s}{2 - \alpha_s}$ as a non-negative sequence satisfying $\gamma_s \ge 1$. In fact $\gamma_s$ ranges over $[0, \infty)$ and attains values in $[0, 1)$, including $0$.
- **Counterexample**: `Papers.arxiv_2507_07674.tikhonovWeight_one_half_one_third` in [FractionalTaylor.lean](Papers/arxiv_2507_07674/FractionalTaylor.lean) ($\alpha = 1/2$, $\beta = 1/3$, giving $\gamma = 0 < 1$).
- **Formalized statement**: `Papers.arxiv_2507_07674.tikhonovWeight_nonneg` ($0 \le \gamma$ for $\alpha < 2$ and $\beta \ge (1 - \alpha)/(2 - \alpha)$) in [FractionalTaylor.lean](Papers/arxiv_2507_07674/FractionalTaylor.lean).

### 3. Optimal Point Coordinates in Example 2 (Section 2, line 142)

- **Source location**: `AOCFGD.tex` (`arXiv:2507.07674v1`), lines 137–142.
- **Note**: For $f_1(x) = x_1^2 + 4x_2^2 - 2x_1x_2 - 3x_1 + 4x_2$, line 142 reports the optimal value $-2.33$ at $(1.333, -1.664)$. The unique global minimizer is $(4/3, -1/6) \approx (1.3333, -0.1667)$ with optimal value $-7/3 \approx -2.3333$, whereas $f_1(1.333, -1.664) > 6$.
- **Counterexample**: `Papers.arxiv_2507_07674.exampleTwoObj_paper_point_erratum` in [WorkedExamples.lean](Papers/arxiv_2507_07674/WorkedExamples.lean).
- **Amended statements**: `Papers.arxiv_2507_07674.gradient_exampleTwoObj_eq_zero_iff`, `Papers.arxiv_2507_07674.exampleTwoObj_critical_val`, and `Papers.arxiv_2507_07674.exampleTwoObj_isMinOn` in [WorkedExamples.lean](Papers/arxiv_2507_07674/WorkedExamples.lean).

### 4. Classical vs. Fractional Criticality Equivalence (Section 3, Lemma 2, lines 178–209)

- **Source location**: `AOCFGD.tex` (`arXiv:2507.07674v1`), Section 3, Lemma 2, lines 178–209.
- **Note**: Lemma 2 states that $x$ is a classical Pareto critical point of $(MOP)$ if and only if the smoothed Caputo steepest-descent direction satisfies $d(x) = 0$. The proof expands $f_j(x + \eta d)$ with linear term given by the smoothed Caputo gradient rather than the classical gradient $\nabla f_j(x)$. When $\gamma_{\alpha,\beta} = \beta - \frac{1-\alpha}{2-\alpha} \ne 0$, the smoothed Caputo gradient of a quadratic objective (for $\alpha \in (0, 1)$ and `∀ i, x i ≠ c i`) equals $\nabla f_j(x) + \gamma_{\alpha,\beta}\,\mathrm{diag}(H_j)(x - c)$, so both implications fail.
- **Counterexample**: `Papers.arxiv_2507_07674.lemma3_1_counterexample` in [SubproblemArmijo.lean](Papers/arxiv_2507_07674/SubproblemArmijo.lean) (strongly convex quadratic $f_1(x) = \frac{1}{2}(x - 1)^2$ with $c = 0$, $\alpha = 1/2$, $\beta = 1$: $x = 1$ is classical Pareto critical with $d(1) = -2/3 \ne 0$, while $x = 3/5$ satisfies $d(3/5) = 0$ without being classical Pareto critical).
- **Amended statements**: `Papers.arxiv_2507_07674.moaocfgdDir_eq_zero_iff_forall_sup'_inner_nonneg` and `Papers.arxiv_2507_07674.moaocfgd_epigraph_opt_eq_zero_iff_fractionalCritical` (fractional Gordan criticality for general functions), `Papers.arxiv_2507_07674.moaocfgdDir_quadratic_eq_zero_iff_isParetoCritical_diagTikhonov` (classical criticality of the diagonal Tikhonov objective under $\alpha \in (0, 1)$ and `∀ i, x i ≠ c i`), and `Papers.arxiv_2507_07674.moaocfgdDir_quadratic_eq_zero_iff_isParetoCritical` (equivalence when $\gamma_{\alpha,\beta} = 0$, $\alpha \in (0, 1)$, and `∀ i, x i ≠ c i`) in [SubproblemArmijo.lean](Papers/arxiv_2507_07674/SubproblemArmijo.lean).

### 5. Armijo Line-Search Feasibility on Unregularized Objectives (Section 3, Lemma 3, lines 215–227)

- **Source location**: `AOCFGD.tex` (`arXiv:2507.07674v1`), Section 3, Lemma 3, lines 215–227.
- **Note**: Lemma 3 states that for any non-critical point $x$, the Armijo inequality $f_j(x + \eta d(x)) \le f_j(x) + \sigma \eta t(x)$ holds for all sufficiently small $\eta > 0$. When $\gamma_{\alpha,\beta} \ne 0$, $d(x)$ need not be a descent direction for the unregularized objective $f_j$.
- **Counterexample**: `Papers.arxiv_2507_07674.lemma3_2_armijo_counterexample` in [ArmijoAlgorithm.lean](Papers/arxiv_2507_07674/ArmijoAlgorithm.lean) ($f_1(x) = \frac{1}{2}(x - 1)^2$, $c = 0$, $\alpha = 1/2$, $\beta = 1$, $\sigma = 1/2$, $x = 4/5$: $x$ is non-critical and $d(4/5) = -1/3 \ne 0$, yet $f_1(x + \eta d(x)) > f_1(x) > f_1(x) + \sigma \eta t(x)$ for every $\eta > 0$).
- **Amended statements**: `Papers.arxiv_2507_07674.exists_isArmijoStep_of_hasFDerivAt`, `Papers.arxiv_2507_07674.exists_isArmijoStep_diagTikhonovTaylorObj` (under $\alpha \in (0, 1)$ and `∀ i, x i ≠ c i`), and `Papers.arxiv_2507_07674.exists_isArmijoStep_quadratic_of_tikhonovWeight_eq_zero` (under $\gamma_{\alpha,\beta} = 0$, $\alpha \in (0, 1)$, and `∀ i, x i ≠ c i`) in [ArmijoAlgorithm.lean](Papers/arxiv_2507_07674/ArmijoAlgorithm.lean).

### 6. Linear Convergence Factor, Step-Size Range, and Weight Formula in Theorem 4.1 (Section 4, lines 270–378)

- **Source location**: `AOCFGD.tex` (`arXiv:2507.07674v1`), Section 4, Theorem 4.1, lines 270–378.
- **Discrepancies**:
  1. *Flipped update sign and growth factor $(1 + \eta / \kappa_{\alpha,\beta})^k$* (lines 285, 354–356): Because $1 + \eta / \kappa_{\alpha,\beta} > 1$ for $\eta > 0$, the literal bound grows exponentially, and the sign-flipped update $x^{k+1} = x^k - \eta_k d^k$ on line 354 increases the squared error rather than contracting.
  2. *Range of $\eta$ for $(1 - \eta/\kappa)^k$* (lines 281, 285): For $\eta \in \bigl(\frac{2\kappa}{\kappa + 1}, 2\bigr)$, the contraction factor is $|\eta - 1| = \eta - 1$ rather than $1 - \eta / \kappa$.
  3. *Regularization weight mismatch* (lines 273, 306, 321–329, 346–356): The text mixes $\gamma_\alpha = \frac{1-\alpha}{2-\alpha}$, $\gamma_\alpha + \beta$, and $\gamma_{\alpha,\beta} = \beta - \frac{1-\alpha}{2-\alpha}$ and omits $\lambda_j$ from the diagonal penalty on line 273; the actual smoothed Caputo gradient produces `weightedTikhonovMatrix` with weight $\gamma_{\alpha,\beta} = \beta - \frac{1-\alpha}{2-\alpha}$.
- **Counterexamples**:
  - `Papers.arxiv_2507_07674.thm5_plus_sign_divergence_counterexample` in [LinearConvergence.lean](Papers/arxiv_2507_07674/LinearConvergence.lean).
  - `Papers.arxiv_2507_07674.thm5_large_eta_counterexample` in [LinearConvergence.lean](Papers/arxiv_2507_07674/LinearConvergence.lean).
  - `Papers.arxiv_2507_07674.thm5_gamma_alpha_mismatch_counterexample` in [LinearConvergence.lean](Papers/arxiv_2507_07674/LinearConvergence.lean).
- **Amended statements**: `Papers.arxiv_2507_07674.thm5_tikhonov_contraction_sq` (sharp spectral contraction $\max(1 - \eta/\kappa, \eta - 1)^{2k}$ for all $\eta \in (0, 2)$), `Papers.arxiv_2507_07674.thm5_tikhonov_contraction_le_one` (contraction $(1 - \eta/\kappa)^{2k} \le (1 - \eta/\kappa)^k$ for $0 < \eta \le 2\kappa/(\kappa+1)$), `Papers.arxiv_2507_07674.thm5_tendsto_tikhonovSol`, and `Papers.arxiv_2507_07674.fixedWeightStep_eq_moaocfgdGradFamily` (under $\alpha \in (0, 1)$ and `∀ i, x i ≠ c i`) in [LinearConvergence.lean](Papers/arxiv_2507_07674/LinearConvergence.lean).

### 7. Multi-Stage Rate Formula, Inner-Iteration Specialization, and Finite-Stage Series Bound in Theorem 4.2 (Section 4, lines 380–484)

- **Source location**: `AOCFGD.tex` (`arXiv:2507.07674v1`), Section 4, Theorem 4.2, lines 380–389 and 469–484.
- **Discrepancies and formalization choices**:
  1. *Stage factor $R_s$* (line 383): $R_s = |1 + \eta_s / k_s|^{k_s/2}$ is strictly greater than $1$ for $\eta_s > 0$, incompatible with the assumption $R_s < \rho^k < 1$ on line 473; the actual spectral stage rate is $\max(1 - \eta_s/\kappa_s, \eta_s - 1)^{k_s}$.
  2. *Omitted difference factor in finite-stage bound* (line 477): The bound $\lim_{s \to \infty} \|x_s^k - x^*\| < C \rho^k / (1 - \rho^k)$ omits the uniform difference supremum $\sup_m |\gamma_m - \gamma_{m+1}|$ from the finite-stage geometric-series estimate (while the actual limit as $s \to \infty$ for fixed $k \ge 1$ is $0$ whenever $\gamma_s \to 0$).
  3. *Constant inner iteration count $k_s = k$ in asymptotic limits* (line 473): While the recursive finite-stage bounds `thm6_stage_error_bound` and `thm6_stage_error_bound_oneBased` hold for arbitrary stage-dependent inner iteration counts `k : ℕ → ℕ` (`k₁ : ℕ → ℕ`), the asymptotic limit theorems (`thm6_tendsto_inner`, `thm6_finite_stage_uniform_sum_bound`, `thm6_tendsto_stages_zero`, and `thm6_tendsto_joint_zero`) specialize the inner iteration schedule to a constant count `k_s = k` (`fun _ ↦ k`, with `1 ≤ k` where geometric contraction across stages is needed) under the uniform contraction bound `stageRate ... ≤ ρ ^ m` ($\rho \in [0, 1)$), matching the $k_s = k$ specialization on line 473 of `AOCFGD.tex`.
- **Counterexamples**:
  - `Papers.arxiv_2507_07674.thm6_literal_Rs_gt_one_counterexample` in [MultiStageCounterexamples.lean](Papers/arxiv_2507_07674/MultiStageCounterexamples.lean).
  - `Papers.arxiv_2507_07674.thm6_dropped_sup_diff_counterexample` in [MultiStageCounterexamples.lean](Papers/arxiv_2507_07674/MultiStageCounterexamples.lean).
- **Amended statements**: `Papers.arxiv_2507_07674.thm6_stage_error_bound` and `Papers.arxiv_2507_07674.thm6_stage_error_bound_oneBased` (arbitrary `k : ℕ → ℕ`) in [MultiStageRecursion.lean](Papers/arxiv_2507_07674/MultiStageRecursion.lean), and `Papers.arxiv_2507_07674.thm6_finite_stage_uniform_sum_bound`, `Papers.arxiv_2507_07674.thm6_tendsto_inner`, `Papers.arxiv_2507_07674.thm6_tendsto_stages_zero`, and `Papers.arxiv_2507_07674.thm6_tendsto_joint_zero` (constant inner iteration count `k_s = k`) in [MultiStageConvergence.lean](Papers/arxiv_2507_07674/MultiStageConvergence.lean).

## Source & Attribution

- **Title**: An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization Problems
- **Authors**: Barsha Shaw and Md Abu Talhamainuddin Ansary
- **Copyright**: Copyright © 2025 Barsha Shaw and Md Abu Talhamainuddin Ansary (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2507.07674](https://arxiv.org/abs/2507.07674) (`arXiv:2507.07674v1`, 2025-07-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: As provided in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the source work is offered as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated formalization adapted from the `arXiv:2507.07674v1` LaTeX preprint (`AOCFGD.tex`). The definitions and proofs are translated and formalized in Lean 4, with statement discrepancies documented and repaired in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Theoretical coverage**: All formalizable definitions and results from Sections 2, 3, and 4 of `AOCFGD.tex` (`arXiv:2507.07674v1`) are formalized inside `namespace Papers.arxiv_2507_07674`:
  - Unconstrained multi-objective Pareto efficiency, weak efficiency, directional-derivative criticality, and Gordan's alternative ([Criticality.lean](Papers/arxiv_2507_07674/Criticality.lean)).
  - Epigraph steepest-descent subproblem $SP_1(x)$, Slater strict feasibility, unique optimality, and KKT equivalence ([EpigraphSubproblem.lean](Papers/arxiv_2507_07674/EpigraphSubproblem.lean)).
  - Anchored two-sided Caputo fractional derivatives ([TwoSidedCaputo.lean](Papers/arxiv_2507_07674/TwoSidedCaputo.lean)), multivariate Caputo and smoothed Caputo gradients, Example 1, and Lemma 1 quadratic Taylor smoothing ([FractionalTaylor.lean](Papers/arxiv_2507_07674/FractionalTaylor.lean)).
  - Smoothed Caputo steepest-descent subproblems $P_1(x)$ and $SP_1(x)$, fractional vs. classical criticality (Lemma 2, [SubproblemArmijo.lean](Papers/arxiv_2507_07674/SubproblemArmijo.lean)), Armijo line search (Equation (7), Lemma 3), and Algorithm 3.1 backtracking step selection ([ArmijoAlgorithm.lean](Papers/arxiv_2507_07674/ArmijoAlgorithm.lean)).
  - Quadratic and least-squares MOP formulations, weighted Tikhonov matrices, positive definiteness, condition numbers, and fixed-point solution identities ([TikhonovSystem.lean](Papers/arxiv_2507_07674/TikhonovSystem.lean)).
  - Spectral contraction and linear convergence (Theorem 4.1, [LinearConvergence.lean](Papers/arxiv_2507_07674/LinearConvergence.lean)), resolvent Lipschitz stability of the Tikhonov path, and multi-stage adaptive-order convergence (Theorem 4.2, [MultiStageConvergence.lean](Papers/arxiv_2507_07674/MultiStageConvergence.lean)).
- **Examples and numerical benchmarks**: Section 2 Examples 2–3 ([WorkedExamples.lean](Papers/arxiv_2507_07674/WorkedExamples.lean)) and the mathematical models of Section 5 (the quadratic MOP and neural-network examples, compiled as Section 5 Examples 1–2 via a separate `Example` environment; fourth and fifth examples in the paper: quadratic MOP, Tikhonov condition-number reduction, ReLU non-differentiability, softmax, categorical cross-entropy convexity/nonnegativity, and two-objective neural-network loss, [NumericalBenchmarks.lean](Papers/arxiv_2507_07674/NumericalBenchmarks.lean)) are formalized together with deterministic benchmarks instantiating the proved theorems. Empirical Python/`cvxopt` timings, randomized sampling trials, and MNIST/CIFAR-10 neural-network training runs reported in Section 5 (Tables 1–3 and Figures 1–5) are empirical experiments outside the mathematical formalization scope.

## Section-to-Module Mapping

| Source section (`AOCFGD.tex`) | Module | Contents |
|:--- |:--- |:--- |
| Section 2 (Equation (1), lines 71–81) | [Criticality.lean](Papers/arxiv_2507_07674/Criticality.lean) | Criticality, weak/strict efficiency, Gordan's alternative, efficiency benchmark |
| Section 3 (Equations (2)–(6), lines 150–180) | [EpigraphSubproblem.lean](Papers/arxiv_2507_07674/EpigraphSubproblem.lean) | Epigraph subproblem $SP_1(x)$, Slater point, KKT equivalence, descent bounds |
| Section 2 (Caputo derivative definitions, lines 97–104) | [TwoSidedCaputo.lean](Papers/arxiv_2507_07674/TwoSidedCaputo.lean) | Anchored two-sided Caputo fractional derivative, linearity, reflection, polynomials |
| Section 2 (Example 1, Lemma 1, $\gamma_s$ sequence, lines 97–135) | [FractionalTaylor.lean](Papers/arxiv_2507_07674/FractionalTaylor.lean) | (Smoothed) Caputo gradients, Example 1, Lemma 1 quadratic Taylor smoothing |
| Section 3 (Lemma 2, lines 149–209) | [SubproblemArmijo.lean](Papers/arxiv_2507_07674/SubproblemArmijo.lean) | Smoothed Caputo subproblems $P_1(x)$/$SP_1(x)$ and criticality characterizations |
| Section 3 (Equation (7), Lemma 3, Algorithm 3.1, lines 210–244) | [ArmijoAlgorithm.lean](Papers/arxiv_2507_07674/ArmijoAlgorithm.lean) | Armijo line search feasibility, Lemma 3 counterexample, Algorithm 3.1 backtracking step |
| Section 4 (Equations (8)–(11), lines 245–275) | [TikhonovSystem.lean](Papers/arxiv_2507_07674/TikhonovSystem.lean) | Quadratic/least-squares MOPs, weighted Tikhonov matrices, condition numbers, fixed points |
| Section 4 (Theorem 4.1, lines 270–378) | [LinearConvergence.lean](Papers/arxiv_2507_07674/LinearConvergence.lean) | Spectral contraction, fixed-weight linear convergence, Theorem 4.1 counterexamples |
| Section 4 (Theorem 4.2, lines 380–472) | [MultiStageRecursion.lean](Papers/arxiv_2507_07674/MultiStageRecursion.lean) | Tikhonov resolvent Lipschitz stability and recursive multi-stage error bounds |
| Section 4 (Theorem 4.2, lines 389–484) | [MultiStageConvergence.lean](Papers/arxiv_2507_07674/MultiStageConvergence.lean) | Asymptotic inner, outer-stage, and joint convergence |
| Section 4 (Theorem 4.2, lines 380–484) | [MultiStageCounterexamples.lean](Papers/arxiv_2507_07674/MultiStageCounterexamples.lean) | Theorem 4.2 statement discrepancy counterexamples |
| Section 2 (Examples 2–3, lines 137–148) | [WorkedExamples.lean](Papers/arxiv_2507_07674/WorkedExamples.lean) | Strict convexity and minimizer of Example 2; nonsmoothness and minimizer of Example 3 |
| Section 5 (Equation (13), quadratic MOP & NN examples, lines 488–612) | [NumericalBenchmarks.lean](Papers/arxiv_2507_07674/NumericalBenchmarks.lean) | Quadratic MOP & conditioning benchmarks; ReLU/softmax/cross-entropy NN loss |
