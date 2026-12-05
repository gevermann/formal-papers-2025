# Estimating Sequences with Memory for Minimizing Convex Non-smooth Composite Functions (`arXiv:2510.02965`)

Lean 4 formalization of the mathematical definitions, algorithms, and convergence theorems of Endrit Dosti, Sergiy A. Vorobyov, and Themistoklis Charalambous, *Estimating Sequences with Memory for Minimizing Convex Non-smooth Composite Functions* (`arXiv:2510.02965`, submitted 2025-10-03), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All section, theorem/lemma, and line references below refer to the compiled source `SFGMCompositeObjective.tex` (`arXiv:2510.02965`, submitted 2025-10-03). Each discrepancy below is accompanied by a compiling counterexample on `EuclideanSpace ℝ (Fin 1)` and an amended theorem proved under standard Lean axioms.

### 1. Section II, Theorem 2 (lines 196–204): Initial Suboptimality Bound for Nonsmooth Composite Objectives

- **Compiled statement**: Theorem 2 states that for a general convex composite objective $F(\boldsymbol{x}) = f(\boldsymbol{x}) + \tau g(\boldsymbol{x})$ (Section II, lines 116–122) and any feasible starting point $\boldsymbol{x}_0$,
  $$F(\boldsymbol{x}_0) - F(\boldsymbol{x}^*) \leq \frac{L_0}{2} \|\boldsymbol{x}_0 - \boldsymbol{x}^*\|^2.$$
- **Note**: When $g$ is non-differentiable at $\boldsymbol{x}^*$, $F(\boldsymbol{x}_0) - F(\boldsymbol{x}^*)$ scales linearly in $\|\boldsymbol{x}_0 - \boldsymbol{x}^*\|$, whereas $\frac{L_0}{2}\|\boldsymbol{x}_0 - \boldsymbol{x}^*\|^2$ scales quadratically.
- **Counterexample (`Papers.arxiv_2510_02965.counterexample_initial_gap_nonsmooth` in `Preliminaries.lean`)**: For $n = 1$, $f \equiv 0$, $g(x) = |x_0|$, $\tau = 1$, $L_0 = 1$, $x_0 = 1$, and $x^* = 0$, all standing hypotheses hold yet $F(x_0) - F(x^*) = 1 > \frac{1}{2} = \frac{L_0}{2}\|x_0 - x^*\|^2$.
- **Amended statements (`Preliminaries.lean`, `Convergence.lean`)**:
  - After one composite gradient step $T_{L_0}(\boldsymbol{x}_0)$ (the standard composite estimating-sequence initialization), $F(T_{L_0}(\boldsymbol{x}_0)) - F(\boldsymbol{x}^*) \leq \frac{L_0}{2}\|\boldsymbol{x}_0 - \boldsymbol{x}^*\|^2$ (`compositeObjective_compositeGradMap_sub_le`, `compositeGradMap_initial_energy_le`).
  - When the full objective $F$ itself has an $L_0$-Lipschitz gradient, the unstepped bound $F(\boldsymbol{x}_0) - F(\boldsymbol{x}^*) \leq \frac{L_0}{2}\|\boldsymbol{x}_0 - \boldsymbol{x}^*\|^2$ holds (`compositeObjective_sub_le_of_hasLipschitzGrad`, `smooth_initial_energy_le`).

### 2. Section III, Lemma 3 (lines 287–315, 690–791): Memory Coefficients and Dropped Terms in $\xi_k$

- **Compiled statement**: Lemma 3 asserts that $\phi_{k+1}^* = (1 - \alpha_k)\phi_k^* + \alpha_k \xi_k$ preserves the canonical quadratic form $\Phi_k(\boldsymbol{x}) = \phi_k^* + \frac{\gamma_k}{2}\|\boldsymbol{x} - \boldsymbol{v}_k\|^2 - \psi_k(\boldsymbol{x})$ (Section III, lines 256–260) with $\xi_k$ defined by the Lemma 3 value-update formula.
- **Note**: In the published $\xi_k$ formula, the sum $\sum_{j=1}^{k-1} \beta_{j,k}\gamma_j \|\boldsymbol{y}_k - \boldsymbol{v}_j\|^2$ omits the factor $\frac{1}{2}$ present in $\psi_k(\boldsymbol{y}_k)$, drops $-\Psi/\alpha_k$ and negative cross-terms from expanding $\frac{\gamma_{k+1}}{2}\|\boldsymbol{v}_{k+1} - \boldsymbol{y}_k\|^2$, and retains extraneous non-negative terms such as $\frac{(1-\alpha_k)\gamma_k}{\alpha_k \gamma_{k+1}}\|\boldsymbol{x}_{\Phi_k}^* - \boldsymbol{v}_k\|^2$. Consequently, when $\beta_{j,k} > 0$, the published $\xi_k$ strictly overestimates the exact value update and violates the Definition 1 estimating-sequence upper bound.
- **Counterexample (`Papers.arxiv_2510_02965.counterexample_lemma3_paperXi` in `EstimatingSequences.lean`)**: An explicit `Fin 1` instance with $\beta_{1,2} = 1/2$ proves `exactXi < paperXi` at $k = 2$ and shows that the resulting canonical function violates the Definition 1 upper bound at $k = 3$.
- **Amended statements (`EstimatingSequences.lean`)**:
  - `estPhi_eq_canonicalPhi` establishes exact canonical quadratic preservation $\Phi_k(\boldsymbol{x}) = \phi_k^* + \frac{\gamma_k}{2}\|\boldsymbol{x} - \boldsymbol{v}_k\|^2 - \psi_k(\boldsymbol{x})$ for all $k$ using the exact value update `exactXi`.
  - `exactXi_eq_paperXi_of_zero_memory` proves that in the zero-memory regime $\beta = 0$ (where $\boldsymbol{x}_{\Phi_k}^* = \boldsymbol{v}_k$), `paperXi` and `exactXi` coincide identically.

### 3. Section IV, Theorem 3 (lines 428–435, 793–797): Memory Term Sign and Non-Monotone Backtracking

- **Compiled statement**: Theorem 3 asserts that Algorithm 1 generates iterates $\{\boldsymbol{x}_k\}_k$ satisfying
  $$F(\boldsymbol{x}_k) - F(\boldsymbol{x}^*) \leq \lambda_k \left(F(\boldsymbol{x}_0) - F(\boldsymbol{x}^*) + \frac{\gamma_0}{2}\|\boldsymbol{x}_0 - \boldsymbol{x}^*\|^2\right) - (1 - \lambda_k)\psi_k(\boldsymbol{x}^*).$$
- **Mathematical discrepancies**:
  1. **Positive memory weights**: With positive memory weights satisfying the memory curvature budget $\sum_{j=1}^{k-1} \beta_{j,k}\gamma_j \leq \min(\gamma_k, \mu)$ and the published $\xi_k$ formula, the invariant $F(\boldsymbol{x}_k) \leq \Phi_k^*$ fails and subtracting $(1 - \lambda_k)\psi_k(\boldsymbol{x}^*)$ produces a right-hand side strictly smaller than $F(\boldsymbol{x}_k) - F(\boldsymbol{x}^*)$.
  2. **Non-monotone backtracking ($\eta_d < 1$)**: Algorithm 1 permits $\eta_d \in [0, 1]$ (line 397). When $\eta_d < 1$, the line search can accept $L_k < \mu_{\hat{f}}$, yielding $\alpha_k = \sqrt{\gamma_{k+1}/L_k} > 1$ and $\lambda_{k+1} = (1 - \alpha_k)\lambda_k < 0$.
- **Counterexamples (`Counterexamples.lean`)**:
  - `counterexample_thm3_positive_memory` constructs a `Fin 1` quadratic instance with $\beta_{1,2} = 1$ satisfying the memory curvature budget where the stated bound fails at $k = 2$.
  - `counterexample_sfgm_etaD_lt_one_alpha_gt_one` constructs a `Fin 1` Elastic-Net instance with $\eta_d = 1/16$ where $L_1 = 1/4 < 1 = \mu_{\hat{f}}$, $\alpha_1 = 2 > 1$, $\lambda_2 = -1/2 < 0$, and the stated bound fails at $k = 2$.
- **Amended statements (`Algorithm.lean`, `Convergence.lean`)**:
  - `mu_le_of_acceptsStep_of_ne` and `muFHat_le_sfgmAcceptedLip_or_isMinOn` show that any accepted step with $L_k < \mu_{\hat{f}}$ must already be a fixed point $T_{L_k}(\boldsymbol{y}_k) = \boldsymbol{y}_k$, hence an exact global minimizer; under monotone backtracking ($\eta_d = 1$) with $\mu_{\hat{f}} \leq L_0$, `muFHat_le_sfgmAcceptedLip_of_etaD_one` guarantees $\mu_{\hat{f}} \leq L_k$ at every step.
  - `sfgm_sub_le_zero_memory`, `sfgm_exists_isMinOn_or_sub_le_zero_memory`, and `sfgm_sub_le_zero_memory_of_etaD_one` establish the repaired suboptimality bound for $\beta = 0$.

### 4. Section IV, Lemma 4 (lines 439–455, 798–922): Decay Bounds for $\lambda_k$

- **Compiled statement**: Lemma 4 states that for all $k \geq 0$:
  1. If $\gamma_0 \in [0, \mu_{\hat{f}})$, then $\lambda_k \leq \dfrac{2\mu_{\hat{f}}}{L_k \left(e^{\frac{k+1}{2}\sqrt{\sigma_k/L_k}} - e^{-\frac{k+1}{2}\sqrt{\sigma_k/L_k}}\right)^2} \leq \dfrac{2}{(k+1)^2}$.
  2. If $\gamma_0 \in [2\mu_{\hat{f}}, 3L_0 + \mu_{\hat{f}}]$, then $\lambda_k \leq \dfrac{4\mu_{\hat{f}}}{(\gamma_0 - \mu_{\hat{f}})\left(e^{\frac{k+1}{2}\sqrt{\sigma_k/L_k}} - e^{-\frac{k+1}{2}\sqrt{\sigma_k/L_k}}\right)^2} \leq \dfrac{4L_k}{(\gamma_0 - \mu_{\hat{f}})(k+1)^2}$.
- **Mathematical discrepancies**:
  1. For $\gamma_0 = 0$, $\mu_{\hat{f}} = 1$, $L_k = 4$, and $\beta = 0$, at $k = 1$ we have $\alpha_0 = 1/4$ and $\lambda_1 = 3/4 > 1/2 = 2/(1 + 1)^2$.
  2. In the second interval, replacing the uniform ratio $\mu_{\hat{f}} / L_{\max}$ inside the hyperbolic-sine denominator by the step-dependent ratio $\sigma_k / L_k$ violates the inequality when $\sigma_k > \mu_{\hat{f}}$ (because $\sinh$ is strictly increasing on $[0, \infty)$).
- **Counterexamples (`ScalarSchedule.lean`)**:
  - `counterexample_lemma4_first_interval` witnesses $\lambda_1 = 3/4 > 2/(1 + 1)^2$ for $\gamma_0 = 0, \mu_{\hat{f}} = 1, L_k = 4, \beta = 0$.
  - `counterexample_lemma4_second_interval` witnesses failure at $k = 2$ for $\gamma_0 = 28, \mu_{\hat{f}} = 1, L_k = 10, \beta_{1,2} = 5/32$ satisfying the memory curvature budget.
- **Amended statements (`ScalarSchedule.lean`)**:
  - `estLambda_le_sinh_of_gt_mu` and `estLambda_le_inv_sq_of_gt_mu` establish the hyperbolic-sine and $O((k+1)^{-2})$ bounds with $\mu_{\hat{f}} / L_{\max}$ in the denominator for all $\gamma_0 \in (\mu_{\hat{f}}, 3L_{\max} + \mu_{\hat{f}}]$.
  - `estLambda_le_pow_of_pos_le_mu`, `estLambda_le_inv_sq_of_pos_le_mu`, and `estLambda_le_of_gamma_zero` establish sharp geometric and $O(k^{-2})$ decay bounds for $0 < \gamma_0 \leq \mu_{\hat{f}}$ and $\gamma_0 = 0$.

### 5. Section IV, Theorem 4 (lines 461–477, 924–927): Step-Dependent Lipschitz Estimate in Convergence Rate

- **Compiled statement**: Theorem 4 substitutes Lemma 4 and Theorem 2 into Theorem 3 with $(L_0 + \gamma_0)$ in the numerator and $L_k \left(e^{\frac{k+1}{2}\sqrt{\sigma_k/L_k}} - e^{-\frac{k+1}{2}\sqrt{\sigma_k/L_k}}\right)^2$ in the denominator.
- **Note**: When $L_0 < L_{\hat{f}}$, the backtracking line search increases $L_1 > L_0$ on the first outer iteration, so using $(L_0 + \gamma_0)$ and $L_k$ in place of $(L_{\max} + \gamma_0)$ and $L_{\max}$ makes the stated upper bound strictly smaller than $F(\boldsymbol{x}_1) - F(\boldsymbol{x}^*)$.
- **Counterexample (`Papers.arxiv_2510_02965.counterexample_thm4_underestimated_L0` in `Counterexamples.lean`)**: For $n = 1$, $\hat{f}(x) = 2\|x\|^2$ ($L_{\hat{f}} = 4$, $\mu_{\hat{f}} = 1$), $\hat{g} = 0$, $x_0 = 1$, $L_0 = 1$, $\gamma_0 = 0$, $\eta_u = 8$, $\eta_d = 1$, and $\beta = 0$, the first outer iteration accepts $L_1 = 8$ and $x_1 = 1/2$, giving $F(x_1) - F(x^*) = 1/2$, whereas the published bound evaluates to $1 / (8 (e^{\sqrt{1/8}} - e^{-\sqrt{1/8}})^2) \leq 1/4 < 1/2$.
- **Amended statements (`Convergence.lean`)**: `sfgm_rate_second_interval_prestep`, `sfgm_rate_pos_le_mu_prestep`, `sfgm_rate_gamma_zero_prestep` (and their `*_smooth` and `*_dichotomy_*` variants) establish accelerated convergence rates across all three initialization regimes using $L_{\max} = \max(\eta_d L_0, \eta_u L_{\hat{f}})$ and $\mu_{\hat{f}}$ in the rate expressions.

## Source & Attribution

- **Title**: *Estimating Sequences with Memory for Minimizing Convex Non-smooth Composite Functions*
- **Author(s)**: Endrit Dosti, Sergiy A. Vorobyov, Themistoklis Charalambous
- **Copyright**: Copyright © 2025 Endrit Dosti, Sergiy A. Vorobyov, Themistoklis Charalambous (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.02965 (`arXiv:2510.02965`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

- **Axioms**: Every theorem in `Papers.arxiv_2510_02965` is proved unconditionally from the definitions using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalized Theory (Sections II–IV & Section V.A)**:
  - **Section II (`Preliminaries.lean`)**: Composite objective $F(x) = f(x) + \tau g(x)$ on `EuclideanSpace ℝ (Fin n)`, Euclidean proximal operator $\mathrm{prox}_{\tau g}$, strong convexity transfer, quadratic-composite majorizer $m_L(y; x)$, composite gradient mapping $T_L(y)$, reduced composite gradient $r_L(y)$, tight composite lower bound (Theorem 1), repaired initial suboptimality bounds (Theorem 2), and the first-order affine search subspace $\mathcal{Q}$.
  - **Section III (`ScalarSchedule.lean`, `EstimatingSequences.lean`, `Algorithm.lean`)**: Generalized composite estimating sequences (Definition 1), suboptimality gap bound (Lemma 1), recursive estimating functions $\Phi_k$ (Lemma 2), parabolic memory functionals $\psi_k$, canonical quadratic representation and center/value recursions (Lemma 3), linear coupling iterate $y_k$, and Algorithm 1 with finite backtracking termination.
  - **Section IV (`ScalarSchedule.lean`, `Counterexamples.lean`, `Convergence.lean`)**: Sharp decay bounds for $\lambda_k$ (Lemma 4) and accelerated convergence rates for $F(x_k) - F(x^*)$ across all three curvature initialization regimes $\gamma_0 = 0$, $\gamma_0 \in (0, \mu_{\hat{f}}]$, and $\gamma_0 \in [2\mu_{\hat{f}}, 3L_{\max} + \mu_{\hat{f}}]$ (Theorems 3 and 4), together with asymptotic convergence of $F(x_k)$ and $x_k$ to the global minimizer $x^*$.
  - **Section V.A (`ElasticNet.lean`, `Convergence.lean`)**: Exact analytical characterization of the Elastic-Net regularized linear least-squares objective, coordinatewise soft-thresholding proximal map, KKT optimality conditions, and an end-to-end convergence instantiation on a 2D diagonal benchmark at its nonsmooth $\ell_1$ kink minimizer $(9/11, 0)$.
- **Scope Conditions & Statement Discrepancies**:
  - Several compiled statements in `arXiv:2510.02965` require refined hypotheses (zero memory $\beta = 0$ in the canonical value recursion and convergence theorems, composite pre-step or smooth initialization in Theorem 2, monotone backtracking $\eta_d = 1$ with $\mu_{\hat{f}} \leq L_0$ or exact-minimizer early-termination dichotomy for $L_k \geq \mu_{\hat{f}}$, and uniform $L_{\max}$ in the rate denominators). All five discrepancies are shown not to hold as written via explicit `Fin 1` counterexamples and repaired in full; see `## Formalization Notes`.
  - Empirical simulation plots (`Fig. 1–3`) and empirical logistic-loss experiments in Section V.B are numerical evaluations rather than mathematical theorems and are not formalized.

## Module Map

- `Papers/arxiv-2510.02965.lean` — Root umbrella importing all paper modules.
- `Papers/arxiv-2510.02965/Preliminaries.lean` — Section II composite optimization setup, proximal map, strong convexity transfer, Theorems 1–2, and first-order search set.
- `Papers/arxiv-2510.02965/ScalarSchedule.lean` — Definition 1, Lemma 1, coupled scalar schedules, hyperbolic-sine bounds, and Lemma 4 decay estimates.
- `Papers/arxiv-2510.02965/EstimatingSequences.lean` — Lemma 2, parabolic memory functionals, Lemma 3 canonical form preservation, linear coupling, and one-step descent.
- `Papers/arxiv-2510.02965/Algorithm.lean` — Backtracking line search, fixed-point optimality, and Algorithm 1 outer-loop trajectory construction.
- `Papers/arxiv-2510.02965/ElasticNet.lean` — Section V.A Elastic-Net least-squares objective, soft-thresholding proximal operator, KKT characterization, and 2D nonsmooth benchmark.
- `Papers/arxiv-2510.02965/Counterexamples.lean` — Explicit `Fin 1` counterexamples for Section IV convergence claims.
- `Papers/arxiv-2510.02965/Convergence.lean` — Amended Theorems 3 and 4, asymptotic convergence, and end-to-end 2D Elastic-Net benchmark convergence.
