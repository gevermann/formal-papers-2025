# FOCUS: First Order Concentrated Updating Scheme (`arXiv:2501.12243v1`)

Lean 4 formalization of the mathematical theory, optimizer dynamics, multiplicative-noise
analysis, loss-landscape geometry, and online convex optimization convergence analysis from:

> Yizhou Liu, Ziming Liu, and Jeff Gore, *FOCUS: First Order Concentrated Updating Scheme*,
> `arXiv:2501.12243v1` (21 January 2025), https://arxiv.org/abs/2501.12243.

## Formalization Notes

1. **Missing Weight-Monotonicity Assumption in Online Convex Optimization Regret Bound (`Section 4 Theorem 4.2 \label{thm:main}` and `Appendix C Theorem C.3 \label{eq:rbound}`, eqs. (17)–(18), `arXiv:2501.12243v1`)**
   - **Location**: `FOCUS.tex` (`arXiv:2501.12243v1`), Section 4 Theorem 4.2 (`\label{thm:main}`, lines 308–316) and Appendix C Theorem C.3 (`\label{eq:rbound}`, proof eqs. (17)–(18) at lines 658–673).
   - **Note**: In Appendix C eq. (17) (`\label{eq:innerp}`, line 659), the proof first replaces the denominator factor $(1 - \beta_{1,t})^{-1}$ in the quadratic distance term by $(1 - \beta_1)^{-1}$ before summing, which does not preserve the inequality when $(\theta_{t,i} - \theta^*_i)^2 < (\theta_{t+1,i} - \theta^*_i)^2$. Then, in eq. (18) (lines 669–672), the proof drops the nonpositive final boundary term and rewrites the first sum via summation by parts as
     $$
     \sum_{i=1}^d \frac{|m_{1,i}|}{2\eta(1-\beta_1)}(\theta_{1,i} - \theta^*_{,i})^2 + \sum_{i=1}^d \sum_{t=2}^T \frac{1}{2(1-\beta_1)}(\theta_{t,i} - \theta^*_{,i})^2 \left(\frac{|m_{t,i}|}{\eta_t} - \frac{|m_{t-1,i}|}{\eta_{t-1}}\right)
     $$
     and bounds $(\theta_{t,i} - \theta^*_{,i})^2 \le D_\infty^2$ term-by-term inside the inner sum to obtain a telescoping bound of $\frac{1}{2\eta(1-\beta_1)} D_\infty^2 G_\infty \sqrt{T}$ per coordinate. Bounding $(\theta_{t,i} - \theta^*_{,i})^2$ above by $D_\infty^2$ inside a weighted difference requires every coefficient $\frac{|m_{t,i}|}{\eta_t} - \frac{|m_{t-1,i}|}{\eta_{t-1}}$ (or, with exact time-dependent denominators, $w_{t,i} - w_{t-1,i}$ where $w_{t,i} := \frac{|m_{t,i}|}{2\eta_t(1-\beta_{1,t})}$) to be nonnegative for all $2 \le t \le T$ and all $1 \le i \le d$. Because the first moment $m_{t,i}$ is an exponential moving average of gradients whose sign can oscillate, $|m_{t,i}|$ and $w_{t,i}$ need not be nondecreasing in $t$, and the positive variation $\sum_{t=2}^T \max(w_{t,i} - w_{t-1,i}, 0)$ can grow as $\Theta(T^{3/2})$ rather than $O(\sqrt{T})$. Consequently, the stated $O(\sqrt{T})$ regret bound does not hold without an additional monotonicity assumption.
   - **Formal Counterexample**: [`focus_regret_bound_counterexample`](Papers/arxiv_2501_12243/ConvergenceCounterexample.lean) and [`projectedFocus_regret_bound_counterexample`](Papers/arxiv_2501_12243/ConvergenceCounterexample.lean) construct an explicit $1$-dimensional online convex optimization instance on `EuclideanSpace ℝ (Fin 1)` over the compact convex feasible box $\mathcal{F} = \{\theta \mid 0 \le \theta_0 \le 1\}$ ($D = D_\infty = 1$), with linear convex differentiable losses $L_t(\theta) = g_t \theta_0$ ($g_t = 1$ for odd $t$, $g_t = -1/100$ for even $t$, so $|g_t| \le 1 = G_\infty$), strictly positive admissible hyperparameters $\eta = 1/2$, $\beta_1 = 1/100$, $\beta_2 = 1/2$, $\gamma = 1/1000$, $\lambda_\beta = 1/10$, $\lambda_\gamma = 1/10$, unique minimizer $\theta^* = 0 \in \mathcal{F}$, and horizon $T = 49$. Every iterate $\theta_t$ ($1 \le t \le 49$) stays strictly inside $[0.48, 0.99] \subset (0, 1)$, so unprojected and box-projected FOCUS coincide, yet the realized static regret satisfies $R(49) \ge \frac{1176}{100} = 11.76 > 11.65 > \mathrm{focusClaimedRegretBound}$.
   - **Repairs**:
     1. *Conditional $O(\sqrt{T})$ repair*: [`focus_regret_bound_of_monotone_weights`](Papers/arxiv_2501_12243/RegretBounds.lean) and [`projectedFocus_regret_bound_of_monotone_weights`](Papers/arxiv_2501_12243/RegretBounds.lean) establish the exact claimed $O(\sqrt{T})$ upper bound under the explicit hypothesis that $w_{t-1,i} \le w_{t,i}$ for all $t \in \{2, \dots, T\}$ and $i \in \{1, \dots, d\}$.
     2. *Positive-variation repair*: [`focus_regret_bound_variation`](Papers/arxiv_2501_12243/RegretBounds.lean) and [`projectedFocus_regret_bound_variation`](Papers/arxiv_2501_12243/RegretBounds.lean) establish the exact variation-based bound for all admissible trajectories.
     3. *Unconditional repaired regret bounds*: [`focus_regret_bound_unconditional`](Papers/arxiv_2501_12243/RegretBounds.lean) and [`projectedFocus_regret_bound_unconditional`](Papers/arxiv_2501_12243/RegretBounds.lean) replace $\sqrt{T}$ in the first term by $\sum_{t=2}^T \sqrt{t} \le (T - 1)\sqrt{T}$ for all admissible trajectories without weight monotonicity.

## Source & Attribution

- **Title**: *FOCUS: First Order Concentrated Updating Scheme*
- **Author(s)**: Yizhou Liu, Ziming Liu, Jeff Gore
- **Copyright**: Copyright © 2025 Yizhou Liu, Ziming Liu, Jeff Gore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12243 (`arXiv:2501.12243v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**:
  - All mathematical definitions, equations, optimizer dynamics, multiplicative-noise expectations,
    landscape differential geometry, and convergence proofs from `arXiv:2501.12243v1`
    (`FOCUS.tex`) are formalized.
  - Because the unconditioned $O(\sqrt{T})$ regret bound stated in Theorem 4.2
    and Appendix C Theorem C.3 admits a counterexample when the diagonal
    preconditioning weights $|m_{t,i}| / (2 \eta_t (1 - \beta_{1,t}))$ decrease between steps
    (formalized in [`focus_regret_bound_counterexample`](Papers/arxiv_2501_12243/ConvergenceCounterexample.lean) and
    [`projectedFocus_regret_bound_counterexample`](Papers/arxiv_2501_12243/ConvergenceCounterexample.lean)), the
    convergence formalization provides both the exact conditional $O(\sqrt{T})$ theorem under
    nondecreasing preconditioning weights
    ([`focus_regret_bound_of_monotone_weights`](Papers/arxiv_2501_12243/RegretBounds.lean),
    [`projectedFocus_regret_bound_of_monotone_weights`](Papers/arxiv_2501_12243/RegretBounds.lean)) and the unconditional
    repaired regret bounds ([`focus_regret_bound_variation`](Papers/arxiv_2501_12243/RegretBounds.lean),
    [`focus_regret_bound_unconditional`](Papers/arxiv_2501_12243/RegretBounds.lean),
    [`focus_regret_bound_linear`](Papers/arxiv_2501_12243/RegretBounds.lean)). See `## Formalization Notes`.
  - Empirical training runs on synthetic grids, MNIST MLPs, and GPT-2 (125M) reported in Section 3
    and Appendix A–B are empirical experiments rather than mathematical theorems; all mathematical
    models and metrics associated with those sections are formalized.

## Source-to-Lean Correspondence

| Source Reference (`FOCUS.tex`, `arXiv:2501.12243v1`) | Lean Module & Declarations |
|:--- |:--- |
| Section 2.2, eq. (1), Appendix A.1 eq. (8), Fig. 1(c), Fig. 4, Fig. 6 left | [`Landscape2D.lean`](Papers/arxiv_2501_12243/Landscape2D.lean): `rotU`, `rotV`, `rotEquiv`, `toyLoss`, `toyLossVec`, `canonicalToyLoss`, `toyLoss_valleyFloor`, `tendsto_toyLoss_valleyFloor_atBot`, `hasFDerivAt_toyLossVec`, `gradient_toyLossVec`, `gradient_toyLossVec_ne_zero`, `orthDir`, `deriv_toyLossVec_orthDir`, `secondDeriv_toyLossVec_orthDir_eq`, `secondDeriv_toyLossVec_orthDir_strictMono` |
| Section 2.2 eq. (4) | [`Landscape2D.lean`](Papers/arxiv_2501_12243/Landscape2D.lean): `signumImprovement`, `signumImprovement_pos_iff`, `signumImprovement_neg_iff` |
| Section 6, eq. (7) | [`Landscape2D.lean`](Papers/arxiv_2501_12243/Landscape2D.lean): `freeEnergy`, `freeEnergy_strictAnti_entropy`, `freeEnergy_strictMono_energy` |
| Appendix B, Fig. 6 | [`LandscapeAxial.lean`](Papers/arxiv_2501_12243/LandscapeAxial.lean): `axialToyLoss`, `axialToyLoss_valleyFloor`, `tendsto_axialToyLoss_valleyFloor_atBot`, `deriv_axialToyLoss_orth`, `secondDeriv_axialToyLoss_orth_eq`, `secondDeriv_axialToyLoss_orth_strictMono`, `hasFDerivAt_axialToyLoss`, `gradient_axialToyLoss`, `gradient_axialToyLoss_ne_zero`, `axialToyLoss_zero_eq_toyLossVec`, `canonicalAxialToyLoss100` |
| Section 2.3, Algorithm 1, Section 3.2 | [`Optimizer.lean`](Papers/arxiv_2501_12243/Optimizer.lean): `FocusParams`, `FocusParams.IsAdmissible`, `FocusParams.const`, `focusDefaultParams`, `focusOcoDefaultParams`, `FocusState`, `FocusState.init`, `focusOcoStepSize`, `focusBeta1At`, `focusGammaAt`, `focusParamAvgHat`, `focusStep`, `focusRollout`, `focusOcoRollout`, `focusParamAvg_eq_sum`, `focusParamAvgHat_const`, `focusParamAvgHat_step_init`, `focusStep_init_attraction_zero`, `focusStep_params_sub_of_sign_eq`, `focusStep_params_sub_of_sign_neg`, `abs_focusStep_params_sub_le`, `focusStep_eq_signum_of_gamma_zero`, `focusStep_eq_signumStep`, `focusRollout_eq_signumRollout` |
| Section 2.2 eqs. (2)–(3) and multiplicative gradient noise analysis | [`NoiseComparison.lean`](Papers/arxiv_2501_12243/NoiseComparison.lean): `integral_adamFirstMomentHat_const_mul_noise`, `integral_adamSecondMomentHat_const_mul_noise`, `adam_expected_snr_eq`, `adam_expected_snr_strictAnti`, `sign_signumRollout_const_mul_noise`, `abs_signumRollout_const_mul_noise_step_sub` |
| Section 4 Definition 4.1, Appendix C Lemma C.1, Lemma C.2 | [`ProjectedOptimizer.lean`](Papers/arxiv_2501_12243/ProjectedOptimizer.lean): `boxClamp`, `sq_boxClamp_sub_add_sq_le`, `sq_boxClamp_sub_le`, `projectedFocusStep`, `projectedFocusRollout`, `projectedFocusOcoRollout`, `lossGradOracle`, `focusOcoTraj`, `projectedFocusOcoTraj`, `convex_sub_le_inner_gradient`, `abs_focusRollout_init_firstMoment_le`, `abs_projectedFocusRollout_init_firstMoment_le`, `focusPrecondWeight`, `focusClaimedRegretBound`, `focusVariationRegretBound`, `focusUnconditionalRegretBound` |
| Section 4 Theorem 4.2, Appendix C Theorem C.3 | [`RegretBounds.lean`](Papers/arxiv_2501_12243/RegretBounds.lean) & [`ConvergenceCounterexample.lean`](Papers/arxiv_2501_12243/ConvergenceCounterexample.lean): `focus_regret_bound_of_monotone_weights`, `projectedFocus_regret_bound_of_monotone_weights`, `focus_regret_bound_variation`, `projectedFocus_regret_bound_variation`, `focus_regret_bound_unconditional`, `projectedFocus_regret_bound_unconditional`, `focus_regret_bound_linear`, `focus_regret_bound_counterexample`, `projectedFocus_regret_bound_counterexample`, `exists_focus_regret_nonvacuous` |
