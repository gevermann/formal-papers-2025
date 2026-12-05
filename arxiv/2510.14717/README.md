# Seesaw: Accelerating Training by Balancing Learning Rate and Batch Size Scheduling (`arXiv:2510.14717v1`)

## Formalization Notes

The notes below record minor mathematical discrepancies identified in the compiled LaTeX source of *Seesaw: Accelerating Training by Balancing Learning Rate and Batch Size Scheduling* (`arXiv:2510.14717v1`, `arxiv.tex`), together with the concrete counterexamples formalized in `Papers/arxiv-2510.14717/ErrataCounterexamples.lean` and the repairs used in our proofs.

1. **Additive noise covariance matrix in Appendix A.1 (`arxiv.tex:390-391`)**:
   - **Source text**: The unnumbered $\mathbf{\Sigma}_{t+1}$ recursion and Equation (6) print the additive label-noise contribution to the iterate covariance $\mathbf{\Sigma}_{t+1}$ and rotated covariance $\mathbf{M}_{t+1}$ as $+\frac{\eta^2}{B}\sigma^2 \mathbf{I}$ (proportional to the identity matrix).
   - **Mathematical detail**: Since the mini-batch label noise term in `arxiv.tex:389` is $-\frac{\eta}{B}\sum_{i=1}^B \mathbf{x}_i \varepsilon_i$ with $\mathbf{x}_i \sim \mathcal{N}(0, \mathbf{H})$ and $\varepsilon_i \sim \mathcal{N}(0, \sigma^2)$ independent, its covariance is $\frac{\eta^2 \sigma^2}{B}\mathbf{H}$ (and $\frac{\eta^2 \sigma^2}{B}\mathbf{\Lambda}$ after rotation), which matches the diagonal vector recursion $+\frac{\eta^2 \sigma^2}{B}\lambda$ written in `arxiv.tex:399`.
   - **Resolution**: `sgdCovStep` and `rotatedCovStep` in `Papers/arxiv-2510.14717/Defs.lean` use `(η^2 * sigmaSq / B) • H` and `(η^2 * sigmaSq / B) • Matrix.diagonal lam`, preserving exact consistency with `diag_rotatedCovStep_eq_sgdDiagStep`.

2. **Single-step bounded-risk variance coefficient `(1 + 2c)` vs. `(1 + 4c)` (`arxiv.tex:542`)**:
   - **Source text**: In the proof of Theorem 1 (`arxiv.tex:542`), the paper bounds
     $$\mathbf{A}_k \mathbf{m}_{t-1} + \frac{\eta^2 \sigma^2}{B \alpha_1^{2k} \beta_1^k}\lambda \le \left(\mathbf{I} - \frac{\eta}{\alpha_1^k}\mathbf{\Lambda}\right)^2 \mathbf{m}_{t-1} + (1 + 2c)\frac{\eta^2 \sigma^2}{B \alpha_1^{2k} \beta_1^k}\lambda.$$
   - **Mathematical detail**: Expanding $\mathbf{A}_k \mathbf{m}_{t-1}$ yields two rank-one/diagonal quadratic terms: $\frac{\eta^2}{B \alpha_1^{2k} \beta_1^k}(\lambda \lambda^\top \mathbf{m}_{t-1})$ and $\frac{\eta^2}{B \alpha_1^{2k} \beta_1^k}\mathbf{\Lambda}^2 \mathbf{m}_{t-1}$. Under $\mathcal{R}(\mathbf{w}_{t-1}) = \frac{1}{2}\langle \lambda, \mathbf{m}_{t-1}\rangle + \frac{\sigma^2}{2} \le c\sigma^2$, each term is bounded by $2c\sigma^2 \lambda$ (since $\lambda_i^2 m_{t-1,i} \le \lambda_i \langle \lambda, \mathbf{m}_{t-1}\rangle \le 2c\sigma^2 \lambda_i$), so their sum contributes $4c$ rather than $2c$.
   - **Counterexample & resolution**: `counterexample_single_step_two_c` (`Papers/arxiv-2510.14717/ErrataCounterexamples.lean`) exhibits a 1D instance (`λ_0 = 1, σ^2 = 1, η = 0.01, B = 1, c = 2, m_0 = 3`) violating `(1 + 2c)`. `sgdDiagStep_le_of_boundedRisk` in `Papers/arxiv-2510.14717/Lemmas.lean` uses `(1 + 4c)`, yielding valid final constants `4(1 + 4c)` and `4.04(1 + 4c)` in `sgd_bounded_risks`.

3. **Intermediate lower-bound geometric-series inequality outside the linear regime (`arxiv.tex:605, 617`)**:
   - **Source text**: In `arxiv.tex:605` (and symmetrically `arxiv.tex:617`), the proof bounds
     $$\frac{1}{2}\frac{\eta \sigma^2}{B \alpha_2^k \beta_2^k}\left[\mathbf{I} - \left(\mathbf{I} - \frac{\eta}{\alpha_2^k}\mathbf{\Lambda}\right)^{2\beta_1^k}\right]\mathbf{1} \ge \frac{1}{4}\frac{\eta^2 \sigma^2}{B}\left(\frac{\beta_1}{\alpha_2^2 \beta_2}\right)^k \lambda.$$
   - **Mathematical detail**: Using $1 - (1 - u)^{2m} \ge m u$ holds only in the linear regime $m u = (\beta_1 / \alpha_2)^k \eta \lambda_i \le 1$; when $\beta_1 > \alpha_2$ and $k$ is large, $1 - (1 - u)^{2\beta_1^k} \to 1$ while $(\beta_1/\alpha_2)^k \to \infty$.
   - **Counterexample & resolution**: `counterexample_lower_bound_step_605` (`Papers/arxiv-2510.14717/ErrataCounterexamples.lean`) exhibits a concrete violation at `α_1 = 1, β_1 = 4, α_2 = 2, β_2 = 2, k = 10`. Rather than passing through $(\beta_1 / (\alpha_2^2 \beta_2))^k$, `block_noise_upper` and `block_noise_lower` in `Papers/arxiv-2510.14717/Lemmas.lean` compare the two block geometric sums directly via Lemma 3 (`contraction_rhs_nat` and `contraction_lhs_nat`), which holds uniformly across both the linear and saturated regimes.

4. **Intermediate upper-bound geometric-series inequality omitting the numerator factor (`arxiv.tex:628`)**:
   - **Source text**: In `arxiv.tex:628`, the proof bounds the finite geometric sum $\sum_{i=0}^{\beta_1^k - 1}(1 - 1.01 \eta \lambda_j / \alpha_2^k)^{2i}$ by its infinite-series upper bound without retaining the numerator factor $1 - (1 - 1.01 \eta \lambda_j / \alpha_2^k)^{2\beta_1^k}$, writing $(\alpha_1 \alpha_2)^{-k}$ on the right-hand side instead of $(\alpha_1^k \beta_2^k)^{-1}$.
   - **Counterexample & resolution**: `counterexample_upper_bound_step_628` (`Papers/arxiv-2510.14717/ErrataCounterexamples.lean`) exhibits a concrete violation at `α_1 = 1, β_1 = 2, α_2 = 2, β_2 = 1, k = 2`. `block_noise_lower` in `Papers/arxiv-2510.14717/Lemmas.lean` retains the exact finite-sum factor $1 - (1 - 1.01 \eta \lambda_j / \alpha_2^k)^{2\beta_1^k}$.

5. **Stage-index typography in unrolled double sums (`arxiv.tex:597, 608, 620, 632`)**:
   - **Source text**: Inside the inner sum $\sum_{i=0}^{P_r - 1}$ for stage $r \in \{1, \dots, k\}$, `arxiv.tex:597, 608, 620, 632` print the decay rate as $\alpha_2^k$ (or $\alpha_1^k$) rather than the stage-$r$ rate $\alpha_2^r$ (or $\alpha_1^r$) from `arxiv.tex:587`.
   - **Resolution**: `runPhases_upper_bound` and `runPhases_lower_bound` in `Papers/arxiv-2510.14717/Lemmas.lean` induct directly over stages `s = 0, …, k` using the exact stage-`s` learning rate `phaseLR`.

6. **Effective step-size and non-divergence hypotheses in Corollary 1 (`arxiv.tex:342`)**:
   - **Source text**: `arxiv.tex:342` states $\eta \le 0.01 / \operatorname{Tr}(\mathbf{H})$ and $\alpha_1, \alpha_2, \beta_1, \beta_2 > 1$ with $\alpha_1 \sqrt{\beta_1} = \alpha_2 \sqrt{\beta_2}$.
   - **Mathematical detail**: Because variance-dominated normalized SGD (Appendix B, Equation (8)) reduces to SGD with effective base learning rate $\tilde{\eta} = \eta \sqrt{B} / \sqrt{\sigma^2 \operatorname{Tr}(\mathbf{H})}$ and effective decay factors $\tilde{\alpha}_i = \alpha_i / \sqrt{\beta_i}$, applying Theorem 1 requires $\tilde{\eta} \le 0.01 / \operatorname{Tr}(\mathbf{H})$ and the non-divergence condition $\alpha_i \ge \sqrt{\beta_i}$ from Lemma 4.
   - **Counterexample & resolution**: `counterexample_corollary_342_hypotheses` (`Papers/arxiv-2510.14717/ErrataCounterexamples.lean`) exhibits parameters satisfying `arxiv.tex:342` (`η = 0.01 ≤ 0.01 / Tr(H)`, `B = 10000`, `(α_1, β_1) = (2, 9)`, `(α_2, β_2) = (3, 4)`) where $\tilde{\eta} = 1 > 0.01 / \operatorname{Tr}(\mathbf{H})$ and $\alpha_1 < \sqrt{\beta_1}$. `normalized_sgd_bounded_risks` in `Papers/arxiv-2510.14717/MainTheorems.lean` includes the explicit hypotheses `eta * Real.sqrt B / Real.sqrt (sigmaSq * H.trace) ≤ 0.01 / H.trace` and `Real.sqrt (b_i : ℝ) ≤ alpha_i`.

7. **Formalization modeling adjustments**:
   - **Integer batch-ramp factors (`b1, b2 : ℕ`)**: In `sgd_bounded_excess_risks`, `sgd_bounded_risks`, and `normalized_sgd_bounded_risks`, the batch-ramp factors `b1, b2 : ℕ` (with `1 ≤ b1, b2`) are restricted to natural numbers rather than arbitrary reals $\beta_1, \beta_2 > 1$ so that the per-phase step counts `b_2^s * P s` and `b_1^s * P s` are well-defined integer iteration counts (while generalizing `1 ≤ alpha_i` and `0 ≤ c`).
   - **Phase indexing of `AllPhasesBoundedRisk`**: `AllPhasesBoundedRisk` enforces `PhaseBoundedRisk` starting from phase `s = 0` through `k` (treating phase `0` as starting at $t_0$), together with the post-phase-`k` bounded-risk condition.
   - **Exact equality in `IsVarianceDominated`**: Rather than formalizing the asymptotic equivalence $\mathbb{E}\|\mathbf{g}_t\|^2 \eqsim \sigma^2 / B_t$ in Assumption 2, `IsVarianceDominated` models the variance-dominated regime via Appendix B's explicit equality `gradSq k j = (sigmaSq / B k) * trH` (matching the paper's convention $\mathbb{E}\|\mathbf{g}_t\|^2 = \frac{\sigma^2}{B}\operatorname{Tr}(\mathbf{H})$ in Appendix B).

## Source & Attribution

- **Title**: *Seesaw: Accelerating Training by Balancing Learning Rate and Batch Size Scheduling*
- **Author(s)**: Alexandru Meterez, Depen Morwani, Jingfeng Wu, Costin-Andrei Oncescu, Cengiz Pehlevan, Sham Kakade
- **Copyright**: Copyright © 2026 Alexandru Meterez, Depen Morwani, Jingfeng Wu, Costin-Andrei Oncescu, Cengiz Pehlevan, Sham Kakade (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14717 (`arXiv:2510.14717v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This formalization covers every mathematical definition, construction, lemma, proposition, theorem, corollary, and proof in `arXiv:2510.14717v1` (`arxiv.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

- **Algorithm 1 (`alg:seesaw`, Section 2.1)**: Exact step-by-step learning-rate and batch-size update rule `seesawSchedule`, closed-form exponential counts (`seesawSchedule_closed_form`), and the invariant $\eta_t \sqrt{B_t} = \eta_0 \sqrt{B_0}$ (`seesawSchedule_invariant`).
- **Maximum Theoretical Speedup under Cosine Decay (`lem:max_speedup`, Section 2.2)**: Continuous-time serial step count $\int_0^T \cos(\frac{\pi t}{2T})\,dt = \frac{2T}{\pi}$ (`cosine_continuousStepCount_eq`), relative serial runtime reduction $1 - \frac{2}{\pi}$ (`maxTheoreticalSpeedup_eq`), and numerical bounds $0.363 < 1 - \frac{2}{\pi} < 0.364$ (`maxTheoreticalSpeedup_approx`).
- **1D Normalized Gradient Descent Oscillation (Section 2.3)**: Exact 2-cycle oscillation $x_{2n} = x_0$, $x_{2n+1} = x_0 - \eta h$ for $\mathcal{L}(x) = \frac{1}{2} h x^2$ with $0 < x_0 < \eta h$ (`ngd1D_two_cycle`).
- **Theorem 1 — SGD Equivalence (`thm:sgd_bounded_risks`, Section 4.1 & Appendix A)**: Eigenbasis rotation of the Gaussian linear regression iterate covariance recursion (`rotateCov_sgdCovStep`, `diag_rotatedCovStep_eq_sgdDiagStep`), bias-variance decomposition (`sgdDiagIterate_eq_bias_add_variance`), inverse-eigenvalue geometric-series bounds (`inv_lambda_lower`, `inv_lambda_upper`), two-sided contraction bounds (`contraction_rhs`, `contraction_lhs`), multi-phase unrolling (`runPhases_upper_bound`, `runPhases_lower_bound`), and two-sided excess and population risk equivalence (`sgd_bounded_excess_risks`, `sgd_bounded_risks`) with explicit constants $4(1 + 4c)$ and $4.04(1 + 4c)$.
- **Corollary 1 — Normalized SGD Equivalence (`cor:normalized_sgd_bounded_risks`, Section 4.1 & Appendix B)**: Exact decomposition of $\mathbb{E}\|\mathbf{g}_t\|^2$ into mean and variance components (`nsgdGradSecondMoment_eq_mean_add_var`), exact reduction to rescaled SGD under variance dominance (`nsgd_reduces_to_sgd_of_variance_dominated`), and two-sided risk equivalence (`normalized_sgd_bounded_risks`).
- **Divergence Conditions (`lem:divergence_conditions`, Appendix B.1)**: Unconditional proof from the exact quadratic recursion that $\alpha < \sqrt{\beta}$ causes the excess risk to diverge to $+\infty$ (`nsgd_divergence_of_alpha_lt_sqrt_beta`).

Empirical LLM training experiments and ablations on 150M/300M/600M-parameter models (Section 1.2, Section 3, and Appendices C–E) are experimental evaluations rather than mathematical theorems and are outside the scope of the Lean formalization.

## Module Structure

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv-2510.14717.lean` | Root umbrella importing all modules of `Papers.arxiv_2510_14717`. |
| `Papers/arxiv-2510.14717/Defs.lean` | Population and excess risks, orthogonal eigenbasis rotation, covariance/diagonal SGD recursions, phase schedules, and NSGD second-moment definitions. |
| `Papers/arxiv-2510.14717/Lemmas.lean` | Inverse-eigenvalue bounds (`lem:inv_lambda`), contraction comparisons (`lem:contractions`), single-step bounded-risk bounds, and multi-phase unrolling. |
| `Papers/arxiv-2510.14717/MainTheorems.lean` | Theorem 1 (`sgd_bounded_risks`), NSGD-to-SGD variance-dominated reduction, Corollary 1 (`normalized_sgd_bounded_risks`), and a 2D non-vacuity witness. |
| `Papers/arxiv-2510.14717/SchedulersAndSpeedup.lean` | Algorithm 1 (`seesawSchedule`), Lemma `lem:max_speedup`, Lemma `lem:divergence_conditions`, and the 1D NGD 2-cycle oscillation. |
| `Papers/arxiv-2510.14717/ErrataCounterexamples.lean` | Compiling 1D counterexamples documenting minor intermediate proof inequalities and omitted hypothesis bounds in `arXiv:2510.14717v1`. |
