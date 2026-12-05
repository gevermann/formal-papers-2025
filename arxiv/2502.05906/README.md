# Strategic Queues with Priority Classes (`arXiv:2502.05906v2`)

Lean 4 formalization of Maurizio D'Andrea and Marco Scarsini, *Strategic Queues with Priority Classes* (`arXiv:2502.05906v2`, `arXiv20250314.tex`, 2025), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled preprint `arXiv20250314.tex` (`arXiv:2502.05906v2`, 2025, Maurizio D'Andrea and Marco Scarsini, *Strategic Queues with Priority Classes*). Each item is accompanied by a compiling witness on the genuine queueing or Markov walk carrier in `Papers.arxiv_2502_05906` and a repaired formal statement.

---

### 1. Non-Strict Upper Inequality in the Semi-Strategic Threshold Bracket

- **Source location**: Section 3.1, proof of Theorem 3.2, equation (3.8).
- **Note**: The preprint characterizes the unique integer threshold $M_B^{\mathrm{eq}}$ by the double non-strict inequality
  $$\gamma(M_B^{\mathrm{eq}}) \le \frac{R_B \mu}{C_B} \le \gamma(M_B^{\mathrm{eq}} + 1).$$
  Because $\gamma(\rho, \cdot)$ is strictly increasing, whenever $R_B \mu / C_B = \gamma(\rho_A, m)$ for an integer $m \ge 1$, both $m - 1$ and $m$ satisfy the double non-strict inequality.
- **Counterexample witness**: `Papers.arxiv_2502_05906.eq_unique_value_nonunique_le_witness` in [`SemiStrategic.lean`](Papers/arxiv_2502_05906/SemiStrategic.lean) exhibits `R_B = 1`, `C_B = 2`, `λ_A = 1`, `μ = 2` (`0 < λ_A < μ`, `0 < C_B ≤ R_B μ`, `R_B μ / C_B = 1 = γ(1/2, 1)`), for which both `m = 0` and `m = 1` satisfy `γ(1/2, m) ≤ 1 ≤ γ(1/2, m + 1)`.
- **Formalization**: Replacing the right inequality with strict `<` ($\gamma(M_B^{\mathrm{eq}}) \le R_B \mu / C_B < \gamma(M_B^{\mathrm{eq}} + 1)$) uniquely determines $M_B^{\mathrm{eq}} = \lfloor \gamma^{-1}(\rho_A, R_B \mu / C_B) \rfloor$ (`theoNetBenefitSemiStrat_bracket`).

---

### 2. Typographical Exponent in Lemma C.3, Equation (C.4) (`v1` vs. `v2`)

- **Source location**: Appendix C, Lemma C.3, equation (C.4).
- **Note**: In `arXiv:2502.05906v2` (`arXiv20250314.tex`), equation (C.4) already uses the intended exponent $-n_A$ ($\rho_A^{-n_A} - 1$), matching `uTimeClosedForm` and the exact mean hitting time of `0` for `boundedWalkKernel` (`boundedWalk_meanSetHittingTime_zero`). In the earlier `v1` preprint, the displayed equation wrote $\rho_A^{L - n_A} - 1$ instead of $\rho_A^{-n_A} - 1$; for historical completeness, `uTimeClosedForm_text_counterexample` in [`FullyStrategic.lean`](Papers/arxiv_2502_05906/FullyStrategic.lean) records the `v1` evaluation at `L = 1`, `n_A = 1`, `λ_A = 1`, `μ = 2` (`1 ≠ 1 / 2`).

---

### 3. Class-`B` Externality on the Class-`A` Threshold in Global Social Optimization

- **Source location**: Section 5, equations (5.1)–(5.2).
- **Note**: For $R_A / C_A > R_B / C_B$, the preprint states that the global social planner admits up to $M_A^* = \lfloor n_A^* \rfloor$ (5.1) class-$A$ customers and enforces total occupancy threshold $B^* = \lfloor n^* \rfloor$ (5.2) for class-$B$ customers. While $K_B = B^*$ is indeed globally optimal over all $K_B \le K_A$ for every fixed $K_A \ge B^*$ (`globalOptWelfare_maximized_right`) and $(M_A^*, B^*)$ is jointly optimal when $\lambda_B = 0$ (`globalOptWelfare_maximized_left_of_lamB_zero`), when $\lambda_B > 0$ admitting additional class-$A$ customers lowers the stationary probability that the $A$-queue lies below $K_B$, creating a negative externality on future class-$B$ surplus $W_B^{(0)}(K_B)$. Consequently, $(M_A^*, B^*)$ does not generally maximize two-class social welfare over $K_A$.
- **Counterexample witness**: `Papers.arxiv_2502_05906.globalOpt_joint_threshold_counterexample` in [`GlobalOptWelfare.lean`](Papers/arxiv_2502_05906/GlobalOptWelfare.lean) exhibits `R_A = 11 / 5`, `C_A = 1`, `R_B = 2`, `C_B = 1`, `λ_A = 1`, `λ_B = 1`, `μ = 2` (satisfying all standing and Section 5 assumptions, including `C_A = C_B` and `R_B / C_B < R_A / C_A`), where `M_A^* = 3` and `B^* = 2`, yet `W(3, 2) = 407 / 225 < 193 / 105 = W(2, 2)`.
- **Formalization**: The exact marginal welfare identity `globalOptWelfare_succ_left_sub` shifts the class-$A$ threshold parameter from $R_A \mu / C_A$ to $(R_A \mu - W_B^{(0)}(K_B)) / C_A$. Defining `globalOptAThresholdAdj` via this shifted root restores full joint optimality over all $K_B \le K_A$ (`globalOptWelfare_maximized_joint`).

---

### 4. Domain Restriction $K_A \ge B^*$ When $C_B > C_A$ in Global Social Optimization

- **Source location**: Section 5.
- **Note**: Even though $B^* \le M_A^*$ holds under $R_B / C_B \le R_A / C_A$ (`globalOptBThreshold_le_AThreshold`), when $C_B > C_A$ the class-$B$ externality shift $W_B^{(0)}(B^*)$ can pull the welfare-maximizing class-$A$ threshold below $B^*$, so pairs $(K_A, K_B)$ with $K_A < B^*$ can achieve strictly higher social welfare than every pair with $K_A \ge B^*$.
- **Counterexample witness**: `Papers.arxiv_2502_05906.globalOpt_below_BThreshold_counterexample` in [`GlobalOptWelfare.lean`](Papers/arxiv_2502_05906/GlobalOptWelfare.lean) exhibits `R_A = 2`, `C_A = 1`, `R_B = 28`, `C_B = 16`, `λ_A = 1`, `λ_B = 1`, `μ = 2` (`R_B / C_B = 7 / 4 < 2 = R_A / C_A`), where `B^* = M_A^* = 2`, yet `W(1, 1) = 23 / 3` strictly exceeds `W(K_A, K_B) ≤ 160 / 21` for every `(K_A, K_B)` with `2 ≤ K_A` and `K_B ≤ K_A`.
- **Formalization**: Evaluating the $B$-adjusted threshold `globalOptAThresholdAdj` over all $K_B \le K_A$ without imposing $K_A \ge B^*$ captures the global maximum (`globalOptWelfare_maximized_joint`).

---

### 5. Utilization Symbol in the Upper-Triangle Hitting Probability Formula (Equation (6.5))

- **Source location**: Section 6, equation (6.5).
- **Note**: For $\rho \neq 1$, equation (6.5) writes
  $$\eta(i, n - M_A^* + 1) = \frac{1 - \rho^{M_A^* - i}}{1 - \rho_A^{M_A^* + 1}}\,\eta(0, n - M_A^*),$$
  with $\rho_A = \lambda_A / \mu$ in the denominator instead of the combined utilization $\rho = (\lambda_A + \lambda_B) / \mu$ governing the upper triangle of Figure 2.
- **Counterexample witness**: `Papers.arxiv_2502_05906.erratum_eta_in_M_add_one` in [`ClassOptTrapezoid.lean`](Papers/arxiv_2502_05906/ClassOptTrapezoid.lean) evaluates `M = 1`, `n = 2`, `i = 0`, `λ_A = 1`, `λ_B = 1`, `μ = 4`: the exact trapezoid hitting probability is `η(0, 2) = 10 / 17`, whereas the expression with denominator `1 - ρ_A^{M + 1}` gives `8 / 17 ≠ 10 / 17`.
- **Formalization**: Using denominator `1 - ρ^{M + 1}` (`trapHitZeroProb_row`) holds for all `0 ≤ i < M`.

---

### 6. Service-Rate Factor in the Blue-Diagonal Expected Time at $\rho = 1$ (Equation (6.6))

- **Source location**: Section 6, equation (6.6).
- **Note**: In the $\rho = 1$ case of equation (6.6), the leading term is written $M_A^*$ instead of $M_A^* / (2\mu)$ (dimensionally missing the $1 / (2\mu)$ factor present in the $\rho \neq 1$ branch).
- **Counterexample witness**: `Papers.arxiv_2502_05906.erratum_E_n_planner_B_rho_one` in [`ClassOptTrapezoid.lean`](Papers/arxiv_2502_05906/ClassOptTrapezoid.lean) evaluates `M = 1`, `n = 2`, `λ_A = 1`, `λ_B = 1`, `μ = 2` (`ρ = 1`): `κ(0, 2) = 9 / 17`, whereas `M + (1 / (M + 1)) * κ(0, 1) = 87 / 68 ≠ 9 / 17`.
- **Formalization**: Using leading term `M / (2 * μ)` (`trapExpectedTime_blue_diagonal`) matches `κ(i, n - i)` for all `0 ≤ i < M`.

---

### 7. Missing Sojourn Term and Corner Drift in the Section 6 Linear System for $\kappa$

- **Source location**: Section 6, displayed recurrence system for $\kappa$.
- **Note**: The linear recurrence system for the expected waiting time $\kappa$ omits the one-step mean holding time $+ 1 / (\lambda_A + \lambda_B + \mu)$ on every non-absorbing state and includes a spurious $+ \lambda_B / (\lambda_A + \lambda_B + \mu)$ term in the equation for $\kappa(M_A^*, n - M_A^*)$.
- **Counterexample witness**: `Papers.arxiv_2502_05906.erratum_kappa_system_missing_sojourn` in [`ClassOptTrapezoid.lean`](Papers/arxiv_2502_05906/ClassOptTrapezoid.lean) verifies at `M = 1`, `n = 2`, `λ_A = 1`, `λ_B = 2`, `μ = 4` that `trapExpectedTime` violates both the `(0, n - M)` equation without `+ 1 / (λ_A + λ_B + μ)` and the `(M, n - M)` equation with `+ λ_B / (λ_A + λ_B + μ)`.
- **Formalization**: Adding `+ 1 / (λ_A + λ_B + μ)` on all non-absorbing states and omitting the spurious `+ λ_B / (λ_A + λ_B + μ)` term at `(M, n - M)` yields the exact system `trapExpectedTime_system`, which uniquely determines `trapExpectedTime` (`trapExpectedTime_eq_of_system`).

---

### 8. Upper-Triangle Expected Waiting Time Row Formula at $\rho = 1$

- **Source location**: Section 6, displayed formula for $\kappa(i, n - M_A^* + 1)$ when $\rho = 1$.
- **Note**: For $\rho = 1$ and $0 \le i < M_A^*$, the preprint writes
  $$\kappa(i, n - M_A^* + 1) = (M_A^* - 1)(M_A^* + 1) + \frac{M_A^* - i}{M_A^* + 1}\,\kappa(0, n - M_A^*),$$
  instead of $(i + 1)(M_A^* - i) / (2\mu) + \frac{M_A^* - i}{M_A^* + 1}\,\kappa(0, n - M_A^*)$.
- **Counterexample witness**: `Papers.arxiv_2502_05906.erratum_kappa_rho_one_row` in [`ClassOptTrapezoid.lean`](Papers/arxiv_2502_05906/ClassOptTrapezoid.lean) evaluates `M = 1`, `n = 2`, `i = 0`, `λ_A = 1`, `λ_B = 1`, `μ = 2` (`ρ = 1`): `κ(0, 2) = 9 / 17`, whereas `(M - 1)(M + 1) + (M / (M + 1)) * κ(0, 1) = 19 / 68 ≠ 9 / 17`.
- **Formalization**: Replacing `(M - 1)(M + 1)` with `(i + 1)(M - i) / (2 * μ)` (`trapExpectedTime_row`) holds for all `0 ≤ i < M`.

---

### 9. Right-Endpoint Boundary Behavior at $(M_A^*, n - M_A^*)$ on the Blue Diagonal

- **Source location**: Section 6, equation (6.6) and surrounding 1D upper-triangle reduction.
- **Note**: The preprint applies the 1D upper-triangle reduction to every point $(n_A, n - n_A)$ on the blue diagonal, including the right endpoint $(M_A^*, n - M_A^*)$. However, in Figure 2 at $(M_A^*, n - M_A^*)$, class-$A$ arrivals are blocked by Anastasia-Paris's threshold $M_A^*$ and self-loop at $(M_A^*, n - M_A^*)$ rather than exiting the trapezoid, whereas only class-$B$ arrivals exit.
- **Counterexample witness**: `Papers.arxiv_2502_05906.erratum_blue_diagonal_right_endpoint` in [`ClassOptTrapezoid.lean`](Papers/arxiv_2502_05906/ClassOptTrapezoid.lean) evaluates `M = 1`, `n = 2`, `λ_A = 1`, `λ_B = 1`, `μ = 2` at `(M, n - M) = (1, 1)`: `η(1, 1) = 8 / 17 ≠ 6 / 17 = (1 / (M + 1)) * η(0, 1)` and `κ(1, 1) = 12 / 17 ≠ 9 / 17 = M / (2 * μ) + (1 / (M + 1)) * κ(0, 1)`.
- **Formalization**: Restricting the 1D upper-triangle factorization to `0 ≤ i < M` (`trapHitZeroProb_blue_diagonal`, `trapExpectedTime_blue_diagonal`) and coupling `(M, n - M)` through the reduced rectangle system (`trapHitZeroProb_eq_of_rect_system`, `trapExpectedTime_eq_of_rect_system`) uniquely determines both `η` and `κ` across the entire trapezoid.

## Source & Attribution

- **Title**: *Strategic Queues with Priority Classes*
- **Author(s)**: Maurizio D'Andrea, Marco Scarsini
- **Copyright**: Copyright © 2025 Maurizio D'Andrea, Marco Scarsini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.05906 (`arXiv:2502.05906v2`); arXiv cs.GT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All results are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- The formalization covers every mathematical definition, lemma, proposition, theorem, corollary, and proof argument across Sections 2–6 and Appendices B–C of `arXiv20250314.tex` (`arXiv:2502.05906v2`). Section 7 is qualitative prose discussing future extensions to three or more priority classes and contains no formal theorem statements.
- Several displayed formulas and optimality claims in `arXiv:2502.05906v2` require mild boundary or formula repairs (such as strict `<` on the right of the integer bracket in Section 3.1, the `B`-adjusted class-`A` threshold in Section 5 when `λ_B > 0`, and the sojourn/endpoint terms in the Section 6 trapezoid walk equations). Every discrepancy is documented in `## Formalization Notes` together with a compiling counterexample witness on the genuine queueing or Markov walk carrier and the corresponding amended theorem.

## Module Map

- [`Papers/arxiv-2502.05906.lean`](Papers/arxiv_2502_05906/): Top-level umbrella re-exporting all formalization modules in `Papers.arxiv_2502_05906`.
- [`Model.lean`](Papers/arxiv_2502_05906/Model.lean) (Section 2): Universal Naor welfare-margin function `gamma` and its inverse `gammaThreshold`, homogeneous $M/M/1/K$ equilibrium and social optimum (`naorEquilibriumThreshold`, `naorSocialOptThreshold`), exponential minimum/race probabilities, Poisson superposition, and the uniformized continuous hitting-time identity `lintegral_continuousHittingTime_eq_meanSetHittingTime_div`.
- [`GamblerRuin.lean`](Papers/arxiv_2502_05906/GamblerRuin.lean) (Appendices B–C): Two-barrier ruin probability (`theoGamblerRuin1`), finite-barrier expected duration (`theoGamblerRuin2`), one-sided infinite-barrier expected durations (`corGamblerRuinRight`, `corGamblerRuinLeft`), minimal nonnegative linear systems for countable-state Markov hitting probabilities and mean hitting times (`hittingProbEq_and_minimal`, `meanHittingTime_and_minimal`), and closed-form mean hitting times for the reflected 1D bounded walk (`boundedWalk_meanSetHittingTime_zero`) and 2D rectangular walk (`rectangleWalk_meanSetHittingTime_zero`).
- [`SemiStrategic.lean`](Papers/arxiv_2502_05906/SemiStrategic.lean) (Section 3): Low-priority customer service probability `semiStratServeProb`, expected sojourn time `semiStratExpectedTime`, payoff factorization `semiStratPayoff_eq_mul_gamma` (Lemma 3.1), unique bracket characterization `theoNetBenefitSemiStrat_bracket`, equilibrium threshold equivalence `theoNetBenefitSemiStrat`, and global barrier optimality `semiStratBarrierPayoff_optimal` (Theorem 3.2).
- [`FullyStrategic.lean`](Papers/arxiv_2502_05906/FullyStrategic.lean) (Section 4 & Appendix C): Baseline no-reneging sojourn time `fullyStratNoRenegingTime`, `v1` counterexample `uTimeClosedForm_text_counterexample` for equation (C.4), and the 2D rectangular walk barrier payoff `rectWalkBarrierPayoff` with finite-state Bellman comparison and uniqueness principles.
- [`FullyStrategicRegime1.lean`](Papers/arxiv_2502_05906/FullyStrategicRegime1.lean) (Section 4, Theorem 4.1): Regime 1 (`R_B / C_B < E(M_A, 0)`) unique real root `fullyStratRealRoot1`, integer threshold `fullyStratThreshold1 < M_A`, and global 2D Bellman optimality `theoThresholdFS1_optimal`.
- [`FullyStrategicRegime2.lean`](Papers/arxiv_2502_05906/FullyStrategicRegime2.lean) (Section 4, Theorem 4.2, Claim 4.3, Remark 4.4): Regime 2 (`E(M_A, 0) ≤ R_B / C_B`) thresholds `fullyStratV` and `fullyStratT = M_A + V_B`, monotonicity `cl_G_increasing` of `G` on `[V_B, T_B - 1]`, 2D rectangular walk identification `rectWalk_regime2_formulas`, global 2D Bellman optimality `theoOptThresholdB_optimal`, and observable sufficient statistics `fullyStrat_observable_sufficient_stats`.
- [`GlobalOpt.lean`](Papers/arxiv_2502_05906/GlobalOpt.lean) (Section 5): Unconstrained social planner thresholds `globalOptAThreshold` (`M_A^*`) and `globalOptBThreshold` (`B^*`), LCFS equivalence `globalOptBThreshold_lcfs_iff`, 2D threshold queueing Markov chain `globalOptKernel` on `GlobalOptState K_A K_B`, unique stationary distribution `globalOptStationaryPMF` via Perron–Frobenius irreducibility, and exact cut-balance marginals.
- [`GlobalOptWelfare.lean`](Papers/arxiv_2502_05906/GlobalOptWelfare.lean) (Section 5): Two-class stationary social welfare `globalOptWelfare`, exact decomposition `globalOptWelfare_eq_naor_add`, exact marginal increment formulas, right-hand optimality `globalOptWelfare_maximized_right` of `B^*`, left-hand optimality `globalOptWelfare_maximized_left_of_lamB_zero` at `λ_B = 0`, `B`-adjusted joint optimality `globalOptWelfare_maximized_joint`, and counterexamples `globalOpt_joint_threshold_counterexample` and `globalOpt_below_BThreshold_counterexample`.
- [`ClassOpt.lean`](Papers/arxiv_2502_05906/ClassOpt.lean) (Section 6): Class-`A` planner optimal threshold `theoAClassOpt` (Theorem 6.1), low-ratio (`R_B / C_B < R_A / C_A`) class-`B` planner optimality `classOptBThresholdLow_lcfs_barrier_optimal`, 2D trapezoid random walk `trapezoidWalkKernel` on `TrapState M n`, hitting probability `trapHitZeroProb` (`η`), expected waiting time `trapExpectedTime` (`κ`), and full boundary-value uniqueness.
- [`ClassOptTrapezoid.lean`](Papers/arxiv_2502_05906/ClassOptTrapezoid.lean) (Section 6): 7-case boundary-value linear systems `trapHitZeroProb_system` and `trapExpectedTime_system`, 1D upper-triangle reductions (`trapHitZeroProb_upper_triangle`, `trapExpectedTime_upper_triangle`, `trapHitZeroProb_blue_diagonal`, `trapExpectedTime_blue_diagonal`), reduced rectangle-system uniqueness, and counterexample witnesses for the five Section 6 statement discrepancies.
