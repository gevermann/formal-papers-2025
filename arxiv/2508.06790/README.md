# Risk Aware Reservoir Control for Safer Urban Traffic Networks (`arXiv:2508.06790`)

Lean 4 formalization of the mathematical model, stochastic safety analysis, steady-state optimization, and bang-bang event-triggered MPC results from *Risk Aware Reservoir Control for Safer Urban Traffic Networks* by Alexander Hammerl, Wen-long Jin, Ravi Seshadri, Thomas Kjær Rasmussen, and Otto Anker Nielsen (`arXiv:2508.06790`, source file `trb_template.tex`). All theorems are proved in Lean 4 with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement and derivation discrepancies identified in the compiled LaTeX source `trb_template.tex` (*Risk Aware Reservoir Control for Safer Urban Traffic Networks*, `arXiv:2508.06790`). Each entry gives the exact source location, an understated summary of the discrepancy, a Lean 4 counterexample on genuine mathematical carriers satisfying the paper's standing assumptions, and the proved sharp/amended statement.

---

### 1. Missing Covariance Term in the Second-Moment ODE (`lines 344–351`, Eq. (18))

- **Source statement**: In Section 3 (`trb_template.tex`, lines 344–351), the paper derives
  $$\frac{d}{dt}\mathbb{E}\bigl[(N^{\mathrm{acc}}(t) - N^{\mathrm{acc}}(t_k))^2\bigr] = \mathbb{E}\bigl[2(N^{\mathrm{acc}}(t^-) - N^{\mathrm{acc}}(t_k)) + 1\bigr] \cdot [\lambda_A(t) + \lambda_B(t)]$$
  and substitutes $m(t) = \mathbb{E}[N^{\mathrm{acc}}(t) - N^{\mathrm{acc}}(t_k)]$ to obtain $\dot{s}(t) = (2m(t) + 1)[\lambda_A(t) + \lambda_B(t)]$ (Eq. (18)).
- **Note**: Because the self-exciting Hawkes intensity $\lambda_A(t) + \lambda_B(t)$ depends on past accident counts $N^{\mathrm{acc}}(s)$ when $\beta_r > 0$, it is random and positively correlated with $N^{\mathrm{acc}}(t^-) - N^{\mathrm{acc}}(t_k)$. Factoring the expectation omits the strictly positive covariance term $2\,\mathrm{Cov}\bigl(N^{\mathrm{acc}}(t^-) - N^{\mathrm{acc}}(t_k), \lambda_A(t) + \lambda_B(t)\bigr)$. Furthermore, for any deterministic intensity trajectories $(\lambda_A, \lambda_B)$, the ODE pair $\dot{m} = \lambda_A + \lambda_B$, $\dot{s} = (2m + 1)(\lambda_A + \lambda_B)$ with $m(t_k) = s(t_k) = 0$ solves identically to $s(t) = m(t)^2 + m(t)$, yielding the Poisson identity $s(t) - m(t)^2 = m(t)$ rather than overdispersed Hawkes variance.
- **Lean counterexample**: `Papers.arxiv_2508_06790.exists_positive_selfExcitation_covariance_ne` in `HawkesSafety.lean` constructs an explicit probability measure `P` on `Bool` with accident indicator $X \in \{0, 1\}$ and self-exciting intensity $Y = \lambda_0 + \beta X$ ($\beta > 0$), proving $0 < \mathrm{Cov}(X, Y) = \beta / 4$ and $\mathbb{E}[(2X + 1)Y] \ne (2\mathbb{E}[X] + 1)\mathbb{E}[Y]$.
- **Amended statements**: `integral_two_mul_add_one_mul` (exact identity $\mathbb{E}[(2X + 1)Y] = (2\mathbb{E}[X] + 1)\mathbb{E}[Y] + 2\,\mathrm{Cov}(X, Y)$), `integral_two_mul_add_one_mul_eq_iff`, and `secondMoment_sub_mean_sq_eq_mean` ($s(t) - m(t)^2 = m(t)$ along deterministic ODE solutions) in `HawkesSafety.lean`.

---

### 2. Omitted Terms in the Between-Jump Intensity ODE (`line 403`)

- **Source statement**: In Section 4 (`trb_template.tex`, line 403), between accident events the conditional intensity is stated to satisfy
  $$\dot{\lambda}_r(t) = -\gamma_r \lambda_r(t) + \alpha_r \dot{N}_r(t) + \eta_r \lvert v_A(t) - v_B(t) \rvert, \qquad r \in \{A, B\}.$$
- **Note**: Differentiating the intensity definition Eq. (10) (Section 2, `line 166`) away from jump times gives
  $$\dot{\lambda}_r(t) = -\gamma_r\bigl(\lambda_r(t) - \alpha_r N_r(t) - \eta_r \lvert v_A(t) - v_B(t) \rvert\bigr) + \alpha_r \dot{N}_r(t) + \eta_r \frac{\mathrm{d}}{\mathrm{d}t}\lvert v_A(t) - v_B(t) \rvert.$$
  Line 403 omits the equilibrium drift term $+\gamma_r \alpha_r N_r(t)$ and replaces $\eta_r \bigl(\frac{\mathrm{d}}{\mathrm{d}t}\lvert v_A - v_B\rvert + \gamma_r \lvert v_A - v_B\rvert\bigr)$ by $\eta_r \lvert v_A - v_B\rvert$ (contrast with the constant-occupancy/speed formula stated earlier on line 207).
- **Lean counterexample**: `Papers.arxiv_2508_06790.exists_deriv_accidentIntensity_ne_line403_rhs` in `HawkesSafety.lean` shows that for constant $N_0 > 0$, $v_A = v_B = 0$, $\alpha > 0$, $\gamma > 0$, and no prior jumps, the true derivative of `accidentIntensity` is $0$ whereas the right-hand side of line 403 evaluates to $-\gamma \alpha N_0 \ne 0$.
- **Amended statements**: `hasDerivAt_accidentIntensityTraj_between`, `hasDerivAt_accidentIntensity_const_between`, and `hasDerivAt_accidentIntensityTraj_between_of_ne` in `HawkesSafety.lean`.

---

### 3. Pathwise Intensity Upper Envelope (`line 411`)

- **Source statement**: In Section 4 (`trb_template.tex`, line 411), the intensity is bounded as
  $$\lambda_r(t) \le \alpha_r \overline{D}_r + \eta_r v_{f,\max} + \beta_r t.$$
- **Note**: Two distinct bounds are conflated: (i) $\overline{D}_r$ bounds the inflow rate $D_r(t)$ (`veh/h`), whereas $\alpha_r N_r(t)$ scales with active trips $N_r(t)$ (`veh`), bounded either by jam capacity $L_r \rho_{j,r}$ or by $N_r(0) + \overline{D}_r t$; (ii) each accident adds $\beta_r$ (not $\beta_r\,\mathrm{d}t$), so the clustering term $\beta_r a_r(t)$ is bounded pathwise by $\beta_r N_r^{\mathrm{acc}}(t^-)$ rather than $\beta_r t$.
- **Lean counterexample**: `Papers.arxiv_2508_06790.exists_accidentIntensity_gt_paper_envelope` in `HawkesSafety.lean` constructs positive parameters with $0 \le N \le \overline{D}$, $0 \le v_A, v_B \le v_{f,\max}$, and two accidents $\{0, 1/4\}$ before $t = 1/2$, proving $\alpha \overline{D} + \eta v_{f,\max} + \beta t < \lambda(t)$.
- **Amended statements**: `accidentIntensity_le_of_bounds`, `accidentIntensity_le_of_jam_card`, and `trajectory_le_add_mul` in `HawkesSafety.lean`.

---

### 4. Risk-Neutral Steady-State Objective Equivalence (`lines 419–423`)

- **Source statement**: In Section 4 (`trb_template.tex`, lines 419–423), for $\theta = 0$ the long-run cost is defined as
  $$\bar{J} = c_T (N_A^\ast + N_B^\ast) + c_S \frac{\alpha_A N_A^\ast + \alpha_B N_B^\ast}{\gamma_A + \gamma_B},$$
  followed by the claim that "since both cost components grow linearly with reservoir occupancies, minimizing $\bar{J}$ is equivalent to minimizing $N_A^\ast + N_B^\ast$."
- **Note**: Rewriting $\bar{J} = \bigl(c_T + c_S \frac{\alpha_A}{\gamma_A + \gamma_B}\bigr) N_A^\ast + \bigl(c_T + c_S \frac{\alpha_B}{\gamma_A + \gamma_B}\bigr) N_B^\ast$ shows that minimizing $\bar{J}$ is equivalent to minimizing $N_A^\ast + N_B^\ast$ if and only if $c_S = 0$ or $\alpha_A = \alpha_B$. Whenever $c_S > 0$ and $\alpha_A \ne \alpha_B$ (including the Copenhagen Table 2 parameters $\alpha_A = 1.5 \times 10^{-4} \ne 0.5 \times 10^{-4} = \alpha_B$, $\gamma_A = 1.2$, $\gamma_B = 1.0$, $c_S = 4000$), the unique minimizer of $\bar{J}$ over the feasible discharge curve strictly differs from the minimizer of $N_A^\ast + N_B^\ast$.
- **Lean counterexamples**: `Papers.arxiv_2508_06790.exists_greenshields_riskNeutralSteadyCost_min_ne_sum_min` (for general $c_T > 0, c_S > 0, 0 \le \alpha_B < \alpha_A$) and `exists_copenhagen_riskNeutralSteadyCost_min_ne_sum_min` (using Copenhagen Table 2 safety weights on a symmetric Greenshields reservoir pair) in `SteadyState.lean`.
- **Amended statements**: `isMinOn_riskNeutralSteadyCost_iff_sum_of_eq_alpha` (when $c_S = 0$ or $\alpha_A = \alpha_B$) and `existsUnique_weightedME_of_highDemand` in `SteadyState.lean`.

---

### 5. Sign Reversal in the Steady-State Two-Threshold Rule (`lines 534–536`)

- **Source statement**: In Section 4 (`trb_template.tex`, lines 531–537), defining $\Phi_r(N_r) = g_r'(N_r) / (c_T + \theta \sigma_r / \gamma^2)$, the text states: "increase $\Delta u$ whenever $\Phi(N_A) > \Phi(N_B)$ and decrease it when the inequality is reversed."
- **Note**: Along the steady-state flow balance $g_A(N_A) + g_B(N_B) = F_A + F_B$, strict decrease of $\Phi_r$ and strict increase of $g_r$ give the equivalences
  $$\Phi_A(N_A) > \Phi_B(N_B) \iff N_A < N_A^\theta \iff N_B > N_B^\theta \iff \Delta u_{\mathrm{eq}}(N_A, N_B) > \Delta u^\theta,$$
  where $\Delta u_{\mathrm{eq}}(N_A, N_B) = \frac{1}{2}(F_A - F_B - g_A(N_A) + g_B(N_B))$ satisfies $\dot{N}_A = F_A - g_A(N_A) - \Delta u = \Delta u_{\mathrm{eq}}(N_A, N_B) - \Delta u$. Thus, when $\Phi_A(N_A) > \Phi_B(N_B)$ (reservoir $A$ is under-occupied relative to $N_A^\theta$ and has higher risk-adjusted marginal discharge), moving $(N_A, N_B)$ toward $(N_A^\theta, N_B^\theta)$ requires $\dot{N}_A > 0$, i.e., **decreasing** $\Delta u = u_{AB} - u_{BA}$ below $\Delta u_{\mathrm{eq}}(N_A, N_B)$ toward $\Delta u^\theta$ (diverting flow from $B$ to $A$), and **increasing** $\Delta u$ when $\Phi_A(N_A) < \Phi_B(N_B)$.
- **Lean counterexample**: `Papers.arxiv_2508_06790.exists_greenshields_threshold_sign_reversal` in `SteadyState.lean` constructs a symmetric Greenshields pair satisfying $\Phi_A(N_A) > \Phi_B(N_B)$, showing $N_A < N_A^\theta$, $\Delta u^\theta < \Delta u_{\mathrm{eq}}(N_A, N_B)$, and $\dot{N}_A > 0$ for every $\Delta u < \Delta u_{\mathrm{eq}}(N_A, N_B)$ (whereas increasing $\Delta u$ above $\Delta u_{\mathrm{eq}}$ yields $\dot{N}_A < 0$, moving $N_A$ away from $N_A^\theta$).
- **Amended statements**: `marginalThreshold_gt_iff_lt_and_offset_gt` and `marginalThreshold_lt_iff_gt_and_offset_lt` in `SteadyState.lean`.

---

### 6. First-Order $\theta$-Expansion of $\Delta u^\theta$ (`lines 541–545`)

- **Source statement**: In Section 4 (`trb_template.tex`, lines 541–545), the small-$\theta$ asymptotic expansion of the equilibrium net flow offset $\Delta u^\theta = u_{AB}^\theta - u_{BA}^\theta$ is written as
  $$\Delta u^\theta = \Delta u^0 - \theta\,\frac{\sigma_A - \sigma_B}{2\gamma^2 g_A'(N_A^0) + 2\gamma^2 g_B'(N_B^0)} + \mathcal{O}(\theta^2).$$
- **Note**: Differentiating $g_A(N_A^\theta) + g_B(N_B^\theta) = F_A + F_B$ and $(c_T + \theta\sigma_A/\gamma^2) g_B'(N_B^\theta) = (c_T + \theta\sigma_B/\gamma^2) g_A'(N_A^\theta)$ implicitly at $\theta = 0$ (where $g_A'(N_A^0) = g_B'(N_B^0)$ and $g_r'' < 0$) yields
  $$\left.\frac{\mathrm{d}\Delta u^\theta}{\mathrm{d}\theta}\right|_{\theta=0} = -\frac{\bigl(g_A'(N_A^0)\bigr)^2 (\sigma_A - \sigma_B)}{c_T \gamma^2 \bigl(g_A''(N_A^0) + g_B''(N_B^0)\bigr)}.$$
  Because $g_A'' + g_B'' < 0$, for $\sigma_A > \sigma_B$ this derivative is strictly **positive** (increasing $\Delta u$ shifts occupancy from the riskier reservoir $A$ to $B$, consistent with line 526), whereas the paper's formula has a negative sign (since $g_r' > 0$) and uses first derivatives $g_r'$ without $c_T$ or $g_r''$.
- **Lean counterexample**: `Papers.arxiv_2508_06790.exists_greenshields_steadyNetFlowOffset_deriv_ne_paper_formula` in `SteadyState.lean` constructs an explicit regular Greenshields family with $\sigma_A = 3 > 1 = \sigma_B$, proving $\Delta u^\theta = (4\theta + 8\theta^2) / (2 + 8\theta + 10\theta^2) > 0$ for $\theta > 0$ with exact derivative $\left.\frac{\mathrm{d}\Delta u^\theta}{\mathrm{d}\theta}\right|_{\theta=0} = +2$, whereas `paperNetFlowThetaCoeff` evaluates to $-1/4$.
- **Amended statements**: `hasDerivAt_steadyNetFlowOffset_zero`, `isLittleO_steadyNetFlowOffset_sub_linear`, and `netFlowThetaDerivZero_pos` in `SteadyState.lean`.

---

### 7. Pontryagin Costate Equations (`lines 570–589`)

- **Source statement**: In Section 4 (`trb_template.tex`, lines 570–589), the costate ODEs for the augmented deterministic MPC problem are written as
  $$\dot{\lambda}_{N_r} = -c_T - \bigl(\alpha_r + \theta \sigma_r / \gamma^2\bigr)\lambda_{\lambda_r}, \qquad \dot{\lambda}_{\lambda_r} = -\gamma_r \lambda_{\lambda_r}.$$
- **Note**: Computing the exact Pontryagin adjoint $-\nabla_{\tilde{\mathbf{x}}}\mathcal{H}$ for the 6-dimensional augmented system $\tilde{\mathbf{x}} = (N_A, N_B, \lambda_A, \lambda_B, m, s)$ (between jumps, with $\eta_r = 0$, $\dot{N}_r = D_r - g_r(N_r) \mp u_{AB} \pm u_{BA}$, $\dot{\lambda}_r = -\gamma_r(\lambda_r - \alpha_r N_r)$, $\dot{m} = \lambda_A + \lambda_B$, $\dot{s} = (2m + 1)(\lambda_A + \lambda_B)$, terminal cost $c_S m(T) + \theta(s(T) - m(T)^2)$) yields:
  $$\dot{p}_{N_r} = -c_T + g_r'(N_r) p_{N_r} - \gamma_r \alpha_r p_{\lambda_r}, \qquad \dot{p}_{\lambda_r} = +\gamma_r p_{\lambda_r} - p_m - (2m + 1) p_s.$$
  Along the exact terminal boundary conditions $p_s(T) = \theta$ and $p_m(T) = c_S - 2\theta m(T)$, the invariants $p_s \equiv \theta$ and $p_m + 2\theta m \equiv c_S$ simplify the intensity costate equation to $\dot{p}_{\lambda_r} = +\gamma_r p_{\lambda_r} - (c_S + \theta)$. Thus the paper's equations omit $+g_r'(N_r) p_{N_r}$, reverse the sign on $\gamma_r p_{\lambda_r}$, omit the terminal forcing $-(c_S + \theta)$ in $\dot{p}_{\lambda_r}$, and carry the steady-state Hawkes variance term $\theta \sigma_r / \gamma^2$ rather than $\gamma_r \alpha_r$.
- **Lean counterexample**: `Papers.arxiv_2508_06790.exists_exactMPCAdjoint_ne_paperCostateODE` in `BangBangMPC.lean` exhibits states and terminal-consistent costates (`p.NA = 1, p.m = cS, p.s = 0` for any `dgA > 0, cS > 0`) at which both `exactMPCAdjointRHS.NA ≠ -cT - αA * p.lamA` and `exactMPCAdjointRHS.lamA ≠ -γA * p.lamA`.
- **Amended statements**: `hasFDerivAt_mpcPontryaginHamiltonian` and `exactMPCAdjoint_moment_invariant` in `BangBangMPC.lean`.

---

### 8. Switching Count Bound Between Accident Events (`lines 589–598` & Proposition 1, `line 606`)

- **Source statement**: In Section 4 (`trb_template.tex`, lines 589–598 and Proposition 1, line 606), the text claims that between consecutive accident events,
  $$\dot{S}_{AB}(t) = \bigl(\alpha_B + \theta \sigma_B / \gamma^2\bigr)\lambda_{\lambda_B}(t) - \bigl(\alpha_A + \theta \sigma_A / \gamma^2\bigr)\lambda_{\lambda_A}(t)$$
  "retains a fixed sign on that interval; consequently $S_{AB}(t)$ is monotone there and can cross zero at most once," concluding that over any finite horizon with $k$ accident events the optimal control switches at most $1 + k$ times.
- **Note**: Even under the paper's simplified costate ODE $\dot{\lambda}_{\lambda_r} = -\gamma_r \lambda_{\lambda_r}$, the difference of two exponential modes $B e^{-\gamma_B t} - A e^{-\gamma_A t}$ retains a fixed sign unconditionally only when $\gamma_A = \gamma_B$ (with $A \ne B$) or $A B \le 0$. Whenever $\gamma_A \ne \gamma_B$ and $A B > 0$ (as in the calibrated Copenhagen parameters $\gamma_A = 1.2\ \mathrm{h}^{-1} \ne 1.0\ \mathrm{h}^{-1} = \gamma_B$), $\dot{S}_{AB}$ can change sign once inside a single jump-free interval, allowing $S_{AB}$ up to $2$ zero crossings per interval and up to $2(k + 1)$ switches over $k$ accidents.
- **Lean counterexample**: `Papers.arxiv_2508_06790.exists_copenhagen_two_switches_zero_accidents` in `BangBangMPC.lean` constructs an explicit solution of `IsPaperCostateSolOn` on $[0, 1]$ with zero accidents ($k = 0$), strictly positive $\lambda_{\lambda_A}, \lambda_{\lambda_B}$, and Copenhagen Table 2 parameters ($\alpha_A = 1.5 \times 10^{-4}, \alpha_B = 0.5 \times 10^{-4}, \gamma_A = 1.2, \gamma_B = 1.0$), showing $S_{AB}(0) < 0 < S_{AB}(1/2)$ and $S_{AB}(5/6) < 0$ (two switches in a single accident-free horizon, exceeding $1 + 0 = 1$).
- **Amended statements**: `card_zeros_le_jumps_add_one_of_eq_rate` ($k + 1$ when $\gamma_A = \gamma_B$), `atMost_one_zero_of_isSwitchingODEOn_nonpos_mul` ($1$ per segment when $AB \le 0$), `card_zeros_le_two_mul_jumps_add_one` ($2(k + 1)$ in general), and `bangBang_switches_le_zeros_add_jumps` in `BangBangMPC.lean`.

---

### 9. Copenhagen Perimeter Capacity Arithmetic (`line 629`, Subsection 5.1)

- **Source statement**: In Subsection 5.1 (`trb_template.tex`, line 629), the maximum perimeter flow capacity from region $B$ to urban core $A$ is estimated using perimeter length $22.5\ \mathrm{km}$, entry spacing $250\ \mathrm{m}$ ($0.25\ \mathrm{km}$), $2.5$ lanes per entry point, and $1{,}800\ \mathrm{veh/h/lane}$, stating: "This yielded a peak hour capacity of approximately $43{,}000\ \mathrm{veh/h}$."
- **Note**: Multiplying these stated quantities gives $(22.5 / 0.25) \times 2.5 \times 1{,}800 = 90 \times 4{,}500 = 405{,}000\ \mathrm{veh/h}$ rather than $43{,}000\ \mathrm{veh/h}$ (the subsequent qualitative conclusion that perimeter capacity exceeds the $12{,}000\ \mathrm{veh/h}$ peak demand remains true).
- **Lean verification**: `Papers.arxiv_2508_06790.perimeterCapacity_copenhagen_eq` in `BangBangMPC.lean` proves `perimeterCapacity (225 / 10) (25 / 100) (25 / 10) 1800 = 405000 ∧ 12000 < perimeterCapacity (225 / 10) (25 / 100) (25 / 10) 1800`.

## Source & Attribution

- **Title**: *Risk Aware Reservoir Control for Safer Urban Traffic Networks*
- **Author(s)**: Alexander Hammerl, Wen-long Jin, Ravi Seshadri, Thomas Kjær Rasmussen, Otto Anker Nielsen
- **Copyright**: Copyright © 2025 Alexander Hammerl, Wen-long Jin, Ravi Seshadri, Thomas Kjær Rasmussen, Otto Anker Nielsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.06790 (`arXiv:2508.06790`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modeling Conventions

- **What is formalized**: All mathematical definitions, derivations, and analytical results from Sections 2–5 of `trb_template.tex` (up to `\end{document}`):
  - Two-reservoir Generalized Bathtub PDE/ODE reduction, speed-density laws (triangular, trapezoidal, regular smooth, Greenshields, and calibrated Copenhagen Zone A/B), logistic detour fractions, admissible gating control boxes, and network mass conservation.
  - Hawkes live-accident load, capacity degradation $\chi_r(t) = (1 + \kappa_r a_r(t))^{-1}$, self-exciting intensity dynamics, Kolmogorov forward ODE hierarchy (existence, uniqueness, and Poisson normalization), explicit FTC existence/uniqueness for the counting-process moment ODEs (`meanMomentSol`, `secondMomentSol`), covariance analysis, and deterministic MPC objective reformulation.
  - Steady-state equilibrium analysis, risk-neutral and risk-averse marginal equality $(\mathrm{ME}_\theta)$ via subcritical Hawkes cluster moments, uniform and directional risk biases, monotone threshold switching rules, and implicit first-order $\theta$-sensitivity.
  - Closed-loop piecewise-deterministic occupancy well-posedness (via Carathéodory ODEs and nonautonomous flows), Pontryagin Maximum Principle Hamiltonian minimization, bang-bang structure, exact adjoint equations, sharp zero-crossing bounds on switching functions, event-triggered MPC Bellman consistency, Proposition 1 synthesis (`proposition_one_complete`), and calibrated Copenhagen parameter/non-vacuity checks.
- **What lies outside formalization scope**: Empirical OpenStreetMap/OSMnx geometry extraction, WorldPop/census extraction, external figure files (`map_cph.png`, `flow_comparison.png`, which are not bundled in the LaTeX source archive), log-normal Monte Carlo trip-length fitting, 300-run Monte Carlo simulation tables (`tab:travel_times`, `tab:accidents`, `fig:flow_comparison`), and heuristic numerical solver surrogates (direct multiple shooting NLP, local linearization QP, explicit parametric QP, and neural network approximations in Section 3).
- **Modeling conventions & qualitative sharpness notes**:
  - *Detour baseline (`trb_template.tex`, line 157)*: The text refers to setting $\kappa_\delta = 0$ (or $\delta_r \equiv 0$) to recover the no-detour baseline; in the logistic formula $(1 + \exp(\kappa_\delta(v_A - v_B)))^{-1}$, evaluating at $\kappa_\delta = 0$ yields $\delta_r = 1/2$ (`detourShare_zero_elasticity`), so the no-detour baseline corresponds directly to $\delta_r \equiv 0$ (`noDetourInterDemand`).
  - *MPC baseline count reset (`trb_template.tex`, line 355)*: Writing $\mathbb{E}[N^{\mathrm{acc}}(t_k + H_p)] = m(t_k + H_p)$ treats the initial cumulative count $N^{\mathrm{acc}}(t_k)$ as reset at $t_k$; in general, keeping $N^{\mathrm{acc}}(t_k)$ shifts the objective by the control-independent constant $c_S N^{\mathrm{acc}}(t_k)$ (`stochasticMPCCost_eq_deterministicMPCCost_add`).
  - *Qualitative directional bias (`trb_template.tex`, lines 522–527)*: For $\sigma_A > \sigma_B$ and $\theta > 0$, the riskier reservoir strictly decreases its equilibrium occupancy relative to the risk-neutral point ($N_A^\theta < N_A^0$, `directional_shift_of_lt_sigma`), and holds absolutely ($N_A^\theta < N_B^\theta$) for symmetric reservoirs (`directional_bias_of_eq_discharge`), whereas asymmetric reservoir capacities allow $N_B^\theta < N_A^\theta$ (`exists_greenshields_riskier_region_more_vehicles`).

## Module Guide

| Source Section (`trb_template.tex`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Overview & Proposition 1 | [`Umbrella.lean`](Papers/arxiv_2508_06790/Umbrella.lean) | Umbrella re-export for `Papers.arxiv_2508_06790` and unified 4-part Proposition 1 synthesis (`proposition_one_complete`). |
| Sections 2, 3, 4, 5.2 (lines 96–162, 221–231, 309, 399–400, 425–447, 675–693) | [`BathtubNetwork.lean`](Papers/arxiv_2508_06790/BathtubNetwork.lean) | `Reservoir`, MFDs (`triangularSpeed`, `trapezoidalSpeed`, `IsRegularSpeedDensity`, `greenshieldsSpeed`, `copenhagenSpeedA`/`B`), transport PDE limit & exponential reduction, logistic `detourShare`, `IsAdmissibleGate`, and `total_occupancy_integral_conservation`. |
| Sections 2, 3, 4 (lines 163–249, 292–370, 401–416) | [`HawkesSafety.lean`](Papers/arxiv_2508_06790/HawkesSafety.lean) | `liveAccidentLoad`, `capacityReductionFactor`, `accidentAdjustedSpeed`, `accidentIntensity`, `IsKolmogorovForwardSolOn` & uniqueness, `meanMomentSol`/`secondMomentSol` FTC existence/uniqueness, `stochasticMPCCost` / `deterministicMPCCost` equivalence, covariance identity, and moment/intensity discrepancy witnesses. |
| Section 4 (lines 417–548) | [`SteadyState.lean`](Papers/arxiv_2508_06790/SteadyState.lean) | `IsSteadyStateEquilibrium`, `steadyGateAB`/`BA`, `IsUncongestedDischarge`, `SatisfiesWeightedME`, `SatisfiesRiskNeutralME`, `SatisfiesRiskAverseME` (from Hawkes cluster moments), uniform/directional bias, `marginalThreshold`, $\theta$-sensitivity, and steady-state discrepancy witnesses. |
| Sections 4 & 5 (lines 401–416, 549–608, 619–709) | [`BangBangMPC.lean`](Papers/arxiv_2508_06790/BangBangMPC.lean) | `closedLoopPiecewiseWellPosed`, `mpcPontryaginHamiltonian`, `bangBangOptimalControl`, `exactMPCAdjointRHS`, `exactMPCAdjoint_moment_invariant`, `bangBang_switches_le_zeros_add_jumps`, `eventTriggered_optimality_restriction`, `proposition_one_risk_aware_reservoir_control`, Copenhagen calibration, and `copenhagen_joint_nonvacuity_witness`. |

## Discrepancies & Repairs

Nine mathematical statement or proof discrepancies identified in the compiled preprint (`arXiv:2508.06790`) are documented in `## Formalization Notes`, each paired with a formal Lean counterexample and a proved sharp formulation.
