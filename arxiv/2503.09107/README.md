# Modeling of Rumor Propagation in Large Populations with Network via Graphon Games (`arXiv:2503.09107`)

Lean 4 formalization of Huaning Liu and Gökçe Dayanıklı, *Modeling of Rumor Propagation in Large Populations with Network via Graphon Games* (`arXiv:2503.09107`, March 2025), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three mathematical discrepancies identified in Huaning Liu and Gökçe Dayanıklı, *Modeling of Rumor Propagation in Large Populations with Network via Graphon Games* (`arXiv:2503.09107`, March 2025) — together with formal counterexamples and amended theorem statements — and one formalization modeling convention, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Unconstrained vs. $[0, \bar{A}]$-Projected Optimal Communication Rate in Theorem III.2

- **Source location**: Section III, Assumption III.1(i) and Theorem III.2 (Eq. (5)), `arXiv:2503.09107`.
- **Note**: Assumption III.1(i) restricts admissible communication rates to the compact interval $[0, \bar{A}]$. However, Theorem III.2 defines the candidate equilibrium feedback profile $\hat{\phi}^x(t, e)$ using the unconstrained stationary point of the quadratic Hamiltonian over $\mathbb{R}$:
  $$\hat{\phi}^x(t, \mathbf{S}) = 1 + \beta_{\mathbf{S}} Z_{t,\mathbf{K}}^x (u^x(t,\mathbf{S}) - u^x(t,\mathbf{K})) + \beta_{\mathbf{S}} Z_{t,\mathbf{I}}^x (u^x(t,\mathbf{S}) - u^x(t,\mathbf{I})),$$
  $$\hat{\phi}^x(t, \mathbf{K}) = 1 + \beta_{\mathbf{K}} Z_{t,\mathbf{I}}^x (u^x(t,\mathbf{K}) - u^x(t,\mathbf{I})), \qquad \hat{\phi}^x(t, \mathbf{I}) = \tfrac{1}{2}\bigl(\lambda_{\mathbf{I}}(t) + 1 + \beta_{\mathbf{I}} Z_{t,\mathbf{K}}^x (u^x(t,\mathbf{I}) - u^x(t,\mathbf{K}))\bigr), \qquad \hat{\phi}^x(t, \mathbf{R}) = 1,$$
  without projecting onto $[0, \bar{A}]$ (and taking $\hat{\phi}^x(t, \mathbf{R}) = 1$ even if $\bar{A} < 1$). Consequently, a solution $(u, p, Z_{\mathbf{K}}, Z_{\mathbf{I}})$ of the unconstrained FBODE system need not induce an admissible control profile in $[0, \bar{A}]$ and hence need not be a Nash equilibrium over admissible controls.
- **Formal counterexamples** (in [`HamiltonianVerification.lean`](Papers/arxiv_2503_09107/HamiltonianVerification.lean)):
  - `exists_unconstrainedFBODE_not_admissible`: constructs a continuum graphon rumor game $G$ with $\bar{A} = \tfrac{1}{2} > 0$ satisfying all standing hypotheses (`HasStandingBoundsI` and `HasStandingBoundsII`) together with an exact solution $(u, p, z_{\mathbf{K}}, z_{\mathbf{I}})$ of `IsUnconstrainedFBODESolution` whose unconstrained rate equals $1 \notin [0, \tfrac{1}{2}]$, failing both `IsAdmissibleProfile` and `IsGraphonNashEquilibrium`.
  - `exists_unconstrainedFBODE_gt_one_bound_not_admissible`: constructs a continuum graphon rumor game $G$ with $\bar{A} = 2 > 1$ satisfying all standing hypotheses together with an exact solution of `IsUnconstrainedFBODESolution` whose unconstrained rate in state $\mathbf{I}$ at $t = 0$ is $-\tfrac{1}{2} < 0$, again failing admissibility and Nash equilibrium.
  - `exists_pos_params_unconstrainedOptRate_neg`: exhibits strictly positive parameters ($\bar{A} = 2$, $\beta_{\mathbf{S}} = 2$, $\beta_{\mathbf{K}} = \beta_{\mathbf{I}} = 1$, $c = 10$, $z_{\mathbf{I}} = 1$, $\lambda_{\mathbf{I}} \equiv \tfrac{1}{4}$) for which `unconstrainedOptRate` in state $\mathbf{S}$ at terminal costate $u(T, \cdot) = (0, 0, c, 0)$ evaluates to $-19 < 0$.
- **Formal repair** (in [`HamiltonianVerification.lean`](Papers/arxiv_2503_09107/HamiltonianVerification.lean)):
  - `isGraphonNashEquilibriumWith_of_clampedFBODE` and `isGraphonNashEquilibrium_of_clampedFBODE`: prove that projecting the unconstrained stationary rate onto $[0, \bar{A}]$ (`clampedOptRate`, matching `Set.projIcc 0 Abar hA`) yields a genuine admissible continuum graphon Nash equilibrium for every solution of `IsClampedFBODESolution` under `HasStandingBoundsI G`.
  - `isGraphonNashEquilibriumWith_of_unconstrainedFBODE` and `isGraphonNashEquilibrium_of_unconstrainedFBODE`: recover the verbatim unconstrained statement of Theorem III.2 under the additional interior hypothesis that `unconstrainedFeedbackProfile G u zK zI x t e ∈ Icc 0 G.controlBound` for all $x \in I$, $t \in [0, T]$, and $e \in E$.

---

### 2. Omitted Terminal-Penalty Term $\bar{c}$ and Lipschitz Factor in Theorem III.3 and Appendix A

- **Source location**: Section III (Theorem III.3) and Appendix A (Eqs. (8)–(10)), `arXiv:2503.09107`.
- **Note**: In Appendix A, Eq. (8) bounds the value function by $|u^x(t, \cdot)| \le (T - t) L_f(\bar{A}) + \bar{c}$, where $L_f(\bar{A}) := \max\bigl(\tfrac{1}{2}(\bar{\lambda}_{\mathbf{I}} + \bar{A})^2, \bar{\lambda}_{\mathbf{K}}\bigr) + \tfrac{1}{2}(1 + \bar{A})^2$ (`runningCostBound`) and $\bar{c} > 0$ is the uniform terminal-penalty bound from Assumption III.1(ii). In the next display (Eq. (9)), the Lipschitz constant of the optimal control with respect to $(z_{\mathbf{K}}, z_{\mathbf{I}})$ is stated as $L_{\hat{a}}(\bar{A}, T) := T \bar{\beta} L_f(\bar{A})$, dropping both the terminal-penalty term $\bar{c}$ and the factor arising from $|u^x(t, e_1) - u^x(t, e_2)| \le 2\bigl((T - t) L_f(\bar{A}) + \bar{c}\bigr)$ and the $\mathbf{S}$-compartment sum of two differences. This propagates into Eq. (10) and the contraction condition $T \bar{\beta} L_f(\bar{A}) < 1$ in Theorem III.3: when $\bar{c}$ is large while $T > 0$ is small, $T \bar{\beta} L_f(\bar{A}) < 1$ can hold while the aggregate map $\Phi^{(u, p)}$ fails to be a contraction.
- **Formal counterexample** (in [`ContractionMap.lean`](Papers/arxiv_2503_09107/ContractionMap.lean)):
  - `exists_standingBoundsII_aggregateMap_not_contraction`: constructs a constant-rate continuum graphon rumor game $G$ (`errataGame`, with $T = \tfrac{1}{100}$, $\bar{A} = 2$, $\bar{\beta} = \bar{\mu} = \bar{\lambda}_{\mathbf{K}} = \bar{\lambda}_{\mathbf{I}} = 1$, $\mu_{\mathbf{K}} = \mu_{\mathbf{I}} = 1$, $\bar{c} = 100$) satisfying `HasStandingBoundsI`, `HasStandingBoundsII`, the a priori costate bound $|u^x(t, e)| \le (T - t) L_f(\bar{A}) + \bar{c}$, and $T \bar{\beta} L_f(\bar{A}) = \tfrac{9}{100} < 1$, together with two aggregate curves $z_1, z_2 \in \mathcal{Z}$ at distance $\|z_1 - z_2\|_{\mathcal{Z}} = \tfrac{1}{200}$ such that
    $$\|\Phi^{(u, p)}(z_1) - \Phi^{(u, p)}(z_2)\|_{\mathcal{Z}} \ge \frac{1}{2} > \frac{9}{20000} = \bigl(T \bar{\beta} L_f(\bar{A})\bigr) \|z_1 - z_2\|_{\mathcal{Z}},$$
    and Eq. (9) fails pointwise at $t = 0$, $e = \mathbf{K}$.
- **Formal repair** (in [`ContractionMap.lean`](Papers/arxiv_2503_09107/ContractionMap.lean) and [`Existence.lean`](Papers/arxiv_2503_09107/Existence.lean)):
  - `abs_clampedOptRate_K_add_I_sub_le` and `contractingWith_aggregateMapSpace`: prove that for costates bounded by $M > 0$ (in particular $M = T L_f(\bar{A}) + \bar{c}$), the aggregate operator $\Phi^{(u, p)}$ is Lipschitz on $(\mathcal{Z}, \|\cdot\|_{\mathcal{Z}})$ with sharp constant $3 \bar{\beta} M = 3 \bar{\beta} (T L_f(\bar{A}) + \bar{c})$.
  - `exists_clampedFBODESolution_of_contraction` and `exists_graphonNashEquilibriumWith_of_contraction`: prove full Schauder fixed-point existence of a continuum FBODE solution and graphon Nash equilibrium under the corrected contraction condition
    $$3 \bar{\beta} \bigl(T L_f(\bar{A}) + \bar{c}\bigr) < 1.$$
  - `exists_clampedFBODESolution_of_zero_terminalPenalty`: recovers the $\bar{c}$-independent contraction condition $3 \bar{\beta} T L_f(\bar{A}) < 1$ whenever the terminal penalty vanishes identically ($c^x = 0$ for all $x \in I$, as in Section IV's numerical experiments).

---

### 3. Player-Index Typo in the Finite-Player Nash Equilibrium Display

- **Source location**: Section II.A (Definition II.1), `arXiv:2503.09107`.
- **Note**: The display defining a finite-player Nash equilibrium writes $\mathcal{J}^{j, N}(\boldsymbol{\alpha}^j ; \boldsymbol{\alpha}^{-j}) \le \mathcal{J}^{i, N}(\sigma ; \boldsymbol{\alpha}^{-i})$ with index $j$ on the left-hand side and $\forall i \in \llbracket N \rrbracket$ on the right-hand side. Matching the accompanying text (*"no player can gain from a unilateral deviation"*), `IsFinitePlayerNashEquilibrium` in [`Defs.lean`](Papers/arxiv_2503_09107/Defs.lean) evaluates both sides for the same deviating player $i$.

---

### 4. Admissible Control Regularity Convention

- **Source location**: Section II.A (footnote 1) and Section III (Assumption III.1(i)), `arXiv:2503.09107`.
- **Note**: The paper describes admissible controls as Markovian, square-integrable, $[0, \bar{A}]$-valued functions on $[0, T]$, while formulating the forward KFP and backward HJB dynamics as classical ODEs. To match classical ODE solutions on $[0, T]$, `IsAdmissiblePlayerControl` and `IsAdmissibleControl` in [`Defs.lean`](Papers/arxiv_2503_09107/Defs.lean) restrict admissible Markovian controls to continuous $[0, \bar{A}]$-valued functions on $[0, T]$ (which contains all equilibrium feedback controls generated by `clampedOptRate` under `HasStandingBoundsI`). In addition, `HasStandingBoundsI` allows $\mu_{\mathbf{K}}, \mu_{\mathbf{I}} \ge 0$ (slightly relaxing $\mu_{\mathbf{K}}, \mu_{\mathbf{I}} \in (0, \bar{\mu}]$ in Section II); the FBODE counterexamples in [`HamiltonianVerification.lean`](Papers/arxiv_2503_09107/HamiltonianVerification.lean) take $\mu_{\mathbf{K}} = \mu_{\mathbf{I}} = 0$, whereas the contraction counterexample `errataGame` in [`ContractionMap.lean`](Papers/arxiv_2503_09107/ContractionMap.lean) uses strictly positive $\mu_{\mathbf{K}} = \mu_{\mathbf{I}} = 1$.

## Source & Attribution

- **Title**: *Modeling of Rumor Propagation in Large Populations with Network via Graphon Games*
- **Author(s)**: Huaning Liu, Gökçe Dayanıklı
- **Copyright**: Copyright © 2025 Huaning Liu, Gökçe Dayanıklı (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09107 (`arXiv:2503.09107`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This formalization covers the mathematical models, analytical characterization theorems, existence proof, and piecewise-constant numerical models of `arXiv:2503.09107` (Sections II–IV and Appendix A):

- **Finite-player and continuum graphon SKIR rumor games** (Section II): four-state controlled continuous-time Markov chain (`S`, `K`, `I`, `R`), quadratic running costs with regulatory targets $\lambda_{\mathbf{K}}(t), \lambda_{\mathbf{I}}(t)$, terminal penalty $c^x \mathbf{1}_{\{e = \mathbf{I}\}}$, finite-player Nash equilibrium, and the continuum graphon game over $I = [0, 1]$ with symmetric measurable kernel $w : I \times I \to [0, 1]$ (`TauCeti.DenseGraphLimits.Graphon`).
- **Hamiltonian optimality and FBODE Nash verification** (Section III, Theorem III.2): strong convexity of the agent Hamiltonian, explicit unconstrained and $[0, \bar{A}]$-projected optimal feedback communication rates, dynamic-programming verification (`isGraphonNashEquilibriumWith_of_clampedFBODE` and `isGraphonNashEquilibriumWith_of_unconstrainedFBODE`), and counterexamples demonstrating why projection onto $[0, \bar{A}]$ is required when unconstrained rates exit the admissible control interval.
- **Aggregate contraction and global existence** (Section III, Theorem III.3, and Appendix A): Hilbert–Schmidt compactness of the graphon integral operator (`isCompactOperator_graphonKernelCLM`), completeness of the aggregate box $\mathcal{Z}$, Banach fixed-point existence and continuous dependence of $\hat{Z}^{(u, p)}$, Cauchy–Lipschitz–Picard well-posedness and Grönwall stability of the backward HJB and forward KFP systems, agent-index measurability, and Schauder fixed-point existence of continuum FBODE solutions and graphon Nash equilibria (`exists_clampedFBODESolution_of_contraction`, `exists_graphonNashEquilibriumWith_of_contraction`, `exists_graphonNashEquilibrium_of_contraction`).
- **Piecewise-constant graphon reduction and numerical models** (Section IV, Algorithm 1, Tables I–IV): exact reduction of the continuum FBODE system to $K$ coupled ODE blocks on step graphons (`TauCeti.DenseGraphLimits.stepGraphon`), equivalence between fixed points of the iterative update scheme and block FBODE solutions (`isBlockFBODESolution_iff_fixedPoint_algo1`), the four-age-group policy comparison models (`Policy 0`, `Policy 1`, `Policy 2`), the four-platform social-media models (`exp2PlatformGame`, `exp2DispersedInit`, `exp2ConcentratedInit`), and the extended SKIRRS generator with $\mathbf{R} \to \mathbf{S}$ resusceptibility rate $\gamma$. Empirical ODE trajectories plotted in Figures 1–4 are not simulated numerically inside Lean; instead, all underlying block equations, parameter tables, structural inequalities, and exact existence of a continuum equilibrium on the Experiment 1 benchmark (`exp1Policy0Game_exists_fbode_and_nash`) are formally proved.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See `## Formalization Notes` for three statement discrepancies (with formal counterexamples and repairs) and the admissible-control regularity convention in `arXiv:2503.09107`.

## Module Map

- [`Papers/arxiv-2503.09107.lean`](Papers/arxiv_2503_09107/): root export module re-exporting all nine sub-modules inside `namespace Papers.arxiv_2503_09107`.
- [`Defs.lean`](Papers/arxiv_2503_09107/Defs.lean): `SKIRState`, transition generator `transitionRate`, forward drift `kolmogorovDrift`, `runningCost`, `terminalCost`, `FiniteNetworkGame`, `IsFinitePlayerNashEquilibrium`, `GraphonRumorGame`, `IsGraphonNashEquilibriumWith`, `IsGraphonNashEquilibrium`, `HasStandingBoundsI`, `HasStandingBoundsII`, and `runningCostBound`.
- [`PiecewiseConstant.lean`](Papers/arxiv_2503_09107/PiecewiseConstant.lean): interval partition `intervalBlockOf`, `BlockGraphonGame`, step-graphon equivalence `exists_stepGraphon_eq_toGraphon`, finite-dimensional block FBODE system `IsBlockFBODESolution`, `isBlockFBODESolution_iff_fixedPoint_algo1`, Experiment 1 (`exp1Policy0Game`–`2`), Experiment 2 (`exp2PlatformGame`, `exp2DispersedInit`, `exp2ConcentratedInit`), and `transitionRateWithResuscept`.
- [`HamiltonianVerification.lean`](Papers/arxiv_2503_09107/HamiltonianVerification.lean): `hamiltonian`, `unconstrainedOptRate`, `clampedOptRate`, `hjbDrift`, `IsClampedFBODESolution`, `IsUnconstrainedFBODESolution`, `isGraphonNashEquilibriumWith_of_clampedFBODE`, `isGraphonNashEquilibriumWith_of_unconstrainedFBODE`, and standing-assumption-compliant counterexamples `exists_unconstrainedFBODE_not_admissible`, `exists_unconstrainedFBODE_gt_one_bound_not_admissible`, and `exists_pos_params_unconstrainedOptRate_neg`.
- [`AggregateContraction.lean`](Papers/arxiv_2503_09107/AggregateContraction.lean): Hilbert–Schmidt graphon operator `graphonKernelCLM`, `isCompactOperator_graphonKernelCLM`, `nonnegAggregateBoxSet`, `aggregateDist`, and metric completeness `existsUnique_limit_of_cauchy_aggregateDist`.
- [`ContractionMap.lean`](Papers/arxiv_2503_09107/ContractionMap.lean): Lipschitz bounds for `clampedOptRate`, contraction `contractingWith_aggregateMapSpace` with constant $3 \bar{\beta} (T L_f(\bar{A}) + \bar{c})$, `existsUnique_fixedPoint_aggregateMap`, `aggregateDist_fixedPoint_le`, and counterexample `exists_standingBoundsII_aggregateMap_not_contraction`.
- [`FBPDEOperators.lean`](Papers/arxiv_2503_09107/FBPDEOperators.lean): `IsAgentHjbTrajectory`, `hjbAgentTrajectory`, `hjbAgentTrajectory_spec`, a priori costate bound `abs_hjbAgentTrajectory_le`, time-Lipschitz bounds, and Grönwall stability `norm_hjbAgentTrajectory_sub_le` and `norm_agentStateTrajectory_sub_le`.
- [`AgentMeasurability.lean`](Papers/arxiv_2503_09107/AgentMeasurability.lean): agent-index measurability `measurable_hjbAgentTrajectory` and `measurable_agentStateTrajectory`.
- [`ExistenceSetup.lean`](Papers/arxiv_2503_09107/ExistenceSetup.lean): Carathéodory measurability `measurable_hjbAgentTrajectory_of_box` and `measurable_agentStateTrajectory_of_box`, coupled FBODE aggregate operator `fbodeAggregateMap`, and box continuity `continuousOn_fbodeAggregateMap_box`.
- [`Existence.lean`](Papers/arxiv_2503_09107/Existence.lean): Schauder fixed-point existence `exists_fixedPoint_fbodeAggregateMap`, `exists_clampedFBODESolution_of_contraction`, `exists_clampedFBODESolution_of_zero_terminalPenalty`, `exists_graphonNashEquilibriumWith_of_contraction`, `exists_graphonNashEquilibrium_of_contraction`, and non-vacuity witness `exp1Policy0Game_exists_fbode_and_nash`.
