# Hamilton–Jacobi Reachability for Viability Analysis of Constrained Waste-to-Energy Systems under Adversarial Uncertainty

Lean 4 formalization of the robust viability and Hamilton–Jacobi–Isaacs reachability framework
for three-dimensional Waste-to-Energy (WtE) systems developed by Achraf Bouhmady and Othman
Cherkaoui Dekkaki.

## Formalization Notes

The notes below record verified mathematical discrepancies encountered when formalizing
`elsarticle-template-num.tex` (`arXiv:2510.11396v1`) in Lean 4.
Every item below reflects compiled LaTeX source lines (and cross-checked EPS figures in
`figs/`) and is accompanied by compiling Lean counterexamples on
canonical shared carriers in [Counterexamples.lean](Papers/arxiv_2510_11396/Counterexamples.lean),
[Schemes.lean](Papers/arxiv_2510_11396/Schemes.lean), or [Scenarios.lean](Papers/arxiv_2510_11396/Scenarios.lean).

---

### 1. PDE Hamiltonian Sign in Eq. (8), Eq. (13), and Theorem 3.6 Step 1
- **Source location**: Section 2.4 Eq. (8) (line 274), Section 3.4 Eq. (13) (line 394),
  and Proof of Theorem 3.6 (Step 1, line 416).
- **Printed statement**:
  $\min\{-\partial_t V(t, y) + H(y, \nabla V(t, y)),\; V(t, y) - g_D(y)\} = 0$ on
  $[0, T) \times \mathcal{D}$ with $V(T, y) = \max\{g_Q(y), g_D(y)\}$ and
  $H(y, p) = \min_{\mathbf{u} \in \mathcal{U}} \max_{\eta \in \mathcal{A}} \langle p, f(y, \eta, \mathbf{u}) \rangle$.
- **Note**: Because $V(t, y)$ is the backward reach-avoid value from $t$ to terminal time
  $T$, the dynamic programming expansion gives $V(t_0, y_0) = \inf_{\mathbf{u}} \sup_{\eta}
  \max\{V(t_0 + h, y_0 + h f) + o(h), \dots\}$, which yields $+\partial_t V + H(y, \nabla V)$,
  or equivalently $-\partial_t V - H(y, \nabla V)$ in $\min\{-\partial_t V - H, V - g_D\} = 0$.
- **Counterexample**: Isolated via `IsLiteralHJBSolution` (`-\partial_t u + H`) in
  [ObstacleHJ.lean](Papers/arxiv_2510_11396/ObstacleHJ.lean). At `table2Params`, `T = 1`, and interior point
  `y₀ = (5, 25, 5)`, a smooth test function touching `V` from below yields simultaneous upper and
  lower bounds on `H` with opposite signs, providing a counterexample to the literal PDE for both the unclamped value
  on `interior (feasibleDomain table2Params)`
  (`not_isLiteralHJBSolution_nonAnticipativeValue_interior`) and the globally clamped value on
  `Set.univ` (`not_isLiteralHJBSolution_nonAnticipativeClampedValue` in
  [Counterexamples.lean](Papers/arxiv_2510_11396/Counterexamples.lean)).
- **Resolution**: Formulated via `IsObstacleHJSolution` (`-\partial_t u - H(x, \nabla_x u)`) in
  [ObstacleHJ.lean](Papers/arxiv_2510_11396/ObstacleHJ.lean) and proved in `wte_hjb_characterization` and
  `isObstacleHJSolution_nonAnticipativeValue_interior` ([HJBPde.lean](Papers/arxiv_2510_11396/HJBPde.lean)).

---

### 2. Global Regularity Assumption `(A1)`
- **Source location**: Section 3.1, line 320.
- **Printed statement**: "$f$ is uniformly Lipschitz in $\mathbf{z}$ and satisfies linear growth;
  $\mathcal{U}, \mathcal{A}$ are compact."
- **Note**: Because the vector field `wteField` contains the bilinear waste-processing
  coupling `-q K x` and energy conversion `μ q K x`, its spatial Jacobian grows linearly with
  `z`, so `wteField` is neither globally uniformly Lipschitz nor of global linear growth on the
  standing state space `ℝ³_+` (`nonnegOrthant3`).
- **Counterexample**: Even at fixed `η = 25 ∈ disturbBox table2Params` and
  `u = (1, 0) ∈ controlBox table2Params`, evaluating `z₁ = (0, L + 1, 0)` and `z₂ = (1, L + 1, 0)`
  violates any global Lipschitz constant `L` (`wteField_not_lipschitzOn_nonnegOrthant3_fixed`,
  `wteField_not_lipschitzOn_nonnegOrthant3`), and evaluating along `(R, R, 0)` violates any global
  linear-growth bound `C (1 + ‖z‖)` (`wteField_not_linearGrowth_nonnegOrthant3` in
  [Counterexamples.lean](Papers/arxiv_2510_11396/Counterexamples.lean)).
- **Resolution**: Local uniform Lipschitzness is proved on every compact ball
  `Metric.closedBall 0 R` (`exists_lipschitz_wteField_on_closedBall` in [Defs.lean](Papers/arxiv_2510_11396/Defs.lean)),
  exact nonlinear ODE well-posedness is proved via the upper-triangular cascade (`wteTraj` in
  [Trajectories.lean](Papers/arxiv_2510_11396/Trajectories.lean)), and global comparison uniqueness uses a clamped
  Lipschitz extension `wteClampedField` coinciding with `wteField` on `feasibleDomain`.

---

### 3. Theorem 3.6 Step 3: Non-Convexity / Non-Coercivity of `H` and Uniqueness Domain
- **Source location**: Section 3.4, lines 391–397 and 419 (Proof Step 3).
- **Printed statement**: "$H$ is continuous, convex in $p$, and coercive. The comparison principle
  for state-constrained HJ equations ensures uniqueness (see [Barron1990])." Stated directly on
  `[0, T) × 𝒟` without boundary conditions on `∂𝒟`.
- **Note**:
  1. In `H(z, p) = inf_{u ∈ 𝒰} sup_{η ∈ 𝒜} ⟨p, f(z, η, u)⟩`, the investment minimization
     `min_{I ∈ [0, IMax]} p_K I = min 0 (IMax * p_K)` makes `H(z, ·)` strictly concave across
     `p_K = 0` whenever `IMax > 0`, and unbounded below (non-coercive) along `p = t (0, 1, 0)` as
     `t → +∞` while vanishing identically along `p = t (0, -1, 0)` (`t ≥ 0`).
  2. Global uniqueness on `[0, T) × 𝒟` requires either a global comparison setting or
     state-constraint boundary conditions on `∂𝒟`.
- **Counterexample**: `wteHamiltonian_not_convexOn` proves `¬ ConvexOn ℝ Set.univ (wteHamiltonian
  p z)` for every `p` with `0 < p.IMax` and every `z`; at `(10, 5, 1) ∈ targetRegion table2Params`,
  `wteHamiltonian_ray_neg_one_eq_zero`, `wteHamiltonian_ray_one_eq_neg`,
  `wteHamiltonian_not_coercive`, and `wteHamiltonian_not_bddBelow` prove non-coercivity and
  unboundedness below ([Counterexamples.lean](Papers/arxiv_2510_11396/Counterexamples.lean)).
- **Resolution**: Comparison uniqueness (`obstacleHJ_comparison`, `eqOn_of_isObstacleHJSolution`
  in [ObstacleHJ.lean](Papers/arxiv_2510_11396/ObstacleHJ.lean)) is proved without convexity or coercivity via standard
  doubling-of-variables for Lipschitz-growth Hamiltonians on `[0, T] × ℝ³`, applied globally to
  the clamped system (`wte_hjb_characterization`), bridged back to `[0, T] × 𝒟`
  (`wte_hjb_domain_coincidence`), and restricted to `[0, T) × int(𝒟)`
  (`isObstacleHJSolution_nonAnticipativeValue_interior` in [HJBPde.lean](Papers/arxiv_2510_11396/HJBPde.lean)).

---

### 4. Section 3.5 Explicit Hamiltonian Formula
- **Source location**: Section 3.5, line 426.
- **Printed statement**:
  $H(y, p) = p_x(-\beta x - q K x) + p_K(-\gamma K) + p_E(-\alpha E - \alpha_K K) + \max\{p_x \eta_{\min}, p_x \eta_{\max}\} + \min_I p_K I + \min_q (\mu p_E - p_x) q K x$.
- **Note**: Including `-q K x` inside the first `p_x(...)` term duplicates `-p_x q K x`,
  which is already optimized inside `\min_q (\mu p_E - p_x) q K x`.
- **Counterexample**: `literalSec35Ham_ne_wteHamiltonian` ([Counterexamples.lean](Papers/arxiv_2510_11396/Counterexamples.lean))
  shows that at `(10, 5, 1) ∈ targetRegion table2Params` and `p = (1, 0, 0)`, optimal control is
  `bangBangQ table2Params p = 1`, where `literalSec35Ham` gives `-74.5` whereas `wteHamiltonian`
  gives `-24.5`.
- **Resolution**: `wteHamiltonian_eq_explicit` ([Defs.lean](Papers/arxiv_2510_11396/Defs.lean)) omits the duplicate
  `-q K x` from the first term and matches `wteHamiltonian` identically.

---

### 5. Sign Convention Between Section 4.2 LLF Formula and Section 4.3 Explicit Upwind Formula
- **Source location**: Section 4.2 Eqs. (15)–(16) (lines 471–478) vs Section 4.3 lines 505–514.
- **Printed statement**: Eq. (16) (line 478) defines `widehat{H}^{LLF}` as consistent with `+H`:
  `H(z, (ψ⁺ + ψ⁻)/2) - (1/2) ∑ C_ℓ (ψ_ℓ⁺ - ψ_ℓ⁻)`, alongside backward stepping in Eq. (15),
  `dV/dt = -widehat{H}^{LLF}` (`V^{n+1} = V^n - Δt · widehat{H}^{LLF}`). Meanwhile lines 505–514
  write an explicit upwind formula with `+q_max K x max(0, ζ_x⁻ - μ ζ_E⁺) + max(0, -ζ_K⁺ I_max) - max(η_min ζ_x⁺, η_max ζ_x⁺)`, which equals `-H` on `ℝ³_+`.
- **Counterexample**: `llfHamiltonian_wteHamiltonian_ne_wteUpwindHam`
  ([Counterexamples.lean](Papers/arxiv_2510_11396/Counterexamples.lean)) shows that at `(10, 5, 1) ∈ targetRegion table2Params`
  and `cov = (1, 0, 0)`, `llfHamiltonian (wteHamiltonian table2Params)` evaluates to `-24.5`
  whereas `wteUpwindHam` evaluates to `+24.5`.
- **Resolution**: For backward time-to-go updates `V - Δt · widehat{H}`, the discrete Hamiltonian
  approximating `-H` (`wteUpwindHam_consistent_neg` on `0 ≤ x K`) is consistent and monotone
  (`wteUpwindHam_mono_zetaMinus`, `wteUpwindHam_anti_zetaPlus`), and `llfObstacleStep` pairs
  `V - Δt · llfHamiltonian (-H)` with the obstacle projection ([Schemes.lean](Papers/arxiv_2510_11396/Schemes.lean)).

---

### 6. Section 4.4 Discrete Obstacle Projection (Eq. (18))
- **Source location**: Section 4.4, Eq. (18) (line 533).
- **Printed statement**:
  `V^{n+1}_{i,j,k} = \min\{V^n_{i,j,k} - \Delta t\, \widehat{H}^{LLF}(\mathbf{z}_{i,j,k}),\; g_D(\mathbf{z}_{i,j,k})\}`
  with initial data `V^0_{i,j,k} = \max\{g_Q(\mathbf{z}_{i,j,k}), g_D(\mathbf{z}_{i,j,k})\}`.
- **Note**: The constrained obstacle HJB equation `\min\{-\partial_t V - H, V - g_D\} = 0`
  enforces `V ≥ g_D` (`gD_le_gQ`), whereas `\min\{\cdot, g_D\}` forces `V^{n+1} ≤ g_D`,
  collapsing positive values outside `ℳ_Q` strictly below zero inside `int(𝒟)` in a single time
  step.
- **Counterexample**: `table2Params_literalUpdateStep_collapse` ([Schemes.lean](Papers/arxiv_2510_11396/Schemes.lean))
  proves that at interior grid point `(20, 5, 10) ∈ feasibleDomain table2Params \ targetRegion
  table2Params`, `wteInitialGrid > 0` while `literalUpdateStep < 0` for every `dt` and every grid
  function `V`.
- **Resolution**: `repairedUpdateStep` replaces `\min` with `\max\{\cdot, g_D\}`, preserving
  `gD ≤ repairedUpdateStep`, monotonicity, and CFL `L^\infty` non-expansiveness
  (`gD_le_repairedUpdateStep`, `repairedUpdateStep_mono`, `repairedUpdateStep_sub_le` in
  [Schemes.lean](Papers/arxiv_2510_11396/Schemes.lean)).

---

### 7. Table 1 Nominal Time Step vs Table 2 Global Box CFL Bound
- **Source location**: Section 4.1 Eq. (14) (line 466), Table 1
  (lines 552–555), and Table 2 (lines 571–580).
- **Printed statement**: Table 1 specifies uniform grid spacing `h = 0.5` (`N = 100`), `4000`
  steps for `T = 30` (`Δt = 30 / 4000 = 0.0075`), and CFL condition Eq. (14).
- **Note**: Over the full box `𝒟 = [0, 50]³` implied by `N = 100, h = 0.5` and Table 2
  parameters (`q_max = 1, μ = 0.8`), the maximum characteristic wave-speed sum is `(β + q_max K_max)
  + (γ K_max + I_max) + (μ q_max K_max x_max + α E_max + α_K K_max) + ...`, giving
  `h / wteMaxSpeedVec table2Params < 30 / 4000`.
- **Counterexample**: `table1_nominal_dt_not_satisfiesCFL` ([Schemes.lean](Papers/arxiv_2510_11396/Schemes.lean)) proves
  `¬ SatisfiesCFL table2Params (1 / 2) (30 / 4000)`. (On smaller active waste/capital subdomains,
  a larger local step can still satisfy the local CFL ratio.)
- **Resolution**: `SatisfiesCFL` enforces the exact global box bound and is inhabited in
  `table1_cfl_witness` ([Schemes.lean](Papers/arxiv_2510_11396/Schemes.lean)).

---

### 8. Section 4.6 Target Threshold `Q = 5` vs Table 2 (`Q = 15`) and Domain Ceiling `E_{\max} = 50`
- **Source location**: Section 4.1 (`N_E = 100, h = 0.5` at line 461), Table 2 (`Q = 15.0` at
  line 577), Section 4.6 (`x ≤ 5` at line 595), and simulation figures (`kernel_eta_fix.eps`,
  `state_evolution_*.eps`, `trajectory.eps`, `energy_evolution_*.eps`).
- **Printed statement**: Section 4.6 writes `\mathcal{M}_Q = \{(x, K, E) ∈ ℝ³_+ : x ≤ 5, K ≤ 10, E ≥ 0\}`,
  while the text immediately following (`line 614`: "spans up to `x ≈ 15`"), Table 2 (`Q = 15.0`),
  and all five state/BRS plots in `figs/` place the target boundary at `x ≤ 15` and show energy
  trajectories reaching `E ≈ 91` to `E ≈ 104` (with `E` plotted up to `120`, above `E_{\max} = 50`
  from `100` grid steps of size `0.5`).
- **Counterexamples**:
  1. Under `Q = 5` (`scenarioParams`) and `T = 30`, capital decays toward `I_{\max}/\gamma = 5`, so
     under worst-case constant inflow `η ≡ 27.5` (Scenario 2) or `η ≡ 40` (Scenario 3), trajectories
     must satisfy `x(30) > 5`; hence `(10, 5, 50)`, `(40, 12, 0)` (Scenario 2), and `(5, 12, 0)`
     (Scenario 3) do not lie in `nonAnticipativeBRS`
     (`stateSec46Init_not_mem_nonAnticipativeBRS_scenario2`,
     `stateSec46Scen2_not_mem_nonAnticipativeBRS_scenario2`,
     `stateTable3B_not_mem_nonAnticipativeBRS_scenario3` in [Scenarios.lean](Papers/arxiv_2510_11396/Scenarios.lean)).
  2. Under `E_{\max} = 50` (`table2Params`), `(40, 10, 0)` cannot keep `E(30) ≤ 50` while driving
     `x(30) ≤ 15` against worst-case `η ≡ 27.5` (`table2Params_T30_stateTable3A_not_mem_nonAnticipativeBRS`
     in [Scenarios.lean](Papers/arxiv_2510_11396/Scenarios.lean)).
- **Resolution**: With Table 2's `Q = 15` and simulated energy ceiling `E_{\max} = 160`
  (`table2WideParams`), all five Section 4.6 benchmark initial states lie in the open-loop and
  non-anticipative BRSs across all three scenarios (`stateSec46Scen2_mem_openLoopBRS_table2Wide`,
  `stateTable3B_mem_openLoopBRS_table2Wide` in [Scenarios.lean](Papers/arxiv_2510_11396/Scenarios.lean)).

## Source & Attribution

- **Title**: *Hamilton-Jacobi Reachability for Viability Analysis of Constrained Waste-to-Energy Systems under Adversarial Uncertainty*
- **Author(s)**: Achraf Bouhmady, Othman Cherkaoui Dekkaki
- **Copyright**: Copyright © 2025 Achraf Bouhmady, Othman Cherkaoui Dekkaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.11396v1 (`arXiv:2510.11396v1`); DOI: https://doi.org/10.1016/j.ejcon.2026.101501; European Journal of Control 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Source files formalized*: `elsarticle-template-num.tex` (compiled
LaTeX up to `\end{document}` at line 942) together with the nine simulation EPS figures in
`figs/`.

## Mathematical Scope

All formalized definitions, theorems, lemmas, scenarios, and counterexamples are proved **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms,
zero `sorry`s, and zero external literature axiomatizations. All declarations live strictly
inside `namespace Papers.arxiv_2510_11396`.

**Scope boundaries and verified repairs**:

1. **Global PDE domain and comparison uniqueness**: Because the bilinear processing term `q K x`
   is locally (rather than globally) Lipschitz and the domain `𝒟` is a compact box without
   imposed boundary PDE conditions on `∂𝒟`, the viscosity existence and comparison uniqueness
   theorem (`wte_hjb_characterization`) is proved globally on `[0, T] × ℝ³` for a clamped
   Lipschitz extension (`wteClampedField`, `gDClamped`, `gQClamped`), proven to coincide exactly
   with the unclamped value function, Hamiltonian, and signed distances on `[0, T] × 𝒟`
   (`wte_hjb_domain_coincidence`), and shown to satisfy the unclamped backward obstacle PDE on
   `[0, T) × int(𝒟)` (`isObstacleHJSolution_nonAnticipativeValue_interior`).
2. **Open-loop vs non-anticipative BRS sublevel characterization**: Exact equivalence
   `ℛ_Q(t) = {y ∈ 𝒟 : V(t, y) ≤ 0}` (`openLoopBRS_eq_sublevel`) is proved for open-loop
   admissible controls via weak-$*$ $L^\infty$ sequential compactness. For Elliott–Kalton
   non-anticipative strategies, both forward non-positivity (`y ∈ nonAnticipativeBRS → V ≤ 0`)
   and the strict-negativity converse (`y ∈ 𝒟 → V < 0 → y ∈ nonAnticipativeBRS`) are proved.
3. **Numerical schemes vs analytical convergence**: `Schemes.lean` proves consistency,
   coordinatewise monotonicity, CFL stability, and $L^\infty$ non-expansiveness for the discrete
   LLF and explicit upwind obstacle updates; a Barles–Souganidis discrete-to-continuum PDE
   convergence proof as `h, Δt → 0` is outside the scope of the paper's stated theorems and is
   not formalized.
4. **Simulation scenarios**: `Scenarios.lean` formally proves BRS contraction chains, positive
   reachability, strict contraction under uncertainty, and parameter-ceiling obstructions across
   Scenarios 1–3; the C++ `ROC-HJ` grid entry times (`0.17, 1.68, 5.49` in Table 3) and plotted
   feedback trajectories are numerical PDE outputs, while `table3_robustMinTime_le_thirty`
   certifies finite robust reachability within the `T = 30` horizon.

For formal statement discrepancies resolved during formalization (with compiling Lean
counterexamples on canonical carriers), see `## Formalization Notes`.

## Module Overview

All modules are re-exported by [Papers/arxiv_2510_11396.lean](Papers/arxiv_2510_11396/):

- [Defs.lean](Papers/arxiv_2510_11396/Defs.lean): Canonical Euclidean state carrier `State3 := EuclideanSpace ℝ (Fin 3)`,
  `nonnegOrthant3`, `WteParams` (`table2Params`), `controlBox`, `disturbBox`, `wteField`,
  `wteClampedField`, `feasibleDomain`, `targetRegion`, `gD`/`gQ` (via `Metric.orientedDist`),
  `wteHamiltonian`, Isaacs condition `(A2)` (`wteHamiltonian_eq_wteUpperHamiltonian`), and
  bang-bang optimal controls (`bangBangQ`, `bangBangI`, `wteHamiltonian_eq_sSup_bangBang`).
- [ObstacleHJ.lean](Papers/arxiv_2510_11396/ObstacleHJ.lean): General backward evolutionary obstacle Hamilton–Jacobi
  viscosity solutions (`IsObstacleHJSolution`), literal-sign predicates (`IsLiteralHJBSolution`),
  strict-touching and $C^1$ equivalences, and doubling-of-variables comparison uniqueness
  (`obstacleHJ_comparison`, `eqOn_of_isObstacleHJSolution`).
- [Trajectories.lean](Papers/arxiv_2510_11396/Trajectories.lean): Nonlinear Carathéodory ODE well-posedness, exact WtE
  and clamped trajectories (`wteTraj`, `wteClampedTraj`), coordinate positivity (`x, K ≥ 0`),
  variation of constants, exponential sensitivity bounds, and weak-$*$ $L^\infty$ trajectory
  continuity (`tendstoUniformlyOn_wteTraj_of_weak`).
- [Reachability.lean](Papers/arxiv_2510_11396/Reachability.lean): Open-loop and non-anticipative BRS and value
  functions (`openLoopBRS`, `nonAnticipativeBRS`, `openLoopValue`, `nonAnticipativeValue`,
  `nonAnticipativeClampedValue`), `openLoopBRS_eq_sublevel`, uncertainty shrinkage, coordinate
  invariant-box barriers, and robust minimum hitting time `robustMinTime`.
- [HJBPde.lean](Papers/arxiv_2510_11396/HJBPde.lean): Dynamic programming principle (`nonAnticipativeClampedValue_dpp`),
  joint space-time uniform continuity, global clamped existence and comparison uniqueness
  (`wte_hjb_characterization`), feasible-domain coincidence (`wte_hjb_domain_coincidence`), and
  interior unclamped PDE characterization (`isObstacleHJSolution_nonAnticipativeValue_interior`).
- [Schemes.lean](Papers/arxiv_2510_11396/Schemes.lean): 3D uniform grid `computationalGrid`, general LLF numerical
  Hamiltonian `llfHamiltonian`, WtE wave-speed bounds and `SatisfiesCFL`, explicit upwind
  Hamiltonian `wteUpwindHam`, repaired discrete obstacle update `repairedUpdateStep`, and Table 1
  CFL diagnostics.
- [Scenarios.lean](Papers/arxiv_2510_11396/Scenarios.lean): Parameter instances and inflow disturbance profiles for
  Scenarios 1–3 (`etaConst`, `etaStep1..3` with integral `750`, `etaPeriodic` with `etaJump`),
  BRS contraction chain, positive reachability, strict contraction
  (`nonAnticipativeBRS_scenario2_ssubset_scenario1`), and `Q = 5` / `Q = 15` / `EMax = 50`
  feasibility analyses.
- [Counterexamples.lean](Papers/arxiv_2510_11396/Counterexamples.lean): Formal disproofs on canonical carriers backing
  the source notes in `## Formalization Notes`.
