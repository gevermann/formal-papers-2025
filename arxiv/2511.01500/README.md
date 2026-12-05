# Mean Field Control of Thermostatically Controlled Loads as Piecewise Deterministic Markov Processes

Lean 4 formalization of `arXiv:2511.01500` (`arXiv:2511.01500v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

## Formalization Notes

- **Paper**: Thomas Le Corre, Adrien Séguret, Ana Bušić, *Mean Field Control of Thermostatically Controlled Loads as Piecewise Deterministic Markov Processes*, `arXiv:2511.01500v1` (`https://arxiv.org/abs/2511.01500`, 2025-11-03).
- **Counterexample module**: `Papers/arxiv_2511_01500/Errata.lean` (`namespace Papers.arxiv_2511_01500.MeanFieldPDMP`).

The notes below record the statement discrepancies and modeling conventions identified in compiled `main.tex` (up to `\end{document}` at line 627), together with the corresponding compiling counterexamples and amended formulations proved under standard Lean axioms.

---

### 1. Baseline Jump-Rate Subscript and Sign in the HJB Mild Integral Equation ((11), line 306)

- **Compiled source statement**: In Section III.D, (11) (`main.tex`, lines 305–307), the baseline jump-coupling term inside the backward integral is written as
  \[
    + \int_t^T \sum_{\substack{j \in I \\ j \neq i}}
      \hat{\alpha}_i\big(\tau, i, \phi_{t,\theta}(i, \tau)\big)
      \big(\varphi[\lambda](\tau, i, \phi_{t,\theta}(i, \tau))
        - \varphi[\lambda](\tau, j, \phi_{t,\theta}(i, \tau))\big)\, d\tau.
  \]
- **Note**: Two adjustments are needed for consistency with the PDMP generator and the backward HJB equation. First, because $\hat{\alpha} \in A$ (`main.tex`, lines 139, 181), the diagonal entry $\hat{\alpha}_i(\tau, i, \theta)$ vanishes identically for every $(\tau, i, \theta)$, making the literal sum identically zero even when the boundary-forcing jump rate $\hat{\alpha}_j(\tau, i, \theta)$ ($j \neq i$) is strictly positive. Second, in the backward HJB integral equation for a minimization problem, the baseline jump generator contribution $\sum_{j \neq i} \hat{\alpha}_j (\varphi_j - \varphi_i)$ enters with a minus sign in front of $(\varphi_i - \varphi_j)$, i.e., $-\hat{\alpha}_j (\varphi_i - \varphi_j)$ rather than $+\hat{\alpha}_j (\varphi_i - \varphi_j)$.
- **Lean counterexample**: `MeanFieldPDMP.erratum_phiInt_diag_vanishes`, `MeanFieldPDMP.erratum_phiInt_literal_sum_eq_zero`, and `MeanFieldPDMP.erratum_phiInt_boundary_jump_nonzero` in `Papers/arxiv_2511_01500/Errata.lean` prove on `ControlMap (Fin 2) T` that `∑ j ∈ Finset.univ.erase i, αHat p i i * (φ i - φ j) = 0` for all `αHat ∈ admissibleControlSet I T`, whereas at the lower water-heater comfort threshold `θ = 50` with `αHat (t, 50) 0 1 = 12` and `φ 0 ≠ φ 1`, the true transition sum `∑ j ∈ Finset.univ.erase 0, αHat (t, 50) 0 j * (φ 0 - φ j)` equals `12 * (φ 0 - φ 1) ≠ 0`.
- **Formalized statement**: `MeanFieldPDMP.hjbIntegralOp` (`Papers/arxiv_2511_01500/HJBOperator.lean`) replaces $+\hat{\alpha}_i(\tau, i, \cdot)(\varphi_i - \varphi_j)$ by $-\hat{\alpha}_j(\tau, i, \cdot)(\varphi_i - \varphi_j)$, i.e., `- αHat (τ, ϕ_{t,θ}(i, τ)) i j * (φ_i - φ_j)`.

---

### 2. Baseline Intensity Term in Optimal Feedback Control ((10), line 295)

- **Compiled source statement**: In Section III.D, (10) (`main.tex`, lines 294–296), the optimal control intensity is written as
  \[
    \alpha_j[\lambda](t, i, \theta)
    = \arg\min_{\alpha \in A}\left\{
        \mathbb{E}\big[G(\alpha, X^{\alpha+\hat{\alpha}})\big]
        + \int_0^T \mathbb{E}\big[p(t, X_t^{\alpha+\hat{\alpha}})\big]\lambda(t)\,dt
      \right\}
    = H'\big(\varphi[\lambda](t, i, \theta) - \varphi[\lambda](t, j, \theta)\big)
      + \hat{\alpha}_i(t, i, \theta).
  \]
- **Note**: Throughout Sections III.A–III.D (`main.tex`, lines 181, 203, 214, 330), the controlled PDMP evolves with total jump intensity $\alpha + \hat{\alpha}$, while the jump penalty $\sum_{j \in I} L(\alpha_j(t, x_t))$ in (2) penalizes only the controlled increment $\alpha$. In (10), the written term $\hat{\alpha}_i(t, i, \theta)$ vanishes by $\hat{\alpha} \in A$, and if interpreted as $\hat{\alpha}_j(t, i, \theta)$ inside $\alpha_j[\lambda]$ it would double-count $\hat{\alpha}_j$ in the total PDMP rate $\alpha[\lambda] + \hat{\alpha}$ and violate the Fenchel–Young optimality condition $L(\alpha_j) - x \alpha_j = -H(x)$ whenever $\hat{\alpha}_j > 0$.
- **Lean counterexample**: `MeanFieldPDMP.erratum_alpha_double_count_suboptimal` in `Papers/arxiv_2511_01500/Errata.lean` proves for any `hl : IsJumpCost μ_l C_l l` and `aHat > 0` that `aLit := jumpOptRate l x + aHat` gives total rate `aLit + aHat = jumpOptRate l x + 2 * aHat` and strictly exceeds the minimal Fenchel–Young value (`-jumpHamiltonian l x < l aLit - x * aLit`).
- **Formalized statement**: `MeanFieldPDMP.dualOptControl` (`Papers/arxiv_2511_01500/HJBDuality.lean`) defines the controlled jump intensity $\alpha_{i,j}[\lambda](t, \theta) = H'(\varphi_i - \varphi_j)$ for $j \neq i$ (and $0$ on $j = i$), so that the total PDMP intensity is $\alpha[\lambda] + \hat{\alpha}$, matching Proposition 4.1 of Séguret (2023) cited at line 311.

---

### 3. Mode-Index Typo in the Lower-Boundary Ramp ((15), line 447)

- **Compiled source statement**: In Section V.A, (15) (`main.tex`, lines 442–450), the fourth case of $\hat{\alpha}_j(t, i, \theta)$ reads
  \[
    12 \frac{\theta_{\min} + d\theta - \theta}{d\theta}
    \quad \text{if } \theta \in [\theta_{\min}, \theta_{\min} + d\theta],\ i = 1 \text{ and } j = 0,
  \]
  immediately following the third case $12$ if $\theta \le \theta_{\min}$, $i = 0$ and $j = 1$.
- **Note**: Placing the lower-boundary ramp $[\theta_{\min}, \theta_{\min} + d\theta]$ on the cooling transition $(i = 1, j = 0)$ rather than the heating transition $(i = 0, j = 1)$ makes $\theta \mapsto \hat{\alpha}_1(t, 0, \theta)$ discontinuous at $\theta_{\min}$ (jumping from $12$ on $(-\infty, \theta_{\min}]$ to $0$ on $(\theta_{\min}, \theta_{\min} + d\theta]$, violating $\hat{\alpha} \in A \subset C_0$) and causes ON heaters at $\theta_{\min}$ to switch OFF with rate $12$.
- **Lean counterexample**: `MeanFieldPDMP.erratum_alphaH_mode_swap_discontinuous` in `Papers/arxiv_2511_01500/Errata.lean` proves for $(\theta_{\min}, \theta_{\max}, d\theta) = (50, 65, 1)$ that `literalBoundaryIntensity 50 65 1` fails continuity at $\theta = 50$ for $(i, j) = (0, 1)$ and evaluates to $12$ at $\theta = 50$ for $(i, j) = (1, 0)$, whereas `repairedBoundaryIntensity 50 65 1` (placing the $[\theta_{\min}, \theta_{\min} + d\theta]$ ramp on $i = 0, j = 1$) is continuous on $\mathbb{R}$ and yields `repairedBoundaryControl T ∈ admissibleControlSet (Fin 2) T`.
- **Formalized statement**: `MeanFieldPDMP.repairedBoundaryIntensity` and `MeanFieldPDMP.repairedBoundaryControl` (`Papers/arxiv_2511_01500/Errata.lean` and `Papers/arxiv_2511_01500/UzawaWaterHeater.lean`) place the lower comfort ramp on $(i = 0, j = 1)$.

---

### 4. Uniform Strong Convexity and $L^2$ Integrability in Assumption `(A2)` (line 229)

- **Compiled source statement**: Assumption `(A2)` (`main.tex`, line 229) assumes that $f : [0, T] \times \mathbb{R} \to \mathbb{R}$ is lower semi-continuous, strictly convex, and twice differentiable in its second argument with gradient Lipschitz uniformly in time, and Section III.D ((9), lines 288–291) asserts that for every $\lambda \in L^2(0, T)$ there exists a unique $v[\lambda] = \arg\min_{v \in L^2(0,T)} \big(F(v) - \int_0^T v(t)\lambda(t)\,dt\big)$ and a unique maximizer $\bar{\lambda} = \arg\max_{\lambda \in L^2(0,T)} W(\lambda)$.
- **Note**: Strict convexity without uniform strong convexity allows bounded-slope functions whose conjugate domain is bounded, so $v \mapsto F(v) - \langle \lambda, v \rangle_{L^2}$ need not be coercive or bounded below on $L^2(0, T)$ (compare Assumption `(A2)` of Séguret, Le Corre, and Oudjane, *ESAIM: Probab. Stat.* 28 (2024), 22–45, cited at line 286, which assumes strong convexity).
- **Lean counterexample**: `MeanFieldPDMP.erratum_A2_noncoercive_unbounded_below` in `Papers/arxiv_2511_01500/Errata.lean` proves on `[0, 1]` that $f(t, e) = \sqrt{1 + e^2}$ is $C^2$, strictly convex on $\mathbb{R}$, and has $1$-Lipschitz derivative uniformly in $t$, yet for the constant multiplier $\lambda \equiv 2$ in `L2Interval 1` the functional `v ↦ aggCost 1 f v - inner ℝ lam v` is unbounded below and admits no minimizer in `L2Interval 1`.
- **Formalized statement**: `MeanFieldPDMP.IsCouplingCost` (`Papers/arxiv_2511_01500/CostConjugate.lean`) requires uniform $\mu_f$-strong convexity ($\mu_f > 0$) in the second variable together with $t \mapsto f(t, 0) \in L^1(0, T)$ and $t \mapsto \partial_e f(t, 0) \in L^2(0, T)$ (satisfied by the Section V quadratic tracking cost (13) $f(t, e) = \kappa(e - r_t)^2$ via `isCouplingCost_quad_tracking`).

---

### 5. Boundary Normalization $l(0) = 0$ in Assumption `(A4)` (lines 233–248)

- **Compiled source statement**: Assumption `(A4)` (`main.tex`, lines 233–242) defines $L(x) = l(x)$ for $x > 0$, $L(0) = 0$, and $L(x) = +\infty$ for $x < 0$, where $l \in C^1(\mathbb{R}_+, \mathbb{R}_+)$ is an increasing strongly convex function bounded above by a quadratic, and (10) (`main.tex`, line 295) characterizes the optimal jump rate via $H'(\varphi_i - \varphi_j)$ where $H = L^*$ is defined in (5).
- **Note**: Without $l(0) = 0$, setting $L(0) = 0$ introduces a downward jump at the origin whenever $l(0) > 0$, flattening $H(x) = \sup_{y \ge 0}(xy - L(y))$ to $0$ on a neighborhood of $[0, l'(0)]$ where $(l')^{-1}(x) > 0$, so $H'$ fails to exist globally or fails to equal $\max(0, (l')^{-1})$ (compare Séguret (2023), Assumption `(A4)`, which normalizes $l(0) = 0$).
- **Lean counterexample**: `MeanFieldPDMP.erratum_A4_nonzero_at_origin_breaks_conjugate_deriv` in `Papers/arxiv_2511_01500/Errata.lean` proves for $l(y) = y^2 / 2 + 1$ that $H(x) = 0$ for all $x \le 1$, so `deriv (jumpHamiltonian l) (1 / 2) = 0 ≠ 1 / 2 = jumpOptRate l (1 / 2)`.
- **Formalized statement**: `MeanFieldPDMP.IsJumpCost` (`Papers/arxiv_2511_01500/CostConjugate.lean`) includes `l 0 = 0` (satisfied by the Section V cost $l(x) = x^2 / 2$ via `isJumpCost_half_sq`).

---

### 6. Inward-Pointing Boundary Drift Condition in `IsHJBData` (Assumption `(A1)`, lines 227, 250)

- **Compiled source statement**: Assumption `(A1)` (`main.tex`, line 227) assumes that the continuous state remains almost surely in $[\theta_0, \theta_\infty]$, and the subsequent discussion (line 250) notes that for water heaters, starting in $[\theta_0, \theta_\infty]$ ensures staying in $[\theta_0, \theta_\infty]$.
- **Formalized statement**: `MeanFieldPDMP.IsHJBData` (`Papers/arxiv_2511_01500/HJBOperator.lean`) formalizes this forward-invariance guarantee via the inward-pointing boundary drift condition `∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ b t i θ₀ ∧ b t i θ₁ ≤ 0`. This ensures that the characteristic ODE flow `charFlow` stays inside `[θ₀, θ₁]` (without requiring `b` to vanish at the endpoints) and is satisfied by the Section V water-heater affine ODE (14) via `charFlow_mem_Icc_waterHeater`.

## Source & Attribution

- **Title**: *Mean Field Control of Thermostatically Controlled Loads as Piecewise Deterministic Markov Processes*
- **Author(s)**: Thomas Le Corre, Adrien Séguret, Ana Bušić
- **Copyright**: Copyright © 2025 Thomas Le Corre, Adrien Séguret, Ana Bušić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.01500 (`arXiv:2511.01500v1`); arXiv math.OC (2025-11-03)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizable mathematical definitions, constructions, duality characterizations, algorithmic convergence guarantees, numerical stability criteria, and analytical water-heater use-case properties in compiled `main.tex` (Sections II–V, up to `\end{document}`) are formalized inside `namespace Papers.arxiv_2511_01500.MeanFieldPDMP` under standard Lean axioms:

- **Section II (Preliminaries)**: Hybrid state space $\mathcal{X} = I \times \mathbb{R}$, bounded continuous jump-intensity space `ControlMap I T` and closed convex cone $A$ (`admissibleControlSet`), $1$-Wasserstein state space `WassersteinState I` and law-path space `FlowLawPath I T`, nonautonomous Lipschitz drift fields `IsDriftField` and characteristic ODE flows `charFlow` with compact interval invariance, PDMP infinitesimal generator `pdmpGenerator`, cumulative exit rate `cumExitRate`, exponential survival kernel `survivalProb`, post-jump transition kernel `postJumpKernel`, and weak Kolmogorov forward continuity equation `IsControlledPDMPLaw` (instantiated on deterministic pushforward flows).
- **Section III (Problem Formulation)**: $N$-agent empirical objective $J_N(\alpha)$ ((1), `nAgentEmpiricalCost`), individual path cost $G(\alpha, X)$ ((2), `indivLawCost`), mean-field objective $J(\alpha)$ ((3), `meanFieldCost`), and the $N$-agent Jensen lower bound $J(\alpha) \le J_N(\alpha)$ (`meanFieldCost_le_nAgentEmpiricalCost`); Fenchel conjugate $H = L^*$ ((5), `jumpHamiltonian`) and optimal jump rate $H'$ (`jumpOptRate`) under repaired `(A4)` (`IsJumpCost`); aggregate coupling functional $F$ (`aggCost`), conjugate $F^*$ (`aggCostConj`), and unique dual optimal consumption $v[\lambda]$ ((9), `dualOptConsumption`) on `L2Interval T` under repaired `(A2)` (`IsCouplingCost`); Banach contraction existence, uniqueness, a priori bounds, and $L^2([0, T])$-Lipschitz continuity of the HJB mild integral value function $\varphi[\lambda]$ ((11), `hjbValueFn`) and optimal feedback jump intensity $\alpha[\lambda]$ ((10), `dualOptControl`); constrained reformulation $\bar{J}(\alpha, v)$ ((6)), Lagrangian $\mathcal{L}(\alpha, v, \lambda)$ ((7)), dual functional $W(\lambda)$ ((8), `dualFn`), $(1 / L_f)$-strong concavity, existence and uniqueness of the dual maximizer $\bar{\lambda}$ (`dualMax`), Gâteaux/Fréchet differential $DW(\lambda)(\mu)$ ((12), `dualGateauxDeriv`, `hasFDerivAt_dualFn`), and strong duality / a.e. constraint feasibility at $\bar{\lambda}$ under smooth HJB trajectory verification.
- **Section IV (Algorithm)**: Harmonic step size $\rho_k = a / (k + 1)$ (`uzawaStepSize`) satisfying Robbins–Monro conditions, unbiased empirical gradient estimator $U_{k+1}$ (`uzawaEmpGrad`) with $O(1 / M)$ Monte Carlo variance scaling, almost sure and $L^2$ convergence (with $O(1 / (k + 1))$ harmonic rate) of the stochastic Uzawa iteration (`uzawaIter`), and Courant–Friedrichs–Lewy (`IsCFLStable`) and jump-rate (`IsJumpRateStable`) discrete maximum-principle stability of the backward upwind HJB discretization.
- **Section V (Numerical Results)**: Water-heater affine thermal ODE ((14), `waterHeaterDrift`) with invariant physical temperature interval $[\theta_0, \theta_\infty]$, repaired boundary-forcing control $\hat{\alpha}$ ((15), `repairedBoundaryControl`) with $5$-minute mean boundary switching time and $15$-minute survival bound $e^{-3} < 0.055$, closed-form quadratic Hamiltonian $H(x) = \max(x, 0)^2 / 2$ and tracking dual profile $v[\lambda](t) = r(t) + \lambda(t) / (2\kappa)$ for (13), and peak/off-peak electricity pricing with strict Jensen cost reduction and peak-load smoothing under $3$-class staggered tariffs. Empirical Monte Carlo trajectory plots (`Figures 1–5`, `DataFigures/*.txt`) are numerical simulation outputs rather than theorem statements; their governing analytical formulas and qualitative properties are formalized in `UzawaWaterHeater.lean`.
- **Statement Discrepancies (`## Formalization Notes`)**: Five notation and boundary-hypothesis discrepancies in (11), (10), (15), `(A2)`, and `(A4)`, together with the inward-pointing boundary drift convention in `IsHJBData`, are documented in `## Formalization Notes` with compiling counterexamples in `Papers/arxiv_2511_01500/Errata.lean`.

## Module Map

- `Papers/arxiv_2511_01500.lean`: Umbrella export module.
- `Papers/arxiv_2511_01500/StateSpace.lean`: Control cone $A$, $1$-Wasserstein state/path spaces, characteristic ODE flow $\phi_{t,\theta}$, and $L^2([0, T])$ carrier.
- `Papers/arxiv_2511_01500/CostConjugate.lean`: Jump cost $L$, Hamiltonian $H = L^*$ ((5)), optimal rate $H'$, aggregate coupling cost $F$, conjugate $F^*$, and dual optimizer $v[\lambda]$ ((9)).
- `Papers/arxiv_2511_01500/PDMPDynamics.lean`: Smooth test functions, PDMP generator, exit/survival/post-jump kernels, and weak Kolmogorov forward continuity equation.
- `Papers/arxiv_2511_01500/CostFunctionals.lean`: Individual expected cost ((2)), aggregate consumption profile in $L^2([0, T])$, mean-field cost $J(\alpha)$ ((3)), $N$-agent empirical cost $J_N(\alpha)$ ((1)), and Jensen bound $J(\alpha) \le J_N(\alpha)$.
- `Papers/arxiv_2511_01500/HJBOperator.lean`: Compact HJB state domain, repaired HJB mild integral operator ((11)), local Lipschitz Hamiltonian bounds, and truncated operator.
- `Papers/arxiv_2511_01500/HJBFixedPoint.lean`: Exponentially weighted contraction, a priori $L^\infty$ bounds, unique HJB value function $\varphi[\lambda]$, and $L^2([0, T])$-Lipschitz continuity.
- `Papers/arxiv_2511_01500/HJBDuality.lean`: Dual optimal feedback control $\alpha[\lambda]$ ((10)), characteristic semigroup/ODE identities, and smooth Fenchel–Young HJB verification.
- `Papers/arxiv_2511_01500/LagrangianVerification.lean`: Constrained formulation $\bar{J}(\alpha, v)$ ((6)), Lagrangian $\mathcal{L}(\alpha, v, \lambda)$ ((7)), weak duality, and trajectory HJB verification.
- `Papers/arxiv_2511_01500/DualProblem.lean`: Dual functional $W(\lambda)$ ((8)), $(1 / L_f)$-strong concavity, unique maximizer $\bar{\lambda}$, Gâteaux/Fréchet differential $DW(\lambda)(\mu)$ ((12)), and strong duality.
- `Papers/arxiv_2511_01500/UzawaWaterHeater.lean`: Algorithm 1 stochastic Uzawa convergence, CFL & jump-rate discretization stability, water-heater thermal dynamics ((14)), boundary switching ((15)), signal tracking ((13)), and $3$-class electricity tariff smoothing.
- `Papers/arxiv_2511_01500/Errata.lean`: Compiling counterexamples on genuine carriers for the five source discrepancies recorded in `## Formalization Notes`.
