# Dynamical System Parameter Path Optimization using Persistent Homology

Lean 4 formalization of **Max M. Chumley** and **Firas A. Khasawneh**, *Dynamical System Parameter Path Optimization using Persistent Homology* (`arXiv:2505.00782v1`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source of Max M. Chumley and Firas A. Khasawneh, *Dynamical System Parameter Path Optimization using Persistent Homology*, `arXiv:2505.00782v1` (2025-05-01), along with the corresponding Lean 4 counterexamples and amended statements in `Papers.arxiv_2505_00782`.

---

### 1. Forward Integration Limits with Leading Minus Sign in the Adjoint Gradient Formula

- **Source location**: `Sections/methods.tex`, Section 2.3, line 44 (third displayed equation in Section 2, `arXiv:2505.00782v1`).
- **Printed statement**: For a parameterized dynamical system $\dot{x} = f(x(t), t, \mu)$ on $[t_0, t_f]$ with terminal loss $L(x(t_f))$, adjoint state $a(t) = \partial L / \partial x(t)$, and adjoint ODE
  $$\frac{da(t)}{dt} = -a(t)^T \frac{\partial f(x(t), t, \mu)}{\partial x}$$
  (`Sections/methods.tex`, line 48), the parameter gradient cited from Chen et al. (2018) is written with forward integration limits from $t_0$ to $t_f$ and a leading minus sign:
  $$\frac{\partial L}{\partial \mu} = -\int_{t_0}^{t_f} a(t)^T \frac{\partial f(x(t), t, \mu)}{\partial \mu}\,dt.$$
- **Explanation**: In Chen et al. (2018, *Neural Ordinary Differential Equations*, Eq. (5) and Appendix B), the leading minus sign accompanies oriented *backward* integration from $t_f$ down to $t_0$:
  $$-\int_{t_f}^{t_0} a(t)^T \frac{\partial f(x(t), t, \mu)}{\partial \mu}\,dt = +\int_{t_0}^{t_f} a(t)^T \frac{\partial f(x(t), t, \mu)}{\partial \mu}\,dt.$$
  Under terminal condition $a(t_f) = \nabla L(x(t_f))$ and $\dot{a}(t) = -(\partial f / \partial x)^T a(t)$, replacing $\int_{t_f}^{t_0}$ by $\int_{t_0}^{t_f}$ while retaining the minus sign reverses the sign of every nonzero parameter gradient.
- **Lean counterexample**: `Papers.arxiv_2505_00782.not_printed_eq3_forward_sign_scalar_linear` in `Papers/arxiv_2505_00782/AdjointSensitivity.lean` instantiates the smooth constant-velocity ODE $\dot{x} = \mu$ on `EuclideanSpace ℝ (Fin 1)` over $[0, 1]$ from $x(0) = 0$ with linear loss $L(y) = y_0$. Here $x(t) = t \mu$, $a(t) \equiv 1$ satisfies both $a(1) = \nabla L(x(1))$ and the adjoint ODE, and the true parameter gradient is $+1$, whereas $-\int_0^1 a(t)^T (\partial f / \partial \mu)\,dt = -1 \ne +1$.
- **Amended Lean statements**: `Papers.arxiv_2505_00782.adjoint_sensitivity_grad_eq_integral` and `Papers.arxiv_2505_00782.adjoint_sensitivity_grad_euclidean_vecMul` (forward-limit formula $+\int_{t_0}^{t_f}$), together with `Papers.arxiv_2505_00782.adjoint_sensitivity_grad_eq_neg_backward_integral` and `Papers.arxiv_2505_00782.adjoint_sensitivity_grad_euclidean_neg_backward_vecMul` (Chen et al. backward-limit formula $-\int_{t_f}^{t_0}$).

---

### 2. Persistent Entropy Uniformity Direction and Domain of Lipschitz Continuity

- **Source location**: `Sections/methods.tex`, Section 2.4.3 (*Chaos*), line 90 (`arXiv:2505.00782v1`).
- **Printed statement**: Following the Shannon persistent-entropy definition $E = -\sum_i p_i \log_2(p_i)$ with $p_i = \ell_i^1 / \sum_j \ell_j^1$ (`Sections/methods.tex`, lines 88–90), the prose states: *"so if the lifetimes are more unevenly distributed, persistent entropy is larger and for lifetimes that are more concentrated, $E$ is smaller. Persistent entropy was shown to be stable under small perturbations in [Atienza et al., 2020] and is a Lipschitz function"*.
- **Explanation**:
  1. For fixed diagram cardinality $N \ge 1$ and positive total persistence, Shannon persistent entropy vanishes when lifetime mass is concentrated on a single bar and uniquely attains its global maximum $\log_2 N$ when lifetimes are *uniformly* (evenly) distributed across all $N$ bars ($\ell_1 = \dots = \ell_N$), taking strictly smaller values on uneven lifetime distributions. This property directly accounts for the numerical behavior noted in Section 4.1 (`Sections/validation.tex`, line 56), where normalized persistent entropy approaches its maximum value $1$ in the fixed-point region populated by many equal low-lifetime bars.
  2. Because $\frac{d}{dp}(-p \log_2 p) = -(\ln p + 1) / \ln 2 \to +\infty$ as $p \to 0^+$, persistent entropy is continuous on the positive-total-persistence cone and Lipschitz on every subcone $\{\ell \mid \forall i,\, \delta \le \ell_i\}$ bounded away from zero by $\delta > 0$ (matching the scale-separation hypotheses in Atienza et al., 2020), but is not globally Lipschitz on the open positive orthant $(0, \infty)^N$ for $N \ge 2$.
- **Lean counterexamples**: `Papers.arxiv_2505_00782.not_lipschitzOnWith_persistentEntropy_pos` (proving `¬ LipschitzOnWith K persistentEntropy {ℓ : Fin 2 → ℝ | ∀ i, 0 < ℓ i}` for every `K : ℝ≥0`), `Papers.arxiv_2505_00782.not_globally_lipschitz_persistentEntropy_at_boundary`, and `Papers.arxiv_2505_00782.persistentEntropy_eq_logb_card_iff` (characterizing $E(\ell) = \log_2 N \iff \forall i,\, \ell_i = \mathrm{avgPers}(\ell)$) in `Papers/arxiv_2505_00782/CostLibrary.lean`.
- **Amended Lean statements**: `Papers.arxiv_2505_00782.persistentEntropy_single_pos_eq_zero`, `Papers.arxiv_2505_00782.persistentEntropy_le_logb_card`, `Papers.arxiv_2505_00782.persistentEntropy_eq_logb_card_iff`, `Papers.arxiv_2505_00782.continuousOn_persistentEntropy`, and `Papers.arxiv_2505_00782.lipschitzOnWith_persistentEntropy_of_ge_pos`.

---

### 3. Omitted Basepoint Translation in the Global Sampling Step Formula

- **Source location**: `Sections/methods.tex`, Section 3.1 (*Navigation Schemes — Global Sampling*), line 138 (`arXiv:2505.00782v1`).
- **Printed statement**: Given unit step direction $\hat{\mu} = (\mu_k - \mu_{k-1}) / \|\mu_k - \mu_{k-1}\|$ toward the step-$k$ maximizer, the path update is written as *"the next point on the path is computed as $(x_k, y_k) = \alpha \hat{\mu}$ where $\alpha$ is the step size"*.
- **Explanation**: The printed expression omits the current-iterate basepoint $\mu_{k-1}$ in the additive step $\mu_{k-1} + \alpha \hat{\mu}$. Because $\|\hat{\mu}\|_2 \le 1$, the vector $\alpha \hat{\mu}$ always lies in the origin-centered closed ball $\overline{B}(0, |\alpha|)$; on the paper's Lorenz setup (`Sections/methods.tex`, lines 131–139: domain $\Omega = [80, 300] \times [4, 50]$, starting parameter $\mu_0 = (153, 45)$, target $\mu^* = (300, 4)$, step size $\alpha = 0.1$), $\alpha \hat{\mu}$ exits $\Omega$ on the first step rather than advancing from $(153, 45)$ toward $(300, 4)$ as depicted in Figure 5(a).
- **Lean counterexample**: `Papers.arxiv_2505_00782.printedGlobalStep_not_mem_lorenzPrelimDomain` in `Papers/arxiv_2505_00782/NavigationSchemes.lean`.
- **Amended Lean statements**: `Papers.arxiv_2505_00782.navStep` ($\mu_{\mathrm{prev}} + \alpha \hat{\mu}$), `Papers.arxiv_2505_00782.navStep_mem_paramBox`, `Papers.arxiv_2505_00782.dist_navStep_target`, and `Papers.arxiv_2505_00782.navStep_lorenzPrelimStart_mem_domain`.

---

### 4. Omitted Basepoint in the Local Sampling Rectangular Trust Region

- **Source location**: `Sections/methods.tex`, Section 3.1 (*Navigation Schemes — Local Sampling*), line 142 (`arXiv:2505.00782v1`).
- **Printed statement**: For current iterate $(x_{k-1}, y_{k-1}) \in [x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}]$ and confidence factor $\gamma \in [0, 1]$, the Local Sampling trust region is written as
  $$\Omega_k = \{(x, y) \in (1 - \gamma)[x_{k-1} - x_{\min},\, x_{\max} - x_{k-1}] \times (1 - \gamma)[y_{k-1} - y_{\min},\, y_{\max} - y_{k-1}] : k = 1 \dots N\}.$$
- **Explanation**: Omitting the basepoint $(x_{k-1}, y_{k-1})$ both displaces the search box away from the current iterate and reverses the interval order whenever a coordinate lies above the midpoint of its global bounds. At the paper's Lorenz starting point $(x_0, y_0) = (153, 45)$ in $\Omega = [80, 300] \times [4, 50]$, one has $y_0 - y_{\min} = 41 > 5 = y_{\max} - y_0$, so the printed second-coordinate interval is empty for every $\gamma \in [0, 1)$, collapses to $\{(0, 0)\} \notin \Omega$ at $\gamma = 1$, and is disjoint from $\Omega$ for all $\gamma \in [0, 1]$. Restoring the basepoint yields the centered rectangular trust region
  $$[\mu_{k-1, i} - (1 - \gamma)(\mu_{k-1, i} - \mu_{\min, i}),\; \mu_{k-1, i} + (1 - \gamma)(\mu_{\max, i} - \mu_{k-1, i})] = [\gamma \mu_{k-1, i} + (1 - \gamma)\mu_{\min, i},\; \gamma \mu_{k-1, i} + (1 - \gamma)\mu_{\max, i}],$$
  which contains $\mu_{k-1}$, lies inside $\Omega$, expands to $\Omega$ at $\gamma = 0$, and contracts to $\{\mu_{k-1}\}$ as $\gamma \to 1$.
- **Lean counterexamples**: `Papers.arxiv_2505_00782.printedLocalSearchBox_lorenzStart_eq_empty` and `Papers.arxiv_2505_00782.printedLocalSearchBox_lorenzStart_disjoint_domain` in `Papers/arxiv_2505_00782/NavigationSchemes.lean`.
- **Amended Lean statements**: `Papers.arxiv_2505_00782.localTrustBox`, `Papers.arxiv_2505_00782.mem_localTrustBox_self`, `Papers.arxiv_2505_00782.localTrustBox_subset_paramBox`, `Papers.arxiv_2505_00782.localTrustBox_zero`, `Papers.arxiv_2505_00782.localTrustBox_one`, and `Papers.arxiv_2505_00782.localTrustBox_antitone`.

## Source & Attribution

- **Title**: *Dynamical System Parameter Path Optimization using Persistent Homology*
- **Author(s)**: Max M. Chumley, Firas A. Khasawneh
- **Copyright**: Copyright © 2025 Max M. Chumley, Firas A. Khasawneh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00782 (`arXiv:2505.00782v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using zero custom axioms, zero `sorry`s, and zero imported `megatheorem`s.

- **Analytical coverage**: Covers the full analytical framework of Sections 1–5 of `arXiv:2505.00782v1` — Euclidean point-cloud Vietoris–Rips and Čech filtrations, persistent $\mathbb{Z}_2$-homology diagrams and bottleneck Lipschitz stability, general-position openness and Fréchet differentiability of Vietoris–Rips persistence pairs, continuous-time adjoint sensitivity and multi-sample backpropagation through $V \circ B \circ B'$, the topological cost function library (maximum, total, average, and top-$n$ persistence, Shannon and normalized persistent entropy, exponential forbidden-region and box penalties, detached multi-objective loss balancing, gradient norm clipping, and decayed learning rates), Global and Local Sampling derivative-free navigation schemes, the governing Rössler, base-excited magnetic pendulum, and Lorenz ODE systems (smoothness, non-singularity, equilibria, Jacobians, and Lorenz Lyapunov trapping), Adam parameter navigation step bounds, and concrete end-to-end pipeline benchmarks.
- **Computational scope boundary**: Multi-epoch floating-point ODE/Gudhi optimization runs, $500 \times 500$ SHGO grid searches, and empirical trajectory plots reported in Figures 2 and 5–24 are numerical experiments rather than analytical theorems. Their governing differential equations, steady-state sampling grids, Z-score normalization properties, regularizers, and learning-rate schedules are formalized analytically in `ValidationSystems.lean` and `AdamNavigation.lean`.

## Module Overview

All paper-specific declarations reside in `namespace Papers.arxiv_2505_00782` and are re-exported by `Papers/arxiv_2505_00782.lean`:

| Module | Paper Section(s) | Mathematical Content |
|:--- |:--- |:--- |
| `PersistenceOptimization.lean` | §1, §2.1–§2.2 | Euclidean $N$-point clouds, open-ball intersection criterion $\mathrm{dist}(x, y) < 2r$, Vietoris–Rips and Čech filtrations, persistent $\mathbb{Z}_2$-homology diagrams, bottleneck stability, `IsInGeneralPosition` openness and unique attaching edges, Leygonie–Oudot–Tillmann directional and Fréchet derivatives, chain rule on $V \circ B$, single-step gradient-descent decrease, and planar 1D loop benchmarks. |
| `AdjointSensitivity.lean` | §2.3 | Parameterized ODEs $\dot{x} = f(x(t), t, \mu)$ on real Banach/Hilbert spaces, Picard integral representation, linearized forward sensitivity and backward adjoint ODEs with Grönwall bounds, forward- and backward-limit adjoint sensitivity gradient formulas, Euclidean row-vector Jacobian specializations, multi-sample point-cloud adjoint gradients, and $V \circ B \circ B'$ descent. |
| `CostLibrary.lean` | §2.4, §4 | `maxPers`, `totPers`, `avgPers`, `topNPers`, `persistentEntropy`, and `normalizedPersistentEntropy` (scale invariance, Gibbs $\log_2 N$ bound and uniform attainment, positive-subcone Lipschitz bound, and boundary/open-orthant non-Lipschitz witnesses); `forbiddenPenalty`, `boxForbiddenPenalty`, and `lifespanCapPenalty`; `signedDetachedBalancedLoss`, `clipGrad` nonexpansiveness, and `decayedLR` Cauchy trajectory convergence. |
| `NavigationSchemes.lean` | §3 | Rectangular parameter boxes, Lorenz $(\rho, \sigma)$ parameter slice $(\beta = 8/3)$, Global Sampling fractional boxes $\Omega_k$ and Weierstrass maximizer existence, additive unit-direction updates `navStep`, centered Local Sampling trust regions `localTrustBox`, componentwise window standard-deviation bounds ($\sigma_i \le 1$, half-split attainment for $p = 2m$, odd-window bound $\sigma_i^{(5)} \le \sqrt{24/25}$), and confidence factor $\gamma = 1 - \prod_{i=1}^D \sigma_i^{(p)} \in [0, 1]$. |
| `ValidationSystems.lean` | §4.1–§4.3, §5 | Uniform steady-state trajectory sampling grids (`rosslerSampleGrid`, `magPendulumSampleGrid`, `lorenzValSampleGrid`), coordinatewise Z-score standardization and metric distortion, Rössler ODE (smoothness, discriminant equilibrium criterion, state/parameter Jacobians), base-excited magnetic pendulum ODE (minimum separation $r(\theta) \ge d > 0$, strict `arcsin` guard, exact polar identities, global $C^\infty$ regularity, unforced vertical equilibrium), and Lorenz ODE ($\mathbb{Z}_2$ rotational symmetry, divergence, equilibria, state/parameter Jacobians, and global Lyapunov absorbing ellipsoid). |
| `AdamNavigation.lean` | §4.1–§4.3, §2–§4 synthesis | `adamParamNavStep` and `adamParamNavRollout` combining `decayedLR`, `clipGrad`, and `Optimization.adamStep`; coordinatewise overshoot and box-buffer safety bounds; exact step-budget sums for the Rössler and Lorenz decay schedules; and `exists_joint_pipeline_nonvacuity_witness` + `benchmark_adamParamNavStep_witness` verifying all pipeline hypotheses simultaneously on a smooth planar periodic oscillator. |
