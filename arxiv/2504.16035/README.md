# Universal Differential Equations for Optimal Control Problems and Its Application on Cancer Therapy (`arXiv:2504.16035`)

## Formalization Notes

The following discrepancies in the compiled source `A_OP_Mar2025.tex` (`arXiv:2504.16035v2`, Wenjing Zhang, Wandi Ding, Huaiping Zhu, *Universal differential equations for optimal control problems and its application on cancer therapy*) were identified during formalization, accompanied by compiling Lean 4 counterexamples on genuine mathematical models and amended theorems.

### 1. Terminal Transversality Condition (Eq. (22), Section 3.3)

- **Source statement**: In Section 3.3 (Eq. (22)), the transversality boundary condition for the adjoint variable $\lambda(t)$ is printed as
  $$\lambda(t) = 0 \quad \text{(transversality condition)}.$$
- **Note**: For a free-endpoint problem on $[t_0, t_1]$ without terminal payoff ($\phi \equiv 0$), transversality holds at the terminal time $t_1$, i.e., $\lambda(t_1) = 0$, rather than identically for all $t \in [t_0, t_1]$. Requiring $\lambda(t) \equiv 0$ contradicts the adjoint differential equation Eq. (21) whenever $\nabla_y f + (D_y g)^T \lambda \neq 0$.
- **Counterexample and formalization**: `Papers.arxiv_2504_16035.counterexample_identically_zero_adjoint` (`UdeOptimalControl.lean`) proves that for $y'(t) = u(t)$ and $f(t, y, u) = y + u^2$ on $[0, 1]$, Eq. (21) forces $\lambda'(t) = -1$, which cannot hold if $\lambda(t) = 0$ on $[0, 1]$. The amended theorems `ude_gradient_eq_integral_hamiltonian_deriv` and `ude_coordinate_bolza_optimality_of_pmp` impose the terminal condition `lam t₁ = 0`.

### 2. Pointwise vs. Integral Stationarity (Eq. (24), Section 3.3)

- **Source statement**: From the integral stationarity condition at an optimal parameter vector $p^*$ (Eq. (23)),
  $$0 = \int_{t_0}^{t_1} \left[\frac{\partial f}{\partial p_r} + \lambda(t) \circ \frac{\partial g}{\partial p_r}\right]\Bigg|_{y^*, p^*} dt,$$
  Section 3.3 infers Eq. (24):
  $$\frac{\partial}{\partial p_r} f(t, y^*(t), p^*) + \lambda(t) \circ \frac{\partial}{\partial p_r} g(t, y^*(t), p^*) = 0 \quad \text{for all } t_0 \le t \le t_1.$$
- **Note**: When $u(t, p) = \mathrm{NN}(t, p)$ ranges over a finite-dimensional parameter space $p \in \mathbb{R}^s$ rather than arbitrary measurable variations $u(\cdot)$, a time-integrated partial derivative $\int_{t_0}^{t_1} \partial_{p_r} H(t)\,dt = 0$ does not imply that the integrand vanishes pointwise on $[t_0, t_1]$.
- **Counterexample and formalization**: `Papers.arxiv_2504_16035.counterexample_pointwise_stationarity_and_pmp` (`UdeOptimalControl.lean`) constructs the 1-state, 1-control problem $y'(t) = u(t)$, $f(t, y, u) = \frac{1}{2}(u - (t - \frac{1}{2}))^2$ on $[0, 1]$ with constant neural control $u(t, p) = p$. At the unique global minimizer $p^* = 0$, $\int_0^1 \partial_p H(t, 0)\,dt = 0$ holds while $\partial_p H(0, 0) = \frac{1}{2} \neq 0$, and $H(0, \cdot)$ attains neither a minimum nor a maximum at $u^*(0) = 0$. `ude_stationary_integral_optimality` formalizes the exact integral stationarity condition Eq. (23), while `ude_pointwise_pmp_of_stationarity_and_convexity` proves pointwise Hamiltonian minimization under explicit pointwise stationarity and convexity in $p$.

### 3. Hamiltonian Inequality Direction in Theorem 1 (Section 3.3)

- **Source statement**: For the minimization objective $\min_u \int_{t_0}^{t_1} f(t, y(t), u(t))\,dt$ (Eq. (14) in Section 3.1; note that the LaTeX source assigns Eq. (14) the same internal label as Eq. (12) in Section 2.3) with Hamiltonian $H(t, y, u, \lambda) = f(t, y, u) + \lambda \cdot g(t, y, u)$ and adjoint equation $\lambda'_i = -\partial_{y_i} H$ (Eq. (21)), Theorem 1 states
  $$H(t, y^*(t), u, \lambda(t)) \le H(t, y^*(t), u^*(t), \lambda(t)).$$
- **Note**: With the sign convention $H = f + \lambda \cdot g$ and $\lambda' = -\nabla_y H$ for a minimization problem, an optimal control $u^*(t)$ minimizes (rather than maximizes) $H(t, y^*(t), \cdot, \lambda(t))$:
  $$H(t, y^*(t), u^*(t), \lambda(t)) \le H(t, y^*(t), u, \lambda(t)).$$
- **Counterexample and formalization**: `Papers.arxiv_2504_16035.counterexample_theorem1_inequality_direction` (`UdeOptimalControl.lean`) exhibits $y'(t) = u(t)$, $y(0) = 0$, $f(t, y, u) = u^2$, $u(t, p) = p$ on $[0, 1]$ with global minimizer $p^* = 0$ ($u^*(t) \equiv 0$, $\lambda(t) \equiv 0$), where $H(t, 0, 1, 0) = 1 > 0 = H(t, 0, 0, 0)$. The repaired minimization inequality and resulting global Bolza optimality are proved in `ude_pointwise_pmp_of_stationarity_and_convexity`, `ude_global_bolza_optimality_of_pointwise_pmp`, and `ude_coordinate_bolza_optimality_of_pmp`.

### 4. Control-Bound Indices in the Sliding Transformation (Eq. (34), Section 4.2)

- **Source statement**: For $u_1(t) \in (m_1, M_1)$ and $u_2(t) \in (m_2, M_2)$, Eq. (34) prints
  $$u_2(t) = u_2(NN_p[2,t]) = M_1 + \frac{M_1 - m_1}{2}(NN_p[2,t] - 1).$$
- **Note**: The bounds $(m_1, M_1)$ are repeated in the formula for $u_2(t)$ instead of $(m_2, M_2)$ (compare Eq. (36) in Section 4.5, where $u_2(t) = M_2 + \frac{M_2 - m_2}{2}(NN[2,t] - 1)$).
- **Counterexample and formalization**: `Papers.arxiv_2504_16035.counterexample_slideDown_typo` (`CancerImmunotherapy.lean`) verifies on the Section 4.3 dosing intervals $(m_1, M_1) = (1, 3)$ and $(m_2, M_2) = (-3, 1)$ that $1 + \frac{3 - 1}{2}(\tanh y - 1) \in (1, 3)$ lies strictly outside $(m_2, M_2) = (-3, 1)$ for all $y \in \mathbb{R}$. `nnImmunotherapyControl` uses `slideDown m₂ M₂`, and `nnImmunotherapyControl_mem_strictBox` proves $u(t) \in (m_1, M_1) \times (m_2, M_2)$ for all network parameters and times.

### 5. Layer Index Range in Backpropagation Gradients (Eq. (9), Section 2.2)

- **Source note**: Eq. (9) prints the layer range as $l = L-1, \dots, 1$ for $\partial \mathcal{L} / \partial w^{(l)}_{jk}$ and $\partial \mathcal{L} / \partial b^{(l)}_j$, whereas weight matrices $W^{(l)}$ and biases $b^{(l)}$ are indexed by $l = 2, \dots, L$ in Eqs. (1) and (6) (while $l = L-1, \dots, 1$ is the backward error recursion range for $\delta^{(l)}$ in Eq. (8)). `NeuralNetBackprop.lean` formalizes the exact single-layer parameter gradient formulas in `weightGrad`, `biasGrad`, and `singleLayer_directional_deriv_eq_backprop`.

## Source & Attribution

- **Title**: *Universal differential equations for optimal control problems and its application on cancer therapy*
- **Author(s)**: Wenjing Zhang, Wandi Ding, Huaiping Zhu
- **Copyright**: Copyright © 2025 Wenjing Zhang, Wandi Ding, Huaiping Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16035 (`arXiv:2504.16035v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the mathematical definitions, variational sensitivity derivations, Pontryagin optimality theorems, cancer immunotherapy and chemo-immunotherapy ODE models, and baseline parameter tables from `A_OP_Mar2025.tex` (`arXiv:2504.16035v2`). All theorems are proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry` placeholders, building on `PaperLib.NumericalAnalysis.NeuralNetwork.Defs` and `PaperLib.Optimization.Control.MaximumPrinciple.Basic`.

### Scope Boundaries

- **Analytical scope**: All equations, variational identities, Pontryagin minimum principle results, neural-network control parameterizations, dynamical invariants, and Tables 1–2 in `A_OP_Mar2025.tex` are formalized. Numerical simulation trajectories plotted in Figures 1–3 (produced externally in Julia with `Lux.jl`, Adam, and BFGS) are empirical solver plots outside the theorem scope.
- **Source discrepancies**: Five mathematical/typographical discrepancies in Sections 2.2, 3.3, and 4.2 of the compiled preprint are documented in `## Formalization Notes` alongside compiling counterexamples and amended theorems.

## Module Map

| File | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2504_16035.lean`](Papers/arxiv_2504_16035/) | Full paper export | Top-level module re-exporting all formalization modules |
| [`NeuralNetBackprop.lean`](Papers/arxiv_2504_16035/NeuralNetBackprop.lean) | Section 2 (Sections 2.1–2.3, Eqs. (1)–(13)) | Hadamard product, diagonal derivative matrices, softmax properties, forward propagation with final activation, MSE loss, gradient descent Taylor decrease and local-minimum stationarity, backpropagation chain rule, and UDE sensitivity error (Eqs. (12)–(13)) |
| [`UdeOptimalControl.lean`](Papers/arxiv_2504_16035/UdeOptimalControl.lean) | Section 3 (Sections 3.1–3.3, Eqs. (14)–(24), Theorem 1) | Neural-network control parameterization `u(t) = NN(t, p)`, optimal control objective (Eq. (14)), control Hamiltonian and bridge to `Dynamics.pontryaginHamiltonian`, adjoint sensitivity gradient identity via Leibniz differentiation and integration by parts, integral stationarity, repaired Pontryagin Minimum Principle, global Bolza sufficiency, and counterexamples |
| [`CancerImmunotherapy.lean`](Papers/arxiv_2504_16035/CancerImmunotherapy.lean) | Section 4 (Eqs. (25)–(38)) & Tables 1–2 | 5-compartment tumor–immune ODE model, Tables 1–2 baseline parameters and initial values, control boxes, quadratic toxicity and Bolza costs, GELU derivative and `[2, 10, 10, 2]` sliding neural control box feasibility, 3-control chemo-immunotherapy ICD model, and T-cell balance / tumor-free equilibrium theorems |

## Building

```bash
lake build
```
