# On the System of 2-D Elastic Waves with Critical Space-Dependent Damping (`arXiv:2503.06854v1`)

## Formalization Notes

The notes below record two minor typographical discrepancies encountered while formalizing Ruy Coimbra Charão and Ryo Ikehata, *"On the system of $2$-D elastic waves with critical space dependent damping"* (`arXiv:2503.06854v1`).

### 1. Misprint in Equation `(2.3)`

- **Compiled Location (`arXiv:2503.06854v1`, Section 2, `(2.3)`)**:
  The printed definition of the multiplier dissipation functional $F(t)$ writes the coefficient of $|u_t(t, x)|^2$ as
  $$-\frac{f(t)}{2} + \frac{f(t)V(x)}{2} - g(t)$$
  (printing $-f(t)/2$ and $+f(t)V(x)/2$ instead of $-f_t(t)/2$ and $+f(t)V(x)$), whereas differentiating $e(t)$ in `(2.2)` along $u_{tt} - a^2\Delta u - (b^2-a^2)\nabla\operatorname{div} u + V(x)u_t = 0$ (which the authors carry out correctly immediately afterward in `(2.4)`) yields
  $$\frac{1}{2}\big(2V(x)f(t) - f_t(t) - 2g(t)\big).$$
- **Formal Counterexample & Repair**:
  For $f(t) = 1 + t$, $g(t) = 0$, and $V(x) = 1$ at $t = 0$, $\frac{1}{2}(2V(x)f(0) - f_t(0) - 2g(0)) = \frac{1}{2} \ne 0 = -\frac{f(0)}{2} + \frac{f(0)V(x)}{2} - g(0)$. This inequality is proved in `Papers.arxiv_2503_06854.erratum_eq_2_3_counterexample` ([`DecayRates.lean`](Papers/arxiv_2503_06854/DecayRates.lean)), and `Papers.arxiv_2503_06854.multiplierDissipation` ([`MultiplierEstimates.lean`](Papers/arxiv_2503_06854/MultiplierEstimates.lean)) uses the exact identity `(2.4)`.

### 2. Implicit Lower Bound $L \ge \tfrac{1}{2}$ in Equation `(2.20)` and Lemma 2.7

- **Compiled Location (`arXiv:2503.06854v1`, Section 2, `(2.20)` and Lemma 2.7)**:
  In the proof of Lemma 2.7, the authors evaluate
  $$\int_{2L \le |x| \le 2L + bt} |\nabla h(x)|^2\,dx \le 2\pi C^2 \|u_1 + V(\cdot)u_0\|_{L^1}^2 \big(\log(2L + bt) - \log(2L)\big)$$
  and drop the $-\log(2L)$ term in `(2.20)` to obtain the upper bound $2\pi C^2 \|u_1 + V(\cdot)u_0\|_{L^1}^2 \log(2L + bt)$ for all $t \ge 0$. Dropping $-\log(2L)$ requires $\log(2L) \ge 0$, i.e., $L \ge \frac{1}{2}$ (which is not stated in Section 1, where only $L > 0$ is assumed).
- **Formal Counterexample & Repair**:
  For $L = \frac{1}{4}$, $b = 1$, and $t = 0$, $\log(2L + bt) = \log(\tfrac{1}{2}) < 0 = \log(2L + bt) - \log(2L)$, as proved in `Papers.arxiv_2503_06854.erratum_lemma_2_7_counterexample` ([`DecayRates.lean`](Papers/arxiv_2503_06854/DecayRates.lean)). In [`NewtonianEstimates.lean`](Papers/arxiv_2503_06854/NewtonianEstimates.lean), `Papers.arxiv_2503_06854.lemma_2_7_exact` proves the exact estimate retaining $\log((2L + bt)/(2L))$, `Papers.arxiv_2503_06854.lemma_2_7` proves `(2.20)` and Lemma 2.7 under $L \ge \frac{1}{2}$ (or $L > 0$ with $t \ge (1 - 2L)/b$), and `Papers.arxiv_2503_06854.proposition_2_1`, `theorem_1_2`, and `theorem_1_1` hold for all $L > 0$ without requiring $L \ge \frac{1}{2}$.

## Source & Attribution

- **Title**: *On the system of $2$-D elastic waves with critical space dependent damping*
- **Author(s)**: Ruy Coimbra Charão, Ryo Ikehata
- **Copyright**: Copyright © 2025 Ruy Coimbra Charão, Ryo Ikehata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.06854 (`arXiv:2503.06854v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2503.06854v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes the polynomial-logarithmic energy decay rates for the two-dimensional isotropic linear elastic wave system with critical space-dependent damping

$$u_{tt} - a^2 \Delta u - (b^2 - a^2)\nabla\operatorname{div} u + V(x) u_t = 0, \qquad (t, x) \in (0, \infty) \times \mathbb{R}^2,$$

with wave speeds $0 < a \le b$, radially-decaying critical damping potential $V \in C^\infty(\mathbb{R}^2, [0, \infty))$ satisfying $V(x) \ge V_0 (1 + |x|)^{-1}$ with $V_0 > b$, and smooth compactly supported initial data $(u_0, u_1)$ supported in $\overline{B_L(0)}$.

All declarations in `Papers/arxiv_2503_06854/` live strictly inside `namespace Papers.arxiv_2503_06854` on canonical `Mathlib` and `PaperLib` carriers, and every proof compiles unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- **`Papers.arxiv_2503_06854`** ([`Papers/arxiv_2503_06854.lean`](Papers/arxiv_2503_06854/)): Root umbrella module re-exporting the formalization.
- **`Papers.arxiv_2503_06854.MultiplierEstimates`** ([`MultiplierEstimates.lean`](Papers/arxiv_2503_06854/MultiplierEstimates.lean)): Standing assumptions (`HasCriticalDampingBounds`, `HasInitialSupportRadius`, `(1.4)`–`(1.5)`), finite speed of propagation (`finite_propagation_speed`, `(1.6)`), total energy dissipation identity (`energy_identity`, `(1.3)`), multiplier energy identity (`lemma_2_1`, Lemma 2.1 / `(2.1)`, `(2.4)`), weighted differential inequality (`lemma_2_2`, Lemma 2.2 / `(2.5)`), integrated weighted energy bound (`lemma_2_3`, Lemma 2.3 / `(2.6)`), and explicit weight verification in the supercritical (`lemma_2_4_supercritical`, `(2.8)`) and subcritical (`lemma_2_4_subcritical`, `(2.9)`) regimes (Lemma 2.4).
- **`Papers.arxiv_2503_06854.NewtonianEstimates`** ([`NewtonianEstimates.lean`](Papers/arxiv_2503_06854/NewtonianEstimates.lean)): Two-dimensional vector Newtonian potential $h(x) = -\frac{1}{2\pi} \int_{\mathbb{R}^2} \log|x-y| (u_1(y) + V(y)u_0(y))\,dy$ (`newtonPotentialAux`, `(2.15)`), Poisson equation $-\Delta h = u_1 + V u_0$ (`laplacian_newtonPotentialAux`, `(2.16)`), pointwise gradient decay (`lemma_2_5`, Lemma 2.5), pairing estimate via Green's identity (`lemma_2_6`, Lemma 2.6 / `(2.17)`), expanding-ball gradient integral (`lemma_2_7_exact` and `lemma_2_7`, Lemma 2.7 / `(2.20)`), localized ball estimate for $I_h$ (`lemma_2_8`, Lemma 2.8 / `(2.18)`), integrated time-antiderivative energy bound (`proposition_2_1`, Proposition 2.1), and global $L^2$ growth bound $\int_{\mathbb{R}^2} |u(t, x)|^2\,dx = O(\log t)$ (`theorem_1_2`, Theorem 1.2).
- **`Papers.arxiv_2503_06854.DecayRates`** ([`DecayRates.lean`](Papers/arxiv_2503_06854/DecayRates.lean)): Damping absorption bound (`damping_absorption_bound`, `(2.26)`), localized kinetic-weighted $L^2$ estimate (`lemma_2_9`, Lemma 2.9), master decay inequality (`energy_decay_master_ineq`, `(2.27)`), supercritical decay rate $E_u(t) = O(t^{-2}\log t)$ for $V_0 > 2b$ (`theorem_1_1_supercritical`), subcritical decay rate $E_u(t) = O(t^{-(V_0/b)+\delta}\log t)$ for $b < V_0 \le 2b$ (`theorem_1_1_subcritical`), combined main decay theorem (`theorem_1_1`, Theorem 1.1), and compiling counterexamples (`erratum_eq_2_3_counterexample`, `erratum_lemma_2_7_counterexample`) documented in `## Formalization Notes`.

### Reusable `PaperLib` Foundations

- **`PaperLib.Analysis.ElasticWave.Basic`**: Two-dimensional isotropic elastic wave spatial operator $a^2 \Delta u + (b^2 - a^2)\nabla\operatorname{div} u$, elastic energy density $E_u(t)$, Green's identity, Leibniz rule under compact spatial support, and energy dissipation identity.
- **`PaperLib.Analysis.ElasticWave.NewtonianPotential`**: Planar logarithmic vector Newtonian potential on `EuclideanSpace ℝ (Fin 2)` via `ℂ` logarithmic kernel derivatives, $C^2$ regularity, Poisson equation $-\Delta h = f$, exterior pointwise gradient bound, and annulus/ball $L^2$ gradient estimates.
- **`PaperLib.Analysis.ElasticWave.Propagation`**: Finite speed of propagation on backward light cones $\{(s, x) : |x - x_0| < b(T - s)\}$ via exponential-weight energy flux monotonicity and uniqueness for the smooth Cauchy problem.
- **`PaperLib.Analysis.ElasticWave.TimeAntideriv`**: Time-antiderivative $v(t, x) = \int_0^t u(s, x)\,ds$, $C^\infty$ regularity, fundamental theorem of calculus $v_t = u$, finite propagation speed preservation, and integrated damped wave equation.

## Scope

- Every numbered definition, lemma, proposition, and theorem in Sections 1 and 2 of `arXiv:2503.06854v1` (Equations `(1.1)`–`(1.6)` and `(2.1)`–`(2.27)`, Lemmas 2.1–2.9, Proposition 2.1, Theorems 1.1 and 1.2) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Two minor typographical discrepancies in the preprint (`(2.3)` and `(2.20)`/Lemma 2.7) are documented with formal counterexamples and exact amended statements in `## Formalization Notes`.
