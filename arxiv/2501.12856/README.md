# Systems of ODEs Parameters Estimation by Using Stochastic Newton-Raphson and Gradient Descent Methods (`arXiv:2501.12856`)

## Formalization Notes

The following mathematical statement discrepancies were identified in `MyArXivFirstArticle.tex` (`arXiv:2501.12856v1`) during formalization. The discrepancies in Theorems 1 and 2 each have a compiling counterexample and an adjusted formulation in the Lean modules, and Note 3 documents a display-equation transpose omission.

### 1. Theorem 1 (Section 2.1, Eq. (19), `.tex` lines 231–273): Un-normalized quadratic remainder bound

- **Source statement**: Theorem 1 asserts that for the Newton-Raphson sequence $a_{i+1} = a_i - (\nabla_a g(t, x, a_i))^{-1} g(t, x, a_i)$ converging to a root $a^*$, for sufficiently large $i$,
  $$|a_{i+1} - a^*| \le \Omega |a_i - a^*| \quad \text{if } \Omega > |\nabla_a g(t, x, a^*)|^{-1} \left|\sum_{j=1}^n \mu_i^\top H_j(t, x, a^*) \mu_i I_j\right|,$$
  where $\mu_i = a_i - a^*$.
- **Note**: Because $\mu_i^\top H_j(t, x, a^*) \mu_i$ is already quadratic in $\|a_i - a^*\|$, multiplying $\Omega$ by $|a_i - a^*|$ makes the right-hand side cubic ($O(\|a_i - a^*\|^3)$) rather than quadratic ($O(\|a_i - a^*\|^2)$); in the proof, Eq. (25) (`.tex` line 267) introduces an extra factor $|a_i - a^*|^2$, and Eq. (26) (`.tex` line 271) cancels only one factor of $|a_i - a^*|$ while also omitting the Taylor $\frac{1}{2}$ factor (and evaluating $(\nabla_a g)^{-1}$ and $H_j$ at $a^*$ rather than over a neighborhood of $a^*$).
- **Counterexample and formalization**: `Papers.arxiv_2501_12856.errata_theorem1_unnormalized_bound_counterexample` (`Papers/arxiv_2501_12856/NewtonConvergence.lean`) exhibits $m = 1$, $g(a) = a^2 - 1$, $a^* = 1$, $a_0 = 3/4$, and $\Omega = 5/64$, which satisfies $\Omega > |g'(1)^{-1} g''(1) \mu_0^2| = 1/16$ (since $g'(1)^{-1} = 1/2$, $g''(1) = 2$, and $\mu_0 = -1/4$) while $|a_1 - 1| = 1/24 > 5/256 = \Omega |a_0 - 1|$. The sharp quadratic bound $\|a_{i+1} - a^*\| \le \frac{1}{2} B_{\mathrm{inv}} M_H \|a_i - a^*\|^2$ (and contraction $\|a_{i+1} - a^*\| \le \Omega \|a_i - a^*\|$ for any fixed $\Omega > 0$ and sufficiently large $i$) is proved in `Papers.arxiv_2501_12856.norm_squareNewtonStep_sub_root_le` and `Papers.arxiv_2501_12856.theorem1_newton_quadratic_convergence`.

### 2. Theorem 2 (Section 2.2, `.tex` lines 343–381): Full-space convergence under rank-deficient Jacobians ($b < m$)

- **Source statement**: Theorem 2 assumes that $\nabla_a G(t, x, a)$ is a rank-$b$ matrix close to $a^*$ and states that $a_i$ converges to $a^*$ linearly from an initial guess $a_0$ in a neighborhood of $a^*$.
- **Note**: Every adaptive gradient step $a_{i+1} - a_i = -\eta \nabla_a G(t, x, a_i)^\top G(t, x, a_i)$ lies in $\mathrm{im}(\nabla_a G(t, x, a_i)^\top) = (\ker \nabla_a G(t, x, a_i))^\perp$. When $b < m$, components of $a_0 - a^*$ in $\ker(\nabla_a G)$ remain unchanged, so $a_i$ cannot converge to $a^*$ unless $a_0 - a^*$ has zero nullspace component (or $b = m$). As noted on `.tex` line 364 of the proof (*"The convergence is on $I_b V^\top \mu_i$ and $I_b U^\top G(t, x, a_i)$"*), linear convergence holds on the active rank-$b$ subspace and in residual norm $\|G(a_i)\|_2$.
- **Counterexample and formalization**: `Papers.arxiv_2501_12856.errata_theorem2_rank_deficient_counterexample` (`Papers/arxiv_2501_12856/GradientDescentConvergence.lean`) exhibits $m = 2$, $b = 1$, $G(a_1, a_2) = (a_1, 0)$, $a^* = (0, 0)$, and $a_0 = (0, 1)$, where $a_i = a_0$ for all $i$. Active-subspace linear convergence for general $1 \le b \le m$ and full parameter convergence when $b = m$ are proved in `Papers.arxiv_2501_12856.theorem2_gd_linear_convergence` and `Papers.arxiv_2501_12856.theorem2_gd_full_rank_linear_convergence`.

### 3. Display-equation transpose omissions (Section 2.1 Eq. (16) & Section 2.2 Eq. (30))

- **Source notation**: Eqs. (16) and (30) (labels `NR03` and `GD02` in `MyArXivFirstArticle.tex`) write $\nabla_a F(t, x, a_i) E(t, x, a_i)$ and $\nabla_a G(t, x, a_i) G(t, x, a_i)$ without the transpose on the Jacobian matrix, whereas matrix-vector dimension compatibility and the explicit definition $v_i = \nabla_a G(\cdot)^\top G(\cdot)$ in Eq. (31) (label `l_rate`) require $\nabla_a F^\top E$ and $\nabla_a G^\top G$. Our definitions `gaussNewtonStep` and `gdDirection` (`Papers/arxiv_2501_12856/Defs.lean`) use the dimensionally consistent transpose forms.

## Source & Attribution

- **Title**: *Systems of ODEs Parameters Estimation by Using Stochastic Newton-Raphson and Gradient Descent Methods*
- **Author(s)**: S. Syafiie, Aries Subiantoro, Vivi Andasari, Fernando Tadeo
- **Copyright**: Copyright © 2025 S. Syafiie, Aries Subiantoro, Vivi Andasari, Fernando Tadeo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12856 (`arXiv:2501.12856v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2501.12856v1` (`MyArXivFirstArticle.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Non-uniform discrete derivatives & ODE residual formulation (Section 2)**: First-order forward differences and second-order three-point non-uniform forward differences (`NumericalAnalysis.fwdDiff1`, `NumericalAnalysis.fwdDiff2`, `discreteDeriv1`, `discreteDeriv2`), polynomial exactness on affine and quadratic curves, uniform-stencil specialization, Taylor truncation error bounds, stacked ODE residual vectors `stackedResidual`, and Fréchet parameter Jacobian matrices `paramJacobian`.
- **Newton-Raphson, Gauss-Newton & Stochastic Newton-Raphson (Section 2.1)**: Normal-equation least-squares optimality of Gauss-Newton steps (`gaussNewtonStep_isLeastSquaresSol`), **Corollary 1.1** (`corollary_gaussNewtonStep_eq_squareNewtonStep`), uniform $r$-subset probability mass function (`snrUniformPMF`, `card_subsetIndex`), **Theorem 1** on quadratic convergence of Newton-Raphson (`theorem1_newton_quadratic_convergence`), and a counterexample to the un-normalized contraction bound in Eq. (19).
- **Adaptive-Step Gradient Descent & Stochastic Gradient Descent (Section 2.2)**: Non-negativity of the explicit step size $\eta = \langle \delta, G \rangle / \|\delta\|_2^2$ (`gdAdaptiveStepSize_nonneg`), exact linearized quadratic residual reduction (`norm_sub_gdAdaptiveStepSize_smul_gdCurvature_sq`), active rank-$b$ singular-value Rayleigh bounds (`rayleigh_inner_gdCurvature_ge`, `rayleigh_norm_gdCurvature_sq_le`), **Theorem 2** on linear convergence of adaptive-step Gradient Descent (`theorem2_gd_linear_convergence`, `theorem2_gd_full_rank_linear_convergence`), and a counterexample when $\mathrm{rank}(\nabla_a G) = b < m$.
- **ODE Parameter-Estimation Models (Section 3)**: Exact Fréchet parameter Jacobian identities and 1-step affine Gauss-Newton recovery for the Population Dynamics system (`fe01`), Chaotic Lorenz system (`fe02`), and Activator-Inhibitor system (`fe03`), together with non-degenerate parameter-recovery witnesses (`Models.lean`).

Empirical simulation plots, CPU runtimes, and random-noise numerical tables in Section 3 lie outside the formal theorem statements.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2501_12856.lean` | Umbrella module re-exporting the formalization |
| `Papers/arxiv_2501_12856/Defs.lean` | Discrete derivatives, stacked residuals, Fréchet Jacobians, Gauss-Newton / NR / SNR / GD / SGD updates, and NLS objectives |
| `Papers/arxiv_2501_12856/NewtonConvergence.lean` | Gauss-Newton least-squares optimality, Corollary 1.1, uniform SNR combinatorics, Theorem 1 quadratic convergence, and Eq. (19) counterexample |
| `Papers/arxiv_2501_12856/GradientDescentConvergence.lean` | Adaptive step-size descent identities, rank-$b$ spectral Rayleigh bounds, Theorem 2 linear convergence, and $b < m$ counterexample |
| `Papers/arxiv_2501_12856/Models.lean` | Population dynamics, Lorenz, and Activator-Inhibitor ODE systems, exact Fréchet Jacobians, and non-degenerate recovery witnesses |
