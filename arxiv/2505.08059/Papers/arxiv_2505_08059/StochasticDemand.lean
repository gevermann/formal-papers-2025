module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri,
Thomas Kjær Rasmussen, Otto Anker Nielsen, "Improving Travel Time Reliability with Variable
Speed Limits", arXiv:2505.08059 (2025-09-15), https://arxiv.org/abs/2505.08059. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2505_08059.StochasticDemand.Discrete
public import Papers.arxiv_2505_08059.StochasticDemand.Continuous
public import Papers.arxiv_2505_08059.StochasticDemand.Variational

/-!
# Variational Travel-Time Reliability Optimization under Stochastic Demand

Umbrella module re-exporting the variational travel-time reliability optimization theory under
stochastic daily peak demand (Section 3.2 and the critical risk-weight transition in Section 3.5 of
Hammerl, Seshadri, Rasmussen, and Nielsen, `arXiv:2505.08059`), proved in Lean with standard
axioms.

- `Papers.arxiv_2505_08059.StochasticDemand.Discrete`: measure-theoretic objective
  `travelReliabilityCost`, finite-scenario objective `discreteReliabilityCost`, Lagrangian
  `discreteReliabilityLagrangian`, convexity, KKT necessity/sufficiency, global minimizer
  existence, Proposition 3.1 (`discreteOptimal_threshold_structure`), piecewise convexity of the
  threshold cost (`convexOn_discreteThreshold_Icc`), and 3-point uniform counterexample to pure
  breakpoint evaluation (`not_discreteBreakpointMin_eq_globalMin`).
- `Papers.arxiv_2505_08059.StochasticDemand.Continuous`: scalar reduction
  `scalarReliabilityCost`, `densityProbMeasure` bridge, Proposition 3.2 exact derivatives and
  uniform counterexample to the printed uncancelled boundary term, `criticalAlpha`, Corollary 3.3
  unique interior root and scalar optimality below `criticalAlpha`, and uniform counterexample
  above `criticalAlpha`.
- `Papers.arxiv_2505_08059.StochasticDemand.Variational`: density bridge
  `travelReliabilityCost_max_densityProbMeasure`, infinite-dimensional $L^2$ variational
  optimality (`travelReliabilityCost_ge_max_threshold`), $L^2$-optimality below `criticalAlpha`
  (`existsUnique_travelReliabilityCost_max_optimal_of_lt_criticalAlpha`), and lower-bound
  optimality at/above `criticalAlpha` (`travelReliabilityCost_id_optimal_of_criticalAlpha_le`).

## Source correspondence

- `elsarticle-template-harv.tex` (`arXiv:2505.08059`):
  - `\label{eq:optimization_functional}`: `Papers.arxiv_2505_08059.travelReliabilityCost`,
    `Papers.arxiv_2505_08059.travelReliabilityCost_eq_mul_meanStdRisk`,
    `Papers.arxiv_2505_08059.travelReliabilityCost_convex`.
  - `\label{equation:opt_discrete}`,
    `\label{eq:dual_feasibility}`: `Papers.arxiv_2505_08059.discreteMean`,
    `Papers.arxiv_2505_08059.discreteVar`, `Papers.arxiv_2505_08059.discreteStd`,
    `Papers.arxiv_2505_08059.discreteReliabilityCost`,
    `Papers.arxiv_2505_08059.discreteReliabilityLagrangian`,
    `Papers.arxiv_2505_08059.convexOn_discreteReliabilityCost`,
    `Papers.arxiv_2505_08059.hasDerivAt_discreteReliabilityCost_update`,
    `Papers.arxiv_2505_08059.discreteOptimal_kkt_conditions`,
    `Papers.arxiv_2505_08059.discreteOptimal_of_kkt`.
  - Proposition 3.1:
    `Papers.arxiv_2505_08059.exists_discreteReliabilityCost_minimizer`,
    `Papers.arxiv_2505_08059.discreteOptimal_threshold_structure`,
    `Papers.arxiv_2505_08059.convexOn_discreteThreshold_Icc`,
    `Papers.arxiv_2505_08059.not_discreteBreakpointMin_eq_globalMin`.
  - Proposition 3.2:
    `Papers.arxiv_2505_08059.clippedCdf`, `Papers.arxiv_2505_08059.clippedUpperM1`,
    `Papers.arxiv_2505_08059.clippedUpperM2`, `Papers.arxiv_2505_08059.clippedMean`,
    `Papers.arxiv_2505_08059.clippedVar`, `Papers.arxiv_2505_08059.clippedStd`,
    `Papers.arxiv_2505_08059.scalarReliabilityCost`,
    `Papers.arxiv_2505_08059.densityProbMeasure`,
    `Papers.arxiv_2505_08059.isProbabilityMeasure_densityProbMeasure`,
    `Papers.arxiv_2505_08059.integral_max_densityProbMeasure`,
    `Papers.arxiv_2505_08059.variance_max_densityProbMeasure`,
    `Papers.arxiv_2505_08059.clippedMean_eq_add`,
    `Papers.arxiv_2505_08059.clippedVar_eq_sub`,
    `Papers.arxiv_2505_08059.hasDerivAt_clippedMean`,
    `Papers.arxiv_2505_08059.hasDerivAt_clippedVar`,
    `Papers.arxiv_2505_08059.hasDerivAt_scalarReliabilityCost`,
    `Papers.arxiv_2505_08059.not_hasDerivAt_scalarReliabilityCost_unedited_uniform`.
  - Corollary 3.3 & `\label{eq:crit_alpha}`:
    `Papers.arxiv_2505_08059.criticalAlpha`,
    `Papers.arxiv_2505_08059.travelReliabilityCost_ge_max_threshold`,
    `Papers.arxiv_2505_08059.existsUnique_deriv_scalarReliabilityCost_eq_zero_Ioo`,
    `Papers.arxiv_2505_08059.travelReliabilityCost_max_optimal_of_lt_criticalAlpha`,
    `Papers.arxiv_2505_08059.existsUnique_travelReliabilityCost_max_optimal_of_lt_criticalAlpha`,
    `Papers.arxiv_2505_08059.travelReliabilityCost_id_optimal_of_criticalAlpha_le`,
    `Papers.arxiv_2505_08059.not_exists_deriv_scalarReliabilityCost_eq_zero_Ioo_uniform`.

## Formalization Notes

1. **Proposition 3.2 (`\label{prop:scalar}`, lines 355–385 of
   `arXiv:2505.08059`)**: Since $M_2'(r) = -r^2\varphi(r)$ cancels $+r^2\varphi(r)$ from
   $(r^2 P(r))'$, $\mathrm{Var}'(r) = 2(r - \mu(r)) P(r)$ rather than
   $2r P(r) + r^2 \varphi(r) - 2\mu(r) P(r)$. On $\mathrm{Uniform}([0, 1])$ at $\alpha = 1/2$,
   $r = 1/2$, the printed formula fails (`not_hasDerivAt_scalarReliabilityCost_unedited_uniform`).
2. **Corollary 3.3 (`\label{eq:control_function}`, lines 394–401 of `arXiv:2505.08059`)**: Unique
   interior root existence on $(a, b)$ requires $\alpha < \alpha_{\mathrm{crit}}$ from
   `\eqref{eq:crit_alpha}`. On $[0, 1]$ with uniform density and
   $\alpha = 3/4 > \alpha_{\mathrm{crit}}$, $J'(r) > 0$ on $(0, 1)$ while $J'(r) = 0$ on
   $(-\infty, 0)$ (`not_exists_deriv_scalarReliabilityCost_eq_zero_Ioo_uniform`).
3. **Discrete breakpoint evaluation (lines 403–408 of `arXiv:2505.08059`)**: Minimizing the
   scalar threshold cost $J(r)$ over finite support requires checking interior KKT stationary
   thresholds on each smooth piece $(T_{\min}(x_k), T_{\min}(x_{k+1}))$ in addition to the
   breakpoints $T_{\min}(x_i)$; on uniform weights over $\{0, 1, 2\}$ with $\alpha = 1/2$, $r = 1/2$
   achieves strictly lower cost than all three breakpoints
   (`not_discreteBreakpointMin_eq_globalMin`).
-/
