# Formalization of *The Omniscient, yet Lazy, Investor* (`arXiv:2510.24467v1`)

Lean 4 formalization of the deterministic and stochastic optimal trading-frequency models in
Stanisław M. S. Halkiewicz, *The Omniscient, yet Lazy, Investor* (`arXiv:2510.24467v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies and hypothesis clarifications identified in
the compiled LaTeX source `for_arxiv.tex` (`arXiv:2510.24467v1`) during formalization,
together with their Lean counterexamples and amended statements.

---

### 1. Marginal Stopping Rule Without Discrete Convexity (Theorem 5.2, Eq. (9))

- **Source location**: `for_arxiv.tex`, lines 588–613 (Theorem 5.2, Eq. (9)).
- **Note**: Theorem 5.2 assumes only that $L_m$ is nondecreasing and that
  $2\Phi_{m+1} - \Phi_m$ is nonincreasing in $m$, stating in its proof (lines 609–611) that
  these assumptions imply $\{\Delta R_m\}$ is nonincreasing and that
  $m^\star = \min\{m \in \mathcal{M} : \Delta R_m \le 0\}$ maximizes $R_m$. Because
  $\Delta R_m = 2^m(2\Phi_{m+1} - \Phi_m - \bar{s}) - \Delta L_m$ multiplies
  $2\Phi_{m+1} - \Phi_m - \bar{s}$ by $2^m$ and subtracts $\Delta L_m = L_{m+1} - L_m$,
  monotonicity of $L_m$ and $2\Phi_{m+1} - \Phi_m$ alone does not ensure that $\{\Delta R_m\}$ is
  nonincreasing, that $\{R_m\}$ is unimodal, or that the first index with $\Delta R_m \le 0$ is a
  global maximizer.
- **Lean counterexample**: `Papers.arxiv_2510_24467.counterexample_thm_stopping_raw` in
  `Papers/arxiv_2510_24467/DiscreteOptimization.lean` constructs the feasible model
  $T = 10$, $W = 1/4$, $c_0 = 1$, $\bar{s} = 0$, $L_0 = 0$, and $L_m = 1/25$ for $m \ge 1$.
  Here $L_m$ is monotone and $2\Phi_{m+1} - \Phi_m$ is strictly decreasing on $\{0, 1\}$, yet
  $\Delta R_0 < 0 < \Delta R_1$, $R_0 < R_2$, and the stopping index $0$ is strictly suboptimal.
- **Formalized statement**: `Papers.arxiv_2510_24467.stoppingRule_isLeast_maximizer_of_antitone_fwdDiff`
  (combined with `secondFwdDiff_detProfit_eq` in `Papers/arxiv_2510_24467/DiscreteOptimization.lean`)
  proves that whenever $\{\Delta R_m\}$ is nonincreasing on $\{0, \dots, m_{\max}-1\}$—in
  particular whenever $A_m = 2^m \Phi_m$ is discretely concave ($\Delta^2 A_m \le 0$),
  $\bar{s} \ge 0$, and $L_m$ is discretely convex ($\Delta^2 L_m \ge 0$)—the sequence $\{R_m\}$ is
  unimodal on $\{0, \dots, m_{\max}\}$ and the marginal stopping index is its least global
  maximizer.

---

### 2. Sign of $\partial \ln \Delta^\star / \partial H$ and Parameter Regime for $\partial \Delta^\star / \partial D < 0$ (Corollary 6.3 & Appendix A.3)

- **Source location**: `for_arxiv.tex`, lines 856–870 (Corollary 6.3) and lines 1317–1336
  (Appendix A.3).
- **Note**: In Appendix A.3 (lines 1320–1322), differentiating
  $\ln \Delta^\star = \frac{1}{H}[\ln \bar{s} - \ln \kappa - \ln(1 - H)]$ with respect to $H$
  writes $-\frac{1}{H(1 - H)}$ instead of $+\frac{1}{H(1 - H)}$ (dropping the minus sign from
  $\frac{d}{dH}[-\ln(1 - H)] = +\frac{1}{1 - H}$), and subsequently concludes both
  $\partial \Delta^\star / \partial H < 0$ and
  $\partial \Delta^\star / \partial D = -\partial \Delta^\star / \partial H < 0$ for $D = 2 - H$.
  With the exact derivative
  $$\frac{\partial \ln \Delta^\star}{\partial H}
    = -\frac{1}{H^2}\ln\!\left(\frac{\bar{s}}{\kappa(1 - H)}\right) + \frac{1}{H(1 - H)},$$
  the inequality $\partial \Delta^\star / \partial D < 0$ (equivalently
  $\partial \Delta^\star / \partial H > 0$) holds if and only if
  $\bar{s} / \kappa < (1 - H)\exp(H / (1 - H))$ (in particular whenever
  $\bar{s} \le \kappa(1 - H)$, i.e., $\Delta^\star \le 1$). For sufficiently large spread-to-scale
  ratios $\bar{s}/\kappa$, $\partial \Delta^\star / \partial D$ is strictly positive.
- **Lean counterexample**: `Papers.arxiv_2510_24467.counterexample_cor_fbmstatics_large_spread`
  in `Papers/arxiv_2510_24467/StochasticFBM.lean` proves that at $(H, \kappa, \bar{s}) = (1/2, 1, 10)$
  (where $D = 3/2$ and $\bar{s}/\kappa = 10 > e/2$),
  $\partial \Delta^\star / \partial D > 0$.
- **Formalized statement**: `Papers.arxiv_2510_24467.hasDerivAt_optTradingInterval_H`,
  `deriv_optTradingInterval_H_pos_iff`, and `deriv_optTradingInterval_hausdorffDim_neg_of_le`
  establish the exact derivative formula and necessary-and-sufficient regime for
  $\partial \Delta^\star / \partial D < 0$, while `deriv_optTradingInterval_sBar_pos` and
  `deriv_optTradingInterval_kappa_neg` confirm $\partial \Delta^\star / \partial \bar{s} > 0$ and
  $\partial \Delta^\star / \partial \kappa < 0$ unconditionally for all $0 < H < 1$, $\bar{s} > 0$,
  and $\kappa > 0$.

---

### 3. Horizon Scaling Factor $T^{\alpha - 1}$ in the Power-Law Latency First-Order Condition (Section 6.5)

- **Source location**: `for_arxiv.tex`, lines 950–956 (Section 6.5).
- **Note**: Differentiating
  $R(\Delta) = \kappa T \Delta^{H - 1} - \frac{T \bar{s}}{\Delta} - \lambda T^\alpha \Delta^{-\alpha}$
  with respect to $\Delta > 0$ gives
  $R'(\Delta) = \kappa T(H - 1)\Delta^{H - 2} + T\bar{s}\Delta^{-2} + \lambda \alpha T^\alpha \Delta^{-\alpha - 1}$.
  Dividing $R'(\Delta) = 0$ by $T \Delta^{-2} > 0$ yields
  $$\kappa(1 - H)\Delta^H = \bar{s} + \lambda \alpha T^{\alpha - 1}\Delta^{1 - \alpha};$$
  line 955 omits the factor $T^{\alpha - 1}$ (which reduces to $1$ when $T = 1$ or $\alpha = 1$).
- **Formalized statement**: `Papers.arxiv_2510_24467.fbmLatencyProfit_foc_iff` in
  `Papers/arxiv_2510_24467/StochasticFBM.lean` proves the exact first-order equivalence with
  $T^{\alpha - 1}$, `fbmLatencyProfit_opt_alpha_one` proves the $\alpha = 1$ closed form
  $\Delta^\star = ((\bar{s} + \lambda)/(\kappa(1 - H)))^{1/H}$, and
  `existsUnique_globalMax_fbmLatencyProfit` proves existence and uniqueness of the positive
  global maximizer on $(0, \infty)$ for all $0 < H < 1$, $T > 0$, $\bar{s} \ge 0$, $\kappa > 0$,
  $\lambda > 0$, and $\alpha \ge 1$.

---

### 4. Chain-Rule Factor $m$ in $\partial R_m / \partial W$ (Section 5.4)

- **Source location**: `for_arxiv.tex`, line 710 (Section 5.4).
- **Note**: Differentiating $\Phi_m = \sqrt{T^2 / 4^m - W^{2m} c_0^2}$ with respect to $W$
  yields $\frac{-2 m W^{2m-1} c_0^2}{2\Phi_m} = \frac{-m W^{2m-1} c_0^2}{\Phi_m}$, so
  $$\frac{\partial R_m}{\partial W} = 2^m \frac{-m W^{2m-1} c_0^2}{\Phi_m};$$
  line 710 omits the factor $m$ in the numerator (which equals $1$ at $m = 1$ and leaves the
  negative sign $\partial R_m / \partial W < 0$ for all $m \ge 1$ unchanged).
- **Formalized statement**: `Papers.arxiv_2510_24467.hasDerivAt_detProfit_W` and
  `strictAntiOn_detProfit_W` in `Papers/arxiv_2510_24467/DiscreteGrid.lean`.

---

### 5. Uniqueness Tie-Breaking Condition and Strict Discrete Concavity (Proposition 5.3, Corollary 5.4 & Appendix A.1)

- **Source location**: `for_arxiv.tex`, Section 5.3 (Assumption 2, Proposition 5.3, Corollary 5.4)
  and Appendix A.1.
- **Note**: In Appendix A.1 (proof of Proposition 5.3), the stopping index is defined by
  $m^\star := \min\{m : \Delta R_m \le 0\}$, so $\Delta R_m > 0$ for $m < m^\star$ and
  $\Delta R_m < 0$ for $m > m^\star$ whenever $\{\Delta R_m\}$ is strictly decreasing. However,
  if $\Delta R_{m^\star} = 0$ and $m^\star < m_{\max}$, then
  $R_{m^\star + 1} - R_{m^\star} = \Delta R_{m^\star} = 0$, so $R_m$ strictly decreases only from
  $m^\star + 1$ onward and both $m^\star$ and $m^\star + 1$ attain the global maximum on
  $\{0, \dots, m_{\max}\}$. Global uniqueness therefore requires the tie-breaking condition
  $m^\star = m_{\max} \lor \Delta R_{m^\star} < 0$. In addition, Corollary 5.4 states uniqueness
  "provided $A_m$ is discretely concave" (omitting "strictly", whereas Assumption 2(i) requires
  strict discrete concavity $\Delta^2 A_m < 0$; when $\bar{s} = 0$ and $\lambda = 0$, weak
  discrete concavity of $A_m$ does not guarantee strict unimodality), and likewise requires the
  same tie-breaking guard $m^\star = m_{\max} \lor \Delta R_{m^\star} < 0$.
- **Formalized statements**: `Papers.arxiv_2510_24467.existsUnique_maximizer_detProfit_of_isRegularProfitModel`
  (Proposition 5.3) and `Papers.arxiv_2510_24467.existsUnique_maximizer_detProfit_powerLaw`
  (Corollary 5.4) in `Papers/arxiv_2510_24467/DiscreteOptimization.lean` prove global maximality
  of `mStar = stoppingIndex R mMax`, strict increase up to `mStar`, strict decrease from
  `mStar + 1` to `mMax`, and unique maximization (`∃! m ∈ Finset.Iic mMax, ...`) under the
  tie-breaking condition `mStar = mMax ∨ fwdDiff R mStar < 0` (together with strict discrete
  concavity `∀ m, m + 2 ≤ mMax → secondFwdDiff (detScaledPhi T W c0) m < 0` in Corollary 5.4).

## Source & Attribution

- **Title**: *The Omniscient, yet Lazy, Investor*
- **Author(s)**: Stanisław M. S. Halkiewicz
- **Copyright**: Copyright © 2025 Stanisław M. S. Halkiewicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.24467 (`arXiv:2510.24467v1`); arXiv q-fin.TR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All theoretical definitions, propositions, theorems, corollaries, and comparative-statics
derivations in Sections 3–6 and Appendix A of `for_arxiv.tex`
(`arXiv:2510.24467v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(notably `ProbabilityTheory.IsFractionalBrownianMotion` from
`PaperLib.Probability.StochasticProcess.FractionalBrownian` and the half-normal moment
`TauCeti.Probability.integral_abs_gaussianReal` from
`TauCeti.Probability.Distributions.Gaussian.Moments`).

- Empirical data estimation and numerical Julia simulation figures in Section 6.4 and Section 7
  (Apple Inc. daily equity data and Monte Carlo plots) are empirical illustrations outside the
  deductive formalization, while canonical fractional Brownian motion realizations and
  representative parameter regimes are formally instantiated via
  `exists_nondegenerate_geometricScaling_witness`, `exists_nondegenerate_isRegularProfitModel`,
  and `exists_canonical_fbm_optimal_trading_model`.
- Five formalization notes concerning the compiled preprint—the discrete convexity condition
  in Theorem 5.2, the sign and parameter regime for $\partial \Delta^\star / \partial D < 0$
  in Corollary 6.3 / Appendix A.3, the $T^{\alpha - 1}$ horizon factor in the power-law
  latency first-order condition in Section 6.5, the chain-rule factor $m$ in
  $\partial R_m / \partial W$ in Section 5.4, and the tie-breaking guard
  $m^\star = m_{\max} \lor \Delta R_{m^\star} < 0$ (and strict discrete concavity of $A_m$)
  for uniqueness in Proposition 5.3 and Corollary 5.4—are documented in `## Formalization Notes`.

## Module Map

| Source Section (`for_arxiv.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3 (Model Framework) & Section 4 (Deterministic Fractal Derivation) | `Papers/arxiv_2510_24467/DiscreteGrid.lean` | `gridStep`, `gridTime`, `realizedProfit_eq_compact`, `IsGeometricScaling`, `isFeasibleLevel_iff_pow_lt`, `feasibleFinset_eq_Iic_maxFeasibleLevel`, `detProfit_eq_closed_of_isGeometricScaling`, `hasDerivAt_detProfit_sBar`, `hasDerivAt_detProfit_c0`, `hasDerivAt_detProfit_W` |
| Section 5 (Optimization of Trading Frequency) & Appendix A.1 | `Papers/arxiv_2510_24467/DiscreteOptimization.lean` | `exists_max_detProfit_on_feasible`, `fwdDiff_detProfit_eq`, `stoppingIndex`, `stoppingRule_isLeast_maximizer_of_antitone_fwdDiff`, `stoppingIndex_anti_sBar`, `stoppingIndex_anti_c0`, `stoppingIndex_anti_W`, `stoppingIndex_anti_of_fwdDiff_le`, `counterexample_thm_stopping_raw`, `IsRegularProfitModel`, `existsUnique_maximizer_detProfit_of_isRegularProfitModel`, `powerLawLazinessCost`, `existsUnique_maximizer_detProfit_powerLaw` |
| Section 6 (Stochastic Extension via Fractional Brownian Motion) & Appendices A.2–A.3 | `Papers/arxiv_2510_24467/StochasticFBM.lean` | `expected_abs_fbm_increment_eq`, `fbmExpectedProfit_eq_dyadic`, `integral_realizedProfit_logPrice_eq_fbmExpectedProfit`, `optTradingInterval`, `secondDeriv_fbmExpectedProfit_optTradingInterval_neg`, `existsUnique_globalMax_fbmExpectedProfit`, `deriv_optTradingInterval_sBar_pos`, `deriv_optTradingInterval_kappa_neg`, `hasDerivAt_optTradingInterval_H`, `deriv_optTradingInterval_H_pos_iff`, `counterexample_cor_fbmstatics_large_spread`, `fbmLatencyProfit_foc_iff`, `existsUnique_globalMax_fbmLatencyProfit` |
| Root Re-Export | `Papers/arxiv_2510_24467.lean` | Re-exports all three submodules |
