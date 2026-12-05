# Fair Supervised Learning Through Constraints on Smooth Nonconvex Unfairness-Measure Surrogates

Lean 4 formalization of Zahra Khatti, Daniel P. Robinson, and Frank E. Curtis, *Fair Supervised Learning Through Constraints on Smooth Nonconvex Unfairness-Measure Surrogates* (`arXiv:2505.15788v3`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified between the compiled LaTeX source of Zahra Khatti, Daniel P. Robinson, and Frank E. Curtis, *Fair Supervised Learning Through Constraints on Smooth Nonconvex Unfairness-Measure Surrogates* (`arXiv:2505.15788v3`, `main.tex` and `supplementary.tex`), and the verified Lean 4 formalization.

### 1. Factor of 2 in Theorem 2.1 (`main.tex` §2.3, `supplementary.tex` Appendix A)

#### Source Statement
In `main.tex` Section 2.3, Theorem 2.1 states that if $\phi : \mathbb{R} \to [0, 1]$ has $\phi - \tfrac{1}{2}$ symmetric about the origin, $\phi(t(x_i, s_i, w)) \in [0, \gamma] \cup [1 - \gamma, 1]$ for all $i \in [N]$ with $\gamma \in (0, \tfrac{1}{2})$, and $|c_{\mathrm{dp}}(w)| \le \epsilon$, then the empirical demographic parity violation satisfies
$$|\bar{c}_{\mathrm{dp}}(w)| \le \epsilon + \gamma.$$

#### Mathematical Explanation
In `supplementary.tex` Appendix A (`arXiv:2505.15788v3`), the proof introduces the rescaled odd function $\varphi := 2(\phi - \tfrac{1}{2}) = 2\phi - 1$ and observes that rescaling by $2$ doubles the distance from $1$: when $\phi(t) \in [1 - \gamma, 1]$, one has
$$\varphi(t) = 2\phi(t) - 1 \in [2(1 - \gamma) - 1,\, 1] = [1 - 2\gamma,\, 1].$$
Consequently, the proof in `supplementary.tex` Appendix A derives the sharp bound $|\bar{c}_{\mathrm{dp}}(w)| \le \epsilon + 2\gamma$ and appends an erratum note stating that the bound in Theorem 2.1 of `main.tex` should be $|\bar{c}_{\mathrm{dp}}(w)| \le 2\gamma + \epsilon$. (Equivalently, the bound $\epsilon + \gamma$ holds if the margin inclusion is $\phi(t_i(w)) \in [0, \gamma/2] \cup [1 - \gamma/2, 1]$, corresponding to $|\varphi(t_i(w))| \ge 1 - \gamma$.)

#### Counterexample and Verified Repair
Both the counterexample to the literal bound $\epsilon + \gamma$ in `main.tex` Theorem 2.1 and the sharp corrected bound $\epsilon + 2\gamma$ are formalized in [`Papers/arxiv_2505_15788/EmpiricalFairness.lean`](Papers/arxiv_2505_15788/EmpiricalFairness.lean):

- **Counterexample (`Papers.arxiv_2505_15788.exists_counterexample_unrepaired_th_surrogate`)**: Take $N = 2$ with $s = (1, 0)$ ($N_1 = N_0 = 1$), $\tau = 0$, $t_1 = 1 > 0$, $t_2 = -1 < 0$, $\gamma = \tfrac{1}{5}$, $\epsilon = \tfrac{3}{5}$, and the odd-shifted surrogate
  $$\phi(t) = \begin{cases} 4/5 & t \ge 1, \\ 1/2 + (3/10)t & -1 < t < 1, \\ 1/5 & t \le -1. \end{cases}$$
  All hypotheses of Theorem 2.1 hold (including $\phi(t) \ge \tfrac{1}{2}$ for $t > 0$), with $|c_{\mathrm{dp}}| = |\tfrac{4}{5} - \tfrac{1}{5}| = \tfrac{3}{5} \le \epsilon$, whereas $|\bar{c}_{\mathrm{dp}}| = |1 - 0| = 1 > \tfrac{4}{5} = \epsilon + \gamma$.
- **Adjusted formulation (`Papers.arxiv_2505_15788.empiricalDP_abs_le_of_surrogate`)**: Proves $|\bar{c}_{\mathrm{dp}}(w)| \le \epsilon + 2\gamma$ under the hypotheses of Theorem 2.1 (together with the standing group non-emptiness conditions $N_0, N_1 > 0$ and the polarity condition $\phi(t) \ge \tfrac{1}{2}$ for $t > 0$ used in `supplementary.tex` Appendix A).

## Source & Attribution

- **Title**: *Fair Supervised Learning Through Constraints on Smooth Nonconvex Unfairness-Measure Surrogates*
- **Author(s)**: Zahra Khatti, Daniel P. Robinson, Frank E. Curtis
- **Copyright**: Copyright © 2025 Zahra Khatti, Daniel P. Robinson, Frank E. Curtis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.15788 (`arXiv:2505.15788v3`); DOI: https://doi.org/10.5281/zenodo.19688444; Refereed Proceedings of the 2026 INFORMS Optimization Society Conference, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical definitions, theorems, and proofs in this formalization are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` probability, measure theory, calculus, and matrix analysis foundations, with zero custom axioms and zero `sorry`s.

- **Covered mathematical content**: All definitions, equations, and theoretical results from `main.tex` (Sections 2–3) and `supplementary.tex` (Appendices A–D), including step-function surrogates and CHKS double-smoothing (`Surrogates.lean`), the demographic parity surrogate bound, covariance proportionality, and disparate impact guarantees (`EmpiricalFairness.lean`), population fairness criteria and conditional stratified mini-batch unbiasedness for values and gradients (`UnbiasedEstimator.lean`), and rote-learning dataset metrics, SQP quadratic subproblem uniqueness, active-set KKT optimality, and merit-function moving averages (`OptimizationMethods.lean`).
- **Note**: In Theorem 2.1 (`main.tex` Section 2.3), the main paper states an upper bound of $\varepsilon + \gamma$ on the empirical demographic parity violation; the sharp bound under the stated hypotheses is $\varepsilon + 2\gamma$ (as noted in the erratum in `supplementary.tex` Appendix A). Both the sharp proof (`empiricalDP_abs_le_of_surrogate`) and a constructive counterexample to $\varepsilon + \gamma$ (`exists_counterexample_unrepaired_th_surrogate`) are formalized; see `## Formalization Notes`.
- **Experimental benchmarks**: Numerical experiments, dataset tables, and training plots on the Dutch, Law, and ACSIncome benchmarks (`main.tex` Section 4 and `supplementary.tex` Appendix E) are empirical evaluations rather than mathematical theorems and are outside the scope of this formalization.

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2505_15788.lean`](Papers/arxiv_2505_15788/) | Umbrella module | Re-exports all four modules below |
| [`Papers/arxiv_2505_15788/Surrogates.lean`](Papers/arxiv_2505_15788/Surrogates.lean) | `main.tex` §§2.3, 3.1 | `distanceToThreshold`, `hardPrediction`, `sigmoidSurrogate`, `piecewiseStepSurrogate`, `chksPlus`, `smoothedStepSurrogate`, `contDiff_smoothedStepSurrogate`, `smoothedStepSurrogate_sub_piecewise_abs_le` |
| [`Papers/arxiv_2505_15788/EmpiricalFairness.lean`](Papers/arxiv_2505_15788/EmpiricalFairness.lean) | `main.tex` §§2.3, 3.2; `supplementary.tex` App. A | `empiricalDP`, `surrogateDP`, `empiricalDP_abs_le_of_surrogate`, `exists_counterexample_unrepaired_th_surrogate`, `covarianceSurrogate_eq_mul_linearSurrogateDP`, `surrogateDI`, `empiricalDI_le_of_surrogateDI_nonpos`, `fairErmObjective`, `IsFairErpFeasible` |
| [`Papers/arxiv_2505_15788/UnbiasedEstimator.lean`](Papers/arxiv_2505_15788/UnbiasedEstimator.lean) | `main.tex` §§2.2, 3.2; `supplementary.tex` App. B | `SatisfiesProbDemographicParity`, `SatisfiesProbDisparateImpact`, `fixedCountEvent`, `popSurrogateDP`, `sampleSurrogateDP`, `sampleSurrogateDPGrad`, `integral_cond_sampleSurrogateDP`, `hasFDerivAt_integral_cond_sampleSurrogateDP`, `fderiv_integral_cond_sampleSurrogateDP`, `integral_cond_sampleSurrogateDPGrad` |
| [`Papers/arxiv_2505_15788/OptimizationMethods.lean`](Papers/arxiv_2505_15788/OptimizationMethods.lean) | `supplementary.tex` Apps. C–D | `roteDemographicParityViolation`, `roteEqualOpportunityViolation`, `roteDisparateImpact`, `le_roteDisparateImpact_iff`, `sqpSubproblemObj`, `sqpSubproblem_unique_minimizer`, `sqpSubproblem_isMinOn_of_kkt`, `sqpMerit`, `movingAvgMerit_mem_Icc` |
