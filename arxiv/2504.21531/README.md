# Formalization of *A Numerical scheme to approximate the solution of the planar Skorokhod embedding problem*

## Formalization Notes

The notes below record minor formula omissions in Mrabet Becher, Maher Boudabra, and Fathi Haggui, *A Numerical scheme to approximate the solution of the planar Skorokhod embedding problem* (`arXiv:2504.21531v1`, `NumericalApproach.tex`), together with the formal counterexamples and amended statements proved under standard Lean axioms in `Papers.arxiv_2504_21531`.

### 1. Missing Exponent `p` in the Vitali Tail Condition of Proposition 7

- **Source location**: Section 1, Proposition 7, Eq. (1.7) (line 393 of `NumericalApproach.tex`).
- **Note**: The displayed tail integral condition is written as $\int_{E_n} |f_n - f|\,d\lambda \to 0$ (with exponent $1$) rather than $\int_{E_n} |f_n - f|^p\,d\lambda \to 0$ (with exponent $p$). For $p > 1$, $\alpha_p$-convergence together with vanishing $L^1$ integrals on sets $E_n$ of shrinking measure does not imply $L^p$ convergence.
- **Counterexample and formalization**: In [WorkedExamples.lean](Papers/arxiv_2504_21531/WorkedExamples.lean), for every $p > 1$, the spike sequence $f_n(x) = (n + 1)^{1/p} \mathbf{1}_{(0, 1/(n+1))}(x)$ (`spikeSeq`) converges in $\alpha_p$ to $0$ (`erratum_prop7_alphaConvergesTo`) and satisfies $\int_{E_n} |f_n|\,dx \to 0$ whenever $\lambda(E_n \cap (0, 1)) \to 0$ (`erratum_prop7_l1_tail_vanishes`), yet $\int_0^1 |f_n(x)|^p\,dx = 1$ for all $n$ (`erratum_prop7_lp_norm_eq_one`). In [AlphaConvergence.lean](Papers/arxiv_2504_21531/AlphaConvergence.lean), `tendsto_lintegral_rpow_iff_alphaConvergesTo` and `tendsto_integral_rpow_iff_alphaConvergesTo` prove the characterization with $|f_n - g|^p$ inside the tail integral.

### 2. Omitted `+ e^{-n}` Shift in Example 12 (Truncated Exponential Quantile)

- **Source location**: Section 1, Example 12 (line 510 of `NumericalApproach.tex`).
- **Note**: For $\xi \sim \mathrm{Exp}(1)$ truncated to $X_n = \xi \mathbf{1}_{\{|\xi| \le n\}}$, the c.d.f. on $[0, n)$ is $F_n(x) = 1 - e^{-x} + e^{-n}$ (matching Proposition 11's formula $F(x) + 1 - F(n)$). Inverting $F_n(x) = u$ for $u \in (e^{-n}, 1)$ yields $q_n(u) = -\ln(1 - u + e^{-n})$, whereas line 510 prints $q_n(u) = -\ln(1 - u)\mathbf{1}_{\{e^{-n} \le u\}}$ without the $+ e^{-n}$ shift inside the logarithm.
- **Counterexample and formalization**: In [Truncation.lean](Papers/arxiv_2504_21531/Truncation.lean), `unbounded_paperTruncExpQuantile` proves that for every $n \ge 1$, the printed formula `paperTruncExpQuantile n` is unbounded above on $(0, 1)$ as $u \to 1^-$, whereas the truncated variable $X_n$ is supported on $[0, n]$. The exact quantile formula $q_n(u) = -\ln(1 - u + e^{-n})\mathbf{1}_{\{e^{-n} < u\}}$ is proved in `quantile_truncExpMeasure`.

### 3. Interior Atoms in the Finite-Atom Grid Discretization of Theorem 13

- **Source location**: Section 2, Theorem 13 and Eq. (2.2) (line 550 of `NumericalApproach.tex`).
- **Note**: The discrete measure $\mu_n$ sums $(F(x_k) - F(x_{k-1}))\delta_{x_k}$ over grid indices $k$ satisfying $x_{k-1}, x_k \notin \mathbf{A}$, plus $\sum_{k=1}^s p_k \delta_{a_k}$. If an atom $a_i \in \mathbf{A}$ lies strictly inside $(x_{k-1}, x_k)$ rather than coinciding with a grid endpoint $x_{k-1}$ or $x_k$, its point mass $p_i$ is included both in $F(x_k) - F(x_{k-1})$ and in $p_i \delta_{a_i}$, so $\mu_n(\mathbb{R})$ need not equal $1$.
- **Counterexample and formalization**: In [AtomicGridDiscretization.lean](Papers/arxiv_2504_21531/AtomicGridDiscretization.lean), `erratum_atomicGrid_irrational_atom` constructs $\mu = \frac{1}{2}\mathrm{Uni}(0, 1) + \frac{1}{2}\delta_{\sqrt{2}/2}$ on $[0, 1]$ with $A = \{\sqrt{2}/2\}$. Since $\sqrt{2}/2$ is irrational, it never equals $k / (n + 1)$, so `paperEndpointAtomicGridMeasure` has total mass $3/2$ and cumulative mass $3/2$ at $x = 1$. Filtering instead by closed-cell disjointness $[x_{k-1}, x_k] \cap A = \emptyset$ (`atomicGridMeasure`) and placing the residual continuous mass of atom-bearing cells at $b$ (`atomicProbGridMeasure`) yields a probability measure converging weakly to $\mu$ (`weaklyConvergesTo_atomicProbGridMeasure`).

### 4. Absolute Value and `π` Scaling in the Periodic Hilbert Transform Formulas

- **Source location**: Section 2, Eq. (2.7) (line 716) and the step-quantile transform (lines 727–728 of `NumericalApproach.tex`).
- **Note**: In Eq. (2.7), the argument of $\ln(\dots)$ is written without absolute values; for $0 \le a < u < b \le \pi$, $\sin((u - b)/2) < 0$ while the remaining three sine factors are positive, so the un-abs'd ratio is strictly negative. In lines 727–728, evaluating the periodic Hilbert transform on $(-\pi, \pi)$ of $u \mapsto q_n(|u|/\pi)$ requires scaling the probability thresholds $F(x_k) \in [0, 1]$ by $\pi$ inside $\sin((u \pm \pi F(x_k))/2)$.
- **Counterexample and formalization**: In [PeriodicHilbert.lean](Papers/arxiv_2504_21531/PeriodicHilbert.lean), `erratum_hilbert_ratio_neg` proves that the un-abs'd ratio is strictly negative whenever $0 \le a < u < b \le \pi$, while `periodicHilbertTransform_periodicIndicatorAbsIoo` and `periodicHilbertTransform_stepQuantile` establish the exact principal-value formulas with absolute values and $\pi$-scaled thresholds.

### 5. Mean Term and Interval Normalization in Lemma 20

- **Source location**: Section 3, Lemma 20 (lines 775–783) and interval normalization formula (line 788 of `NumericalApproach.tex`).
- **Note**: Under Gross's dashed series $G(z) = \sum_{k \ge 1} a_k z^k$ (omitting the $k = 0$ Fourier coefficient $a_0 = \int_0^1 q(u)\,du$), an affine shift $\widetilde{q} = \alpha q + \beta$ scales all $a_k$ ($k \ge 1$) by $\alpha$ without shifting $G(z)$ by $+\beta$, so $G_{\widetilde{q}}(\mathbb{D}) = \alpha G_q(\mathbb{D})$ rather than $\alpha G_q(\mathbb{D}) + \beta$ unless $a_0$ is retained. Additionally, line 788 writes $\widetilde{q} = \frac{1}{b-a}q - a$ instead of $\widetilde{q} = \frac{q - a}{b - a}$ when normalizing values in $(a, b)$ to $(0, 1)$.
- **Counterexample and formalization**: In [GrossDomain.lean](Papers/arxiv_2504_21531/GrossDomain.lean), `erratum_lemma20_dashed_shift_ne` shows that for $q \equiv 0$ and $\beta = 1$, `grossDomain (q + 1) = {0}` whereas `{0} + 1 = {1}`, while `grossMapWithMean_affine` and `grossDomainWithMean_affine` prove $\widetilde{U} = \alpha U + \beta$ when $a_0$ is included; `erratum_lemma20_normalize_out_of_range` and `range_affine_normalize_Ioo` verify the exact $(q - a)/(b - a)$ normalization.

## Source & Attribution

- **Title**: *A Numerical scheme to approximate the solution of the planar Skorokhod embedding problem*
- **Author(s)**: Mrabet Becher, Maher Boudabra, Fathi Haggui
- **Copyright**: Copyright © 2025 Mrabet Becher, Maher Boudabra, Fathi Haggui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.21531 (`arXiv:2504.21531v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of the mathematical definitions, theorems, propositions, lemmas, corollaries, remarks, and worked examples in Sections 1–3 of Becher, Boudabra, and Haggui (`arXiv:2504.21531v1`, `NumericalApproach.tex`). Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `megatheorem` axioms or open-conjecture hypotheses.

- **Formalized results**: Every numbered mathematical item in the preprint (Definition 1 through Lemma 20, including weak convergence of c.d.f.s and almost-everywhere quantile convergence, compactly uniform convergence of Gross's conformal maps `G_q` on the open unit disc `𝔻`, `α_p`-convergence and its equivalence with convergence in measure on finite measure spaces, endpoint tail criteria for `L¹(0, 1)` convergence, symmetric truncation of heavy-tailed distributions, uniform-grid discretizations with `O(1/n)` and `O(1/n + 1/n²)` quantile error rates for both atomless and finite-atom distributions, Riemann-sum density discretizations, the Cauchy principal-value periodic Hilbert transform for step quantiles, and affine scaling of Gross domains).
- **Non-theorem plot boundary & formalization notes**: Figures 1–4 in Section 3 are empirical numerical simulation plots illustrating discrete approximations for concrete distributions (`Uni(-1, 1)`, `Beta(2, 5)`, `Uni((-2, -1) ∪ (1, 2))`, and truncated `N(0, 1)`) rather than mathematical claims. Five minor formula discrepancies in `arXiv:2504.21531v1` are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [Papers/arxiv-2504.21531.lean](Papers/arxiv_2504_21531/) — Umbrella module re-exporting all submodules below.
- [QuantileConvergence.lean](Papers/arxiv_2504_21531/QuantileConvergence.lean) — Definition 1 (`WeaklyConvergesTo`), Helly–Bray equivalence with `ProbabilityMeasure ℝ`, order properties of `Measure.quantile` and `Measure.upperQuantile`, countability of `{u ∈ (0, 1) | q(u) < q⁺(u)}`, Theorem 2 (`tendsto_quantile_ae_of_weaklyConvergesTo`), Skorokhod representation on `(0, 1)`, and Theorem 5 (`tendsto_integral_abs_quantile_sub_of_bdd`).
- [GrossDomain.lean](Papers/arxiv_2504_21531/GrossDomain.lean) — Cosine Fourier coefficients `grossFourierCoeff`, Gross's holomorphic map `grossMap` and domain `grossDomain` on `Metric.ball (0 : ℂ) 1`, Theorem 3 (`tendstoUniformlyOn_grossMap`), Theorem 5 (`tendstoUniformlyOn_grossMap_of_bdd`), and Lemma 20 (`grossMap_affine`, `grossDomain_affine`, `grossMapWithMean_affine`, `grossDomainWithMean_affine`).
- [AlphaConvergence.lean](Papers/arxiv_2504_21531/AlphaConvergence.lean) — Definition 6 (`AlphaConvergesTo`), Proposition 7 (`tendsto_lintegral_rpow_iff_alphaConvergesTo`, `tendsto_integral_rpow_iff_alphaConvergesTo`), Theorem 8 (`tendstoInMeasure_of_alphaConvergesTo`, `alphaConvergesTo_iff_tendstoInMeasure`), Proposition 9 (`tendsto_integral_abs_quantile_sub_of_endpoint`), and Theorem 10 (`tendstoUniformlyOn_grossMap_of_endpoint`).
- [Truncation.lean](Papers/arxiv_2504_21531/Truncation.lean) — Proposition 11 (`truncationMap`, `truncatedMeasure`, exact c.d.f. and 3-piece quantile formulas, weak convergence, and `L¹(0, 1)` convergence under finite `p`-th moment for `p > 1`) and Example 12 (`truncExpMeasure`, `truncExpQuantile`, `quantile_truncExpMeasure`, `tendsto_integral_abs_quantile_sub_truncExpMeasure`).
- [WorkedExamples.lean](Papers/arxiv_2504_21531/WorkedExamples.lean) — Example 4 (`scaledMinUniformRV`, `scaledMinUniformMeasure`, exact c.d.f. and quantile formulas, weak and `L¹(0, 1)` convergence to `expMeasure 1`, and compactly uniform convergence of Gross maps) and the Proposition 7 `L^p` exponent counterexample (`spikeSeq`).
- [PeriodicHilbert.lean](Papers/arxiv_2504_21531/PeriodicHilbert.lean) — Definition 19 (`periodicHilbertTransform`, `HasPeriodicHilbertTransform`), linearity, closed-form principal-value transform of `1_{a < |x| < b}` and step quantiles (`periodicHilbertTransform_periodicIndicatorAbsIoo`, `periodicHilbertTransform_stepQuantile`), and boundary parametrization (`grossBoundaryParam`).
- [GridDiscretization.lean](Papers/arxiv_2504_21531/GridDiscretization.lean) — Uniform grid points `gridPoint`, atomless uniform-grid measures `atomlessGridMeasure`, c.d.f. sandwiching, weak convergence, step-quantile formula, Corollary 16 (`integral_abs_quantile_sub_atomlessGridMeasure_le`), and Riemann-sum density approximations (`riemannGridCumul`, `riemannGridMeasure`, Remark 18).
- [AtomicGridDiscretization.lean](Papers/arxiv_2504_21531/AtomicGridDiscretization.lean) — Finite-atom uniform-grid approximations (`atomicGridMeasure`, `atomicProbGridMeasure`), Theorem 13 (`weaklyConvergesTo_atomicProbGridMeasure`), Proposition 15 (`atomicGridBoundaryError`, `tendsto_atomicGridBoundaryError`, `integral_abs_quantile_sub_atomicProbGridMeasure_le`), and Proposition 17 (`integral_abs_quantile_sub_atomicProbGridMeasure_le_quadratic`).
