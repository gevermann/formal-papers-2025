# A Standard CLT for Triangles in a Class of Exponential Random Graphs

Lean 4 formalization of Elena Magnanini and Giacomo Passuello, *A standard CLT for triangles in a class of ERGs* (`arXiv:2507.17484v1`, published in *ALEA, Lat. Am. J. Probab. Math. Stat.* 23 (2026), no. 7, DOI: `10.30757/ALEA.v23-07`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Elena Magnanini and Giacomo Passuello, *A standard CLT for triangles in a class of ERGs* (`arXiv:2507.17484v1`, DOI `10.30757/ALEA.v23-07`). Each item includes a compiling Lean 4 counterexample on genuine mathematical carriers under all standing paper assumptions together with the amended statement.

### 1. Extra $1/n^2$ Factor in Corollary 4.4 (Eq. (4.6)) and Remark 4.6

- **Source statement**: Corollary 4.4 (Eq. (4.6)) states
  $$\lim_{n \to +\infty} \frac{6}{n^2}\partial_\alpha \hat{f}_{n;\alpha,h} = u^{*3}_{\alpha,h} \quad \text{and} \quad \lim_{n \to +\infty} \frac{6}{n^2}\partial_{\alpha\alpha} \hat{f}_{n;\alpha,h} = 3 u^{*2}_{\alpha,h}\partial_\alpha u^*_{\alpha,h},$$
  and Remark 4.6 writes $c'_n(0) = \frac{6}{n^2}\partial_\alpha \hat{f}_{n;\alpha,h}$ and $c''_n(0) = \frac{6}{n^2}\partial_{\alpha\alpha}\hat{f}_{n;\alpha,h}$.
- **Note**: Because $\hat{f}_{n;\alpha,h} := \frac{1}{n^2}\ln \hat{Z}_{n;\alpha,h}$ (Subsection 2.1) already divides by $n^2$—as used in the proof of Corollary 4.4—the exact finite-$n$ identities are $c'_n(0) = 6\partial_\alpha \hat{f}_{n;\alpha,h}$ and $c''_n(0) = 6\partial_{\alpha\alpha}\hat{f}_{n;\alpha,h}$. Multiplying by an additional $1/n^2$ causes both sequences to converge to $0$ rather than $u^{*3}_{\alpha,h} > 0$ and $v(\alpha, h) > 0$.
- **Counterexample and formalization**:
  - Disproofs at $\alpha = 0$, $h \in \mathbb{R}$: `not_tendsto_six_div_sq_mul_deriv_modFreeEnergy_zero` and `not_tendsto_six_div_sq_mul_deriv_deriv_modFreeEnergy_zero` in `Papers/arxiv_2507_17484/ErdosRenyiCLT.lean`.
  - Amended theorems: `deriv_scaledCGF_zero`, `deriv_deriv_scaledCGF_zero` (`Defs.lean`), `tendsto_six_mul_deriv_modFreeEnergy`, and `tendsto_six_mul_deriv_deriv_modFreeEnergy` (`MainCLT.lean`).

### 2. Limiting Variance Prefactor in Theorem 3.2

- **Source statement**: Theorem 3.2 states that for $(\beta_1, \beta_2, \beta_3) \in \mathcal{D}^{rs}_{\beta_1,\beta_2,\beta_3} \setminus S$,
  $$\sqrt{6}\,\frac{T_n/n - \hat{\mathbb{E}}_{n;\beta_1,\beta_2,\beta_3}(T_n/n)}{n} \xrightarrow{\mathrm{d}} \mathcal{N}(0, v(\beta_1, \beta_2, \beta_3)), \qquad v(\beta_1, \beta_2, \beta_3) := 18 u^{*2}_{\beta_1,\beta_2,\beta_3} \partial_{\beta_2} u^*_{\beta_1,\beta_2,\beta_3}.$$
- **Note**: Under the reparametrization $\alpha = 6\beta_2$ (Section 2), the chain rule gives $\partial_{\beta_2} u^* = 6 \partial_\alpha u^*$, so the two-parameter variance $3 u^{*2} \partial_\alpha u^*$ equals $\frac{1}{2} u^{*2} \partial_{\beta_2} u^*$ rather than $18 u^{*2} \partial_{\beta_2} u^*$ (a factor of $36$ difference). At $(\beta_1, \beta_2, \beta_3) = (0, 0, 0)$ with $H_3 = K_4$ ($q = 6 \in [3, 14]$), one has $u^* = 1/2$ and $\partial_{\beta_2} u^* = 3/8$, giving true limiting variance $3/64$ instead of $27/16$.
- **Counterexample and formalization**:
  - Disproofs: `not_tendstoInDistribution_normTriangleStat3p_claimed_var` and `not_tendstoInDistribution_normTriangleStat3p_complete_fin_four` (for $H_3 = K_4$ on `Fin 4`) in `Papers/arxiv_2507_17484/ErdosRenyiCLT.lean`.
  - Amended definitions & theorems: `cltVariance3p` (`PhaseDiagram3pAnalytic.lean`), `tendstoInDistribution_normTriangleStat3p`, and `tendstoInDistribution_normTriangleStat3p_of_mem_diff` (`MainCLT.lean`).

### 3. Non-Strict Inequality $2 \le p \le q \le 5p - 1$ in Theorem 2.1

- **Source statement**: Subsection 2.2 assumes $2 \le p \le q \le 5p - 1$ for the edge counts $p, q$ of $H_2, H_3$ in Theorem 2.1.
- **Note**: When $p = q$ (specifically $p = q = 2$), the denominators $p - q$ and $q - p$ in the parametric equations for $\beta_2(u)$ and $\beta_3(u)$ on $C_3$ vanish, and the phase-transition locus degenerates to the line segment $\{(\beta_1, \beta_2, \beta_3) : \beta_2, \beta_3 \ge 0,\; \beta_2 + \beta_3 = 1,\; \beta_1 + \beta_2 + \beta_3 = 0\}$ rather than a continuous surface projecting onto the full quadrant $[0, \infty)^2$. Requiring strict inequality $2 \le p < q \le 5p - 1$ restores non-degeneracy.
- **Counterexample and formalization**:
  - Disproofs: `mem_phaseSurface3p_two_two_segment` and `subsingleton_image_Icc_of_eq` in `Papers/arxiv_2507_17484/PhaseDiagram3pBase.lean`.
  - Amended theorems: `phaseSurface3p_eq_graph`, `continuousOn_phaseSurfaceFun3p` (`PhaseDiagram3pBase.lean`), `tendsto_sum_phaseSurface3p_zero`, and `curveC3_eq_peakOne` (`PhaseDiagram3p.lean`).

### 4. Omitted Factor of $\alpha$ in the Mean-Field Variance Relation of Remark 3.3(a)

- **Source statement**: Remark 3.3(a) states the conjectured identity $v(\alpha, h) = \frac{3 u^{*4}_{\alpha,h}}{4 c_0(\alpha, h)}$, where $c_0(\alpha, h) := \frac{1 - 2\alpha u^{*2}_{\alpha,h}(1 - u^*_{\alpha,h})}{4\alpha u^*_{\alpha,h}(1 - u^*_{\alpha,h})}$.
- **Note**: Substituting the definition of $c_0(\alpha, h)$ into $\frac{3 u^{*4}}{4 c_0(\alpha, h)}$ yields $\frac{3\alpha u^{*5}(1 - u^*)}{1 - 2\alpha u^{*2}(1 - u^*)} = \alpha \, v(\alpha, h)$, so $v(\alpha, h) = \frac{3 u^{*4}_{\alpha,h}}{4\alpha c_0(\alpha, h)}$ for $\alpha \ne 0$ (agreeing with $3 u^{*4}/(4 c_0)$ only at $\alpha = 1$).
- **Counterexample and formalization**:
  - Disproof: `cltVariance_eq_conjectured_iff` and `cltVariance_ne_conjectured_at_two` (at $(\alpha, h) = (2, -1/2) \in \mathcal{U}^{rs}_{\alpha,h} \setminus \{(\alpha_c, h_c)\}$) in `Papers/arxiv_2507_17484/PhaseDiagram.lean`.
  - Amended identity: `cltVariance_eq_div_meanFieldCoeff` in `Papers/arxiv_2507_17484/PhaseDiagram.lean`.

### 5. Complex Root-Freeness Hypothesis in Remark 4.3

- **Source statement**: Remark 4.3 argues that real-analyticity of $f_{\alpha,h}$ on $\mathcal{U}^{rs}_{\alpha,h} \setminus \{(\alpha_c, h_c)\}$ implies that the partition polynomials $\hat{Z}_{\bar{n}}(z)$ satisfy the root-free region hypothesis of Yang–Lee Theorem 4.2 around $z = e^\alpha$.
- **Note**: The contradiction argument in Remark 4.3 rules out accumulation of zeros along $\mathbb{R}_+$, but real-analyticity of the limiting free energy on $\mathbb{R}$ alone does not prevent sequences of non-real complex zeros from approaching $\mathbb{R}_+$. An explicit sequence of positive-coefficient polynomials $P_n(z)$ of degree $\lfloor (n-1)(n-2)/6 \rfloor$ has $(1/n^2)\ln P_n(e^\alpha) \to \frac{1}{6}\ln(1 + e^\alpha)$ (real-analytic on all of $\mathbb{R}$) while complex roots $e^{i\pi/n}$ converge to $1 = e^0$ from $\mathbb{C} \setminus \mathbb{R}$ and second derivatives at $\alpha = 0$ fail to commute.
- **Counterexample and formalization**:
  - Counterexample: `remark43CounterexamplePoly` and `remark43_secondDeriv_commutation_fails` in `Papers/arxiv_2507_17484/PartitionCounterexample.lean`.
  - Amended formulation: explicit `HasComplexRootFreeBall` hypothesis in `Papers/arxiv_2507_17484/MainCLT.lean`.

## Source & Attribution

- **Title**: *A standard CLT for triangles in a class of ERGs*
- **Author(s)**: Elena Magnanini, Giacomo Passuello
- **Copyright**: Copyright © 2025 Elena Magnanini, Giacomo Passuello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.17484 (`arXiv:2507.17484`, version 1); DOI: https://doi.org/10.30757/ALEA.v23-07; Published in *ALEA* 23 (2026), no. 7 (`math.PR`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Conditional Hypotheses

- **Unconditional results (standard Lean axioms, no extra hypotheses)**:
  - Graph homomorphism densities, the general $k$-parameter ERGM on `SimpleGraph (Fin n)`, binary edge configurations $\mathcal{A}_n = \{0,1\}^{\mathcal{E}_n}$, the two-parameter edge-triangle and floor-modified Hamiltonians, the three-parameter floor-modified Hamiltonian, scaled cumulant generating function $c_n(t)$ and its first two parameter derivatives, and the exponential-tilt Cauchy–Schwarz comparison bound (`Defs.lean`).
  - Combinatorial graph-count decomposition $G^{(n)}_{m,\ell}$, partition-function polynomial representations $\hat{Z}_{\bar{n}}(z)$ and three-parameter counterparts, complex root-product factorizations (`PartitionPoly.lean`), and an explicit positive-coefficient counterexample demonstrating that real-analyticity of the limiting free energy on $\mathbb{R}$ alone does not imply complex root-freeness near $e^\alpha$ (`PartitionCounterexample.lean`).
  - Complex-analytic Yang–Lee theorems on star-convex and arbitrary preconnected root-free domains, locally uniform convergence of all derivatives on real intervals (both from two-sided pointwise convergence and from one-sided right-neighborhood convergence at boundary couplings via Vitali's theorem and real-analytic continuation), and moving-point second-derivative convergence (`YangLee.lean`).
  - Chatterjee–Diaconis variational free-energy limits and scalar fixed-point reductions for the edge-triangle ($\alpha > -2$, $h \in \mathbb{R}$) and three-parameter ($\beta_2, \beta_3 \ge 0$, $\beta_1 \in \mathbb{R}$) ERGMs and their floor-modified versions (`FreeEnergy.lean`).
  - Radin–Yin two-parameter replica-symmetric phase diagram (`PhasePotential.lean`, `PhaseDiagram.lean`) and Yin's three-parameter phase diagram (`PhaseDiagram3pBase.lean`, `PhaseDiagram3p.lean`, `PhaseDiagram3pAnalytic.lean`), including openness of the regular locus, joint real-analyticity of the maximizer and free energy, graph representation and continuity of the phase-transition surface $S$, asymptotic approach to $\beta_1 + \beta_2 + \beta_3 = 0$, complete boundary curve characterizations $C_1, C_2, C_3$, and the $p = q = 2$ degeneration counterexample.
  - Unconditional Hoeffding-decomposition Central Limit Theorem for normalized triangle counts at $\alpha = 0$ ($G(n, p)$ with $p = e^h / (1 + e^h)$) and at $(\beta_1, 0, 0)$ (`ErdosRenyiCLT.lean`), together with disproofs of the extra $1/n^2$ normalization factor in Corollary 4.4 and the $18 u^{*2} \partial_{\beta_2} u^*$ variance prefactor in Theorem 3.2.
- **Conditional results on `HasComplexRootFreeBall`**:
  - Corollary 4.4 (`tendsto_six_mul_deriv_modFreeEnergy`, `tendsto_six_mul_deriv_deriv_modFreeEnergy`), Proposition 4.5 (`tendstoUniformlyOn_iteratedDeriv_modFreeEnergy`), Remark 4.6 (`tendsto_deriv_scaledCGF_zero`, `tendsto_deriv_deriv_scaledCGF_zero`), Lemma 4.7 (`tendsto_deriv_deriv_scaledCGF_of_tendsto_zero`), Theorem 3.1 (`tendstoInDistribution_normTriangleStat`), and Theorem 3.2 (`tendstoInDistribution_normTriangleStat3p` on `regSet3p 3 q` with $\beta_2 \ge 0$, $\beta_3 \ge 0$, $q \ge 2$, and `tendstoInDistribution_normTriangleStat3p_of_mem_diff` across all of $\mathcal{D}^{rs}_{\beta_1,\beta_2,\beta_3} \setminus S$, including the boundary half-plane $\{\beta_2 = 0, \beta_3 \ge 0\} \setminus C_2$, for $q \in [3, 14]$) take the explicit Yang–Lee root-freeness hypothesis `HasComplexRootFreeBall` (existence of a complex disk around $e^\alpha$, respectively $e^{\beta_2}$, eventually free of roots of the partition polynomial), reflecting Remark 4.3's observation that complex root-freeness is a separate analytic input beyond real-analyticity on $\mathbb{R}$.

See `## Formalization Notes` for the five statement discrepancies identified in `arXiv:2507.17484v1` together with their compiling Lean 4 counterexamples and amended statements.

## Module Overview

- `Papers/arxiv_2507_17484.lean`: Top-level umbrella module exporting the entire formalization.
- `Papers/arxiv_2507_17484/Defs.lean`: Section 2 & Section 4 finite-$n$ ERGM definitions, binary edge configurations, floor-modified Hamiltonians, scaled CGF $c_n(t)$, and tilt bounds.
- `Papers/arxiv_2507_17484/PartitionPoly.lean`: Subsection 4.1 combinatorial graph counts $G^{(n)}_{m,\ell}$, partition polynomials, and complex root factorizations.
- `Papers/arxiv_2507_17484/YangLee.lean`: Complex-analytic Yang–Lee theorems (Theorem 4.2) and real-parameter derivative convergence.
- `Papers/arxiv_2507_17484/PartitionCounterexample.lean`: Counterexample to inferring complex root-freeness from real-analyticity alone (Remark 4.3).
- `Papers/arxiv_2507_17484/FreeEnergy.lean`: Chatterjee–Diaconis variational free-energy limits and fixed-point equations (Subsection 2.1).
- `Papers/arxiv_2507_17484/ErdosRenyiCLT.lean`: Unconditional Erdős–Rényi triangle CLT ($\alpha = 0$) and counterexamples to the normalization/variance prefactor discrepancies.
- `Papers/arxiv_2507_17484/PhasePotential.lean`: Binary negative entropy and one-dimensional variational phase-diagram helpers.
- `Papers/arxiv_2507_17484/PhaseDiagram.lean`: Radin–Yin two-parameter phase diagram, coexistence curve, joint real-analyticity, and CLT variance $v(\alpha, h)$.
- `Papers/arxiv_2507_17484/PhaseDiagram3pBase.lean`: Yin's three-parameter curvature unimodality, graph representation, and continuity of $S$ (Theorem 2.1).
- `Papers/arxiv_2507_17484/PhaseDiagram3p.lean`: Asymptotic approach of $S$ to $\beta_1 + \beta_2 + \beta_3 = 0$ and boundary curve identifications $C_1, C_2, C_3$ (Theorem 2.1).
- `Papers/arxiv_2507_17484/PhaseDiagram3pAnalytic.lean`: Joint real-analyticity of the three-parameter free energy and $\beta_2$-derivative formulas for $v(\beta_1, \beta_2, \beta_3)$.
- `Papers/arxiv_2507_17484/MainCLT.lean`: Corollary 4.4, Proposition 4.5, Remark 4.6, Lemma 4.7, Theorem 3.1, and Theorem 3.2.
