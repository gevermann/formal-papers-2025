# Fractal Attractors in Random Nonlinear Iterated Function Systems (`arXiv:2505.18849v1`)

Lean 4 formalization of Mohamed Aly Bouke, *Fractal Attractors in Random Nonlinear Iterated Function Systems: Existence, Stability, and Dimensional Properties* (`arXiv:2505.18849v1`, `math.DS`).

## Scope

- **Formalized results**:
  - Core RNIFS definitions, random orbits, path law, contractivity conditions, Hutchinson–Markov operator, invariant probability measures, support attractors, $1$-Wasserstein operator lift, and entropy–Lyapunov dimension ratio (Section 2).
  - $W_1$-contraction of the Hutchinson operator, existence and uniqueness of the invariant probability measure via Banach's fixed point theorem, geometric convergence of Hutchinson iterates, self-similarity of the attractor $\bigcup_i f_i(A) = A$, and coincidence with the deterministic Hutchinson attractor (Section 3.1, Theorem 1).
  - Exact trajectory-law identity $\mathrm{Law}(x_n) = W^n(\delta_{x_0})$, weak convergence $\mathrm{Law}(x_n) \xrightarrow{w} \mu^*$ for every initial point $x_0$, fractional exponent existence for negative log-Lipschitz averages, and repaired stability under uniform derivative-norm contractivity (Section 3.2, Theorem 2).
  - Classical Sierpiński triangle IFS on $\mathbb{R}^2$ (contracting similitudes, Open Set Condition, similarity dimension $\log 3 / \log 2$, Hausdorff dimension lower bound $1 \le \dim_H(A)$), the nonlinear perturbation $f_4(x, y) = (\sin(\pi x)y, \cos(\pi y)x)$ and its average-contractive extension, and the Section 4.2 nonlinear map $f_8(x, y) = (\sin(xy) - \cos(y), \sin(y^2 + x))$ (Sections 4.2 and 6).
  - Compiling counterexamples on genuine carriers and sharp mathematical repairs for two statements in the preprint (Section 2.5 dimension bound and Section 3.2 pointwise log-derivative stability condition); see `## Formalization Notes`.
- **Out of scope**: Numerical sampling experiments, empirical runtime benchmarks, and plotting tables in Sections 4–6 are not formalized.

## Section-to-Module Mapping

| Preprint Reference | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2 (`\label{sec:theory}`, `\label{eq:rnifs_sequence}`–`\label{eq:hausdorff_bound}`) | [`Defs.lean`](Papers/arxiv_2505_18849/Defs.lean) | `RNIFS`, `RNIFS.orbit`, `RNIFS.pathMeasure`, `IsContractiveRNIFSWith`, `IsContractiveOnAverageRNIFSWith`, `IsSmoothRNIFS`, `IsLogDerivativeContractiveAt`, `RNIFS.hutchinsonOp`, `RNIFS.IsInvariantMeasure`, `RNIFS.attractor`, `RNIFS.wassersteinOp`, `similarityDimRatio` |
| Section 3.1 | [`InvariantMeasure.lean`](Papers/arxiv_2505_18849/InvariantMeasure.lean) | `RNIFS.contractingWith_wassersteinOp_of_contractiveOnAverage`, `RNIFS.contractingWith_wassersteinOp`, `RNIFS.existsUnique_invariantMeasure_of_contractiveOnAverage`, `RNIFS.existsUnique_invariantMeasure_of_contractive`, `RNIFS.tendsto_iterate_hutchinsonOp`, `RNIFS.iUnion_image_attractor_eq`, `RNIFS.attractor_eq_hutchinsonAttractor` |
| Section 3.2 | [`Stability.lean`](Papers/arxiv_2505_18849/Stability.lean) | `RNIFS.orbitLaw`, `RNIFS.orbitLaw_eq_iterate_hutchinsonOp`, `RNIFS.tendsto_orbitLaw_of_contractiveOnAverage`, `RNIFS.tendsto_orbitLaw_of_contractive`, `exists_alpha_sum_rpow_lt_one_of_log_sum_lt_zero`, `tendsto_orbitLaw_of_deriv_contractive` |
| Sections 4.2 & 6 | [`CaseStudy.lean`](Papers/arxiv_2505_18849/CaseStudy.lean) | `sierpinskiMaps`, `sierpinskiRNIFS`, `isContractingSimilarity_sierpinskiMaps`, `satisfiesOSC_sierpinskiMaps`, `similarityDimRatio_sierpinski`, `one_le_dimH_sierpinskiAttractor`, `sierpinskiNonlinearMap4`, `not_affine_sierpinskiNonlinearMap4`, `sierpinskiExtendedRNIFS`, `existsUnique_invariantMeasure_sierpinskiExtended`, `experimentMap8`, `contDiff_experimentMap8` |
| Section 2.5 & Section 3.2 | [`Errata.lean`](Papers/arxiv_2505_18849/Errata.lean) | `erratum_hausdorff_bound_counterexample`, `repaired_lyapunov_dim_le_similarity_dim`, `repaired_lyapunov_dim_eq_of_self_similar`, `erratumTwoMaps`, `erratum_stability_counterexample` |
| Barrel export | [`../arxiv-2505.18849.lean`](Papers/arxiv_2505_18849/) | Re-exports all five modules under `namespace Papers.arxiv_2505_18849` |

## Formalization Notes

The notes below record two mathematical discrepancies identified during the formalization of Mohamed Aly Bouke, *Fractal Attractors in Random Nonlinear Iterated Function Systems: Existence, Stability, and Dimensional Properties* (`arXiv:2505.18849v1`), together with compiling counterexamples on genuine carriers and sharp amended theorems in [`Errata.lean`](Papers/arxiv_2505_18849/Errata.lean) and [`Stability.lean`](Papers/arxiv_2505_18849/Stability.lean).

---

### 1. Inverted Ratio and Reversed Inequality in the Hausdorff Dimension Bound (Section 2.5)

- **Source location**: `arXiv:2505.18849v1`, Section 2.5 (*Dimensional Properties of the Attractor*), Equation `\label{eq:hausdorff_bound}`.
- **Statement in source**: The preprint writes
  $$\dim_H(A) \le \frac{\sum_{i=1}^N p_i \log s_i}{\sum_{i=1}^N p_i \log p_i}.$$
- **Discrepancy & counterexample (`erratum_hausdorff_bound_counterexample`)**:
  The numerator and denominator in the right-hand ratio are inverted, and the inequality direction for the Lyapunov/information dimension relative to the similarity dimension is reversed. On the classical Sierpiński triangle IFS (`sierpinskiMaps`, `sierpinskiWeights` on $\overline{B}(0, 2) \subset \mathbb{R}^2$ in [`CaseStudy.lean`](Papers/arxiv_2505_18849/CaseStudy.lean)), where $N = 3$, contraction ratios $s_i = 1/2$, and uniform weights $p_i = 1/3$, every standing assumption of the paper holds (including the Open Set Condition `satisfiesOSC_sierpinskiMaps`), and the attractor $A$ contains the unit segment $[0, 1] \times \{0\}$, so $\dim_H(A) \ge 1$ (`one_le_dimH_sierpinskiAttractor`, with exact value $\log 3 / \log 2 \approx 1.585$). However, the expression in `\label{eq:hausdorff_bound}` evaluates to
  $$\frac{\sum_{i=1}^3 \frac{1}{3} \log(1/2)}{\sum_{i=1}^3 \frac{1}{3} \log(1/3)} = \frac{\log 2}{\log 3} \approx 0.631 < 1 \le \dim_H(A).$$
- **Adjusted formulation (`repaired_lyapunov_dim_le_similarity_dim`, `repaired_lyapunov_dim_eq_of_self_similar`)**:
  For any probability vector $(p_i)_{i \in \iota}$ ($p_i > 0$, $\sum_{i \in \iota} p_i = 1$), contraction ratios $s_i \in (0, 1)$, and Moran similarity exponent $d \ge 0$ satisfying $\sum_{i \in \iota} s_i^d = 1$, Gibbs' inequality ($\log t \le t - 1$ applied to $t_i = s_i^d / p_i$) yields the upper bound
  $$\frac{\sum_{i \in \iota} p_i \log p_i}{\sum_{i \in \iota} p_i \log s_i} \le d,$$
  with equality if and only if $p_i = s_i^d$ for every $i \in \iota$ (under the Open Set Condition for similitudes, $d = \dim_H(A)$).

---

### 2. Pointwise Negative Expected Log-Derivative Norm Does Not Imply Unique Invariant Measure or Initial-State-Independent Convergence (Section 3.2)

- **Source location**: `arXiv:2505.18849v1`, Section 3.2 (*Stability and Convergence*), Theorem 2.
- **Statement in source**: Theorem 2 states that if $(X, d)$ is compact, each $f_i$ is $C^1$, and $\mathbb{E}[\log \|Df_\omega(x)\|] < 0$ for all $x \in X$ (even uniformly $\sup_{x \in X} \mathbb{E}[\log \|Df_\omega(x)\|] < 0$), then $\mathrm{Law}(x_n) \xrightarrow{w} \mu^*$ as $n \to \infty$ for every initial state $x_0 \in X$.
- **Discrepancy & counterexample (`erratum_stability_counterexample`)**:
  Negative expected log-derivative norm pointwise in $x$ controls only local infinitesimal expansion along single-point tangent spaces and does not prevent multiple invariant measures when two maps expand on complementary regions while sharing fixed points. Specifically, on the compact interval $X = [-1, 1] \subset \mathbb{R}$ with $N = 2$ and uniform weights $p_1 = p_2 = 1/2$, define the $C^\infty$ diffeomorphisms
  $$\phi(x) = \frac{2e^{3x} - (e^3 + e^{-3})}{e^3 - e^{-3}}, \qquad f_1(x) = \phi(x), \qquad f_2(x) = -\phi(-x).$$
  Both $f_1$ and $f_2$ map $[-1, 1]$ into $[-1, 1]$ and fix both endpoints $-1$ and $1$. Since $f_1'(x) = \frac{6e^{3x}}{e^3 - e^{-3}}$ and $f_2'(x) = \frac{6e^{-3x}}{e^3 - e^{-3}}$, at **every** $x \in [-1, 1]$ we have
  $$\sum_{i=1}^2 \frac{1}{2} \log \|Df_i(x)\| = \frac{1}{2} \log \frac{36}{(e^3 - e^{-3})^2} \le \frac{1}{2} \log \frac{36}{49} < 0.$$
  Nevertheless, the two distinct Dirac measures $\delta_{-1} \neq \delta_1$ are both invariant probability measures, and for all $n \in \mathbb{N}$ the trajectory laws starting at $-1$ and $1$ satisfy $\mathrm{Law}(x_n^{(-1)}) = \delta_{-1}$ and $\mathrm{Law}(x_n^{(1)}) = \delta_1$, so $\mathrm{Law}(x_n)$ does not converge to a unique stationary measure independent of $x_0$.
- **Adjusted formulation (`tendsto_orbitLaw_of_deriv_contractive` in [`Stability.lean`](Papers/arxiv_2505_18849/Stability.lean))**:
  If $s \subseteq E$ is a nonempty compact convex subset of a real normed space, each $f_i$ maps $s$ into $s$ and satisfies a uniform derivative-norm bound $\sup_{x \in s} \|Df_i(x)\| \le L_i$ with $\sum_{i \in \iota} p_i L_i < 1$, then the induced RNIFS is contractive on average with Lipschitz constants $L_i$, admits a unique invariant probability measure $\mu^* \in \mathcal{P}(s)$, and satisfies $\mathrm{Law}(x_n) \xrightarrow{w} \mu^*$ as $n \to \infty$ for every initial state $x_0 \in s$.

## Source & Attribution

- **Title**: *Fractal Attractors in Random Nonlinear Iterated Function Systems: Existence, Stability, and Dimensional Properties*
- **Author / Creator**: Mohamed Aly Bouke
- **Source & Version**: <https://arxiv.org/abs/2505.18849> (`arXiv:2505.18849v1`)
- **Copyright**: Copyright © 2025 Mohamed Aly Bouke (retained under Creative Commons Attribution 4.0 International)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modification / Adaptation Notice**: The Lean 4 source files in `Papers/arxiv_2505_18849/` and `Papers/arxiv_2505_18849.lean`, together with `README.md`, are an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement Notice**: Neither the original author nor the rights holder endorses this formalization or any modifications made herein.
