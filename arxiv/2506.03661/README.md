# Explicit Universal and Approximate-Universal Kernels on Compact Metric Spaces

Lean 4 formalization of Eloi Tanguy's preprint *"Explicit Universal and Approximate-Universal Kernels on Compact Metric Spaces"* (`arXiv:2506.03661v3`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the single mathematical statement discrepancy identified in the compiled source of Eloi Tanguy, *"Explicit Universal and Approximate-Universal Kernels on Compact Metric Spaces"* (`arXiv:2506.03661v3`), together with the counterexample and amended statement formalized in Lean 4 under standard Lean axioms.

### 1. Domain of Absolute Convergence in the Definition of Taylor Kernels (`def:taylor_kernel`)

- **Source location**: `sections/intro.tex`, Definition 2 (`def:taylor_kernel`, lines 121–128).
- **Compiled statement**: Let $W \subset \ell^2$ be a non-empty compact set and $D_W^2 := \mathrm{diam}(W)^2 > 0$. Take a sequence $(a_n)_{n \in \mathbb{N}} \in (0, +\infty)^{\mathbb{N}}$ such that $K(t) := \sum_n a_n t^n$ converges absolutely on $[-D_W^2, D_W^2]$. The Taylor kernel associated to $K$ is $k_W(u, v) := K(\langle u, v \rangle_{\ell^2})$ for $(u, v) \in W^2$.
- **Note**: For a general compact subset $W \subset \ell^2$ that does not contain $0$, inner products $\langle u, v \rangle_{\ell^2}$ on $W \times W$ are bounded in magnitude by $R_W^2 := (\sup_{w \in W} \|w\|_{\ell^2})^2$, which can be strictly larger than $D_W^2 = \mathrm{diam}(W)^2$. Consequently, absolute convergence of $\sum_n a_n t^n$ on $[-D_W^2, D_W^2]$ does not guarantee convergence of $\sum_n a_n \langle u, v \rangle_{\ell^2}^n$ at pairs $(u, v) \in W \times W$.
- **Compiling counterexample**: Formalized in `Papers/arxiv_2506_03661/KernelFoundations.lean` as `Papers.arxiv_2506_03661.not_summable_taylorKernel_of_diam_only`:
  - Take the compact two-point subset $W = \{2 e_0, 3 e_0\} \subset \ell^2$ (`taylorDiamCounterexampleSet`) and $a_n = 2^{-n} > 0$ (`taylorDiamCounterexampleCoeff`).
  - Then $W$ is non-empty and compact with $\mathrm{diam}(W) = 1 > 0$, and $\sum_{n=0}^\infty 2^{-n} t^n$ converges absolutely on $[-D_W^2, D_W^2] = [-1, 1]$.
  - However, for every $(u, v) \in W \times W$, $\langle u, v \rangle_{\ell^2} \ge 4 > 2$, so $a_n \langle u, v \rangle_{\ell^2}^n \ge 2^n \ge 1$ for all $n \in \mathbb{N}$, and $\sum_{n=0}^\infty a_n \langle u, v \rangle_{\ell^2}^n$ diverges everywhere on $W \times W$.
- **Formalization**: Replace the diameter bound $D_W = \mathrm{diam}(W)$ in Definition 2 by the set radius $R_W = \mathrm{setRadius}\,W = \sup_{w \in W} \|w\|_{\ell^2}$. By Cauchy–Schwarz (`abs_inner_le_setRadius_sq`), $|\langle u, v \rangle_{\ell^2}| \le R_W^2$ for all $u, v \in W$, so convergence of $\sum_n a_n R_W^{2n}$ guarantees absolute convergence, joint continuity, positive semidefiniteness, and universality of `taylorKernel W a` (`isUniversalContinuousKernel_taylorKernel`, `isUniversalContinuousKernel_taylorKernel_l2`). Furthermore, for the paper's embeddings $\varphi(\mathcal{X})$, $W = \varphi(\mathcal{X}) \cup (B \circ \hat\varphi)(\mathcal{X})$, and $W_t = \varphi(\mathcal{X}) \cup (B_t \circ \varphi_t)(\mathcal{X})$, the formalization proves $R_W \le \mathrm{diam}(\mathcal{X})$ (`setRadius_range_ell2Embed_le_diam`, `setRadius_discretizedJointSet_le`, `setRadius_truncatedJointSet_le`), so all downstream theorems in Sections 2 and 3 hold under convergence on $[-\mathrm{diam}(\mathcal{X})^2, \mathrm{diam}(\mathcal{X})^2]$ (and on $[-4\,\mathrm{diam}(\mathcal{X})^2, 4\,\mathrm{diam}(\mathcal{X})^2]$ for Lemma 13).

## Source & Attribution

- **Title**: *Explicit Universal and Approximate-Universal Kernels on Compact Metric Spaces*
- **Author(s)**: Eloi Tanguy
- **Copyright**: Copyright © 2025 Eloi Tanguy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03661v3 (`arXiv:2506.03661v3`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, theorems, and corollaries in `arXiv:2506.03661v3` (`sections/intro.tex`, `sections/univ_kernel.tex`, and `sections/approx_univ_kernels.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

1. **RKHS Foundations, Feature Pairs, and Taylor / Radial Universality (`KernelFoundations.lean`)**:
   - Positive-definite symmetric kernels, the reproducing property on `Matrix.PosSemidef.KolmogorovSpace`, continuous embedding into $C(\mathcal{X}, \mathbb{R})$, and Hilbert-space feature-pair surjectivity and minimum-norm representation (`featureToMap`, `norm_eq_sInf_featureToMap`).
   - Universal continuous kernels (`IsUniversalContinuousKernel`), compact-subset restriction (`IsUniversalContinuousKernel.restrict`), and Lemma 4 (`posSemidef_comp_kernel`, `range_coe_pullback_kernel`, `isUniversalContinuousKernel_comp_homeomorph`).
   - Taylor kernels (`taylorKernel`, Definition 2) and universality on compact subsets of real inner-product spaces and $\ell^2$ (`isUniversalContinuousKernel_taylorKernel`, `isUniversalContinuousKernel_taylorKernel_l2`), formulated with the set radius $R_W = \sup_{w \in W} \|w\|$ together with a counterexample showing that convergence on $[-\mathrm{diam}(W)^2, \mathrm{diam}(W)^2]$ alone is insufficient when $0 \notin W$ (see `## Formalization Notes`).
   - Radial kernels (`radialKernel`, Definition 3), universality on compact subsets of real inner-product spaces and $\ell^2$ (`isUniversalContinuousKernel_radialKernel`, `isUniversalContinuousKernel_radialKernel_l2`), and the Gaussian / RBF specialization (`gaussianKernel`, `isUniversalContinuousKernel_gaussianKernel`).
2. **Metric Embeddings into $\ell^2$ and Finite-Dimensional Approximations (`MetricEmbeddings.lean`)**:
   - Countable metric bases (`IsMetricBasis`, `exists_isMetricBasis`) and Proposition 5 (`ell2Embed`, `lipschitzWith_one_ell2Embed`, `injective_ell2Embed`, `ell2EmbedHomeomorph`, `norm_ell2Embed_le_diam`).
   - Finite $\eta$-cover embeddings $\hat\varphi : \mathcal{X} \to \mathbb{R}^J$ (`hatPhi`, `lipschitzWith_one_hatPhi`), Lemma 8 on greedy partitioning of $\sum_{n=0}^\infty q^{-n}$ into $J$ infinite subseries (`exists_powerSeries_split`), Proposition 9 on Voronoi-adapted balanced metric bases (`exists_adapted_basis`), Proposition 10 on the linear isometry $B : \mathbb{R}^J \to \ell^2$ (`embedRJToEll2`), and Proposition 12 bounding $\|\varphi(x) - B(\hat\varphi(x))\|_{\ell^2} \le \eta$, $\mathrm{diam}(W) \le 2\,\mathrm{diam}(\mathcal{X})$, and $\|w\|_{\ell^2} \le \mathrm{diam}(\mathcal{X})$ on $W = \varphi(\mathcal{X}) \cup (B \circ \hat\varphi)(\mathcal{X})$.
   - Truncated embeddings $\varphi_t : \mathcal{X} \to \mathbb{R}^N$ (`phiTrunc`, `lipschitzWith_phiTrunc`), the zero-padding linear isometry $B_t : \mathbb{R}^N \to \ell^2$ (`padIsometry`), and Proposition 16 bounding $\|\varphi(x) - B_t(\varphi_t(x))\|_{\ell^2} \le \mathrm{diam}(\mathcal{X}) / q^N$, $\mathrm{diam}(W_t) \le 2\,\mathrm{diam}(\mathcal{X})$, and $\|w\|_{\ell^2} \le \mathrm{diam}(\mathcal{X})$ on $W_t = \varphi(\mathcal{X}) \cup (B_t \circ \varphi_t)(\mathcal{X})$.
3. **Explicit Universal Kernels and Strictly Convex Functional on $\mathcal{P}(\mathcal{X})$ (`UniversalKernels.lean`)**:
   - Theorem 6 (`isUniversalContinuousKernel_universalMetricKernel`) and explicit Taylor, radial, and Gaussian universal kernels on compact metric spaces (`universalTaylorKernel`, `universalRadialKernel`, `universalGaussianKernel`).
   - Characteristic injectivity of the kernel mean embedding on `ProbabilityMeasure X` (`kernelMeanEmbedding_probabilityMeasure_injective`), continuity of $F(\mu) = \|M(\mu)\|_H^2$ (`kernelMeanEmbeddingEnergy`) with respect to weak convergence of probability measures (`continuous_kernelMeanEmbeddingEnergy`), and strict convexity of $F$ with respect to convex combinations of probability measures (`strictConvex_kernelMeanEmbeddingEnergy`).
4. **Approximate Universality and Canonical Feature-Map Regularity (`FeatureRegularity.lean`)**:
   - Definition 7 (`IsApproxUniversalContinuousKernel` and tolerance-indexed `IsTolApproxUniversalContinuousKernel`), the shared-feature pullback diagram (`pullbackFeatureMap`, `pullbackFeatureToMap`, `pullbackFeatureToMap_surjective`), and Lemma 13 establishing $\frac{1}{2}$-Hölder continuity of $\Phi_W$ for Taylor kernels (`norm_kolmogorovFeature_taylorKernel_sub_le`) and Lipschitz continuity of $\Phi_W$ for radial kernels (`norm_kolmogorovFeature_radialKernel_sub_le`).
5. **Tractable Discretized and Truncated Approximate Universal Kernels (`ApproximateUniversalKernels.lean`)**:
   - Corollary 11 (`discretizedKernel_taylorKernel_eq`, `discretizedKernel_radialKernel_eq`, `discretizedKernel_gaussianKernel_eq`) and Proposition 14 (`norm_rkhsToContinuousMap_discretized_sub_le_taylor`, `norm_rkhsToContinuousMap_discretized_sub_le_radial`).
   - Existence, uniqueness, and norm equality $\|h[\varepsilon, f]\|_H = \|h_W[\varepsilon, f]\|_{H_W}$ for minimum-norm $\varepsilon$-approximants (`minNormApprox`, `minNormFeatureApprox`, `norm_minNormFeatureApprox_eq_norm_minNormApprox`) via Hilbert projection, yielding Theorem 15 (`approx_univ_discretizedKernel_taylor`, `approx_univ_discretizedKernel_radial`).
   - Closed-form expressions for the truncated kernel $k_t$ (`truncatedKernel_taylorKernel_eq`, `truncatedKernel_radialKernel_eq`, `truncatedKernel_gaussianKernel_eq`) and Theorem 17 (`approx_univ_truncatedKernel_taylor`, `approx_univ_truncatedKernel_radial`).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_03661.lean` | Umbrella export | Re-exports all modules in `Papers.arxiv_2506_03661` |
| `Papers/arxiv_2506_03661/KernelFoundations.lean` | §1.2, §2 (Definitions 1–3, Lemma 4) | `IsUniversalContinuousKernel`, `taylorKernel`, `radialKernel`, `gaussianKernel`, `isUniversalContinuousKernel_comp_homeomorph`, `not_summable_taylorKernel_of_diam_only` |
| `Papers/arxiv_2506_03661/MetricEmbeddings.lean` | §2.1, §3.2–3.4 (Propositions 5, 9, 10, 12, 16; Lemma 8) | `IsMetricBasis`, `ell2Embed`, `ell2EmbedHomeomorph`, `hatPhi`, `exists_powerSeries_split`, `exists_adapted_basis`, `embedRJToEll2`, `discretizedJointSet`, `phiTrunc`, `padIsometry`, `truncatedJointSet` |
| `Papers/arxiv_2506_03661/UniversalKernels.lean` | §2.2–2.3 (Theorem 6 & $\mathcal{P}(\mathcal{X})$) | `universalMetricKernel`, `isUniversalContinuousKernel_universalMetricKernel`, `kernelMeanEmbeddingEnergy`, `continuous_kernelMeanEmbeddingEnergy`, `strictConvex_kernelMeanEmbeddingEnergy` |
| `Papers/arxiv_2506_03661/FeatureRegularity.lean` | §3.1 (Definition 7), §3.2 diagram, §3.3 (Lemma 13) | `IsApproxUniversalContinuousKernel`, `pullbackFeatureToMap`, `taylorDerivBound`, `norm_kolmogorovFeature_taylorKernel_sub_le`, `radialDerivBound`, `norm_kolmogorovFeature_radialKernel_sub_le` |
| `Papers/arxiv_2506_03661/ApproximateUniversalKernels.lean` | §3.2 (Corollary 11), §3.3 (Proposition 14, Theorem 15), §3.4 (Theorem 17) | `discretizedKernel_taylorKernel_eq`, `discretizedKernel_radialKernel_eq`, `minNormApprox`, `approx_univ_discretizedKernel_taylor`, `approx_univ_discretizedKernel_radial`, `approx_univ_truncatedKernel_taylor`, `approx_univ_truncatedKernel_radial` |
