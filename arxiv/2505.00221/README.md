# Strongly Convex Maximization via the Frank-Wolfe Algorithm with the Kurdyka–Łojasiewicz Inequality

## Formalization Notes

1. **Omitted diagonal shift and row nondegeneracy in strict stationarity for the Burer–Monteiro Max-Cut relaxation (`arXiv:2505.00221`, Section 4.3, Equation `(33)`, `main.tex:818-827`)**
   - **Note**: In Section 4.3, Algorithm 3 (`\label{alg:max_cut_bm_cg}`, `main.tex:798`) runs the greedy Frank–Wolfe method on the diagonally shifted objective $\langle A + \sigma I_n, B B^T \rangle$ ($\sigma > -\lambda_{\min}(A)$) over the oblique manifold $\mathcal{X} = \{B \in \mathbb{R}^{n \times r} : \|b_i\|_2 = 1 \ \forall i \in \{1, \dots, n\}\}$, using $A$ as shorthand for $A + \sigma I_n$. Equation `(33)` (`main.tex:824`) writes the strict first-order stationarity inequality at a limit point $B^*$ with nonzero gradient rows as
     $$\langle A B^*, B - B^* \rangle < 0 \quad \forall B \in \mathcal{X},\; B \neq B^*,$$
     omitting both the diagonal shift $+\sigma I_n$ and the explicit row-nondegeneracy hypothesis $((A + \sigma I_n)B^*)_i \neq 0$ for all $i \in \{1, \dots, n\}$. Because $\langle B^*, B - B^* \rangle = -\frac{1}{2} \sum_{i=1}^n \|b_i - b^*_i\|_2^2$ on $\mathcal{X}$, strict stationarity $\langle (A + \sigma I_n) B^*, B - B^* \rangle < 0$ for the shifted objective rearranges to
     $$\langle A B^*, B - B^* \rangle < \frac{\sigma}{2} \sum_{i=1}^n \|b_i - b^*_i\|_2^2,$$
     whereas the unshifted inner product $\langle A B^*, B - B^* \rangle$ can be strictly positive when $\sigma > 0$.
   - **Counterexample**: Take $n = 2$, $r = 1$, the symmetric adjacency matrix $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $\sigma = 3 > \sum_{i,j} |A_{ij}| = 2$, $B^* = (1, -1)^T \in \mathcal{X}$, and $B = (1, 1)^T \in \mathcal{X} \setminus \{B^*\}$. Then $(A + \sigma I_2)B^* = (2, -2)^T$ has nonzero rows, $B^*$ is a stationary fixed point of Algorithm 3 for the shifted model (`IsStationaryOn (maxCutBMShiftedObj A 3) (obliqueManifold 2 1) BStar`), $\langle (A + 3 I_2)B^*, B - B^* \rangle = -4 < 0$, and yet $\langle A B^*, B - B^* \rangle = 2 > 0$. This counterexample is formalized and verified in `Papers.arxiv_2505_00221.maxCutBM_unshifted_strict_stationarity_counterexample` (`Papers/arxiv_2505_00221/SparsePCAAndMaxCut.lean`).
   - **Formalized statement**: Assuming $A = A^T$, $B^*$ is stationary for `maxCutBMShiftedObj A σ` on `obliqueManifold n r`, and every row of $(A + \sigma I_n) B^*$ is nonzero, `Papers.arxiv_2505_00221.maxCutBM_isStrictlyStationaryOn_of_rows_ne_zero` (`Papers/arxiv_2505_00221/SparsePCAAndMaxCut.lean`) establishes strict stationarity for the shifted objective (`IsStrictlyStationaryOn (maxCutBMShiftedObj A σ) (obliqueManifold n r) BStar`) together with the exact unshifted bound
     $$\langle \nabla g(B^*), B - B^* \rangle < \sigma \sum_{i=1}^n \|b_i - b^*_i\|_2^2 \qquad (g(B) = \langle A, B B^T \rangle).$$

## Source & Attribution

- **Title**: Strongly Convex Maximization via the Frank-Wolfe Algorithm with the Kurdyka-Łojasiewicz Inequality
- **Authors**: Fatih Selim Aktaş, Christian Kroer
- **Copyright**: Copyright © 2025 the author(s), retained under CC BY 4.0
- **Source**: <https://arxiv.org/abs/2505.00221> (`arXiv:2505.00221`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2505_00221/` and `Papers/arxiv_2505_00221.lean`) and accompanying documentation (`README.md`) are an AI-generated adaptation translating the mathematical definitions, lemmas, propositions, theorems, and proofs of the source preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all theoretical definitions, lemmas, propositions, theorems, corollaries, applications, and appendix proofs of Aktaş and Kroer (`arXiv:2505.00221`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Greedy Frank-Wolfe (`GFW` / `ConGradU`) Basics (Sections 1 & 2.2)**: Definition of unit-step-size Frank-Wolfe sequences (`IsGFWSequence`), existence of iterates over nonempty compact sets (`exists_isGFWSequence`), the Frank-Wolfe duality gap (`fwGap`), first-order and strict stationarity (`IsStationaryOn`, `IsStrictlyStationaryOn`), invariance of the supremum and `GFW` trajectories under taking the convex hull (`convexHull_sup_eq`, `exists_extremePoint_isMaxOn_of_isCompact`, `isGFWSequence_convexHull_iff`), and classical strong-convexity ascent and cluster-point stationarity (`gfw_iterate_connection`, `gfw_classic_convergence`).
2. **Gradient-Like Descent & Last-Iterate KL Convergence (Sections 2.3 & 3)**: Global finite-length convergence and finite / R-linear / sublinear convergence rates for abstract gradient-like descent sequences under the Kurdyka–Łojasiewicz (KL) property (`global_convergence_of_gradientLikeDescentSeq`, `convergence_rate_of_gradientLikeDescentSeq`), verification of the gradient-like descent conditions for `GFW` (`gfw_isGradientLikeDescentSeq`), and global last-iterate convergence and convergence rates for `GFW` (`gfw_global_convergence`, `gfw_convergence_rate`).
3. **Applications (Section 4)**:
   - *Section 4.1 (Reweighted $\ell_1$ minimization for compressed sensing)*: Variable-splitting equivalence (`compressed_sensing_decomposed_equiv`), closed-form coordinatewise greedy step (`rwl1_split_gfw_step_iff`), and semialgebraic KL global convergence and rate guarantees in both the noiseless and noisy settings (`rwl1_split_noiseless_convergence_and_rate`, `rwl1_split_noisy_convergence_and_rate`).
   - *Section 4.2 (Sparse PCA)*: Diagonal-shift strongly convex reformulation (`spca_shifted_isMaxOn_iff`), equivalence between the shifted `GFW` step and the generalized power (`GPower`) iteration (`gpower_shifted_gfw_step_iff`), and semialgebraic KL global convergence and rates for both $\ell_0$- and $\ell_1$-constrained Sparse PCA (`spca_gfw_global_convergence_and_rate`, `spca_l1_gfw_global_convergence_and_rate`).
   - *Section 4.3 (Max-Cut Burer–Monteiro relaxation)*: Diagonal-shift equivalence over the oblique manifold (`maxCutBM_shifted_isMaxOn_iff`), equivalence of Algorithm 3's parallel row normalization with `GFW` (`maxCutBM_alg3_iff_gfw`, `maxCutBM_row_norm_step_isMaxOn`), semialgebraic KL global convergence and rates (`maxCutBM_gfw_global_convergence_and_rate`), and strict first-order stationarity when all gradient rows are nonzero (`maxCutBM_isStrictlyStationaryOn_of_rows_ne_zero`).
4. **Polyhedral Setting (Appendix A)**: Strict local maximality of strictly stationary points over polytopes (`strictLocalMaxOn_of_isStrictlyStationaryOn_polytope`) and finite convergence of the augmented `GFW` algorithm over polytopes (`augmented_gfw_polytope_finite_convergence`).

Section 5 contains numerical experiments and empirical benchmarks, which are outside the scope of this formalization. A minor notation omission in Section 4.3 Equation `(33)` (`\label{eq:max_cut_bm_stationary}`, where the $+\sigma I_n$ diagonal shift and nonzero-row nondegeneracy condition are left implicit in the unshifted display) is documented with a compiling counterexample and sharp amended theorem in `## Formalization Notes`.

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1 & 2.2 | `Papers/arxiv_2505_00221/Basic.lean` | `IsGFWSequence`, `fwGap`, `IsStationaryOn`, `IsStrictlyStationaryOn`, `convexHull_sup_eq`, `isGFWSequence_convexHull_iff`, `gfw_iterate_connection`, `gfw_classic_convergence` |
| Sections 2.3 & 3 | `Papers/arxiv_2505_00221/GradientLikeKL.lean` | `IsGradientLikeDescentSeq`, `global_convergence_of_gradientLikeDescentSeq`, `convergence_rate_of_gradientLikeDescentSeq`, `gfw_isGradientLikeDescentSeq`, `gfw_global_convergence`, `gfw_convergence_rate` |
| Section 4.1 | `Papers/arxiv_2505_00221/RWL1Split.lean` | `compressed_sensing_decomposed_equiv`, `rwl1_split_gfw_step_iff`, `rwl1_split_noiseless_convergence_and_rate`, `rwl1_split_noisy_convergence_and_rate` |
| Sections 4.2 & 4.3 | `Papers/arxiv_2505_00221/SparsePCAAndMaxCut.lean` | `spca_shifted_isMaxOn_iff`, `gpower_shifted_gfw_step_iff`, `spca_gfw_global_convergence_and_rate`, `spca_l1_gfw_global_convergence_and_rate`, `maxCutBM_shifted_isMaxOn_iff`, `maxCutBM_alg3_iff_gfw`, `maxCutBM_row_norm_step_isMaxOn`, `maxCutBM_gfw_global_convergence_and_rate`, `maxCutBM_isStrictlyStationaryOn_of_rows_ne_zero` |
| Appendix A | `Papers/arxiv_2505_00221/Polytope.lean` | `strictLocalMaxOn_of_isStrictlyStationaryOn_polytope`, `IsAugmentedPolytopeGFWSequence`, `augmented_gfw_polytope_finite_convergence` |
| Root export | `Papers/arxiv_2505_00221.lean` | Re-exports all five paper modules |

Reusable extended-real definability and Kurdyka–Łojasiewicz foundations developed for this formalization reside in `PaperLib/Optimization/VariationalAnalysis/DefinableEReal.lean` and `PaperLib/Optimization/VariationalAnalysis/DefinableKL.lean`.
