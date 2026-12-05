# Training-free Adjustable Polynomial Graph Filtering for Ultra-fast Multimodal Recommendation (`arXiv:2503.04406v3`)

## Formalization Notes

All citations below refer to the compiled LaTeX source `cas-sc-template.tex` (`arXiv:2503.04406v3`), excluding commented draft blocks.

### 1. Factor of `2` in Graph Signal Smoothness (Section 3.1, Eq. (1))

- **Source statement**: For an undirected graph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ with adjacency matrix $A$, degree matrix $D$, and Laplacian $L = D - A$, Eq. (1) states
  $$S(\mathbf{x}) = \sum_{i,j} A_{ij}(x_i - x_j)^2 = \mathbf{x}^T L \mathbf{x}.$$
- **Note**: When $\sum_{i,j}$ sums over all ordered vertex pairs $(i,j) \in \mathcal{V} \times \mathcal{V}$ and $A$ is symmetric, every undirected edge $\{i, j\} \in \mathcal{E}$ appears twice ($A_{ij} = A_{ji}$), so $\sum_{i,j} A_{ij}(x_i - x_j)^2 = 2\,\mathbf{x}^T L \mathbf{x}$ rather than $\mathbf{x}^T L \mathbf{x}$. (Equivalently, $\mathbf{x}^T L \mathbf{x}$ equals the sum over unordered edges $\{i,j\} \in \mathcal{E}$.)
- **Formal counterexample**: `Papers.arxiv_2503_04406.eq_one_smoothness_counterexample` in `GraphFiltering.lean` constructs the two-vertex complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`) and signal $\mathbf{x} = (1, 0)$, proving `simpleGraphSmoothness G x = 2`, `x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = 1`, and `simpleGraphSmoothness G x ≠ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)`.
- **Amended theorems**: `simpleGraphSmoothness_eq_two_mul_dotProduct_lapMatrix`, `weightedGraphSmoothness_eq_two_mul_dotProduct_outLaplacian`, `dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset`, and `simpleGraphSmoothness_eq_two_mul_sum_edgeFinset` in `GraphFiltering.lean`.

### 2. Spectral Boundedness Scope in Theorem 4.1 (Section 4.2.3)

- **Source statement**: Theorem 4.1 defines the normalized polynomial graph filter
  $$\bar{P}_\star^f = \sum_{k=1}^K \frac{a_k}{(\lambda^\star)^{k-1}}(\bar{P}_\star - \lambda_{\min}^\star I)^k, \qquad h(\lambda) = \sum_{k=1}^K \frac{a_k}{(\lambda^\star)^{k-1}}(\lambda^\star - \lambda)^k,$$
  where $\lambda^\star = \lambda_{\max}^\star - \lambda_{\min}^\star$. At the end of the proof, after computing the $k$-th normalized basis response $h_k(\lambda) = \frac{(\lambda^\star - \lambda)^k}{(\lambda^\star)^{k-1}}$ for $\lambda \in [0, \lambda^\star]$, the text concludes: *"Since $h(0) = \lambda^\star$, $h(\lambda^\star) = 0$, and $h(\lambda)$ is a monotonically decreasing function in the interval $[0, \lambda^\star]$, the filtered value is still bounded in $[0, \lambda^\star]$. Therefore, the proposed filter design guarantees spectral boundedness of $\bar{P}_\star^f$ within $[0, \lambda^\star]$, even when eigenvalues of $\bar{P}_\star$ exceed the standard unit interval."*
- **Note**: The endpoint values $h_k(0) = \lambda^\star$, $h_k(\lambda^\star) = 0$, monotonicity on $[0, \lambda^\star]$, and enclosure in $[0, \lambda^\star]$ hold for each individual normalized basis term $h_k(\lambda)$ ($k \ge 1$) and extend to the weighted sum $h(\lambda) = \sum_{k=1}^K a_k h_k(\lambda)$ whenever the filter weights satisfy $a_k \ge 0$ and $\sum_{k=1}^K a_k \le 1$. For arbitrary validation-tuned weights $a_k \in \mathbb{R}$ (such as $(a_1, a_2, a_3) = (1.5, 1.8, 0.7)$ reported for the Sports dataset in Section 5.1, line 685 of `arXiv:2503.04406v3`, or the reversed triple $(0.7, 1.8, 1.5)$ with the same coefficient sum $4$, as well as negative coefficients on Baby and Clothing), $h(0) = \left(\sum_{k=1}^K a_k\right) \lambda^\star$ can exceed $\lambda^\star$, and neither monotonicity nor $[0, \lambda^\star]$ boundedness holds without coefficient assumptions. The sharp general bound is $|h(\lambda)| \le \left(\sum_{k=1}^K |a_k|\right)\lambda^\star$ for $\lambda \in [0, \lambda^\star]$. (Note also that when $\bar{P}_\star$ is a scalar multiple of the identity so $\lambda^\star = 0$, the denominator $(\lambda^\star)^{k-1}$ vanishes for $k \ge 2$.)
- **Formal counterexample**: `Papers.arxiv_2503_04406.polyFilterMatrix_spectral_bound_counterexample` in `PolynomialFilter.lean` takes the symmetrically normalized interaction similarity graph `P = interactionGraph escapeRatingMatrix (1 / 2) 1` (with `0 < spectralSpan hP`) and the independent positive weight triple `(7 / 10, 9 / 5, 3 / 2)` (which has the same coefficient sum `4` as the v3 Sports coefficients `(1.5, 1.8, 0.7)`), proving `4 * spectralSpan hP ∈ spectrum ℝ (polyFilterMatrix hP 3 a)` and `spectralSpan hP < 4 * spectralSpan hP`.
- **Amended theorems**: `polyBasisResponse_mem_Icc` and `spectrum_polyFilterBasisTerm_subset_Icc` (basis terms), `polyFilterResponse_antitoneOn_of_nonneg` and `spectrum_polyFilterMatrix_subset_Icc_of_nonneg_sum_le_one` (nonnegative sub-unit weights), `spectrum_polyFilterMatrix_abs_le` (general coefficient bound), and `l2_opNorm_polyFilterMatrix_le` in `PolynomialFilter.lean` and `MultimodalFusion.lean`.

### 3. Minor Typographic Notes in Source TeX

- **Theorem 4.1 (`cas-sc-template.tex`, Section 4.2.3)**: *"$\lambda^\star_{min}$ and $\lambda^\star_{min}$ are the minimum and maximum eigenvalues of $\bar P_\star$, respectively"* repeats the subscript `min` in place of `max`; additionally the proof writes $L_\star$ in prose while displaying $\bar{L}_\star$. Both are harmless typographic slips resolved in the formalization.

## Source & Attribution

- **Title**: *Training-free Adjustable Polynomial Graph Filtering for Ultra-fast Multimodal Recommendation*
- **Author(s)**: Yu-Seung Roh, Joo-Young Kim, Jin-Duk Park, Won-Yong Shin
- **Copyright**: Copyright © 2025 Yu-Seung Roh, Joo-Young Kim, Jin-Duk Park, Won-Yong Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04406 (`arXiv:2503.04406v3`); arXiv cs.IR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All declarations in this formalization live inside `namespace Papers.arxiv_2503_04406`, use canonical Mathlib, TauCeti, and PaperLib carriers (`SimpleGraph.lapMatrix`, `Matrix.outLaplacian`, `Matrix.IsHermitian`, `cfc`, `Polynomial.aeval`, `Matrix.hadamardPow`, `EuclideanSpace ℝ ι`, `Matrix.Norms.L2Operator`), and are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Formalized mathematical content (`cas-sc-template.tex`, `arXiv:2503.04406v3`):

- **Section 3.1 (Graph Filtering Preliminaries)**: ordered double-sum graph signal smoothness (`simpleGraphSmoothness`, `weightedGraphSmoothness`) and exact factor-of-2 relation to Laplacian quadratic forms, Graph Fourier Transform (`graphFourierTransform`, `inverseGraphFourierTransform`, inversion, Parseval identity, spectral decomposition), spectral graph filter (`graphFilter`, `Definition 1`) bridged to continuous functional calculus (`cfc`) and matrix polynomial evaluation (`Polynomial.aeval`), and graph convolution (`graphConv`, `Definition 2`).
- **Sections 3.2, 4.1, 4.2.1–4.2.2 (Interaction & Multimodal Similarity Graphs)**: asymmetric degree normalization (`asymNorm`), Hadamard-adjusted user–item interaction graph (`interactionGraph`), `[0, 1]` spectral enclosure under symmetric normalization `α = 1 / 2, s = 1`, explicit rating-matrix witness escaping `[0, 1]` under asymmetric normalization `α = 0, s = 1`, cosine similarity (`cosineSimilarity`) bridged to `EuclideanSpace` inner products and bounded in `[-1, 1]`, order-based top-`k` sparsification (`topKBinary`), and modality similarity graphs (`modalityGraph`) with symmetric `[0, 1]` spectral enclosure.
- **Section 4.2.3 & Theorem 4.1 (Spectral-Span Polynomial Filter)**: extremal eigenvalues (`minEigenvalue`, `maxEigenvalue`), `spectralSpan`, `shiftedLaplacian`, normalized polynomial filter matrix (`polyFilterMatrix`), spectral/functional-calculus realization (`polyFilterMatrix_eq_graphFilter`, `polyFilterMatrix_eq_cfc`), basis monotonicity and `[0, spectralSpan hP]` spectral enclosure, nonnegative sub-unit and general weighted spectral bounds, and a concrete counterexample showing unconstrained weights can exceed `spectralSpan hP`.
- **Section 4.2 & Algorithm 1 (Multimodal Fusion & Prediction)**: general and shared-order multimodal polynomial filter fusion (`mmgfFilterGen`, `mmgfFilter`), recommendation score prediction (`mmgfScore`, `mmgfScoreMatrix`), ablation identities (`MM-GF-t`, `MM-GF-tv`, linear modality LPF specialization), positive semidefiniteness under nonnegative weights, Euclidean `L²`-operator norm bounds, and a concrete non-vacuous multimodal witness (`mmgfWitness_nondegenerate`).

Two formal discrepancies in the compiled source text (`Eq. (1)` and the proof conclusion of `Theorem 4.1`) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`. Section 5 of the paper (*Experimental Results and Analyses*) reports empirical benchmark evaluations on the Baby, Sports, and Clothing datasets rather than mathematical theorems and is not formalized (beyond exact algebraic identities for the ablated model variants and testing a sum-4 weight regime in the Theorem 4.1 counterexample).

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2503_04406.lean`](Papers/arxiv_2503_04406/) | Umbrella re-exporting all submodules |
| [GraphFiltering.lean](Papers/arxiv_2503_04406/GraphFiltering.lean) | Section 3.1 smoothness, GFT, Definition 1 (`graphFilter`), Definition 2 (`graphConv`) |
| [SimilarityGraphs.lean](Papers/arxiv_2503_04406/SimilarityGraphs.lean) | Interaction & multimodal similarity graphs, `[0, 1]` symmetric bound, escape witness |
| [PolynomialFilter.lean](Papers/arxiv_2503_04406/PolynomialFilter.lean) | `shiftedLaplacian`, Theorem 4.1 (`polyFilterMatrix`), monotonicity, weighted bounds |
| [MultimodalFusion.lean](Papers/arxiv_2503_04406/MultimodalFusion.lean) | Algorithm 1 (`mmgfFilter`, `mmgfScore`), PSD & `L²` norm bounds, concrete witness |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2503_04406
```
