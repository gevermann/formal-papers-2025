# On Eigenvector Computation and Eigenvalue Reordering for the Non-Hermitian Quaternion Eigenvalue Problem

Lean 4 formalization of Zhigang Jia, Meiyue Shao, and Yanjun Shao, *"On Eigenvector Computation and Eigenvalue Reordering for the Non-Hermitian Quaternion Eigenvalue Problem"* (`arXiv:2511.02232v1`).

## Scope

- **Source version**: Pinned to `arXiv:2511.02232v1` (2025-11-04).
- **Formalized mathematical content**: All mathematical definitions, lemmas, propositions, algorithms, and theorems in Sections 2, 3, and 4—including the quaternion Schur decomposition and arbitrary diagonal reordering, the $2 \times 2$ non-Hermitian eigenvector normalization counterexample, scalar and upper-triangular quaternion Sylvester solvers, Schur eigenvector computation and diagonalization under distinct standardized eigenvalues, $2 \times 2$ and adjacent-swap Schur eigenvalue reordering, invariant right $\mathbb{H}$-submodules, and three-stage quaternion aggressive early deflation (AED) with Frobenius backward error bounds—together with the stability residual definitions ($e_1, e_2, e_3$) of Section 5.2 are formalized in Lean 4.
- **Unformalized empirical material**: Section 5's MATLAB/`QTFM` timing and floating-point benchmark measurements (Tables 1–4 and Figure 2) are empirical experiments and are not formalized as theorems.

## Module Structure

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2 (Quaternion right eigenvalue problem & QR algorithm) | [`Papers/arxiv_2511_02232/SchurBasics.lean`](Papers/arxiv_2511_02232/SchurBasics.lean) | `IsUnitQuatSimilar`, `IsStandardComplex`, `IsQuatSchurForm`, `exists_quatSchurForm`, `exists_quatSchurForm_perm_diag`, `exists_quatUpperHessenberg`, `quatRealShiftPoly`, `qrSweepStep` |
| Sections 3.1–3.2 (Motivation & upper-triangular Sylvester equations) | [`Papers/arxiv_2511_02232/Sylvester.lean`](Papers/arxiv_2511_02232/Sylvester.lean) | `isRightEigenpair_iff_sylv_eq_zero`, `motivationMatrix`, `motivationMatrix_not_normalize_entry`, `algScalarSylvSolve`, `existsUnique_quatScalarSylvester_iff`, `algTriuSylvIter`, `existsUnique_triuSylv`, `algTriuSylvLiteral_counterexample` |
| Section 3.3 & Section 5.2 (Schur eigenvectors & stability residuals) | [`Papers/arxiv_2511_02232/Eigenvectors.lean`](Papers/arxiv_2511_02232/Eigenvectors.lean) | `schurEigenvectorMatrix`, `algEigenvectorsOfT`, `schurEigenvectorUnit`, `exists_spectralDecomposition_of_card_stdEigenvalues`, `orthogonalityResidual`, `schurBackwardResidual`, `eigenvectorBackwardResidual`, `motivationMatrix_schur_and_eigenvector_pipeline` |
| Section 4.1 (2×2 & adjacent-block eigenvalue swapping) | [`Papers/arxiv_2511_02232/EigenvalueSwap.lean`](Papers/arxiv_2511_02232/EigenvalueSwap.lean) | `swapExactUnitary`, `exists_unitary_swap_twoByTwo`, `algSwapGivens`, `algSwapGivens_spec`, `embedAdjacentTwoByTwo`, `algSwapAdjacent` |
| Section 4.1 (Schur permutation reordering & invariant submodules) | [`Papers/arxiv_2511_02232/SchurReordering.lean`](Papers/arxiv_2511_02232/SchurReordering.lean) | `IsAdjacentSwapProduct`, `exists_adjacentSwapChain_perm_diag`, `exists_adjacentSwapChain_selectedLeading`, `schurLeadingRightSubmodule`, `exists_unitary_selected_invariantSubmodule` |
| Section 4.2 (AED Stage 1 window Schur reduction, spike deflation & bubble-up) | [`Papers/arxiv_2511_02232/AedWindowStep.lean`](Papers/arxiv_2511_02232/AedWindowStep.lean) | `IsUnreducedUpperHessenberg`, `IsAedSpikeSchurForm`, `aedSpikeVec`, `exists_aed_stageOne`, `deflateBottomSpike`, `frobNorm_sub_deflateBottomSpike`, `mem_rightEigenvalues_last_of_deflateBottomSpike`, `exists_aed_bubbleUp_bottom` |
| Section 4.2 (End-to-end three-stage quaternion AED) | [`Papers/arxiv_2511_02232/AggressiveEarlyDeflation.lean`](Papers/arxiv_2511_02232/AggressiveEarlyDeflation.lean) | `exists_aed_stageTwo_partition`, `exists_quaternion_aed`, `aedBenchmarkHessenberg`, `exists_nonHermitian_fin_three_aed` |

## Formalization Notes

1. **Section 3.2, Algorithm 3 (`\label{alg:QTsylv}`, Step 4, `arXiv:2511.02232v1`) — Off-by-one column index in back-substitution update**
   - **Source location**: Section 3.2 (*Upper triangular Sylvester equations*), Algorithm 3 (*Back substitution algorithm for upper triangular Sylvester equations*), line 4 (`allinone.tex`, line 495).
   - **Note**: In the `for i = n to 1` loop solving $T x - x \lambda = b$ where $T \in \mathbb{H}^{n \times n}$ is upper triangular with complex diagonal entries, Step 4 is printed as
     $$\bm{b}(1:i-1) \gets \bm{b}(1:i-1) - \bm{T}(1:i-1,\, i-1)\,\bm{b}(i),$$
     subtracting column $i - 1$ of $\bm{T}$ rather than column $i$. By the block partition in Equation (13) ($\bm{T}_{1,1} \bm{x}_1 - \bm{x}_1 \lambda = \bm{b}_1 - \bm{T}_{1,2} \bm{x}_2$), eliminating the newly computed entry $x_i = \bm{b}(i)$ from rows $1, \dots, i-1$ requires subtracting $\bm{T}(1:i-1,\, i)\,\bm{b}(i)$.
   - **Formal counterexample**: In [`Papers/arxiv_2511_02232/Sylvester.lean`](Papers/arxiv_2511_02232/Sylvester.lean), `algTriuSylvLiteral` transcribes the printed column-$i-1$ update, and `algTriuSylvLiteral_counterexample` constructs the $2 \times 2$ non-Hermitian upper-triangular matrix
     $$T = \begin{bmatrix} 1 & \mathrm{j} \\ 0 & 2 \end{bmatrix}, \qquad \lambda = 0 \notin \sigma_{\mathrm{R}}(T), \qquad b = \begin{bmatrix} 0 \\ 2 \end{bmatrix}$$
     with distinct standardized eigenvalues $1, 2 \in \mathbb{C}_+$, proving that `algTriuSylvLiteral T lam b` does not satisfy $T x - x \lambda = b$ (its first component has $\mathrm{j}$-part $1 \neq 0$).
   - **Formalized statement**: Replacing $\bm{T}(1:i-1,\, i-1)$ with $\bm{T}(1:i-1,\, i)$ yields `algTriuSylvIter`, which is proved in `algTriuSylvIter_spec` and `existsUnique_triuSylv` to return the unique solution of $T x - x \lambda = b$ whenever $T \in \mathbb{H}^{n \times n}$ is upper triangular with complex diagonal entries and $\lambda \in \mathbb{C} \setminus \sigma_{\mathrm{R}}(T)$.

## Source & Attribution

- **Title**: *On Eigenvector Computation and Eigenvalue Reordering for the Non-Hermitian Quaternion Eigenvalue Problem*
- **Author(s)**: Zhigang Jia, Meiyue Shao, Yanjun Shao
- **Copyright**: Copyright © 2025 Zhigang Jia, Meiyue Shao, Yanjun Shao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02232 (`arXiv:2511.02232v1`); arXiv `math.NA` (2025)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2511_02232/` and `Papers/arxiv_2511_02232.lean`, together with `README.md`, are an AI-generated mathematical formalization adapted from the source preprint; no endorsement by the original authors is implied.
