module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhigang Jia, Meiyue Shao, Yanjun Shao, "On
   Eigenvector Computation and Eigenvalue Reordering for the Non-Hermitian Quaternion Eigenvalue
   Problem", arXiv:2511.02232, https://arxiv.org/abs/2511.02232v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02232.SchurBasics
public import Papers.arxiv_2511_02232.Sylvester
public import Papers.arxiv_2511_02232.Eigenvectors
public import Papers.arxiv_2511_02232.EigenvalueSwap
public import Papers.arxiv_2511_02232.SchurReordering
public import Papers.arxiv_2511_02232.AedWindowStep
public import Papers.arxiv_2511_02232.AggressiveEarlyDeflation

/-!
# On Eigenvector Computation and Eigenvalue Reordering for the Non-Hermitian Quaternion
  Eigenvalue Problem

Root export module for the Lean 4 formalization of Zhigang Jia, Meiyue Shao, and Yanjun Shao,
*"On Eigenvector Computation and Eigenvalue Reordering for the Non-Hermitian Quaternion Eigenvalue
Problem"* (`arXiv:2511.02232v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module overview

* `Papers.arxiv_2511_02232.SchurBasics`: Section 2 quaternion right eigenvalue problem,
  unit-quaternion similarity and unique closed upper half-plane (`ℂ₊`) representatives, quaternion
  Schur decomposition (`exists_quatSchurForm` and arbitrary diagonal permutations
  `exists_quatSchurForm_perm_diag`), right spectrum of upper-triangular matrices, unitary upper
  Hessenberg reduction (`exists_quatUpperHessenberg`), and real-shift QR sweep invariants.
* `Papers.arxiv_2511_02232.Sylvester`: Sections 3.1–3.2 homogeneous Sylvester formulation of right
  eigenvectors, the $2 \times 2$ non-Hermitian entry-normalization obstruction (`motivationMatrix`),
  constructive scalar quaternion Sylvester solver (`algScalarSylvSolve`,
  `existsUnique_quatScalarSylvester_iff`), upper-triangular Sylvester back-substitution
  (`algTriuSylvIter`, `existsUnique_triuSylv`), and formalization of the column-index discrepancy
  in printed Algorithm 3 (`algTriuSylvLiteral_counterexample`).
* `Papers.arxiv_2511_02232.Eigenvectors`: Section 3.3 and Section 5.2 eigenvector matrix
  construction from the quaternion Schur form (`schurEigenvectorMatrix`, `algEigenvectorsOfT`),
  upper-unitriangular invertibility (`schurEigenvectorUnit`), end-to-end spectral decomposition
  for distinct standardized eigenvalues (`exists_spectralDecomposition_of_card_stdEigenvalues`), and
  backward stability residual definitions (`orthogonalityResidual`, `schurBackwardResidual`,
  `eigenvectorBackwardResidual`).
* `Papers.arxiv_2511_02232.EigenvalueSwap`: Section 4.1 $2 \times 2$ unitary eigenvalue swapping
  preserving the off-diagonal entry (`swapExactUnitary`, `exists_unitary_swap_twoByTwo`), Givens
  swap algorithm (`algSwapGivens`), and adjacent diagonal block embedding (`algSwapAdjacent`).
* `Papers.arxiv_2511_02232.SchurReordering`: Section 4.1 constructive adjacent-swap permutation
  reordering of quaternion Schur forms (`exists_adjacentSwapChain_perm_diag`,
  `exists_adjacentSwapChain_selectedLeading`) and selected-eigenvalue invariant right
  `ℍ`-submodules (`schurLeadingRightSubmodule`, `exists_unitary_selected_invariantSubmodule`).
* `Papers.arxiv_2511_02232.AedWindowStep`: Section 4.2 Stage 1 trailing AED window Schur
  reduction (`exists_aed_stageOne`), bottom-spike deflation (`deflateBottomSpike`) with Frobenius
  perturbation bound (`frobNorm_sub_deflateBottomSpike`) and exact right eigenvalue extraction
  (`mem_rightEigenvalues_last_of_deflateBottomSpike`), and Stage 2 adjacent-swap bubble-up
  (`exists_aed_bubbleUp_bottom`).
* `Papers.arxiv_2511_02232.AggressiveEarlyDeflation`: Section 4.2 end-to-end three-stage
  quaternion aggressive early deflation (`exists_aed_stageTwo_partition`, `exists_quaternion_aed`)
  and concrete $3 \times 3$ non-Hermitian unreduced upper Hessenberg verification
  (`exists_nonHermitian_fin_three_aed`).
-/

namespace Papers.arxiv_2511_02232
end Papers.arxiv_2511_02232
