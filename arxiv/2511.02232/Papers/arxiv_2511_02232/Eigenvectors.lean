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
public import TauCeti.LinearAlgebra.Matrix.Triangular

import PaperLib.RingTheory.Nilpotent.UpperTriangular

/-!
# Eigenvector Computation from the Quaternion Schur Form and Backward Stability Residuals

This module formalizes the quaternion Schur eigenvector computation, full spectral diagonalization,
and backward stability residual measures of Jia, Shao, and Shao (`arXiv:2511.02232`) in Lean with
standard axioms.

Given a square matrix $T \in M_n(\mathbb{H})$ in quaternion Schur form (upper triangular with
diagonal entries $\lambda_k = T_{k,k}$ in the closed upper half-plane $\mathbb{C}_+$), right
eigenvectors cannot in general be normalized to unit coordinate for an arbitrary representative of a
similarity class, yet the triangular structure of $T$ ensures that for the standardized diagonal
entry $\lambda_k \in \mathbb{C}_+$ itself, whenever $\lambda_1, \dots, \lambda_{k-1}$ are distinct
from $\lambda_k$, there is a unique right eigenvector $x_k \in \mathbb{H}^n$ of $T$ supported on
$\{0, \dots, k\}$ with unit $k$-th entry $x_k(k) = 1$. Partitioning the leading $(k + 1) \times
(k + 1)$ submatrix into a $k \times k$ leading principal block $T_{1,1}$, an upper-right column
slice $T_{1,2} \in \mathbb{H}^k$, and bottom-right scalar $\lambda_k$ reduces
$T x_k = x_k \lambda_k$ to the nondegenerate upper-triangular quaternion Sylvester equation
$T_{1,1} y - y \lambda_k = -T_{1,2}$.

Assembling the columns $x_0, \dots, x_{n-1}$ produces an upper-unitriangular matrix
$X \in M_n(\mathbb{H})$ (hence unconditionally invertible over the noncommutative division ring
$\mathbb{H}$ with upper-unitriangular inverse). When the standardized diagonal entries of $T$ are
pairwise distinct, $X^{-1} T X = \mathrm{diag}(T)$, and left-multiplying by the unitary Schur factor
$U$ in $A = U T U^{\mathsf{H}}$ yields an invertible eigenvector matrix $X_A = U X$ diagonalizing
$A$. Finally, we formalize the backward stability residuals $e_1, e_2, e_3$ in terms of the
quaternionic Frobenius norm $\|\cdot\|_{\mathrm{F}}$, prove their nonnegativity, guarded zero
characterizations, and exact vanishing on the Schur-eigenvector pipeline, and verify all hypotheses
simultaneously on the motivating non-Hermitian $2 \times 2$ quaternion matrix whose $\mathbf{i}$
eigenspace admits no embedded-complex coordinate.

## Main declarations

* `Papers.arxiv_2511_02232.triuSylvSolve_spec_of_isQuatSchurForm`,
  `Papers.arxiv_2511_02232.existsUnique_triuSylv_of_isQuatSchurForm`,
  `Papers.arxiv_2511_02232.algTriuSylvIter_spec_of_isQuatSchurForm`,
  `Papers.arxiv_2511_02232.injective_diag_iff_pairwise_not_isUnitQuatSimilar`:
  specialization of the upper-triangular quaternion Sylvester solver to `IsQuatSchurForm` and
  equivalence between diagonal injectivity and pairwise unit-quaternion non-similarity.
* `Papers.arxiv_2511_02232.leadingSubmatrix`,
  `Papers.arxiv_2511_02232.leadingColSlice`,
  `Papers.arxiv_2511_02232.schurEigenvectorCol`,
  `Papers.arxiv_2511_02232.not_mem_rightEigenvalues_leadingSubmatrix`,
  `Papers.arxiv_2511_02232.isRightEigenpair_schurEigenvectorCol`,
  `Papers.arxiv_2511_02232.eq_schurEigenvectorCol_of_mulVec_eq`:
  leading block partitioning, normalized upper-supported Schur eigenvector columns, spectrum
  disjointness on the leading principal block, right-eigenpair correctness, and uniqueness.
* `Papers.arxiv_2511_02232.schurEigenvectorMatrix`,
  `Papers.arxiv_2511_02232.algEigenvectorsOfT`,
  `Papers.arxiv_2511_02232.algEigenvectorsOfT_eq_schurEigenvectorMatrix`,
  `Papers.arxiv_2511_02232.isUpperUnitriangular_schurEigenvectorMatrix`,
  `Papers.arxiv_2511_02232.isUnit_schurEigenvectorMatrix`,
  `Papers.arxiv_2511_02232.schurEigenvectorUnit`,
  `Papers.arxiv_2511_02232.isUpperUnitriangular_inv_schurEigenvectorUnit`,
  `Papers.arxiv_2511_02232.mul_schurEigenvectorMatrix_eq_mul_diagonal`,
  `Papers.arxiv_2511_02232.schurEigenvectorUnit_inv_mul_mul_eq_diagonal`:
  full Schur eigenvector matrix, equivalence with iterative column assembly via `algTriuSylvIter`,
  unconditional upper-unitriangular invertibility, and diagonalization of `T`.
* `Papers.arxiv_2511_02232.fullEigenvectorUnit`,
  `Papers.arxiv_2511_02232.mul_unitary_mul_schurEigenvectorMatrix`,
  `Papers.arxiv_2511_02232.eq_fullEigenvectorUnit_mul_diagonal_mul_inv`,
  `Papers.arxiv_2511_02232.exists_spectralDecomposition_of_card_stdEigenvalues`:
  end-to-end spectral diagonalization of $A = U T U^{\mathsf{H}}$ and existence of a full
  quaternionic spectral decomposition whenever $A$ has $n$ pairwise non-similar right eigenvalues.
* `Papers.arxiv_2511_02232.orthogonalityResidual`,
  `Papers.arxiv_2511_02232.schurBackwardResidual`,
  `Papers.arxiv_2511_02232.eigenvectorBackwardResidual`,
  `Papers.arxiv_2511_02232.orthogonalityResidual_eq_zero_iff`,
  `Papers.arxiv_2511_02232.schurBackwardResidual_eq_zero_iff`,
  `Papers.arxiv_2511_02232.eigenvectorBackwardResidual_eq_zero_iff`,
  `Papers.arxiv_2511_02232.motivationMatrix_schur_and_eigenvector_pipeline`:
  backward stability residual measures $e_1, e_2, e_3$, guarded zero characterizations, exact
  vanishing on the Schur-eigenvector pipeline, and joint verification on `motivationMatrix`.

## Source correspondence

* `allinone.tex`, Section 3.3 (`\label{eq:schurformT}`, lines 500–559):
  - Lines 500–537 (leading block partitioning and individual Schur eigenvector column via
    $T_{1,1} y - y \lambda_k = -T_{1,2}$):
    `triuSylvSolve_spec_of_isQuatSchurForm`, `existsUnique_triuSylv_of_isQuatSchurForm`,
    `algTriuSylvIter_spec_of_isQuatSchurForm`,
    `injective_diag_iff_pairwise_not_isUnitQuatSimilar`, `leadingSubmatrix`, `leadingColSlice`,
    `schurEigenvectorCol`, `not_mem_rightEigenvalues_leadingSubmatrix`,
    `isRightEigenpair_schurEigenvectorCol`, `eq_schurEigenvectorCol_of_mulVec_eq`.
  - Lines 538–559, Algorithm 4 (`\label{alg:eigenvectorsofT}`, full upper-triangular eigenvector
    matrix $X$ with $X(:, 1) = e_1$ and $X^{-1} T X$ diagonal, and transfer to
    $A = U T U^{\mathsf{H}}$):
    `schurEigenvectorMatrix`, `algEigenvectorColIter`, `algEigenvectorsOfT`,
    `algEigenvectorsOfT_eq_schurEigenvectorMatrix`, `isUpperUnitriangular_schurEigenvectorMatrix`,
    `isUpperTriangular_schurEigenvectorMatrix`, `isUnit_schurEigenvectorMatrix`,
    `schurEigenvectorUnit`, `isUpperUnitriangular_inv_schurEigenvectorUnit`,
    `mul_schurEigenvectorMatrix_eq_mul_diagonal`, `schurEigenvectorUnit_inv_mul_mul_eq_diagonal`,
    `eq_schurEigenvectorMatrix_mul_diagonal_mul_inv`, `fullEigenvectorUnit`,
    `exists_spectralDecomposition_of_card_stdEigenvalues`.
* `allinone.tex`, Section 5.2 (lines 864–888, backward stability
  quantities $e_1, e_2, e_3$):
  `orthogonalityResidual`, `schurBackwardResidual`, `eigenvectorBackwardResidual`,
  `orthogonalityResidual_nonneg`, `schurBackwardResidual_nonneg`,
  `eigenvectorBackwardResidual_nonneg`, `orthogonalityResidual_eq_zero_iff`,
  `schurBackwardResidual_eq_zero_iff`, `eigenvectorBackwardResidual_eq_zero_iff`,
  `orthogonalityResidual_eq_zero_of_mem_unitary`, `schurBackwardResidual_eq_zero_of_schur`,
  `eigenvectorBackwardResidual_eq_zero_of_fullEigenvectorUnit`,
  `motivationMatrix_schur_and_eigenvector_pipeline`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2511_02232

/-! ### 1. Schur specialization of the upper-triangular Sylvester solver -/

/-- Specialization of `triuSylvSolve_spec` to a matrix `T` in quaternion Schur form: whenever
`(lam : ℍ[ℝ]) ∉ T.rightEigenvalues`, `triuSylvSolve T lam b` solves
`T *ᵥ x - (fun i ↦ x i * (lam : ℍ[ℝ])) = b`. -/
theorem triuSylvSolve_spec_of_isQuatSchurForm {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {lam : ℂ} (hT : IsQuatSchurForm T) (hlam : (lam : ℍ[ℝ]) ∉ T.rightEigenvalues)
    (b : Fin n → ℍ[ℝ]) :
    T *ᵥ triuSylvSolve T lam b - (fun i ↦ triuSylvSolve T lam b i * (lam : ℍ[ℝ])) = b :=
  triuSylvSolve_spec b hT.isUpperTriangular
    (fun i ↦ cSnd_of_isStandardComplex (hT.isStandardComplex_diag i)) hlam

/-- Uniqueness of the solution to `T *ᵥ x - (fun i ↦ x i * (lam : ℍ[ℝ])) = b` for a matrix `T` in
quaternion Schur form when `(lam : ℍ[ℝ]) ∉ T.rightEigenvalues`. -/
theorem eq_triuSylvSolve_of_sylv_of_isQuatSchurForm {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {lam : ℂ} {x b : Fin n → ℍ[ℝ]} (hT : IsQuatSchurForm T)
    (hlam : (lam : ℍ[ℝ]) ∉ T.rightEigenvalues)
    (hx : T *ᵥ x - (fun i ↦ x i * (lam : ℍ[ℝ])) = b) :
    x = triuSylvSolve T lam b :=
  eq_triuSylvSolve_of_sylv hT.isUpperTriangular
    (fun i ↦ cSnd_of_isStandardComplex (hT.isStandardComplex_diag i)) hlam hx

/-- **Existence and uniqueness for the upper-triangular Sylvester equation in Schur form**: for
`T` satisfying `IsQuatSchurForm T`, `(lam : ℍ[ℝ]) ∉ T.rightEigenvalues`, and any `b : Fin n → ℍ[ℝ]`,
`triuSylvSolve T lam b` is the unique solution to `T *ᵥ x - (fun i ↦ x i * (lam : ℍ[ℝ])) = b`. -/
theorem existsUnique_triuSylv_of_isQuatSchurForm {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {lam : ℂ} (hT : IsQuatSchurForm T) (hlam : (lam : ℍ[ℝ]) ∉ T.rightEigenvalues)
    (b : Fin n → ℍ[ℝ]) :
    ∃! x : Fin n → ℍ[ℝ], T *ᵥ x - (fun i ↦ x i * (lam : ℍ[ℝ])) = b :=
  existsUnique_triuSylv T lam b hT.isUpperTriangular
    (fun i ↦ cSnd_of_isStandardComplex (hT.isStandardComplex_diag i)) hlam

/-- Specialization of `algTriuSylvIter_spec` to a matrix `T` in quaternion Schur form: whenever
`(lam : ℍ[ℝ]) ∉ T.rightEigenvalues`, the in-place iterative back-substitution loop
`algTriuSylvIter T lam b` solves `T *ᵥ x - (fun i ↦ x i * (lam : ℍ[ℝ])) = b` uniquely. -/
theorem algTriuSylvIter_spec_of_isQuatSchurForm {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {lam : ℂ} (hT : IsQuatSchurForm T) (hlam : (lam : ℍ[ℝ]) ∉ T.rightEigenvalues)
    (b : Fin n → ℍ[ℝ]) :
    (T *ᵥ algTriuSylvIter T lam b - (fun i ↦ algTriuSylvIter T lam b i * (lam : ℍ[ℝ])) = b) ∧
      ∀ x : Fin n → ℍ[ℝ], T *ᵥ x - (fun i ↦ x i * (lam : ℍ[ℝ])) = b →
        x = algTriuSylvIter T lam b := by
  refine ⟨algTriuSylvIter_spec b hT.isUpperTriangular
      (fun i ↦ cSnd_of_isStandardComplex (hT.isStandardComplex_diag i)) hlam,
    fun x hx ↦ ?_⟩
  rw [algTriuSylvIter_eq_triuSylvSolve]
  exact eq_triuSylvSolve_of_sylv_of_isQuatSchurForm hT hlam hx

/-- For `T` in quaternion Schur form, injectivity of the standardized diagonal `Matrix.diag T` is
equivalent to pairwise unit-quaternion non-similarity of the diagonal entries `T i i`. -/
theorem injective_diag_iff_pairwise_not_isUnitQuatSimilar {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hT : IsQuatSchurForm T) :
    Function.Injective (Matrix.diag T) ↔
      Pairwise fun i j : Fin n ↦ ¬ IsUnitQuatSimilar (T i i) (T j j) := by
  rw [Function.injective_iff_pairwise_ne]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · change ¬ IsUnitQuatSimilar (T i i) (T j j)
    rw [isUnitQuatSimilar_iff_eq_of_isStandardComplex
      (hT.isStandardComplex_diag i) (hT.isStandardComplex_diag j)]
    exact h hij
  · have hnsim : ¬ IsUnitQuatSimilar (T i i) (T j j) := h hij
    rwa [isUnitQuatSimilar_iff_eq_of_isStandardComplex
      (hT.isStandardComplex_diag i) (hT.isStandardComplex_diag j)] at hnsim

/-- Variant of `injective_diag_iff_pairwise_not_isUnitQuatSimilar` in terms of general quaternion
similarity `Quaternion.IsQuatSimilar`. -/
theorem injective_diag_iff_pairwise_not_isQuatSimilar {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hT : IsQuatSchurForm T) :
    Function.Injective (Matrix.diag T) ↔
      Pairwise fun i j : Fin n ↦ ¬ Quaternion.IsQuatSimilar (T i i) (T j j) := by
  rw [injective_diag_iff_pairwise_not_isUnitQuatSimilar hT]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · change ¬ Quaternion.IsQuatSimilar (T i i) (T j j)
    rw [← isUnitQuatSimilar_iff_isQuatSimilar]
    exact h hij
  · change ¬ IsUnitQuatSimilar (T i i) (T j j)
    rw [isUnitQuatSimilar_iff_isQuatSimilar]
    exact h hij

/-! ### 2. Leading principal partitioning and individual Schur eigenvector column -/

/-- The leading `k × k` principal submatrix $T_{1,1} = T(0:k-1, 0:k-1)$ of
`T : Matrix (Fin n) (Fin n) ℍ[ℝ]` at index `k : Fin n`. -/
def leadingSubmatrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (k : Fin n) :
    Matrix (Fin k.val) (Fin k.val) ℍ[ℝ] :=
  Matrix.of fun i j ↦ T ⟨i.val, i.isLt.trans k.isLt⟩ ⟨j.val, j.isLt.trans k.isLt⟩

/-- Defining formula for `leadingSubmatrix`. -/
theorem leadingSubmatrix_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (k : Fin n) :
    leadingSubmatrix T k =
      Matrix.of fun i j ↦ T ⟨i.val, i.isLt.trans k.isLt⟩ ⟨j.val, j.isLt.trans k.isLt⟩ := by
  rfl

/-- Entrywise evaluation of `leadingSubmatrix T k`. -/
@[simp, grind =]
theorem leadingSubmatrix_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (k : Fin n)
    (i j : Fin k.val) :
    leadingSubmatrix T k i j = T ⟨i.val, i.isLt.trans k.isLt⟩ ⟨j.val, j.isLt.trans k.isLt⟩ := by
  rfl

/-- `leadingSubmatrix T k` agrees with
`T.submatrix (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le)`. -/
theorem leadingSubmatrix_eq_submatrix_castLE {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (k : Fin n) :
    leadingSubmatrix T k = T.submatrix (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le) := by
  rfl

/-- If `T` is upper triangular, then every leading submatrix `leadingSubmatrix T k` is upper
triangular. -/
theorem isUpperTriangular_leadingSubmatrix {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hT : T.IsUpperTriangular) (k : Fin n) :
    (leadingSubmatrix T k).IsUpperTriangular := by
  rw [leadingSubmatrix_eq_submatrix_castLE]
  exact hT.submatrix_of_strictMono (Fin.strictMono_castLE k.isLt.le)

/-- `IsQuatSchurForm` is preserved under passing to `leadingSubmatrix T k`. -/
theorem IsQuatSchurForm.leadingSubmatrix {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) (k : Fin n) :
    IsQuatSchurForm (Papers.arxiv_2511_02232.leadingSubmatrix T k) := by
  rw [leadingSubmatrix_eq_submatrix_castLE]
  exact hT.submatrix_castLE k.isLt.le

/-- The upper-right column slice $T_{1,2} = T(0:k-1, k)$ above the `k`-th diagonal entry of `T`. -/
def leadingColSlice {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (k : Fin n) :
    Fin k.val → ℍ[ℝ] :=
  fun i ↦ T ⟨i.val, i.isLt.trans k.isLt⟩ k

/-- Defining formula for `leadingColSlice`. -/
theorem leadingColSlice_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (k : Fin n) :
    leadingColSlice T k = fun i ↦ T ⟨i.val, i.isLt.trans k.isLt⟩ k := by
  rfl

/-- Coordinate evaluation of `leadingColSlice T k`. -/
@[simp, grind =]
theorem leadingColSlice_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (k : Fin n)
    (i : Fin k.val) :
    leadingColSlice T k i = T ⟨i.val, i.isLt.trans k.isLt⟩ k := by
  rfl

/-- The `k`-th normalized Schur eigenvector column
$x_k = [y^{\mathsf{T}}, 1, 0, \dots, 0]^{\mathsf{T}}$ of `T`, where $y \in \mathbb{H}^k$ solves
the upper-triangular Sylvester equation $T_{1,1} y - y \lambda_k = -T_{1,2}$ via `triuSylvSolve`. -/
noncomputable def schurEigenvectorCol {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (k : Fin n) : Fin n → ℍ[ℝ] :=
  let y := triuSylvSolve (leadingSubmatrix T k) (Quaternion.cFst (T k k)) (-leadingColSlice T k)
  fun i ↦
    if hlt : i.val < k.val then y ⟨i.val, hlt⟩
    else if i = k then 1
    else 0

/-- Defining formula for `schurEigenvectorCol`. -/
theorem schurEigenvectorCol_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (k : Fin n) :
    schurEigenvectorCol T k =
      let y := triuSylvSolve (leadingSubmatrix T k) (Quaternion.cFst (T k k)) (-leadingColSlice T k)
      fun i ↦
        if hlt : i.val < k.val then y ⟨i.val, hlt⟩
        else if i = k then 1
        else 0 := by
  rfl

/-- The `k`-th entry of `schurEigenvectorCol T k` is normalized to `1`. -/
@[simp, grind =]
theorem schurEigenvectorCol_self {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (k : Fin n) :
    schurEigenvectorCol T k k = 1 := by
  simp [schurEigenvectorCol_def]

/-- Every entry strictly below index `k` (`k < i`) of `schurEigenvectorCol T k` vanishes. -/
@[simp, grind =]
theorem schurEigenvectorCol_of_gt {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) {k i : Fin n}
    (hgt : k < i) :
    schurEigenvectorCol T k i = 0 := by
  rw [schurEigenvectorCol_def]
  dsimp only
  split_ifs with hlt heq
  · exact absurd hlt (Nat.not_lt.mpr hgt.le)
  · exact absurd heq (ne_of_gt hgt)
  · rfl

/-- Above index `k` (`i < k`), `schurEigenvectorCol T k i` equals the `i`-th entry of
`triuSylvSolve (leadingSubmatrix T k) (cFst (T k k)) (-leadingColSlice T k)`. -/
@[simp, grind =]
theorem schurEigenvectorCol_of_lt {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) {k i : Fin n}
    (hlt : i < k) :
    schurEigenvectorCol T k i =
      triuSylvSolve (leadingSubmatrix T k) (Quaternion.cFst (T k k))
        (-leadingColSlice T k) ⟨i.val, hlt⟩ := by
  rw [schurEigenvectorCol_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd hlt h
  · exact absurd hlt h

/-- At column `k = ⟨0, h⟩`, `schurEigenvectorCol T k` equals the first standard basis vector
`Pi.single ⟨0, h⟩ 1`. -/
theorem schurEigenvectorCol_zero {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) {k : Fin n}
    (h : 0 < n) (hk : k = ⟨0, h⟩) :
    schurEigenvectorCol T k = Pi.single ⟨0, h⟩ 1 := by
  subst hk
  funext i
  by_cases hi : i = ⟨0, h⟩
  · subst hi
    simp
  · have hgt : (⟨0, h⟩ : Fin n) < i := by
      rw [Fin.lt_def]
      exact Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
    rw [schurEigenvectorCol_of_gt T hgt, Pi.single_eq_of_ne hi]

/-- On `Fin (n + 1)`, column `0` of `schurEigenvectorCol T` is `Pi.single 0 1`. -/
@[simp, grind =]
theorem schurEigenvectorCol_zero_fin {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) :
    schurEigenvectorCol T 0 = Pi.single 0 1 :=
  schurEigenvectorCol_zero T (Nat.zero_lt_succ n) rfl

/-- Every Schur eigenvector column `schurEigenvectorCol T k` is nonzero. -/
@[simp]
theorem schurEigenvectorCol_ne_zero {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (k : Fin n) :
    schurEigenvectorCol T k ≠ 0 := by
  intro h0
  have hk := congr_fun h0 k
  rw [schurEigenvectorCol_self, Pi.zero_apply] at hk
  exact one_ne_zero hk

private theorem sum_fin_eq_sum_lt_add_self {n : ℕ} (k : Fin n) (f : Fin n → ℍ[ℝ])
    (hgt : ∀ j : Fin n, k < j → f j = 0) :
    ∑ j : Fin n, f j = (∑ j' : Fin k.val, f ⟨j'.val, j'.isLt.trans k.isLt⟩) + f k := by
  let emb : Fin k.val ↪ Fin n :=
    ⟨fun j' ↦ ⟨j'.val, j'.isLt.trans k.isLt⟩,
      fun _ _ hab ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)⟩
  have hk_not_mem : k ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro j' hj'
    have hv : j'.val = k.val := congrArg Fin.val hj'
    exact absurd hv (ne_of_lt j'.isLt)
  have hvanish : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      j ∉ insert k (Finset.univ.map emb) → f j = 0 := by
    intro j _ hj
    rw [Finset.mem_insert, not_or] at hj
    obtain ⟨hjk, hjmap⟩ := hj
    have hnlt : ¬ j.val < k.val := by
      intro hlt
      apply hjmap
      exact Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hkj : k < j := by
      rw [Fin.lt_def]
      have hne_val : j.val ≠ k.val := fun hv ↦ hjk (Fin.ext hv)
      omega
    exact hgt j hkj
  rw [← Finset.sum_subset (Finset.subset_univ (insert k (Finset.univ.map emb))) hvanish,
    Finset.sum_insert hk_not_mem, Finset.sum_map, add_comm]
  rfl

private theorem mulVec_of_isUpperTriangular_of_support_le {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hT : T.IsUpperTriangular) (k : Fin n)
    {x : Fin n → ℍ[ℝ]} (hx_gt : ∀ j : Fin n, k < j → x j = 0) :
    (∀ r' : Fin k.val,
        (T *ᵥ x) ⟨r'.val, r'.isLt.trans k.isLt⟩ =
          (leadingSubmatrix T k *ᵥ fun j' ↦ x ⟨j'.val, j'.isLt.trans k.isLt⟩) r' +
            leadingColSlice T k r' * x k) ∧
      (T *ᵥ x) k = T k k * x k ∧
      ∀ r : Fin n, k < r → (T *ᵥ x) r = 0 := by
  refine ⟨fun r' ↦ ?_, ?_, fun r hkr ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_eq_sum_lt_add_self k _ (fun j hkj ↦ by rw [hx_gt j hkj, mul_zero])]
    rfl
  · simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_eq_sum_lt_add_self k _ (fun j hkj ↦ by rw [hx_gt j hkj, mul_zero])]
    have hzero : ∑ j' : Fin k.val,
        T k ⟨j'.val, j'.isLt.trans k.isLt⟩ * x ⟨j'.val, j'.isLt.trans k.isLt⟩ = 0 :=
      Finset.sum_eq_zero fun j' _ ↦ by
        have hlt : (⟨j'.val, j'.isLt.trans k.isLt⟩ : Fin n) < k := j'.isLt
        rw [hT hlt, zero_mul]
    rw [hzero, zero_add]
  · simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_eq_sum_lt_add_self k _ (fun j hkj ↦ by rw [hx_gt j hkj, mul_zero])]
    have hzero : ∑ j' : Fin k.val,
        T r ⟨j'.val, j'.isLt.trans k.isLt⟩ * x ⟨j'.val, j'.isLt.trans k.isLt⟩ = 0 :=
      Finset.sum_eq_zero fun j' _ ↦ by
        have hlt : (⟨j'.val, j'.isLt.trans k.isLt⟩ : Fin n) < r := j'.isLt.trans hkr
        rw [hT hlt, zero_mul]
    rw [hzero, zero_add, hT hkr, zero_mul]

/-- If `T` is in quaternion Schur form and no preceding diagonal entry `T i i` (`i < k`) equals
`T k k`, then `(Quaternion.cFst (T k k) : ℍ[ℝ])` lies outside the right spectrum of
`leadingSubmatrix T k`. -/
theorem not_mem_rightEigenvalues_leadingSubmatrix {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {k : Fin n} (hT : IsQuatSchurForm T) (hprev : ∀ i : Fin n, i < k → T i i ≠ T k k) :
    ((Quaternion.cFst (T k k) : ℂ) : ℍ[ℝ]) ∉ (leadingSubmatrix T k).rightEigenvalues := by
  rw [coeComplex_cFst_of_isStandardComplex (hT.isStandardComplex_diag k),
    mem_rightEigenvalues_of_isQuatSchurForm_iff (hT.leadingSubmatrix k)
      (hT.isStandardComplex_diag k)]
  rintro ⟨i, hi⟩
  exact hprev ⟨i.val, i.isLt.trans k.isLt⟩ i.isLt hi

/-- Specialization of `not_mem_rightEigenvalues_leadingSubmatrix` when `Matrix.diag T` is
injective. -/
theorem not_mem_rightEigenvalues_leadingSubmatrix_of_injective_diag {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hT : IsQuatSchurForm T)
    (hdist : Function.Injective (Matrix.diag T)) (k : Fin n) :
    ((Quaternion.cFst (T k k) : ℂ) : ℍ[ℝ]) ∉ (leadingSubmatrix T k).rightEigenvalues :=
  not_mem_rightEigenvalues_leadingSubmatrix hT fun _ hik heq ↦
    (ne_of_lt hik) (hdist heq)

/-- **Right-eigenpair theorem for `schurEigenvectorCol`**: if `T` is in quaternion Schur form and
`T i i ≠ T k k` for all `i < k`, then `(Quaternion.cFst (T k k) : ℍ[ℝ])` is not a right eigenvalue
of `leadingSubmatrix T k` and `(schurEigenvectorCol T k, T k k)` is a right eigenpair of `T`. -/
theorem isRightEigenpair_schurEigenvectorCol {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {k : Fin n} (hT : IsQuatSchurForm T) (hprev : ∀ i : Fin n, i < k → T i i ≠ T k k) :
    ((Quaternion.cFst (T k k) : ℂ) : ℍ[ℝ]) ∉ (leadingSubmatrix T k).rightEigenvalues ∧
      T.IsRightEigenpair (schurEigenvectorCol T k) (T k k) := by
  have hnot_mem :
      ((Quaternion.cFst (T k k) : ℂ) : ℍ[ℝ]) ∉ (leadingSubmatrix T k).rightEigenvalues :=
    not_mem_rightEigenvalues_leadingSubmatrix hT hprev
  refine ⟨hnot_mem, (Matrix.isRightEigenpair_iff _ _ _).mpr
    ⟨schurEigenvectorCol_ne_zero T k, funext fun r ↦ ?_⟩⟩
  obtain ⟨hlt_eq, hself_eq, hgt_eq⟩ :=
    mulVec_of_isUpperTriangular_of_support_le hT.isUpperTriangular k
      (fun j hkj ↦ schurEigenvectorCol_of_gt T hkj)
  rcases lt_trichotomy r k with hrk | rfl | hkr
  · let r' : Fin k.val := ⟨r.val, hrk⟩
    have hr'_eq : (⟨r'.val, r'.isLt.trans k.isLt⟩ : Fin n) = r := Fin.ext rfl
    have hinit : (fun j' : Fin k.val ↦
        schurEigenvectorCol T k ⟨j'.val, j'.isLt.trans k.isLt⟩) =
        triuSylvSolve (leadingSubmatrix T k) (Quaternion.cFst (T k k)) (-leadingColSlice T k) :=
      funext fun j' ↦ schurEigenvectorCol_of_lt T j'.isLt
    have hsylv := congr_fun (triuSylvSolve_spec_of_isQuatSchurForm (hT.leadingSubmatrix k)
      hnot_mem (-leadingColSlice T k)) r'
    simp only [Pi.sub_apply, Pi.neg_apply,
      coeComplex_cFst_of_isStandardComplex (hT.isStandardComplex_diag k)] at hsylv
    have htop := hlt_eq r'
    rw [hr'_eq, hinit, schurEigenvectorCol_self, mul_one] at htop
    rw [htop, schurEigenvectorCol_of_lt T hrk]
    have hadd :
        ∀ a b c : ℍ[ℝ], a - b = -c → a + c = b := fun a b c h ↦ by
      calc
        a + c = (a - b) + b + c := by abel
        _ = -c + b + c := by rw [h]
        _ = b := by abel
    exact hadd _ _ _ hsylv
  · rw [hself_eq, schurEigenvectorCol_self, mul_one, one_mul]
  · rw [hgt_eq r hkr, schurEigenvectorCol_of_gt T hkr, zero_mul]

/-- Specialization of `isRightEigenpair_schurEigenvectorCol` when `Matrix.diag T` is injective. -/
theorem isRightEigenpair_schurEigenvectorCol_of_injective_diag {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hT : IsQuatSchurForm T)
    (hdist : Function.Injective (Matrix.diag T)) (k : Fin n) :
    T.IsRightEigenpair (schurEigenvectorCol T k) (T k k) :=
  (isRightEigenpair_schurEigenvectorCol hT
    (fun _ hik heq ↦ (ne_of_lt hik) (hdist heq))).2

/-- **Uniqueness of the normalized upper-supported Schur eigenvector**: under `IsQuatSchurForm T`
and `∀ i < k, T i i ≠ T k k`, any vector `x : Fin n → ℍ[ℝ]` with `x k = 1`, `∀ i, k < i → x i = 0`,
and `T *ᵥ x = fun i ↦ x i * T k k` equals `schurEigenvectorCol T k`. -/
theorem eq_schurEigenvectorCol_of_mulVec_eq {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {k : Fin n} (hT : IsQuatSchurForm T) (hprev : ∀ i : Fin n, i < k → T i i ≠ T k k)
    {x : Fin n → ℍ[ℝ]} (hx_k : x k = 1) (hx_gt : ∀ i : Fin n, k < i → x i = 0)
    (hx_eig : T *ᵥ x = fun i ↦ x i * T k k) :
    x = schurEigenvectorCol T k := by
  have hnot_mem :
      ((Quaternion.cFst (T k k) : ℂ) : ℍ[ℝ]) ∉ (leadingSubmatrix T k).rightEigenvalues :=
    not_mem_rightEigenvalues_leadingSubmatrix hT hprev
  obtain ⟨hlt_eq, -, -⟩ :=
    mulVec_of_isUpperTriangular_of_support_le hT.isUpperTriangular k hx_gt
  let xInit : Fin k.val → ℍ[ℝ] := fun j' ↦ x ⟨j'.val, j'.isLt.trans k.isLt⟩
  have hxInit_sylv :
      leadingSubmatrix T k *ᵥ xInit -
        (fun i ↦ xInit i * ((Quaternion.cFst (T k k) : ℂ) : ℍ[ℝ])) = -leadingColSlice T k := by
    funext r'
    have hr := congr_fun hx_eig ⟨r'.val, r'.isLt.trans k.isLt⟩
    have htop := hlt_eq r'
    rw [hx_k, mul_one] at htop
    rw [htop] at hr
    simp only [Pi.sub_apply, Pi.neg_apply,
      coeComplex_cFst_of_isStandardComplex (hT.isStandardComplex_diag k)]
    change (leadingSubmatrix T k *ᵥ xInit) r' - xInit r' * T k k = -leadingColSlice T k r'
    calc
      (leadingSubmatrix T k *ᵥ xInit) r' - xInit r' * T k k =
          ((leadingSubmatrix T k *ᵥ xInit) r' + leadingColSlice T k r') -
            leadingColSlice T k r' - xInit r' * T k k := by abel
      _ = xInit r' * T k k - leadingColSlice T k r' - xInit r' * T k k := by rw [hr]
      _ = -leadingColSlice T k r' := by abel
  have hxInit_eq :=
    eq_triuSylvSolve_of_sylv_of_isQuatSchurForm (hT.leadingSubmatrix k) hnot_mem hxInit_sylv
  funext i
  rcases lt_trichotomy i k with hik | rfl | hki
  · rw [schurEigenvectorCol_of_lt T hik, ← hxInit_eq]
  · rw [hx_k, schurEigenvectorCol_self]
  · rw [hx_gt i hki, schurEigenvectorCol_of_gt T hki]

/-! ### 3. Full Schur eigenvector matrix, iterative assembly, and unitriangular diagonalization -/

/-- The full `n × n` Schur eigenvector matrix `X` whose `k`-th column is
`schurEigenvectorCol T k`. -/
noncomputable def schurEigenvectorMatrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    Matrix (Fin n) (Fin n) ℍ[ℝ] :=
  Matrix.of fun i k ↦ schurEigenvectorCol T k i

/-- Defining formula for `schurEigenvectorMatrix`. -/
theorem schurEigenvectorMatrix_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    schurEigenvectorMatrix T = Matrix.of fun i k ↦ schurEigenvectorCol T k i := by
  rfl

/-- Entrywise evaluation of `schurEigenvectorMatrix T`. -/
@[simp, grind =]
theorem schurEigenvectorMatrix_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (i k : Fin n) :
    schurEigenvectorMatrix T i k = schurEigenvectorCol T k i := by
  rfl

/-- Column `k` of the iterative Schur eigenvector construction computed via the in-place
back-substitution loop `algTriuSylvIter`. -/
noncomputable def algEigenvectorColIter {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (k : Fin n) : Fin n → ℍ[ℝ] :=
  let y := algTriuSylvIter (leadingSubmatrix T k) (Quaternion.cFst (T k k)) (-leadingColSlice T k)
  fun i ↦
    if hlt : i.val < k.val then y ⟨i.val, hlt⟩
    else if i = k then 1
    else 0

/-- Defining formula for `algEigenvectorColIter`. -/
theorem algEigenvectorColIter_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (k : Fin n) :
    algEigenvectorColIter T k =
      let y :=
        algTriuSylvIter (leadingSubmatrix T k) (Quaternion.cFst (T k k)) (-leadingColSlice T k)
      fun i ↦
        if hlt : i.val < k.val then y ⟨i.val, hlt⟩
        else if i = k then 1
        else 0 := by
  rfl

/-- `algEigenvectorColIter` agrees identically with `schurEigenvectorCol`. -/
theorem algEigenvectorColIter_eq_schurEigenvectorCol {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (k : Fin n) :
    algEigenvectorColIter T k = schurEigenvectorCol T k := by
  rw [algEigenvectorColIter_def, schurEigenvectorCol_def, algTriuSylvIter_eq_triuSylvSolve]

/-- Prefix loop of the iterative Schur eigenvector matrix construction: sets column `0` to `e₀`
when `1 ≤ m`, then sweeps `k` from `1` up to `m - 1` updating column `k` via
`algEigenvectorColIter T k`. -/
noncomputable def algEigenvectorsLoop {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ∀ (m : ℕ), m ≤ n → Matrix (Fin n) (Fin n) ℍ[ℝ]
  | 0, _ => 0
  | 1, hm => Matrix.updateCol 0 ⟨0, hm⟩ (Pi.single ⟨0, hm⟩ 1)
  | m + 2, hm =>
    Matrix.updateCol (algEigenvectorsLoop T (m + 1) (Nat.le_of_succ_le hm))
      ⟨m + 1, hm⟩ (algEigenvectorColIter T ⟨m + 1, hm⟩)

/-- Full iterative Schur eigenvector assembly algorithm: initializes the first column to the
standard basis vector and populates each subsequent column via `algTriuSylvIter`. -/
noncomputable def algEigenvectorsOfT {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    Matrix (Fin n) (Fin n) ℍ[ℝ] :=
  algEigenvectorsLoop T n le_rfl

/-- Defining formula for `algEigenvectorsOfT`. -/
theorem algEigenvectorsOfT_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    algEigenvectorsOfT T = algEigenvectorsLoop T n le_rfl := by
  rfl

private theorem algEigenvectorsLoop_apply_of_lt {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ∀ (m : ℕ) (hm : m ≤ n) (i k : Fin n),
      k.val < m → algEigenvectorsLoop T m hm i k = schurEigenvectorCol T k i
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k.val)
  | 1, hm, i, k, hk => by
    have hk0 : k = ⟨0, hm⟩ := Fin.ext (Nat.lt_one_iff.mp hk)
    subst hk0
    rw [algEigenvectorsLoop, Matrix.updateCol_self, schurEigenvectorCol_zero T hm rfl]
  | m + 2, hm, i, k, hk => by
    rw [algEigenvectorsLoop]
    by_cases hkeq : k = ⟨m + 1, hm⟩
    · subst hkeq
      rw [Matrix.updateCol_self, algEigenvectorColIter_eq_schurEigenvectorCol]
    · have hklt : k.val < m + 1 := by
        have hne_val : k.val ≠ m + 1 := fun hv ↦ hkeq (Fin.ext hv)
        omega
      rw [Matrix.updateCol_ne hkeq,
        algEigenvectorsLoop_apply_of_lt T (m + 1) (Nat.le_of_succ_le hm) i k hklt]

/-- The iterative column-assembly algorithm `algEigenvectorsOfT` produces the exact same matrix as
`schurEigenvectorMatrix`. -/
theorem algEigenvectorsOfT_eq_schurEigenvectorMatrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    algEigenvectorsOfT T = schurEigenvectorMatrix T :=
  Matrix.ext fun i k ↦ algEigenvectorsLoop_apply_of_lt T n le_rfl i k k.isLt

/-- For every matrix `T`, `schurEigenvectorMatrix T` is unconditionally upper unitriangular. -/
theorem isUpperUnitriangular_schurEigenvectorMatrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (schurEigenvectorMatrix T).IsUpperUnitriangular :=
  (Matrix.isUpperUnitriangular_def _).mpr
    ⟨fun _ _ hki ↦ schurEigenvectorCol_of_gt T hki, fun i ↦ schurEigenvectorCol_self T i⟩

/-- For every matrix `T`, `schurEigenvectorMatrix T` is upper triangular. -/
theorem isUpperTriangular_schurEigenvectorMatrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (schurEigenvectorMatrix T).IsUpperTriangular :=
  (isUpperUnitriangular_schurEigenvectorMatrix T).isUpperTriangular

/-- For every matrix `T`, `schurEigenvectorMatrix T` is unconditionally a two-sided unit in
`Matrix (Fin n) (Fin n) ℍ[ℝ]`. -/
theorem isUnit_schurEigenvectorMatrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    IsUnit (schurEigenvectorMatrix T) :=
  (isUpperUnitriangular_schurEigenvectorMatrix T).isUnit

/-- Canonical bundled unit in `(Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ` with underlying matrix
`schurEigenvectorMatrix T`. -/
noncomputable def schurEigenvectorUnit {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ :=
  (isUnit_schurEigenvectorMatrix T).unit

/-- Defining formula for `schurEigenvectorUnit`. -/
theorem schurEigenvectorUnit_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    schurEigenvectorUnit T = (isUnit_schurEigenvectorMatrix T).unit := by
  rfl

/-- Coercing `schurEigenvectorUnit T` to a matrix recovers `schurEigenvectorMatrix T`. -/
@[simp, grind =]
theorem val_schurEigenvectorUnit {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (schurEigenvectorUnit T : Matrix (Fin n) (Fin n) ℍ[ℝ]) = schurEigenvectorMatrix T :=
  IsUnit.unit_spec (isUnit_schurEigenvectorMatrix T)

/-- The inverse `(schurEigenvectorUnit T)⁻¹` is also upper unitriangular over `ℍ[ℝ]`. -/
theorem isUpperUnitriangular_inv_schurEigenvectorUnit {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (↑(schurEigenvectorUnit T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]).IsUpperUnitriangular := by
  have htri : (↑(schurEigenvectorUnit T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]).IsUpperTriangular :=
    isUpperTriangular_inv_of_isUpperTriangular
      (isUpperTriangular_schurEigenvectorMatrix T) (isUnit_schurEigenvectorMatrix T)
  refine (Matrix.isUpperUnitriangular_def _).mpr ⟨htri, fun i ↦ ?_⟩
  have hmul :
      ((↑(schurEigenvectorUnit T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) *
        schurEigenvectorMatrix T) i i = 1 := by
    rw [← val_schurEigenvectorUnit, Units.inv_mul, Matrix.one_apply_eq]
  rwa [Matrix.mul_apply_diag_of_isUpperTriangular htri (isUpperTriangular_schurEigenvectorMatrix T),
    (isUpperUnitriangular_schurEigenvectorMatrix T).apply_diag i, mul_one] at hmul

/-- The inverse `(schurEigenvectorUnit T)⁻¹` is upper triangular. -/
theorem isUpperTriangular_inv_schurEigenvectorUnit {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (↑(schurEigenvectorUnit T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]).IsUpperTriangular :=
  (isUpperUnitriangular_inv_schurEigenvectorUnit T).isUpperTriangular

/-- When `T` is in quaternion Schur form with injective diagonal, every column `k` of
`schurEigenvectorMatrix T` is a right eigenvector of `T` for right eigenvalue `T k k`. -/
theorem isRightEigenpair_col_schurEigenvectorMatrix {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hT : IsQuatSchurForm T)
    (hdist : Function.Injective (Matrix.diag T)) (k : Fin n) :
    T.IsRightEigenpair (fun i ↦ schurEigenvectorMatrix T i k) (T k k) :=
  isRightEigenpair_schurEigenvectorCol_of_injective_diag hT hdist k

/-- **Intertwining identity for `schurEigenvectorMatrix`**: when `T` is in quaternion Schur form
with injective diagonal,
`T * schurEigenvectorMatrix T = schurEigenvectorMatrix T * diagonal (diag T)`. -/
theorem mul_schurEigenvectorMatrix_eq_mul_diagonal {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hT : IsQuatSchurForm T)
    (hdist : Function.Injective (Matrix.diag T)) :
    T * schurEigenvectorMatrix T = schurEigenvectorMatrix T * Matrix.diagonal (Matrix.diag T) := by
  refine Matrix.ext fun i k ↦ ?_
  rw [Matrix.mul_diagonal]
  have heig := (Matrix.isRightEigenpair_iff _ _ _).mp
    (isRightEigenpair_col_schurEigenvectorMatrix hT hdist k) |>.2
  have hi := congr_fun heig i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi

/-- **Unitriangular diagonalization of the quaternion Schur form**: when `T` is in quaternion Schur
form with injective diagonal, conjugating `T` by `schurEigenvectorUnit T` yields
`Matrix.diagonal (Matrix.diag T)`. -/
theorem schurEigenvectorUnit_inv_mul_mul_eq_diagonal {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hT : IsQuatSchurForm T)
    (hdist : Function.Injective (Matrix.diag T)) :
    (↑(schurEigenvectorUnit T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) * T *
      schurEigenvectorMatrix T = Matrix.diagonal (Matrix.diag T) := by
  rw [Matrix.mul_assoc, mul_schurEigenvectorMatrix_eq_mul_diagonal hT hdist,
    ← Matrix.mul_assoc, ← val_schurEigenvectorUnit, Units.inv_mul, Matrix.one_mul]

/-- Spectral factorization of a distinct-diagonal quaternion Schur matrix `T` as
`X * diagonal (diag T) * X⁻¹` with `X = schurEigenvectorMatrix T`. -/
theorem eq_schurEigenvectorMatrix_mul_diagonal_mul_inv {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hT : IsQuatSchurForm T)
    (hdist : Function.Injective (Matrix.diag T)) :
    T = schurEigenvectorMatrix T * Matrix.diagonal (Matrix.diag T) *
      (↑(schurEigenvectorUnit T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
  rw [← mul_schurEigenvectorMatrix_eq_mul_diagonal hT hdist, Matrix.mul_assoc,
    ← val_schurEigenvectorUnit, Units.mul_inv, Matrix.mul_one]

/-! ### 4. End-to-end spectral decomposition from unitary Schur form -/

/-- Bundled invertible eigenvector matrix `U * schurEigenvectorMatrix T` with explicit two-sided
inverse `(schurEigenvectorUnit T)⁻¹ * Uᴴ` for unitary `U` and arbitrary `T`. -/
noncomputable def fullEigenvectorUnit {n : ℕ} (U : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ where
  val := U * schurEigenvectorMatrix T
  inv := (↑(schurEigenvectorUnit T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) * Uᴴ
  val_inv := by
    obtain ⟨_, hU_r⟩ := Unitary.mem_iff.mp hU
    rw [Matrix.star_eq_conjTranspose] at hU_r
    calc
      (U * schurEigenvectorMatrix T) *
          ((↑(schurEigenvectorUnit T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) * Uᴴ) =
        U * ((schurEigenvectorUnit T : Matrix (Fin n) (Fin n) ℍ[ℝ]) *
          (↑(schurEigenvectorUnit T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ])) * Uᴴ := by
        rw [val_schurEigenvectorUnit]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Units.mul_inv, Matrix.mul_one, hU_r]
  inv_val := by
    obtain ⟨hU_l, _⟩ := Unitary.mem_iff.mp hU
    rw [Matrix.star_eq_conjTranspose] at hU_l
    calc
      ((↑(schurEigenvectorUnit T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) * Uᴴ) *
          (U * schurEigenvectorMatrix T) =
        (↑(schurEigenvectorUnit T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) * (Uᴴ * U) *
          (schurEigenvectorUnit T : Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
        rw [val_schurEigenvectorUnit]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_l, Matrix.mul_one, Units.inv_mul]

/-- Underlying matrix of `fullEigenvectorUnit U hU T`. -/
@[simp, grind =]
theorem val_fullEigenvectorUnit {n : ℕ} (U : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (fullEigenvectorUnit U hU T : Matrix (Fin n) (Fin n) ℍ[ℝ]) = U * schurEigenvectorMatrix T := by
  rfl

/-- Underlying inverse matrix of `(fullEigenvectorUnit U hU T)⁻¹`. -/
@[simp, grind =]
theorem val_inv_fullEigenvectorUnit {n : ℕ} (U : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (↑(fullEigenvectorUnit U hU T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) =
      (↑(schurEigenvectorUnit T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) * Uᴴ := by
  rfl

/-- **Full eigenvector intertwining identity**: if `A = U * T * Uᴴ` is a unitary quaternion Schur
decomposition of `A` with `Function.Injective (Matrix.diag T)`, then
`A * (U * schurEigenvectorMatrix T) = (U * schurEigenvectorMatrix T) * diagonal (diag T)`. -/
theorem mul_unitary_mul_schurEigenvectorMatrix {n : ℕ}
    {A U T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hT : IsQuatSchurForm T)
    (hdist : Function.Injective (Matrix.diag T))
    (hA : A = U * T * Uᴴ) :
    A * (U * schurEigenvectorMatrix T) =
      (U * schurEigenvectorMatrix T) * Matrix.diagonal (Matrix.diag T) := by
  obtain ⟨hU_l, _⟩ := Unitary.mem_iff.mp hU
  rw [Matrix.star_eq_conjTranspose] at hU_l
  calc
    A * (U * schurEigenvectorMatrix T) = U * T * (Uᴴ * U) * schurEigenvectorMatrix T := by
      rw [hA]; simp only [Matrix.mul_assoc]
    _ = U * (T * schurEigenvectorMatrix T) := by rw [hU_l, Matrix.mul_one, Matrix.mul_assoc]
    _ = (U * schurEigenvectorMatrix T) * Matrix.diagonal (Matrix.diag T) := by
      rw [mul_schurEigenvectorMatrix_eq_mul_diagonal hT hdist, Matrix.mul_assoc]

/-- Spectral factorization `A = X * diagonal (diag T) * X⁻¹` with
`X = fullEigenvectorUnit U hU T` for any Schur decomposition `A = U * T * Uᴴ` with injective
diagonal. -/
theorem eq_fullEigenvectorUnit_mul_diagonal_mul_inv {n : ℕ}
    {A U T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hT : IsQuatSchurForm T)
    (hdist : Function.Injective (Matrix.diag T))
    (hA : A = U * T * Uᴴ) :
    A = (fullEigenvectorUnit U hU T : Matrix (Fin n) (Fin n) ℍ[ℝ]) *
      Matrix.diagonal (Matrix.diag T) *
      (↑(fullEigenvectorUnit U hU T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
  calc
    A = A * ((fullEigenvectorUnit U hU T : Matrix (Fin n) (Fin n) ℍ[ℝ]) *
          (↑(fullEigenvectorUnit U hU T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ])) := by
      rw [Units.mul_inv, Matrix.mul_one]
    _ = (A * (U * schurEigenvectorMatrix T)) *
          (↑(fullEigenvectorUnit U hU T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
      rw [val_fullEigenvectorUnit, ← Matrix.mul_assoc]
    _ = (fullEigenvectorUnit U hU T : Matrix (Fin n) (Fin n) ℍ[ℝ]) *
          Matrix.diagonal (Matrix.diag T) *
          (↑(fullEigenvectorUnit U hU T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
      rw [mul_unitary_mul_schurEigenvectorMatrix hU hT hdist hA, val_fullEigenvectorUnit]

/-- Similarity diagonalization `X⁻¹ * A * X = diagonal (diag T)` for
`X = fullEigenvectorUnit U hU T`. -/
theorem fullEigenvectorUnit_inv_mul_mul_eq_diagonal {n : ℕ}
    {A U T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hT : IsQuatSchurForm T)
    (hdist : Function.Injective (Matrix.diag T))
    (hA : A = U * T * Uᴴ) :
    (↑(fullEigenvectorUnit U hU T)⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) * A *
      (fullEigenvectorUnit U hU T : Matrix (Fin n) (Fin n) ℍ[ℝ]) =
      Matrix.diagonal (Matrix.diag T) := by
  rw [Matrix.mul_assoc, val_fullEigenvectorUnit,
    mul_unitary_mul_schurEigenvectorMatrix hU hT hdist hA,
    ← val_fullEigenvectorUnit U hU T, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Every column `k` of `U * schurEigenvectorMatrix T` is a right eigenvector of `A = U * T * Uᴴ`
associated with standardized right eigenvalue `T k k`. -/
theorem isRightEigenpair_col_unitary_mul_schurEigenvectorMatrix {n : ℕ}
    {A U T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hT : IsQuatSchurForm T)
    (hdist : Function.Injective (Matrix.diag T))
    (hA : A = U * T * Uᴴ) (k : Fin n) :
    A.IsRightEigenpair (fun i ↦ (U * schurEigenvectorMatrix T) i k) (T k k) := by
  have hcol : (fun i ↦ (U * schurEigenvectorMatrix T) i k) = U *ᵥ schurEigenvectorCol T k :=
    funext fun i ↦ by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, isRightEigenpair_unitary_conj_iff hU hA]
  exact isRightEigenpair_schurEigenvectorCol_of_injective_diag hT hdist k

/-- If `A = U * T * Uᴴ` is any quaternion Schur decomposition of `A` and `A` admits `n` right
eigenvalues `lam : Fin n → ℍ[ℝ]` with pairwise distinct standardized upper-half-plane
representatives, then `Matrix.diag T` is automatically injective. -/
theorem injective_diag_of_isQuatSchurForm_of_card_stdEigenvalues {n : ℕ}
    {A U T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hT : IsQuatSchurForm T)
    (hA : A = U * T * Uᴴ)
    {lam : Fin n → ℍ[ℝ]}
    (hinj : Function.Injective fun k ↦ Quaternion.stdUpperHalfRep (lam k))
    (hmem : ∀ k : Fin n, lam k ∈ A.rightEigenvalues) :
    Function.Injective (Matrix.diag T) := by
  classical
  obtain ⟨hU_l, hU_r⟩ := Unitary.mem_iff.mp hU
  rw [Matrix.star_eq_conjTranspose] at hU_l hU_r
  have hspec : A.rightEigenvalues = T.rightEigenvalues := by
    rw [hA]
    exact Matrix.rightEigenvalues_conj_of_mul_eq_one T hU_r hU_l
  have hex : ∀ k : Fin n, ∃ i : Fin n, T i i = (Quaternion.stdUpperHalfRep (lam k) : ℍ[ℝ]) := by
    intro k
    have hkT : lam k ∈ T.rightEigenvalues := hspec ▸ hmem k
    have hk_std : (Quaternion.stdUpperHalfRep (lam k) : ℍ[ℝ]) ∈ T.rightEigenvalues :=
      stdUpperHalfRep_mem_rightEigenvalues hkT
    exact (mem_rightEigenvalues_of_isQuatSchurForm_iff hT
      (isStandardComplex_stdUpperHalfRep (lam k))).mp hk_std
  choose f hf using hex
  have hcomp_inj : Function.Injective (Matrix.diag T ∘ f) := by
    intro k₁ k₂ heq
    simp only [Function.comp_apply, Matrix.diag_apply, hf] at heq
    have hcfst := congrArg Quaternion.cFst heq
    simp only [Quaternion.cFst_coeComplex] at hcfst
    exact hinj hcfst
  have hf_inj : Function.Injective f := Function.Injective.of_comp hcomp_inj
  have hf_surj : Function.Surjective f := (Finite.injective_iff_bijective.mp hf_inj).2
  intro i j hij
  obtain ⟨k₁, rfl⟩ := hf_surj i
  obtain ⟨k₂, rfl⟩ := hf_surj j
  exact congrArg f (hcomp_inj hij)

/-- **End-to-end quaternionic spectral decomposition theorem**: if `A : Matrix (Fin n) (Fin n) ℍ[ℝ]`
admits `n` right eigenvalues `lam : Fin n → ℍ[ℝ]` with injective standardized representatives
`Quaternion.stdUpperHalfRep ∘ lam`, then `A` admits a unitary quaternion Schur decomposition
`A = U * T * Uᴴ` with `Function.Injective (Matrix.diag T)` together with the invertible eigenvector
matrix `X = fullEigenvectorUnit U hU T` diagonalizing `A`. -/
theorem exists_spectralDecomposition_of_card_stdEigenvalues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℍ[ℝ])
    {lam : Fin n → ℍ[ℝ]}
    (hinj : Function.Injective fun k ↦ Quaternion.stdUpperHalfRep (lam k))
    (hmem : ∀ k : Fin n, lam k ∈ A.rightEigenvalues) :
    ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (T : Matrix (Fin n) (Fin n) ℍ[ℝ])
      (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])),
      let X : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ := fullEigenvectorUnit U hU T
      IsQuatSchurForm T ∧
      Function.Injective (Matrix.diag T) ∧
      A = U * T * Uᴴ ∧
      A * (X : Matrix (Fin n) (Fin n) ℍ[ℝ]) =
        (X : Matrix (Fin n) (Fin n) ℍ[ℝ]) * Matrix.diagonal (Matrix.diag T) ∧
      A = (X : Matrix (Fin n) (Fin n) ℍ[ℝ]) * Matrix.diagonal (Matrix.diag T) *
        (↑X⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      ∀ k : Fin n,
        A.IsRightEigenpair (fun i ↦ (X : Matrix (Fin n) (Fin n) ℍ[ℝ]) i k) (T k k) := by
  obtain ⟨U, T, hU, hT, hA⟩ := exists_quatSchurForm A
  have hdist : Function.Injective (Matrix.diag T) :=
    injective_diag_of_isQuatSchurForm_of_card_stdEigenvalues hU hT hA hinj hmem
  exact ⟨U, T, hU, hT, hdist, hA,
    mul_unitary_mul_schurEigenvectorMatrix hU hT hdist hA,
    eq_fullEigenvectorUnit_mul_diagonal_mul_inv hU hT hdist hA,
    fun k ↦ isRightEigenpair_col_unitary_mul_schurEigenvectorMatrix hU hT hdist hA k⟩

/-! ### 5. Backward stability residuals and verification on `motivationMatrix` -/

/-- Normalized unitary orthogonality residual
$e_1(Q) = \frac{1}{\sqrt{n}}\,\|Q^{\mathsf{H}} Q - I\|_{\mathrm{F}}$ for
`Q : Matrix (Fin n) (Fin n) ℍ[ℝ]`. -/
noncomputable def orthogonalityResidual {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) : ℝ :=
  (Real.sqrt n)⁻¹ * (Qᴴ * Q - 1).quatFrobNorm

/-- Defining formula for `orthogonalityResidual`. -/
theorem orthogonalityResidual_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    orthogonalityResidual Q = (Real.sqrt n)⁻¹ * (Qᴴ * Q - 1).quatFrobNorm := by rfl

/-- Relative backward residual of a quaternion Schur decomposition
$e_2(A, Q, T) = \frac{\|Q^{\mathsf{H}} A Q - T\|_{\mathrm{F}}}{\|A\|_{\mathrm{F}}}$. -/
noncomputable def schurBackwardResidual {n : ℕ} (A Q T : Matrix (Fin n) (Fin n) ℍ[ℝ]) : ℝ :=
  (Qᴴ * A * Q - T).quatFrobNorm / A.quatFrobNorm

/-- Defining formula for `schurBackwardResidual`. -/
theorem schurBackwardResidual_def {n : ℕ} (A Q T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    schurBackwardResidual A Q T = (Qᴴ * A * Q - T).quatFrobNorm / A.quatFrobNorm := by rfl

/-- Relative backward residual of a quaternion eigenvector decomposition
$e_3(A, X, \Lambda) = \frac{\|A X - X \Lambda\|_{\mathrm{F}}}
{(\|A\|_{\mathrm{F}} + \|\Lambda\|_{\mathrm{F}})\,\|X\|_{\mathrm{F}}}$. -/
noncomputable def eigenvectorBackwardResidual {n : ℕ} (A X Λ : Matrix (Fin n) (Fin n) ℍ[ℝ]) : ℝ :=
  (A * X - X * Λ).quatFrobNorm / ((A.quatFrobNorm + Λ.quatFrobNorm) * X.quatFrobNorm)

/-- Defining formula for `eigenvectorBackwardResidual`. -/
theorem eigenvectorBackwardResidual_def {n : ℕ} (A X Λ : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    eigenvectorBackwardResidual A X Λ =
      (A * X - X * Λ).quatFrobNorm / ((A.quatFrobNorm + Λ.quatFrobNorm) * X.quatFrobNorm) := by rfl

/-- `orthogonalityResidual Q` is always nonnegative. -/
theorem orthogonalityResidual_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    0 ≤ orthogonalityResidual Q :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Matrix.quatFrobNorm_nonneg _)

/-- `schurBackwardResidual A Q T` is always nonnegative. -/
theorem schurBackwardResidual_nonneg {n : ℕ} (A Q T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    0 ≤ schurBackwardResidual A Q T :=
  div_nonneg (Matrix.quatFrobNorm_nonneg _) (Matrix.quatFrobNorm_nonneg _)

/-- `eigenvectorBackwardResidual A X Λ` is always nonnegative. -/
theorem eigenvectorBackwardResidual_nonneg {n : ℕ} (A X Λ : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    0 ≤ eigenvectorBackwardResidual A X Λ :=
  div_nonneg (Matrix.quatFrobNorm_nonneg _)
    (mul_nonneg (add_nonneg (Matrix.quatFrobNorm_nonneg _) (Matrix.quatFrobNorm_nonneg _))
      (Matrix.quatFrobNorm_nonneg _))

private theorem conjTranspose_mul_self_eq_one_iff_mem_unitary {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    Qᴴ * Q = 1 ↔ Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  refine ⟨fun h ↦ ⟨h, ?_⟩, And.left⟩
  rw [← Matrix.quatToComplex_eq_one, Matrix.quatToComplex_mul, mul_eq_one_comm,
    ← Matrix.quatToComplex_mul, Matrix.quatToComplex_eq_one]
  exact h

/-- Guarded zero characterization of `orthogonalityResidual`: for `0 < n`,
`orthogonalityResidual Q = 0` if and only if `Q` is quaternionic unitary. -/
theorem orthogonalityResidual_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    orthogonalityResidual Q = 0 ↔ Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
  have hinv_ne : (Real.sqrt n)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [orthogonalityResidual_def, mul_eq_zero, or_iff_right hinv_ne,
    Matrix.quatFrobNorm_eq_zero_iff, sub_eq_zero, conjTranspose_mul_self_eq_one_iff_mem_unitary]

/-- Guarded zero characterization of `schurBackwardResidual`: when `A ≠ 0`,
`schurBackwardResidual A Q T = 0` if and only if `Qᴴ * A * Q = T`. -/
theorem schurBackwardResidual_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : A ≠ 0) (Q T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    schurBackwardResidual A Q T = 0 ↔ Qᴴ * A * Q = T := by
  have hAnorm : A.quatFrobNorm ≠ 0 := mt (Matrix.quatFrobNorm_eq_zero_iff A).mp hA
  rw [schurBackwardResidual_def, div_eq_zero_iff, or_iff_left hAnorm,
    Matrix.quatFrobNorm_eq_zero_iff, sub_eq_zero]

/-- Guarded zero characterization of `eigenvectorBackwardResidual`: when
`A.quatFrobNorm + Λ.quatFrobNorm ≠ 0` and `X ≠ 0`, `eigenvectorBackwardResidual A X Λ = 0`
if and only if `A * X = X * Λ`. -/
theorem eigenvectorBackwardResidual_eq_zero_iff {n : ℕ} {A X Λ : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hAΛ : A.quatFrobNorm + Λ.quatFrobNorm ≠ 0) (hX : X ≠ 0) :
    eigenvectorBackwardResidual A X Λ = 0 ↔ A * X = X * Λ := by
  have hXnorm : X.quatFrobNorm ≠ 0 := mt (Matrix.quatFrobNorm_eq_zero_iff X).mp hX
  have hden : (A.quatFrobNorm + Λ.quatFrobNorm) * X.quatFrobNorm ≠ 0 := mul_ne_zero hAΛ hXnorm
  rw [eigenvectorBackwardResidual_def, div_eq_zero_iff, or_iff_left hden,
    Matrix.quatFrobNorm_eq_zero_iff, sub_eq_zero]

/-- Exact vanishing of `orthogonalityResidual` on any unitary quaternion matrix `Q`. -/
theorem orthogonalityResidual_eq_zero_of_mem_unitary {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    orthogonalityResidual Q = 0 := by
  obtain ⟨hQ_l, _⟩ := Unitary.mem_iff.mp hQ
  rw [Matrix.star_eq_conjTranspose] at hQ_l
  rw [orthogonalityResidual_def, hQ_l, sub_self, Matrix.quatFrobNorm_zero, mul_zero]

/-- Exact vanishing of `schurBackwardResidual` on any unitary Schur decomposition
`A = Q * T * Qᴴ`. -/
theorem schurBackwardResidual_eq_zero_of_schur {n : ℕ}
    {A Q T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (hA : A = Q * T * Qᴴ) :
    schurBackwardResidual A Q T = 0 := by
  obtain ⟨hQ_l, _⟩ := Unitary.mem_iff.mp hQ
  rw [Matrix.star_eq_conjTranspose] at hQ_l
  have hQAT : Qᴴ * A * Q = T := by
    calc
      Qᴴ * A * Q = (Qᴴ * Q) * T * (Qᴴ * Q) := by rw [hA]; simp only [Matrix.mul_assoc]
      _ = T := by rw [hQ_l, Matrix.one_mul, Matrix.mul_one]
  rw [schurBackwardResidual_def, hQAT, sub_self, Matrix.quatFrobNorm_zero, zero_div]

/-- Exact vanishing of `eigenvectorBackwardResidual` on the full eigenvector matrix
`fullEigenvectorUnit U hU T` and `Matrix.diagonal (Matrix.diag T)` when `A = U * T * Uᴴ` with
injective diagonal. -/
theorem eigenvectorBackwardResidual_eq_zero_of_fullEigenvectorUnit {n : ℕ}
    {A U T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hT : IsQuatSchurForm T)
    (hdist : Function.Injective (Matrix.diag T))
    (hA : A = U * T * Uᴴ) :
    eigenvectorBackwardResidual A (fullEigenvectorUnit U hU T : Matrix (Fin n) (Fin n) ℍ[ℝ])
      (Matrix.diagonal (Matrix.diag T)) = 0 := by
  rw [eigenvectorBackwardResidual_def, val_fullEigenvectorUnit,
    mul_unitary_mul_schurEigenvectorMatrix hU hT hdist hA, sub_self,
    Matrix.quatFrobNorm_zero, zero_div]

/-- `motivationMatrix` is nonzero. -/
theorem motivationMatrix_ne_zero : motivationMatrix ≠ 0 := by
  intro h0
  have h00 := congrArg QuaternionAlgebra.re (congr_fun₂ h0 0 0)
  simp at h00

/-- **End-to-end Schur and eigenvector pipeline on `motivationMatrix`**: the motivating
non-Hermitian `2 × 2` quaternion matrix satisfies all hypotheses of
`exists_spectralDecomposition_of_card_stdEigenvalues`, `schurEigenvectorMatrix`,
`fullEigenvectorUnit`, and the guarded zero-residual characterizations simultaneously, producing a
unitary Schur form `T`, an invertible eigenvector matrix `X = U * schurEigenvectorMatrix T` with
genuinely non-complex coordinates on its `i`-eigenvector column, nonzero `A`, `X`, and `Λ`, and
exact zero stability residuals `e₁ = 0`, `e₂ = 0`, `e₃ = 0`. -/
theorem motivationMatrix_schur_and_eigenvector_pipeline :
    ¬ motivationMatrix.IsHermitian ∧
    motivationMatrix ≠ 0 ∧
    ∃ (U T : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
      (hU : U ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])),
      let X : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := fullEigenvectorUnit U hU T
      let Λ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal (Matrix.diag T)
      IsQuatSchurForm T ∧
      Function.Injective (Matrix.diag T) ∧
      (Pairwise fun i j : Fin 2 ↦ ¬ IsUnitQuatSimilar (T i i) (T j j)) ∧
      motivationMatrix = U * T * Uᴴ ∧
      (schurEigenvectorMatrix T).IsUpperUnitriangular ∧
      T * schurEigenvectorMatrix T = schurEigenvectorMatrix T * Λ ∧
      X ≠ 0 ∧
      Λ ≠ 0 ∧
      motivationMatrix.quatFrobNorm + Λ.quatFrobNorm ≠ 0 ∧
      motivationMatrix * X = X * Λ ∧
      motivationMatrix =
        X * Λ * (↑(fullEigenvectorUnit U hU T)⁻¹ : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ∧
      (∀ k : Fin 2, motivationMatrix.IsRightEigenpair (fun i ↦ X i k) (T k k)) ∧
      (∃ k : Fin 2, T k k = ⟨0, 1, 0, 0⟩ ∧ ∀ r : Fin 2, Quaternion.cSnd (X r k) ≠ 0) ∧
      orthogonalityResidual U = 0 ∧
      schurBackwardResidual motivationMatrix U T = 0 ∧
      eigenvectorBackwardResidual motivationMatrix X Λ = 0 := by
  let lam : Fin 2 → ℍ[ℝ] := ![1, ⟨0, 1, 0, 0⟩]
  have hmem : ∀ k : Fin 2, lam k ∈ motivationMatrix.rightEigenvalues := fun k ↦ by
    fin_cases k
    · exact (Matrix.mem_rightEigenvalues_iff _ _).mpr
        ⟨motivationVec₁, isRightEigenpair_motivationMatrix_one⟩
    · exact (Matrix.mem_rightEigenvalues_iff _ _).mpr
        ⟨motivationVec₂, isRightEigenpair_motivationMatrix_I⟩
  have hinj : Function.Injective fun k ↦ Quaternion.stdUpperHalfRep (lam k) := fun i j hij ↦ by
    have hsim : Quaternion.IsQuatSimilar (lam i) (lam j) :=
      (isUnitQuatSimilar_iff_isQuatSimilar _ _).mp
        ((isUnitQuatSimilar_iff_stdUpperHalfRep_eq _ _).mpr hij)
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hsim not_isQuatSimilar_one_I
    · exact absurd hsim.symm not_isQuatSimilar_one_I
    · rfl
  obtain ⟨U, T, hU, hT, hdist, hA, hAX, hA_fact, heig⟩ :=
    exists_spectralDecomposition_of_card_stdEigenvalues motivationMatrix hinj hmem
  obtain ⟨hU_l, hU_r⟩ := Unitary.mem_iff.mp hU
  rw [Matrix.star_eq_conjTranspose] at hU_l hU_r
  have hspec : motivationMatrix.rightEigenvalues = T.rightEigenvalues := by
    rw [hA]; exact Matrix.rightEigenvalues_conj_of_mul_eq_one T hU_r hU_l
  refine ⟨not_isHermitian_motivationMatrix, motivationMatrix_ne_zero,
    U, T, hU, hT, hdist,
    (injective_diag_iff_pairwise_not_isUnitQuatSimilar hT).mp hdist,
    hA, isUpperUnitriangular_schurEigenvectorMatrix T,
    mul_schurEigenvectorMatrix_eq_mul_diagonal hT hdist,
    ?_, ?_, ?_, hAX, hA_fact, heig, ?_,
    orthogonalityResidual_eq_zero_of_mem_unitary hU,
    schurBackwardResidual_eq_zero_of_schur hU hA,
    eigenvectorBackwardResidual_eq_zero_of_fullEigenvectorUnit hU hT hdist hA⟩
  · intro hX0
    have hmul :
        (fullEigenvectorUnit U hU T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) *
          (↑(fullEigenvectorUnit U hU T)⁻¹ : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = 1 := Units.mul_inv _
    rw [hX0, Matrix.zero_mul] at hmul
    exact one_ne_zero (congr_fun₂ hmul 0 0).symm
  · have h1_mem : (1 : ℍ[ℝ]) ∈ T.rightEigenvalues := hspec ▸ hmem 0
    obtain ⟨k, hk⟩ :=
      (mem_rightEigenvalues_of_isQuatSchurForm_iff hT isStandardComplex_one).mp h1_mem
    intro hΛ0
    have hkk := congr_fun₂ hΛ0 k k
    simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, hk, Matrix.zero_apply] at hkk
    exact one_ne_zero hkk
  · have hpos : 0 < motivationMatrix.quatFrobNorm :=
      (Matrix.quatFrobNorm_pos_iff motivationMatrix).mpr motivationMatrix_ne_zero
    linarith [Matrix.quatFrobNorm_nonneg (Matrix.diagonal (Matrix.diag T))]
  · have hI_mem : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ∈ T.rightEigenvalues := hspec ▸ hmem 1
    have hI_std : IsStandardComplex (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := by
      rw [isStandardComplex_iff_coords]; simp
    obtain ⟨k, hk⟩ := (mem_rightEigenvalues_of_isQuatSchurForm_iff hT hI_std).mp hI_mem
    refine ⟨k, hk, fun r ↦ ?_⟩
    have heig_k := heig k
    rw [hk] at heig_k
    exact motivationMatrix_eigenvector_I_not_complex_coord heig_k r

end Papers.arxiv_2511_02232
