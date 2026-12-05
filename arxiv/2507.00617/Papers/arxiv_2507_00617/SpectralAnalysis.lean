module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kružík, David Horák, "Accelerating
   MPGP-type Methods Through Preconditioning", arXiv:2507.00617,
   https://arxiv.org/abs/2507.00617v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00617.PreconditioningInFace
public import TauCeti.Analysis.Matrix.Sqrt
public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Analysis of Approximate Preconditioning in Face

Formalization of the spectral and rank error analysis comparing approximate preconditioning in
face against exact preconditioning in face (`arXiv:2507.00617`, Section 5) under standard Lean
axioms:

1. **Preconditioner error operator**: `approxPrecondErrorOp M_FF M_FA M_AF M_AA =
   M_FF⁻¹ * M_FA * (M_AA - M_AF * M_FF⁻¹ * M_FA)⁻¹ * M_AF`, satisfying
   `S⁻¹ * M_FF = 1 + approxPrecondErrorOp M_FF M_FA M_AF M_AA`.
2. **Symmetric similarity via `CFC.sqrt`**: similarity transformation of `S⁻¹ * M_FF` by
   `CFC.sqrt M_FF` to `1 + Bᵀ * B` where `B = (CFC.sqrt D)⁻¹ * M_AF * (CFC.sqrt M_FF)⁻¹`,
   preserving the characteristic polynomial and rank.
3. **Rank and kernel dimension**: `rank (approxPrecondErrorOp ...) = rank M_AF` and
   `finrank (ker (approxPrecondErrorOp ...).mulVecLin) = |F| - rank M_AF`.
4. **Characteristic polynomial factorization, eigenvectors, and eigenvalue clustering
   (`arXiv:2507.00617`, Section 5)**: factorization of `(S⁻¹ * M_FF).charpoly` as
   `∏ k, (X - C (λ_k))` and `(X - 1) ^ (|F| - r) * Q` with `r = rank M_AF` and every root of `Q`
   strictly greater than `1`, existence of nonzero eigenvectors of `S⁻¹ * M_FF` for each
   `λ_k = approxPrecondEigenvaluesInc hM k`, unit spectrum `(X - 1) ^ |F|` for exact
   preconditioning in face `M_FF⁻¹ * M_FF`, exact eigenvalue ordering
   `1 = λ_0 = ... = λ_{|F|-r-1} < λ_{|F|-r} ≤ ... ≤ λ_{|F|-1}` (all `1` when `M_AF = 0`), and
   specialization to original-coordinate blocks `freeFreeBlock` / `activeFreeBlock`.
5. **Theorem 5.2 full-operator eigenvalue correspondence**: characteristic polynomial
   factorization `(M⁻¹ * A).charpoly = (S⁻¹ * A_FF).charpoly * X ^ |A|` in block and original
   coordinates, nonzero-eigenvalue iff between `M⁻¹ * A` and `S⁻¹ * A_FF`, explicit full-space
   eigenvectors padded by zero on active coordinates, and exact characterization of nonzero
   eigenvalues of `M⁻¹ * A` via `approxPrecondEigenvaluesInc`.
6. **Effective condition number and Rayleigh-quotient bounds**: `effectiveCondNumber`,
   `effectiveCondNumberBlocks`, `effectiveCondNumber_le_max_eigenvalue`,
   `effectiveCondNumber_eq_max_eigenvalue_of_ker_nontrivial`,
   `effectiveCondNumber_eq_l2CondNumber_symmOp`, and two-sided Rayleigh-quotient bounds with
   attainment for `(vF ⬝ᵥ A_FF *ᵥ vF) / (vF ⬝ᵥ S *ᵥ vF)`.
7. **Non-vacuity witness on `Fin 2 ⊕ Fin 1`**: concrete SPD block matrix with `|F| = 2`,
   `rank M_AF = 1`, `λ_0 = 1`, and `1 < λ_1`.

## Main declarations

- `Papers.arxiv_2507_00617.approxPrecondErrorOp`,
  `Papers.arxiv_2507_00617.faceSchurComplement_inv_mul_eq_one_add_errorOp`.
- `Papers.arxiv_2507_00617.approxPrecondSymmFactor`,
  `Papers.arxiv_2507_00617.approxPrecondSymmError`,
  `Papers.arxiv_2507_00617.approxPrecondSymmOp`,
  `Papers.arxiv_2507_00617.sqrt_mul_approxPrecondErrorOp_mul_inv`,
  `Papers.arxiv_2507_00617.sqrt_mul_precondOp_mul_inv`,
  `Papers.arxiv_2507_00617.charpoly_faceSchurComplement_inv_mul`.
- `Papers.arxiv_2507_00617.rank_approxPrecondErrorOp`,
  `Papers.arxiv_2507_00617.finrank_ker_approxPrecondErrorOp`.
- `Papers.arxiv_2507_00617.approxPrecondEigenvaluesInc`,
  `Papers.arxiv_2507_00617.charpoly_faceSchurComplement_inv_mul_eq_prod`,
  `Papers.arxiv_2507_00617.approxPrecondEigenvaluesInc_isRoot_charpoly`,
  `Papers.arxiv_2507_00617.exists_eigenvector_faceSchurComplement_inv_mul`,
  `Papers.arxiv_2507_00617.charpoly_faceSchurComplement_inv_mul_eq_mul_pow`,
  `Papers.arxiv_2507_00617.approxPrecondEigenvaluesInc_eq_one_of_lt`,
  `Papers.arxiv_2507_00617.one_lt_approxPrecondEigenvaluesInc_of_ge`,
  `Papers.arxiv_2507_00617.approxPrecondEigenvaluesInc_cluster`,
  `Papers.arxiv_2507_00617.approxPrecondEigenvaluesInc_cluster_blocks`,
  `Papers.arxiv_2507_00617.approxPrecondEigenvaluesInc_eq_one_of_activeFree_zero`,
  `Papers.arxiv_2507_00617.charpoly_exactPrecondInFace_mul`,
  `Papers.arxiv_2507_00617.eigenvaluesInc_exactPrecondInFace_mul`.
- `Papers.arxiv_2507_00617.charpoly_approxPrecondBlockMat_mul_fromBlocks`,
  `Papers.arxiv_2507_00617.charpoly_approxPrecondMatrix_mul`,
  `Papers.arxiv_2507_00617.comp_inr_eq_zero_of_approxPrecondBlockMat_mul_eq_smul`,
  `Papers.arxiv_2507_00617.nonzero_eigenvalue_approxPrecondBlockMat_mul_iff`,
  `Papers.arxiv_2507_00617.exists_eigenvector_approxPrecondBlockMat_mul`,
  `Papers.arxiv_2507_00617.exists_eigenvector_approxPrecondMatrix_mul`,
  `Papers.arxiv_2507_00617.nonzero_eigenvalue_approxPrecondMatrix_mul_iff`.
- `Papers.arxiv_2507_00617.effectiveCondNumber`,
  `Papers.arxiv_2507_00617.effectiveCondNumberBlocks`,
  `Papers.arxiv_2507_00617.effectiveCondNumber_le_max_eigenvalue`,
  `Papers.arxiv_2507_00617.effectiveCondNumber_eq_max_eigenvalue_of_ker_nontrivial`,
  `Papers.arxiv_2507_00617.effectiveCondNumber_eq_l2CondNumber_symmOp`,
  `Papers.arxiv_2507_00617.rayleigh_faceSchurComplement_bounds_by_eig`,
  `Papers.arxiv_2507_00617.exists_rayleigh_faceSchurComplement_eq_max_eig`.
- `Papers.arxiv_2507_00617.exists_fin2_fin1_approxPrecond_witness`.

## Source correspondence

- `main.tex` (`arXiv:2507.00617`, Section 5,
  ):
  - Error term `M_FF⁻¹ M_FA (M_AA - M_AF M_FF⁻¹ M_FA)⁻¹ M_AF`: `approxPrecondErrorOp`,
    `faceSchurComplement_inv_mul_eq_one_add_errorOp`.
  - Rank `r = rank(M_AF)` and `(m - r)`-dimensional unit-eigenvalue subspace:
    `rank_approxPrecondErrorOp`, `finrank_ker_approxPrecondErrorOp`.
  - Eigenvalue clustering `1 = λ_1 = ... = λ_{m-r} ≤ ... ≤ λ_m` of `S⁻¹ A_FF`, eigenvector
    correspondence, original-coordinate block specialization, and unit spectrum for exact
    preconditioning in face: `approxPrecondEigenvaluesInc`,
    `charpoly_faceSchurComplement_inv_mul_eq_prod`,
    `approxPrecondEigenvaluesInc_isRoot_charpoly`,
    `exists_eigenvector_faceSchurComplement_inv_mul`,
    `charpoly_faceSchurComplement_inv_mul_eq_mul_pow`, `approxPrecondEigenvaluesInc_cluster`,
    `approxPrecondEigenvaluesInc_cluster_blocks`,
    `approxPrecondEigenvaluesInc_eq_one_of_activeFree_zero`, `charpoly_exactPrecondInFace_mul`,
    `eigenvaluesInc_exactPrecondInFace_mul`.
  - Theorem 5.2 (`main.tex:726-733`, , ) full
    operator spectrum and effective conditioning:
    `charpoly_approxPrecondBlockMat_mul_fromBlocks`, `charpoly_approxPrecondMatrix_mul`,
    `nonzero_eigenvalue_approxPrecondBlockMat_mul_iff`,
    `exists_eigenvector_approxPrecondBlockMat_mul`, `exists_eigenvector_approxPrecondMatrix_mul`,
    `nonzero_eigenvalue_approxPrecondMatrix_mul_iff`, `effectiveCondNumber`,
    `effectiveCondNumberBlocks`, `effectiveCondNumber_le_max_eigenvalue`,
    `effectiveCondNumber_eq_max_eigenvalue_of_ker_nontrivial`,
    `effectiveCondNumber_eq_l2CondNumber_symmOp`, `rayleigh_faceSchurComplement_bounds_by_eig`,
    `exists_rayleigh_faceSchurComplement_eq_max_eig`.
-/

public section

namespace Papers.arxiv_2507_00617

open Matrix Polynomial Set
open scoped MatrixOrder

section ErrorOperator

variable {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A]

/-- Preconditioner discrepancy operator comparing approximate preconditioning in face with exact
preconditioning in face (`arXiv:2507.00617`, Section 5):
$M_{\mathcal{F}\mathcal{F}}^{-1} M_{\mathcal{F}\mathcal{A}}
(M_{\mathcal{A}\mathcal{A}} - M_{\mathcal{A}\mathcal{F}} M_{\mathcal{F}\mathcal{F}}^{-1}
M_{\mathcal{F}\mathcal{A}})^{-1} M_{\mathcal{A}\mathcal{F}}$. -/
@[expose] noncomputable def approxPrecondErrorOp
    (M_FF : Matrix F F ℝ) (M_FA : Matrix F A ℝ) (M_AF : Matrix A F ℝ) (M_AA : Matrix A A ℝ) :
    Matrix F F ℝ :=
  M_FF⁻¹ * M_FA * (dualFaceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_AF

theorem approxPrecondErrorOp_def
    (M_FF : Matrix F F ℝ) (M_FA : Matrix F A ℝ) (M_AF : Matrix A F ℝ) (M_AA : Matrix A A ℝ) :
    approxPrecondErrorOp M_FF M_FA M_AF M_AA =
      M_FF⁻¹ * M_FA * (dualFaceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_AF := rfl

@[simp, grind =]
theorem approxPrecondErrorOp_apply
    (M_FF : Matrix F F ℝ) (M_FA : Matrix F A ℝ) (M_AF : Matrix A F ℝ) (M_AA : Matrix A A ℝ)
    (i j : F) :
    approxPrecondErrorOp M_FF M_FA M_AF M_AA i j =
      (M_FF⁻¹ * M_FA * (dualFaceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_AF) i j := rfl

/-- Decomposition $S^{-1} M_{\mathcal{F}\mathcal{F}} = I + E$ (`arXiv:2507.00617`, Section 5). -/
theorem faceSchurComplement_inv_mul_eq_one_add_errorOp
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF =
      1 + approxPrecondErrorOp M_FF M_FA M_AF M_AA :=
  faceSchurComplement_inv_mul_eq hM

/-- When the active–free coupling block `M_AF` vanishes, `approxPrecondErrorOp` is zero. -/
@[simp, grind =]
theorem approxPrecondErrorOp_zero_right
    (M_FF : Matrix F F ℝ) (M_FA : Matrix F A ℝ) (M_AA : Matrix A A ℝ) :
    approxPrecondErrorOp M_FF M_FA (0 : Matrix A F ℝ) M_AA = 0 := by
  simp [approxPrecondErrorOp_def]

end ErrorOperator

section SymmetricSimilarity

private lemma transpose_eq_of_fromBlocks_posDef {F A : Type*}
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    M_FA = M_AFᵀ := by
  have hsymm : (fromBlocks M_FF M_FA M_AF M_AA)ᵀ = fromBlocks M_FF M_FA M_AF M_AA :=
    hM.isHermitian.isSymm.eq
  rw [fromBlocks_transpose] at hsymm
  ext i j
  exact (congrFun (congrFun hsymm (Sum.inl i)) (Sum.inr j)).symm

private lemma isUnit_cfc_sqrt {I : Type*} [Fintype I] [DecidableEq I]
    {Y : Matrix I I ℝ} (hY : Y.PosDef) :
    IsUnit (CFC.sqrt Y) :=
  isUnit_of_mul_isUnit_left (y := CFC.sqrt Y)
    (by rw [CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg]; exact hY.isUnit)

private lemma cfc_sqrt_mul_inv {I : Type*} [Fintype I] [DecidableEq I]
    {Y : Matrix I I ℝ} (hY : Y.PosDef) :
    CFC.sqrt Y * (CFC.sqrt Y)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt hY))

private lemma inv_cfc_sqrt_mul {I : Type*} [Fintype I] [DecidableEq I]
    {Y : Matrix I I ℝ} (hY : Y.PosDef) :
    (CFC.sqrt Y)⁻¹ * CFC.sqrt Y = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt hY))

private lemma isSymm_inv_cfc_sqrt {I : Type*} [Fintype I] [DecidableEq I]
    {Y : Matrix I I ℝ} (_hY : Y.PosDef) :
    (CFC.sqrt Y)⁻¹.IsSymm := by
  have hsymm : (CFC.sqrt Y).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Y)).isHermitian.isSymm
  rw [IsSymm, Matrix.transpose_nonsing_inv, hsymm.eq]

private lemma inv_cfc_sqrt_mul_inv_cfc_sqrt {I : Type*} [Fintype I] [DecidableEq I]
    {Y : Matrix I I ℝ} (hY : Y.PosDef) :
    (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y)⁻¹ = Y⁻¹ := by
  have h1 : (CFC.sqrt Y)⁻¹ * CFC.sqrt Y = 1 := inv_cfc_sqrt_mul hY
  have hsq : (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y)⁻¹ * Y = 1 := by
    calc (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y)⁻¹ * Y
        = (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y * CFC.sqrt Y) := by
            rw [CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg]
      _ = (CFC.sqrt Y)⁻¹ * ((CFC.sqrt Y)⁻¹ * CFC.sqrt Y) * CFC.sqrt Y := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [h1, Matrix.mul_one, h1]
  exact (Matrix.inv_eq_left_inv hsq).symm

private lemma one_add_diagonal_eq {I : Type*} [DecidableEq I] (w : I → ℝ) :
    (1 : Matrix I I ℝ) + diagonal w = diagonal (fun i ↦ 1 + w i) := by
  ext i j
  rcases eq_or_ne i j with rfl | hne
  · simp
  · simp [hne]

private lemma mulVec_ne_zero_of_mul_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (hBA : B * A = 1) {v : I → ℝ} (hv : v ≠ 0) : A *ᵥ v ≠ 0 := by
  intro h0
  apply hv
  calc v = (1 : Matrix I I ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (B * A) *ᵥ v := by rw [hBA]
    _ = B *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec v B A).symm
    _ = 0 := by rw [h0, Matrix.mulVec_zero]

variable {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A]

/-- Rectangular coupling factor $B = D^{-1/2} M_{\mathcal{A}\mathcal{F}}
M_{\mathcal{F}\mathcal{F}}^{-1/2}$, where $D = M_{\mathcal{A}\mathcal{A}} -
M_{\mathcal{A}\mathcal{F}} M_{\mathcal{F}\mathcal{F}}^{-1} M_{\mathcal{F}\mathcal{A}}$. -/
@[expose] noncomputable def approxPrecondSymmFactor
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (_hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    Matrix A F ℝ :=
  (CFC.sqrt (dualFaceSchurComplement M_FF M_FA M_AF M_AA))⁻¹ * M_AF * (CFC.sqrt M_FF)⁻¹

/-- Symmetric positive semidefinite similarity transform $B^T B$ of `approxPrecondErrorOp`. -/
@[expose] noncomputable def approxPrecondSymmError
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    Matrix F F ℝ :=
  (approxPrecondSymmFactor hM)ᵀ * approxPrecondSymmFactor hM

/-- Symmetric positive definite similarity transform $I + B^T B$ of
$S^{-1} M_{\mathcal{F}\mathcal{F}}$ (`arXiv:2507.00617`, Section 5). -/
@[expose] noncomputable def approxPrecondSymmOp
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    Matrix F F ℝ :=
  1 + approxPrecondSymmError hM

/-- `approxPrecondSymmError hM` is positive semidefinite. -/
theorem posSemidef_approxPrecondSymmError
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (approxPrecondSymmError hM).PosSemidef := by
  simpa only [approxPrecondSymmError, conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (approxPrecondSymmFactor hM)

/-- `approxPrecondSymmOp hM` is positive definite. -/
theorem posDef_approxPrecondSymmOp
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (approxPrecondSymmOp hM).PosDef :=
  Matrix.PosDef.one.add_posSemidef (posSemidef_approxPrecondSymmError hM)

/-- Similarity conjugation of `approxPrecondErrorOp` by `CFC.sqrt M_FF` yields
`approxPrecondSymmError hM`. -/
theorem sqrt_mul_approxPrecondErrorOp_mul_inv
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    CFC.sqrt M_FF * approxPrecondErrorOp M_FF M_FA M_AF M_AA * (CFC.sqrt M_FF)⁻¹ =
      approxPrecondSymmError hM := by
  have hFF : M_FF.PosDef := by simpa using hM.toBlocks₁₁
  let RF : Matrix F F ℝ := CFC.sqrt M_FF
  let RFinv : Matrix F F ℝ := (CFC.sqrt M_FF)⁻¹
  let RDinv : Matrix A A ℝ := (CFC.sqrt (dualFaceSchurComplement M_FF M_FA M_AF M_AA))⁻¹
  have hRF_cancel : RF * RFinv = 1 := cfc_sqrt_mul_inv hFF
  have hRFinv_sq : RFinv * RFinv = M_FF⁻¹ := inv_cfc_sqrt_mul_inv_cfc_sqrt hFF
  have hRDinv_sq : RDinv * RDinv = (dualFaceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ :=
    inv_cfc_sqrt_mul_inv_cfc_sqrt (posDef_dualFaceSchurComplement hM)
  have hFA : M_FA = M_AFᵀ := transpose_eq_of_fromBlocks_posDef hM
  have hSymmE : approxPrecondSymmError hM =
      RFinv * M_AFᵀ * (RDinv * RDinv) * M_AF * RFinv := by
    simp only [approxPrecondSymmError, approxPrecondSymmFactor, Matrix.transpose_mul,
      (isSymm_inv_cfc_sqrt hFF).eq,
      (isSymm_inv_cfc_sqrt (posDef_dualFaceSchurComplement hM)).eq, Matrix.mul_assoc]
    rfl
  have hErr : approxPrecondErrorOp M_FF M_FA M_AF M_AA =
      M_FF⁻¹ * M_AFᵀ * (dualFaceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_AF := by
    simp only [approxPrecondErrorOp_def, hFA]
  rw [hSymmE, hErr, ← hRFinv_sq, ← hRDinv_sq]
  change RF * (RFinv * RFinv * M_AFᵀ * (RDinv * RDinv) * M_AF) * RFinv =
    RFinv * M_AFᵀ * (RDinv * RDinv) * M_AF * RFinv
  calc RF * (RFinv * RFinv * M_AFᵀ * (RDinv * RDinv) * M_AF) * RFinv
      = (RF * RFinv) * RFinv * M_AFᵀ * (RDinv * RDinv) * M_AF * RFinv := by
          simp only [Matrix.mul_assoc]
    _ = RFinv * M_AFᵀ * (RDinv * RDinv) * M_AF * RFinv := by
          rw [hRF_cancel, Matrix.one_mul]

/-- Similarity conjugation of `S⁻¹ * M_FF` by `CFC.sqrt M_FF` yields `approxPrecondSymmOp hM`. -/
theorem sqrt_mul_precondOp_mul_inv
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    CFC.sqrt M_FF * ((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF) * (CFC.sqrt M_FF)⁻¹ =
      approxPrecondSymmOp hM := by
  have hFF : M_FF.PosDef := by simpa using hM.toBlocks₁₁
  have hcancel : CFC.sqrt M_FF * (CFC.sqrt M_FF)⁻¹ = 1 := cfc_sqrt_mul_inv hFF
  rw [faceSchurComplement_inv_mul_eq_one_add_errorOp hM, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, hcancel, sqrt_mul_approxPrecondErrorOp_mul_inv hM, approxPrecondSymmOp]

/-- The preconditioned operator $S^{-1} M_{\mathcal{F}\mathcal{F}}$ has the exact same
characteristic polynomial as its symmetric similarity transform `approxPrecondSymmOp hM`. -/
theorem charpoly_faceSchurComplement_inv_mul
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    ((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF).charpoly =
      (approxPrecondSymmOp hM).charpoly := by
  have hFF : M_FF.PosDef := by simpa using hM.toBlocks₁₁
  let RF : Matrix F F ℝ := CFC.sqrt M_FF
  let RFinv : Matrix F F ℝ := (CFC.sqrt M_FF)⁻¹
  have hcancel : RFinv * RF = 1 := inv_cfc_sqrt_mul hFF
  have hsim : RF * ((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF) * RFinv =
      approxPrecondSymmOp hM := sqrt_mul_precondOp_mul_inv hM
  rw [← hsim, Matrix.mul_assoc RF, Matrix.charpoly_mul_comm RF]
  simp only [Matrix.mul_assoc, hcancel, Matrix.mul_one]

end SymmetricSimilarity

section RankAndKernel

variable {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A]

/-- `approxPrecondSymmError hM` has rank equal to `M_AF.rank` (`arXiv:2507.00617`, Section 5). -/
theorem rank_approxPrecondSymmError
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (approxPrecondSymmError hM).rank = M_AF.rank := by
  classical
  have hFF : M_FF.PosDef := by simpa using hM.toBlocks₁₁
  have hB : (approxPrecondSymmError hM).rank = (approxPrecondSymmFactor hM).rank := by
    simpa only [approxPrecondSymmError, conjTranspose_eq_transpose_of_trivial] using
      Matrix.rank_conjTranspose_mul_self (approxPrecondSymmFactor hM)
  rw [hB, approxPrecondSymmFactor]
  have huD : IsUnit (CFC.sqrt (dualFaceSchurComplement M_FF M_FA M_AF M_AA))⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_cfc_sqrt (posDef_dualFaceSchurComplement hM))
  have huF : IsUnit (CFC.sqrt M_FF)⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_cfc_sqrt hFF)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp huF),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp huD)]

/-- The preconditioner error operator `approxPrecondErrorOp` has rank equal to `M_AF.rank`
(`arXiv:2507.00617`, Section 5). -/
theorem rank_approxPrecondErrorOp
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (approxPrecondErrorOp M_FF M_FA M_AF M_AA).rank = M_AF.rank := by
  have hFF : M_FF.PosDef := by simpa using hM.toBlocks₁₁
  let RF : Matrix F F ℝ := CFC.sqrt M_FF
  let RFinv : Matrix F F ℝ := (CFC.sqrt M_FF)⁻¹
  let E : Matrix F F ℝ := approxPrecondErrorOp M_FF M_FA M_AF M_AA
  have huR : IsUnit RF := isUnit_cfc_sqrt hFF
  have huRinv : IsUnit RFinv := Matrix.isUnit_nonsing_inv_iff.mpr huR
  have hsim : RF * E * RFinv = approxPrecondSymmError hM :=
    sqrt_mul_approxPrecondErrorOp_mul_inv hM
  rw [← rank_approxPrecondSymmError hM, ← hsim,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det RFinv).mp huRinv),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det RF).mp huR)]

private lemma finrank_range_mulVecLin_eq_rank {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) :
    Module.finrank ℝ (LinearMap.range M.mulVecLin) = M.rank := by
  classical
  let _ := Fintype.ofFinite m
  have hlin : Matrix.toLin (Pi.basisFun ℝ n) (Pi.basisFun ℝ m) M = M.mulVecLin := by
    refine (Pi.basisFun ℝ n).ext fun j ↦ ?_
    ext i
    rw [Matrix.toLin_self]
    simp [Pi.basisFun_apply, mulVec, dotProduct, Pi.single_apply]
  rw [← hlin, ← Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun ℝ m) (Pi.basisFun ℝ n)]

/-- The kernel of `approxPrecondErrorOp` has dimension `|F| - rank(M_AF)` (`arXiv:2507.00617`,
Section 5). -/
theorem finrank_ker_approxPrecondErrorOp
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    Module.finrank ℝ (LinearMap.ker (approxPrecondErrorOp M_FF M_FA M_AF M_AA).mulVecLin) =
      Fintype.card F - M_AF.rank := by
  let E := approxPrecondErrorOp M_FF M_FA M_AF M_AA
  have hrk := LinearMap.finrank_range_add_finrank_ker E.mulVecLin
  have hsum : E.rank + Module.finrank ℝ (LinearMap.ker E.mulVecLin) = Fintype.card F := by
    calc E.rank + Module.finrank ℝ (LinearMap.ker E.mulVecLin)
        = Module.finrank ℝ (LinearMap.range E.mulVecLin) +
            Module.finrank ℝ (LinearMap.ker E.mulVecLin) := by
          rw [finrank_range_mulVecLin_eq_rank]
      _ = Module.finrank ℝ (F → ℝ) := hrk
      _ = Fintype.card F := Module.finrank_pi ℝ
  have hrkE : E.rank = M_AF.rank := rank_approxPrecondErrorOp hM
  rw [hrkE] at hsum
  exact Nat.eq_sub_of_add_eq' hsum

end RankAndKernel

section EigenvalueClustering

variable {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A]

omit [DecidableEq A] in
/-- Sorted eigenvalues $1 \le \lambda_0 \le \lambda_1 \le \dots \le \lambda_{|F|-1}$ of the
preconditioned free-space operator $S^{-1} M_{\mathcal{F}\mathcal{F}}$ via its symmetric
similarity transform `approxPrecondSymmOp hM` (`arXiv:2507.00617`, Section 5). -/
@[expose] noncomputable def approxPrecondEigenvaluesInc
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    Fin (Fintype.card F) → ℝ :=
  (posDef_approxPrecondSymmOp hM).1.eigenvaluesInc

/-- The sorted eigenvalues `approxPrecondEigenvaluesInc hM` are monotone non-decreasing. -/
theorem approxPrecondEigenvaluesInc_mono
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    Monotone (approxPrecondEigenvaluesInc hM) :=
  (posDef_approxPrecondSymmOp hM).1.eigenvaluesInc_mono

private lemma card_approxPrecondSymmError_eigenvalues_ne_zero
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (Finset.univ.filter fun i : F ↦
      (posSemidef_approxPrecondSymmError hM).1.eigenvalues i ≠ 0).card = M_AF.rank := by
  classical
  have hrk := rank_approxPrecondSymmError hM
  rw [(posSemidef_approxPrecondSymmError hM).1.rank_eq_rank_diagonal, Matrix.rank_diagonal] at hrk
  simpa only [Fintype.card_subtype] using hrk

private lemma card_approxPrecondSymmError_eigenvalues_eq_zero
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (Finset.univ.filter fun i : F ↦
      (posSemidef_approxPrecondSymmError hM).1.eigenvalues i = 0).card =
      Fintype.card F - M_AF.rank := by
  classical
  have hsum :
      (Finset.univ.filter fun i : F ↦
        (posSemidef_approxPrecondSymmError hM).1.eigenvalues i = 0).card +
      (Finset.univ.filter fun i : F ↦
        ¬((posSemidef_approxPrecondSymmError hM).1.eigenvalues i = 0)).card =
      (Finset.univ : Finset F).card :=
    Finset.card_filter_add_card_filter_not
      (fun i : F ↦ (posSemidef_approxPrecondSymmError hM).1.eigenvalues i = 0)
  rw [Finset.card_univ, card_approxPrecondSymmError_eigenvalues_ne_zero hM] at hsum
  omega

private lemma approxPrecondSymmOp_eq_spectral
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    let hE := posSemidef_approxPrecondSymmError hM
    let U : Matrix F F ℝ := (IsHermitian.eigenvectorUnitary hE.1 : Matrix F F ℝ)
    approxPrecondSymmOp hM = U * diagonal (fun i ↦ 1 + hE.1.eigenvalues i) * star U := by
  classical
  extract_lets hE U
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self (IsHermitian.eigenvectorUnitary hE.1)
  have hspec : approxPrecondSymmError hM =
      U * diagonal (fun i ↦ hE.1.eigenvalues i) * star U := by
    simpa [U] using hE.1.spectral_theorem
  calc approxPrecondSymmOp hM
      = 1 + approxPrecondSymmError hM := rfl
    _ = U * (1 : Matrix F F ℝ) * star U + U * diagonal (fun i ↦ hE.1.eigenvalues i) * star U := by
        rw [Matrix.mul_one, hU_mul]
        nth_rw 1 [hspec]
    _ = U * ((1 : Matrix F F ℝ) + diagonal (fun i ↦ hE.1.eigenvalues i)) * star U := by
        rw [Matrix.mul_add, Matrix.add_mul]
    _ = U * diagonal (fun i ↦ 1 + hE.1.eigenvalues i) * star U := by
        rw [one_add_diagonal_eq]

private lemma charpoly_approxPrecondSymmOp_eq_diagonal
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (approxPrecondSymmOp hM).charpoly =
      (diagonal (fun i ↦ 1 + (posSemidef_approxPrecondSymmError hM).1.eigenvalues i)).charpoly := by
  let hE := posSemidef_approxPrecondSymmError hM
  let U : Matrix F F ℝ := (IsHermitian.eigenvectorUnitary hE.1 : Matrix F F ℝ)
  have hU_star : star U * U = 1 := Unitary.coe_star_mul_self (IsHermitian.eigenvectorUnitary hE.1)
  rw [approxPrecondSymmOp_eq_spectral hM, Matrix.mul_assoc, Matrix.charpoly_mul_comm]
  have hassoc : diagonal (fun i ↦ 1 + hE.1.eigenvalues i) * (star U * U) =
      diagonal (fun i ↦ 1 + hE.1.eigenvalues i) * star U * U := by
    simp only [Matrix.mul_assoc]
  rw [← hassoc, hU_star, Matrix.mul_one]

/-- Characteristic polynomial factorization of $S^{-1} M_{\mathcal{F}\mathcal{F}}$
(`arXiv:2507.00617`, Section 5):
$\chi_{S^{-1} M_{\mathcal{F}\mathcal{F}}}(X) = (X - 1)^{|\mathcal{F}| - r} Q(X)$ where
$r = \mathrm{rank}(M_{\mathcal{A}\mathcal{F}})$ and $Q$ is a monic polynomial of degree $r$
whose roots all satisfy $1 < \lambda$. -/
theorem charpoly_faceSchurComplement_inv_mul_eq_mul_pow
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    ∃ Q : Polynomial ℝ,
      Q.Monic ∧
      Q.natDegree = M_AF.rank ∧
      (∀ r : ℝ, Q.IsRoot r → 1 < r) ∧
      ((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF).charpoly =
        (Polynomial.X - 1) ^ (Fintype.card F - M_AF.rank) * Q := by
  classical
  set hE := posSemidef_approxPrecondSymmError hM
  set μ : F → ℝ := hE.1.eigenvalues
  let s0 : Finset F := Finset.univ.filter fun i ↦ μ i = 0
  let s1 : Finset F := Finset.univ.filter fun i ↦ μ i ≠ 0
  refine ⟨∏ i ∈ s1, (Polynomial.X - C (1 + μ i)), ?_, ?_, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  · rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact card_approxPrecondSymmError_eigenvalues_ne_zero hM
  · intro r hr
    rw [Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hr
    obtain ⟨i, hi1, hri⟩ := hr
    have hne : μ i ≠ 0 := (Finset.mem_filter.mp hi1).2
    have hnn : 0 ≤ μ i := hE.eigenvalues_nonneg i
    have hpos : 0 < μ i := lt_of_le_of_ne hnn hne.symm
    have heq : r = 1 + μ i := sub_eq_zero.mp (by simpa [Polynomial.eval_sub] using hri)
    linarith
  · rw [charpoly_faceSchurComplement_inv_mul hM, charpoly_approxPrecondSymmOp_eq_diagonal hM,
      Matrix.charpoly_diagonal]
    have hsplit : (∏ i : F, (Polynomial.X - C (1 + μ i))) =
        (∏ i ∈ s0, (Polynomial.X - C (1 + μ i))) *
          (∏ i ∈ s1, (Polynomial.X - C (1 + μ i))) := by
      simpa [s0, s1] using
        (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset F)
          (fun i : F ↦ μ i = 0) (fun i : F ↦ Polynomial.X - C (1 + μ i))).symm
    rw [hsplit]
    congr 1
    have hprod0 : (∏ i ∈ s0, (Polynomial.X - C (1 + μ i))) =
        ∏ _i ∈ s0, (Polynomial.X - 1) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have h0 : μ i = 0 := (Finset.mem_filter.mp hi).2
      simp [h0]
    rw [hprod0, Finset.prod_const, card_approxPrecondSymmError_eigenvalues_eq_zero hM]

private lemma eigenvaluesInc_eq_sort_diag_of_unitary
    {H : Matrix F F ℝ} (hH : H.IsHermitian) (U : Matrix F F ℝ) (hU : Uᴴ * U = 1)
    (w : F → ℝ) (hdiag : H = Uᴴ * diagonal w * U) :
    let d : Fin (Fintype.card F) → ℝ := fun i ↦ w ((Fintype.equivFin F).symm i)
    hH.eigenvaluesInc = d ∘ Tuple.sort d := by
  extract_lets d
  set σ : Fin (Fintype.card F) ≃ Fin (Fintype.card F) := Tuple.sort d
  have hσ_mono : Monotone (d ∘ σ) := Tuple.monotone_sort d
  have hD1 : (diagonal w).IsHermitian := Matrix.isHermitian_diagonal w
  let f : Fin (Fintype.card F) → ℝ := d ∘ σ
  have hD2 : (diagonal f).IsHermitian := Matrix.isHermitian_diagonal f
  let e : F ≃ Fin (Fintype.card F) := (Fintype.equivFin F).trans σ.symm
  have hreindex : diagonal f = (diagonal w).reindex e e := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [f, d, e]
    · simp [Matrix.reindex_apply, hij, e.symm.injective.ne hij]
  ext k
  rw [hH.eigenvaluesInc_congr hdiag (Matrix.isHermitian_conjTranspose_mul_mul U hD1),
    Matrix.IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hD1 hU k]
  let k' : Fin (Fintype.card (Fin (Fintype.card F))) :=
    Fin.cast (Fintype.card_fin (Fintype.card F)).symm k
  have hre : hD1.eigenvaluesInc (Fin.cast (Fintype.card_congr e).symm k') =
      (hD1.reindex e).eigenvaluesInc k' :=
    (hD1.eigenvaluesInc_reindex e k').symm
  have hcast : Fin.cast (Fintype.card_congr e).symm k' = k := by
    ext
    rfl
  rw [← hcast, hre, (hD1.reindex e).eigenvaluesInc_congr hreindex.symm hD2,
    hD2.eigenvaluesInc_diagonal hσ_mono k']

private lemma eigenvaluesInc_eq_sort_one_add
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    let d : Fin (Fintype.card F) → ℝ :=
      fun i ↦ 1 + (posSemidef_approxPrecondSymmError hM).1.eigenvalues ((Fintype.equivFin F).symm i)
    approxPrecondEigenvaluesInc hM = d ∘ Tuple.sort d := by
  set hE := posSemidef_approxPrecondSymmError hM
  set μ : F → ℝ := hE.1.eigenvalues
  let U : Matrix F F ℝ := (IsHermitian.eigenvectorUnitary hE.1 : Matrix F F ℝ)
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self (IsHermitian.eigenvectorUnitary hE.1)
  have hU_ct : (star U)ᴴ * star U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose] using hU_mul
  have hdiag_eq : approxPrecondSymmOp hM =
      (star U)ᴴ * diagonal (fun i ↦ 1 + μ i) * star U := by
    simpa only [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose] using
      approxPrecondSymmOp_eq_spectral hM
  exact eigenvaluesInc_eq_sort_diag_of_unitary (posDef_approxPrecondSymmOp hM).1 (star U) hU_ct
    (fun i ↦ 1 + μ i) hdiag_eq

/-- Every eigenvalue of $S^{-1} M_{\mathcal{F}\mathcal{F}}$ is at least `1`. -/
theorem one_le_approxPrecondEigenvaluesInc
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) (k : Fin (Fintype.card F)) :
    1 ≤ approxPrecondEigenvaluesInc hM k := by
  let d : Fin (Fintype.card F) → ℝ :=
    fun i ↦ 1 + (posSemidef_approxPrecondSymmError hM).1.eigenvalues ((Fintype.equivFin F).symm i)
  have hval : approxPrecondEigenvaluesInc hM k = (d ∘ Tuple.sort d) k :=
    congrFun (eigenvaluesInc_eq_sort_one_add hM) k
  rw [hval]
  dsimp only [Function.comp_apply, d]
  have hnn : 0 ≤ (posSemidef_approxPrecondSymmError hM).1.eigenvalues
      ((Fintype.equivFin F).symm (Tuple.sort d k)) :=
    (posSemidef_approxPrecondSymmError hM).eigenvalues_nonneg _
  linarith

private lemma card_filter_one_add_eigenvalues_eq_one
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    let d : Fin (Fintype.card F) → ℝ :=
      fun i ↦ 1 + (posSemidef_approxPrecondSymmError hM).1.eigenvalues ((Fintype.equivFin F).symm i)
    (Finset.univ.filter fun j : Fin (Fintype.card F) ↦ (d ∘ Tuple.sort d) j = 1).card =
      Fintype.card F - M_AF.rank := by
  classical
  extract_lets d
  set μ : F → ℝ := (posSemidef_approxPrecondSymmError hM).1.eigenvalues
  let eAll : Fin (Fintype.card F) ≃ F := (Tuple.sort d).trans (Fintype.equivFin F).symm
  have hbij : (Finset.univ.filter fun j : Fin (Fintype.card F) ↦ (d ∘ Tuple.sort d) j = 1).card =
      (Finset.univ.filter fun i : F ↦ μ i = 0).card := by
    refine Finset.card_bij (fun j _ ↦ eAll j) ?_ (fun _ _ _ _ h ↦ eAll.injective h) ?_
    · intro j hj
      have hdj : (d ∘ Tuple.sort d) j = 1 := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [Function.comp_apply, d, eAll, Equiv.trans_apply] at hdj ⊢
      linarith
    · intro i hi
      have hμi : μ i = 0 := (Finset.mem_filter.mp hi).2
      dsimp only [μ] at hμi
      refine ⟨eAll.symm i, ?_, eAll.apply_symm_apply i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, d]
      have hidx : (Fintype.equivFin F).symm (Tuple.sort d (eAll.symm i)) = i :=
        eAll.apply_symm_apply i
      rw [hidx, hμi, add_zero]
  rw [hbij, card_approxPrecondSymmError_eigenvalues_eq_zero hM]

/-- The first $|\mathcal{F}| - \mathrm{rank}(M_{\mathcal{A}\mathcal{F}})$ sorted
eigenvalues of $S^{-1} M_{\mathcal{F}\mathcal{F}}$ are identically equal to `1`
(`arXiv:2507.00617`, Section 5). -/
theorem approxPrecondEigenvaluesInc_eq_one_of_lt
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef)
    {k : Fin (Fintype.card F)} (hk : k.1 < Fintype.card F - M_AF.rank) :
    approxPrecondEigenvaluesInc hM k = 1 := by
  classical
  let d : Fin (Fintype.card F) → ℝ :=
    fun i ↦ 1 + (posSemidef_approxPrecondSymmError hM).1.eigenvalues ((Fintype.equivFin F).symm i)
  let σ : Fin (Fintype.card F) ≃ Fin (Fintype.card F) := Tuple.sort d
  have hmono : Monotone (d ∘ σ) := Tuple.monotone_sort d
  let sEq : Finset (Fin (Fintype.card F)) := Finset.univ.filter fun j ↦ (d ∘ σ) j = 1
  have hcard_sEq : sEq.card = Fintype.card F - M_AF.rank :=
    card_filter_one_add_eigenvalues_eq_one hM
  by_contra hne
  have hgt : 1 < approxPrecondEigenvaluesInc hM k :=
    lt_of_le_of_ne (one_le_approxPrecondEigenvaluesInc hM k) (Ne.symm hne)
  have hval : approxPrecondEigenvaluesInc hM k = (d ∘ σ) k :=
    congrFun (eigenvaluesInc_eq_sort_one_add hM) k
  rw [hval] at hgt
  have hsub : sEq ⊆ Finset.univ.filter (fun j : Fin (Fintype.card F) ↦ j.1 < k.1) := by
    intro j hj
    have hdj : (d ∘ σ) j = 1 := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    have hm := hmono (Fin.le_def.mpr (Nat.not_lt.mp hge))
    linarith
  have hle_card := Finset.card_le_card hsub
  have hlt_card : (Finset.univ.filter (fun j : Fin (Fintype.card F) ↦ j.1 < k.1)).card ≤ k.1 := by
    have hmap : (Finset.univ.filter (fun j : Fin (Fintype.card F) ↦ j.1 < k.1)).card ≤
        (Finset.range k.1).card := by
      refine Finset.card_le_card_of_injOn (fun j ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
    simpa only [Finset.card_range] using hmap
  omega

/-- The remaining $\mathrm{rank}(M_{\mathcal{A}\mathcal{F}})$ sorted eigenvalues of
$S^{-1} M_{\mathcal{F}\mathcal{F}}$ are strictly greater than `1` (`arXiv:2507.00617`, Section 5).
-/
theorem one_lt_approxPrecondEigenvaluesInc_of_ge
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef)
    {k : Fin (Fintype.card F)} (hk : Fintype.card F - M_AF.rank ≤ k.1) :
    1 < approxPrecondEigenvaluesInc hM k := by
  classical
  let d : Fin (Fintype.card F) → ℝ :=
    fun i ↦ 1 + (posSemidef_approxPrecondSymmError hM).1.eigenvalues ((Fintype.equivFin F).symm i)
  let σ : Fin (Fintype.card F) ≃ Fin (Fintype.card F) := Tuple.sort d
  have hmono : Monotone (d ∘ σ) := Tuple.monotone_sort d
  let sEq : Finset (Fin (Fintype.card F)) := Finset.univ.filter fun j ↦ (d ∘ σ) j = 1
  have hcard_sEq : sEq.card = Fintype.card F - M_AF.rank :=
    card_filter_one_add_eigenvalues_eq_one hM
  by_contra hle1
  have hkeq : approxPrecondEigenvaluesInc hM k = 1 :=
    le_antisymm (not_lt.mp hle1) (one_le_approxPrecondEigenvaluesInc hM k)
  have hval : approxPrecondEigenvaluesInc hM k = (d ∘ σ) k :=
    congrFun (eigenvaluesInc_eq_sort_one_add hM) k
  rw [hval] at hkeq
  have hsup : Finset.univ.filter (fun j : Fin (Fintype.card F) ↦ j.1 ≤ k.1) ⊆ sEq := by
    intro j hj
    have hm := hmono (Fin.le_def.mpr (Finset.mem_filter.mp hj).2)
    have h1 : 1 ≤ (d ∘ σ) j := by
      rw [← congrFun (eigenvaluesInc_eq_sort_one_add hM) j]
      exact one_le_approxPrecondEigenvaluesInc hM j
    simp only [sEq, Finset.mem_filter, Finset.mem_univ, true_and]
    linarith
  have hle_card := Finset.card_le_card hsup
  have hge_card : k.1 + 1 ≤
      (Finset.univ.filter (fun j : Fin (Fintype.card F) ↦ j.1 ≤ k.1)).card := by
    let f : ℕ → Fin (Fintype.card F) :=
      fun m ↦ ⟨min m k.1, Nat.lt_of_le_of_lt (Nat.min_le_right m k.1) k.2⟩
    have hmap : (Finset.range (k.1 + 1)).card ≤
        (Finset.univ.filter (fun j : Fin (Fintype.card F) ↦ j.1 ≤ k.1)).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro m hm
        have hle : m ≤ k.1 := Nat.lt_succ_iff.mp (by simpa using hm)
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, f,
          Nat.min_eq_left hle]
        exact hle
      · intro m₁ hm₁ m₂ hm₂ h
        have h1 : m₁ ≤ k.1 := Nat.lt_succ_iff.mp (by simpa using hm₁)
        have h2 : m₂ ≤ k.1 := Nat.lt_succ_iff.mp (by simpa using hm₂)
        have hv := congrArg Fin.val h
        simp only [f, Nat.min_eq_left h1, Nat.min_eq_left h2] at hv
        exact hv
    simpa only [Finset.card_range] using hmap
  omega

/-- The characteristic polynomial of $S^{-1} M_{\mathcal{F}\mathcal{F}}$ splits over `ℝ` into
linear factors at `approxPrecondEigenvaluesInc hM k` (`arXiv:2507.00617`, Section 5). -/
theorem charpoly_faceSchurComplement_inv_mul_eq_prod
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    ((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF).charpoly =
      ∏ k : Fin (Fintype.card F),
        (Polynomial.X - Polynomial.C (approxPrecondEigenvaluesInc hM k)) := by
  classical
  set μ : F → ℝ := (posSemidef_approxPrecondSymmError hM).1.eigenvalues
  rw [charpoly_faceSchurComplement_inv_mul hM, charpoly_approxPrecondSymmOp_eq_diagonal hM,
    Matrix.charpoly_diagonal]
  let d : Fin (Fintype.card F) → ℝ := fun i ↦ 1 + μ ((Fintype.equivFin F).symm i)
  let e : Fin (Fintype.card F) ≃ F := (Tuple.sort d).trans (Fintype.equivFin F).symm
  symm
  refine Fintype.prod_equiv e _ _ fun k ↦ ?_
  have hval : approxPrecondEigenvaluesInc hM k = (d ∘ Tuple.sort d) k :=
    congrFun (eigenvaluesInc_eq_sort_one_add hM) k
  rw [hval]
  rfl

/-- Every `approxPrecondEigenvaluesInc hM k` is a root of the characteristic polynomial of
$S^{-1} M_{\mathcal{F}\mathcal{F}}$ (`arXiv:2507.00617`, Section 5). -/
theorem approxPrecondEigenvaluesInc_isRoot_charpoly
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) (k : Fin (Fintype.card F)) :
    ((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF).charpoly.IsRoot
      (approxPrecondEigenvaluesInc hM k) := by
  rw [Polynomial.IsRoot.def, charpoly_faceSchurComplement_inv_mul_eq_prod hM, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- Every sorted eigenvalue `approxPrecondEigenvaluesInc hM k` admits a nonzero eigenvector of the
preconditioned operator $S^{-1} M_{\mathcal{F}\mathcal{F}}$ (`arXiv:2507.00617`, Section 5). -/
theorem exists_eigenvector_faceSchurComplement_inv_mul
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) (k : Fin (Fintype.card F)) :
    ∃ v : F → ℝ, v ≠ 0 ∧
      ((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF) *ᵥ v =
        (approxPrecondEigenvaluesInc hM k) • v := by
  let hH := (posDef_approxPrecondSymmOp hM).1
  let j : F := Fintype.equivOfCardEq (Fintype.card_fin _) k.rev
  have heig : hH.eigenvalues j = approxPrecondEigenvaluesInc hM k := by
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply, ← hH.eigenvaluesInc_def k]
    rfl
  let w : F → ℝ := (hH.eigenvectorBasis j).ofLp
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hH.eigenvectorBasis.orthonormal.ne_zero j
    ext i
    exact congrFun hw0 i
  have hw_eig : approxPrecondSymmOp hM *ᵥ w = approxPrecondEigenvaluesInc hM k • w := by
    rw [← heig]
    exact hH.mulVec_eigenvectorBasis j
  have hFF : M_FF.PosDef := by simpa using hM.toBlocks₁₁
  refine ⟨(CFC.sqrt M_FF)⁻¹ *ᵥ w, mulVec_ne_zero_of_mul_eq_one (cfc_sqrt_mul_inv hFF) hw_ne, ?_⟩
  · have hsim := sqrt_mul_precondOp_mul_inv hM
    have hconj : ((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF) * (CFC.sqrt M_FF)⁻¹ =
        (CFC.sqrt M_FF)⁻¹ * approxPrecondSymmOp hM := by
      calc ((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF) * (CFC.sqrt M_FF)⁻¹
          = (1 : Matrix F F ℝ) *
              (((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF) * (CFC.sqrt M_FF)⁻¹) :=
              (Matrix.one_mul _).symm
        _ = ((CFC.sqrt M_FF)⁻¹ * CFC.sqrt M_FF) *
              (((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF) * (CFC.sqrt M_FF)⁻¹) := by
              rw [inv_cfc_sqrt_mul hFF]
        _ = (CFC.sqrt M_FF)⁻¹ *
              (CFC.sqrt M_FF * ((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF) *
                (CFC.sqrt M_FF)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt M_FF)⁻¹ * approxPrecondSymmOp hM := by rw [hsim]
    calc ((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF) *ᵥ ((CFC.sqrt M_FF)⁻¹ *ᵥ w)
        = (((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF) * (CFC.sqrt M_FF)⁻¹) *ᵥ w :=
            Matrix.mulVec_mulVec _ _ _
      _ = ((CFC.sqrt M_FF)⁻¹ * approxPrecondSymmOp hM) *ᵥ w := by rw [hconj]
      _ = (CFC.sqrt M_FF)⁻¹ *ᵥ (approxPrecondSymmOp hM *ᵥ w) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = (CFC.sqrt M_FF)⁻¹ *ᵥ (approxPrecondEigenvaluesInc hM k • w) := by rw [hw_eig]
      _ = approxPrecondEigenvaluesInc hM k • ((CFC.sqrt M_FF)⁻¹ *ᵥ w) :=
            Matrix.mulVec_smul _ _ _

/-- Combined eigenvalue clustering theorem for approximate preconditioning in face
(`arXiv:2507.00617`, Section 5): with $r = \mathrm{rank}(M_{\mathcal{A}\mathcal{F}})$,
$$1 = \lambda_0 = \dots = \lambda_{|\mathcal{F}| - r - 1} < \lambda_{|\mathcal{F}| - r}
\le \dots \le \lambda_{|\mathcal{F}| - 1}.$$ -/
theorem approxPrecondEigenvaluesInc_cluster
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    Monotone (approxPrecondEigenvaluesInc hM) ∧
      (∀ k : Fin (Fintype.card F), k.1 < Fintype.card F - M_AF.rank →
        approxPrecondEigenvaluesInc hM k = 1) ∧
      (∀ k : Fin (Fintype.card F), Fintype.card F - M_AF.rank ≤ k.1 →
        1 < approxPrecondEigenvaluesInc hM k) :=
  ⟨approxPrecondEigenvaluesInc_mono hM,
   fun _ hk ↦ approxPrecondEigenvaluesInc_eq_one_of_lt hM hk,
   fun _ hk ↦ one_lt_approxPrecondEigenvaluesInc_of_ge hM hk⟩

/-- When the active–free coupling block `M_AF` vanishes (exact preconditioning in face), every
eigenvalue of $S^{-1} M_{\mathcal{F}\mathcal{F}}$ equals `1` (`arXiv:2507.00617`, Section 5). -/
theorem approxPrecondEigenvaluesInc_eq_one_of_activeFree_zero
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) (hAF : M_AF = 0)
    (k : Fin (Fintype.card F)) :
    approxPrecondEigenvaluesInc hM k = 1 := by
  refine approxPrecondEigenvaluesInc_eq_one_of_lt hM ?_
  rw [hAF, Matrix.rank_zero, Nat.sub_zero]
  exact k.2

/-- Exact preconditioning in face $M_{\mathcal{F}\mathcal{F}}^{-1} M_{\mathcal{F}\mathcal{F}}$
has characteristic polynomial $(X - 1)^{|\mathcal{F}|}$ (`arXiv:2507.00617`, Section 5). -/
theorem charpoly_exactPrecondInFace_mul
    {M_FF : Matrix F F ℝ} (hFF : M_FF.PosDef) :
    (M_FF⁻¹ * M_FF).charpoly = (Polynomial.X - 1) ^ Fintype.card F := by
  rw [Matrix.nonsing_inv_mul M_FF ((Matrix.isUnit_iff_isUnit_det M_FF).mp hFF.isUnit),
    Matrix.charpoly_one]

/-- Every eigenvalue of exact preconditioning in face
$M_{\mathcal{F}\mathcal{F}}^{-1} M_{\mathcal{F}\mathcal{F}}$ is equal to `1`
(`arXiv:2507.00617`, Section 5). -/
theorem eigenvaluesInc_exactPrecondInFace_mul
    {M_FF : Matrix F F ℝ} (hFF : M_FF.PosDef) (k : Fin (Fintype.card F)) :
    (show (M_FF⁻¹ * M_FF).IsHermitian from by
      rw [Matrix.nonsing_inv_mul M_FF ((Matrix.isUnit_iff_isUnit_det M_FF).mp hFF.isUnit)]
      exact Matrix.isHermitian_one).eigenvaluesInc k = 1 := by
  have h1 : M_FF⁻¹ * M_FF = 1 :=
    Matrix.nonsing_inv_mul M_FF ((Matrix.isUnit_iff_isUnit_det M_FF).mp hFF.isUnit)
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr h1
    (show (M_FF⁻¹ * M_FF).IsHermitian from by rw [h1]; exact Matrix.isHermitian_one)
    Matrix.isHermitian_one
  rw [congrFun hcongr k]
  have hdiag : (1 : Matrix F F ℝ) = (1 : Matrix F F ℝ)ᴴ * diagonal (fun _ : F ↦ (1 : ℝ)) * 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | hne
    · simp
    · simp [hne]
  have hsort := eigenvaluesInc_eq_sort_diag_of_unitary Matrix.isHermitian_one
    (1 : Matrix F F ℝ) (by simp) (fun _ : F ↦ (1 : ℝ)) hdiag
  exact congrFun hsort k

attribute [local instance] instFintypeFreeIdx instFintypeActiveIdx

/-- Original-coordinate specialization of `approxPrecondEigenvaluesInc_cluster` to the free/active
block partition of a positive definite matrix `M` at `x ∈ boxSet l u` (`arXiv:2507.00617`,
Section 5). -/
theorem approxPrecondEigenvaluesInc_cluster_blocks
    {ι : Type*} [Fintype ι] [DecidableEq ι] {l u x : ι → ℝ} (hx : x ∈ boxSet l u)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    Monotone (approxPrecondEigenvaluesInc (posDef_fromBlocks_freeActive hx hM)) ∧
      (∀ k : Fin (Fintype.card (FreeIdx l u x)),
        k.1 < Fintype.card (FreeIdx l u x) - (activeFreeBlock l u x M).rank →
        approxPrecondEigenvaluesInc (posDef_fromBlocks_freeActive hx hM) k = 1) ∧
      (∀ k : Fin (Fintype.card (FreeIdx l u x)),
        Fintype.card (FreeIdx l u x) - (activeFreeBlock l u x M).rank ≤ k.1 →
        1 < approxPrecondEigenvaluesInc (posDef_fromBlocks_freeActive hx hM) k) :=
  approxPrecondEigenvaluesInc_cluster (posDef_fromBlocks_freeActive hx hM)

end EigenvalueClustering

section FullOperatorBridge

variable {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A]

private lemma charpoly_fromBlocks_zero₂₁_zero₂₂
    (B₁₁ : Matrix F F ℝ) (B₁₂ : Matrix F A ℝ) :
    (fromBlocks B₁₁ B₁₂ (0 : Matrix A F ℝ) (0 : Matrix A A ℝ)).charpoly =
      B₁₁.charpoly * Polynomial.X ^ Fintype.card A := by
  have hcm : (fromBlocks B₁₁ B₁₂ (0 : Matrix A F ℝ) (0 : Matrix A A ℝ)).charmatrix =
      fromBlocks B₁₁.charmatrix (-B₁₂.map Polynomial.C) 0
        (Matrix.scalar A Polynomial.X) := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [Matrix.charpoly, hcm, Matrix.det_fromBlocks_zero₂₁, ← Matrix.charpoly]
  have h0 : (Matrix.scalar A (Polynomial.X : Polynomial ℝ)).det =
      (Polynomial.X : Polynomial ℝ) ^ Fintype.card A := by
    rw [show Matrix.scalar A (Polynomial.X : Polynomial ℝ) =
        Matrix.diagonal fun _ : A ↦ (Polynomial.X : Polynomial ℝ) from
      Matrix.ext fun i j ↦ by simp [Matrix.scalar_apply, Matrix.diagonal_apply]]
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  rw [h0]

private lemma isRoot_charpoly_of_mulVec_eq_smul
    {M : Matrix F F ℝ} {μ : ℝ} {v : F → ℝ} (hv : v ≠ 0) (hmul : M *ᵥ v = μ • v) :
    M.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot.def, Matrix.charpoly]
  have hdet : (μ • (1 : Matrix F F ℝ) - M).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul, sub_self]
  have heval : Polynomial.eval μ M.charmatrix.det =
      (M.charmatrix.map (Polynomial.eval μ)).det :=
    (Polynomial.evalRingHom μ).map_det M.charmatrix
  have hmap : M.charmatrix.map (Polynomial.eval μ) = μ • (1 : Matrix F F ℝ) - M := by
    ext i j
    rcases eq_or_ne i j with rfl | hne
    · simp [Matrix.charmatrix, Matrix.scalar_apply]
    · simp [Matrix.charmatrix, Matrix.scalar_apply, hne]
  rw [heval, hmap, hdet]

private lemma reindex_mulVec_comp_symm {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (B : Matrix α α ℝ) (w : α → ℝ) :
    Matrix.reindex e e B *ᵥ (w ∘ e.symm) = (B *ᵥ w) ∘ e.symm := by
  ext i
  simp only [Matrix.reindex_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Equiv.sum_comp e.symm fun j ↦ B (e.symm i) j * w j

private lemma reindex_symm_mulVec_comp {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℝ) (v : β → ℝ) :
    Matrix.reindex e.symm e.symm M *ᵥ (v ∘ e) = (M *ᵥ v) ∘ e := by
  ext s
  simp only [Matrix.reindex_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Function.comp_apply, Equiv.symm_symm]
  exact Equiv.sum_comp e fun i ↦ M (e s) i * v i

/-- Characteristic polynomial factorization of the block preconditioned operator
$M_{\mathrm{blk}}^{-1} A_{\mathrm{blk}}$ (`arXiv:2507.00617`, Section 5, Theorem 5.2,
`eq:precondop`):
$\chi_{M_{\mathrm{blk}}^{-1} A_{\mathrm{blk}}}(X) = \chi_{S^{-1} A_{\mathcal{F}\mathcal{F}}}(X)
\cdot X^{|\mathcal{A}|}$. -/
theorem charpoly_approxPrecondBlockMat_mul_fromBlocks
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ) :
    (approxPrecondBlockMat A_FF A_FA A_AF A_AA * fromBlocks A_FF A_FA A_AF A_AA).charpoly =
      ((faceSchurComplement A_FF A_FA A_AF A_AA)⁻¹ * A_FF).charpoly *
        Polynomial.X ^ Fintype.card A := by
  rw [approxPrecondBlockMat_mul_fromBlocks]
  exact charpoly_fromBlocks_zero₂₁_zero₂₂ _ _

attribute [local instance] instFintypeFreeIdx instFintypeActiveIdx

/-- Characteristic polynomial factorization of the full `n × n` preconditioned operator
$M^{-1} A$ in original coordinates (`arXiv:2507.00617`, Section 5, Theorem 5.2,
`eq:precondop`):
$\chi_{M^{-1} A}(X) = \chi_{S^{-1} A_{\mathcal{F}\mathcal{F}}}(X) \cdot X^{|\mathcal{A}|}$. -/
theorem charpoly_approxPrecondMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (A : Matrix ι ι ℝ) :
    (approxPrecondMatrix hx A * A).charpoly =
      ((faceSchurComplement (freeFreeBlock l u x A) (freeActiveBlock l u x A)
        (activeFreeBlock l u x A) (activeActiveBlock l u x A))⁻¹ *
          freeFreeBlock l u x A).charpoly *
        Polynomial.X ^ Fintype.card (ActiveIdx l u x) := by
  have hre : (approxPrecondMatrix hx A * A).charpoly =
      (Matrix.reindex (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm
        (approxPrecondMatrix hx A * A)).charpoly :=
    (Matrix.charpoly_reindex (freeActiveEquiv hx).symm _).symm
  rw [hre, reindex_symm_approxPrecondMatrix_mul hx A]
  exact charpoly_fromBlocks_zero₂₁_zero₂₂ _ _

/-- Any eigenvector of the full block preconditioned operator
$M_{\mathrm{blk}}^{-1} A_{\mathrm{blk}}$ with nonzero eigenvalue `μ ≠ 0` vanishes identically on
the active block `Sum.inr` (`arXiv:2507.00617`, Section 5, Theorem 5.2). -/
theorem comp_inr_eq_zero_of_approxPrecondBlockMat_mul_eq_smul
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    {μ : ℝ} (hμ : μ ≠ 0) {v : F ⊕ A → ℝ}
    (hv : (approxPrecondBlockMat A_FF A_FA A_AF A_AA *
      fromBlocks A_FF A_FA A_AF A_AA) *ᵥ v = μ • v) :
    v ∘ Sum.inr = 0 := by
  rw [approxPrecondBlockMat_mul_fromBlocks] at hv
  ext j
  have hj := congrFun hv (Sum.inr j)
  simp only [fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inr,
    Pi.smul_apply, smul_eq_mul] at hj
  exact (mul_eq_zero.mp hj.symm).resolve_left hμ

/-- Nonzero-eigenvalue correspondence between the full block preconditioned operator
$M_{\mathrm{blk}}^{-1} A_{\mathrm{blk}}$ and the reduced free-space operator
$S^{-1} A_{\mathcal{F}\mathcal{F}}$ (`arXiv:2507.00617`, Section 5, Theorem 5.2). -/
theorem nonzero_eigenvalue_approxPrecondBlockMat_mul_iff
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ)
    {μ : ℝ} (hμ : μ ≠ 0) :
    (∃ v : F ⊕ A → ℝ, v ≠ 0 ∧
      (approxPrecondBlockMat A_FF A_FA A_AF A_AA *
        fromBlocks A_FF A_FA A_AF A_AA) *ᵥ v = μ • v) ↔
    (∃ vF : F → ℝ, vF ≠ 0 ∧
      ((faceSchurComplement A_FF A_FA A_AF A_AA)⁻¹ * A_FF) *ᵥ vF = μ • vF) := by
  constructor
  · rintro ⟨v, hv0, hv⟩
    have hinr : v ∘ Sum.inr = 0 := comp_inr_eq_zero_of_approxPrecondBlockMat_mul_eq_smul hμ hv
    have hvF0 : v ∘ Sum.inl ≠ 0 := fun h0 ↦ hv0 <| by
      ext (i | j)
      · exact congrFun h0 i
      · exact congrFun hinr j
    refine ⟨v ∘ Sum.inl, hvF0, ?_⟩
    rw [approxPrecondBlockMat_mul_fromBlocks, fromBlocks_mulVec, hinr, Matrix.mulVec_zero,
      add_zero] at hv
    ext i
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hv (Sum.inl i)
  · rintro ⟨vF, hvF0, hvF⟩
    refine ⟨Sum.elim vF 0, fun h0 ↦ hvF0 (funext fun i ↦ congrFun h0 (Sum.inl i)), ?_⟩
    rw [approxPrecondBlockMat_mul_fromBlocks, fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_zero, add_zero,
      Matrix.zero_mulVec, hvF]
    ext (i | j) <;> simp

/-- Every `approxPrecondEigenvaluesInc hA k` is an eigenvalue of the full block preconditioned
operator $M_{\mathrm{blk}}^{-1} A_{\mathrm{blk}}$ with an explicit nonzero eigenvector
vanishing on `Sum.inr` (`arXiv:2507.00617`, Section 5, Theorem 5.2). -/
theorem exists_eigenvector_approxPrecondBlockMat_mul
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) (k : Fin (Fintype.card F)) :
    ∃ v : F ⊕ A → ℝ, v ≠ 0 ∧ v ∘ Sum.inr = 0 ∧
      (approxPrecondBlockMat A_FF A_FA A_AF A_AA *
        fromBlocks A_FF A_FA A_AF A_AA) *ᵥ v = approxPrecondEigenvaluesInc hA k • v := by
  obtain ⟨vF, hvF0, hvF⟩ := exists_eigenvector_faceSchurComplement_inv_mul hA k
  refine ⟨Sum.elim vF 0, fun h0 ↦ hvF0 (funext fun i ↦ congrFun h0 (Sum.inl i)), rfl, ?_⟩
  rw [approxPrecondBlockMat_mul_fromBlocks, fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_zero, add_zero,
    Matrix.zero_mulVec, hvF]
  ext (i | j) <;> simp

/-- Every `approxPrecondEigenvaluesInc (posDef_fromBlocks_freeActive hx hA) k` is an eigenvalue of
the full `n × n` original-coordinate preconditioned operator $M^{-1} A$ with an explicit
nonzero eigenvector vanishing on `activeSet l u x` (`arXiv:2507.00617`, Section 5, Theorem 5.2).
-/
theorem exists_eigenvector_approxPrecondMatrix_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι] {l u x : ι → ℝ} (hx : x ∈ boxSet l u)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (k : Fin (Fintype.card (FreeIdx l u x))) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ (∀ i ∈ activeSet l u x, v i = 0) ∧
      (approxPrecondMatrix hx A * A) *ᵥ v =
        approxPrecondEigenvaluesInc (posDef_fromBlocks_freeActive hx hA) k • v := by
  obtain ⟨v_blk, hv0, hinr, hv_eig⟩ :=
    exists_eigenvector_approxPrecondBlockMat_mul (posDef_fromBlocks_freeActive hx hA) k
  let e := freeActiveEquiv hx
  refine ⟨v_blk ∘ e.symm, fun h0 ↦ hv0 (funext fun s ↦ by simpa [e] using congrFun h0 (e s)),
    ?_, ?_⟩
  · intro i hi
    rw [Function.comp_apply, show e.symm i = Sum.inr ⟨i, hi⟩ from
      freeActiveEquiv_symm_of_mem_activeSet hx hi]
    exact congrFun hinr ⟨i, hi⟩
  · rw [approxPrecondMatrix_mul_eq_reindex hx A, reindex_mulVec_comp_symm,
      ← approxPrecondBlockMat_mul_fromBlocks, hv_eig]
    rfl

/-- Complete characterization of nonzero eigenvalues of the full `n × n` preconditioned operator
$M^{-1} A$ as precisely the sorted eigenvalues `approxPrecondEigenvaluesInc` of
$S^{-1} A_{\mathcal{F}\mathcal{F}}$ (`arXiv:2507.00617`, Section 5, Theorem 5.2). -/
theorem nonzero_eigenvalue_approxPrecondMatrix_mul_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] {l u x : ι → ℝ} (hx : x ∈ boxSet l u)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {μ : ℝ} (hμ : μ ≠ 0) :
    (∃ v : ι → ℝ, v ≠ 0 ∧ (approxPrecondMatrix hx A * A) *ᵥ v = μ • v) ↔
      ∃ k : Fin (Fintype.card (FreeIdx l u x)),
        μ = approxPrecondEigenvaluesInc (posDef_fromBlocks_freeActive hx hA) k := by
  let hBlk := posDef_fromBlocks_freeActive hx hA
  constructor
  · rintro ⟨v, hv0, hv⟩
    let e := freeActiveEquiv hx
    have hblk_eig : (approxPrecondBlockMat (freeFreeBlock l u x A) (freeActiveBlock l u x A)
        (activeFreeBlock l u x A) (activeActiveBlock l u x A) *
        fromBlocks (freeFreeBlock l u x A) (freeActiveBlock l u x A)
          (activeFreeBlock l u x A) (activeActiveBlock l u x A)) *ᵥ (v ∘ e) =
        μ • (v ∘ e) := by
      rw [approxPrecondBlockMat_mul_fromBlocks, ← reindex_symm_approxPrecondMatrix_mul hx A,
        reindex_symm_mulVec_comp, hv]
      rfl
    have hve0 : v ∘ e ≠ 0 :=
      fun h0 ↦ hv0 (funext fun i ↦ by simpa [e] using congrFun h0 (e.symm i))
    obtain ⟨vF, hvF0, hvF⟩ :=
      (nonzero_eigenvalue_approxPrecondBlockMat_mul_iff _ _ _ _ hμ).mp ⟨v ∘ e, hve0, hblk_eig⟩
    have hroot : ((faceSchurComplement (freeFreeBlock l u x A) (freeActiveBlock l u x A)
        (activeFreeBlock l u x A) (activeActiveBlock l u x A))⁻¹ *
          freeFreeBlock l u x A).charpoly.IsRoot μ :=
      isRoot_charpoly_of_mulVec_eq_smul hvF0 hvF
    rw [Polynomial.IsRoot.def, charpoly_faceSchurComplement_inv_mul_eq_prod hBlk,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
    obtain ⟨k, _, hk⟩ := hroot
    exact ⟨k, sub_eq_zero.mp (by simpa [Polynomial.eval_sub] using hk)⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨v, hv0, _, hv⟩ := exists_eigenvector_approxPrecondMatrix_mul hx hA k
    exact ⟨v, hv0, hv⟩

end FullOperatorBridge

section EffectiveConditioning

variable {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A]

/-- Effective spectral condition number $\kappa_{\mathrm{eff}}(M^{-1} A) =
\lambda_{|F|-1} / \lambda_0$ of the preconditioned free-space operator
(`arXiv:2507.00617`, Section 5). -/
@[expose] noncomputable def effectiveCondNumber
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) [Nonempty F] : ℝ :=
  approxPrecondEigenvaluesInc hA
      ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
    approxPrecondEigenvaluesInc hA ⟨0, Fintype.card_pos⟩

theorem effectiveCondNumber_def
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) [Nonempty F] :
    effectiveCondNumber hA =
      approxPrecondEigenvaluesInc hA
          ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        approxPrecondEigenvaluesInc hA ⟨0, Fintype.card_pos⟩ := rfl

attribute [local instance] instFintypeFreeIdx instFintypeActiveIdx

/-- Original-coordinate effective spectral condition number of the approximate preconditioner in
face at `x ∈ boxSet l u` (`arXiv:2507.00617`, Section 5). -/
@[expose] noncomputable def effectiveCondNumberBlocks
    {ι : Type*} [Fintype ι] [DecidableEq ι] {l u x : ι → ℝ} (hx : x ∈ boxSet l u)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) [Nonempty (FreeIdx l u x)] : ℝ :=
  effectiveCondNumber (posDef_fromBlocks_freeActive hx hA)

theorem effectiveCondNumberBlocks_def
    {ι : Type*} [Fintype ι] [DecidableEq ι] {l u x : ι → ℝ} (hx : x ∈ boxSet l u)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) [Nonempty (FreeIdx l u x)] :
    effectiveCondNumberBlocks hx hA =
      effectiveCondNumber (posDef_fromBlocks_freeActive hx hA) := rfl

/-- Since `1 ≤ λ_0`, the effective condition number is always bounded above by the largest
eigenvalue `λ_{|F|-1}`. -/
theorem effectiveCondNumber_le_max_eigenvalue
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) [Nonempty F] :
    effectiveCondNumber hA ≤
      approxPrecondEigenvaluesInc hA
        ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have h0 : 1 ≤ approxPrecondEigenvaluesInc hA ⟨0, Fintype.card_pos⟩ :=
    one_le_approxPrecondEigenvaluesInc hA ⟨0, Fintype.card_pos⟩
  have hmax : 0 ≤ approxPrecondEigenvaluesInc hA
      ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    (zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_approxPrecondEigenvaluesInc hA _)
  exact div_le_self hmax h0

/-- When `A_AF` has a nontrivial kernel (`∃ vF ≠ 0, A_AF *ᵥ vF = 0`), we have
`A_AF.rank < Fintype.card F`, so `λ_0 = 1` and `effectiveCondNumber hA = λ_{|F|-1}`. -/
theorem effectiveCondNumber_eq_max_eigenvalue_of_ker_nontrivial
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) [Nonempty F]
    (hker : ∃ vF : F → ℝ, vF ≠ 0 ∧ A_AF *ᵥ vF = 0) :
    effectiveCondNumber hA =
      approxPrecondEigenvaluesInc hA
        ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  obtain ⟨vF, hvF0, hvF⟩ := hker
  have hker_ne : LinearMap.ker A_AF.mulVecLin ≠ ⊥ := fun hbot ↦ hvF0 <| by
    have hmem : vF ∈ LinearMap.ker A_AF.mulVecLin := hvF
    rwa [hbot, Submodule.mem_bot] at hmem
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker A_AF.mulVecLin) :=
    Nat.pos_of_ne_zero fun h0 ↦ hker_ne (Submodule.finrank_eq_zero.mp h0)
  have hsum := LinearMap.finrank_range_add_finrank_ker A_AF.mulVecLin
  rw [finrank_range_mulVecLin_eq_rank, Module.finrank_pi ℝ] at hsum
  have hrk_lt : A_AF.rank < Fintype.card F := by omega
  have h0 : approxPrecondEigenvaluesInc hA ⟨0, Fintype.card_pos⟩ = 1 :=
    approxPrecondEigenvaluesInc_eq_one_of_lt hA (k := ⟨0, Fintype.card_pos⟩)
      (Nat.sub_pos_of_lt hrk_lt)
  rw [effectiveCondNumber_def, h0, div_one]

/-- The effective condition number `effectiveCondNumber hA` equals the Euclidean condition number
`(approxPrecondSymmOp hA).l2CondNumber` of the symmetric similarity operator. -/
theorem effectiveCondNumber_eq_l2CondNumber_symmOp
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) [Nonempty F] :
    effectiveCondNumber hA = (approxPrecondSymmOp hA).l2CondNumber := by
  have hP := posDef_approxPrecondSymmOp hA
  let hH := hP.1
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card F))
  let idx0 : Fin (Fintype.card F) := ⟨0, Fintype.card_pos⟩
  let idxMax : Fin (Fintype.card F) :=
    ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have heig_val : ∀ k : Fin (Fintype.card F),
      hH.eigenvalues (e k.rev) = approxPrecondEigenvaluesInc hA k := fun k ↦ by
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
    rfl
  have hspec := hH.spectrum_real_eq_range_eigenvalues
  have hmin : IsLeast (spectrum ℝ (approxPrecondSymmOp hA))
      (approxPrecondEigenvaluesInc hA idx0) := by
    rw [hspec]
    refine ⟨⟨e idx0.rev, heig_val idx0⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    let k : Fin (Fintype.card F) := (e.symm i).rev
    rw [← show e k.rev = i by simp [k], heig_val k]
    exact approxPrecondEigenvaluesInc_mono hA (Fin.zero_le k)
  have hmax : IsGreatest (spectrum ℝ (approxPrecondSymmOp hA))
      (approxPrecondEigenvaluesInc hA idxMax) := by
    rw [hspec]
    refine ⟨⟨e idxMax.rev, heig_val idxMax⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    let k : Fin (Fintype.card F) := (e.symm i).rev
    rw [← show e k.rev = i by simp [k], heig_val k]
    exact approxPrecondEigenvaluesInc_mono hA (Fin.le_def.mpr (by dsimp [idxMax]; omega))
  exact (hP.l2CondNumber_eq_div_of_isLeast_isGreatest hmin hmax).symm

private lemma symmOp_inv_eq_sqrt_conj
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    (approxPrecondSymmOp hA)⁻¹ =
      CFC.sqrt A_FF * (A_FF⁻¹ * faceSchurComplement A_FF A_FA A_AF A_AA) * (CFC.sqrt A_FF)⁻¹ := by
  have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
  have hS : (faceSchurComplement A_FF A_FA A_AF A_AA).PosDef := posDef_faceSchurComplement hA
  let RF := CFC.sqrt A_FF
  let RFinv := (CFC.sqrt A_FF)⁻¹
  let S := faceSchurComplement A_FF A_FA A_AF A_AA
  have hFF_mul : A_FF * A_FF⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A_FF ((Matrix.isUnit_iff_isUnit_det A_FF).mp hFF.isUnit)
  have hS_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  refine Matrix.inv_eq_right_inv ?_
  rw [← sqrt_mul_precondOp_mul_inv hA]
  calc RF * (S⁻¹ * A_FF) * RFinv * (RF * (A_FF⁻¹ * S) * RFinv)
      = RF * (S⁻¹ * A_FF) * (RFinv * RF) * (A_FF⁻¹ * S) * RFinv := by
          simp only [Matrix.mul_assoc]
    _ = RF * (S⁻¹ * (A_FF * A_FF⁻¹) * S) * RFinv := by
          rw [inv_cfc_sqrt_mul hFF, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = RF * RFinv := by
          rw [hFF_mul, Matrix.mul_one, hS_mul, Matrix.mul_one]
    _ = 1 := cfc_sqrt_mul_inv hFF

private lemma mulVec_dotProduct_eq {I : Type*} [Fintype I]
    (M : Matrix I I ℝ) (a b : I → ℝ) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma rayleigh_faceSchurComplement_eq_rayleighQuotient_symmOp
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) (vF : F → ℝ) :
    (vF ⬝ᵥ (A_FF *ᵥ vF)) /
        (vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF)) =
      Matrix.rayleighQuotient (approxPrecondSymmOp hA)
        ((CFC.sqrt (approxPrecondSymmOp hA))⁻¹ *ᵥ (CFC.sqrt A_FF *ᵥ vF)) := by
  have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
  have hP := posDef_approxPrecondSymmOp hA
  let P := approxPrecondSymmOp hA
  let RP := CFC.sqrt P
  let RPinv := (CFC.sqrt P)⁻¹
  let RF := CFC.sqrt A_FF
  let RFinv := (CFC.sqrt A_FF)⁻¹
  let S := faceSchurComplement A_FF A_FA A_AF A_AA
  let y := RF *ᵥ vF
  let u := RPinv *ᵥ y
  have hRF_symm : RF.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A_FF)).isHermitian.isSymm
  have hF_sq : RFᵀ * RF = A_FF := by
    rw [hRF_symm.eq, CFC.sqrt_mul_sqrt_self A_FF hFF.posSemidef.nonneg]
  have hnum : u ⬝ᵥ (P *ᵥ u) = vF ⬝ᵥ (A_FF *ᵥ vF) := by
    have hP_conj : RPinvᵀ * P * RPinv = 1 := by
      rw [(isSymm_inv_cfc_sqrt hP).eq, ← CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
      calc RPinv * (RP * RP) * RPinv
          = (RPinv * RP) * (RP * RPinv) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [inv_cfc_sqrt_mul hP, cfc_sqrt_mul_inv hP, Matrix.mul_one]
    calc u ⬝ᵥ (P *ᵥ u)
        = y ⬝ᵥ ((RPinvᵀ * P * RPinv) *ᵥ y) := by
          rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = y ⬝ᵥ y := by rw [hP_conj, Matrix.one_mulVec]
      _ = vF ⬝ᵥ ((RFᵀ * RF) *ᵥ vF) := by
          rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
      _ = vF ⬝ᵥ (A_FF *ᵥ vF) := by rw [hF_sq]
  have hden : u ⬝ᵥ u = vF ⬝ᵥ (S *ᵥ vF) := by
    have hPinv_sq : RPinvᵀ * RPinv = P⁻¹ := by
      rw [(isSymm_inv_cfc_sqrt hP).eq, inv_cfc_sqrt_mul_inv_cfc_sqrt hP]
    have hFF_mul : A_FF * A_FF⁻¹ = 1 :=
      Matrix.mul_nonsing_inv A_FF ((Matrix.isUnit_iff_isUnit_det A_FF).mp hFF.isUnit)
    calc u ⬝ᵥ u
        = y ⬝ᵥ ((RPinvᵀ * RPinv) *ᵥ y) := by
          rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ ((RF * (A_FF⁻¹ * S) * RFinv) *ᵥ (RF *ᵥ vF)) := by
          rw [hPinv_sq, symmOp_inv_eq_sqrt_conj hA]
      _ = vF ⬝ᵥ ((RFᵀ * RF * (A_FF⁻¹ * S) * (RFinv * RF)) *ᵥ vF) := by
          rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_assoc]
      _ = vF ⬝ᵥ (S *ᵥ vF) := by
          rw [inv_cfc_sqrt_mul hFF, Matrix.mul_one, hF_sq, ← Matrix.mul_assoc A_FF A_FF⁻¹ S,
            hFF_mul, Matrix.one_mul]
  rw [Matrix.rayleighQuotient_def, hnum, hden]

/-- Two-sided Rayleigh-quotient spectral bounds for `(vF ⬝ᵥ A_FF *ᵥ vF) / (vF ⬝ᵥ S *ᵥ vF)`
(`arXiv:2507.00617`, Section 5). -/
theorem rayleigh_faceSchurComplement_bounds_by_eig
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) [Nonempty F]
    {vF : F → ℝ} (hvF : vF ≠ 0) :
    approxPrecondEigenvaluesInc hA ⟨0, Fintype.card_pos⟩ ≤
        (vF ⬝ᵥ (A_FF *ᵥ vF)) /
          (vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF)) ∧
      (vF ⬝ᵥ (A_FF *ᵥ vF)) /
          (vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF)) ≤
        approxPrecondEigenvaluesInc hA
          ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
  have hP := posDef_approxPrecondSymmOp hA
  have hy0 : CFC.sqrt A_FF *ᵥ vF ≠ 0 :=
    mulVec_ne_zero_of_mul_eq_one (inv_cfc_sqrt_mul hFF) hvF
  have hu0 : (CFC.sqrt (approxPrecondSymmOp hA))⁻¹ *ᵥ (CFC.sqrt A_FF *ᵥ vF) ≠ 0 :=
    mulVec_ne_zero_of_mul_eq_one (cfc_sqrt_mul_inv hP) hy0
  rw [rayleigh_faceSchurComplement_eq_rayleighQuotient_symmOp hA vF]
  exact ⟨hP.1.eigenvaluesInc_zero_le_rayleighQuotient hu0,
    hP.1.rayleighQuotient_le_eigenvaluesInc_last hu0⟩

/-- Attainment of the maximal eigenvalue `λ_{|F|-1}` by the Rayleigh quotient
`(vF ⬝ᵥ A_FF *ᵥ vF) / (vF ⬝ᵥ S *ᵥ vF)` (`arXiv:2507.00617`, Section 5). -/
theorem exists_rayleigh_faceSchurComplement_eq_max_eig
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) [Nonempty F] :
    ∃ vF : F → ℝ, vF ≠ 0 ∧
      (vF ⬝ᵥ (A_FF *ᵥ vF)) /
          (vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF)) =
        approxPrecondEigenvaluesInc hA
          ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
  have hP := posDef_approxPrecondSymmOp hA
  let hH := hP.1
  let kMax : Fin (Fintype.card F) :=
    ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let j : F := Fintype.equivOfCardEq (Fintype.card_fin _) kMax.rev
  let w : F → ℝ := (hH.eigenvectorBasis j).ofLp
  have hw0 : w ≠ 0 := fun h0 ↦
    hH.eigenvectorBasis.orthonormal.ne_zero j (by ext i; exact congrFun h0 i)
  have heig : hH.eigenvalues j = approxPrecondEigenvaluesInc hA kMax := by
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
    rfl
  have hw_eig : approxPrecondSymmOp hA *ᵥ w = approxPrecondEigenvaluesInc hA kMax • w := by
    rw [← heig]
    exact hH.mulVec_eigenvectorBasis j
  let vF : F → ℝ := (CFC.sqrt A_FF)⁻¹ *ᵥ (CFC.sqrt (approxPrecondSymmOp hA) *ᵥ w)
  have hRFw0 : CFC.sqrt (approxPrecondSymmOp hA) *ᵥ w ≠ 0 :=
    mulVec_ne_zero_of_mul_eq_one (inv_cfc_sqrt_mul hP) hw0
  have hvF0 : vF ≠ 0 := mulVec_ne_zero_of_mul_eq_one (cfc_sqrt_mul_inv hFF) hRFw0
  have hu_eq : (CFC.sqrt (approxPrecondSymmOp hA))⁻¹ *ᵥ (CFC.sqrt A_FF *ᵥ vF) = w := by
    simp only [vF, Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc (CFC.sqrt A_FF), cfc_sqrt_mul_inv hFF, Matrix.one_mul,
      inv_cfc_sqrt_mul hP, Matrix.one_mulVec]
  refine ⟨vF, hvF0, ?_⟩
  rw [rayleigh_faceSchurComplement_eq_rayleighQuotient_symmOp hA vF, hu_eq,
    Matrix.rayleighQuotient_def, hw_eig, dotProduct_smul, smul_eq_mul]
  have hw_dot : w ⬝ᵥ w ≠ 0 := fun h0 ↦ hw0 <| funext fun i ↦
    mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_self_nonneg (w k)).mp h0 i (Finset.mem_univ i))
  exact mul_div_cancel_right₀ _ hw_dot

end EffectiveConditioning

section NonVacuityWitness

/-- Concrete non-vacuity witness on `Fin 2 ⊕ Fin 1`: for the `3 × 3` symmetric positive definite
tridiagonal matrix with $M_{\mathcal{F}\mathcal{F}} = \begin{pmatrix} 2 & -1 \\ -1 & 2
\end{pmatrix}$, $M_{\mathcal{F}\mathcal{A}} = \begin{pmatrix} 0 \\ -1 \end{pmatrix}$,
$M_{\mathcal{A}\mathcal{F}} = \begin{pmatrix} 0 & -1 \end{pmatrix}$, and
$M_{\mathcal{A}\mathcal{A}} = (2)$, we have $|\mathcal{F}| = 2$,
$\mathrm{rank}(M_{\mathcal{A}\mathcal{F}}) = 1$, $\lambda_0 = 1$, and $1 < \lambda_1$. -/
theorem exists_fin2_fin1_approxPrecond_witness :
    ∃ (M_FF : Matrix (Fin 2) (Fin 2) ℝ) (M_FA : Matrix (Fin 2) (Fin 1) ℝ)
      (M_AF : Matrix (Fin 1) (Fin 2) ℝ) (M_AA : Matrix (Fin 1) (Fin 1) ℝ)
      (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef),
      M_AF.rank = 1 ∧
      approxPrecondEigenvaluesInc hM ⟨0, by decide⟩ = 1 ∧
      1 < approxPrecondEigenvaluesInc hM ⟨1, by decide⟩ := by
  let M_FF : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
  let M_FA : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![-1]]
  let M_AF : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, -1]]
  let M_AA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  have hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
    · ext (i | i) (j | j)
      · fin_cases i <;> fin_cases j <;> simp [M_FF]
      · fin_cases i <;> fin_cases j <;> simp [M_FA, M_AF]
      · fin_cases i; fin_cases j <;> simp [M_FA, M_AF]
      · fin_cases i; fin_cases j; simp [M_AA]
    · simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, mulVec, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, M_FF, M_FA, M_AF, M_AA, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inl 1) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hv
        ext (i | i)
        · fin_cases i <;> simp [h0.1, h0.2.1]
        · fin_cases i; simp [h0.2.2]
      have hsq :
          v (Sum.inl 0) * (2 * v (Sum.inl 0) + -1 * v (Sum.inl 1) + 0 * v (Sum.inr 0)) +
          v (Sum.inl 1) * (-1 * v (Sum.inl 0) + 2 * v (Sum.inl 1) + -1 * v (Sum.inr 0)) +
          v (Sum.inr 0) * (0 * v (Sum.inl 0) + -1 * v (Sum.inl 1) + 2 * v (Sum.inr 0)) =
          v (Sum.inl 0) ^ 2 + (v (Sum.inl 0) - v (Sum.inl 1)) ^ 2 +
          (v (Sum.inl 1) - v (Sum.inr 0)) ^ 2 + v (Sum.inr 0) ^ 2 := by ring
      rw [hsq]
      rcases hne with h0 | h1 | h2
      · have := mul_self_pos.mpr h0
        have := sq_nonneg (v (Sum.inl 0) - v (Sum.inl 1))
        have := sq_nonneg (v (Sum.inl 1) - v (Sum.inr 0))
        have := sq_nonneg (v (Sum.inr 0))
        nlinarith [sq (v (Sum.inl 0))]
      · have := mul_self_pos.mpr h1
        have := sq_nonneg (v (Sum.inl 0))
        have := sq_nonneg (v (Sum.inl 0) - v (Sum.inl 1))
        have := sq_nonneg (v (Sum.inl 1) - v (Sum.inr 0))
        have := sq_nonneg (v (Sum.inr 0))
        nlinarith [sq (v (Sum.inl 1))]
      · have := mul_self_pos.mpr h2
        have := sq_nonneg (v (Sum.inl 0))
        have := sq_nonneg (v (Sum.inl 0) - v (Sum.inl 1))
        have := sq_nonneg (v (Sum.inl 1) - v (Sum.inr 0))
        nlinarith [sq (v (Sum.inr 0))]
  have hrk : M_AF.rank = 1 := by
    apply le_antisymm
    · exact (Matrix.rank_le_card_height M_AF).trans (by simp)
    · refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
      let L := Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 1)) M_AF
      have hrk_lin : Module.finrank ℝ (LinearMap.range L) = 0 := by
        rw [← Matrix.rank_eq_finrank_range_toLin M_AF (Pi.basisFun ℝ (Fin 1))
          (Pi.basisFun ℝ (Fin 2))]
        exact h0
      have hbot : LinearMap.range L = ⊥ := Submodule.finrank_eq_zero.mp hrk_lin
      have hv0 : L ![0, -1] = 0 := by
        rw [← Submodule.mem_bot (R := ℝ), ← hbot]
        exact LinearMap.mem_range_self L ![0, -1]
      have hv00 := congrFun hv0 0
      simp [L, M_AF, Matrix.toLin_apply, mulVec, dotProduct, Fin.sum_univ_two] at hv00
  refine ⟨M_FF, M_FA, M_AF, M_AA, hM, hrk, ?_, ?_⟩
  · refine approxPrecondEigenvaluesInc_eq_one_of_lt hM ?_
    simp [hrk]
  · refine one_lt_approxPrecondEigenvaluesInc_of_ge hM ?_
    simp [hrk]

end NonVacuityWitness

end Papers.arxiv_2507_00617
