module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A parameterized
   block-splitting preconditioner for indefinite least squares problem", arXiv:2507.16938 (v3),
   https://arxiv.org/abs/2507.16938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2507.16938/README.md.
-/

public import Papers.arxiv_2507_16938.Convergence
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES

import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
import PaperLib.NumericalAnalysis.SaddlePoint.Spectral

/-!
# The PBS Preconditioner, Shifted-Disk Clustering, and Preconditioned Eigenpair Structure

This module formalizes Section 3 (`\label{Sec3}`, `\label{PBSEq}`, `\label{Eq13}`, and the
preconditioned eigenpair theorem) of Davod Khojasteh Salkuyeh, *A parameterized block-splitting
preconditioner for indefinite least squares problem* (`arXiv:2507.16938v3`,
`IndLS-Revised.tex`):

1. **Left-preconditioned PBS system (`\label{PBSEq}`)**:
   - `pbsPrecondMatrix A₁ A₂ α = (pbsM A₁ A₂ α)⁻¹ * pbsSystemMatrix A₁ A₂` and
     `pbsPrecondRhs A₁ A₂ α b₁ b₂ = (pbsM A₁ A₂ α)⁻¹ *ᵥ pbsRhs A₁ b₁ b₂`.
   - Operator identity `pbsPrecondMatrix A₁ A₂ α = 1 - pbsIterMatrix A₁ A₂ α`, exact solution
     equivalence with the premultiplied system `\label{Eq06}`
     (`pbsPrecondMatrix_mulVec_eq_iff` and `pbsPrecondMatrix_toEuclideanLin_eq_iff`),
     explicit three-step forward substitution for `pbsPrecondRhs`, and invertibility
     equivalence.
2. **Shifted-disk eigenvalue clustering and GMRES finite termination**:
   - Every complex eigenvalue `λ` of `(pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal` corresponds to
     an eigenvalue `1 - λ` of `pbsIterMatrix A₁ A₂ α`; hence all eigenvalues cluster inside the
     open disk `‖λ - 1‖ < 1` (with `0 < λ.re`) if and only if
     `1 / 2 - 1 / (2 * μ_max) < α < 1 + 1 / μ_max` (and `0 < α < 1 + 1 / μ_max` for positive `α`)
     when `A₂ ≠ 0`, and collapse to `λ = 1` with `(pbsPrecondMatrix A₁ 0 α - 1) ^ 2 = 0` when
     `A₂ = 0`.
   - Exact termination of GMRES (`Matrix.gmresIterate`) on the left-preconditioned Euclidean system
     in at most `(n ⊕ q) ⊕ n` steps (and at most `2` steps when `A₂ = 0`).
3. **Complete characterization of eigenpairs of `ℳ_α⁻¹ 𝒜` (`\label{Eq13}` and Section 3 Theorem)**:
   - Block eigenpair equivalence `pbsPrecondMatrix_mulVec_vec3_eq_smul_iff` (`\label{Eq13}`).
   - Part `(i)` (`λ ≠ 1`): any eigenvector `(x; y; z)` has `y ≠ 0`, `z = A₂ᵀ *ᵥ y`, and
     `x = (λ - 1)⁻¹ • ((A₁ᵀ * A₁)⁻¹ *ᵥ (A₂ᵀ *ᵥ y))`.
   - Part `(ii)` (`α = 1`, `λ = 1`): nonzero vectors `(x; y; z)` are `1`-eigenvectors if and only
     if `z = 0` and `x ≠ 0 ∨ y ≠ 0`.
   - Part `(iii)` (`α ≠ 1`, `λ = 1`): nonzero vectors `(x; y; z)` are `1`-eigenvectors if and
     only if `z = 0`, `x ∈ LinearMap.ker A₂.mulVecLin`, and `x ≠ 0 ∨ y ≠ 0`.
   - Both general-field forms (under `IsUnit (A₁ᵀ * A₁)`), complexified `ℝ → ℂ` forms (under
     `A₁.rank = Fintype.card n`), and unified three-part theorems under Lemma 2's hypotheses
     (`pbsPrecondMatrix_eigenpair_theorem` and `pbsPrecondMatrix_map_ofReal_eigenpair_theorem`)
     are established.

## Main declarations

- `pbsPrecondMatrix`, `pbsPrecondRhs`, `pbsPrecondRhs_eq_threeStep`,
  `pbsPrecondMatrix_eq_one_sub_pbsIterMatrix`,
  `pbsIterMatrix_eq_one_sub_pbsPrecondMatrix`,
  `pbsPrecondMatrix_mulVec_eq_iff`, `pbsPrecondMatrix_toEuclideanLin_eq_iff`,
  `isUnit_pbsPrecondMatrix_iff`, `isUnit_pbsPrecondMatrix_of_posDef`,
  `pbsPrecondMatrix_zero_right_sub_one_sq`.
- `pbsPrecondMatrix_map_ofReal`,
  `pbsPrecondMatrix_map_ofReal_mulVec_eq_smul_iff`,
  `pbsPrecondMatrix_eigenvalue_norm_sub_one_lt_one_iff`,
  `pbsPrecondMatrix_eigenvalue_norm_sub_one_lt_one_iff_of_pos`,
  `pbsPrecondMatrix_eigenvalue_re_pos_of_mem_Ioo`,
  `pbsPrecondMatrix_zero_right_eigenvalue_eq_one`,
  `gmresIterate_pbsPrecondMatrix_card`,
  `gmresIterate_pbsPrecondMatrix_two_of_zero`.
- `pbsPrecondMatrix_mulVec_vec3_eq_smul_iff`,
  `pbsPrecondMatrix_eigenvector_of_ne_one`,
  `pbsPrecondMatrix_eigenvector_ne_one_iff`,
  `pbsPrecondMatrix_one_eigenvector_one_iff`,
  `pbsPrecondMatrix_eigenvector_one_iff_of_ne_one`,
  `pbsPrecondMatrix_map_ofReal_eigenvector_of_ne_one`,
  `pbsPrecondMatrix_map_ofReal_eigenvector_ne_one_iff`,
  `pbsPrecondMatrix_map_ofReal_one_eigenvector_one_iff`,
  `pbsPrecondMatrix_map_ofReal_eigenvector_one_iff_of_ne_one`,
  `pbsPrecondMatrix_eigenpair_theorem`,
  `pbsPrecondMatrix_map_ofReal_eigenpair_theorem`.

## Source correspondence

- `\label{PBSEq}` (`IndLS-Revised.tex`, Section 3): `pbsPrecondMatrix`,
  `pbsPrecondRhs`, `pbsPrecondRhs_eq_threeStep`,
  `pbsPrecondMatrix_eq_one_sub_pbsIterMatrix`,
  `pbsPrecondMatrix_mulVec_eq_iff`,
  `pbsPrecondMatrix_eigenvalue_norm_sub_one_lt_one_iff_of_pos`,
  `gmresIterate_pbsPrecondMatrix_card`, `gmresIterate_pbsPrecondMatrix_two_of_zero`.
- Section 3 preconditioned eigenpair theorem (`IndLS-Revised.tex`, Section 3) and `\label{Eq13}`:
  `pbsPrecondMatrix_mulVec_vec3_eq_smul_iff`,
  `pbsPrecondMatrix_eigenvector_of_ne_one`,
  `pbsPrecondMatrix_eigenvector_ne_one_iff`,
  `pbsPrecondMatrix_one_eigenvector_one_iff`,
  `pbsPrecondMatrix_eigenvector_one_iff_of_ne_one`, their `Complex.ofReal`
  specializations (`pbsPrecondMatrix_map_ofReal_eigenvector_of_ne_one`,
  `pbsPrecondMatrix_map_ofReal_eigenvector_ne_one_iff`,
  `pbsPrecondMatrix_map_ofReal_one_eigenvector_one_iff`,
  `pbsPrecondMatrix_map_ofReal_eigenvector_one_iff_of_ne_one`), and the unified three-part
  statements `pbsPrecondMatrix_eigenpair_theorem` and
  `pbsPrecondMatrix_map_ofReal_eigenpair_theorem`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_16938

open Matrix

/-! ### 1. Left-Preconditioned PBS Operator and System Equivalence (`PBSEq`) -/

section PreconditionedSystem

variable {p q n R : Type*}

/-- Left-preconditioned PBS coefficient matrix `ℳ_α⁻¹ * 𝒜` (`\label{PBSEq}`). -/
noncomputable def pbsPrecondMatrix [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq q] [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R) :
    Matrix ((n ⊕ q) ⊕ n) ((n ⊕ q) ⊕ n) R :=
  (pbsM A₁ A₂ α)⁻¹ * pbsSystemMatrix A₁ A₂

/-- Definitional unfolding of `pbsPrecondMatrix`. -/
theorem pbsPrecondMatrix_def [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq q] [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R) :
    pbsPrecondMatrix A₁ A₂ α = (pbsM A₁ A₂ α)⁻¹ * pbsSystemMatrix A₁ A₂ := rfl

/-- Left-preconditioned PBS right-hand side `ℳ_α⁻¹ *ᵥ 𝐛` (`\label{PBSEq}`). -/
noncomputable def pbsPrecondRhs [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq q] [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R) (b₁ : p → R) (b₂ : q → R) :
    (n ⊕ q) ⊕ n → R :=
  (pbsM A₁ A₂ α)⁻¹ *ᵥ pbsRhs A₁ b₁ b₂

/-- Definitional unfolding of `pbsPrecondRhs`. -/
theorem pbsPrecondRhs_def [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq q] [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R) (b₁ : p → R) (b₂ : q → R) :
    pbsPrecondRhs A₁ A₂ α b₁ b₂ = (pbsM A₁ A₂ α)⁻¹ *ᵥ pbsRhs A₁ b₁ b₂ := rfl

section CommRingProps

variable [Fintype p] [Fintype q] [Fintype n] [DecidableEq q] [DecidableEq n] [CommRing R]

/-- Explicit three-step forward substitution formula for `pbsPrecondRhs A₁ A₂ α b₁ b₂`:
`z₁ = P⁻¹ (A₁ᵀ b₁)`, `z₂ = b₂ - α A₂ z₁`, and `z₃ = A₂ᵀ z₂`. -/
theorem pbsPrecondRhs_eq_threeStep (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R)
    (hP : IsUnit (A₁ᵀ * A₁)) (b₁ : p → R) (b₂ : q → R) :
    let z₁ := (A₁ᵀ * A₁)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁)
    let z₂ := b₂ - α • (A₂ *ᵥ z₁)
    pbsPrecondRhs A₁ A₂ α b₁ b₂ = vec3 z₁ z₂ (A₂ᵀ *ᵥ z₂) := by
  dsimp only
  rw [pbsPrecondRhs_def, pbsRhs_def, pbsM_inv_mulVec A₁ A₂ α hP]
  simp only [zero_add]

/-- Operator identity `ℳ_α⁻¹ * 𝒜 = 1 - 𝒢_α` whenever `IsUnit (A₁ᵀ * A₁)`. -/
theorem pbsPrecondMatrix_eq_one_sub_pbsIterMatrix (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R)
    (hP : IsUnit (A₁ᵀ * A₁)) :
    pbsPrecondMatrix A₁ A₂ α = 1 - pbsIterMatrix A₁ A₂ α := by
  rw [pbsPrecondMatrix_def, pbsIterMatrix_def,
    one_sub_splittingIterMatrix (isMatrixSplitting_pbs A₁ A₂ α hP)]

/-- Dual identity `𝒢_α = 1 - ℳ_α⁻¹ * 𝒜` whenever `IsUnit (A₁ᵀ * A₁)`. -/
theorem pbsIterMatrix_eq_one_sub_pbsPrecondMatrix (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R)
    (hP : IsUnit (A₁ᵀ * A₁)) :
    pbsIterMatrix A₁ A₂ α = 1 - pbsPrecondMatrix A₁ A₂ α := by
  rw [pbsPrecondMatrix_eq_one_sub_pbsIterMatrix A₁ A₂ α hP, sub_sub_cancel]

/-- **Preconditioned system equivalence (`\label{PBSEq}`)**: whenever `IsUnit (A₁ᵀ * A₁)`,
`pbsPrecondMatrix A₁ A₂ α *ᵥ v = pbsPrecondRhs A₁ A₂ α b₁ b₂` if and only if
`pbsSystemMatrix A₁ A₂ *ᵥ v = pbsRhs A₁ b₁ b₂`. -/
theorem pbsPrecondMatrix_mulVec_eq_iff (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R)
    (hP : IsUnit (A₁ᵀ * A₁)) (b₁ : p → R) (b₂ : q → R) (v : (n ⊕ q) ⊕ n → R) :
    pbsPrecondMatrix A₁ A₂ α *ᵥ v = pbsPrecondRhs A₁ A₂ α b₁ b₂ ↔
      pbsSystemMatrix A₁ A₂ *ᵥ v = pbsRhs A₁ b₁ b₂ := by
  rw [pbsPrecondMatrix_def, pbsPrecondRhs_def]
  exact leftPrecond_mulVec_eq_iff ((isUnit_pbsM_iff A₁ A₂ α).mpr hP) (pbsRhs A₁ b₁ b₂) v

/-- Whenever `IsUnit (A₁ᵀ * A₁)`, `pbsPrecondMatrix A₁ A₂ α` is invertible if and only if
`A₁ᵀ * A₁ - A₂ᵀ * A₂` is invertible. -/
theorem isUnit_pbsPrecondMatrix_iff (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R)
    (hP : IsUnit (A₁ᵀ * A₁)) :
    IsUnit (pbsPrecondMatrix A₁ A₂ α) ↔ IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂) := by
  have hM : IsUnit (pbsM A₁ A₂ α) := (isUnit_pbsM_iff A₁ A₂ α).mpr hP
  have hMinv : IsUnit (pbsM A₁ A₂ α)⁻¹ := isUnit_nonsing_inv_iff.mpr hM
  rw [pbsPrecondMatrix_def, isUnit_iff_isUnit_det, det_mul, IsUnit.mul_iff]
  rw [← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det, and_iff_right hMinv]
  exact isUnit_pbsSystemMatrix_iff A₁ A₂

/-- When `A₂ = 0` and `IsUnit (A₁ᵀ * A₁)`, `pbsPrecondMatrix A₁ 0 α` is unipotent of index at
most `2`: `(pbsPrecondMatrix A₁ 0 α - 1) ^ 2 = 0`. -/
theorem pbsPrecondMatrix_zero_right_sub_one_sq (A₁ : Matrix p n R) (α : R)
    (hP : IsUnit (A₁ᵀ * A₁)) :
    (pbsPrecondMatrix A₁ (0 : Matrix q n R) α - 1) ^ 2 = 0 := by
  have hMinv : (pbsM A₁ (0 : Matrix q n R) α)⁻¹ =
      fromBlocks3 (A₁ᵀ * A₁)⁻¹ 0 0 0 (1 : Matrix q q R) 0 0 0 (1 : Matrix n n R) := by
    rw [pbsM_def]
    simp only [smul_zero, transpose_zero, neg_zero]
    simpa only [inv_one] using fromBlocks3_diagonal_inv hP
      (isUnit_one : IsUnit (1 : Matrix q q R)) (isUnit_one : IsUnit (1 : Matrix n n R))
  have hG : pbsIterMatrix A₁ (0 : Matrix q n R) α =
      fromBlocks3 0 0 (-(A₁ᵀ * A₁)⁻¹) 0 (0 : Matrix q q R) 0 0 0 0 := by
    rw [pbsIterMatrix_def, splittingIterMatrix_def, hMinv, pbsN_def, smul_zero, fromBlocks3_mul]
    simp only [Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.mul_one, neg_zero]
  have hG2 : pbsIterMatrix A₁ (0 : Matrix q n R) α ^ 2 = 0 := by
    rw [sq, hG, fromBlocks3_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks3_zero]
  rw [pbsPrecondMatrix_eq_one_sub_pbsIterMatrix A₁ (0 : Matrix q n R) α hP, sub_sub_cancel_left,
    neg_sq]
  exact hG2

end CommRingProps

section RealPrecondProps

variable [Fintype p] [Fintype q] [Fintype n] [DecidableEq q] [DecidableEq n]

/-- Over `ℝ`, if `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite, then `pbsPrecondMatrix A₁ A₂ α` is
invertible for every `α : ℝ`. -/
theorem isUnit_pbsPrecondMatrix_of_posDef {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ} (α : ℝ)
    (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    IsUnit (pbsPrecondMatrix A₁ A₂ α) :=
  (isUnit_pbsPrecondMatrix_iff A₁ A₂ α
    (posDef_transpose_mul_self_of_posDef_sub hSPD).isUnit).mpr hSPD.isUnit

/-- Over `ℝ`, Euclidean-space equivalence between the left-preconditioned PBS system `\label{PBSEq}`
and the premultiplied system `\label{Eq06}` when `A₁` has full column rank. -/
theorem pbsPrecondMatrix_toEuclideanLin_eq_iff {A₁ : Matrix p n ℝ} (A₂ : Matrix q n ℝ) (α : ℝ)
    (hA₁ : A₁.rank = Fintype.card n) (b₁ : p → ℝ) (b₂ : q → ℝ)
    (v : EuclideanSpace ℝ ((n ⊕ q) ⊕ n)) :
    (pbsPrecondMatrix A₁ A₂ α).toEuclideanLin v =
        WithLp.toLp 2 (pbsPrecondRhs A₁ A₂ α b₁ b₂) ↔
      (pbsSystemMatrix A₁ A₂).toEuclideanLin v = WithLp.toLp 2 (pbsRhs A₁ b₁ b₂) := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hiff := pbsPrecondMatrix_mulVec_eq_iff A₁ A₂ α hP.isUnit b₁ b₂ v.ofLp
  have hlhs : (pbsPrecondMatrix A₁ A₂ α).toEuclideanLin v =
      WithLp.toLp 2 (pbsPrecondMatrix A₁ A₂ α *ᵥ v.ofLp) := rfl
  have hrhs : (pbsSystemMatrix A₁ A₂).toEuclideanLin v =
      WithLp.toLp 2 (pbsSystemMatrix A₁ A₂ *ᵥ v.ofLp) := rfl
  rw [hlhs, hrhs]
  exact ⟨fun h ↦ congrArg (WithLp.toLp 2) (hiff.mp (congrArg WithLp.ofLp h)),
    fun h ↦ congrArg (WithLp.toLp 2) (hiff.mpr (congrArg WithLp.ofLp h))⟩

end RealPrecondProps

end PreconditionedSystem

/-! ### 2. Shifted-Disk Clustering and Preconditioned GMRES Convergence -/

section ShiftedDiskAndGMRES

variable {p q n : Type*} [Fintype p] [Fintype q] [Fintype n] [DecidableEq q] [DecidableEq n]

private lemma map_ofReal_one_sub {I : Type*} [DecidableEq I] (T : Matrix I I ℝ) :
    (1 - T).map Complex.ofReal = 1 - T.map Complex.ofReal := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma map_ofReal_sub_smul_eq_iff {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix I I ℝ} (lam : ℂ) (v : I → ℂ) :
    ((1 - T).map Complex.ofReal) *ᵥ v = lam • v ↔
      (T.map Complex.ofReal) *ᵥ v = (1 - lam) • v := by
  rw [map_ofReal_one_sub, sub_mulVec, one_mulVec]
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi

/-- When `IsUnit (A₁ᵀ * A₁)`, complexifying `pbsPrecondMatrix A₁ A₂ α` commutes with taking the
preconditioned matrix of `A₁.map Complex.ofReal`, `A₂.map Complex.ofReal`, and `(α : ℂ)`. -/
theorem pbsPrecondMatrix_map_ofReal (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (α : ℝ)
    (hP : IsUnit (A₁ᵀ * A₁)) :
    (pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal =
      pbsPrecondMatrix (A₁.map Complex.ofReal) (A₂.map Complex.ofReal) (α : ℂ) := by
  have hM : IsUnit (pbsM A₁ A₂ α) := (isUnit_pbsM_iff A₁ A₂ α).mpr hP
  have hA₁T : (A₁.map Complex.ofReal)ᵀ = A₁ᵀ.map Complex.ofReal := by ext i j; simp
  have hPmap : (A₁.map Complex.ofReal)ᵀ * (A₁.map Complex.ofReal) =
      (A₁ᵀ * A₁).map Complex.ofReal := by
    rw [hA₁T]
    ext i j
    simp [Matrix.mul_apply]
  have hA₂T : (A₂.map Complex.ofReal)ᵀ = A₂ᵀ.map Complex.ofReal := by ext i j; simp
  have hM_map : (pbsM A₁ A₂ α).map Complex.ofReal =
      pbsM (A₁.map Complex.ofReal) (A₂.map Complex.ofReal) (α : ℂ) := by
    rw [pbsM_def, pbsM_def, fromBlocks3_map, hPmap, hA₂T]
    ext ((i | i) | i) ((j | j) | j) <;> simp
  have hS_map : (pbsSystemMatrix A₁ A₂).map Complex.ofReal =
      pbsSystemMatrix (A₁.map Complex.ofReal) (A₂.map Complex.ofReal) := by
    rw [pbsSystemMatrix_def, pbsSystemMatrix_def, fromBlocks3_map, hPmap, hA₂T]
    ext ((i | i) | i) ((j | j) | j) <;> simp
  have hmul_map : ((pbsM A₁ A₂ α)⁻¹ * pbsSystemMatrix A₁ A₂).map Complex.ofReal =
      (pbsM A₁ A₂ α)⁻¹.map Complex.ofReal * (pbsSystemMatrix A₁ A₂).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  rw [pbsPrecondMatrix_def, pbsPrecondMatrix_def, hmul_map, ← inv_map_ofReal hM, hM_map, hS_map]

/-- Spectral shift between `ℳ_α⁻¹ 𝒜` and `𝒢_α`: whenever `IsUnit (A₁ᵀ * A₁)`, `v` is a
`λ`-eigenvector of `(pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal` if and only if `v` is a
`(1 - λ)`-eigenvector of `(pbsIterMatrix A₁ A₂ α).map Complex.ofReal`. -/
theorem pbsPrecondMatrix_map_ofReal_mulVec_eq_smul_iff (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ)
    (α : ℝ) (hP : IsUnit (A₁ᵀ * A₁)) (lam : ℂ) (v : (n ⊕ q) ⊕ n → ℂ) :
    (pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal *ᵥ v = lam • v ↔
      (pbsIterMatrix A₁ A₂ α).map Complex.ofReal *ᵥ v = (1 - lam) • v := by
  rw [pbsPrecondMatrix_eq_one_sub_pbsIterMatrix A₁ A₂ α hP]
  exact map_ofReal_sub_smul_eq_iff lam v

/-- **Shifted-disk eigenvalue clustering (unrestricted `α`)**: under `A₁.rank = Fintype.card n`,
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, and `A₂ ≠ 0`, every complex eigenvalue `λ` of
`(pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal` lies strictly inside the open disk centered at `1`
of radius `1` (`‖λ - 1‖ < 1`) if and only if
`1 / 2 - 1 / (2 * pbsMuMax A₁ A₂) < α ∧ α < 1 + 1 / pbsMuMax A₁ A₂`. -/
theorem pbsPrecondMatrix_eigenvalue_norm_sub_one_lt_one_iff {A₁ : Matrix p n ℝ}
    {A₂ : Matrix q n ℝ} (hA₁ : A₁.rank = Fintype.card n)
    (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hA₂ : A₂ ≠ 0) (α : ℝ) :
    (∀ (lam : ℂ) (v : (n ⊕ q) ⊕ n → ℂ), v ≠ 0 →
        (pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal *ᵥ v = lam • v → ‖lam - 1‖ < 1) ↔
      1 / 2 - 1 / (2 * pbsMuMax A₁ A₂) < α ∧ α < 1 + 1 / pbsMuMax A₁ A₂ := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  rw [← spectralRadius_pbsIterMatrix_lt_one_iff hA₁ hSPD hA₂ α,
    spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  refine ⟨fun h μ v hv hGv ↦ ?_, fun h lam v hv hPv ↦ ?_⟩
  · have hPv : (pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal *ᵥ v = (1 - μ) • v := by
      rw [pbsPrecondMatrix_map_ofReal_mulVec_eq_smul_iff A₁ A₂ α hP.isUnit, sub_sub_cancel]
      exact hGv
    have hlt := h (1 - μ) v hv hPv
    simpa [norm_neg] using hlt
  · rw [pbsPrecondMatrix_map_ofReal_mulVec_eq_smul_iff A₁ A₂ α hP.isUnit] at hPv
    simpa [norm_sub_rev] using h (1 - lam) v hv hPv

/-- **Shifted-disk eigenvalue clustering (positive `α`, `\label{Sec3}`)**: under
`A₁.rank = Fintype.card n`, `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, `A₂ ≠ 0`, and `0 < α`, all complex
eigenvalues of `(pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal` lie in the open unit disk centered
at `(1, 0)` (`‖λ - 1‖ < 1`) if and only if `α < 1 + 1 / pbsMuMax A₁ A₂`. -/
theorem pbsPrecondMatrix_eigenvalue_norm_sub_one_lt_one_iff_of_pos {A₁ : Matrix p n ℝ}
    {A₂ : Matrix q n ℝ} (hA₁ : A₁.rank = Fintype.card n)
    (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hA₂ : A₂ ≠ 0) {α : ℝ} (hα : 0 < α) :
    (∀ (lam : ℂ) (v : (n ⊕ q) ⊕ n → ℂ), v ≠ 0 →
        (pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal *ᵥ v = lam • v → ‖lam - 1‖ < 1) ↔
      α < 1 + 1 / pbsMuMax A₁ A₂ := by
  have hμ_pos : 0 < pbsMuMax A₁ A₂ := (pbsMuMax_pos_iff hA₁).mpr hA₂
  have ⟨_, hμ_lt⟩ := pbsMuMax_mem_Ico hA₁ hSPD
  have hlo : 1 / 2 - 1 / (2 * pbsMuMax A₁ A₂) < α := by
    have hinv : 1 / 2 < 1 / (2 * pbsMuMax A₁ A₂) := by
      rw [div_lt_div_iff₀ two_pos (mul_pos two_pos hμ_pos)]
      nlinarith
    linarith
  rw [pbsPrecondMatrix_eigenvalue_norm_sub_one_lt_one_iff hA₁ hSPD hA₂ α]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlo, h⟩⟩

/-- Every eigenvalue `λ` inside the shifted open disk `‖λ - 1‖ < 1` satisfies `0 < λ.re`. In
particular, for `0 < α < 1 + 1 / pbsMuMax A₁ A₂` every eigenvalue of `ℳ_α⁻¹ 𝒜` lies in the open
right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem pbsPrecondMatrix_eigenvalue_re_pos_of_mem_Ioo {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (hA₂ : A₂ ≠ 0) {α : ℝ} (hα : α ∈ Set.Ioo 0 (1 + 1 / pbsMuMax A₁ A₂))
    {lam : ℂ} {v : (n ⊕ q) ⊕ n → ℂ} (hv : v ≠ 0)
    (hPv : (pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal *ᵥ v = lam • v) :
    0 < lam.re := by
  have hdisk : ‖lam - 1‖ < 1 :=
    (pbsPrecondMatrix_eigenvalue_norm_sub_one_lt_one_iff_of_pos hA₁ hSPD hA₂ hα.1).mpr hα.2
      lam v hv hPv
  have hre_abs : |lam.re - 1| < 1 := by
    have hle : |lam.re - 1| ≤ ‖lam - 1‖ := by
      simpa only [Complex.sub_re, Complex.one_re, Complex.norm_real] using
        Complex.abs_re_le_norm (lam - 1)
    exact hle.trans_lt hdisk
  exact sub_pos.mp (by linarith [(abs_lt.mp hre_abs).1])

/-- When `A₂ = 0` and `A₁.rank = Fintype.card n`, every complex eigenvalue `λ` of
`(pbsPrecondMatrix A₁ 0 α).map Complex.ofReal` equals `1` (so `‖λ - 1‖ = 0 < 1`) for every
`α : ℝ`. -/
theorem pbsPrecondMatrix_zero_right_eigenvalue_eq_one {A₁ : Matrix p n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (α : ℝ) {lam : ℂ} {v : (n ⊕ q) ⊕ n → ℂ} (hv : v ≠ 0)
    (hPv : (pbsPrecondMatrix A₁ (0 : Matrix q n ℝ) α).map Complex.ofReal *ᵥ v = lam • v) :
    lam = 1 := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  set Pα : Matrix ((n ⊕ q) ⊕ n) ((n ⊕ q) ⊕ n) ℝ := pbsPrecondMatrix A₁ (0 : Matrix q n ℝ) α
  have hsq : (Pα - 1) ^ 2 = 0 := pbsPrecondMatrix_zero_right_sub_one_sq A₁ α hP.isUnit
  have hsqC : (Pα.map Complex.ofReal - 1) ^ 2 = 0 := by
    change (Complex.ofRealHom.mapMatrix Pα - 1) ^ 2 = 0
    rw [← map_one Complex.ofRealHom.mapMatrix, ← map_sub, ← map_pow, hsq, map_zero]
  have hsub : (Pα.map Complex.ofReal - 1) *ᵥ v = (lam - 1) • v := by
    rw [sub_mulVec, one_mulVec, hPv, sub_smul, one_smul]
  have hsqv : ((Pα.map Complex.ofReal - 1) ^ 2) *ᵥ v = ((lam - 1) ^ 2) • v := by
    rw [sq, ← mulVec_mulVec, hsub, mulVec_smul, hsub, smul_smul, ← sq]
  rw [hsqC, zero_mulVec, eq_comm, smul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hsqv
  exact hsqv.resolve_right hv

/-- **Finite termination of left-preconditioned PBS GMRES (`\label{PBSEq}`)**: under
`A₁.rank = Fintype.card n` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, GMRES applied to the
preconditioned system `\label{PBSEq}` attains zero residual and the exact solution
`WithLp.toLp 2 ((pbsSystemMatrix A₁ A₂)⁻¹ *ᵥ pbsRhs A₁ b₁ b₂)` in at most
`Fintype.card ((n ⊕ q) ⊕ n)` iterations. -/
theorem gmresIterate_pbsPrecondMatrix_card {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (α : ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (x₀ : EuclideanSpace ℝ ((n ⊕ q) ⊕ n))
    {k : ℕ} (hk : Fintype.card ((n ⊕ q) ⊕ n) ≤ k) :
    let Pα := pbsPrecondMatrix A₁ A₂ α
    let rhs := WithLp.toLp 2 (pbsPrecondRhs A₁ A₂ α b₁ b₂)
    rhs - Pα.toEuclideanLin (Pα.gmresIterate rhs x₀ k) = 0 ∧
      Pα.gmresIterate rhs x₀ k = WithLp.toLp 2 ((pbsSystemMatrix A₁ A₂)⁻¹ *ᵥ pbsRhs A₁ b₁ b₂) := by
  dsimp only
  set Pα := pbsPrecondMatrix A₁ A₂ α
  set rhs := WithLp.toLp 2 (pbsPrecondRhs A₁ A₂ α b₁ b₂)
  have hPα_unit : IsUnit Pα := isUnit_pbsPrecondMatrix_of_posDef α hSPD
  have hres : rhs - Pα.toEuclideanLin (Pα.gmresIterate rhs x₀ k) = 0 :=
    sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hPα_unit rhs x₀ hk
  refine ⟨hres, ?_⟩
  have hlin : Pα.toEuclideanLin (Pα.gmresIterate rhs x₀ k) = rhs := (sub_eq_zero.mp hres).symm
  have hsys : (pbsSystemMatrix A₁ A₂).toEuclideanLin (Pα.gmresIterate rhs x₀ k) =
      WithLp.toLp 2 (pbsRhs A₁ b₁ b₂) :=
    (pbsPrecondMatrix_toEuclideanLin_eq_iff A₂ α hA₁ b₁ b₂ _).mp hlin
  have hA_unit : IsUnit (pbsSystemMatrix A₁ A₂) := isUnit_pbsSystemMatrix_of_posDef hSPD
  have hAdet : IsUnit (pbsSystemMatrix A₁ A₂).det :=
    (pbsSystemMatrix A₁ A₂).isUnit_iff_isUnit_det.mp hA_unit
  apply WithLp.ofLp_injective 2
  have hmul : pbsSystemMatrix A₁ A₂ *ᵥ (Pα.gmresIterate rhs x₀ k).ofLp = pbsRhs A₁ b₁ b₂ := by
    simpa [toLpLin_apply] using congrArg WithLp.ofLp hsys
  have hinv := congrArg ((pbsSystemMatrix A₁ A₂)⁻¹ *ᵥ ·) hmul
  rwa [mulVec_mulVec, nonsing_inv_mul _ hAdet, one_mulVec] at hinv

/-- **Two-step GMRES termination when `A₂ = 0`**: in the classical least-squares limit `A₂ = 0`
(with `A₁.rank = Fintype.card n`), left-preconditioned PBS GMRES attains the exact solution in at
most `2` iterations for every `α : ℝ`, every right-hand side, and every initial guess. -/
theorem gmresIterate_pbsPrecondMatrix_two_of_zero {A₁ : Matrix p n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (α : ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ)
    (x₀ : EuclideanSpace ℝ ((n ⊕ q) ⊕ n)) :
    let Pα := pbsPrecondMatrix A₁ (0 : Matrix q n ℝ) α
    let rhs := WithLp.toLp 2 (pbsPrecondRhs A₁ (0 : Matrix q n ℝ) α b₁ b₂)
    rhs - Pα.toEuclideanLin (Pα.gmresIterate rhs x₀ 2) = 0 ∧
      Pα.gmresIterate rhs x₀ 2 =
        WithLp.toLp 2 ((pbsSystemMatrix A₁ (0 : Matrix q n ℝ))⁻¹ *ᵥ pbsRhs A₁ b₁ b₂) := by
  dsimp only
  set Pα := pbsPrecondMatrix A₁ (0 : Matrix q n ℝ) α
  set rhs := WithLp.toLp 2 (pbsPrecondRhs A₁ (0 : Matrix q n ℝ) α b₁ b₂)
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hSPD : (A₁ᵀ * A₁ - (0 : Matrix q n ℝ)ᵀ * (0 : Matrix q n ℝ)).PosDef := by
    simpa only [transpose_zero, Matrix.zero_mul, sub_zero] using hP
  have hPα_unit : IsUnit Pα := isUnit_pbsPrecondMatrix_of_posDef α hSPD
  have hsq : (Pα - 1) ^ 2 = 0 := pbsPrecondMatrix_zero_right_sub_one_sq A₁ α hP.isUnit
  have hgmres := gmresIterate_two_eq_inv_of_sub_one_sq_eq_zero hPα_unit hsq rhs x₀
  refine ⟨hgmres.1, ?_⟩
  have hlin : Pα.toEuclideanLin (Pα.gmresIterate rhs x₀ 2) = rhs := (sub_eq_zero.mp hgmres.1).symm
  have hsys : (pbsSystemMatrix A₁ (0 : Matrix q n ℝ)).toEuclideanLin (Pα.gmresIterate rhs x₀ 2) =
      WithLp.toLp 2 (pbsRhs A₁ b₁ b₂) :=
    (pbsPrecondMatrix_toEuclideanLin_eq_iff (0 : Matrix q n ℝ) α hA₁ b₁ b₂ _).mp hlin
  have hA_unit : IsUnit (pbsSystemMatrix A₁ (0 : Matrix q n ℝ)) :=
    isUnit_pbsSystemMatrix_of_posDef hSPD
  have hAdet : IsUnit (pbsSystemMatrix A₁ (0 : Matrix q n ℝ)).det :=
    (pbsSystemMatrix A₁ (0 : Matrix q n ℝ)).isUnit_iff_isUnit_det.mp hA_unit
  apply WithLp.ofLp_injective 2
  have hmul : pbsSystemMatrix A₁ (0 : Matrix q n ℝ) *ᵥ (Pα.gmresIterate rhs x₀ 2).ofLp =
      pbsRhs A₁ b₁ b₂ := by
    simpa [toLpLin_apply] using congrArg WithLp.ofLp hsys
  have hinv := congrArg ((pbsSystemMatrix A₁ (0 : Matrix q n ℝ))⁻¹ *ᵥ ·) hmul
  rwa [mulVec_mulVec, nonsing_inv_mul _ hAdet, one_mulVec] at hinv

end ShiftedDiskAndGMRES

/-! ### 3. Eigenpair Distribution of the Preconditioned Matrix (`Eq13` and Section 3 Theorem) -/

section EigenpairDistribution

section FieldTheory

variable {p q n K : Type*} [Fintype p] [Fintype q] [Fintype n] [DecidableEq q] [DecidableEq n]
  [Field K]

/-- **Preconditioned eigenpair block equivalence (`\label{Eq13}`)**: whenever `IsUnit (A₁ᵀ * A₁)`,
`pbsPrecondMatrix A₁ A₂ α *ᵥ vec3 x y z = lam • vec3 x y z` holds if and only if:
`(lam - 1) • ((A₁ᵀ * A₁) *ᵥ x) = z`, `(1 - α * lam) • (A₂ *ᵥ x) = (lam - 1) • y`, and
`(lam - 1) • (z - A₂ᵀ *ᵥ y) = 0`. -/
theorem pbsPrecondMatrix_mulVec_vec3_eq_smul_iff (A₁ : Matrix p n K) (A₂ : Matrix q n K)
    (α : K) (hP : IsUnit (A₁ᵀ * A₁)) (lam : K) (x : n → K) (y : q → K) (z : n → K) :
    pbsPrecondMatrix A₁ A₂ α *ᵥ vec3 x y z = lam • vec3 x y z ↔
      (lam - 1) • ((A₁ᵀ * A₁) *ᵥ x) = z ∧
        (1 - α * lam) • (A₂ *ᵥ x) = (lam - 1) • y ∧
        (lam - 1) • (z - A₂ᵀ *ᵥ y) = 0 := by
  have hM : IsUnit (pbsM A₁ A₂ α) := (isUnit_pbsM_iff A₁ A₂ α).mpr hP
  have hMdet : IsUnit (pbsM A₁ A₂ α).det := (pbsM A₁ A₂ α).isUnit_iff_isUnit_det.mp hM
  have heq : pbsPrecondMatrix A₁ A₂ α *ᵥ vec3 x y z = lam • vec3 x y z ↔
      pbsSystemMatrix A₁ A₂ *ᵥ vec3 x y z = pbsM A₁ A₂ α *ᵥ (lam • vec3 x y z) := by
    rw [pbsPrecondMatrix_def, ← mulVec_mulVec]
    constructor
    · intro h
      have hmul := congrArg (pbsM A₁ A₂ α *ᵥ ·) h
      rwa [mulVec_mulVec, mul_nonsing_inv _ hMdet, one_mulVec] at hmul
    · intro h
      have hmul := congrArg ((pbsM A₁ A₂ α)⁻¹ *ᵥ ·) h
      conv_rhs at hmul => rw [mulVec_mulVec, nonsing_inv_mul _ hMdet, one_mulVec]
      exact hmul
  rw [heq, pbsSystemMatrix_def, pbsM_def, vec3_smul, fromBlocks3_mulVec_vec3,
    fromBlocks3_mulVec_vec3, vec3_ext_iff]
  simp only [zero_mulVec, one_mulVec, smul_mulVec, mulVec_smul, smul_neg, smul_zero, neg_mulVec,
    add_zero, zero_add, smul_smul, sub_smul, one_smul, smul_sub]
  rw [mul_comm lam α]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [← h]; abel⟩
  · exact ⟨fun h ↦ by
        rw [← sub_eq_zero, show (A₂ *ᵥ x - (α * lam) • A₂ *ᵥ x) - (lam • y - y) =
          (A₂ *ᵥ x + y) - ((α * lam) • A₂ *ᵥ x + lam • y) by abel, h, sub_self],
      fun h ↦ by
        rw [← sub_eq_zero, show (A₂ *ᵥ x + y) - ((α * lam) • A₂ *ᵥ x + lam • y) =
          (A₂ *ᵥ x - (α * lam) • A₂ *ᵥ x) - (lam • y - y) by abel, h, sub_self]⟩
  · rw [show (lam • z - z - (lam • (A₂ᵀ *ᵥ y) - A₂ᵀ *ᵥ y)) =
        (-(lam • (A₂ᵀ *ᵥ y)) + lam • z) - (-(A₂ᵀ *ᵥ y) + z) by abel, sub_eq_zero, eq_comm]

/-- **Preconditioned eigenvectors for `λ ≠ 1` (`\label{Sec3}`, part `(i)`)**: whenever
`IsUnit (A₁ᵀ * A₁)` and `lam ≠ 1`, every nonzero eigenvector `vec3 x y z` of
`pbsPrecondMatrix A₁ A₂ α` with eigenvalue `lam` satisfies `y ≠ 0`,
`x = (lam - 1)⁻¹ • ((A₁ᵀ * A₁)⁻¹ *ᵥ (A₂ᵀ *ᵥ y))`, and `z = A₂ᵀ *ᵥ y`. -/
theorem pbsPrecondMatrix_eigenvector_of_ne_one {A₁ : Matrix p n K} {A₂ : Matrix q n K}
    (α : K) (hP : IsUnit (A₁ᵀ * A₁)) {lam : K} (hlam : lam ≠ 1)
    {x : n → K} {y : q → K} {z : n → K} (hv : vec3 x y z ≠ 0)
    (heig : pbsPrecondMatrix A₁ A₂ α *ᵥ vec3 x y z = lam • vec3 x y z) :
    y ≠ 0 ∧ x = (lam - 1)⁻¹ • ((A₁ᵀ * A₁)⁻¹ *ᵥ (A₂ᵀ *ᵥ y)) ∧ z = A₂ᵀ *ᵥ y := by
  obtain ⟨h₁, _, h₃⟩ := (pbsPrecondMatrix_mulVec_vec3_eq_smul_iff A₁ A₂ α hP lam x y z).mp heig
  have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  have hz : z = A₂ᵀ *ᵥ y := sub_eq_zero.mp ((smul_eq_zero_iff_right hlam_sub).mp h₃)
  have hPdet : IsUnit (A₁ᵀ * A₁).det := (A₁ᵀ * A₁).isUnit_iff_isUnit_det.mp hP
  have hx : x = (lam - 1)⁻¹ • ((A₁ᵀ * A₁)⁻¹ *ᵥ (A₂ᵀ *ᵥ y)) := by
    have hmul := congrArg (fun u ↦ (lam - 1)⁻¹ • ((A₁ᵀ * A₁)⁻¹ *ᵥ u)) h₁
    rw [mulVec_smul, smul_smul, inv_mul_cancel₀ hlam_sub, one_smul, mulVec_mulVec,
      nonsing_inv_mul _ hPdet, one_mulVec, hz] at hmul
    exact hmul
  have hy : y ≠ 0 := fun hy0 ↦ by
    have hz0 : z = 0 := by rw [hz, hy0, mulVec_zero]
    have hx0 : x = 0 := by rw [hx, hy0, mulVec_zero, mulVec_zero, smul_zero]
    exact hv (vec3_eq_zero_iff.mpr ⟨hx0, hy0, hz0⟩)
  exact ⟨hy, hx, hz⟩

/-- Exact characterization of eigenvectors for `λ ≠ 1` combining `\label{Sec3}` part `(i)` with
the middle equation `(1 - α * lam) • (A₂ *ᵥ x) = (lam - 1) • y` of `\label{Eq13}`. -/
theorem pbsPrecondMatrix_eigenvector_ne_one_iff {A₁ : Matrix p n K} (A₂ : Matrix q n K)
    (α : K) (hP : IsUnit (A₁ᵀ * A₁)) {lam : K} (hlam : lam ≠ 1)
    (x : n → K) (y : q → K) (z : n → K) :
    (vec3 x y z ≠ 0 ∧ pbsPrecondMatrix A₁ A₂ α *ᵥ vec3 x y z = lam • vec3 x y z) ↔
      y ≠ 0 ∧ x = (lam - 1)⁻¹ • ((A₁ᵀ * A₁)⁻¹ *ᵥ (A₂ᵀ *ᵥ y)) ∧ z = A₂ᵀ *ᵥ y ∧
        (1 - α * lam) • (A₂ *ᵥ x) = (lam - 1) • y := by
  refine ⟨fun ⟨hv, heig⟩ ↦ ?_, fun ⟨hy, hx, hz, h₂⟩ ↦ ?_⟩
  · obtain ⟨hy, hx, hz⟩ := pbsPrecondMatrix_eigenvector_of_ne_one α hP hlam hv heig
    have ⟨_, h₂, _⟩ := (pbsPrecondMatrix_mulVec_vec3_eq_smul_iff A₁ A₂ α hP lam x y z).mp heig
    exact ⟨hy, hx, hz, h₂⟩
  · refine ⟨fun h0 ↦ hy (vec3_eq_zero_iff.mp h0).2.1, ?_⟩
    rw [pbsPrecondMatrix_mulVec_vec3_eq_smul_iff A₁ A₂ α hP]
    have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
    have hPdet : IsUnit (A₁ᵀ * A₁).det := (A₁ᵀ * A₁).isUnit_iff_isUnit_det.mp hP
    refine ⟨?_, h₂, by rw [hz, sub_self, smul_zero]⟩
    calc
      (lam - 1) • ((A₁ᵀ * A₁) *ᵥ x)
          = (lam - 1) • ((A₁ᵀ * A₁) *ᵥ ((lam - 1)⁻¹ • ((A₁ᵀ * A₁)⁻¹ *ᵥ (A₂ᵀ *ᵥ y)))) := by
            rw [hx]
      _ = ((lam - 1) * (lam - 1)⁻¹) • ((A₁ᵀ * A₁) *ᵥ ((A₁ᵀ * A₁)⁻¹ *ᵥ (A₂ᵀ *ᵥ y))) := by
            rw [mulVec_smul, smul_smul]
      _ = A₂ᵀ *ᵥ y := by
            rw [mul_inv_cancel₀ hlam_sub, one_smul, mulVec_mulVec, mul_nonsing_inv _ hPdet,
              one_mulVec]
      _ = z := hz.symm

/-- **Preconditioned eigenvectors for `α = 1`, `λ = 1` (`\label{Sec3}`, part `(ii)`)**: whenever
`IsUnit (A₁ᵀ * A₁)`, a block vector `vec3 x y z` is a `1`-eigenvector of `pbsPrecondMatrix A₁ A₂ 1`
if and only if `x ≠ 0 ∨ y ≠ 0` and `z = 0`. -/
theorem pbsPrecondMatrix_one_eigenvector_one_iff (A₁ : Matrix p n K) (A₂ : Matrix q n K)
    (hP : IsUnit (A₁ᵀ * A₁)) (x : n → K) (y : q → K) (z : n → K) :
    (vec3 x y z ≠ 0 ∧ pbsPrecondMatrix A₁ A₂ 1 *ᵥ vec3 x y z = (1 : K) • vec3 x y z) ↔
      (x ≠ 0 ∨ y ≠ 0) ∧ z = 0 := by
  rw [pbsPrecondMatrix_mulVec_vec3_eq_smul_iff A₁ A₂ 1 hP]
  simp only [sub_self, zero_smul, mul_one, and_true, eq_comm (a := (0 : n → K)),
    ne_eq, vec3_eq_zero_iff, not_and]
  constructor
  · rintro ⟨hneq, hz⟩
    refine ⟨?_, hz⟩
    by_contra hboth
    push Not at hboth
    exact (hneq hboth.1 hboth.2) hz
  · rintro ⟨hxy, hz⟩
    refine ⟨fun hx hy _ ↦ hxy.elim (fun h ↦ h hx) (fun h ↦ h hy), hz⟩

/-- **Preconditioned eigenvectors for `α ≠ 1`, `λ = 1` (`\label{Sec3}`, part `(iii)`)**:
whenever `IsUnit (A₁ᵀ * A₁)` and `α ≠ 1`, a block vector `vec3 x y z` is a `1`-eigenvector of
`pbsPrecondMatrix A₁ A₂ α` if and only if `x ≠ 0 ∨ y ≠ 0`, `z = 0`, and
`x ∈ LinearMap.ker A₂.mulVecLin`. -/
theorem pbsPrecondMatrix_eigenvector_one_iff_of_ne_one (A₁ : Matrix p n K) (A₂ : Matrix q n K)
    {α : K} (hP : IsUnit (A₁ᵀ * A₁)) (hα : α ≠ 1) (x : n → K) (y : q → K) (z : n → K) :
    (vec3 x y z ≠ 0 ∧ pbsPrecondMatrix A₁ A₂ α *ᵥ vec3 x y z = (1 : K) • vec3 x y z) ↔
      (x ≠ 0 ∨ y ≠ 0) ∧ z = 0 ∧ x ∈ LinearMap.ker A₂.mulVecLin := by
  rw [pbsPrecondMatrix_mulVec_vec3_eq_smul_iff A₁ A₂ α hP, LinearMap.mem_ker, mulVecLin_apply]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  simp only [sub_self, zero_smul, mul_one, smul_eq_zero_iff_right h1α, and_true,
    eq_comm (a := (0 : n → K)), ne_eq, vec3_eq_zero_iff, not_and]
  constructor
  · rintro ⟨hneq, hz, hAx⟩
    refine ⟨?_, hz, hAx⟩
    by_contra hboth
    push Not at hboth
    exact (hneq hboth.1 hboth.2) hz
  · rintro ⟨hxy, hz, hAx⟩
    refine ⟨fun hx hy _ ↦ hxy.elim (fun h ↦ h hx) (fun h ↦ h hy), hz, hAx⟩

end FieldTheory

section ComplexificationCorollaries

variable {p q n : Type*} [Fintype p] [Fintype q] [Fintype n] [DecidableEq q] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private lemma transpose_map_ofReal_mul {A₁ : Matrix p n ℝ} :
    (A₁.map Complex.ofReal)ᵀ * A₁.map Complex.ofReal = (A₁ᵀ * A₁).map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

/-- **Complexified eigenvectors for `λ ≠ 1` (`\label{Sec3}`, part `(i)`)**: under
`A₁.rank = Fintype.card n` and `lam ≠ 1`, every complex eigenvector `vec3 x y z` of
`(pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal` satisfies `y ≠ 0`,
`x = (lam - 1)⁻¹ • ((A₁ᵀ * A₁)⁻¹.map Complex.ofReal *ᵥ (A₂ᵀ.map Complex.ofReal *ᵥ y))`, and
`z = A₂ᵀ.map Complex.ofReal *ᵥ y`. -/
theorem pbsPrecondMatrix_map_ofReal_eigenvector_of_ne_one {A₁ : Matrix p n ℝ}
    (A₂ : Matrix q n ℝ) (α : ℝ) (hA₁ : A₁.rank = Fintype.card n) {lam : ℂ} (hlam : lam ≠ 1)
    {x : n → ℂ} {y : q → ℂ} {z : n → ℂ} (hv : vec3 x y z ≠ 0)
    (heig : (pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal *ᵥ vec3 x y z = lam • vec3 x y z) :
    y ≠ 0 ∧
      x = (lam - 1)⁻¹ • ((A₁ᵀ * A₁)⁻¹.map Complex.ofReal *ᵥ (A₂ᵀ.map Complex.ofReal *ᵥ y)) ∧
      z = A₂ᵀ.map Complex.ofReal *ᵥ y := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hPC : IsUnit ((A₁.map Complex.ofReal)ᵀ * A₁.map Complex.ofReal) := by
    rw [transpose_map_ofReal_mul]
    exact isUnit_map_ofReal_iff.mpr hP.isUnit
  rw [pbsPrecondMatrix_map_ofReal A₁ A₂ α hP.isUnit] at heig
  obtain ⟨hy, hx, hz⟩ :=
    pbsPrecondMatrix_eigenvector_of_ne_one (α : ℂ) hPC hlam hv heig
  have hinv : ((A₁.map Complex.ofReal)ᵀ * A₁.map Complex.ofReal)⁻¹ =
      (A₁ᵀ * A₁)⁻¹.map Complex.ofReal := by
    rw [transpose_map_ofReal_mul, inv_map_ofReal hP.isUnit]
  have hA₂T : (A₂.map Complex.ofReal)ᵀ = A₂ᵀ.map Complex.ofReal := by ext i j; simp
  rw [hinv, hA₂T] at hx
  rw [hA₂T] at hz
  exact ⟨hy, hx, hz⟩

/-- **Exact complexified eigenvector characterization for `λ ≠ 1` (`\label{Sec3}`, part `(i)`)**:
combining `pbsPrecondMatrix_map_ofReal_eigenvector_of_ne_one` with the middle equation of
`\label{Eq13}` over `ℂ`. -/
theorem pbsPrecondMatrix_map_ofReal_eigenvector_ne_one_iff {A₁ : Matrix p n ℝ}
    (A₂ : Matrix q n ℝ) (α : ℝ) (hA₁ : A₁.rank = Fintype.card n) {lam : ℂ} (hlam : lam ≠ 1)
    (x : n → ℂ) (y : q → ℂ) (z : n → ℂ) :
    (vec3 x y z ≠ 0 ∧
        (pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal *ᵥ vec3 x y z = lam • vec3 x y z) ↔
      y ≠ 0 ∧
        x = (lam - 1)⁻¹ • ((A₁ᵀ * A₁)⁻¹.map Complex.ofReal *ᵥ (A₂ᵀ.map Complex.ofReal *ᵥ y)) ∧
        z = A₂ᵀ.map Complex.ofReal *ᵥ y ∧
        (1 - (α : ℂ) * lam) • (A₂.map Complex.ofReal *ᵥ x) = (lam - 1) • y := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hPC : IsUnit ((A₁.map Complex.ofReal)ᵀ * A₁.map Complex.ofReal) := by
    rw [transpose_map_ofReal_mul]
    exact isUnit_map_ofReal_iff.mpr hP.isUnit
  have hinv : ((A₁.map Complex.ofReal)ᵀ * A₁.map Complex.ofReal)⁻¹ =
      (A₁ᵀ * A₁)⁻¹.map Complex.ofReal := by
    rw [transpose_map_ofReal_mul, inv_map_ofReal hP.isUnit]
  have hA₂T : (A₂.map Complex.ofReal)ᵀ = A₂ᵀ.map Complex.ofReal := by ext i j; simp
  rw [pbsPrecondMatrix_map_ofReal A₁ A₂ α hP.isUnit,
    pbsPrecondMatrix_eigenvector_ne_one_iff (A₂.map Complex.ofReal) (α : ℂ) hPC hlam x y z,
    hinv, hA₂T]

/-- **Complexified eigenvectors for `α = 1`, `λ = 1` (`\label{Sec3}`, part `(ii)`)**. -/
theorem pbsPrecondMatrix_map_ofReal_one_eigenvector_one_iff {A₁ : Matrix p n ℝ}
    (A₂ : Matrix q n ℝ) (hA₁ : A₁.rank = Fintype.card n)
    (x : n → ℂ) (y : q → ℂ) (z : n → ℂ) :
    (vec3 x y z ≠ 0 ∧
        (pbsPrecondMatrix A₁ A₂ 1).map Complex.ofReal *ᵥ vec3 x y z = (1 : ℂ) • vec3 x y z) ↔
      (x ≠ 0 ∨ y ≠ 0) ∧ z = 0 := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hPC : IsUnit ((A₁.map Complex.ofReal)ᵀ * A₁.map Complex.ofReal) := by
    rw [transpose_map_ofReal_mul]
    exact isUnit_map_ofReal_iff.mpr hP.isUnit
  rw [pbsPrecondMatrix_map_ofReal A₁ A₂ 1 hP.isUnit, Complex.ofReal_one]
  exact pbsPrecondMatrix_one_eigenvector_one_iff (A₁.map Complex.ofReal) (A₂.map Complex.ofReal)
    hPC x y z

/-- **Complexified eigenvectors for `α ≠ 1`, `λ = 1` (`\label{Sec3}`, part `(iii)`)**. -/
theorem pbsPrecondMatrix_map_ofReal_eigenvector_one_iff_of_ne_one {A₁ : Matrix p n ℝ}
    (A₂ : Matrix q n ℝ) {α : ℝ} (hA₁ : A₁.rank = Fintype.card n) (hα : α ≠ 1)
    (x : n → ℂ) (y : q → ℂ) (z : n → ℂ) :
    (vec3 x y z ≠ 0 ∧
        (pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal *ᵥ vec3 x y z = (1 : ℂ) • vec3 x y z) ↔
      (x ≠ 0 ∨ y ≠ 0) ∧ z = 0 ∧ x ∈ LinearMap.ker (A₂.map Complex.ofReal).mulVecLin := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hPC : IsUnit ((A₁.map Complex.ofReal)ᵀ * A₁.map Complex.ofReal) := by
    rw [transpose_map_ofReal_mul]
    exact isUnit_map_ofReal_iff.mpr hP.isUnit
  have hαC : (α : ℂ) ≠ 1 := by exact_mod_cast hα
  rw [pbsPrecondMatrix_map_ofReal A₁ A₂ α hP.isUnit]
  exact pbsPrecondMatrix_eigenvector_one_iff_of_ne_one (A₁.map Complex.ofReal)
    (A₂.map Complex.ofReal) hPC hαC x y z

/-- **Unified Preconditioned Eigenpair Classification (over `ℝ`)**: assuming `A₁` has full
column rank `A₁.rank = Fintype.card n` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, every real eigenpair
`(lam, vec3 x y z)` of `pbsPrecondMatrix A₁ A₂ α` falls into one of the three exact
characterizations `(i)` (`lam ≠ 1`), `(ii)` (`α = 1 ∧ lam = 1`), and `(iii)` (`α ≠ 1 ∧ lam = 1`). -/
theorem pbsPrecondMatrix_eigenpair_theorem {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (α : ℝ) (lam : ℝ) :
    (lam ≠ 1 → ∀ (x : n → ℝ) (y : q → ℝ) (z : n → ℝ),
      (vec3 x y z ≠ 0 ∧ pbsPrecondMatrix A₁ A₂ α *ᵥ vec3 x y z = lam • vec3 x y z) ↔
        y ≠ 0 ∧ x = (lam - 1)⁻¹ • ((A₁ᵀ * A₁)⁻¹ *ᵥ (A₂ᵀ *ᵥ y)) ∧ z = A₂ᵀ *ᵥ y ∧
          (1 - α * lam) • (A₂ *ᵥ x) = (lam - 1) • y) ∧
    (α = 1 ∧ lam = 1 → ∀ (x : n → ℝ) (y : q → ℝ) (z : n → ℝ),
      (vec3 x y z ≠ 0 ∧ pbsPrecondMatrix A₁ A₂ α *ᵥ vec3 x y z = lam • vec3 x y z) ↔
        (x ≠ 0 ∨ y ≠ 0) ∧ z = 0) ∧
    (α ≠ 1 ∧ lam = 1 → ∀ (x : n → ℝ) (y : q → ℝ) (z : n → ℝ),
      (vec3 x y z ≠ 0 ∧ pbsPrecondMatrix A₁ A₂ α *ᵥ vec3 x y z = lam • vec3 x y z) ↔
        (x ≠ 0 ∨ y ≠ 0) ∧ z = 0 ∧ x ∈ LinearMap.ker A₂.mulVecLin) := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hP' := posDef_transpose_mul_self_of_posDef_sub hSPD
  refine ⟨fun hlam x y z ↦ pbsPrecondMatrix_eigenvector_ne_one_iff A₂ α hP.isUnit hlam x y z,
    ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩ x y z
    exact pbsPrecondMatrix_one_eigenvector_one_iff A₁ A₂ hP.isUnit x y z
  · rintro ⟨hα, rfl⟩ x y z
    exact pbsPrecondMatrix_eigenvector_one_iff_of_ne_one A₁ A₂ hP'.isUnit hα x y z

/-- **Unified Preconditioned Eigenpair Classification (over `ℂ`)**: assuming `A₁` has full
column rank `A₁.rank = Fintype.card n` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, every complex
eigenpair `(lam, vec3 x y z)` of `(pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal` falls into one
of the three exact characterizations `(i)` (`lam ≠ 1`), `(ii)` (`α = 1 ∧ lam = 1`), and `(iii)`
(`α ≠ 1 ∧ lam = 1`). -/
theorem pbsPrecondMatrix_map_ofReal_eigenpair_theorem {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (α : ℝ) (lam : ℂ) :
    (lam ≠ 1 → ∀ (x : n → ℂ) (y : q → ℂ) (z : n → ℂ),
      (vec3 x y z ≠ 0 ∧
          (pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal *ᵥ vec3 x y z = lam • vec3 x y z) ↔
        y ≠ 0 ∧
          x = (lam - 1)⁻¹ • ((A₁ᵀ * A₁)⁻¹.map Complex.ofReal *ᵥ (A₂ᵀ.map Complex.ofReal *ᵥ y)) ∧
          z = A₂ᵀ.map Complex.ofReal *ᵥ y ∧
          (1 - (α : ℂ) * lam) • (A₂.map Complex.ofReal *ᵥ x) = (lam - 1) • y) ∧
    (α = 1 ∧ lam = 1 → ∀ (x : n → ℂ) (y : q → ℂ) (z : n → ℂ),
      (vec3 x y z ≠ 0 ∧
          (pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal *ᵥ vec3 x y z = lam • vec3 x y z) ↔
        (x ≠ 0 ∨ y ≠ 0) ∧ z = 0) ∧
    (α ≠ 1 ∧ lam = 1 → ∀ (x : n → ℂ) (y : q → ℂ) (z : n → ℂ),
      (vec3 x y z ≠ 0 ∧
          (pbsPrecondMatrix A₁ A₂ α).map Complex.ofReal *ᵥ vec3 x y z = lam • vec3 x y z) ↔
        (x ≠ 0 ∨ y ≠ 0) ∧ z = 0 ∧ x ∈ LinearMap.ker (A₂.map Complex.ofReal).mulVecLin) := by
  refine ⟨fun hlam x y z ↦ pbsPrecondMatrix_map_ofReal_eigenvector_ne_one_iff A₂ α hA₁ hlam x y z,
    ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩ x y z
    exact pbsPrecondMatrix_map_ofReal_one_eigenvector_one_iff A₂ hA₁ x y z
  · rintro ⟨hα, rfl⟩ x y z
    have hP := posDef_transpose_mul_self_of_posDef_sub hSPD
    have hPC : IsUnit ((A₁.map Complex.ofReal)ᵀ * A₁.map Complex.ofReal) := by
      rw [transpose_map_ofReal_mul]
      exact isUnit_map_ofReal_iff.mpr hP.isUnit
    have hαC : (α : ℂ) ≠ 1 := by exact_mod_cast hα
    rw [pbsPrecondMatrix_map_ofReal A₁ A₂ α hP.isUnit]
    exact pbsPrecondMatrix_eigenvector_one_iff_of_ne_one (A₁.map Complex.ofReal)
      (A₂.map Complex.ofReal) hPC hαC x y z

end ComplexificationCorollaries

end EigenpairDistribution

end Papers.arxiv_2507_16938
