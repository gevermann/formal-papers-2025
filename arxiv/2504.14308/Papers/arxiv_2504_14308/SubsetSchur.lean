module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Jianzhou Liu, Wenlong Zeng, "The
   Schur complements for $SDD_{1}$ matrices and their application to linear complementarity
   problems", arXiv:2504.14308, https://arxiv.org/abs/2504.14308. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Finset-Indexed Subset Schur Complements and SDD Inverse Bounds

Auxiliary matrix-theoretic infrastructure inside `Papers.«arxiv-2504.14308»` bridging the upstream
H-matrix, M-matrix, P-matrix, and diagonal-dominance carriers (`PaperLib.LinearAlgebra.Matrix.*`)
to `Finset`-indexed principal submatrix blocks and Schur complements:

1. **Entrywise monotonicity, block `L∞` operator norms, and comparison helpers**:
   `mulVec_mono_of_isEntrywiseNonneg`, `mul_mono_left_of_isEntrywiseNonneg`,
   `mul_mono_right_of_isEntrywiseNonneg`, `linfty_opNorm_entrywiseAbs`,
   `linfty_opNorm_eq_norm_entrywiseAbs_mulVec_one`, `linfty_opNorm_le_of_norm_le`,
   `linfty_opNorm_submatrix_equiv`, `linfty_opNorm_fromBlocks_eq_max`,
   `linfty_opNorm_fromBlocks_zero₁₂_mul`, `linfty_opNorm_fromBlocks_one_upper`,
   `offDiagRowSum_comparisonMatrix`, `rowDomMargin_comparisonMatrix`,
   `isStrictlyRowDiagDominant_comparisonMatrix_iff`,
   `inv_mulVec_le_of_isNonsingularMMatrix_of_le_mulVec`, `le_of_isNonsingularMMatrix_mulVec_le`,
   `isHMatrix_isUnit_comparisonMatrix`, and `isHMatrix_one_sub_diagonal_add_diagonal_mul`.
2. **Finset-indexed submatrix blocks and subset Schur complements**:
   `finsetSumComplEquiv`, `submatrixBlock`, `subsetSchur`,
   `mul_submatrix_finsetSumComplEquiv_mul`, `det_eq_det_submatrixBlock_mul_det_subsetSchur`,
   `isUnit_iff_isUnit_subsetSchur`, `inv_submatrix_finsetSumComplEquiv`,
   `inv_subsetSchur_eq_submatrixBlock_inv`, `linfty_opNorm_inv_le_of_subsetSchur`,
   `linfty_opNorm_inv_le_of_subsetSchur_nonempty`,
   `linfty_opNorm_inv_le_of_subsetSchur_mul_fromCols`,
   `linfty_opNorm_inv_le_of_subsetSchur_mul`, and the Crabtree–Haynsworth quotient formula
   `subsetSchur_quotient`.
3. **Schur-complement class inheritance and SDD inverse `L∞` bounds**:
   `sub_le_norm_subsetSchur_apply`, `norm_subsetSchur_apply_le`,
   `subsetSchur_comparisonMatrix_le`, `isNonsingularMMatrix_subsetSchur`,
   `isHMatrix_subsetSchur`, `isStrictlyRowDiagDominant_submatrixBlock`,
   `isStrictlyRowDiagDominant_subsetSchur`,
   `linfty_opNorm_inv_mul_le_of_isStrictlyRowDiagDominant_of_le`, and
   `linfty_opNorm_inv_le_of_isStrictlyRowDiagDominant`.

## Main declarations

* `finsetSumComplEquiv`, `submatrixBlock`, `subsetSchur`, `subsetDiffInCompl`,
  `subsetDiffInSub`, `subsetSchurMidEquiv`, `subsetSchurComplEquiv`.
* `det_eq_det_submatrixBlock_mul_det_subsetSchur`, `subsetSchur_quotient`,
  `linfty_opNorm_inv_le_of_subsetSchur_nonempty`,
  `linfty_opNorm_inv_le_of_subsetSchur_mul_fromCols`,
  `linfty_opNorm_inv_le_of_subsetSchur_mul`.
* `sub_le_norm_subsetSchur_apply`, `norm_subsetSchur_apply_le`,
  `isNonsingularMMatrix_subsetSchur`, `isHMatrix_subsetSchur`,
  `isStrictlyRowDiagDominant_subsetSchur`.
* `linfty_opNorm_inv_mul_le_of_isStrictlyRowDiagDominant_of_le`,
  `linfty_opNorm_inv_le_of_isStrictlyRowDiagDominant`.

## Source correspondence

Supports Sections 1–6 of `SDD1_matrices_and_prior_construction_of_Schur_complements.tex`
(`arXiv:2504.14308v1`), specifically Lemma 2.1 and Lemmas 2.3–2.5 (`\label{Lemma 2.1}` and
`\label{Lemma 2.2}`–`\label{Lemma 2.4}`), the Schur-complement inverse splittings
(`\label{new 3}`, `\label{XY4.1}`, `\label{ZJFS}`, `\label{Schur infinity 2}`), and the
Liu–Zhang–Liu and Yong SDD inverse bounds (Lemmas 4.1–4.2, `\label{Lemma 5.1}`,
`\label{Lemma 5.2}`).
-/

@[expose] public section

open Matrix
open scoped Matrix NNReal

namespace Papers.arxiv_2504_14308

/-! ### 1. Entrywise monotonicity, block `L∞` operator norms, and comparison helpers -/

section EntrywiseMono
variable {l m n R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- Left multiplication of vectors by an entrywise nonnegative matrix is monotone. -/
theorem mulVec_mono_of_isEntrywiseNonneg [Fintype n] {C : Matrix m n R}
    (hC : C.IsEntrywiseNonneg) {x y : n → R} (hxy : x ≤ y) : C *ᵥ x ≤ C *ᵥ y := fun i ↦
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hC i j)

/-- Right matrix multiplication by an entrywise nonnegative matrix preserves entrywise order. -/
theorem mul_mono_left_of_isEntrywiseNonneg [Fintype m] {C : Matrix m n R}
    (hC : C.IsEntrywiseNonneg) {A B : Matrix l m R} (hAB : ∀ i j, A i j ≤ B i j) (i : l) (j : n) :
    (A * C) i j ≤ (B * C) i j :=
  Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hAB i k) (hC k j)

/-- Left matrix multiplication by an entrywise nonnegative matrix preserves entrywise order. -/
theorem mul_mono_right_of_isEntrywiseNonneg [Fintype m] {C : Matrix l m R}
    (hC : C.IsEntrywiseNonneg) {A B : Matrix m n R} (hAB : ∀ i j, A i j ≤ B i j) (i : l) (j : n) :
    (C * A) i j ≤ (C * B) i j :=
  Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hAB k j) (hC i k)

end EntrywiseMono

section LinftyOpNorm
open scoped Matrix.Norms.Operator

private lemma coe_nnnorm_sum_eq_sum_norm {n R : Type*} [SeminormedAddCommGroup R] [Fintype n]
    (f : n → R) : ((∑ j : n, ‖f j‖₊ : ℝ≥0) : ℝ) = ∑ j : n, ‖f j‖ := by
  simp [NNReal.coe_sum]

/-- In `Matrix.Norms.Operator`, `‖A.entrywiseAbs‖ = ‖A‖`. -/
theorem linfty_opNorm_entrywiseAbs {m n R : Type*} [SeminormedAddCommGroup R] [Fintype m]
    [Fintype n] (A : Matrix m n R) : ‖A.entrywiseAbs‖ = ‖A‖ := by
  rw [linfty_opNorm_def, linfty_opNorm_def]; congr 1
  exact Finset.sup_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Subtype.ext (by simp)

/-- For an entrywise nonnegative real matrix `M`, its `L∞` operator norm equals `‖M *ᵥ 1‖`. -/
theorem linfty_opNorm_eq_norm_mulVec_one_of_isEntrywiseNonneg {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hM : M.IsEntrywiseNonneg) : ‖M‖ = ‖M *ᵥ fun _ ↦ (1 : ℝ)‖ := by
  rw [linfty_opNorm_def, Pi.norm_def]; congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  have hsum : (M *ᵥ fun _ ↦ (1 : ℝ)) i = ∑ j : n, M i j := by simp [mulVec, dotProduct]
  have hlhs : ((∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) = ∑ j : n, M i j :=
    (coe_nnnorm_sum_eq_sum_norm fun j ↦ M i j).trans
      (Finset.sum_congr rfl fun j _ ↦ Real.norm_of_nonneg (hM i j))
  have hrhs : ((‖(M *ᵥ fun _ ↦ (1 : ℝ)) i‖₊ : ℝ≥0) : ℝ) = ∑ j : n, M i j := by
    rw [coe_nnNorm, hsum, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ hM i j)]
  exact Subtype.ext (hlhs.trans hrhs.symm)

/-- In `Matrix.Norms.Operator`, `‖A‖ = ‖A.entrywiseAbs *ᵥ 1‖`. -/
theorem linfty_opNorm_eq_norm_entrywiseAbs_mulVec_one {m n R : Type*} [SeminormedAddCommGroup R]
    [Fintype m] [Fintype n] (A : Matrix m n R) : ‖A‖ = ‖A.entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)‖ := by
  rw [← linfty_opNorm_entrywiseAbs]
  exact linfty_opNorm_eq_norm_mulVec_one_of_isEntrywiseNonneg fun _ _ ↦ norm_nonneg _

/-- Monotonicity of the `L∞` operator norm under entrywise domination by a real matrix. -/
theorem linfty_opNorm_le_of_norm_le {m n R : Type*} [SeminormedAddCommGroup R] [Fintype m]
    [Fintype n] {A : Matrix m n R} {B : Matrix m n ℝ} (h : ∀ i j, ‖A i j‖ ≤ B i j) :
    ‖A‖ ≤ ‖B‖ := by
  rw [linfty_opNorm_def, linfty_opNorm_def, NNReal.coe_le_coe]
  exact Finset.sup_mono_fun fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    Subtype.coe_le_coe.mp ((h i j).trans (le_abs_self (B i j)))

/-- Simultaneous row and column bijections preserve the `L∞` operator norm. -/
theorem linfty_opNorm_submatrix_equiv {l m n p R : Type*} [SeminormedAddCommGroup R]
    [Fintype l] [Fintype m] [Fintype n] [Fintype p] (A : Matrix m n R) (er : l ≃ m) (ec : p ≃ n) :
    ‖A.submatrix er ec‖ = ‖A‖ := by
  rw [linfty_opNorm_def, linfty_opNorm_def]; congr 1
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun r _ ↦ ?_)
  · exact (Equiv.sum_comp ec fun k ↦ ‖A (er i) k‖₊).trans_le
      (Finset.le_sup (f := fun r ↦ ∑ k : n, ‖A r k‖₊) (Finset.mem_univ (er i)))
  · have hsum : (∑ k : n, ‖A r k‖₊) = ∑ j : p, ‖A (er (er.symm r)) (ec j)‖₊ := by
      rw [er.apply_symm_apply]; exact (Equiv.sum_comp ec fun k ↦ ‖A r k‖₊).symm
    exact hsum.trans_le
      (Finset.le_sup (f := fun i ↦ ∑ j : p, ‖A (er i) (ec j)‖₊) (Finset.mem_univ (er.symm r)))

/-- The `L∞` operator norm of `fromBlocks A B C D` equals `max ‖fromCols A B‖ ‖fromCols C D‖`. -/
theorem linfty_opNorm_fromBlocks_eq_max {m₁ m₂ n₁ n₂ R : Type*} [SeminormedAddCommGroup R]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] (A : Matrix m₁ n₁ R) (B : Matrix m₁ n₂ R)
    (C : Matrix m₂ n₁ R) (D : Matrix m₂ n₂ R) :
    ‖fromBlocks A B C D‖ = max ‖fromCols A B‖ ‖fromCols C D‖ := by
  rw [linfty_opNorm_def, linfty_opNorm_def, linfty_opNorm_def, ← NNReal.coe_max]; congr 1
  let f : m₁ ⊕ m₂ → ℝ≥0 := fun i ↦ ∑ j : n₁ ⊕ n₂, ‖fromBlocks A B C D i j‖₊
  have hinl : ∀ i : m₁, f (Sum.inl i) = ∑ j : n₁ ⊕ n₂, ‖fromCols A B i j‖₊ := fun i ↦
    Finset.sum_congr rfl fun j _ ↦ by cases j <;> rfl
  have hinr : ∀ i : m₂, f (Sum.inr i) = ∑ j : n₁ ⊕ n₂, ‖fromCols C D i j‖₊ := fun i ↦
    Finset.sum_congr rfl fun j _ ↦ by cases j <;> rfl
  refine le_antisymm (Finset.sup_le fun x _ ↦ ?_) (max_le (Finset.sup_le fun i _ ↦ ?_)
      (Finset.sup_le fun i _ ↦ ?_))
  · cases x with
    | inl i => exact (hinl i).le.trans ((Finset.le_sup (f := fun i ↦ ∑ j, ‖fromCols A B i j‖₊)
        (Finset.mem_univ i)).trans (le_max_left _ _))
    | inr i => exact (hinr i).le.trans ((Finset.le_sup (f := fun i ↦ ∑ j, ‖fromCols C D i j‖₊)
        (Finset.mem_univ i)).trans (le_max_right _ _))
  · exact (hinl i).symm.le.trans (Finset.le_sup (f := f) (Finset.mem_univ (Sum.inl i)))
  · exact (hinr i).symm.le.trans (Finset.le_sup (f := f) (Finset.mem_univ (Sum.inr i)))

/-- Exact `L∞` operator-norm splitting for `fromBlocks P 0 (Q * L) Q`. -/
theorem linfty_opNorm_fromBlocks_zero₁₂_mul {m n R : Type*} [SeminormedRing R] [Fintype m]
    [Fintype n] [DecidableEq n] (P : Matrix m m R) (Q : Matrix n n R) (L : Matrix n m R) :
    ‖fromBlocks P (0 : Matrix m n R) (Q * L) Q‖ = max ‖P‖ ‖Q * fromCols L (1 : Matrix n n R)‖ := by
  rw [linfty_opNorm_fromBlocks_eq_max, mul_fromCols, Matrix.mul_one]
  congr 1; rw [linfty_opNorm_def, linfty_opNorm_def]; congr 1
  exact Finset.sup_congr rfl fun _ _ ↦ by simp [Fintype.sum_sum_type]

/-- Exact `L∞` operator norm of `fromBlocks 1 U 0 1` when `Nonempty m`: `1 + ‖U‖`. -/
theorem linfty_opNorm_fromBlocks_one_upper {m n R : Type*} [SeminormedRing R] [NormOneClass R]
    [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] (U : Matrix m n R) :
    ‖fromBlocks (1 : Matrix m m R) U 0 (1 : Matrix n n R)‖ = 1 + ‖U‖ := by
  rw [linfty_opNorm_fromBlocks_eq_max]
  have h1m : ∀ i : m, ∑ j : m, ‖(1 : Matrix m m R) i j‖₊ = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
  have htop : ‖fromCols (1 : Matrix m m R) U‖ = 1 + ‖U‖ := by
    rw [linfty_opNorm_def, linfty_opNorm_def]
    have hrow : ∀ i : m, (∑ j : m ⊕ n, ‖fromCols (1 : Matrix m m R) U i j‖₊) =
        1 + ∑ k : n, ‖U i k‖₊ := fun i ↦ by simp [Fintype.sum_sum_type, h1m i]
    have hsup : ((Finset.univ : Finset m).sup fun i ↦ ∑ j, ‖fromCols (1 : Matrix m m R) U i j‖₊) =
        1 + (Finset.univ : Finset m).sup fun i ↦ ∑ k : n, ‖U i k‖₊ := by
      simp_rw [hrow]
      refine le_antisymm (Finset.sup_le fun i _ ↦ add_le_add le_rfl
        (Finset.le_sup (f := fun r ↦ ∑ k : n, ‖U r k‖₊) (Finset.mem_univ i))) ?_
      obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun r : m ↦ ∑ k : n, ‖U r k‖₊)
      rw [hi₁]; exact Finset.le_sup (f := fun i ↦ 1 + ∑ k : n, ‖U i k‖₊) (Finset.mem_univ i₁)
    rw [hsup, NNReal.coe_add, NNReal.coe_one]
  have hbot : ‖fromCols (0 : Matrix n m R) (1 : Matrix n n R)‖ ≤ 1 + ‖U‖ := by
    rw [linfty_opNorm_def]
    have hle1 : (((Finset.univ : Finset n).sup fun i ↦
        ∑ j : m ⊕ n, ‖fromCols (0 : Matrix n m R) (1 : Matrix n n R) i j‖₊ : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast Finset.sup_le fun i _ ↦ by
        rw [Fintype.sum_sum_type]
        have h0 : (∑ x : m, ‖fromCols (0 : Matrix n m R) (1 : Matrix n n R) i (Sum.inl x)‖₊) = 0 :=
          by simp
        have h1 : (∑ x : n, ‖fromCols (0 : Matrix n m R) (1 : Matrix n n R) i (Sum.inr x)‖₊) = 1 :=
          by simp only [fromCols_apply_inr]; rw [Finset.sum_eq_single i
              (fun j _ hji ↦ by simp [Ne.symm hji]) (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
        rw [h0, h1, zero_add]
    linarith [norm_nonneg U]
  rw [htop, max_eq_left hbot]

end LinftyOpNorm

section ComparisonAndMMatrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Off-diagonal row sum of `A.comparisonMatrix` equals `A.offDiagRowSum`. -/
theorem offDiagRowSum_comparisonMatrix {R : Type*} [SeminormedAddCommGroup R]
    (A : Matrix ι ι R) (i : ι) : A.comparisonMatrix.offDiagRowSum i = A.offDiagRowSum i := by
  rw [offDiagRowSum_def, offDiagRowSum_def]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]

/-- Row diagonal-dominance margin of `A.comparisonMatrix` equals `A.rowDomMargin`. -/
theorem rowDomMargin_comparisonMatrix {R : Type*} [SeminormedAddCommGroup R]
    (A : Matrix ι ι R) (i : ι) : A.comparisonMatrix.rowDomMargin i = A.rowDomMargin i := by
  simp [rowDomMargin_def, offDiagRowSum_comparisonMatrix]

/-- Strict row diagonal dominance of `A.comparisonMatrix` is equivalent to that of `A`. -/
theorem isStrictlyRowDiagDominant_comparisonMatrix_iff {R : Type*} [SeminormedAddCommGroup R]
    {A : Matrix ι ι R} :
    A.comparisonMatrix.IsStrictlyRowDiagDominant ↔ A.IsStrictlyRowDiagDominant := by
  simp [isStrictlyRowDiagDominant_iff, offDiagRowSum_comparisonMatrix]

/-- Prior-construction comparison principle: `x ≤ M *ᵥ y → M⁻¹ *ᵥ x ≤ y` for nonsingular
M-matrices `M`. -/
theorem inv_mulVec_le_of_isNonsingularMMatrix_of_le_mulVec {M : Matrix ι ι ℝ}
    (hM : M.IsNonsingularMMatrix) {x y : ι → ℝ} (hxy : x ≤ M *ᵥ y) : M⁻¹ *ᵥ x ≤ y := by
  have hle := mulVec_mono_of_isEntrywiseNonneg hM.inv_isEntrywiseNonneg hxy
  rwa [mulVec_mulVec, nonsing_inv_mul M hM.det_ne_zero.isUnit, one_mulVec] at hle

/-- Inverse monotonicity of nonsingular M-matrices: `M *ᵥ x ≤ M *ᵥ y` implies `x ≤ y`. -/
theorem le_of_isNonsingularMMatrix_mulVec_le {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix)
    {x y : ι → ℝ} (hxy : M *ᵥ x ≤ M *ᵥ y) : x ≤ y := by
  simpa [mulVec_mulVec, nonsing_inv_mul M hM.det_ne_zero.isUnit] using
    inv_mulVec_le_of_isNonsingularMMatrix_of_le_mulVec hM hxy

/-- For an H-matrix `A`, `A.comparisonMatrix` is a unit. -/
theorem isHMatrix_isUnit_comparisonMatrix {R : Type*} [Norm R] {A : Matrix ι ι R}
    (hA : A.IsHMatrix) : IsUnit A.comparisonMatrix :=
  hA.isNonsingularMMatrix.isUnit

/-- For an H-matrix `A`, `(A.comparisonMatrix)⁻¹` is entrywise nonnegative. -/
theorem isHMatrix_inv_comparisonMatrix_isEntrywiseNonneg {R : Type*} [Norm R] {A : Matrix ι ι R}
    (hA : A.IsHMatrix) : (A.comparisonMatrix)⁻¹.IsEntrywiseNonneg :=
  hA.isNonsingularMMatrix.inv_isEntrywiseNonneg

/-- Chen–Xiang convex diagonal scaling closure: for an H-matrix `A : Matrix ι ι 𝕜` with real
nonnegative diagonal entries and weights `d i ∈ [0, 1]`, `1 - diagonal d + diagonal d * A` is an
H-matrix. -/
theorem isHMatrix_one_sub_diagonal_add_diagonal_mul {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜}
    (hA : A.IsHMatrix) (hdiag_re : ∀ i, 0 ≤ RCLike.re (A i i))
    (hdiag_im : ∀ i, RCLike.im (A i i) = 0) {d : ι → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    (1 - diagonal (fun i ↦ (d i : 𝕜)) + diagonal (fun i ↦ (d i : 𝕜)) * A).IsHMatrix := by
  let B : Matrix ι ι 𝕜 := 1 - diagonal (fun i ↦ (d i : 𝕜)) + diagonal (fun i ↦ (d i : 𝕜)) * A
  obtain ⟨w, hw, hMw⟩ := (isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos A).mp hA
  refine (isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos B).mpr ⟨w, hw, fun i ↦ ?_⟩
  have hArr : ∀ r : ι, A r r = (‖A r r‖ : 𝕜) := fun r ↦ by
    have h1 : A r r = (RCLike.re (A r r) : 𝕜) :=
      RCLike.ext (RCLike.ofReal_re _).symm (by simp [hdiag_im r])
    have h2 : ‖A r r‖ = RCLike.re (A r r) :=
      (congrArg norm h1).trans ((RCLike.norm_ofReal _).trans (abs_of_nonneg (hdiag_re r)))
    exact h1.trans (congrArg _ h2.symm)
  have hB_comp : B.comparisonMatrix = 1 - diagonal d + diagonal d * A.comparisonMatrix := by
    ext r c; rcases eq_or_ne r c with rfl | hrc
    · have hnn : 0 ≤ 1 - d r + d r * ‖A r r‖ :=
        add_nonneg (sub_nonneg.mpr (hd r).2) (mul_nonneg (hd r).1 (norm_nonneg _))
      have hBrr : B r r = ((1 - d r + d r * ‖A r r‖ : ℝ) : 𝕜) := by
        change (1 : Matrix ι ι 𝕜) r r - (diagonal fun i ↦ (d i : 𝕜)) r r +
          (diagonal (fun i ↦ (d i : 𝕜)) * A) r r = _
        rw [one_apply_eq, diagonal_apply_eq, Matrix.diagonal_mul]
        nth_rw 1 [hArr r]; push_cast; ring
      rw [comparisonMatrix_apply_self, hBrr, RCLike.norm_ofReal, abs_of_nonneg hnn]
      change _ = (1 : Matrix ι ι ℝ) r r - (diagonal d) r r + (diagonal d * A.comparisonMatrix) r r
      rw [one_apply_eq, diagonal_apply_eq, Matrix.diagonal_mul, comparisonMatrix_apply_self]
    · have hBrc : B r c = (d r : 𝕜) * A r c := by
        change (1 : Matrix ι ι 𝕜) r c - (diagonal fun i ↦ (d i : 𝕜)) r c +
          (diagonal (fun i ↦ (d i : 𝕜)) * A) r c = _
        rw [one_apply_ne hrc, diagonal_apply_ne _ hrc, Matrix.diagonal_mul, sub_zero, zero_add]
      rw [comparisonMatrix_apply_ne _ hrc, hBrc, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (hd r).1]
      change _ = (1 : Matrix ι ι ℝ) r c - (diagonal d) r c + (diagonal d * A.comparisonMatrix) r c
      rw [one_apply_ne hrc, diagonal_apply_ne _ hrc, Matrix.diagonal_mul,
        comparisonMatrix_apply_ne _ hrc]; ring
  have hBw : (B.comparisonMatrix *ᵥ w) i =
      (1 - d i) * w i + d i * (A.comparisonMatrix *ᵥ w) i := by
    have hdw : ∀ u : ι → ℝ, (diagonal d *ᵥ u) i = d i * u i := fun u ↦ mulVec_diagonal d u i
    rw [hB_comp, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec]
    change w i - (diagonal d *ᵥ w) i + (diagonal d *ᵥ (A.comparisonMatrix *ᵥ w)) i = _
    rw [hdw, hdw, sub_mul, one_mul]
  rw [hBw]
  rcases eq_or_lt_of_le (hd i).1 with hdi0 | hdi_pos
  · rw [← hdi0]; linarith [hw i]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hd i).2) (hw i).le)
      (mul_pos hdi_pos (hMw i))

end ComparisonAndMMatrix

/-! ### 2. Finset-indexed submatrix blocks and subset Schur complements -/

section SubsetSchur
section SubmatrixBlock

/-- Canonical bijection `↥α ⊕ ↥(αᶜ) ≃ ι` induced by `α : Finset ι`. -/
def finsetSumComplEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (α : Finset ι) :
    ↥α ⊕ ↥(αᶜ) ≃ ι where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := if hx : x ∈ α then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
  left_inv
    | Sum.inl ⟨x, hx⟩ => by simp [hx]
    | Sum.inr ⟨x, hx⟩ => by simp [Finset.mem_compl.mp hx]
  right_inv x := by by_cases hx : x ∈ α <;> simp [hx]

/-- Left-summand evaluation of `finsetSumComplEquiv`. -/
@[simp, grind =] theorem finsetSumComplEquiv_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Finset ι) (x : ↥α) : finsetSumComplEquiv α (Sum.inl x) = x.1 := rfl

/-- Right-summand evaluation of `finsetSumComplEquiv`. -/
@[simp, grind =] theorem finsetSumComplEquiv_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Finset ι) (x : ↥(αᶜ)) : finsetSumComplEquiv α (Sum.inr x) = x.1 := rfl

/-- The `α × β` submatrix block `A[α, β] : Matrix ↥α ↥β R` of `A : Matrix ι ι R`. -/
def submatrixBlock {ι R : Type*} (A : Matrix ι ι R) (α β : Finset ι) : Matrix ↥α ↥β R :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `submatrixBlock`. -/
theorem submatrixBlock_def {ι R : Type*} (A : Matrix ι ι R) (α β : Finset ι) :
    submatrixBlock A α β = A.submatrix Subtype.val Subtype.val := rfl

/-- Entrywise evaluation of `submatrixBlock`. -/
@[simp, grind =] theorem submatrixBlock_apply {ι R : Type*} (A : Matrix ι ι R) (α β : Finset ι)
    (i : ↥α) (j : ↥β) : submatrixBlock A α β i j = A i.1 j.1 := rfl

/-- Transposition commutes with `submatrixBlock`. -/
@[simp, grind =] theorem submatrixBlock_transpose {ι R : Type*} (A : Matrix ι ι R)
    (α β : Finset ι) : submatrixBlock Aᵀ α β = (submatrixBlock A β α)ᵀ := rfl

/-- `entrywiseAbs` commutes with `submatrixBlock`. -/
@[simp, grind =] theorem entrywiseAbs_submatrixBlock {ι R : Type*} [Norm R] (A : Matrix ι ι R)
    (α β : Finset ι) : (submatrixBlock A α β).entrywiseAbs = submatrixBlock A.entrywiseAbs α β :=
  rfl

/-- `comparisonMatrix` commutes with principal `submatrixBlock`. -/
@[simp, grind =] theorem comparisonMatrix_submatrixBlock {ι R : Type*} [DecidableEq ι] [Norm R]
    (A : Matrix ι ι R) (α : Finset ι) :
    (submatrixBlock A α α).comparisonMatrix = submatrixBlock A.comparisonMatrix α α :=
  comparisonMatrix_submatrix_of_injective A Subtype.val_injective

/-- Determinant of a principal `submatrixBlock` equals `Matrix.principalMinor`. -/
theorem det_submatrixBlock_self {ι R : Type*} [DecidableEq ι] [CommRing R] (A : Matrix ι ι R)
    (α : Finset ι) : (submatrixBlock A α α).det = A.principalMinor α :=
  (principalMinor_def A α).symm

/-- Reindexing `A` along `finsetSumComplEquiv α` decomposes `A` into its four subset blocks. -/
theorem submatrix_finsetSumComplEquiv {ι R : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R)
    (α : Finset ι) :
    A.submatrix (finsetSumComplEquiv α) (finsetSumComplEquiv α) =
      fromBlocks (submatrixBlock A α α) (submatrixBlock A α αᶜ)
        (submatrixBlock A αᶜ α) (submatrixBlock A αᶜ αᶜ) := by ext (i | i) (j | j) <;> rfl

end SubmatrixBlock

section SchurIdentities
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The **subset Schur complement** `A / α : Matrix ↥(αᶜ) ↥(αᶜ) R` of `A` with respect to
`α : Finset ι`, defined as `A[αᶜ, αᶜ] - A[αᶜ, α] * A[α, α]⁻¹ * A[α, αᶜ]`. -/
noncomputable def subsetSchur (A : Matrix ι ι R) (α : Finset ι) : Matrix ↥(αᶜ) ↥(αᶜ) R :=
  submatrixBlock A αᶜ αᶜ -
    submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ

/-- Definitional expansion of `subsetSchur`. -/
theorem subsetSchur_def (A : Matrix ι ι R) (α : Finset ι) :
    subsetSchur A α = submatrixBlock A αᶜ αᶜ -
      submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ := rfl

/-- Entrywise evaluation of `subsetSchur`. -/
@[simp, grind =] theorem subsetSchur_apply (A : Matrix ι ι R) (α : Finset ι) (i j : ↥(αᶜ)) :
    subsetSchur A α i j = A i.1 j.1 -
      (submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ) i j := rfl

/-- Transposition commutes with `subsetSchur`. -/
theorem subsetSchur_transpose (A : Matrix ι ι R) (α : Finset ι) :
    subsetSchur Aᵀ α = (subsetSchur A α)ᵀ := by
  simp [subsetSchur_def, transpose_nonsing_inv, Matrix.mul_assoc]

/-- Block LDU elimination identity for `subsetSchur` when `submatrixBlock A α α` is a unit. -/
theorem mul_submatrix_finsetSumComplEquiv_mul {A : Matrix ι ι R} {α : Finset ι}
    (hα : IsUnit (submatrixBlock A α α)) :
    fromBlocks (1 : Matrix ↥α ↥α R) 0 (-submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹)
        (1 : Matrix ↥(αᶜ) ↥(αᶜ) R) *
      A.submatrix (finsetSumComplEquiv α) (finsetSumComplEquiv α) *
      fromBlocks (1 : Matrix ↥α ↥α R) (-(submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ) 0
        (1 : Matrix ↥(αᶜ) ↥(αᶜ) R) =
      fromBlocks (submatrixBlock A α α) 0 0 (subsetSchur A α) := by
  have hdet : IsUnit (submatrixBlock A α α).det := (isUnit_iff_isUnit_det _).mp hα
  have hmul : submatrixBlock A α α * (submatrixBlock A α α)⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hmul' : (submatrixBlock A α α)⁻¹ * submatrixBlock A α α = 1 := nonsing_inv_mul _ hdet
  rw [submatrix_finsetSumComplEquiv, subsetSchur_def]
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, Matrix.neg_mul, Matrix.mul_neg]
  have h12 : -(submatrixBlock A α α * ((submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ)) +
      submatrixBlock A α αᶜ = 0 := by
    rw [← Matrix.mul_assoc, hmul, Matrix.one_mul, neg_add_cancel]
  have h21 : -(submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹ * submatrixBlock A α α) +
      submatrixBlock A αᶜ α = 0 := by
    rw [Matrix.mul_assoc, hmul', Matrix.mul_one, neg_add_cancel]
  rw [h12, h21, Matrix.zero_mul, neg_zero, zero_add, add_comm, ← sub_eq_add_neg]

/-- Schur's determinant formula for an arbitrary subset `α : Finset ι` with invertible principal
block `submatrixBlock A α α`: `A.det = (submatrixBlock A α α).det * (subsetSchur A α).det`. -/
theorem det_eq_det_submatrixBlock_mul_det_subsetSchur {A : Matrix ι ι R} {α : Finset ι}
    (hα : IsUnit (submatrixBlock A α α)) :
    A.det = (submatrixBlock A α α).det * (subsetSchur A α).det := by
  have h := congrArg Matrix.det (mul_submatrix_finsetSumComplEquiv_mul hα)
  rw [det_mul, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂,
    det_one, det_one, one_mul, one_mul, mul_one, det_submatrix_equiv_self] at h
  exact h

/-- Principal-minor form of Schur's determinant formula. -/
theorem det_eq_principalMinor_mul_det_subsetSchur {A : Matrix ι ι R} {α : Finset ι}
    (hα : IsUnit (submatrixBlock A α α)) :
    A.det = A.principalMinor α * (subsetSchur A α).det := by
  rw [← det_submatrixBlock_self]; exact det_eq_det_submatrixBlock_mul_det_subsetSchur hα

/-- When `submatrixBlock A α α` is invertible, `A` is invertible iff `subsetSchur A α` is. -/
theorem isUnit_iff_isUnit_subsetSchur {A : Matrix ι ι R} {α : Finset ι}
    (hα : IsUnit (submatrixBlock A α α)) : IsUnit A ↔ IsUnit (subsetSchur A α) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det,
    det_eq_det_submatrixBlock_mul_det_subsetSchur hα]
  exact ⟨isUnit_of_mul_isUnit_right, fun h ↦ ((isUnit_iff_isUnit_det _).mp hα).mul h⟩

/-- Block inverse factorization via `subsetSchur` when `submatrixBlock A α α` and `A` are units. -/
theorem inv_submatrix_finsetSumComplEquiv {A : Matrix ι ι R} {α : Finset ι}
    (hα : IsUnit (submatrixBlock A α α)) (hA : IsUnit A) :
    (A⁻¹).submatrix (finsetSumComplEquiv α) (finsetSumComplEquiv α) =
      fromBlocks (1 : Matrix ↥α ↥α R) (-(submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ) 0
        (1 : Matrix ↥(αᶜ) ↥(αᶜ) R) *
      fromBlocks (submatrixBlock A α α)⁻¹ 0 0 (subsetSchur A α)⁻¹ *
      fromBlocks (1 : Matrix ↥α ↥α R) 0 (-submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹)
        (1 : Matrix ↥(αᶜ) ↥(αᶜ) R) := by
  let e := finsetSumComplEquiv α
  let X := fromBlocks (1 : Matrix ↥α ↥α R) 0 (-submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹)
    (1 : Matrix ↥(αᶜ) ↥(αᶜ) R)
  let Xinv := fromBlocks (1 : Matrix ↥α ↥α R) 0 (submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹)
    (1 : Matrix ↥(αᶜ) ↥(αᶜ) R)
  let Y := fromBlocks (1 : Matrix ↥α ↥α R) (-(submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ) 0
    (1 : Matrix ↥(αᶜ) ↥(αᶜ) R)
  let Dinv := fromBlocks (submatrixBlock A α α)⁻¹ 0 0 (subsetSchur A α)⁻¹
  have hXinvX : Xinv * X = 1 := by
    simp [Xinv, X, fromBlocks_multiply, Matrix.neg_mul, fromBlocks_one]
  have hS : IsUnit (subsetSchur A α) := (isUnit_iff_isUnit_subsetSchur hα).mp hA
  have hDDinv : fromBlocks (submatrixBlock A α α) 0 0 (subsetSchur A α) * Dinv = 1 := by
    simp [Dinv, fromBlocks_multiply, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hα),
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS), fromBlocks_one]
  have hXMY := mul_submatrix_finsetSumComplEquiv_mul hα
  have hright : A.submatrix e e * (Y * Dinv * X) = 1 := by
    calc A.submatrix e e * (Y * Dinv * X)
        = (Xinv * X) * A.submatrix e e * Y * Dinv * X := by
          rw [hXinvX, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = Xinv * (X * A.submatrix e e * Y) * Dinv * X := by simp only [Matrix.mul_assoc]
      _ = Xinv * (fromBlocks (submatrixBlock A α α) 0 0 (subsetSchur A α) * Dinv) * X := by
          rw [hXMY]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hXinvX]
  rw [← inv_submatrix_equiv A e e, inv_eq_right_inv hright]

/-- The `(αᶜ, αᶜ)` block of `A⁻¹` equals `(subsetSchur A α)⁻¹`. -/
theorem inv_subsetSchur_eq_submatrixBlock_inv {A : Matrix ι ι R} {α : Finset ι}
    (hα : IsUnit (submatrixBlock A α α)) (hA : IsUnit A) :
    (subsetSchur A α)⁻¹ = submatrixBlock A⁻¹ αᶜ αᶜ := by
  have h := inv_submatrix_finsetSumComplEquiv hα hA
  ext i j; simpa [fromBlocks_multiply] using (congr_fun₂ h (Sum.inr i) (Sum.inr j)).symm

end SchurIdentities

section SchurNormSplit
open scoped Matrix.Norms.Operator
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- Block `L∞` norm splitting bound for `A⁻¹` via `subsetSchur`. -/
theorem linfty_opNorm_inv_le_of_subsetSchur {A : Matrix ι ι K} {α : Finset ι}
    (hα : IsUnit (submatrixBlock A α α)) (hA : IsUnit A) :
    ‖A⁻¹‖ ≤
      ‖fromBlocks (1 : Matrix ↥α ↥α K) (-(submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ) 0
          (1 : Matrix ↥(αᶜ) ↥(αᶜ) K)‖ *
        max ‖(submatrixBlock A α α)⁻¹‖
          ‖(subsetSchur A α)⁻¹ *
            fromCols (-submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹)
              (1 : Matrix ↥(αᶜ) ↥(αᶜ) K)‖ := by
  rw [← linfty_opNorm_submatrix_equiv A⁻¹ (finsetSumComplEquiv α) (finsetSumComplEquiv α),
    inv_submatrix_finsetSumComplEquiv hα hA, Matrix.mul_assoc]
  refine (linfty_opNorm_mul _ _).trans ?_; gcongr
  have hprod : fromBlocks (submatrixBlock A α α)⁻¹ 0 0 (subsetSchur A α)⁻¹ *
      fromBlocks (1 : Matrix ↥α ↥α K) 0 (-submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹)
        (1 : Matrix ↥(αᶜ) ↥(αᶜ) K) =
      fromBlocks (submatrixBlock A α α)⁻¹ 0
        ((subsetSchur A α)⁻¹ * (-submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹))
        (subsetSchur A α)⁻¹ := by simp [fromBlocks_multiply]
  rw [hprod, linfty_opNorm_fromBlocks_zero₁₂_mul]

/-- Nonempty-pivot specialization of `linfty_opNorm_inv_le_of_subsetSchur`. -/
theorem linfty_opNorm_inv_le_of_subsetSchur_nonempty {A : Matrix ι ι K} {α : Finset ι}
    (hne : α.Nonempty) (hα : IsUnit (submatrixBlock A α α)) (hA : IsUnit A) :
    ‖A⁻¹‖ ≤ (1 + ‖(submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ‖) *
      max ‖(submatrixBlock A α α)⁻¹‖
        ‖(subsetSchur A α)⁻¹ *
          fromCols (-submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹)
            (1 : Matrix ↥(αᶜ) ↥(αᶜ) K)‖ := by
  have : Nonempty ↥α := hne.coe_sort
  have hY : ‖fromBlocks (1 : Matrix ↥α ↥α K) (-(submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ) 0
      (1 : Matrix ↥(αᶜ) ↥(αᶜ) K)‖ =
      1 + ‖(submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ‖ := by
    rw [linfty_opNorm_fromBlocks_one_upper, Matrix.neg_mul, norm_neg]
  rw [← hY]; exact linfty_opNorm_inv_le_of_subsetSchur hα hA

/-- Submultiplicative `L∞` norm splitting bound for `A⁻¹` factoring `‖(subsetSchur A α)⁻¹‖` and
`‖fromCols (-submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹) 1‖`. -/
theorem linfty_opNorm_inv_le_of_subsetSchur_mul_fromCols {A : Matrix ι ι K} {α : Finset ι}
    (hα : IsUnit (submatrixBlock A α α)) (hA : IsUnit A) :
    ‖A⁻¹‖ ≤
      ‖fromBlocks (1 : Matrix ↥α ↥α K) (-(submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ) 0
          (1 : Matrix ↥(αᶜ) ↥(αᶜ) K)‖ *
        max ‖(submatrixBlock A α α)⁻¹‖
          (‖(subsetSchur A α)⁻¹‖ *
            ‖fromCols (-submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹)
              (1 : Matrix ↥(αᶜ) ↥(αᶜ) K)‖) := by
  refine (linfty_opNorm_inv_le_of_subsetSchur hα hA).trans ?_
  gcongr
  exact linfty_opNorm_mul _ _

/-- Block-factorized `L∞` norm splitting bound
`‖A⁻¹‖ ≤ ‖Y‖ * max ‖A[α, α]⁻¹‖ (‖(A / α)⁻¹‖ * ‖X‖)` for triangular elimination factors `X` and
`Y`. -/
theorem linfty_opNorm_inv_le_of_subsetSchur_mul {A : Matrix ι ι K} {α : Finset ι}
    (hα : IsUnit (submatrixBlock A α α)) (hA : IsUnit A) :
    ‖A⁻¹‖ ≤
      ‖fromBlocks (1 : Matrix ↥α ↥α K) (-(submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ) 0
          (1 : Matrix ↥(αᶜ) ↥(αᶜ) K)‖ *
        max ‖(submatrixBlock A α α)⁻¹‖
          (‖(subsetSchur A α)⁻¹‖ *
            ‖fromBlocks (1 : Matrix ↥α ↥α K) 0
              (-submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹)
              (1 : Matrix ↥(αᶜ) ↥(αᶜ) K)‖) := by
  refine (linfty_opNorm_inv_le_of_subsetSchur_mul_fromCols hα hA).trans ?_
  gcongr
  rw [linfty_opNorm_fromBlocks_eq_max]
  exact le_max_right _ _

end SchurNormSplit

section QuotientFormula
variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

/-- The subset `(α \ γ)` viewed as a `Finset` inside `↥(γᶜ)`. -/
def subsetDiffInCompl (γ α : Finset ι) : Finset ↥(γᶜ) :=
  Finset.univ.filter fun x : ↥(γᶜ) ↦ x.1 ∈ α

/-- The subset `γ` viewed as a `Finset` inside `↥α`. -/
def subsetDiffInSub (γ α : Finset ι) : Finset ↥α :=
  Finset.univ.filter fun x : ↥α ↦ x.1 ∈ γ

/-- Canonical identification `↥((subsetDiffInSub γ α)ᶜ) ≃ ↥(subsetDiffInCompl γ α)`. -/
def subsetSchurMidEquiv (γ α : Finset ι) :
    ↥((subsetDiffInSub γ α)ᶜ) ≃ ↥(subsetDiffInCompl γ α) where
  toFun u := ⟨⟨u.1.1, Finset.mem_compl.mpr fun hγ ↦
      (Finset.mem_compl.mp u.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ⟩)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1.2⟩⟩
  invFun v := ⟨⟨v.1.1, (Finset.mem_filter.mp v.2).2⟩,
    Finset.mem_compl.mpr fun h ↦ (Finset.mem_compl.mp v.1.2) (Finset.mem_filter.mp h).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical identification `↥((subsetDiffInCompl γ α)ᶜ) ≃ ↥(αᶜ)` when `γ ⊆ α`. -/
def subsetSchurComplEquiv {γ α : Finset ι} (hγα : γ ⊆ α) :
    ↥((subsetDiffInCompl γ α)ᶜ) ≃ ↥(αᶜ) where
  toFun u := ⟨u.1.1, Finset.mem_compl.mpr fun hα ↦
    (Finset.mem_compl.mp u.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩)⟩
  invFun w := ⟨⟨w.1, Finset.mem_compl.mpr fun hγ ↦ (Finset.mem_compl.mp w.2) (hγα hγ)⟩,
    Finset.mem_compl.mpr fun h ↦ (Finset.mem_compl.mp w.2) (Finset.mem_filter.mp h).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def subsetSubEquiv {γ α : Finset ι} (hγα : γ ⊆ α) :
    ↥(subsetDiffInSub γ α) ≃ ↥γ where
  toFun u := ⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩
  invFun v := ⟨⟨v.1, hγα v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def subsetAlphaSplitEquiv {γ α : Finset ι} (hγα : γ ⊆ α) :
    ↥γ ⊕ ↥(subsetDiffInCompl γ α) ≃ ↥α where
  toFun
    | Sum.inl x => ⟨x.1, hγα x.2⟩
    | Sum.inr y => ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
  invFun z :=
    if hz : z.1 ∈ γ then Sum.inl ⟨z.1, hz⟩
    else Sum.inr ⟨⟨z.1, Finset.mem_compl.mpr hz⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
  left_inv
    | Sum.inl ⟨x, hx⟩ => by simp [hx]
    | Sum.inr ⟨⟨x, hx⟩, _⟩ => by simp [Finset.mem_compl.mp hx]
  right_inv z := by by_cases hz : z.1 ∈ γ <;> simp [hz]

variable [CommRing R]

/-- For `γ ⊆ α`, `(A / γ)[α \ γ, α \ γ]` coincides along `subsetSchurMidEquiv γ α` with
`subsetSchur (submatrixBlock A α α) (subsetDiffInSub γ α)`. -/
theorem submatrixBlock_subsetSchur_eq_subsetSchur_submatrixBlock (A : Matrix ι ι R)
    {γ α : Finset ι} (hγα : γ ⊆ α) :
    (submatrixBlock (subsetSchur A γ) (subsetDiffInCompl γ α)
        (subsetDiffInCompl γ α)).submatrix (subsetSchurMidEquiv γ α) (subsetSchurMidEquiv γ α) =
      subsetSchur (submatrixBlock A α α) (subsetDiffInSub γ α) := by
  let eγ := subsetSubEquiv hγα
  have hB : submatrixBlock (submatrixBlock A α α) (subsetDiffInSub γ α) (subsetDiffInSub γ α) =
      (submatrixBlock A γ γ).submatrix eγ eγ := rfl
  have hBinv : (submatrixBlock (submatrixBlock A α α) (subsetDiffInSub γ α)
      (subsetDiffInSub γ α))⁻¹ = ((submatrixBlock A γ γ)⁻¹).submatrix eγ eγ := by
    rw [hB, inv_submatrix_equiv]
  ext i j
  simp only [submatrix_apply, submatrixBlock_apply, subsetSchur_apply, hBinv, Matrix.mul_apply,
    Finset.sum_mul]
  congr 1
  exact (Equiv.sum_comp eγ _).symm.trans (Finset.sum_congr rfl fun _ _ ↦ (Equiv.sum_comp eγ _).symm)

/-- Crabtree–Haynsworth quotient formula (part 1: pivot invertibility). -/
theorem isUnit_submatrixBlock_subsetSchur_of_subset {A : Matrix ι ι R} {γ α : Finset ι}
    (hγα : γ ⊆ α) (hγ : IsUnit (submatrixBlock A γ γ)) (hα : IsUnit (submatrixBlock A α α)) :
    IsUnit (submatrixBlock (subsetSchur A γ) (subsetDiffInCompl γ α) (subsetDiffInCompl γ α)) := by
  have hγ_sub : IsUnit (submatrixBlock (submatrixBlock A α α) (subsetDiffInSub γ α)
      (subsetDiffInSub γ α)) := by
    rw [isUnit_iff_isUnit_det]
    exact (det_submatrix_equiv_self (subsetSubEquiv hγα) (submatrixBlock A γ γ)).symm ▸
      (isUnit_iff_isUnit_det _).mp hγ
  have hS : IsUnit (subsetSchur (submatrixBlock A α α) (subsetDiffInSub γ α)) :=
    (isUnit_iff_isUnit_subsetSchur hγ_sub).mp hα
  rw [← submatrixBlock_subsetSchur_eq_subsetSchur_submatrixBlock A hγα] at hS
  rw [isUnit_iff_isUnit_det] at hS ⊢; rwa [det_submatrix_equiv_self] at hS

/-- Crabtree–Haynsworth quotient formula (part 2: `(A / γ) / (α \ γ) = A / α`). -/
theorem subsetSchur_quotient {A : Matrix ι ι R} {γ α : Finset ι} (hγα : γ ⊆ α)
    (hγ : IsUnit (submatrixBlock A γ γ)) (hα : IsUnit (submatrixBlock A α α)) :
    (subsetSchur (subsetSchur A γ) (subsetDiffInCompl γ α)).submatrix
        (subsetSchurComplEquiv hγα).symm (subsetSchurComplEquiv hγα).symm =
      subsetSchur A α := by
  let β := subsetDiffInCompl γ α
  let eα := subsetAlphaSplitEquiv hγα
  let ec := subsetSchurComplEquiv hγα
  let B := submatrixBlock A α α
  let B₁₁ := submatrixBlock A γ γ
  let B₁₂ : Matrix ↥γ ↥β R := of fun i j ↦ A i.1 j.1.1
  let B₂₁ : Matrix ↥β ↥γ R := of fun i j ↦ A i.1.1 j.1
  let B₂₂ : Matrix ↥β ↥β R := of fun i j ↦ A i.1.1 j.1.1
  let SB := submatrixBlock (subsetSchur A γ) β β
  have hSB_eq : SB = B₂₂ - B₂₁ * B₁₁⁻¹ * B₁₂ := rfl
  have hSB_unit : IsUnit SB := isUnit_submatrixBlock_subsetSchur_of_subset hγα hγ hα
  have hB_blk : B.submatrix eα eα = fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by ext (i | i) (j | j) <;> rfl
  let C₁ := submatrixBlock A αᶜ γ
  let C₂ : Matrix ↥(αᶜ) ↥β R := of fun i j ↦ A i.1 j.1.1
  let R₁ := submatrixBlock A γ αᶜ
  let R₂ : Matrix ↥β ↥(αᶜ) R := of fun i j ↦ A i.1.1 j.1
  have hC_blk : (submatrixBlock A αᶜ α).submatrix id eα = fromCols C₁ C₂ := by ext i (j | j) <;> rfl
  have hR_blk : (submatrixBlock A α αᶜ).submatrix eα id = fromRows R₁ R₂ := by ext (i | i) j <;> rfl
  let U : Matrix ↥β ↥(αᶜ) R := R₂ - B₂₁ * B₁₁⁻¹ * R₁
  let L : Matrix ↥(αᶜ) ↥β R := C₂ - C₁ * B₁₁⁻¹ * B₁₂
  let X₂ : Matrix ↥β ↥(αᶜ) R := SB⁻¹ * U
  let X₁ : Matrix ↥γ ↥(αᶜ) R := B₁₁⁻¹ * R₁ - B₁₁⁻¹ * B₁₂ * X₂
  have hB₁₁_inv : B₁₁ * B₁₁⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hγ)
  have hSB_inv : SB * SB⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hSB_unit)
  have hsolve : B.submatrix eα eα * fromRows X₁ X₂ = fromRows R₁ R₂ := by
    rw [hB_blk, fromBlocks_mul_fromRows, fromRows_ext_iff]; refine ⟨?_, ?_⟩
    · simp only [X₁, Matrix.mul_sub, ← Matrix.mul_assoc, hB₁₁_inv, Matrix.one_mul, sub_add_cancel]
    · calc B₂₁ * (B₁₁⁻¹ * R₁ - B₁₁⁻¹ * B₁₂ * X₂) + B₂₂ * X₂
          = B₂₁ * B₁₁⁻¹ * R₁ + (B₂₂ - B₂₁ * B₁₁⁻¹ * B₁₂) * X₂ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
        _ = B₂₁ * B₁₁⁻¹ * R₁ + U := by rw [← hSB_eq, ← Matrix.mul_assoc, hSB_inv, Matrix.one_mul]
        _ = R₂ := by simp [U]
  have hBeα_unit : IsUnit (B.submatrix eα eα) := by
    rw [isUnit_iff_isUnit_det, det_submatrix_equiv_self]; exact (isUnit_iff_isUnit_det _).mp hα
  have hX_eq : (B.submatrix eα eα)⁻¹ * fromRows R₁ R₂ = fromRows X₁ X₂ := by
    rw [← hsolve, ← Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hBeα_unit), Matrix.one_mul]
  have htriple : submatrixBlock A αᶜ α * B⁻¹ * submatrixBlock A α αᶜ =
      C₁ * B₁₁⁻¹ * R₁ + L * SB⁻¹ * U := by
    have hsub1 : submatrixBlock A αᶜ α * B⁻¹ * submatrixBlock A α αᶜ =
        (submatrixBlock A αᶜ α).submatrix id eα * (B.submatrix eα eα)⁻¹ *
          (submatrixBlock A α αᶜ).submatrix eα id := by
      rw [inv_submatrix_equiv B eα eα]; simp only [Matrix.mul_assoc, submatrix_mul_equiv]; rfl
    rw [hsub1, hC_blk, hR_blk, Matrix.mul_assoc, hX_eq, fromCols_mul_fromRows]
    simp only [X₁, X₂, L, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  ext i j
  have hL_eq : (submatrixBlock (subsetSchur A γ) βᶜ β).submatrix ec.symm id = L := rfl
  have hU_eq : (submatrixBlock (subsetSchur A γ) β βᶜ).submatrix id ec.symm = U := rfl
  have hV_eq : (submatrixBlock (subsetSchur A γ) βᶜ βᶜ).submatrix ec.symm ec.symm =
      submatrixBlock A αᶜ αᶜ - C₁ * B₁₁⁻¹ * R₁ := rfl
  have hlhs : (subsetSchur (subsetSchur A γ) β).submatrix ec.symm ec.symm i j =
      (submatrixBlock A αᶜ αᶜ - C₁ * B₁₁⁻¹ * R₁ - L * SB⁻¹ * U) i j := by
    rw [← hV_eq, ← hL_eq, ← hU_eq]; rfl
  rw [hlhs, subsetSchur_def, htriple, sub_sub]

end QuotientFormula

section SchurInheritance
variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_submatrixBlock_inv_mul_le [NormedField K] {A : Matrix ι ι K} {α : Finset ι}
    (hα : (submatrixBlock A α α).IsHMatrix) (i j : ↥(αᶜ)) :
    ‖(submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ) i j‖ ≤
      (submatrixBlock A.entrywiseAbs αᶜ α * ((submatrixBlock A α α).comparisonMatrix)⁻¹ *
        submatrixBlock A.entrywiseAbs α αᶜ) i j := by
  let C := submatrixBlock A αᶜ α; let Binv := (submatrixBlock A α α)⁻¹
  let R := submatrixBlock A α αᶜ; let M := ((submatrixBlock A α α).comparisonMatrix)⁻¹
  have h1 : ‖(C * Binv * R) i j‖ ≤ ((C * Binv).entrywiseAbs * R.entrywiseAbs) i j :=
    entrywiseAbs_mul_le (C * Binv) R i j
  have h2 : ((C * Binv).entrywiseAbs * R.entrywiseAbs) i j ≤
      (C.entrywiseAbs * Binv.entrywiseAbs * R.entrywiseAbs) i j :=
    mul_mono_left_of_isEntrywiseNonneg (fun _ _ ↦ norm_nonneg _) (entrywiseAbs_mul_le C Binv) i j
  have h3 : (C.entrywiseAbs * Binv.entrywiseAbs * R.entrywiseAbs) i j ≤
      (C.entrywiseAbs * M * R.entrywiseAbs) i j :=
    mul_mono_left_of_isEntrywiseNonneg (fun _ _ ↦ norm_nonneg _)
      (mul_mono_right_of_isEntrywiseNonneg (fun _ _ ↦ norm_nonneg _) hα.entrywiseAbs_inv_le) i j
  exact h1.trans (h2.trans h3)

/-- Entrywise lower bound on `‖subsetSchur A α i j‖` when `submatrixBlock A α α` is an H-matrix. -/
theorem sub_le_norm_subsetSchur_apply [NormedField K] {A : Matrix ι ι K} {α : Finset ι}
    (hα : (submatrixBlock A α α).IsHMatrix) (i j : ↥(αᶜ)) :
    ‖A i.1 j.1‖ -
        (submatrixBlock A.entrywiseAbs αᶜ α * ((submatrixBlock A α α).comparisonMatrix)⁻¹ *
          submatrixBlock A.entrywiseAbs α αᶜ) i j ≤
      ‖subsetSchur A α i j‖ := by
  have htri := norm_sub_norm_le (A i.1 j.1)
    ((submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ) i j)
  rw [subsetSchur_apply]; linarith [norm_submatrixBlock_inv_mul_le hα i j]

/-- Entrywise upper bound on `‖subsetSchur A α i j‖` when `submatrixBlock A α α` is an H-matrix. -/
theorem norm_subsetSchur_apply_le [NormedField K] {A : Matrix ι ι K} {α : Finset ι}
    (hα : (submatrixBlock A α α).IsHMatrix) (i j : ↥(αᶜ)) :
    ‖subsetSchur A α i j‖ ≤
      ‖A i.1 j.1‖ +
        (submatrixBlock A.entrywiseAbs αᶜ α * ((submatrixBlock A α α).comparisonMatrix)⁻¹ *
          submatrixBlock A.entrywiseAbs α αᶜ) i j := by
  have htri := norm_sub_le (A i.1 j.1)
    ((submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ) i j)
  rw [subsetSchur_apply]; linarith [norm_submatrixBlock_inv_mul_le hα i j]

/-- Ostrowski–Fan comparison inequality for Schur complements: `(⟨A⟩ / α) ≤ ⟨A / α⟩`. -/
theorem subsetSchur_comparisonMatrix_le [NormedField K] {A : Matrix ι ι K}
    {α : Finset ι} (hα : (submatrixBlock A α α).IsHMatrix) (i j : ↥(αᶜ)) :
    subsetSchur A.comparisonMatrix α i j ≤ (subsetSchur A α).comparisonMatrix i j := by
  have hleft : submatrixBlock A.comparisonMatrix αᶜ α = -submatrixBlock A.entrywiseAbs αᶜ α := by
    ext r c; simp [show r.1 ≠ c.1 from fun h ↦ (Finset.mem_compl.mp r.2) (h ▸ c.2)]
  have hright : submatrixBlock A.comparisonMatrix α αᶜ = -submatrixBlock A.entrywiseAbs α αᶜ := by
    ext r c; simp [show r.1 ≠ c.1 from fun h ↦ (Finset.mem_compl.mp c.2) (h ▸ r.2)]
  have hprod : submatrixBlock A.comparisonMatrix αᶜ α * (submatrixBlock A.comparisonMatrix α α)⁻¹ *
      submatrixBlock A.comparisonMatrix α αᶜ =
      submatrixBlock A.entrywiseAbs αᶜ α * ((submatrixBlock A α α).comparisonMatrix)⁻¹ *
        submatrixBlock A.entrywiseAbs α αᶜ := by
    rw [hleft, hright, comparisonMatrix_submatrixBlock, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg]
  rw [subsetSchur_apply, hprod]
  rcases eq_or_ne i j with rfl | hij
  · rw [comparisonMatrix_apply_self, comparisonMatrix_apply_self]
    exact sub_le_norm_subsetSchur_apply hα i i
  · rw [comparisonMatrix_apply_ne _ (fun h ↦ hij (Subtype.ext h)), comparisonMatrix_apply_ne _ hij]
    linarith [norm_subsetSchur_apply_le hα i j]

/-- Closure of nonsingular M-matrices under `subsetSchur`. -/
theorem isNonsingularMMatrix_subsetSchur {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix)
    (α : Finset ι) : (subsetSchur M α).IsNonsingularMMatrix := by
  have hMα : (submatrixBlock M α α).IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hM.isZMatrix.submatrix_of_injective Subtype.val_injective,
        hM.isPMatrix.submatrix_injective Subtype.val_injective⟩
  have hZ_S : (subsetSchur M α).IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    have h1 : (-submatrixBlock M αᶜ α).IsEntrywiseNonneg := fun r c ↦
      neg_nonneg.mpr (hM.isZMatrix.offDiag_nonpos fun h ↦ (Finset.mem_compl.mp r.2) (h ▸ c.2))
    have h2 : (-submatrixBlock M α αᶜ).IsEntrywiseNonneg := fun r c ↦
      neg_nonneg.mpr (hM.isZMatrix.offDiag_nonpos fun h ↦ (Finset.mem_compl.mp c.2) (h ▸ r.2))
    have hprod_nn : (submatrixBlock M αᶜ α * (submatrixBlock M α α)⁻¹ *
        submatrixBlock M α αᶜ).IsEntrywiseNonneg := by
      have heq : submatrixBlock M αᶜ α * (submatrixBlock M α α)⁻¹ * submatrixBlock M α αᶜ =
          (-submatrixBlock M αᶜ α) * (submatrixBlock M α α)⁻¹ * (-submatrixBlock M α αᶜ) := by
        rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      rw [heq]; exact (h1.mul hMα.inv_isEntrywiseNonneg).mul h2
    rw [subsetSchur_apply]
    linarith [hM.isZMatrix.offDiag_nonpos (fun h ↦ hij (Subtype.ext h)), hprod_nn i j]
  have hS_unit : IsUnit (subsetSchur M α) := (isUnit_iff_isUnit_subsetSchur hMα.isUnit).mp hM.isUnit
  have hS_inv_nn : (subsetSchur M α)⁻¹.IsEntrywiseNonneg := by
    rw [inv_subsetSchur_eq_submatrixBlock_inv hMα.isUnit hM.isUnit]
    exact fun i j ↦ hM.inv_isEntrywiseNonneg i.1 j.1
  exact isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg.mpr ⟨hZ_S, hS_unit, hS_inv_nn⟩

/-- Closure of H-matrices under `subsetSchur`. -/
theorem isHMatrix_subsetSchur [NormedField K] {A : Matrix ι ι K} (hA : A.IsHMatrix)
    (α : Finset ι) : (subsetSchur A α).IsHMatrix := by
  obtain ⟨w, hw, hMw⟩ :=
    (isNonsingularMMatrix_subsetSchur hA.isNonsingularMMatrix α).exists_pos_mulVec_pos
  have hα : (submatrixBlock A α α).IsHMatrix := hA.submatrix_of_injective Subtype.val_injective
  refine (isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos (subsetSchur A α)).mpr
    ⟨w, hw, fun i ↦ ?_⟩
  exact (hMw i).trans_le (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (subsetSchur_comparisonMatrix_le hα i j) (hw j).le)

/-- Inverse comparison for H-matrix Schur complements: `⟨A / α⟩⁻¹ ≤ (⟨A⟩ / α)⁻¹`. -/
theorem inv_comparisonMatrix_subsetSchur_le [NormedField K] {A : Matrix ι ι K}
    (hA : A.IsHMatrix) (α : Finset ι) (i j : ↥(αᶜ)) :
    ((subsetSchur A α).comparisonMatrix)⁻¹ i j ≤ (subsetSchur A.comparisonMatrix α)⁻¹ i j := by
  have hS : (subsetSchur A α).IsHMatrix := isHMatrix_subsetSchur hA α
  have hM_schur : (subsetSchur A.comparisonMatrix α).IsNonsingularMMatrix :=
    isNonsingularMMatrix_subsetSchur hA.isNonsingularMMatrix α
  have hα : (submatrixBlock A α α).IsHMatrix := hA.submatrix_of_injective Subtype.val_injective
  let u : ↥(αᶜ) → ℝ := fun k ↦ ((subsetSchur A α).comparisonMatrix)⁻¹ k j
  let v : ↥(αᶜ) → ℝ := fun k ↦ (subsetSchur A.comparisonMatrix α)⁻¹ k j
  refine le_of_isNonsingularMMatrix_mulVec_le hS.isNonsingularMMatrix (x := u) (y := v)
    (fun k ↦ ?_) i
  have hu_mul : ((subsetSchur A α).comparisonMatrix *ᵥ u) k = (1 : Matrix ↥(αᶜ) ↥(αᶜ) ℝ) k j := by
    change ((subsetSchur A α).comparisonMatrix * ((subsetSchur A α).comparisonMatrix)⁻¹) k j = _
    rw [mul_nonsing_inv _ hS.isNonsingularMMatrix.det_ne_zero.isUnit]
  have hv_mul : (subsetSchur A.comparisonMatrix α *ᵥ v) k = (1 : Matrix ↥(αᶜ) ↥(αᶜ) ℝ) k j := by
    change (subsetSchur A.comparisonMatrix α * (subsetSchur A.comparisonMatrix α)⁻¹) k j = _
    rw [mul_nonsing_inv _ hM_schur.det_ne_zero.isUnit]
  rw [hu_mul, ← hv_mul]
  exact Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
    (subsetSchur_comparisonMatrix_le hα k l) (hM_schur.inv_isEntrywiseNonneg l j)

/-- Strict row diagonal dominance passes to injective principal submatrices. -/
theorem isStrictlyRowDiagDominant_submatrix_injective {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [SeminormedAddCommGroup R] {A : Matrix ι ι R} (hA : A.IsStrictlyRowDiagDominant) {f : κ → ι}
    (hf : Function.Injective f) : (A.submatrix f f).IsStrictlyRowDiagDominant := fun i ↦ by
  have hsub : Finset.image f (Finset.univ.erase i) ⊆ Finset.univ.erase (f i) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    exact Finset.mem_erase.mpr ⟨hf.ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
  calc (A.submatrix f f).offDiagRowSum i
      = ∑ k ∈ Finset.image f (Finset.univ.erase i), ‖A (f i) k‖ := by
          rw [offDiagRowSum_def, Finset.sum_image fun _ _ _ _ h ↦ hf h]; rfl
    _ ≤ A.offDiagRowSum (f i) := by
          rw [offDiagRowSum_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    _ < ‖A (f i) (f i)‖ := hA (f i)

/-- Principal subset blocks of a strictly row diagonally dominant matrix are SDD. -/
theorem isStrictlyRowDiagDominant_submatrixBlock {R : Type*} [SeminormedAddCommGroup R]
    {A : Matrix ι ι R} (hA : A.IsStrictlyRowDiagDominant) (α : Finset ι) :
    (submatrixBlock A α α).IsStrictlyRowDiagDominant :=
  isStrictlyRowDiagDominant_submatrix_injective hA Subtype.val_injective

/-- Carlson–Markham subset Schur stability: `subsetSchur A α` is SDD whenever `A` is. -/
theorem isStrictlyRowDiagDominant_subsetSchur [NormedField K] {A : Matrix ι ι K}
    (hA : A.IsStrictlyRowDiagDominant) (α : Finset ι) :
    (subsetSchur A α).IsStrictlyRowDiagDominant := by
  have hα_sdd : (submatrixBlock A α α).IsStrictlyRowDiagDominant :=
    isStrictlyRowDiagDominant_submatrixBlock hA α
  have hα_h : (submatrixBlock A α α).IsHMatrix := hα_sdd.isHMatrix
  have hy_lt : ∀ v : ↥α,
      (((submatrixBlock A α α).comparisonMatrix)⁻¹ *ᵥ
        fun w : ↥α ↦ ∑ u : ↥(αᶜ), ‖A w.1 u.1‖) v < 1 := by
    let M := (submatrixBlock A α α).comparisonMatrix
    let x : ↥α → ℝ := fun w ↦ ∑ u : ↥(αᶜ), ‖A w.1 u.1‖
    have hlt_vec : ∀ w : ↥α, x w < (M *ᵥ fun _ ↦ (1 : ℝ)) w := fun w ↦ by
      rw [comparisonMatrix_mulVec_one, rowDomMargin_def, submatrixBlock_apply]
      have hsplit : ∑ u : ↥(αᶜ), ‖A w.1 u.1‖ + (submatrixBlock A α α).offDiagRowSum w =
          A.offDiagRowSum w.1 := by
        rw [offDiagRowSum_def, offDiagRowSum_def,
          ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase w.1) (fun k ↦ k ∈ α),
          add_comm]
        congr 1
        · refine Finset.sum_bij (fun z _ ↦ z.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
            fun _ _ ↦ rfl
          · intro z hz
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hz).1,
                Finset.mem_univ _⟩, z.2⟩
          · intro k hk
            rcases Finset.mem_filter.mp hk with ⟨hk_er, hkα⟩
            exact ⟨⟨k, hkα⟩, Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hk_er).1 (congrArg Subtype.val h),
                Finset.mem_univ _⟩, rfl⟩
        · refine Finset.sum_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
            fun _ _ ↦ rfl
          · intro u _
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_compl.mp u.2) (h ▸ w.2),
                Finset.mem_univ _⟩, Finset.mem_compl.mp u.2⟩
          · intro k hk
            rcases Finset.mem_filter.mp hk with ⟨_, hknα⟩
            exact ⟨⟨k, Finset.mem_compl.mpr hknα⟩, Finset.mem_univ _, rfl⟩
      linarith [hA w.1]
    obtain ⟨θ, hθ_lt, hθ_le⟩ : ∃ θ < (1 : ℝ), ∀ w : ↥α, x w ≤ θ * (M *ᵥ fun _ ↦ (1 : ℝ)) w := by
      rcases isEmpty_or_nonempty ↥α with hEmp | hNe
      · exact ⟨0, zero_lt_one, fun w ↦ False.elim (hEmp.false w)⟩
      · obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun w : ↥α ↦ x w / (M *ᵥ fun _ ↦ (1 : ℝ)) w)
        have hpos : ∀ w : ↥α, 0 < (M *ᵥ fun _ ↦ (1 : ℝ)) w := fun w ↦ by
          rw [comparisonMatrix_mulVec_one]
          exact isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mp hα_sdd w
        refine ⟨x w₀ / (M *ᵥ fun _ ↦ (1 : ℝ)) w₀,
          (div_lt_one (hpos w₀)).mpr (hlt_vec w₀), fun w ↦ ?_⟩
        have hle := hw₀ ▸ Finset.le_sup' (fun z : ↥α ↦ x z / (M *ᵥ fun _ ↦ (1 : ℝ)) z)
          (Finset.mem_univ w)
        exact (div_le_iff₀ (hpos w)).mp hle
    intro v
    have hmono := inv_mulVec_le_of_isNonsingularMMatrix_of_le_mulVec hα_h.isNonsingularMMatrix
      (x := x) (y := fun _ ↦ θ) (fun w ↦ by
        have : (M *ᵥ fun _ ↦ θ) w = θ * (M *ᵥ fun _ ↦ (1 : ℝ)) w := by
          simp [mulVec, dotProduct, Finset.mul_sum, mul_comm]
        rw [this]; exact hθ_le w) v
    exact hmono.trans_lt hθ_lt
  intro t
  have hoff : (subsetSchur A α).offDiagRowSum t ≤
      ∑ u ∈ Finset.univ.erase t,
        (‖A t.1 u.1‖ +
          (submatrixBlock A.entrywiseAbs αᶜ α * ((submatrixBlock A α α).comparisonMatrix)⁻¹ *
            submatrixBlock A.entrywiseAbs α αᶜ) t u) :=
    Finset.sum_le_sum fun u _ ↦ norm_subsetSchur_apply_le hα_h t u
  have hdiag : ‖A t.1 t.1‖ -
      (submatrixBlock A.entrywiseAbs αᶜ α * ((submatrixBlock A α α).comparisonMatrix)⁻¹ *
        submatrixBlock A.entrywiseAbs α αᶜ) t t ≤ ‖subsetSchur A α t t‖ :=
    sub_le_norm_subsetSchur_apply hα_h t t
  have hsum_delta :
      ∑ u : ↥(αᶜ),
        (submatrixBlock A.entrywiseAbs αᶜ α * ((submatrixBlock A α α).comparisonMatrix)⁻¹ *
          submatrixBlock A.entrywiseAbs α αᶜ) t u ≤
      ∑ v : ↥α, ‖A t.1 v.1‖ := by
    have hexp :
        (∑ u : ↥(αᶜ),
          (submatrixBlock A.entrywiseAbs αᶜ α * ((submatrixBlock A α α).comparisonMatrix)⁻¹ *
            submatrixBlock A.entrywiseAbs α αᶜ) t u) =
        ∑ v : ↥α, ‖A t.1 v.1‖ *
          (((submatrixBlock A α α).comparisonMatrix)⁻¹ *ᵥ
            fun w : ↥α ↦ ∑ u : ↥(αᶜ), ‖A w.1 u.1‖) v := by
      simp only [Matrix.mul_apply, submatrixBlock_apply, entrywiseAbs_apply, mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ↥(αᶜ)))]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc]
    rw [hexp]
    exact Finset.sum_le_sum fun v _ ↦
      (mul_le_mul_of_nonneg_left (hy_lt v).le (norm_nonneg _)).trans_eq (mul_one _)
  have hsplit_all :
      (∑ u ∈ Finset.univ.erase t, ‖A t.1 u.1‖) + (∑ v : ↥α, ‖A t.1 v.1‖) =
      A.offDiagRowSum t.1 := by
    rw [offDiagRowSum_def,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase t.1) (fun k ↦ k ∈ α),
      add_comm (∑ u ∈ Finset.univ.erase t, ‖A t.1 u.1‖)]
    congr 1
    · refine Finset.sum_bij (fun (v : ↥α) _ ↦ v.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        fun _ _ ↦ rfl
      · intro v _
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_compl.mp t.2) (h ▸ v.2),
            Finset.mem_univ _⟩, v.2⟩
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨_, hkα⟩
        exact ⟨⟨k, hkα⟩, Finset.mem_univ _, rfl⟩
    · refine Finset.sum_bij (fun (u : ↥(αᶜ)) _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        fun _ _ ↦ rfl
      · intro u hu
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hu).1,
            Finset.mem_univ _⟩, Finset.mem_compl.mp u.2⟩
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hk_er, hknα⟩
        exact ⟨⟨k, Finset.mem_compl.mpr hknα⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hk_er).1 (congrArg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩
  have hdelta_all :
      (∑ u ∈ Finset.univ.erase t,
        (submatrixBlock A.entrywiseAbs αᶜ α * ((submatrixBlock A α α).comparisonMatrix)⁻¹ *
          submatrixBlock A.entrywiseAbs α αᶜ) t u) +
      (submatrixBlock A.entrywiseAbs αᶜ α * ((submatrixBlock A α α).comparisonMatrix)⁻¹ *
        submatrixBlock A.entrywiseAbs α αᶜ) t t =
      ∑ u : ↥(αᶜ),
        (submatrixBlock A.entrywiseAbs αᶜ α * ((submatrixBlock A α α).comparisonMatrix)⁻¹ *
          submatrixBlock A.entrywiseAbs α αᶜ) t u :=
    (add_comm _ _).trans (Finset.add_sum_erase _ _ (Finset.mem_univ t))
  rw [Finset.sum_add_distrib] at hoff
  linarith [hA t.1]

end SchurInheritance
end SubsetSchur

/-! ### 3. Yong (1996) and Liu–Zhang–Liu (2012) SDD inverse `L∞` bounds -/

section SDDInvBounds
open scoped Matrix.Norms.Operator

/-- On any `[Nontrivial ι]`, `(Finset.univ : Finset ι).offDiag` is nonempty. -/
theorem offDiag_univ_nonempty {ι : Type*} [Fintype ι] [Nontrivial ι] :
    (Finset.univ : Finset ι).offDiag.Nonempty := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩⟩

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [NormedField K]

private lemma norm_diag_mul_rowSum_le_of_mul_eq {A : Matrix ι ι K} {U B : Matrix ι κ K}
    (hAU : A * U = B) (i : ι) :
    ‖A i i‖ * (∑ j : κ, ‖U i j‖) ≤
      (∑ j : κ, ‖B i j‖) + ∑ l ∈ Finset.univ.erase i, ‖A i l‖ * (∑ j : κ, ‖U l j‖) := by
  have hentry : ∀ j : κ, ‖A i i‖ * ‖U i j‖ ≤
      ‖B i j‖ + ∑ l ∈ Finset.univ.erase i, ‖A i l‖ * ‖U l j‖ := fun j ↦ by
    have hBj : ∑ l : ι, A i l * U l j = B i j := by rw [← Matrix.mul_apply, hAU]
    have hsplit : A i i * U i j = B i j - ∑ l ∈ Finset.univ.erase i, A i l * U l j :=
      eq_sub_of_add_eq ((Finset.add_sum_erase Finset.univ
        (fun l ↦ A i l * U l j) (Finset.mem_univ i)).trans hBj)
    calc ‖A i i‖ * ‖U i j‖ = ‖B i j - ∑ l ∈ Finset.univ.erase i, A i l * U l j‖ := by
          rw [← norm_mul, hsplit]
      _ ≤ ‖B i j‖ + ∑ l ∈ Finset.univ.erase i, ‖A i l * U l j‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ = ‖B i j‖ + ∑ l ∈ Finset.univ.erase i, ‖A i l‖ * ‖U l j‖ := by simp_rw [norm_mul]
  calc ‖A i i‖ * (∑ j : κ, ‖U i j‖)
      ≤ ∑ j : κ, (‖B i j‖ + ∑ l ∈ Finset.univ.erase i, ‖A i l‖ * ‖U l j‖) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hentry j
    _ = (∑ j : κ, ‖B i j‖) + ∑ l ∈ Finset.univ.erase i, ‖A i l‖ * (∑ j : κ, ‖U l j‖) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]; simp_rw [← Finset.mul_sum]

/-- Threshold form of Yong's `L∞` bound for `A⁻¹ * B`. -/
theorem linfty_opNorm_inv_mul_le_of_isStrictlyRowDiagDominant_of_le
    {A : Matrix ι ι K} (hA : A.IsStrictlyRowDiagDominant) (B : Matrix ι κ K) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ i : ι, (∑ j : κ, ‖B i j‖) / A.rowDomMargin i ≤ μ) : ‖A⁻¹ * B‖ ≤ μ := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [linfty_opNorm_def]; simpa using hμ0
  · let U : Matrix ι κ K := A⁻¹ * B
    let r : ι → ℝ := fun i ↦ ∑ j : κ, ‖U i j‖
    obtain ⟨i₀, _, hi₀_sup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
    have hr_le : ∀ l : ι, r l ≤ r i₀ := fun l ↦ hi₀_sup ▸ Finset.le_sup' r (Finset.mem_univ l)
    have hsum : ‖A i₀ i₀‖ * r i₀ ≤ (∑ j : κ, ‖B i₀ j‖) + A.offDiagRowSum i₀ * r i₀ :=
      (norm_diag_mul_rowSum_le_of_mul_eq (mul_nonsing_inv_cancel_left A B hA.det_ne_zero.isUnit)
        i₀).trans (by rw [offDiagRowSum_def, Finset.sum_mul]; gcongr with l; exact hr_le l)
    have hmargin_pos : 0 < A.rowDomMargin i₀ :=
      isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mp hA i₀
    have hri₀_le : r i₀ ≤ μ :=
      ((le_div_iff₀ hmargin_pos).mpr (by rw [rowDomMargin_def, mul_sub]; linarith)).trans (hμ i₀)
    rw [linfty_opNorm_def]
    have hsup_le : (Finset.univ : Finset ι).sup (fun i ↦ ∑ j : κ, ‖U i j‖₊) ≤ ⟨μ, hμ0⟩ :=
      Finset.sup_le fun i _ ↦ Subtype.coe_le_coe.mp
        ((coe_nnnorm_sum_eq_sum_norm fun j ↦ U i j).le.trans ((hr_le i).trans hri₀_le))
    exact_mod_cast hsup_le

/-- Yong's `L∞` bound (1996): `‖A⁻¹ * B‖ ≤ max_i (∑ j, ‖B i j‖) / A.rowDomMargin i`. -/
theorem linfty_opNorm_inv_mul_le_of_isStrictlyRowDiagDominant [Nonempty ι]
    {A : Matrix ι ι K} (hA : A.IsStrictlyRowDiagDominant) (B : Matrix ι κ K) :
    ‖A⁻¹ * B‖ ≤ Finset.univ.sup' Finset.univ_nonempty
      fun i ↦ (∑ j : κ, ‖B i j‖) / A.rowDomMargin i := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hμ0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ (∑ j : κ, ‖B i j‖) / A.rowDomMargin i) :=
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mp hA i₀).le).trans
      (Finset.le_sup' (f := fun i ↦ (∑ j : κ, ‖B i j‖) / A.rowDomMargin i) (Finset.mem_univ i₀))
  exact linfty_opNorm_inv_mul_le_of_isStrictlyRowDiagDominant_of_le hA B hμ0 fun i ↦
    Finset.le_sup' (f := fun l ↦ (∑ j : κ, ‖B l j‖) / A.rowDomMargin l) (Finset.mem_univ i)

/-- Every product of two off-diagonal row sums of an SDD matrix is strictly below the product of
the corresponding diagonal norms. -/
theorem offDiagRowSum_mul_lt_norm_diag_mul_of_isStrictlyRowDiagDominant {R : Type*}
    [SeminormedAddCommGroup R] {A : Matrix ι ι R} (hA : A.IsStrictlyRowDiagDominant) (i j : ι) :
    A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖ :=
  mul_lt_mul'' (hA i) (hA j) (A.offDiagRowSum_nonneg i) (A.offDiagRowSum_nonneg j)

/-- Threshold form of the Liu–Zhang–Liu `L∞` bound for `A⁻¹`. -/
theorem linfty_opNorm_inv_le_of_isStrictlyRowDiagDominant_of_le [Nontrivial ι]
    {A : Matrix ι ι K} (hA : A.IsStrictlyRowDiagDominant) {φ : ℝ}
    (hφ : ∀ i j : ι, i ≠ j →
      (‖A j j‖ + A.offDiagRowSum i) /
        (‖A i i‖ * ‖A j j‖ - A.offDiagRowSum i * A.offDiagRowSum j) ≤ φ) : ‖A⁻¹‖ ≤ φ := by
  let U : Matrix ι ι K := A⁻¹
  let r : ι → ℝ := fun i ↦ ∑ k : ι, ‖U i k‖
  obtain ⟨i₀, _, hi₀_sup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
  have hr_le : ∀ l : ι, r l ≤ r i₀ := fun l ↦ hi₀_sup ▸ Finset.le_sup' r (Finset.mem_univ l)
  have hrow_ineq : ∀ i : ι, ‖A i i‖ * r i ≤
      1 + ∑ l ∈ Finset.univ.erase i, ‖A i l‖ * r l := fun i ↦ by
    have hsum1 : (∑ k : ι, ‖(1 : Matrix ι ι K) i k‖) = 1 := by
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
    simpa [hsum1, r] using
      norm_diag_mul_rowSum_le_of_mul_eq (mul_nonsing_inv A hA.det_ne_zero.isUnit) i
  have herase_ne : (Finset.univ.erase i₀).Nonempty := by
    obtain ⟨j₁, hj₁⟩ := exists_ne i₀
    exact ⟨j₁, Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ j₁⟩⟩
  obtain ⟨j₀, hj₀_mem, hj₀_sup⟩ := Finset.exists_mem_eq_sup' herase_ne
    (fun j ↦ (1 + A.offDiagRowSum j * r i₀) / ‖A j j‖)
  have hij₀ : i₀ ≠ j₀ := (Finset.mem_erase.mp hj₀_mem).1.symm
  have hr_other : ∀ l ∈ Finset.univ.erase i₀,
      r l ≤ (1 + A.offDiagRowSum j₀ * r i₀) / ‖A j₀ j₀‖ := fun l hl ↦ by
    have h1 : ‖A l l‖ * r l ≤ 1 + A.offDiagRowSum l * r i₀ :=
      (hrow_ineq l).trans (by rw [offDiagRowSum_def, Finset.sum_mul]; gcongr with m; exact hr_le m)
    exact ((le_div_iff₀ (hA.norm_diag_pos l)).mpr (by linarith)).trans (hj₀_sup ▸ Finset.le_sup'
      (f := fun j ↦ (1 + A.offDiagRowSum j * r i₀) / ‖A j j‖) hl)
  have hi₀_bound : ‖A i₀ i₀‖ * r i₀ ≤
      1 + A.offDiagRowSum i₀ * ((1 + A.offDiagRowSum j₀ * r i₀) / ‖A j₀ j₀‖) :=
    (hrow_ineq i₀).trans (by
      rw [offDiagRowSum_def, Finset.sum_mul]; gcongr with l hl; exact hr_other l hl)
  have hAj₀_pos : 0 < ‖A j₀ j₀‖ := hA.norm_diag_pos j₀
  have hmul_j₀ : ‖A i₀ i₀‖ * ‖A j₀ j₀‖ * r i₀ ≤
      ‖A j₀ j₀‖ + A.offDiagRowSum i₀ * (1 + A.offDiagRowSum j₀ * r i₀) := by
    have h := mul_le_mul_of_nonneg_right hi₀_bound hAj₀_pos.le
    have hcancel : A.offDiagRowSum i₀ * ((1 + A.offDiagRowSum j₀ * r i₀) / ‖A j₀ j₀‖) * ‖A j₀ j₀‖ =
        A.offDiagRowSum i₀ * (1 + A.offDiagRowSum j₀ * r i₀) := by
      rw [mul_assoc, div_mul_cancel₀ _ hAj₀_pos.ne']
    linarith
  have hdenom_pos : 0 < ‖A i₀ i₀‖ * ‖A j₀ j₀‖ - A.offDiagRowSum i₀ * A.offDiagRowSum j₀ :=
    sub_pos.mpr (offDiagRowSum_mul_lt_norm_diag_mul_of_isStrictlyRowDiagDominant hA i₀ j₀)
  have hri₀_φ : r i₀ ≤ φ :=
    ((le_div_iff₀ hdenom_pos).mpr (by nlinarith)).trans (hφ i₀ j₀ hij₀)
  have hφ0 : 0 ≤ φ := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans hri₀_φ
  rw [linfty_opNorm_def]
  have hsup_le : (Finset.univ : Finset ι).sup (fun i ↦ ∑ k : ι, ‖U i k‖₊) ≤ ⟨φ, hφ0⟩ :=
    Finset.sup_le fun i _ ↦ Subtype.coe_le_coe.mp
      ((coe_nnnorm_sum_eq_sum_norm fun k ↦ U i k).le.trans ((hr_le i).trans hri₀_φ))
  exact_mod_cast hsup_le

/-- Liu–Zhang–Liu `L∞` inverse bound (2012): for any strictly row diagonally dominant matrix `A`
on a nontrivial finite index type `ι` (`|ι| ≥ 2`),
`‖A⁻¹‖ ≤ max_{i ≠ j} (‖A j j‖ + R_i(A)) / (‖A i i‖ * ‖A j j‖ - R_i(A) * R_j(A))`. -/
theorem linfty_opNorm_inv_le_of_isStrictlyRowDiagDominant [Nontrivial ι]
    {A : Matrix ι ι K} (hA : A.IsStrictlyRowDiagDominant) :
    ‖A⁻¹‖ ≤ (Finset.univ : Finset ι).offDiag.sup' offDiag_univ_nonempty
      fun p ↦ (‖A p.2 p.2‖ + A.offDiagRowSum p.1) /
        (‖A p.1 p.1‖ * ‖A p.2 p.2‖ - A.offDiagRowSum p.1 * A.offDiagRowSum p.2) :=
  linfty_opNorm_inv_le_of_isStrictlyRowDiagDominant_of_le hA fun i j hij ↦
    Finset.le_sup' (s := (Finset.univ : Finset ι).offDiag)
      (f := fun p : ι × ι ↦ (‖A p.2 p.2‖ + A.offDiagRowSum p.1) /
        (‖A p.1 p.1‖ * ‖A p.2 p.2‖ - A.offDiagRowSum p.1 * A.offDiagRowSum p.2))
      (b := (i, j)) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)

end SDDInvBounds

end Papers.arxiv_2504_14308
