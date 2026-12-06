module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn Linehan, Radu Balan, "CUR Matrix
   Approximation through Convex Optimization for Feature Selection", arXiv:2505.16032v1,
   https://arxiv.org/abs/2505.16032v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.Convex.Strong

/-!
# Core Definitions for Convex-Optimization CUR Matrix Approximation

This module defines the convex optimization objectives, Kronecker-reshaped formulations,
row/column selection operators, Moore–Penrose middle factor, critical regularization thresholds,
surrogate functional, rowwise `ℓ_∞` proximal operator, and surrogate fixed-point iteration from
Sections 3 and 4 of Linehan and Balan (`arXiv:2505.16032v1`).

## Main declarations

* `Papers.arxiv_2505_16032.rowLinftyPenalty`, `colLinftyPenalty`: rowwise and columnwise `ℓ_∞`
  mixed-norm regularizers `∑ i, ‖W(i,:)‖_∞` and `∑ j, ‖W(:,j)‖_∞`.
* `Papers.arxiv_2505_16032.colObjective`, `rowObjective`: convex CUR column- and row-selection
  objective functions.
* `Papers.arxiv_2505_16032.colReshapedObjective`, `rowReshapedObjective`: vectorized Kronecker
  least-squares objectives.
* `Papers.arxiv_2505_16032.nonzeroRowIndices`, `nonzeroColIndices`, `selectedColMatrix`,
  `selectedRowMatrix`, `curMiddleFactor`, `curApproximation`: CUR factor extraction and
  `U = C⁺ X R⁺` construction.
* `Papers.arxiv_2505_16032.linftyOpNorm`, `l1OpNorm`, `colGradientMatrix`, `rowGradientMatrix`,
  `criticalLambdaC`, `criticalLambdaR`: matrix `∞`- and `1`-operator norms, reshaped gradient
  matrices `M = Xᵀ X Xᵀ` and `N = Cᵀ X Xᵀ`, and critical thresholds `λ_C^*` and `λ_R^*`.
* `Papers.arxiv_2505_16032.surrogateObjective`, `surrogateAuxMatrix`, `surrogateLinearOp`:
  surrogate functional `\widehat{J}(W, Z)`, auxiliary matrix `L(Z)`, and linear operator
  `\mathscr{L}(U) = μ U - X Xᵀ U Xᵀ X`.
* `Papers.arxiv_2505_16032.linftyProxObjective`, `linftyProx`, `surrogateStep`,
  `surrogateIterates`, `rowSurrogateObjective`, `rowSurrogateStep`, `rowSurrogateIterates`:
  unique Euclidean proximal map of `α ‖·‖_∞`, surrogate update map
  `T_{X, μ, λ_C}`, Algorithm 2 iterate sequence, and row-selection
  counterpart (`main.tex:294, 345`).

## Source correspondence

* Section 3 (`main.tex:99-294`): Eq. (3) (`main.tex:103-105`), Eq. (4) (`main.tex:110-112`),
  Eq. (5) (`main.tex:119-121`), Eq. (6) (`main.tex:124-127, 184`), Eq. (8) (`main.tex:264-266`),
  Algorithm 1 (`main.tex:188-225`), and Algorithm 2 (`main.tex:270-289`).
* Section 4 (`main.tex:337-375, 430-433`): nonlinear operator `T_{X, μ, λ_C}` and linear operator
  `\mathscr{L}`.

## Formalization Notes

* See `README.md#formalization-notes` for `criticalLambdaC` / `criticalLambdaR` factor-of-2
  comparison between Theorem 3.2 and Algorithm 1 lines 1 and 15, inverted bisection branches in
  Algorithm 1, Eq. (6) stride correction in `rowReshapedObjective`, nonemptiness/nonzero guards in
  Lemma 3.1 and Theorem 3.2, and the fixed-point hypothesis in Lemma 4.7.
-/

public section

namespace Papers.arxiv_2505_16032

open Matrix
open scoped InnerProductSpace Kronecker NNReal

/-! ### 1. Induced `∞`- and `1`-Operator Norms on Matrices -/

section MatrixInftyAndOneNorms

open scoped Matrix.Norms.Operator

variable {n m c : Type*} [Fintype n] [Fintype m] [Fintype c]

/-- Induced `ℓ_∞` matrix operator norm `‖M‖_∞ = max_i ∑_j |M_{ij}|`, defined via Mathlib's
scoped `Matrix.Norms.Operator` norm so it coexists cleanly with `Matrix.Norms.Frobenius`. -/
@[nolint defsWithUnderscore]
noncomputable def linftyOpNorm (M : Matrix n m ℝ) : ℝ := ‖M‖

theorem linftyOpNorm_def (M : Matrix n m ℝ) :
    linftyOpNorm M = ((Finset.univ : Finset n).sup fun i : n ↦ ∑ j : m, ‖M i j‖₊ : ℝ≥0) := by
  unfold linftyOpNorm; exact Matrix.linfty_opNorm_def M

theorem linftyOpNorm_nonneg (M : Matrix n m ℝ) : 0 ≤ linftyOpNorm M := by
  unfold linftyOpNorm; exact norm_nonneg M

@[simp]
theorem linftyOpNorm_zero : linftyOpNorm (0 : Matrix n m ℝ) = 0 := by
  unfold linftyOpNorm; exact norm_zero (E := Matrix n m ℝ)

@[simp]
theorem linftyOpNorm_eq_zero_iff {M : Matrix n m ℝ} : linftyOpNorm M = 0 ↔ M = 0 := by
  unfold linftyOpNorm; exact norm_eq_zero

private theorem sum_abs_eq_coe_sum_nnnorm (v : m → ℝ) :
    (∑ j : m, |v j|) = ((∑ j : m, ‖v j‖₊ : ℝ≥0) : ℝ) := by
  simp [NNReal.coe_sum]

theorem row_l1_le_linftyOpNorm (M : Matrix n m ℝ) (i : n) :
    (∑ j : m, |M i j|) ≤ linftyOpNorm M := by
  rw [linftyOpNorm_def, sum_abs_eq_coe_sum_nnnorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun i' : n ↦ ∑ j : m, ‖M i' j‖₊) (Finset.mem_univ i))

theorem linftyOpNorm_le_iff {M : Matrix n m ℝ} {b : ℝ} (hb : 0 ≤ b) :
    linftyOpNorm M ≤ b ↔ ∀ i : n, (∑ j : m, |M i j|) ≤ b := by
  rw [linftyOpNorm_def]
  lift b to ℝ≥0 using hb
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · rw [sum_abs_eq_coe_sum_nnnorm]; exact NNReal.coe_le_coe.mpr (h i (Finset.mem_univ i))
  · exact NNReal.coe_le_coe.mp (by rw [← sum_abs_eq_coe_sum_nnnorm]; exact h i)

theorem linftyOpNorm_eq_sup'_row_l1 [Nonempty n] (M : Matrix n m ℝ) :
    linftyOpNorm M = Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦ ∑ j : m, |M i j|) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ row_l1_le_linftyOpNorm M i)
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦ ∑ j : m, |M i j|) := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact (Finset.sum_nonneg fun j _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun i : n ↦ ∑ j : m, |M i j|) (Finset.mem_univ i₀))
  exact (linftyOpNorm_le_iff hnn).mpr fun i ↦
    Finset.le_sup' (fun i' : n ↦ ∑ j : m, |M i' j|) (Finset.mem_univ i)

/-- Induced `ℓ_1` matrix operator norm `‖N‖_1 = max_j ∑_i |N_{ij}| = ‖Nᵀ‖_∞` (`main.tex:149`). -/
@[nolint defsWithUnderscore]
noncomputable def l1OpNorm (N : Matrix c m ℝ) : ℝ := linftyOpNorm Nᵀ

theorem l1OpNorm_def (N : Matrix c m ℝ) : l1OpNorm N = linftyOpNorm Nᵀ := by rfl

theorem l1OpNorm_nonneg (N : Matrix c m ℝ) : 0 ≤ l1OpNorm N := linftyOpNorm_nonneg Nᵀ

@[simp]
theorem l1OpNorm_zero : l1OpNorm (0 : Matrix c m ℝ) = 0 := by simp [l1OpNorm_def]

@[simp]
theorem l1OpNorm_eq_zero_iff {N : Matrix c m ℝ} : l1OpNorm N = 0 ↔ N = 0 := by
  rw [l1OpNorm_def, linftyOpNorm_eq_zero_iff, transpose_eq_zero]

theorem col_l1_le_l1OpNorm (N : Matrix c m ℝ) (j : m) :
    (∑ i : c, |N i j|) ≤ l1OpNorm N := row_l1_le_linftyOpNorm Nᵀ j

theorem l1OpNorm_le_iff {N : Matrix c m ℝ} {b : ℝ} (hb : 0 ≤ b) :
    l1OpNorm N ≤ b ↔ ∀ j : m, (∑ i : c, |N i j|) ≤ b := linftyOpNorm_le_iff hb

theorem l1OpNorm_eq_sup'_col_l1 [Nonempty m] (N : Matrix c m ℝ) :
    l1OpNorm N = Finset.univ.sup' Finset.univ_nonempty (fun j : m ↦ ∑ i : c, |N i j|) :=
  linftyOpNorm_eq_sup'_row_l1 Nᵀ

end MatrixInftyAndOneNorms

/-! ### 2. Mixed `(1, ∞)` Penalties and CUR Objectives -/

open scoped Matrix.Norms.Frobenius

section ColObjectives

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Rowwise `ℓ_∞` regularizer `∑ i, ‖W(i,:)‖_∞` appearing in Eq. (3) (`main.tex:105`). -/
@[nolint defsWithUnderscore]
noncomputable def rowLinftyPenalty (W : Matrix n m ℝ) : ℝ := ∑ i, ‖W i‖

theorem rowLinftyPenalty_def (W : Matrix n m ℝ) : rowLinftyPenalty W = ∑ i, ‖W i‖ := by rfl

@[simp]
theorem rowLinftyPenalty_zero : rowLinftyPenalty (0 : Matrix n m ℝ) = 0 := by
  rw [rowLinftyPenalty_def]; exact Finset.sum_eq_zero fun _ _ ↦ norm_zero

@[simp]
theorem rowLinftyPenalty_neg (W : Matrix n m ℝ) :
    rowLinftyPenalty (-W) = rowLinftyPenalty W := by
  simp only [rowLinftyPenalty_def]
  exact Finset.sum_congr rfl fun i _ ↦ norm_neg (W i)

theorem rowLinftyPenalty_nonneg (W : Matrix n m ℝ) : 0 ≤ rowLinftyPenalty W :=
  Finset.sum_nonneg fun i _ ↦ norm_nonneg (W i)

@[simp]
theorem rowLinftyPenalty_eq_zero_iff {W : Matrix n m ℝ} :
    rowLinftyPenalty W = 0 ↔ W = 0 := by
  rw [rowLinftyPenalty_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ norm_nonneg (W i))]
  simp only [Finset.mem_univ, norm_eq_zero, forall_true_left]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ congrFun (h i) j, fun h i ↦ by subst h; rfl⟩

theorem rowLinftyPenalty_smul (a : ℝ) (W : Matrix n m ℝ) :
    rowLinftyPenalty (a • W) = |a| * rowLinftyPenalty W := by
  simp only [rowLinftyPenalty_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖a • W i‖ = |a| * ‖W i‖
  rw [norm_smul, Real.norm_eq_abs]

theorem rowLinftyPenalty_add_le (W₁ W₂ : Matrix n m ℝ) :
    rowLinftyPenalty (W₁ + W₂) ≤ rowLinftyPenalty W₁ + rowLinftyPenalty W₂ := by
  simp only [rowLinftyPenalty_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ norm_add_le (W₁ i) (W₂ i)

/-- Column-selection convex objective `J(W) = ‖X - X W X‖_F^2 + lamC ∑ i, ‖W(i,:)‖_∞`
(Eq. (3), `main.tex:105, 237, 364`). -/
@[nolint defsWithUnderscore]
noncomputable def colObjective (X : Matrix m n ℝ) (lamC : ℝ) (W : Matrix n m ℝ) : ℝ :=
  ‖X - X * W * X‖ ^ 2 + lamC * rowLinftyPenalty W

theorem colObjective_def (X : Matrix m n ℝ) (lamC : ℝ) (W : Matrix n m ℝ) :
    colObjective X lamC W = ‖X - X * W * X‖ ^ 2 + lamC * rowLinftyPenalty W := by rfl

@[simp]
theorem colObjective_zero_right (X : Matrix m n ℝ) (lamC : ℝ) :
    colObjective X lamC 0 = ‖X‖ ^ 2 := by simp [colObjective_def]

theorem colObjective_nonneg (X : Matrix m n ℝ) {lamC : ℝ} (hlam : 0 ≤ lamC) (W : Matrix n m ℝ) :
    0 ≤ colObjective X lamC W :=
  add_nonneg (sq_nonneg _) (mul_nonneg hlam (rowLinftyPenalty_nonneg W))

/-- Reshaped Kronecker objective `‖(Xᵀ ⊗ X) w - vec(X)‖_2^2 + lamC ∑ i, sup_j |w(j, i)|`
(Eq. (5), `main.tex:121`). -/
@[nolint defsWithUnderscore]
noncomputable def colReshapedObjective (X : Matrix m n ℝ) (lamC : ℝ) (w : m × n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (((Xᵀ ⊗ₖ X) *ᵥ w) - X.vec)‖ ^ 2 + lamC * ∑ i : n, ‖fun j : m ↦ w (j, i)‖

theorem colReshapedObjective_def (X : Matrix m n ℝ) (lamC : ℝ) (w : m × n → ℝ) :
    colReshapedObjective X lamC w =
      ‖WithLp.toLp 2 (((Xᵀ ⊗ₖ X) *ᵥ w) - X.vec)‖ ^ 2 +
        lamC * ∑ i : n, ‖fun j : m ↦ w (j, i)‖ := by rfl

/-- Squared Frobenius norm of a real matrix equals the sum of squares of its entries. -/
theorem frobenius_norm_sq_eq_sum_sq (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Column-stacking `Matrix.vec` preserves the squared Euclidean / Frobenius norm. -/
theorem norm_sq_toLp_vec (A : Matrix m n ℝ) : ‖WithLp.toLp 2 A.vec‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [Matrix.vec, Real.norm_eq_abs, sq_abs]

/-- Exact equivalence between `colObjective` and its Kronecker-reshaped form
`colReshapedObjective` (Eq. (3) vs. Eq. (5)). -/
@[simp]
theorem colReshapedObjective_vec (X : Matrix m n ℝ) (lamC : ℝ) (W : Matrix n m ℝ) :
    colReshapedObjective X lamC W.vec = colObjective X lamC W := by
  rw [colReshapedObjective_def, colObjective_def, rowLinftyPenalty_def]
  have hmul : (Xᵀ ⊗ₖ X) *ᵥ W.vec - X.vec = (X * W * X - X).vec := by
    rw [Matrix.kronecker_mulVec_vec, transpose_transpose, Matrix.vec_sub]
  rw [hmul, norm_sq_toLp_vec, norm_sub_rev]; rfl

end ColObjectives

section RowObjectives

variable {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]

/-- Columnwise `ℓ_∞` regularizer `∑ j, ‖W(:,j)‖_∞` appearing in Eq. (4) (`main.tex:112`). -/
@[nolint defsWithUnderscore]
noncomputable def colLinftyPenalty (W : Matrix c m ℝ) : ℝ := ∑ j, ‖W.col j‖

theorem colLinftyPenalty_def (W : Matrix c m ℝ) : colLinftyPenalty W = ∑ j, ‖W.col j‖ := by rfl

theorem colLinftyPenalty_eq_rowLinftyPenalty_transpose (W : Matrix c m ℝ) :
    colLinftyPenalty W = rowLinftyPenalty Wᵀ := by rfl

@[simp]
theorem colLinftyPenalty_zero : colLinftyPenalty (0 : Matrix c m ℝ) = 0 := by
  simp [colLinftyPenalty_eq_rowLinftyPenalty_transpose]

theorem colLinftyPenalty_nonneg (W : Matrix c m ℝ) : 0 ≤ colLinftyPenalty W :=
  rowLinftyPenalty_nonneg Wᵀ

@[simp]
theorem colLinftyPenalty_eq_zero_iff {W : Matrix c m ℝ} : colLinftyPenalty W = 0 ↔ W = 0 := by
  rw [colLinftyPenalty_eq_rowLinftyPenalty_transpose, rowLinftyPenalty_eq_zero_iff,
    transpose_eq_zero]

/-- Row-selection convex objective `‖X - C W X‖_F^2 + lamR ∑ j, ‖W(:,j)‖_∞`
(Eq. (4), `main.tex:112`). -/
@[nolint defsWithUnderscore]
noncomputable def rowObjective (X : Matrix m n ℝ) (C : Matrix m c ℝ) (lamR : ℝ)
    (W : Matrix c m ℝ) : ℝ :=
  ‖X - C * W * X‖ ^ 2 + lamR * colLinftyPenalty W

theorem rowObjective_def (X : Matrix m n ℝ) (C : Matrix m c ℝ) (lamR : ℝ) (W : Matrix c m ℝ) :
    rowObjective X C lamR W = ‖X - C * W * X‖ ^ 2 + lamR * colLinftyPenalty W := by rfl

@[simp]
theorem rowObjective_zero_right (X : Matrix m n ℝ) (C : Matrix m c ℝ) (lamR : ℝ) :
    rowObjective X C lamR 0 = ‖X‖ ^ 2 := by simp [rowObjective_def]

theorem rowObjective_nonneg (X : Matrix m n ℝ) (C : Matrix m c ℝ) {lamR : ℝ} (hlam : 0 ≤ lamR)
    (W : Matrix c m ℝ) : 0 ≤ rowObjective X C lamR W :=
  add_nonneg (sq_nonneg _) (mul_nonneg hlam (colLinftyPenalty_nonneg W))

/-- Transpose rewrite `rowObjective X C lamR W = ‖Xᵀ - Xᵀ Wᵀ Cᵀ‖_F^2 + lamR rowLinftyPenalty Wᵀ`. -/
theorem rowObjective_eq_frobenius_transpose (X : Matrix m n ℝ) (C : Matrix m c ℝ) (lamR : ℝ)
    (W : Matrix c m ℝ) :
    rowObjective X C lamR W = ‖Xᵀ - Xᵀ * Wᵀ * Cᵀ‖ ^ 2 + lamR * rowLinftyPenalty Wᵀ := by
  rw [rowObjective_def, colLinftyPenalty_eq_rowLinftyPenalty_transpose]
  have htr : (X - C * W * X)ᵀ = Xᵀ - Xᵀ * Wᵀ * Cᵀ := by
    simp [transpose_sub, transpose_mul, Matrix.mul_assoc]
  rw [← frobenius_norm_transpose (X - C * W * X), htr]

/-- Reshaped Kronecker objective `‖(Xᵀ ⊗ C) w - vec(X)‖_2^2 + lamR ∑ j, sup_i |w(j, i)|`
(repaired stride `c` for Eq. (6), `main.tex:126, 184`). -/
@[nolint defsWithUnderscore]
noncomputable def rowReshapedObjective (X : Matrix m n ℝ) (C : Matrix m c ℝ) (lamR : ℝ)
    (w : m × c → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (((Xᵀ ⊗ₖ C) *ᵥ w) - X.vec)‖ ^ 2 + lamR * ∑ j : m, ‖fun i : c ↦ w (j, i)‖

theorem rowReshapedObjective_def (X : Matrix m n ℝ) (C : Matrix m c ℝ) (lamR : ℝ)
    (w : m × c → ℝ) :
    rowReshapedObjective X C lamR w =
      ‖WithLp.toLp 2 (((Xᵀ ⊗ₖ C) *ᵥ w) - X.vec)‖ ^ 2 +
        lamR * ∑ j : m, ‖fun i : c ↦ w (j, i)‖ := by rfl

/-- Exact equivalence between `rowObjective` and its Kronecker-reshaped form
`rowReshapedObjective` (Eq. (4) vs. Eq. (6)). -/
@[simp]
theorem rowReshapedObjective_vec (X : Matrix m n ℝ) (C : Matrix m c ℝ) (lamR : ℝ)
    (W : Matrix c m ℝ) :
    rowReshapedObjective X C lamR W.vec = rowObjective X C lamR W := by
  rw [rowReshapedObjective_def, rowObjective_def, colLinftyPenalty_def]
  have hmul : (Xᵀ ⊗ₖ C) *ᵥ W.vec - X.vec = (C * W * X - X).vec := by
    rw [Matrix.kronecker_mulVec_vec, transpose_transpose, Matrix.vec_sub]
  rw [hmul, norm_sq_toLp_vec, norm_sub_rev]; rfl

end RowObjectives

/-! ### 3. CUR Submatrix Extraction and Critical Regularization Parameters -/

section CurFactorsAndCriticalLambda

/-- Index set `I_C = {i | W(i,:) ≠ 0}` of nonzero rows of `W` (`main.tex:107, 198`). -/
@[nolint defsWithUnderscore]
noncomputable def nonzeroRowIndices {n m : Type*} [Fintype n] (W : Matrix n m ℝ) : Finset n := by
  classical exact Finset.univ.filter fun i ↦ W i ≠ 0

theorem mem_nonzeroRowIndices_iff {n m : Type*} [Fintype n] {W : Matrix n m ℝ} {i : n} :
    i ∈ nonzeroRowIndices W ↔ W i ≠ 0 := by classical simp [nonzeroRowIndices]

@[simp]
theorem nonzeroRowIndices_zero {n m : Type*} [Fintype n] :
    nonzeroRowIndices (0 : Matrix n m ℝ) = ∅ := by
  ext i; rw [mem_nonzeroRowIndices_iff]; simp only [Finset.notMem_empty, iff_false, not_not]; rfl

@[simp]
theorem nonzeroRowIndices_eq_empty_iff {n m : Type*} [Fintype n] {W : Matrix n m ℝ} :
    nonzeroRowIndices W = ∅ ↔ W = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_nonzeroRowIndices_iff, not_not]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ congrFun (h i) j, fun h i ↦ by subst h; rfl⟩

/-- Index set `I_R = {j | W(:,j) ≠ 0}` of nonzero columns of `W` (`main.tex:114, 212`). -/
@[nolint defsWithUnderscore]
noncomputable def nonzeroColIndices {c m : Type*} [Fintype m] (W : Matrix c m ℝ) : Finset m := by
  classical exact Finset.univ.filter fun j ↦ W.col j ≠ 0

theorem mem_nonzeroColIndices_iff {c m : Type*} [Fintype m] {W : Matrix c m ℝ} {j : m} :
    j ∈ nonzeroColIndices W ↔ W.col j ≠ 0 := by classical simp [nonzeroColIndices]

theorem nonzeroColIndices_eq_nonzeroRowIndices_transpose {c m : Type*} [Fintype m]
    (W : Matrix c m ℝ) : nonzeroColIndices W = nonzeroRowIndices Wᵀ := by
  ext j; rw [mem_nonzeroColIndices_iff, mem_nonzeroRowIndices_iff]; rfl

@[simp]
theorem nonzeroColIndices_zero {c m : Type*} [Fintype m] :
    nonzeroColIndices (0 : Matrix c m ℝ) = ∅ := by
  rw [nonzeroColIndices_eq_nonzeroRowIndices_transpose, transpose_zero, nonzeroRowIndices_zero]

@[simp]
theorem nonzeroColIndices_eq_empty_iff {c m : Type*} [Fintype m] {W : Matrix c m ℝ} :
    nonzeroColIndices W = ∅ ↔ W = 0 := by
  rw [nonzeroColIndices_eq_nonzeroRowIndices_transpose, nonzeroRowIndices_eq_empty_iff,
    transpose_eq_zero]

/-- Column submatrix `C = X(:, I_C)` indexed by `nonzeroRowIndices W` (`main.tex:107, 206`). -/
@[nolint defsWithUnderscore]
noncomputable def selectedColMatrix {m n : Type*} [Fintype n]
    (X : Matrix m n ℝ) (W : Matrix n m ℝ) : Matrix m (nonzeroRowIndices W) ℝ :=
  X.submatrix id Subtype.val

@[simp]
theorem selectedColMatrix_apply {m n : Type*} [Fintype n]
    (X : Matrix m n ℝ) (W : Matrix n m ℝ) (i : m) (j : nonzeroRowIndices W) :
    selectedColMatrix X W i j = X i j.1 := by rfl

/-- Row submatrix `R = X(I_R, :)` indexed by `nonzeroColIndices W` (`main.tex:114, 220`). -/
@[nolint defsWithUnderscore]
noncomputable def selectedRowMatrix {m n c : Type*} [Fintype m]
    (X : Matrix m n ℝ) (W : Matrix c m ℝ) : Matrix (nonzeroColIndices W) n ℝ :=
  X.submatrix Subtype.val id

@[simp]
theorem selectedRowMatrix_apply {m n c : Type*} [Fintype m]
    (X : Matrix m n ℝ) (W : Matrix c m ℝ) (i : nonzeroColIndices W) (j : n) :
    selectedRowMatrix X W i j = X i.1 j := by rfl

/-- Moore–Penrose CUR middle factor `U = C⁺ X R⁺` (`main.tex:76, 116, 221`). -/
@[nolint defsWithUnderscore]
noncomputable def curMiddleFactor {m n c r : Type*} [Fintype m] [Fintype n] [Fintype c] [Fintype r]
    (C : Matrix m c ℝ) (X : Matrix m n ℝ) (R : Matrix r n ℝ) : Matrix c r ℝ :=
  C.pinv * X * R.pinv

theorem curMiddleFactor_def {m n c r : Type*} [Fintype m] [Fintype n] [Fintype c] [Fintype r]
    (C : Matrix m c ℝ) (X : Matrix m n ℝ) (R : Matrix r n ℝ) :
    curMiddleFactor C X R = C.pinv * X * R.pinv := by rfl

/-- Full CUR matrix approximation `C U R = C (C⁺ X R⁺) R` (`main.tex:58, 221`). -/
@[nolint defsWithUnderscore]
noncomputable def curApproximation {m n c r : Type*} [Fintype m] [Fintype n] [Fintype c] [Fintype r]
    (C : Matrix m c ℝ) (X : Matrix m n ℝ) (R : Matrix r n ℝ) : Matrix m n ℝ :=
  C * curMiddleFactor C X R * R

theorem curApproximation_def {m n c r : Type*} [Fintype m] [Fintype n] [Fintype c] [Fintype r]
    (C : Matrix m c ℝ) (X : Matrix m n ℝ) (R : Matrix r n ℝ) :
    curApproximation C X R = C * curMiddleFactor C X R * R := by rfl

/-- Reshaped matrix `M = reshape((Xᵀ ⊗ X)ᵀ vec(X), n, m)` in Theorem 3.2 (`main.tex:143`). -/
@[nolint defsWithUnderscore]
noncomputable def colGradientMatrix {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) : Matrix n m ℝ :=
  (Matrix.vecLinearEquiv ℝ n m).symm ((Xᵀ ⊗ₖ X)ᵀ *ᵥ X.vec)

theorem colGradientMatrix_def {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    colGradientMatrix X = (Matrix.vecLinearEquiv ℝ n m).symm ((Xᵀ ⊗ₖ X)ᵀ *ᵥ X.vec) := by rfl

/-- Explicit matrix product identity `M = Xᵀ X Xᵀ` (`main.tex:143, 193`). -/
@[simp]
theorem colGradientMatrix_eq {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    colGradientMatrix X = Xᵀ * X * Xᵀ := by
  rw [colGradientMatrix_def, Matrix.transpose_kronecker, transpose_transpose,
    Matrix.kronecker_mulVec_vec, Matrix.vecLinearEquiv_symm_vec]

theorem vec_colGradientMatrix {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    (colGradientMatrix X).vec = (Xᵀ ⊗ₖ X)ᵀ *ᵥ X.vec := by
  rw [colGradientMatrix_def, ← Matrix.coe_vecLinearEquiv (R := ℝ)]
  exact (Matrix.vecLinearEquiv ℝ n m).apply_symm_apply _

/-- Reshaped matrix `N = reshape((Xᵀ ⊗ C)ᵀ vec(X), c, m)` in Theorem 3.2 (`main.tex:147`). -/
@[nolint defsWithUnderscore]
noncomputable def rowGradientMatrix {m n c : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) : Matrix c m ℝ :=
  (Matrix.vecLinearEquiv ℝ c m).symm ((Xᵀ ⊗ₖ C)ᵀ *ᵥ X.vec)

theorem rowGradientMatrix_def {m n c : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) :
    rowGradientMatrix X C = (Matrix.vecLinearEquiv ℝ c m).symm ((Xᵀ ⊗ₖ C)ᵀ *ᵥ X.vec) := by rfl

/-- Explicit matrix product identity `N = Cᵀ X Xᵀ` (`main.tex:147, 207`). -/
@[simp]
theorem rowGradientMatrix_eq {m n c : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) :
    rowGradientMatrix X C = Cᵀ * X * Xᵀ := by
  rw [rowGradientMatrix_def, Matrix.transpose_kronecker, transpose_transpose,
    Matrix.kronecker_mulVec_vec, Matrix.vecLinearEquiv_symm_vec]

theorem vec_rowGradientMatrix {m n c : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) :
    (rowGradientMatrix X C).vec = (Xᵀ ⊗ₖ C)ᵀ *ᵥ X.vec := by
  rw [rowGradientMatrix_def, ← Matrix.coe_vecLinearEquiv (R := ℝ)]
  exact (Matrix.vecLinearEquiv ℝ c m).apply_symm_apply _

/-- Critical column regularization parameter `λ_C^* = 2 ‖M‖_∞` of Theorem 3.2 (`main.tex:145`). -/
@[nolint defsWithUnderscore]
noncomputable def criticalLambdaC {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) : ℝ :=
  2 * linftyOpNorm (colGradientMatrix X)

theorem criticalLambdaC_def {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    criticalLambdaC X = 2 * linftyOpNorm (colGradientMatrix X) := by rfl

theorem criticalLambdaC_nonneg {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    0 ≤ criticalLambdaC X := mul_nonneg zero_le_two (linftyOpNorm_nonneg _)

/-- Critical row regularization parameter `λ_R^* = 2 ‖N‖_1` of Theorem 3.2 (`main.tex:149`). -/
@[nolint defsWithUnderscore]
noncomputable def criticalLambdaR {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) : ℝ :=
  2 * l1OpNorm (rowGradientMatrix X C)

theorem criticalLambdaR_def {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) :
    criticalLambdaR X C = 2 * l1OpNorm (rowGradientMatrix X C) := by rfl

theorem criticalLambdaR_nonneg {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) : 0 ≤ criticalLambdaR X C :=
  mul_nonneg zero_le_two (l1OpNorm_nonneg _)

end CurFactorsAndCriticalLambda

/-! ### 4. Proximal Operator of `ℓ_∞` and Surrogate Fixed-Point Operators -/

section Proximal

variable {m : Type*} [Fintype m]

/-- Objective `(1/2) ‖y - x‖_2^2 + α ‖y‖_∞` defining `\textbf{prox}_{α ‖·‖_∞}(x)`
(Eq. (8), `main.tex:266`). -/
@[nolint defsWithUnderscore]
noncomputable def linftyProxObjective (α : ℝ) (x y : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - x)‖ ^ 2 + α * ‖y‖

theorem linftyProxObjective_def (α : ℝ) (x y : m → ℝ) :
    linftyProxObjective α x y = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - x)‖ ^ 2 + α * ‖y‖ := by rfl

@[simp]
theorem linftyProxObjective_self (α : ℝ) (x : m → ℝ) :
    linftyProxObjective α x x = α * ‖x‖ := by simp [linftyProxObjective_def]

private theorem norm_le_norm_toLp_two (y : m → ℝ) : ‖y‖ ≤ ‖WithLp.toLp 2 y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖y k‖) (Finset.mem_univ j)

private theorem continuous_linftyProxObjective (α : ℝ) (x : m → ℝ) :
    Continuous (linftyProxObjective α x) := by
  unfold linftyProxObjective
  have hlin : Continuous (fun y : m → ℝ ↦ WithLp.toLp 2 (y - x)) :=
    (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)
  fun_prop

/-- For `0 ≤ α`, `linftyProxObjective α x` is strictly convex on `ℝ^m`. -/
theorem strictConvexOn_linftyProxObjective {α : ℝ} (hα : 0 ≤ α) (x : m → ℝ) :
    StrictConvexOn ℝ Set.univ (linftyProxObjective α x) := by
  have hquad : StrictConvexOn ℝ Set.univ
      (fun y : m → ℝ ↦ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - x)‖ ^ 2) := by
    refine ⟨convex_univ, fun y _ z _ hyz a b ha hb hab ↦ ?_⟩
    have hb' : b = 1 - a := by linarith
    have h1 : a • WithLp.toLp 2 (y - x) + b • WithLp.toLp 2 (z - x) =
        WithLp.toLp 2 (z - x) + a • WithLp.toLp 2 (y - z) :=
      (WithLp.linearEquiv 2 ℝ (m → ℝ)).injective <| funext fun j ↦ by
        change a * (y j - x j) + b * (z j - x j) = (z j - x j) + a * (y j - z j)
        rw [hb']; ring
    have h2 : WithLp.toLp 2 (y - x) =
        WithLp.toLp 2 (z - x) + WithLp.toLp 2 (y - z) :=
      (WithLp.linearEquiv 2 ℝ (m → ℝ)).injective <| funext fun j ↦ by
        change y j - x j = (z j - x j) + (y j - z j); ring
    have hcomb : WithLp.toLp 2 ((a • y + b • z) - x) =
        a • WithLp.toLp 2 (y - x) + b • WithLp.toLp 2 (z - x) :=
      (WithLp.linearEquiv 2 ℝ (m → ℝ)).injective <| funext fun j ↦ by
        change (a * y j + b * z j) - x j = a * (y j - x j) + b * (z j - x j)
        rw [hb']; ring
    have hpos : 0 < ‖WithLp.toLp 2 (y - z)‖ ^ 2 := by
      refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
      intro h0
      exact hyz (sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp h0))
    dsimp only
    simp only [smul_eq_mul]
    rw [hcomb, h1, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha, mul_pow, h2, norm_add_sq_real, hb']
    have hab_pos : 0 < a * (1 - a) * ‖WithLp.toLp 2 (y - z)‖ ^ 2 :=
      mul_pos (mul_pos ha (by linarith)) hpos
    linarith
  exact hquad.add_convexOn (convexOn_univ_norm.smul hα)

/-- Existence and uniqueness of the global minimizer of `linftyProxObjective α x` for `0 ≤ α`. -/
theorem existsUnique_isMinOn_linftyProxObjective {α : ℝ} (hα : 0 ≤ α) (x : m → ℝ) :
    ∃! y : m → ℝ, IsMinOn (linftyProxObjective α x) Set.univ y := by
  let R : ℝ := Real.sqrt (2 * α * ‖x‖ + 1)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hrad_pos : 0 < 2 * α * ‖x‖ + 1 := by positivity
  obtain ⟨y₀, _, hy₀_min⟩ :=
    (isCompact_closedBall x R).exists_isMinOn (Metric.nonempty_closedBall.mpr hR_nonneg)
      (continuous_linftyProxObjective α x).continuousOn
  have hy₀_le_x : linftyProxObjective α x y₀ ≤ α * ‖x‖ := by
    simpa [linftyProxObjective_self] using hy₀_min (Metric.mem_closedBall_self hR_nonneg)
  have hy₀_univ : IsMinOn (linftyProxObjective α x) Set.univ y₀ := by
    intro y _
    by_cases hy : y ∈ Metric.closedBall x R
    · exact hy₀_min hy
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      have hlt : R < ‖WithLp.toLp 2 (y - x)‖ := hy.trans_le (norm_le_norm_toLp_two (y - x))
      have hsq : 2 * α * ‖x‖ + 1 < ‖WithLp.toLp 2 (y - x)‖ ^ 2 := by
        have := (sq_lt_sq₀ hR_nonneg (norm_nonneg _)).mpr hlt
        rwa [Real.sq_sqrt hrad_pos.le] at this
      have hpen : 0 ≤ α * ‖y‖ := mul_nonneg hα (norm_nonneg y)
      change linftyProxObjective α x y₀ ≤ linftyProxObjective α x y
      rw [linftyProxObjective_def α x y]
      linarith
  refine ⟨y₀, hy₀_univ, fun z hz ↦ ?_⟩
  by_contra hne
  obtain ⟨_, hsc⟩ := strictConvexOn_linftyProxObjective hα x
  have hmid := hsc (Set.mem_univ z) (Set.mem_univ y₀) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hz_le : linftyProxObjective α x y₀ ≤ linftyProxObjective α x z := hy₀_univ (Set.mem_univ z)
  have hy_le : linftyProxObjective α x z ≤ linftyProxObjective α x y₀ := hz (Set.mem_univ y₀)
  have hmid_ge : linftyProxObjective α x y₀ ≤
      linftyProxObjective α x ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • y₀) :=
    hy₀_univ (Set.mem_univ _)
  linarith

/-- Proximal operator `\textbf{prox}_{α ‖·‖_∞}(x)` of `α ‖·‖_∞` on `ℝ^m`
(Eq. (8), `main.tex:266`). -/
@[nolint defsWithUnderscore]
noncomputable def linftyProx (α : ℝ) (x : m → ℝ) : m → ℝ :=
  if hα : 0 ≤ α then (existsUnique_isMinOn_linftyProxObjective hα x).choose else x

theorem isMinOn_linftyProx {α : ℝ} (hα : 0 ≤ α) (x : m → ℝ) :
    IsMinOn (linftyProxObjective α x) Set.univ (linftyProx α x) := by
  unfold linftyProx
  rw [dite_eq_left_of_eq_true (eq_true hα)]
  exact (existsUnique_isMinOn_linftyProxObjective hα x).choose_spec.1

theorem eq_linftyProx_iff_isMinOn {α : ℝ} (hα : 0 ≤ α) {x y : m → ℝ} :
    y = linftyProx α x ↔ IsMinOn (linftyProxObjective α x) Set.univ y := by
  refine ⟨fun h ↦ h ▸ isMinOn_linftyProx hα x, fun hy ↦ ?_⟩
  unfold linftyProx
  rw [dite_eq_left_of_eq_true (eq_true hα)]
  exact (existsUnique_isMinOn_linftyProxObjective hα x).choose_spec.2 y hy

@[simp]
theorem linftyProx_zero_left (x : m → ℝ) : linftyProx 0 x = x := by
  symm
  rw [eq_linftyProx_iff_isMinOn le_rfl]
  intro y _
  change linftyProxObjective 0 x x ≤ linftyProxObjective 0 x y
  rw [linftyProxObjective_self, linftyProxObjective_def, zero_mul, zero_mul, add_zero]
  positivity

@[simp]
theorem linftyProx_zero_right {α : ℝ} (hα : 0 ≤ α) : linftyProx α (0 : m → ℝ) = 0 := by
  symm
  rw [eq_linftyProx_iff_isMinOn hα]
  intro y _
  change linftyProxObjective α 0 0 ≤ linftyProxObjective α 0 y
  rw [linftyProxObjective_self, linftyProxObjective_def, norm_zero, mul_zero, sub_zero]
  exact add_nonneg (by positivity) (mul_nonneg hα (norm_nonneg y))

end Proximal

section ColSurrogate

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Surrogate functional `\widehat{J}(W, Z)` for `colObjective` (`main.tex:243`). -/
@[nolint defsWithUnderscore]
noncomputable def surrogateObjective (X : Matrix m n ℝ) (lamC μ : ℝ)
    (W Z : Matrix n m ℝ) : ℝ :=
  ‖X - X * W * X‖ ^ 2 + lamC * rowLinftyPenalty W +
    μ * ‖W - Z‖ ^ 2 - ‖X * W * X - X * Z * X‖ ^ 2

theorem surrogateObjective_def (X : Matrix m n ℝ) (lamC μ : ℝ) (W Z : Matrix n m ℝ) :
    surrogateObjective X lamC μ W Z =
      ‖X - X * W * X‖ ^ 2 + lamC * rowLinftyPenalty W +
        μ * ‖W - Z‖ ^ 2 - ‖X * W * X - X * Z * X‖ ^ 2 := by rfl

theorem surrogateObjective_eq_colObjective_add (X : Matrix m n ℝ) (lamC μ : ℝ)
    (W Z : Matrix n m ℝ) :
    surrogateObjective X lamC μ W Z =
      colObjective X lamC W + μ * ‖W - Z‖ ^ 2 - ‖X * W * X - X * Z * X‖ ^ 2 := by
  rw [surrogateObjective_def, colObjective_def]

@[simp]
theorem surrogateObjective_self (X : Matrix m n ℝ) (lamC μ : ℝ) (W : Matrix n m ℝ) :
    surrogateObjective X lamC μ W W = colObjective X lamC W := by
  simp [surrogateObjective_eq_colObjective_add]

/-- Auxiliary matrix `L(Z) = μ Zᵀ + X Xᵀ X - X Xᵀ Zᵀ Xᵀ X` (`main.tex:255, 349`). -/
@[nolint defsWithUnderscore]
noncomputable def surrogateAuxMatrix (X : Matrix m n ℝ) (μ : ℝ) (Z : Matrix n m ℝ) :
    Matrix m n ℝ :=
  μ • Zᵀ + X * Xᵀ * X - X * Xᵀ * Zᵀ * Xᵀ * X

theorem surrogateAuxMatrix_def (X : Matrix m n ℝ) (μ : ℝ) (Z : Matrix n m ℝ) :
    surrogateAuxMatrix X μ Z = μ • Zᵀ + X * Xᵀ * X - X * Xᵀ * Zᵀ * Xᵀ * X := by rfl

@[simp]
theorem surrogateAuxMatrix_zero (X : Matrix m n ℝ) (μ : ℝ) :
    surrogateAuxMatrix X μ 0 = X * Xᵀ * X := by simp [surrogateAuxMatrix_def]

/-- Linear operator `\mathscr{L} : U ↦ μ U - X Xᵀ U Xᵀ X` on `Matrix m n ℝ` from Lemma 4.4
(`main.tex:432`). -/
@[nolint defsWithUnderscore]
noncomputable def surrogateLinearOp (X : Matrix m n ℝ) (μ : ℝ) :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ where
  toFun := fun U ↦ μ • U - X * Xᵀ * U * Xᵀ * X
  map_add' := fun U V ↦ by simp only [smul_add, Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' := fun a U ↦ by
    simp only [RingHom.id_apply, smul_sub, Matrix.mul_smul, Matrix.smul_mul]
    rw [smul_comm μ a U]

@[simp]
theorem surrogateLinearOp_apply (X : Matrix m n ℝ) (μ : ℝ) (U : Matrix m n ℝ) :
    surrogateLinearOp X μ U = μ • U - X * Xᵀ * U * Xᵀ * X := by rfl

theorem surrogateAuxMatrix_sub (X : Matrix m n ℝ) (μ : ℝ) (Z Z' : Matrix n m ℝ) :
    surrogateAuxMatrix X μ Z - surrogateAuxMatrix X μ Z' =
      surrogateLinearOp X μ (Z - Z')ᵀ := by
  rw [surrogateAuxMatrix_def, surrogateAuxMatrix_def, surrogateLinearOp_apply]
  simp only [transpose_sub, smul_sub, Matrix.mul_sub, Matrix.sub_mul]; abel

/-- Nonlinear surrogate operator `T_{X, μ, lamC} : ℝ^{n × m} → ℝ^{n × m}` defined in Section 4
(`main.tex:347-356`). -/
@[nolint defsWithUnderscore]
noncomputable def surrogateStep (X : Matrix m n ℝ) (μ lamC : ℝ) (Z : Matrix n m ℝ) :
    Matrix n m ℝ :=
  Matrix.of fun i ↦ linftyProx (lamC / (2 * μ)) (μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i)

theorem surrogateStep_def (X : Matrix m n ℝ) (μ lamC : ℝ) (Z : Matrix n m ℝ) :
    surrogateStep X μ lamC Z =
      Matrix.of fun i ↦ linftyProx (lamC / (2 * μ)) (μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i) := by
  rfl

@[simp]
theorem surrogateStep_row (X : Matrix m n ℝ) (μ lamC : ℝ) (Z : Matrix n m ℝ) (i : n) :
    surrogateStep X μ lamC Z i =
      linftyProx (lamC / (2 * μ)) (μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i) := by rfl

theorem isMinOn_surrogateStep_row (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC)
    (Z : Matrix n m ℝ) (i : n) :
    IsMinOn (linftyProxObjective (lamC / (2 * μ)) (μ⁻¹ • (surrogateAuxMatrix X μ Z)ᵀ i))
      Set.univ (surrogateStep X μ lamC Z i) := by
  rw [surrogateStep_row]
  exact isMinOn_linftyProx (div_nonneg hlam (by positivity)) _

/-- Iterate sequence `W^k = T_{X, μ, lamC}^k(W^0)` generated by Algorithm 2
(`main.tex:275-285, 357, 369`). -/
@[nolint defsWithUnderscore]
noncomputable def surrogateIterates (X : Matrix m n ℝ) (μ lamC : ℝ) (W₀ : Matrix n m ℝ)
    (k : ℕ) : Matrix n m ℝ :=
  (surrogateStep X μ lamC)^[k] W₀

theorem surrogateIterates_def (X : Matrix m n ℝ) (μ lamC : ℝ) (W₀ : Matrix n m ℝ) (k : ℕ) :
    surrogateIterates X μ lamC W₀ k = (surrogateStep X μ lamC)^[k] W₀ := by rfl

@[simp]
theorem surrogateIterates_zero (X : Matrix m n ℝ) (μ lamC : ℝ) (W₀ : Matrix n m ℝ) :
    surrogateIterates X μ lamC W₀ 0 = W₀ := by rfl

@[simp]
theorem surrogateIterates_succ (X : Matrix m n ℝ) (μ lamC : ℝ) (W₀ : Matrix n m ℝ) (k : ℕ) :
    surrogateIterates X μ lamC W₀ (k + 1) =
      surrogateStep X μ lamC (surrogateIterates X μ lamC W₀ k) := by
  rw [surrogateIterates_def, surrogateIterates_def, Function.iterate_succ_apply']

end ColSurrogate

section RowSurrogate

variable {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]

/-- Row-selection surrogate functional for line 19 of Algorithm 1 (`main.tex:232, 294, 345`). -/
@[nolint defsWithUnderscore]
noncomputable def rowSurrogateObjective (X : Matrix m n ℝ) (C : Matrix m c ℝ) (lamR μ_R : ℝ)
    (W Z : Matrix c m ℝ) : ℝ :=
  ‖X - C * W * X‖ ^ 2 + lamR * colLinftyPenalty W +
    μ_R * ‖W - Z‖ ^ 2 - ‖C * W * X - C * Z * X‖ ^ 2

theorem rowSurrogateObjective_def (X : Matrix m n ℝ) (C : Matrix m c ℝ) (lamR μ_R : ℝ)
    (W Z : Matrix c m ℝ) :
    rowSurrogateObjective X C lamR μ_R W Z =
      ‖X - C * W * X‖ ^ 2 + lamR * colLinftyPenalty W +
        μ_R * ‖W - Z‖ ^ 2 - ‖C * W * X - C * Z * X‖ ^ 2 := by rfl

@[simp]
theorem rowSurrogateObjective_self (X : Matrix m n ℝ) (C : Matrix m c ℝ) (lamR μ_R : ℝ)
    (W : Matrix c m ℝ) :
    rowSurrogateObjective X C lamR μ_R W W = rowObjective X C lamR W := by
  simp [rowSurrogateObjective_def, rowObjective_def]

/-- Auxiliary matrix `μ_R Z + Cᵀ X Xᵀ - Cᵀ C Z X Xᵀ` decoupling the columns of `W` in the
row-selection surrogate functional (`main.tex:294`). -/
@[nolint defsWithUnderscore]
noncomputable def rowSurrogateAuxMatrix (X : Matrix m n ℝ) (C : Matrix m c ℝ) (μ_R : ℝ)
    (Z : Matrix c m ℝ) : Matrix c m ℝ :=
  μ_R • Z + Cᵀ * X * Xᵀ - Cᵀ * C * Z * X * Xᵀ

theorem rowSurrogateAuxMatrix_def (X : Matrix m n ℝ) (C : Matrix m c ℝ) (μ_R : ℝ)
    (Z : Matrix c m ℝ) :
    rowSurrogateAuxMatrix X C μ_R Z = μ_R • Z + Cᵀ * X * Xᵀ - Cᵀ * C * Z * X * Xᵀ := by rfl

/-- Columnwise proximal update operator for the line 19 row-selection minimization
(`main.tex:294, 345`). -/
@[nolint defsWithUnderscore]
noncomputable def rowSurrogateStep (X : Matrix m n ℝ) (C : Matrix m c ℝ) (μ_R lamR : ℝ)
    (Z : Matrix c m ℝ) : Matrix c m ℝ :=
  (Matrix.of fun j : m ↦
    linftyProx (lamR / (2 * μ_R)) (μ_R⁻¹ • (rowSurrogateAuxMatrix X C μ_R Z)ᵀ j))ᵀ

theorem rowSurrogateStep_def (X : Matrix m n ℝ) (C : Matrix m c ℝ) (μ_R lamR : ℝ)
    (Z : Matrix c m ℝ) :
    rowSurrogateStep X C μ_R lamR Z =
      (Matrix.of fun j : m ↦
        linftyProx (lamR / (2 * μ_R)) (μ_R⁻¹ • (rowSurrogateAuxMatrix X C μ_R Z)ᵀ j))ᵀ := by rfl

/-- Iterate sequence for the row-selection surrogate functional algorithm (`main.tex:294, 345`). -/
@[nolint defsWithUnderscore]
noncomputable def rowSurrogateIterates (X : Matrix m n ℝ) (C : Matrix m c ℝ) (μ_R lamR : ℝ)
    (W₀ : Matrix c m ℝ) (k : ℕ) : Matrix c m ℝ :=
  (rowSurrogateStep X C μ_R lamR)^[k] W₀

theorem rowSurrogateIterates_def (X : Matrix m n ℝ) (C : Matrix m c ℝ) (μ_R lamR : ℝ)
    (W₀ : Matrix c m ℝ) (k : ℕ) :
    rowSurrogateIterates X C μ_R lamR W₀ k = (rowSurrogateStep X C μ_R lamR)^[k] W₀ := by rfl

@[simp]
theorem rowSurrogateIterates_zero (X : Matrix m n ℝ) (C : Matrix m c ℝ) (μ_R lamR : ℝ)
    (W₀ : Matrix c m ℝ) :
    rowSurrogateIterates X C μ_R lamR W₀ 0 = W₀ := by rfl

@[simp]
theorem rowSurrogateIterates_succ (X : Matrix m n ℝ) (C : Matrix m c ℝ) (μ_R lamR : ℝ)
    (W₀ : Matrix c m ℝ) (k : ℕ) :
    rowSurrogateIterates X C μ_R lamR W₀ (k + 1) =
      rowSurrogateStep X C μ_R lamR (rowSurrogateIterates X C μ_R lamR W₀ k) := by
  rw [rowSurrogateIterates_def, rowSurrogateIterates_def, Function.iterate_succ_apply']

end RowSurrogate

end Papers.arxiv_2505_16032
