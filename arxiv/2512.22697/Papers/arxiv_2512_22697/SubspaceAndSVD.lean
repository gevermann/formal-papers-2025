module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Meza, Rahul Singh, "Canonical
   correlation regression with noisy data", arXiv:2512.22697 (v1),
   https://arxiv.org/abs/2512.22697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Orthogonal Projectors, Pseudoinverses, and Truncated SVD Factorizations

This module establishes the Moore-Penrose column-space and row-space orthogonal projectors,
orthonormal-sandwich pseudoinverse formulas, exact positive rank-$r$ compact SVDs, and rank-$r$
truncated compact SVDs (including top-$r$ singular subspace optimality and Eckart-Young spectral
residual bounds) used throughout the analysis of canonical correlation regression under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2512_22697.colProj`, `Papers.arxiv_2512_22697.rowProj`,
  `Papers.arxiv_2512_22697.whitenedFactor`: Moore-Penrose column-space and row-space orthogonal
  projectors and whitened polar factor $\underline{A} = U_A V_A^\top$.
* `Papers.arxiv_2512_22697.pinv_orthonormal_sandwich`,
  `Papers.arxiv_2512_22697.pinv_diagonal_of_pos`,
  `Papers.arxiv_2512_22697.rowProj_eq_one_of_rank_eq`: pseudoinverse and projector identities.
* `Papers.arxiv_2512_22697.IsRankCompactSVD`,
  `Papers.arxiv_2512_22697.IsTruncatedCompactSVD`,
  `Papers.arxiv_2512_22697.exists_isTruncatedCompactSVD`,
  `Papers.arxiv_2512_22697.exists_isRankCompactSVD`: exact rank-$r$ compact SVD and
  rank-$r$ truncated compact SVD predicates and existence.
* `Papers.arxiv_2512_22697.IsTruncatedCompactSVD.isTopLeftSingularBasis_U`,
  `Papers.arxiv_2512_22697.IsTruncatedCompactSVD.isTopLeftSingularBasis_V`,
  `Papers.arxiv_2512_22697.IsTruncatedCompactSVD.spectralNorm_sub_eval_le`,
  `Papers.arxiv_2512_22697.IsTruncatedCompactSVD.eval_eq_of_rank_le`,
  `Papers.arxiv_2512_22697.singularValue_mul_ge_left`,
  `Papers.arxiv_2512_22697.singularValue_mul_ge_right`: top-$r$ singular
  subspace characterization, truncation error bound, and multiplicative singular-value bounds.

## Source correspondence

Corresponds to `arXiv:2512.22697v1`, Sections `\label{sec:model}` and `\label{sec:algo}`
(`2_model.tex`, `3_algo.tex`, and `A_proofs.tex`).
-/

public section

namespace Papers.arxiv_2512_22697

open scoped InnerProductSpace Matrix

/-! ### 1. Orthogonal Projectors and Pseudoinverse Calculus -/

/-- Orthogonal projector $A A^\dagger \in \mathbb{R}^{m \times m}$ onto the column space of $A$. -/
noncomputable def colProj {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  A * A.pinv

theorem colProj_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : colProj A = A * A.pinv := by rfl

/-- Orthogonal projector $A^\dagger A \in \mathbb{R}^{d \times d}$ onto the row space of $A$. -/
noncomputable def rowProj {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  A.pinv * A

theorem rowProj_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : rowProj A = A.pinv * A := by rfl

private theorem conjTranspose_real_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : Aᴴ = Aᵀ := by
  ext i j; simp [Matrix.conjTranspose_apply]

@[simp] theorem pinv_transpose_real {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    Aᵀ.pinv = A.pinvᵀ := by
  rw [← conjTranspose_real_eq A, ← conjTranspose_real_eq A.pinv, Matrix.pinv_conjTranspose]

/-- Column-space projector is symmetric. -/
@[simp] theorem colProj_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    (colProj A)ᵀ = colProj A := by
  rw [colProj_def, ← conjTranspose_real_eq, (Matrix.isHermitian_mul_pinv A).eq]

/-- Row-space projector is symmetric. -/
@[simp] theorem rowProj_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    (rowProj A)ᵀ = rowProj A := by
  rw [rowProj_def, ← conjTranspose_real_eq, (Matrix.isHermitian_pinv_mul A).eq]

/-- Row-space projector of $A$ equals column-space projector of $A^\top$. -/
theorem rowProj_eq_colProj_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    rowProj A = colProj Aᵀ := by
  rw [rowProj_def, colProj_def, pinv_transpose_real, ← Matrix.transpose_mul, ← rowProj_def,
    rowProj_transpose]

/-- Column-space projector is idempotent. -/
@[simp] theorem colProj_mul_colProj {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    colProj A * colProj A = colProj A := by
  rw [colProj_def, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

/-- Row-space projector is idempotent. -/
@[simp] theorem rowProj_mul_rowProj {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    rowProj A * rowProj A = rowProj A := by
  rw [rowProj_def, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]

@[simp] theorem colProj_mul_self {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    colProj A * A = A := by
  rw [colProj_def, Matrix.mul_pinv_mul_self]

@[simp] theorem self_mul_rowProj {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    A * rowProj A = A := by
  rw [rowProj_def, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

@[simp] theorem pinv_mul_colProj {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    A.pinv * colProj A = A.pinv := by
  rw [colProj_def, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]

@[simp] theorem rowProj_mul_pinv {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    rowProj A * A.pinv = A.pinv := by
  rw [rowProj_def, Matrix.pinv_mul_self_mul_pinv]

/-- Alternative formula $\mathrm{proj}_\Delta = \Delta^\top (\Delta \Delta^\top)^\dagger \Delta$. -/
theorem rowProj_eq_transpose_mul_pinv_mul_transpose_mul {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) :
    rowProj A = Aᵀ * (A * Aᵀ).pinv * A := by
  have h1 : (A * Aᵀ) * (A.pinvᵀ * A.pinv) * (A * Aᵀ) = A * Aᵀ := by
    calc (A * Aᵀ) * (A.pinvᵀ * A.pinv) * (A * Aᵀ)
        = A * (Aᵀ * A.pinvᵀ) * (A.pinv * A) * Aᵀ := by simp only [Matrix.mul_assoc]
      _ = A * (A.pinv * A)ᵀ * (rowProj A) * Aᵀ := by rw [← Matrix.transpose_mul, rowProj_def]
      _ = A * rowProj A * rowProj A * Aᵀ := by rw [← rowProj_def, rowProj_transpose]
      _ = A * Aᵀ := by rw [self_mul_rowProj, self_mul_rowProj]
  have h2 : (A.pinvᵀ * A.pinv) * (A * Aᵀ) * (A.pinvᵀ * A.pinv) = A.pinvᵀ * A.pinv := by
    calc (A.pinvᵀ * A.pinv) * (A * Aᵀ) * (A.pinvᵀ * A.pinv)
        = A.pinvᵀ * ((A.pinv * A) * (Aᵀ * A.pinvᵀ)) * A.pinv := by simp only [Matrix.mul_assoc]
      _ = A.pinvᵀ * (rowProj A * (rowProj A)ᵀ) * A.pinv := by
          rw [← Matrix.transpose_mul, rowProj_def]
      _ = A.pinvᵀ * (rowProj A * rowProj A) * A.pinv := by rw [rowProj_transpose]
      _ = A.pinvᵀ * A.pinv := by rw [rowProj_mul_rowProj, Matrix.mul_assoc, rowProj_mul_pinv]
  have h3 : ((A * Aᵀ) * (A.pinvᵀ * A.pinv)).IsHermitian := by
    have heq : (A * Aᵀ) * (A.pinvᵀ * A.pinv) = colProj A := by
      calc (A * Aᵀ) * (A.pinvᵀ * A.pinv)
          = A * (Aᵀ * A.pinvᵀ) * A.pinv := by simp only [Matrix.mul_assoc]
        _ = A * (rowProj A)ᵀ * A.pinv := by rw [← Matrix.transpose_mul, rowProj_def]
        _ = A * rowProj A * A.pinv := by rw [rowProj_transpose]
        _ = colProj A := by rw [self_mul_rowProj, colProj_def]
    rw [heq]; exact Matrix.isHermitian_mul_pinv A
  have h4 : ((A.pinvᵀ * A.pinv) * (A * Aᵀ)).IsHermitian := by
    have heq : (A.pinvᵀ * A.pinv) * (A * Aᵀ) = colProj (A.pinvᵀ) := by
      calc (A.pinvᵀ * A.pinv) * (A * Aᵀ)
          = A.pinvᵀ * (rowProj A) * Aᵀ := by simp only [rowProj_def, Matrix.mul_assoc]
        _ = A.pinvᵀ * (rowProj A)ᵀ * Aᵀ := by rw [rowProj_transpose]
        _ = A.pinvᵀ * (A * rowProj A)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = A.pinvᵀ * Aᵀ := by rw [self_mul_rowProj]
        _ = colProj (A.pinvᵀ) := by
          rw [colProj_def, ← pinv_transpose_real, Matrix.pinv_pinv]
    rw [heq]; exact Matrix.isHermitian_mul_pinv _
  have hpinv : (A * Aᵀ).pinv = A.pinvᵀ * A.pinv :=
    Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨h1, h2, h3, h4⟩
  rw [hpinv]
  calc rowProj A = (rowProj A)ᵀ * rowProj A := by rw [rowProj_transpose, rowProj_mul_rowProj]
    _ = Aᵀ * (A.pinvᵀ * A.pinv) * A := by
        simp only [rowProj_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Spectral norm of any symmetric idempotent matrix is at most $1$. -/
theorem spectralNorm_le_one_of_symm_idempotent {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hsym : Pᵀ = P) (hidem : P * P = P) : Matrix.spectralNorm P ≤ 1 := by
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
  rw [one_mul]
  have hone : ∀ y : EuclideanSpace ℝ (Fin m),
      (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin y = y :=
    fun y ↦ by ext i; exact congrFun (Matrix.one_mulVec y.ofLp) i
  have hsq : ‖P.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ * ‖P.toEuclideanLin x‖ := by
    calc ‖P.toEuclideanLin x‖ ^ 2
        = ⟪P.toEuclideanLin x, P.toEuclideanLin x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪P.toEuclideanLin x, (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin
            (P.toEuclideanLin x)⟫_ℝ := by rw [hone]
      _ = ⟪x, (Pᴴ * (1 : Matrix (Fin m) (Fin m) ℝ) * P).toEuclideanLin x⟫_ℝ :=
          Matrix.inner_toEuclideanLin_toEuclideanLin P 1 x
      _ = ⟪x, P.toEuclideanLin x⟫_ℝ := by
          rw [conjTranspose_real_eq, hsym, Matrix.mul_one, hidem]
      _ ≤ ‖x‖ * ‖P.toEuclideanLin x‖ := real_inner_le_norm _ _
  by_cases h0 : ‖P.toEuclideanLin x‖ = 0
  · rw [h0]; exact norm_nonneg x
  · have hpos : 0 < ‖P.toEuclideanLin x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem spectralNorm_colProj_le_one {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix.spectralNorm (colProj A) ≤ 1 :=
  spectralNorm_le_one_of_symm_idempotent (colProj_transpose A) (colProj_mul_colProj A)

theorem spectralNorm_rowProj_le_one {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix.spectralNorm (rowProj A) ≤ 1 :=
  spectralNorm_le_one_of_symm_idempotent (rowProj_transpose A) (rowProj_mul_rowProj A)

/-- Moore-Penrose pseudoinverse of an orthonormal-column sandwich $U M V^\top$. -/
theorem pinv_orthonormal_sandwich {m n r s : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin s) ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (M : Matrix (Fin r) (Fin s) ℝ) :
    (U * M * Vᵀ).pinv = V * M.pinv * Uᵀ := by
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hVtV : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (U * M * Vᵀ) * (V * M.pinv * Uᵀ) * (U * M * Vᵀ)
        = U * (M * (Vᵀ * V) * M.pinv * (Uᵀ * U) * M) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = U * M * Vᵀ := by rw [hVtV, hUtU, Matrix.mul_one, Matrix.mul_one, Matrix.mul_pinv_mul_self]
  · calc (V * M.pinv * Uᵀ) * (U * M * Vᵀ) * (V * M.pinv * Uᵀ)
        = V * (M.pinv * (Uᵀ * U) * M * (Vᵀ * V) * M.pinv) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = V * M.pinv * Uᵀ := by
          rw [hUtU, hVtV, Matrix.mul_one, Matrix.mul_one, Matrix.pinv_mul_self_mul_pinv]
  · rw [Matrix.IsHermitian, conjTranspose_real_eq]
    have hsimp : (U * M * Vᵀ) * (V * M.pinv * Uᵀ) = U * colProj M * Uᵀ := by
      calc (U * M * Vᵀ) * (V * M.pinv * Uᵀ)
          = U * (M * (Vᵀ * V) * M.pinv) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * colProj M * Uᵀ := by rw [hVtV, Matrix.mul_one, colProj_def]
    rw [hsimp]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, colProj_transpose,
      Matrix.mul_assoc]
  · rw [Matrix.IsHermitian, conjTranspose_real_eq]
    have hsimp : (V * M.pinv * Uᵀ) * (U * M * Vᵀ) = V * rowProj M * Vᵀ := by
      calc (V * M.pinv * Uᵀ) * (U * M * Vᵀ)
          = V * (M.pinv * (Uᵀ * U) * M) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * rowProj M * Vᵀ := by rw [hUtU, Matrix.mul_one, rowProj_def]
    rw [hsimp]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, rowProj_transpose,
      Matrix.mul_assoc]

/-- Pseudoinverse of a diagonal matrix with strictly positive entries. -/
theorem pinv_diagonal_of_pos {r : ℕ} {s : Fin r → ℝ} (hs : ∀ i, 0 < s i) :
    (Matrix.diagonal s).pinv = Matrix.diagonal (fun i ↦ (s i)⁻¹) := by
  have hmul : Matrix.diagonal s * Matrix.diagonal (fun i ↦ (s i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (hs i).ne'
  have hmul' : Matrix.diagonal (fun i ↦ (s i)⁻¹) * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext i; exact inv_mul_cancel₀ (hs i).ne'
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul, Matrix.one_mul]
  · rw [hmul', Matrix.one_mul]
  · rw [hmul]; exact Matrix.isHermitian_one
  · rw [hmul']; exact Matrix.isHermitian_one

/-- Row projector of a full-column-rank matrix $A \in \mathbb{R}^{m \times d}$
($\mathrm{rank}(A)=d$) is the identity matrix $I_d$. -/
theorem rowProj_eq_one_of_rank_eq {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} (hr : A.rank = d) :
    rowProj A = 1 := by
  have hcard : A.rank = Fintype.card (Fin d) := by simpa using hr
  have hinj : Function.Injective A.mulVec := A.rank_eq_card_iff_mulVec_injective.mp hcard
  have hdet : IsUnit (Aᴴ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mpr hcard)
  rw [rowProj_def, Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc,
    (Aᴴ * A).nonsing_inv_mul hdet]

/-! ### 2. Exact Positive Compact SVDs and Truncated Compact SVDs -/

/-- Whitened factorization $\underline{A} = U_A V_A^\top$ discarding singular-value scaling. -/
def whitenedFactor {m d r : ℕ} (D : Matrix.CompactSVD m d r) : Matrix (Fin m) (Fin d) ℝ :=
  D.U * D.Vᵀ

theorem whitenedFactor_def {m d r : ℕ} (D : Matrix.CompactSVD m d r) :
    whitenedFactor D = D.U * D.Vᵀ := by rfl

@[simp] theorem whitenedFactor_apply {m d r : ℕ} (D : Matrix.CompactSVD m d r)
    (i : Fin m) (j : Fin d) :
    whitenedFactor D i j = (D.U * D.Vᵀ) i j := by rfl

/-- Exact ordered positive compact SVD $A = U \Sigma V^\top$ of rank $r$. -/
def IsRankCompactSVD {m d r : ℕ} (D : Matrix.CompactSVD m d r)
    (A : Matrix (Fin m) (Fin d) ℝ) : Prop :=
  D.IsCompactSVD A ∧ Antitone D.s ∧ ∀ i : Fin r, 0 < D.s i

@[simp] theorem isRankCompactSVD_iff {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} :
    IsRankCompactSVD D A ↔ D.IsCompactSVD A ∧ Antitone D.s ∧ ∀ i : Fin r, 0 < D.s i := by
  exact Iff.rfl

theorem IsRankCompactSVD.pinv_eq {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} (h : IsRankCompactSVD D A) :
    A.pinv = D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ := by
  obtain ⟨hD, _, hpos⟩ := h
  obtain ⟨hU, hV, _, hA⟩ := Matrix.CompactSVD.isCompactSVD_def D A |>.mp hD
  rw [hA, Matrix.CompactSVD.eval_def, pinv_orthonormal_sandwich hU hV, pinv_diagonal_of_pos hpos]

theorem IsRankCompactSVD.colProj_eq {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} (h : IsRankCompactSVD D A) :
    colProj A = D.U * D.Uᵀ := by
  have hpinv := h.pinv_eq
  obtain ⟨hD, _, hpos⟩ := h
  obtain ⟨_, hV, _, hA⟩ := Matrix.CompactSVD.isCompactSVD_def D A |>.mp hD
  have hVtV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  have hdiag : Matrix.diagonal D.s * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (hpos i).ne'
  rw [colProj_def, hpinv, hA, Matrix.CompactSVD.eval_def]
  calc (D.U * Matrix.diagonal D.s * D.Vᵀ) * (D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ)
      = D.U * (Matrix.diagonal D.s * (D.Vᵀ * D.V) * Matrix.diagonal (fun i ↦ (D.s i)⁻¹)) *
          D.Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = D.U * D.Uᵀ := by rw [hVtV, Matrix.mul_one, hdiag, Matrix.mul_one]

theorem IsRankCompactSVD.rowProj_eq {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} (h : IsRankCompactSVD D A) :
    rowProj A = D.V * D.Vᵀ := by
  have hpinv := h.pinv_eq
  obtain ⟨hD, _, hpos⟩ := h
  obtain ⟨hU, _, _, hA⟩ := Matrix.CompactSVD.isCompactSVD_def D A |>.mp hD
  have hUtU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hdiag : Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * Matrix.diagonal D.s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext i; exact inv_mul_cancel₀ (hpos i).ne'
  rw [rowProj_def, hpinv, hA, Matrix.CompactSVD.eval_def]
  calc (D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
      = D.V * (Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * (D.Uᵀ * D.U) * Matrix.diagonal D.s) *
          D.Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = D.V * D.Vᵀ := by rw [hUtU, Matrix.mul_one, hdiag, Matrix.mul_one]

theorem IsRankCompactSVD.rank_eq {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} (h : IsRankCompactSVD D A) : A.rank = r := by
  obtain ⟨hD, _, hpos⟩ := h
  obtain ⟨hU, hV, _, hA⟩ := Matrix.CompactSVD.isCompactSVD_def D A |>.mp hD
  rw [hA, Matrix.CompactSVD.eval_def, Matrix.mul_assoc, hU.rank_mul_left, ← Matrix.rank_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, hV.rank_mul_left, Matrix.rank_transpose]
  have hdet : IsUnit (Matrix.diagonal D.s).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'
  have hinj : Function.Injective (Matrix.diagonal D.s).mulVec := by
    intro x y hxy
    have hmul := congrArg ((Matrix.diagonal D.s)⁻¹.mulVec) hxy
    simpa [Matrix.mulVec_mulVec, (Matrix.diagonal D.s).nonsing_inv_mul hdet] using hmul
  simpa using (Matrix.diagonal D.s).rank_eq_card_iff_mulVec_injective.mpr hinj

theorem IsRankCompactSVD.s_eq_singularValue {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} (h : IsRankCompactSVD D A) (i : Fin r) :
    D.s i = A.singularValue i.1 := by
  obtain ⟨hD, hant, _⟩ := h
  obtain ⟨hU, hV, hnn, hA⟩ := Matrix.CompactSVD.isCompactSVD_def D A |>.mp hD
  let D₀ : Matrix.CompactSVD r r r := ⟨1, D.s, 1⟩
  have hD₀_compact : D₀.IsCompactSVD (Matrix.diagonal D.s) := by
    rw [Matrix.CompactSVD.isCompactSVD_iff]
    simp [D₀, Matrix.CompactSVD.eval_def, hnn]
  have hdiag_svd : (D₀.castRank (Nat.min_self r).symm).IsOrderedThinSVD (Matrix.diagonal D.s) := by
    rw [Matrix.CompactSVD.isOrderedThinSVD_iff]
    refine ⟨hD₀_compact.castRank _, fun a b hab ↦ ?_⟩
    rw [Matrix.CompactSVD.castRank_s]
    exact hant hab
  have h1 := hdiag_svd.singularValues_eq ⟨i.1, by simp [i.2]⟩
  rw [Matrix.CompactSVD.castRank_s] at h1
  have h1' : D.s i = (Matrix.diagonal D.s).singularValue i.1 := by
    rw [Matrix.singularValue_def]; simpa [D₀] using h1
  rw [hA, Matrix.CompactSVD.eval_def, Matrix.mul_assoc, hU.singularValue_mul_left,
    hV.singularValue_mul_transpose_right, h1']

theorem IsRankCompactSVD.isTopLeftSingularBasis_U {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} (h : IsRankCompactSVD D A) :
    Matrix.IsTopLeftSingularBasis A r D.U := by
  rw [Matrix.isTopLeftSingularBasis_iff_of_rank_eq h.rank_eq]
  have hcol := h.colProj_eq
  obtain ⟨hD, _, _⟩ := h
  obtain ⟨hU, _, _, _⟩ := Matrix.CompactSVD.isCompactSVD_def D A |>.mp hD
  refine ⟨hU, ?_⟩
  rw [← hcol, colProj_mul_self]

theorem IsRankCompactSVD.isTopLeftSingularBasis_V {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {A : Matrix (Fin m) (Fin d) ℝ} (h : IsRankCompactSVD D A) :
    Matrix.IsTopLeftSingularBasis Aᵀ r D.V := by
  have htr : IsRankCompactSVD D.transpose Aᵀ := ⟨h.1.transpose, h.2.1, h.2.2⟩
  exact htr.isTopLeftSingularBasis_U

/-- Truncated rank-$r$ compact SVD extracted from the top $r$ singular components of a full SVD. -/
def IsTruncatedCompactSVD {m d r : ℕ} (D : Matrix.CompactSVD m d r)
    (Z : Matrix (Fin m) (Fin d) ℝ) : Prop :=
  ∃ (F : Matrix.FullSVD m d) (hr : r ≤ min m d),
    F.IsFullSVD Z ∧
    D.U = F.U.submatrix id (Fin.castLE (hr.trans (min_le_left m d))) ∧
    D.s = (fun i ↦ F.s (Fin.castLE hr i)) ∧
    D.V = F.V.submatrix id (Fin.castLE (hr.trans (min_le_right m d)))

@[simp] theorem isTruncatedCompactSVD_iff {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} :
    IsTruncatedCompactSVD D Z ↔
      ∃ (F : Matrix.FullSVD m d) (hr : r ≤ min m d),
        F.IsFullSVD Z ∧
        D.U = F.U.submatrix id (Fin.castLE (hr.trans (min_le_left m d))) ∧
        D.s = (fun i ↦ F.s (Fin.castLE hr i)) ∧
        D.V = F.V.submatrix id (Fin.castLE (hr.trans (min_le_right m d))) := by exact Iff.rfl

/-- Every matrix $Z \in \mathbb{R}^{m \times d}$ admits a rank-$r$ truncated compact SVD
whenever $r \le \min(m, d)$. -/
theorem exists_isTruncatedCompactSVD {m d r : ℕ} (Z : Matrix (Fin m) (Fin d) ℝ)
    (hr : r ≤ min m d) : ∃ D : Matrix.CompactSVD m d r, IsTruncatedCompactSVD D Z := by
  obtain ⟨F, hF⟩ := Matrix.exists_fullSVD Z
  exact ⟨⟨F.U.submatrix id (Fin.castLE (hr.trans (min_le_left m d))),
    fun i ↦ F.s (Fin.castLE hr i),
    F.V.submatrix id (Fin.castLE (hr.trans (min_le_right m d)))⟩, F, hr, hF, rfl, rfl, rfl⟩

theorem IsTruncatedCompactSVD.isCompactSVD_eval {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) :
    D.IsCompactSVD D.eval := by
  obtain ⟨F, hr, hF, hU, hs, hV⟩ := h
  obtain ⟨hFU, hFV, hFs_nn, _, _⟩ := Matrix.FullSVD.isFullSVD_iff F Z |>.mp hF
  rw [Matrix.CompactSVD.isCompactSVD_iff]
  have hFU' : F.Uᵀ * F.U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_real_eq] using
      (Matrix.mem_unitaryGroup_iff'.mp hFU)
  have hFV' : F.Vᵀ * F.V = 1 := by
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_real_eq] using
      (Matrix.mem_unitaryGroup_iff'.mp hFV)
  refine ⟨?_, ?_, fun i ↦ hs ▸ hFs_nn _, rfl⟩
  · ext i j
    rw [hU, Matrix.mul_apply]
    have hij := congrFun (congrFun hFU' (Fin.castLE (hr.trans (min_le_left m d)) i))
      (Fin.castLE (hr.trans (min_le_left m d)) j)
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hij
  · ext i j
    rw [hV, Matrix.mul_apply]
    have hij := congrFun (congrFun hFV' (Fin.castLE (hr.trans (min_le_right m d)) i))
      (Fin.castLE (hr.trans (min_le_right m d)) j)
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hij

theorem IsTruncatedCompactSVD.antitone_s {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) : Antitone D.s := by
  obtain ⟨F, _, hF, _, hs, _⟩ := h
  obtain ⟨_, _, _, hant, _⟩ := Matrix.FullSVD.isFullSVD_iff F Z |>.mp hF
  intro i j hij; rw [hs]; exact hant hij

theorem IsTruncatedCompactSVD.s_eq_singularValue {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) (i : Fin r) :
    D.s i = Z.singularValue i.1 := by
  obtain ⟨F, hr, hF, _, hs, _⟩ := h
  have h1 := hF.singularValues_eq (Fin.castLE hr i)
  rw [hs]; dsimp
  rw [h1, Matrix.singularValue_def]; rfl

theorem IsTruncatedCompactSVD.mul_V_eq {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) :
    Z * D.V = D.U * Matrix.diagonal D.s := by
  obtain ⟨F, hr, hF, hU, hs, hV⟩ := h
  have hthin := hF.toOrderedThinSVD
  ext i j
  have hcol := congrFun (hthin.1.mulVec_col_V (Fin.castLE hr j)) i
  simp only [Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_s,
    Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.smul_apply, smul_eq_mul] at hcol
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simpa [hU, hs, hV, mul_comm] using hcol

theorem IsTruncatedCompactSVD.transpose_mul_U_eq {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) :
    Zᵀ * D.U = D.V * Matrix.diagonal D.s := by
  obtain ⟨F, hr, hF, hU, hs, hV⟩ := h
  have hthin := hF.toOrderedThinSVD
  ext i j
  have hcol := congrFun (hthin.1.transpose_mulVec_col_U (Fin.castLE hr j)) i
  simp only [Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_s,
    Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.smul_apply, smul_eq_mul] at hcol
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simpa [hU, hs, hV, mul_comm] using hcol

theorem IsTruncatedCompactSVD.transpose {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) :
    IsTruncatedCompactSVD D.transpose Zᵀ := by
  obtain ⟨F, hr, hF, hU, hs, hV⟩ := h
  refine ⟨F.transpose, hr.trans_eq (min_comm m d), hF.transpose, ?_, ?_, ?_⟩
  · ext i j; simp [Matrix.CompactSVD.transpose_U, Matrix.FullSVD.transpose_U, hV]
  · ext i; simp [Matrix.CompactSVD.transpose_s, Matrix.FullSVD.transpose_s, hs]
  · ext i j; simp [Matrix.CompactSVD.transpose_V, Matrix.FullSVD.transpose_V, hU]

private theorem mul_toEuclideanLin_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

/-- Left singular factor $U_r$ of a rank-$r$ truncated compact SVD of $Z$ is a top-$r$ left
singular basis of $Z$. -/
theorem IsTruncatedCompactSVD.isTopLeftSingularBasis_U {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) :
    Matrix.IsTopLeftSingularBasis Z r D.U := by
  obtain ⟨hU, hV, hnn, _⟩ := Matrix.CompactSVD.isCompactSVD_def D D.eval |>.mp h.isCompactSVD_eval
  have hant := h.antitone_s
  have hZtU := h.transpose_mul_U_eq
  have hZV := h.mul_V_eq
  rw [Matrix.isTopLeftSingularBasis_def]
  refine ⟨hU, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    have hgram : (Z * Zᵀ) * D.U = D.U * (Matrix.diagonal D.s * Matrix.diagonal D.s) := by
      calc (Z * Zᵀ) * D.U = Z * (Zᵀ * D.U) := Matrix.mul_assoc _ _ _
        _ = Z * (D.V * Matrix.diagonal D.s) := by rw [hZtU]
        _ = (Z * D.V) * Matrix.diagonal D.s := (Matrix.mul_assoc _ _ _).symm
        _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal D.s) := by
            rw [hZV, Matrix.mul_assoc]
    rw [← mul_toEuclideanLin_apply, hgram, mul_toEuclideanLin_apply]
    exact ⟨_, rfl⟩
  · rintro _ ⟨z, rfl⟩
    split_ifs with hr0
    · simp
    · rw [hU.norm_toEuclideanLin, ← mul_toEuclideanLin_apply, hZtU, mul_toEuclideanLin_apply,
        hV.norm_toEuclideanLin]
      have hr1 : r - 1 < r := by omega
      have hsr : Z.singularValue (r - 1) = D.s ⟨r - 1, hr1⟩ :=
        (h.s_eq_singularValue ⟨r - 1, hr1⟩).symm
      rw [hsr]
      have hnonneg : 0 ≤ D.s ⟨r - 1, hr1⟩ := hnn _
      have hsq : (D.s ⟨r - 1, hr1⟩ * ‖z‖) ^ 2 ≤ ‖(Matrix.diagonal D.s).toEuclideanLin z‖ ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle : D.s ⟨r - 1, hr1⟩ ≤ D.s j := hant (by simp [Fin.le_iff_val_le_val]; omega)
        have hcoord : ((Matrix.diagonal D.s).toEuclideanLin z).ofLp j = D.s j * z.ofLp j := by
          change (Matrix.diagonal D.s *ᵥ z.ofLp) j = _
          rw [Matrix.mulVec_diagonal]
        rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnonneg hle 2) (sq_nonneg _)
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
  · intro y hy
    obtain ⟨F, hr, hF, hU_eq, _, _⟩ := h
    let T := F.toThin
    have hthin := hF.toOrderedThinSVD
    obtain ⟨hTU, hTV, hTnn, hZ_eq⟩ := Matrix.CompactSVD.isCompactSVD_def T Z |>.mp hthin.1
    have hZt : Zᵀ = T.V * (Matrix.diagonal T.s * T.Uᵀ) := by
      nth_rw 1 [hZ_eq]
      rw [Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose]
    have hUadj : D.U.toEuclideanLin.adjoint = D.Uᵀ.toEuclideanLin := by
      rw [← conjTranspose_real_eq D.U, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hDUt_zero : ∀ i : Fin r, (D.Uᵀ.toEuclideanLin y).ofLp i = 0 := fun i ↦ by
      have hmem : D.U.toEuclideanLin (EuclideanSpace.single i 1) ∈
          LinearMap.range D.U.toEuclideanLin := ⟨_, rfl⟩
      have h0 : ⟪D.U.toEuclideanLin (EuclideanSpace.single i 1), y⟫_ℝ = 0 := hy _ hmem
      rw [← LinearMap.adjoint_inner_right, hUadj] at h0
      simpa [EuclideanSpace.inner_single_left] using h0
    rw [hZt, mul_toEuclideanLin_apply, hTV.norm_toEuclideanLin, mul_toEuclideanLin_apply]
    have hsq : ‖(Matrix.diagonal T.s).toEuclideanLin (T.Uᵀ.toEuclideanLin y)‖ ^ 2 ≤
        (Z.singularValue r * ‖T.Uᵀ.toEuclideanLin y‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcoord : ((Matrix.diagonal T.s).toEuclideanLin (T.Uᵀ.toEuclideanLin y)).ofLp j =
          T.s j * (T.Uᵀ.toEuclideanLin y).ofLp j :=
        Matrix.mulVec_diagonal T.s (T.Uᵀ.toEuclideanLin y).ofLp j
      rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
      by_cases hj : j.1 < r
      · have hval : (T.Uᵀ.toEuclideanLin y).ofLp j =
            (D.Uᵀ.toEuclideanLin y).ofLp ⟨j.1, hj⟩ := by
          change (T.Uᵀ *ᵥ y.ofLp) j = (D.Uᵀ *ᵥ y.ofLp) ⟨j.1, hj⟩
          simp only [T, Matrix.FullSVD.toThin_U, hU_eq, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
          rfl
        rw [hval, hDUt_zero ⟨j.1, hj⟩]; simp
      · have hrj : r ≤ j.1 := Nat.le_of_not_lt hj
        have hTs : T.s j = Z.singularValue j.1 := by
          rw [Matrix.singularValue_def]; exact hthin.singularValues_eq j
        have hle : T.s j ≤ Z.singularValue r := hTs ▸ Z.singularValue_antitone hrj
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hTnn j) hle 2) (sq_nonneg _)
    have hstep1 : ‖(Matrix.diagonal T.s).toEuclideanLin (T.Uᵀ.toEuclideanLin y)‖ ≤
        Z.singularValue r * ‖T.Uᵀ.toEuclideanLin y‖ :=
      nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Z.singularValue_nonneg r) (norm_nonneg _))
        (by simpa only [sq] using hsq)
    have hstep2 : ‖T.Uᵀ.toEuclideanLin y‖ ≤ ‖y‖ := by
      calc ‖T.Uᵀ.toEuclideanLin y‖ ≤ Matrix.spectralNorm T.Uᵀ * ‖y‖ :=
            Matrix.norm_toEuclideanLin_le_spectralNorm T.Uᵀ y
        _ = Matrix.spectralNorm T.U * ‖y‖ := by rw [Matrix.spectralNorm_transpose]
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hTU.spectralNorm_le_one (norm_nonneg y)
        _ = ‖y‖ := one_mul _
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Z.singularValue_nonneg r))

/-- Right singular factor $V_r$ of a rank-$r$ truncated compact SVD of $Z$ is a top-$r$ left
singular basis of $Z^\top$. -/
theorem IsTruncatedCompactSVD.isTopLeftSingularBasis_V {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) :
    Matrix.IsTopLeftSingularBasis Zᵀ r D.V :=
  h.transpose.isTopLeftSingularBasis_U

/-- Left singular projection identity $U_r U_r^\top Z = \widehat{Z}_r$. -/
theorem IsTruncatedCompactSVD.mul_transpose_mul_eq_eval {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) :
    D.U * D.Uᵀ * Z = D.eval := by
  have hZtU := h.transpose_mul_U_eq
  calc D.U * D.Uᵀ * Z = D.U * (Zᵀ * D.U)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = D.U * (D.V * Matrix.diagonal D.s)ᵀ := by rw [hZtU]
    _ = D.eval := by
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mul_assoc,
          Matrix.CompactSVD.eval_def]

/-- Right singular projection identity $Z V_r V_r^\top = \widehat{Z}_r$. -/
theorem IsTruncatedCompactSVD.mul_mul_transpose_eq_eval {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) :
    Z * (D.V * D.Vᵀ) = D.eval := by
  rw [← Matrix.mul_assoc, h.mul_V_eq, ← Matrix.CompactSVD.eval_def]

/-- Eckart-Young spectral-norm truncation error bound: $\|Z - \widehat{Z}_r\|_2 \le \sigma_{r+1}(Z)$
(0-indexed `Z.singularValue r`). -/
theorem IsTruncatedCompactSVD.spectralNorm_sub_eval_le {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) :
    Matrix.spectralNorm (Z - D.eval) ≤ Z.singularValue r := by
  have htop := h.isTopLeftSingularBasis_U
  have hU := htop.1
  have hUtU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hUadj : D.U.toEuclideanLin.adjoint = D.Uᵀ.toEuclideanLin := by
    rw [← conjTranspose_real_eq D.U, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← Matrix.spectralNorm_transpose,
    (Matrix.spectralNorm_le_iff (Z.singularValue_nonneg r))]
  intro x
  have hres : (Z - D.eval)ᵀ = Zᵀ * (1 - D.U * D.Uᵀ) := by
    rw [← h.mul_transpose_mul_eq_eval]
    have heq : Z - D.U * D.Uᵀ * Z = (1 - D.U * D.Uᵀ) * Z := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    rw [heq, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hres, mul_toEuclideanLin_apply]
  have hy : (1 - D.U * D.Uᵀ).toEuclideanLin x ∈ (LinearMap.range D.U.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    have hzero : D.Uᵀ * (1 - D.U * D.Uᵀ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hUtU, Matrix.one_mul, sub_self]
    rw [← LinearMap.adjoint_inner_right, hUadj, ← mul_toEuclideanLin_apply, hzero, map_zero,
      LinearMap.zero_apply, inner_zero_right]
  have hynorm : ‖(1 - D.U * D.Uᵀ).toEuclideanLin x‖ ≤ ‖x‖ := by
    calc ‖(1 - D.U * D.Uᵀ).toEuclideanLin x‖ ≤ Matrix.spectralNorm (1 - D.U * D.Uᵀ) * ‖x‖ :=
          Matrix.norm_toEuclideanLin_le_spectralNorm _ x
      _ ≤ 1 * ‖x‖ :=
          mul_le_mul_of_nonneg_right hU.spectralNorm_one_sub_mul_transpose_self_le_one
            (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  exact (htop.2.2.2 _ hy).trans
    (mul_le_mul_of_nonneg_left hynorm (Z.singularValue_nonneg r))

/-- If $\mathrm{rank}(Z) \le r$, any rank-$r$ truncated compact SVD of $Z$ is exact
($\widehat{Z}_r = Z$). -/
theorem IsTruncatedCompactSVD.eval_eq_of_rank_le {m d r : ℕ} {D : Matrix.CompactSVD m d r}
    {Z : Matrix (Fin m) (Fin d) ℝ} (h : IsTruncatedCompactSVD D Z) (hr : Z.rank ≤ r) :
    D.eval = Z := by
  have hsr : Z.singularValue r = 0 := (Matrix.singularValue_eq_zero_iff Z r).mpr hr
  have hnorm0 : Matrix.spectralNorm (Z - D.eval) ≤ 0 := hsr ▸ h.spectralNorm_sub_eval_le
  ext i j
  have hvec := (Matrix.spectralNorm_le_iff le_rfl).mp hnorm0 (EuclideanSpace.single j 1)
  rw [zero_mul, norm_le_zero_iff] at hvec
  have hij : ((Z - D.eval) *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = 0 :=
    congrFun (congrArg WithLp.ofLp hvec) i
  have hcol : ((Z - D.eval) *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i =
      Z i j - D.eval i j := by simp [Matrix.mulVec, dotProduct]
  linarith

/-- Every matrix $A \in \mathbb{R}^{m \times d}$ admits an exact ordered positive compact SVD of
rank $r = \mathrm{rank}(A)$. -/
theorem exists_isRankCompactSVD {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    ∃ D : Matrix.CompactSVD m d A.rank, IsRankCompactSVD D A := by
  have hr : A.rank ≤ min m d :=
    Nat.le_min.mpr ⟨by simpa using A.rank_le_height, by simpa using A.rank_le_width⟩
  obtain ⟨D, hD⟩ := exists_isTruncatedCompactSVD A hr
  refine ⟨D, isRankCompactSVD_iff.mpr ⟨?_, hD.antitone_s, fun i ↦ ?_⟩⟩
  · obtain ⟨hU, hV, hnn, _⟩ := (Matrix.CompactSVD.isCompactSVD_def D D.eval).mp hD.isCompactSVD_eval
    exact (Matrix.CompactSVD.isCompactSVD_def D A).mpr
      ⟨hU, hV, hnn, (hD.eval_eq_of_rank_le le_rfl).symm⟩
  · rw [hD.s_eq_singularValue i]; exact (Matrix.singularValue_pos_iff A i.1).mpr i.2

/-- Left multiplicative singular-value lower bound: for $A \in \mathbb{R}^{m \times r}$ with
$1 \le r$, $\sigma_r(A) \sigma_{i+1}(B) \le \sigma_{i+1}(A B)$. -/
theorem singularValue_mul_ge_left {m r d : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin d) ℝ) (hr : 1 ≤ r) (i : ℕ) :
    A.singularValue (r - 1) * B.singularValue i ≤ (A * B).singularValue i := by
  by_cases h0 : A.singularValue (r - 1) = 0
  · rw [h0, zero_mul]; exact (A * B).singularValue_nonneg i
  · have hpos : 0 < A.singularValue (r - 1) :=
      lt_of_le_of_ne (A.singularValue_nonneg _) (Ne.symm h0)
    have hpoint (x : EuclideanSpace ℝ (Fin d)) :
        ‖B.toEuclideanLin x‖ ≤ (A.singularValue (r - 1))⁻¹ * ‖(A * B).toEuclideanLin x‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm, mul_toEuclideanLin_apply]
      exact Matrix.singularValue_min_mul_norm_le_norm_apply hr A (B.toEuclideanLin x)
    have hlin := LinearMap.singularValues_le_mul_of_norm_apply_le hpoint i
    rw [← Matrix.singularValue_def, ← Matrix.singularValue_def] at hlin
    exact (mul_le_mul_of_nonneg_left hlin hpos.le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul])

/-- Right multiplicative singular-value lower bound via transposition: for
$B \in \mathbb{R}^{m \times r}$ and $C \in \mathbb{R}^{r \times d}$ with $1 \le r$,
$\sigma_{i+1}(B) \sigma_r(C) \le \sigma_{i+1}(B C)$. -/
theorem singularValue_mul_ge_right {m r d : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (C : Matrix (Fin r) (Fin d) ℝ) (hr : 1 ≤ r) (i : ℕ) :
    B.singularValue i * C.singularValue (r - 1) ≤ (B * C).singularValue i := by
  have htr := singularValue_mul_ge_left Cᵀ Bᵀ hr i
  rwa [← Matrix.transpose_mul, Matrix.singularValue_transpose, Matrix.singularValue_transpose,
    Matrix.singularValue_transpose, mul_comm] at htr

end Papers.arxiv_2512_22697
