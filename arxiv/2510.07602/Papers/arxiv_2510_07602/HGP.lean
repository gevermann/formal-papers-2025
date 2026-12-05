module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkata Gandikota, Elena Grigorescu, Vatsal
   Jha, S. Venkitesh, "Noisy-Syndrome Decoding of Hypergraph Product Codes", arXiv:2510.07602,
   https://arxiv.org/abs/2510.07602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.InformationTheory.Coding.CSSCode

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Hypergraph Product Codes over Characteristic-2 Fields and Tillich–Zémor Parameters

This module formalizes the Section 2 preliminaries of *Noisy-Syndrome Decoding of Hypergraph
Product Codes* (`arXiv:2510.07602`): hypergraph product (HGP) CSS codes `HGP(H₁, H₂)` over an
arbitrary field `F` of characteristic `2`, the matrix representation of their syndromes and
stabilizers, and the Tillich–Zémor parameter formulas for length, logical dimension, and minimum
distance.

## Main definitions

* `Papers.arxiv_2510_07602.hgpHX`, `Papers.arxiv_2510_07602.hgpHZ`: the HGP quantum
  parity-check matrices `[H₁ ⊗ I, I ⊗ H₂ᵀ]` and `[I ⊗ H₂, H₁ᵀ ⊗ I]`.
* `Papers.arxiv_2510_07602.hgpCSS`: the bundled `InformationTheory.CSSCode` for `HGP(H₁, H₂)`.
* `Papers.arxiv_2510_07602.toMat`, `Papers.arxiv_2510_07602.ofMat`: linear reshaping between
  product-indexed vectors and matrices.
* `Papers.arxiv_2510_07602.IsSyndromeDecoder`,
  `Papers.arxiv_2510_07602.IsExactNoisySyndromeDecoder`,
  `Papers.arxiv_2510_07602.IsApproxNoisySyndromeDecoder`: classical syndrome and noisy-syndrome
  decoder specifications.

## Main results

* `Papers.arxiv_2510_07602.hgpHX_mul_hgpHZ_transpose`: `hgpHX H₁ H₂ * (hgpHZ H₁ H₂)ᵀ = 0` in
  characteristic `2`.
* `Papers.arxiv_2510_07602.hgpCSS_length`: physical block length `n₁ * n₂ + m₁ * m₂`.
* `Papers.arxiv_2510_07602.hgpCSS_logicalDim`: Tillich–Zémor dimension formula
  `k₁ * k₂ + k₁ᵀ * k₂ᵀ`.
* `Papers.arxiv_2510_07602.exists_codeword_le_of_mem_nontrivialZLogicalSet_hgpCSS` and
  `Papers.arxiv_2510_07602.hgpCSS_minDistance_self_symm`: Tillich–Zémor distance lower bound
  for general `HGP(H₁, H₂)` and exact distance equality for symmetric `HGP(H', H')`.
-/

public section

noncomputable section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2510_07602

/-! ### 1. Matrix-vector reshaping and Hamming weight bounds -/

section MatrixReshape

variable {α β γ F R : Type*}

/-- Reshape a product-indexed vector `v : α × β → F` as an `α × β` matrix. -/
def toMat (v : α × β → F) : Matrix α β F :=
  Matrix.of fun i j ↦ v (i, j)

/-- Flatten an `α × β` matrix `M` to a product-indexed vector `α × β → F`. -/
def ofMat (M : Matrix α β F) : α × β → F :=
  fun p ↦ M p.1 p.2

@[simp]
theorem toMat_apply (v : α × β → F) (i : α) (j : β) : toMat v i j = v (i, j) := by rfl

@[simp]
theorem ofMat_apply (M : Matrix α β F) (p : α × β) : ofMat M p = M p.1 p.2 := by rfl

@[simp]
theorem toMat_ofMat (M : Matrix α β F) : toMat (ofMat M) = M := by rfl

@[simp]
theorem ofMat_toMat (v : α × β → F) : ofMat (toMat v) = v := by rfl

@[simp]
theorem toMat_zero [Zero F] : toMat (0 : α × β → F) = 0 := by rfl

@[simp]
theorem ofMat_zero [Zero F] : ofMat (0 : Matrix α β F) = 0 := by rfl

@[simp]
theorem toMat_add [Add F] (u v : α × β → F) : toMat (u + v) = toMat u + toMat v := by rfl

@[simp]
theorem ofMat_add [Add F] (A B : Matrix α β F) : ofMat (A + B) = ofMat A + ofMat B := by rfl

@[simp]
theorem toMat_smul [SMul R F] (c : R) (v : α × β → F) : toMat (c • v) = c • toMat v := by rfl

@[simp]
theorem ofMat_smul [SMul R F] (c : R) (A : Matrix α β F) : ofMat (c • A) = c • ofMat A := by rfl

/-- Linear equivalence between product-indexed vectors and matrices. -/
def toMatLinearEquiv (F α β : Type*) [Semiring F] : (α × β → F) ≃ₗ[F] Matrix α β F where
  toFun := toMat
  invFun := ofMat
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toMatLinearEquiv_apply [Semiring F] (v : α × β → F) :
    toMatLinearEquiv F α β v = toMat v := by rfl

@[simp]
theorem toMatLinearEquiv_symm_apply [Semiring F] (M : Matrix α β F) :
    (toMatLinearEquiv F α β).symm M = ofMat M := by rfl

/-- The Hamming norm of a flattened matrix equals the sum of the Hamming norms of its rows. -/
theorem hammingNorm_ofMat_eq_sum_rows [Fintype α] [Fintype β] [Zero F] [DecidableEq F]
    (M : Matrix α β F) :
    hammingNorm (ofMat M) = ∑ i : α, hammingNorm (M.row i) := by
  simp only [hammingNorm, ofMat_apply, Matrix.row_apply]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter (fun j ↦ M i j ≠ 0) Finset.univ).symm

/-- The Hamming norm of a flattened matrix equals the sum of the Hamming norms of its columns. -/
theorem hammingNorm_ofMat_eq_sum_cols [Fintype α] [Fintype β] [Zero F] [DecidableEq F]
    (M : Matrix α β F) :
    hammingNorm (ofMat M) = ∑ j : β, hammingNorm (M.col j) := by
  simp only [hammingNorm, ofMat_apply, Matrix.col_apply]
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.card_filter (fun i ↦ M i j ≠ 0) Finset.univ).symm

/-- Every row of `M` has Hamming norm at most the Hamming norm of `ofMat M`. -/
theorem hammingNorm_row_le_ofMat [Fintype α] [Fintype β] [Zero F] [DecidableEq F]
    (M : Matrix α β F) (i : α) :
    hammingNorm (M.row i) ≤ hammingNorm (ofMat M) := by
  rw [hammingNorm_ofMat_eq_sum_rows]
  exact Finset.single_le_sum (f := fun i' ↦ hammingNorm (M.row i'))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Every column of `M` has Hamming norm at most the Hamming norm of `ofMat M`. -/
theorem hammingNorm_col_le_ofMat [Fintype α] [Fintype β] [Zero F] [DecidableEq F]
    (M : Matrix α β F) (j : β) :
    hammingNorm (M.col j) ≤ hammingNorm (ofMat M) := by
  rw [hammingNorm_ofMat_eq_sum_cols]
  exact Finset.single_le_sum (f := fun j' ↦ hammingNorm (M.col j'))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- The number of nonzero rows of `M` is at most the Hamming norm of `ofMat M`. -/
theorem card_nonzero_rows_le_hammingNorm [Fintype α] [Fintype β] [Zero F] [DecidableEq F]
    (M : Matrix α β F) :
    (Finset.univ.filter fun i : α ↦ M.row i ≠ 0).card ≤ hammingNorm (ofMat M) := by
  rw [hammingNorm_ofMat_eq_sum_rows, Finset.card_filter]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h
  · exact Nat.one_le_iff_ne_zero.mpr (hammingNorm_ne_zero_iff.mpr h)
  · exact Nat.zero_le _

/-- The number of nonzero columns of `M` is at most the Hamming norm of `ofMat M`. -/
theorem card_nonzero_cols_le_hammingNorm [Fintype α] [Fintype β] [Zero F] [DecidableEq F]
    (M : Matrix α β F) :
    (Finset.univ.filter fun j : β ↦ M.col j ≠ 0).card ≤ hammingNorm (ofMat M) := by
  rw [hammingNorm_ofMat_eq_sum_cols, Finset.card_filter]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h
  · exact Nat.one_le_iff_ne_zero.mpr (hammingNorm_ne_zero_iff.mpr h)
  · exact Nat.zero_le _

/-- Every row of `A * M` has Hamming norm at most `hammingNorm (ofMat M)`. -/
theorem hammingNorm_row_mul_le [Fintype α] [Fintype β] [Semiring F] [DecidableEq F]
    (A : Matrix γ α F) (M : Matrix α β F) (i : γ) :
    hammingNorm ((A * M).row i) ≤ hammingNorm (ofMat M) := by
  classical
  have hsub : (Finset.univ.filter fun j : β ↦ (A * M).row i j ≠ 0) ⊆
      Finset.univ.filter fun j : β ↦ M.col j ≠ 0 := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, fun hcol ↦ hj.2 ?_⟩
    simp only [Matrix.row_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : M k j = 0 := congrFun hcol k
    simp [hk]
  exact (Finset.card_le_card hsub).trans (card_nonzero_cols_le_hammingNorm M)

/-- Every column of `M * B` has Hamming norm at most `hammingNorm (ofMat M)`. -/
theorem hammingNorm_col_mul_le [Fintype α] [Fintype β] [Semiring F] [DecidableEq F]
    (M : Matrix α β F) (B : Matrix β γ F) (j : γ) :
    hammingNorm ((M * B).col j) ≤ hammingNorm (ofMat M) := by
  classical
  have hsub : (Finset.univ.filter fun i : α ↦ (M * B).col j i ≠ 0) ⊆
      Finset.univ.filter fun i : α ↦ M.row i ≠ 0 := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, fun hrow ↦ hi.2 ?_⟩
    simp only [Matrix.col_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : M i k = 0 := congrFun hrow k
    simp [hk]
  exact (Finset.card_le_card hsub).trans (card_nonzero_rows_le_hammingNorm M)

/-- Hamming norm of `Sum.elim x y` splits additively. -/
theorem hammingNorm_sumElim [Fintype α] [Fintype β] [Zero F] [DecidableEq F]
    (x : α → F) (y : β → F) :
    hammingNorm (Sum.elim x y) = hammingNorm x + hammingNorm y := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

end MatrixReshape

/-! ### 2. Rank-nullity helper for `Matrix.checkedBy` -/

section RankNullity

/-- `M.checkedBy` coincides with `LinearMap.ker M.mulVecLin`. -/
theorem checkedBy_eq_ker_mulVecLin {F m n : Type*} [Field F] [Fintype n] (M : Matrix m n F) :
    M.checkedBy = LinearMap.ker M.mulVecLin := by
  ext x
  rw [Matrix.mem_checkedBy_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Rank-nullity identity `M.rank + finrank F M.checkedBy = Fintype.card n`. -/
theorem rank_add_finrank_checkedBy {F m n : Type*} [Field F] [Fintype n] (M : Matrix m n F) :
    M.rank + Module.finrank F M.checkedBy = Fintype.card n := by
  rw [checkedBy_eq_ker_mulVecLin]
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using h

/-- Transpose rank-nullity identity `M.rank + finrank F Mᵀ.checkedBy = Fintype.card m`. -/
theorem rank_add_finrank_checkedBy_transpose {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    (M : Matrix m n F) :
    M.rank + Module.finrank F Mᵀ.checkedBy = Fintype.card m := by
  rw [← Matrix.rank_transpose]
  exact rank_add_finrank_checkedBy Mᵀ

end RankNullity

/-! ### 3. Hypergraph product CSS codes -/

section HGPDefs

/-- The `X`-type parity-check matrix `H₁' = [H₁ ⊗ I_{n₂}, I_{m₁} ⊗ H₂ᵀ]` of `HGP(H₁, H₂)`. -/
def hgpHX {F m₁ n₁ m₂ n₂ : Type*} [Semiring F] [DecidableEq m₁] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F) :
    Matrix (m₁ × n₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) F :=
  Matrix.fromCols (H₁ ⊗ₖ (1 : Matrix n₂ n₂ F)) ((1 : Matrix m₁ m₁ F) ⊗ₖ H₂ᵀ)

/-- The `Z`-type parity-check matrix `H₂' = [I_{n₁} ⊗ H₂, H₁ᵀ ⊗ I_{m₂}]` of `HGP(H₁, H₂)`. -/
def hgpHZ {F m₁ n₁ m₂ n₂ : Type*} [Semiring F] [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F) :
    Matrix (n₁ × m₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) F :=
  Matrix.fromCols ((1 : Matrix n₁ n₁ F) ⊗ₖ H₂) (H₁ᵀ ⊗ₖ (1 : Matrix m₂ m₂ F))

@[simp]
theorem hgpHX_apply_inl {F m₁ n₁ m₂ n₂ : Type*} [Semiring F] [DecidableEq m₁] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F)
    (i₁ : m₁) (j₂ : n₂) (k₁ : n₁) (k₂ : n₂) :
    hgpHX H₁ H₂ (i₁, j₂) (.inl (k₁, k₂)) = if j₂ = k₂ then H₁ i₁ k₁ else 0 := by
  simp [hgpHX, Matrix.one_apply]

@[simp]
theorem hgpHX_apply_inr {F m₁ n₁ m₂ n₂ : Type*} [Semiring F] [DecidableEq m₁] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F)
    (i₁ : m₁) (j₂ : n₂) (l₁ : m₁) (l₂ : m₂) :
    hgpHX H₁ H₂ (i₁, j₂) (.inr (l₁, l₂)) = if i₁ = l₁ then H₂ l₂ j₂ else 0 := by
  simp [hgpHX, Matrix.one_apply]

@[simp]
theorem hgpHZ_apply_inl {F m₁ n₁ m₂ n₂ : Type*} [Semiring F] [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F)
    (i₁ : n₁) (j₂ : m₂) (k₁ : n₁) (k₂ : n₂) :
    hgpHZ H₁ H₂ (i₁, j₂) (.inl (k₁, k₂)) = if i₁ = k₁ then H₂ j₂ k₂ else 0 := by
  simp [hgpHZ, Matrix.one_apply]

@[simp]
theorem hgpHZ_apply_inr {F m₁ n₁ m₂ n₂ : Type*} [Semiring F] [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F)
    (i₁ : n₁) (j₂ : m₂) (l₁ : m₁) (l₂ : m₂) :
    hgpHZ H₁ H₂ (i₁, j₂) (.inr (l₁, l₂)) = if j₂ = l₂ then H₁ l₁ i₁ else 0 := by
  simp [hgpHZ, Matrix.one_apply]

/-- Orthogonality condition `H₁' (H₂')ᵀ = 0` for `HGP(H₁, H₂)` in characteristic `2`. -/
theorem hgpHX_mul_hgpHZ_transpose {F m₁ n₁ m₂ n₂ : Type*} [CommRing F] [CharP F 2]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F) :
    hgpHX H₁ H₂ * (hgpHZ H₁ H₂)ᵀ = 0 := by
  ext ⟨i₁, j₂⟩ ⟨a₁, b₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type]
  have h1 : ∑ x : n₁ × n₂, hgpHX H₁ H₂ (i₁, j₂) (.inl x) * hgpHZ H₁ H₂ (a₁, b₂) (.inl x) =
      H₁ i₁ a₁ * H₂ b₂ j₂ := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single j₂]
      · simp
      · intro k₂ _ hk₂; simp [Ne.symm hk₂]
      · intro h; exact absurd (Finset.mem_univ j₂) h
    · intro k₁ _ hk₁
      exact Finset.sum_eq_zero fun k₂ _ ↦ by simp [Ne.symm hk₁]
    · intro h; exact absurd (Finset.mem_univ a₁) h
  have h2 : ∑ x : m₁ × m₂, hgpHX H₁ H₂ (i₁, j₂) (.inr x) * hgpHZ H₁ H₂ (a₁, b₂) (.inr x) =
      H₁ i₁ a₁ * H₂ b₂ j₂ := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single b₂]
      · simp [mul_comm]
      · intro l₂ _ hl₂; simp [Ne.symm hl₂]
      · intro h; exact absurd (Finset.mem_univ b₂) h
    · intro l₁ _ hl₁
      exact Finset.sum_eq_zero fun l₂ _ ↦ by simp [Ne.symm hl₁]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  rw [h1, h2, CharTwo.add_self_eq_zero]

/-- The hypergraph product CSS code `HGP(H₁, H₂)` over a characteristic-`2` field `F`. -/
def hgpCSS {F m₁ n₁ m₂ n₂ : Type*} [Field F] [CharP F 2]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F) :
    InformationTheory.CSSCode F (m₁ × n₂) (n₁ × m₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) where
  hX := hgpHX H₁ H₂
  hZ := hgpHZ H₁ H₂
  comm := hgpHX_mul_hgpHZ_transpose H₁ H₂

/-- Physical length of `HGP(H₁, H₂)` is `|n₁| * |n₂| + |m₁| * |m₂|`. -/
theorem hgpCSS_length {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] :
    Fintype.card ((n₁ × n₂) ⊕ (m₁ × m₂)) =
      Fintype.card n₁ * Fintype.card n₂ + Fintype.card m₁ * Fintype.card m₂ := by
  simp [Fintype.card_sum, Fintype.card_prod]

/-- Matrix form of `hgpHX H₁ H₂ *ᵥ Sum.elim (ofMat X) (ofMat Y)`: equals `H₁ * X + Y * H₂`. -/
theorem toMat_hgpHX_mulVec {F m₁ n₁ m₂ n₂ : Type*} [CommSemiring F]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F)
    (X : Matrix n₁ n₂ F) (Y : Matrix m₁ m₂ F) :
    toMat (hgpHX H₁ H₂ *ᵥ Sum.elim (ofMat X) (ofMat Y)) = H₁ * X + Y * H₂ := by
  ext i₁ j₂
  simp only [toMat_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, ofMat_apply, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_eq_single j₂]
    · simp
    · intro k₂ _ hk₂; simp [Ne.symm hk₂]
    · intro h; exact absurd (Finset.mem_univ j₂) h
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [Finset.sum_eq_single i₁]
    · simp [mul_comm]
    · intro l₁ _ hl₁; simp [Ne.symm hl₁]
    · intro h; exact absurd (Finset.mem_univ i₁) h

/-- Matrix form of `hgpHZ H₁ H₂ *ᵥ Sum.elim (ofMat X) (ofMat Y)`: equals `X * H₂ᵀ + H₁ᵀ * Y`. -/
theorem toMat_hgpHZ_mulVec {F m₁ n₁ m₂ n₂ : Type*} [CommSemiring F]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F)
    (X : Matrix n₁ n₂ F) (Y : Matrix m₁ m₂ F) :
    toMat (hgpHZ H₁ H₂ *ᵥ Sum.elim (ofMat X) (ofMat Y)) = X * H₂ᵀ + H₁ᵀ * Y := by
  ext i₁ j₂
  simp only [toMat_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, ofMat_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finset.sum_eq_single i₁]
    · simp [mul_comm]
    · intro k₁ _ hk₁; simp [Ne.symm hk₁]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.sum_eq_single j₂]
    · simp
    · intro l₂ _ hl₂; simp [Ne.symm hl₂]
    · intro h; exact absurd (Finset.mem_univ j₂) h

/-- Matrix form of `ofMat U ᵥ* hgpHX H₁ H₂`: equals `Sum.elim (ofMat (H₁ᵀ * U)) (ofMat (U * H₂ᵀ))`.
-/
theorem vecMul_hgpHX {F m₁ n₁ m₂ n₂ : Type*} [CommSemiring F]
    [Fintype m₁] [Fintype n₂] [DecidableEq m₁] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F) (U : Matrix m₁ n₂ F) :
    ofMat U ᵥ* hgpHX H₁ H₂ = Sum.elim (ofMat (H₁ᵀ * U)) (ofMat (U * H₂ᵀ)) := by
  ext (⟨k₁, k₂⟩ | ⟨l₁, l₂⟩)
  · simp only [Matrix.vecMul, dotProduct, Sum.elim_inl, ofMat_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single k₂]
    · simp [mul_comm]
    · intro j₂ _ hj₂; simp [hj₂]
    · intro h; exact absurd (Finset.mem_univ k₂) h
  · simp only [Matrix.vecMul, dotProduct, Sum.elim_inr, ofMat_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Finset.sum_eq_single l₁]
    · simp
    · intro i₁ _ hi₁; simp [hi₁]
    · intro h; exact absurd (Finset.mem_univ l₁) h

/-- Matrix form of `ofMat U ᵥ* hgpHZ H₁ H₂`: equals `Sum.elim (ofMat (U * H₂)) (ofMat (H₁ * U))`.
-/
theorem vecMul_hgpHZ {F m₁ n₁ m₂ n₂ : Type*} [CommSemiring F]
    [Fintype n₁] [Fintype m₂] [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F) (U : Matrix n₁ m₂ F) :
    ofMat U ᵥ* hgpHZ H₁ H₂ = Sum.elim (ofMat (U * H₂)) (ofMat (H₁ * U)) := by
  ext (⟨k₁, k₂⟩ | ⟨l₁, l₂⟩)
  · simp only [Matrix.vecMul, dotProduct, Sum.elim_inl, ofMat_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Finset.sum_eq_single k₁]
    · simp
    · intro i₁ _ hi₁; simp [hi₁]
    · intro h; exact absurd (Finset.mem_univ k₁) h
  · simp only [Matrix.vecMul, dotProduct, Sum.elim_inr, ofMat_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single l₂]
    · simp [mul_comm]
    · intro j₂ _ hj₂; simp [hj₂]
    · intro h; exact absurd (Finset.mem_univ l₂) h

/-- Characterization of `xCode` of `hgpCSS H₁ H₂` in matrix form. -/
theorem mem_hgpCSS_xCode_iff {F m₁ n₁ m₂ n₂ : Type*} [Field F] [CharP F 2]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F)
    (X : Matrix n₁ n₂ F) (Y : Matrix m₁ m₂ F) :
    Sum.elim (ofMat X) (ofMat Y) ∈ (hgpCSS H₁ H₂).xCode ↔ H₁ * X + Y * H₂ = 0 := by
  rw [(hgpCSS H₁ H₂).mem_xCode_iff]
  change hgpHX H₁ H₂ *ᵥ Sum.elim (ofMat X) (ofMat Y) = 0 ↔ H₁ * X + Y * H₂ = 0
  rw [← toMat_hgpHX_mulVec]
  constructor
  · intro h; simp [h]
  · intro h; exact (toMatLinearEquiv F m₁ n₂).injective (by simpa using h)

/-- Characterization of `zCode` of `hgpCSS H₁ H₂` in matrix form. -/
theorem mem_hgpCSS_zCode_iff {F m₁ n₁ m₂ n₂ : Type*} [Field F] [CharP F 2]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F)
    (X : Matrix n₁ n₂ F) (Y : Matrix m₁ m₂ F) :
    Sum.elim (ofMat X) (ofMat Y) ∈ (hgpCSS H₁ H₂).zCode ↔ X * H₂ᵀ + H₁ᵀ * Y = 0 := by
  rw [(hgpCSS H₁ H₂).mem_zCode_iff]
  change hgpHZ H₁ H₂ *ᵥ Sum.elim (ofMat X) (ofMat Y) = 0 ↔ X * H₂ᵀ + H₁ᵀ * Y = 0
  rw [← toMat_hgpHZ_mulVec]
  constructor
  · intro h; simp [h]
  · intro h; exact (toMatLinearEquiv F n₁ m₂).injective (by simpa using h)

/-- Characterization of `zStabilizer` of `hgpCSS H₁ H₂` in matrix form. -/
theorem mem_hgpCSS_zStabilizer_iff {F m₁ n₁ m₂ n₂ : Type*} [Field F] [CharP F 2]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F)
    (X : Matrix n₁ n₂ F) (Y : Matrix m₁ m₂ F) :
    Sum.elim (ofMat X) (ofMat Y) ∈ (hgpCSS H₁ H₂).zStabilizer ↔
      ∃ U : Matrix n₁ m₂ F, U * H₂ = X ∧ H₁ * U = Y := by
  rw [(hgpCSS H₁ H₂).mem_zStabilizer_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨toMat a, ?_, ?_⟩
    · have h1 := vecMul_hgpHZ H₁ H₂ (toMat a)
      rw [ofMat_toMat] at h1
      have heq := h1.symm.trans ha
      ext i j
      exact congrFun heq (.inl (i, j))
    · have h1 := vecMul_hgpHZ H₁ H₂ (toMat a)
      rw [ofMat_toMat] at h1
      have heq := h1.symm.trans ha
      ext i j
      exact congrFun heq (.inr (i, j))
  · rintro ⟨U, rfl, rfl⟩
    exact ⟨ofMat U, vecMul_hgpHZ H₁ H₂ U⟩

/-- Characterization of `xStabilizer` of `hgpCSS H₁ H₂` in matrix form. -/
theorem mem_hgpCSS_xStabilizer_iff {F m₁ n₁ m₂ n₂ : Type*} [Field F] [CharP F 2]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F)
    (X : Matrix n₁ n₂ F) (Y : Matrix m₁ m₂ F) :
    Sum.elim (ofMat X) (ofMat Y) ∈ (hgpCSS H₁ H₂).xStabilizer ↔
      ∃ U : Matrix m₁ n₂ F, H₁ᵀ * U = X ∧ U * H₂ᵀ = Y := by
  rw [(hgpCSS H₁ H₂).mem_xStabilizer_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨toMat a, ?_, ?_⟩
    · have h1 := vecMul_hgpHX H₁ H₂ (toMat a)
      rw [ofMat_toMat] at h1
      have heq := h1.symm.trans ha
      ext i j
      exact congrFun heq (.inl (i, j))
    · have h1 := vecMul_hgpHX H₁ H₂ (toMat a)
      rw [ofMat_toMat] at h1
      have heq := h1.symm.trans ha
      ext i j
      exact congrFun heq (.inr (i, j))
  · rintro ⟨U, rfl, rfl⟩
    exact ⟨ofMat U, vecMul_hgpHX H₁ H₂ U⟩

end HGPDefs

/-! ### 4. Tillich–Zémor logical dimension and distance theorems -/

section TillichZemor

/-- The subspace of matrices whose columns lie in `A` and whose rows lie in `B` has dimension
`finrank F A * finrank F B`. -/
private lemma finrank_matrix_col_mem_row_mem {F α β : Type*} [Field F] [Finite α] [Finite β]
    (A : Submodule F (α → F)) (B : Submodule F (β → F)) :
    Module.finrank F
      ({ carrier := { M : Matrix α β F | (∀ j, M.col j ∈ A) ∧ (∀ i, M.row i ∈ B) }
         add_mem' := fun hM hN ↦
           ⟨fun j ↦ A.add_mem (hM.1 j) (hN.1 j), fun i ↦ B.add_mem (hM.2 i) (hN.2 i)⟩
         zero_mem' := ⟨fun _ ↦ A.zero_mem, fun _ ↦ B.zero_mem⟩
         smul_mem' := fun c _ hM ↦
           ⟨fun j ↦ A.smul_mem c (hM.1 j), fun i ↦ B.smul_mem c (hM.2 i)⟩ } :
        Submodule F (Matrix α β F)) =
      Module.finrank F A * Module.finrank F B := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  have _ : Fintype β := Fintype.ofFinite β
  let S : Submodule F (Matrix α β F) :=
    { carrier := { M : Matrix α β F | (∀ j, M.col j ∈ A) ∧ (∀ i, M.row i ∈ B) }
      add_mem' := fun {M N} hM hN ↦
        ⟨fun j ↦ A.add_mem (hM.1 j) (hN.1 j), fun i ↦ B.add_mem (hM.2 i) (hN.2 i)⟩
      zero_mem' := ⟨fun _ ↦ A.zero_mem, fun _ ↦ B.zero_mem⟩
      smul_mem' := fun c {M} hM ↦
        ⟨fun j ↦ A.smul_mem c (hM.1 j), fun i ↦ B.smul_mem c (hM.2 i)⟩ }
  let bA : Module.Basis (Fin (Module.finrank F A)) F A := Module.finBasis F A
  let bB : Module.Basis (Fin (Module.finrank F B)) F B := Module.finBasis F B
  let φ : (Fin (Module.finrank F A) × Fin (Module.finrank F B) → F) →ₗ[F] S :=
    { toFun := fun c ↦
        ⟨Matrix.of fun i j ↦ ∑ p, c p * (bA p.1 : α → F) i * (bB p.2 : β → F) j, by
          refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
          · have hcol : (Matrix.of fun i j ↦
                ∑ p, c p * (bA p.1 : α → F) i * (bB p.2 : β → F) j).col j =
                ∑ p, (c p * (bB p.2 : β → F) j) • (bA p.1 : α → F) := by
              ext i
              simp [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_right_comm]
            rw [hcol]
            exact Submodule.sum_mem A fun p _ ↦ A.smul_mem _ (bA p.1).2
          · have hrow : (Matrix.of fun i j ↦
                ∑ p, c p * (bA p.1 : α → F) i * (bB p.2 : β → F) j).row i =
                ∑ p, (c p * (bA p.1 : α → F) i) • (bB p.2 : β → F) := by
              ext j
              simp [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
            rw [hrow]
            exact Submodule.sum_mem B fun p _ ↦ B.smul_mem _ (bB p.2).2⟩
      map_add' := fun c₁ c₂ ↦ by
        ext i j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext i j; simp [Finset.mul_sum, mul_assoc] }
  have hbij : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      have hmat : ∀ i j, ∑ p, c p * (bA p.1 : α → F) i * (bB p.2 : β → F) j = 0 := fun i j ↦ by
        have h := congrArg (fun M : S ↦ M.1 i j) hc
        simpa [φ] using h
      have hmid : ∀ i q, ∑ r, c (r, q) * (bA r : α → F) i = 0 := by
        intro i
        have hlin := Fintype.linearIndependent_iff.mp
          (bB.linearIndependent.map' B.subtype (Submodule.ker_subtype B))
          (fun q ↦ ∑ r, c (r, q) * (bA r : α → F) i)
        apply hlin
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_mul,
          Function.comp_apply, Submodule.subtype_apply]
        have hprod := Fintype.sum_prod_type_right
          (fun p : Fin (Module.finrank F A) × Fin (Module.finrank F B) ↦
            c p * (bA p.1 : α → F) i * (bB p.2 : β → F) j)
        rw [← hprod]
        exact hmat i j
      ext ⟨r, q⟩
      have hlinA := Fintype.linearIndependent_iff.mp
        (bA.linearIndependent.map' A.subtype (Submodule.ker_subtype A))
        (fun r ↦ c (r, q))
      apply hlinA
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Function.comp_apply, Submodule.subtype_apply]
      exact hmid i q
    · rintro ⟨M, hMA, hMB⟩
      let g : α → Fin (Module.finrank F B) → F := fun i q ↦ bB.repr ⟨M.row i, hMB i⟩ q
      have hg_mem : ∀ q, (fun i ↦ g i q) ∈ A := by
        intro q
        let fB : B →ₗ[F] F := bB.coord q
        obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (p := B) fB
        have hcol_map : (fun i ↦ g i q) = ∑ j : β, ψ (Pi.single j 1) • M.col j := by
          ext i
          have hMi : M.row i = ∑ j : β, M i j • Pi.single j (1 : F) := by
            ext j'
            simp [Matrix.row_apply, Pi.single_apply, Finset.sum_apply]
          have hψ_row : ψ (M.row i) = g i q := by
            have := LinearMap.congr_fun hψ ⟨M.row i, hMB i⟩
            simpa [fB, g] using this
          rw [← hψ_row, hMi, map_sum]
          simp [map_smul, smul_eq_mul, mul_comm, Finset.sum_apply, Matrix.col_apply]
        rw [hcol_map]
        exact Submodule.sum_mem A fun j _ ↦ A.smul_mem _ (hMA j)
      refine ⟨fun p ↦ bA.repr ⟨fun i ↦ g i p.2, hg_mem p.2⟩ p.1, ?_⟩
      ext i j
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      rw [Fintype.sum_prod_type_right]
      have h1 : ∀ q, ∑ r, bA.repr ⟨fun i ↦ g i q, hg_mem q⟩ r * (bA r : α → F) i *
          (bB q : β → F) j = g i q * (bB q : β → F) j := by
        intro q
        rw [← Finset.sum_mul]
        congr 1
        have h := congrFun (congrArg Subtype.val (bA.sum_repr ⟨fun i ↦ g i q, hg_mem q⟩)) i
        rw [Submodule.coe_sum] at h
        simpa only [SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
      simp_rw [h1]
      have h := congrFun (congrArg Subtype.val (bB.sum_repr ⟨M.row i, hMB i⟩)) j
      rw [Submodule.coe_sum] at h
      simpa only [g, Matrix.row_apply, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using h
  have hfin := LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hbij)
  rw [← hfin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- Rank of `hgpHX H₁ H₂`: equals `|m₁| * |n₂| - dim(ker H₁ᵀ) * dim(ker H₂)`. -/
theorem rank_hgpHX {F m₁ n₁ m₂ n₂ : Type*} [Field F]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F) :
    (hgpHX H₁ H₂).rank =
      Fintype.card m₁ * Fintype.card n₂ -
        Module.finrank F H₁ᵀ.checkedBy * Module.finrank F H₂.checkedBy := by
  have hker : Module.finrank F (hgpHX H₁ H₂)ᵀ.checkedBy =
      Module.finrank F H₁ᵀ.checkedBy * Module.finrank F H₂.checkedBy := by
    let S : Submodule F (Matrix m₁ n₂ F) :=
      { carrier := { M : Matrix m₁ n₂ F |
          (∀ j, M.col j ∈ H₁ᵀ.checkedBy) ∧ (∀ i, M.row i ∈ H₂.checkedBy) }
        add_mem' := fun {M N} hM hN ↦
          ⟨fun j ↦ H₁ᵀ.checkedBy.add_mem (hM.1 j) (hN.1 j),
           fun i ↦ H₂.checkedBy.add_mem (hM.2 i) (hN.2 i)⟩
        zero_mem' := ⟨fun _ ↦ H₁ᵀ.checkedBy.zero_mem, fun _ ↦ H₂.checkedBy.zero_mem⟩
        smul_mem' := fun c {M} hM ↦
          ⟨fun j ↦ H₁ᵀ.checkedBy.smul_mem c (hM.1 j),
           fun i ↦ H₂.checkedBy.smul_mem c (hM.2 i)⟩ }
    have hmap : (hgpHX H₁ H₂)ᵀ.checkedBy.map (toMatLinearEquiv F m₁ n₂).toLinearMap = S := by
      ext M
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, toMatLinearEquiv_apply, S,
        Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [Matrix.mem_checkedBy_iff] at ha
        have hvec : a ᵥ* hgpHX H₁ H₂ = 0 := by
          rw [← Matrix.mulVec_transpose]
          exact ha
        rw [← ofMat_toMat a, vecMul_hgpHX] at hvec
        have h1 : H₁ᵀ * toMat a = 0 := by
          ext i j; exact congrFun hvec (.inl (i, j))
        have h2 : toMat a * H₂ᵀ = 0 := by
          ext i j; exact congrFun hvec (.inr (i, j))
        refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
        · rw [Matrix.mem_checkedBy_iff]
          ext k
          have := congrFun (congrFun h1 k) j
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using this
        · rw [Matrix.mem_checkedBy_iff]
          ext l
          have := congrFun (congrFun h2 i) l
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.row_apply,
            Matrix.transpose_apply, mul_comm] using this
      · rintro ⟨h1, h2⟩
        refine ⟨ofMat M, ?_, toMat_ofMat M⟩
        rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_transpose, vecMul_hgpHX]
        have hM1 : H₁ᵀ * M = 0 := by
          ext k j
          have := congrFun (Matrix.mem_checkedBy_iff.mp (h1 j)) k
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using this
        have hM2 : M * H₂ᵀ = 0 := by
          ext i l
          have := congrFun (Matrix.mem_checkedBy_iff.mp (h2 i)) l
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.row_apply,
            Matrix.transpose_apply, mul_comm] using this
        rw [hM1, hM2, ofMat_zero]
        ext (p | q) <;> rfl
    have heq := LinearEquiv.finrank_map_eq (toMatLinearEquiv F m₁ n₂) (hgpHX H₁ H₂)ᵀ.checkedBy
    rw [← heq, hmap]
    exact finrank_matrix_col_mem_row_mem H₁ᵀ.checkedBy H₂.checkedBy
  have hrk := rank_add_finrank_checkedBy_transpose (hgpHX H₁ H₂)
  rw [Fintype.card_prod] at hrk
  omega

/-- Rank of `hgpHZ H₁ H₂`: equals `|n₁| * |m₂| - dim(ker H₁) * dim(ker H₂ᵀ)`. -/
theorem rank_hgpHZ {F m₁ n₁ m₂ n₂ : Type*} [Field F]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F) :
    (hgpHZ H₁ H₂).rank =
      Fintype.card n₁ * Fintype.card m₂ -
        Module.finrank F H₁.checkedBy * Module.finrank F H₂ᵀ.checkedBy := by
  have hker : Module.finrank F (hgpHZ H₁ H₂)ᵀ.checkedBy =
      Module.finrank F H₁.checkedBy * Module.finrank F H₂ᵀ.checkedBy := by
    let S : Submodule F (Matrix n₁ m₂ F) :=
      { carrier := { M : Matrix n₁ m₂ F |
          (∀ j, M.col j ∈ H₁.checkedBy) ∧ (∀ i, M.row i ∈ H₂ᵀ.checkedBy) }
        add_mem' := fun {M N} hM hN ↦
          ⟨fun j ↦ H₁.checkedBy.add_mem (hM.1 j) (hN.1 j),
           fun i ↦ H₂ᵀ.checkedBy.add_mem (hM.2 i) (hN.2 i)⟩
        zero_mem' := ⟨fun _ ↦ H₁.checkedBy.zero_mem, fun _ ↦ H₂ᵀ.checkedBy.zero_mem⟩
        smul_mem' := fun c {M} hM ↦
          ⟨fun j ↦ H₁.checkedBy.smul_mem c (hM.1 j),
           fun i ↦ H₂ᵀ.checkedBy.smul_mem c (hM.2 i)⟩ }
    have hmap : (hgpHZ H₁ H₂)ᵀ.checkedBy.map (toMatLinearEquiv F n₁ m₂).toLinearMap = S := by
      ext M
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, toMatLinearEquiv_apply, S,
        Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [Matrix.mem_checkedBy_iff] at ha
        have hvec : a ᵥ* hgpHZ H₁ H₂ = 0 := by
          rw [← Matrix.mulVec_transpose]
          exact ha
        rw [← ofMat_toMat a, vecMul_hgpHZ] at hvec
        have h1 : toMat a * H₂ = 0 := by
          ext i j; exact congrFun hvec (.inl (i, j))
        have h2 : H₁ * toMat a = 0 := by
          ext i j; exact congrFun hvec (.inr (i, j))
        refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
        · rw [Matrix.mem_checkedBy_iff]
          ext k
          have := congrFun (congrFun h2 k) j
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using this
        · rw [Matrix.mem_checkedBy_iff]
          ext l
          have := congrFun (congrFun h1 i) l
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.row_apply,
            Matrix.transpose_apply, mul_comm] using this
      · rintro ⟨h1, h2⟩
        refine ⟨ofMat M, ?_, toMat_ofMat M⟩
        rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_transpose, vecMul_hgpHZ]
        have hM1 : H₁ * M = 0 := by
          ext k j
          have := congrFun (Matrix.mem_checkedBy_iff.mp (h1 j)) k
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using this
        have hM2 : M * H₂ = 0 := by
          ext i l
          have := congrFun (Matrix.mem_checkedBy_iff.mp (h2 i)) l
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.row_apply,
            Matrix.transpose_apply, mul_comm] using this
        rw [hM1, hM2, ofMat_zero]
        ext (p | q) <;> rfl
    have heq := LinearEquiv.finrank_map_eq (toMatLinearEquiv F n₁ m₂) (hgpHZ H₁ H₂)ᵀ.checkedBy
    rw [← heq, hmap]
    exact finrank_matrix_col_mem_row_mem H₁.checkedBy H₂ᵀ.checkedBy
  have hrk := rank_add_finrank_checkedBy_transpose (hgpHZ H₁ H₂)
  rw [Fintype.card_prod] at hrk
  omega

/-- **Tillich–Zémor logical dimension formula**:
`logicalDim (hgpCSS H₁ H₂) = dim(ker H₁) * dim(ker H₂) + dim(ker H₁ᵀ) * dim(ker H₂ᵀ)`. -/
theorem hgpCSS_logicalDim {F m₁ n₁ m₂ n₂ : Type*} [Field F] [CharP F 2]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F) :
    (hgpCSS H₁ H₂).logicalDim =
      Module.finrank F H₁.checkedBy * Module.finrank F H₂.checkedBy +
        Module.finrank F H₁ᵀ.checkedBy * Module.finrank F H₂ᵀ.checkedBy := by
  have hdim := (hgpCSS H₁ H₂).logicalDim_eq_card_sub_rank
  have hrX : (hgpCSS H₁ H₂).hX.rank =
      Fintype.card m₁ * Fintype.card n₂ -
        Module.finrank F H₁ᵀ.checkedBy * Module.finrank F H₂.checkedBy := rank_hgpHX H₁ H₂
  have hrZ : (hgpCSS H₁ H₂).hZ.rank =
      Fintype.card n₁ * Fintype.card m₂ -
        Module.finrank F H₁.checkedBy * Module.finrank F H₂ᵀ.checkedBy := rank_hgpHZ H₁ H₂
  have hr1 := rank_add_finrank_checkedBy H₁
  have hr1t := rank_add_finrank_checkedBy_transpose H₁
  have hr2 := rank_add_finrank_checkedBy H₂
  have hr2t := rank_add_finrank_checkedBy_transpose H₂
  have hle1 : Module.finrank F H₁ᵀ.checkedBy * Module.finrank F H₂.checkedBy ≤
      Fintype.card m₁ * Fintype.card n₂ :=
    Nat.mul_le_mul (by omega) (by omega)
  have hle2 : Module.finrank F H₁.checkedBy * Module.finrank F H₂ᵀ.checkedBy ≤
      Fintype.card n₁ * Fintype.card m₂ :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsum_le := (hgpCSS H₁ H₂).rank_add_rank_le_card
  rw [hdim, Nat.sub_sub, hgpCSS_length, hrX, hrZ]
  rw [hgpCSS_length, hrX, hrZ] at hsum_le
  apply Nat.sub_eq_of_eq_add
  zify [hle1, hle2]
  have h1z : (Fintype.card n₁ : ℤ) = (H₁.rank : ℤ) + (Module.finrank F H₁.checkedBy : ℤ) := by
    exact_mod_cast hr1.symm
  have h1tz : (Fintype.card m₁ : ℤ) = (H₁.rank : ℤ) + (Module.finrank F H₁ᵀ.checkedBy : ℤ) := by
    exact_mod_cast hr1t.symm
  have h2z : (Fintype.card n₂ : ℤ) = (H₂.rank : ℤ) + (Module.finrank F H₂.checkedBy : ℤ) := by
    exact_mod_cast hr2.symm
  have h2tz : (Fintype.card m₂ : ℤ) = (H₂.rank : ℤ) + (Module.finrank F H₂ᵀ.checkedBy : ℤ) := by
    exact_mod_cast hr2t.symm
  rw [h1z, h1tz, h2z, h2tz]
  ring

/-- Helper: if a linear map `M.mulVecLin` is injective, `M` has a left inverse matrix. -/
private lemma exists_left_inv_of_injective_mulVec {F α β : Type*} [Field F]
    [Fintype α] [Fintype β] [DecidableEq α] (M : Matrix β α F)
    (hinj : Function.Injective M.mulVecLin) :
    ∃ L : Matrix α β F, L * M = 1 := by
  classical
  obtain ⟨g, hg⟩ := M.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
  exact hg

/-- Helper: if `Mᵀ.mulVecLin` is injective, `M` has a right inverse matrix. -/
private lemma exists_right_inv_of_injective_transpose {F α β : Type*} [Field F]
    [Fintype α] [Fintype β] [DecidableEq α] (M : Matrix α β F)
    (hinj : Function.Injective Mᵀ.mulVecLin) :
    ∃ R : Matrix β α F, M * R = 1 := by
  obtain ⟨L, hL⟩ := exists_left_inv_of_injective_mulVec Mᵀ hinj
  refine ⟨Lᵀ, ?_⟩
  have := congrArg Matrix.transpose hL
  simpa [Matrix.transpose_mul, Matrix.transpose_one] using this

/-- Core Tillich–Zémor distance lemma for `Z`-logical operators of `HGP(H₁, H₂)`:
if `(X, Y)` lies in `xCode \ zStabilizer`, then either `H₁.checkedBy` contains a nonzero codeword
of weight at most `hammingNorm (ofMat X)` or `H₂ᵀ.checkedBy` contains a nonzero codeword of weight
at most `hammingNorm (ofMat Y)`. -/
theorem exists_codeword_le_of_mem_nontrivialZLogicalSet_hgpCSS
    {F m₁ n₁ m₂ n₂ : Type*} [Field F] [CharP F 2] [DecidableEq F]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F)
    {X : Matrix n₁ n₂ F} {Y : Matrix m₁ m₂ F}
    (hlog : Sum.elim (ofMat X) (ofMat Y) ∈ (hgpCSS H₁ H₂).nontrivialZLogicalSet) :
    (∃ c ∈ H₁.checkedBy, c ≠ 0 ∧ hammingNorm c ≤ hammingNorm (ofMat X)) ∨
      (∃ c ∈ H₂ᵀ.checkedBy, c ≠ 0 ∧ hammingNorm c ≤ hammingNorm (ofMat Y)) := by
  rw [(hgpCSS H₁ H₂).mem_nontrivialZLogicalSet_iff, mem_hgpCSS_xCode_iff,
    mem_hgpCSS_zStabilizer_iff] at hlog
  obtain ⟨hcheck, hnotstab⟩ := hlog
  have hEq : H₁ * X = Y * H₂ := by
    ext i j
    exact CharTwo.add_eq_zero.mp (congrFun (congrFun hcheck i) j)
  let S : Finset n₁ := Finset.univ.filter fun i ↦ X.row i ≠ 0
  let T : Finset m₂ := Finset.univ.filter fun l ↦ Y.col l ≠ 0
  by_contra hnone
  push Not at hnone
  obtain ⟨hS_ok, hT_ok⟩ := hnone
  have hH1_inj : Function.Injective (H₁.submatrix id (Subtype.val : S → n₁)).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let c : n₁ → F := fun i ↦ if hi : i ∈ S then v ⟨i, hi⟩ else 0
    have hc_ker : c ∈ H₁.checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      ext a
      have hva : (H₁.submatrix id (Subtype.val : S → n₁) *ᵥ v) a = 0 := congrFun hv a
      rw [Matrix.mulVec, dotProduct] at hva ⊢
      have hsum : ∑ i : n₁, H₁ a i * c i = ∑ i : S, H₁ a i.1 * v i := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [c, i.2]
        · intro i _ hi; simp [c, hi]
      rw [hsum]
      simpa [Matrix.submatrix_apply] using hva
    have hc_wt : hammingNorm c ≤ hammingNorm (ofMat X) := by
      have hsub : (Finset.univ.filter fun i : n₁ ↦ c i ≠ 0) ⊆ S := by
        intro i hi
        rw [Finset.mem_filter] at hi
        by_contra hni
        exact hi.2 (by simp [c, hni])
      exact (Finset.card_le_card hsub).trans (card_nonzero_rows_le_hammingNorm X)
    have hc0 : c = 0 := by
      by_contra hne
      exact absurd hc_wt (not_le.mpr (hS_ok c hc_ker hne))
    ext ⟨i, hi⟩
    have := congrFun hc0 i
    simpa [c, hi] using this
  have hH2_inj : Function.Injective (H₂.submatrix (Subtype.val : T → m₂) id)ᵀ.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let c : m₂ → F := fun l ↦ if hl : l ∈ T then v ⟨l, hl⟩ else 0
    have hc_ker : c ∈ H₂ᵀ.checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      ext b
      have hvb : ((H₂.submatrix (Subtype.val : T → m₂) id)ᵀ *ᵥ v) b = 0 := congrFun hv b
      rw [Matrix.mulVec, dotProduct] at hvb ⊢
      have hsum : ∑ l : m₂, H₂ᵀ b l * c l = ∑ l : T, H₂ l.1 b * v l := by
        rw [← Finset.sum_subset (Finset.subset_univ T)]
        · rw [← Finset.sum_attach T]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [c, l.2]
        · intro l _ hl; simp [c, hl]
      rw [hsum]
      simpa [Matrix.submatrix_apply, Matrix.transpose_apply] using hvb
    have hc_wt : hammingNorm c ≤ hammingNorm (ofMat Y) := by
      have hsub : (Finset.univ.filter fun l : m₂ ↦ c l ≠ 0) ⊆ T := by
        intro l hl
        rw [Finset.mem_filter] at hl
        by_contra hni
        exact hl.2 (by simp [c, hni])
      exact (Finset.card_le_card hsub).trans (card_nonzero_cols_le_hammingNorm Y)
    have hc0 : c = 0 := by
      by_contra hne
      exact absurd hc_wt (not_le.mpr (hT_ok c hc_ker hne))
    ext ⟨l, hl⟩
    have := congrFun hc0 l
    simpa [c, hl] using this
  obtain ⟨L₁, hL₁⟩ := exists_left_inv_of_injective_mulVec
    (H₁.submatrix id (Subtype.val : S → n₁)) hH1_inj
  obtain ⟨R₂, hR₂⟩ := exists_right_inv_of_injective_transpose
    (H₂.submatrix (Subtype.val : T → m₂) id) hH2_inj
  let H₁S : Matrix m₁ S F := H₁.submatrix id (Subtype.val : S → n₁)
  let XS : Matrix S n₂ F := X.submatrix (Subtype.val : S → n₁) id
  let YT : Matrix m₁ T F := Y.submatrix id (Subtype.val : T → m₂)
  let H₂T : Matrix T n₂ F := H₂.submatrix (Subtype.val : T → m₂) id
  have hSubEq : H₁S * XS = YT * H₂T := by
    ext a b
    have hab := congrFun (congrFun hEq a) b
    simp only [Matrix.mul_apply, H₁S, XS, YT, H₂T, Matrix.submatrix_apply, id_eq] at hab ⊢
    have hL : ∑ i : S, H₁ a i.1 * X i.1 b = ∑ i : n₁, H₁ a i * X i b := by
      have h1 : ∑ i : S, H₁ a i.1 * X i.1 b = ∑ i ∈ S, H₁ a i * X i b := by
        rw [← Finset.sum_attach S]
        rfl
      rw [h1]
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
      have hrow : X.row i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      have hXib : X i b = 0 := congrFun hrow b
      simp [hXib]
    have hR : ∑ l : T, Y a l.1 * H₂ l.1 b = ∑ l : m₂, Y a l * H₂ l b := by
      have h1 : ∑ l : T, Y a l.1 * H₂ l.1 b = ∑ l ∈ T, Y a l * H₂ l b := by
        rw [← Finset.sum_attach T]
        rfl
      rw [h1]
      refine Finset.sum_subset (Finset.subset_univ T) fun l _ hl ↦ ?_
      have hcol : Y.col l = 0 := by
        by_contra hne
        exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩)
      have hYal : Y a l = 0 := congrFun hcol a
      simp [hYal]
    rw [hL, hR, hab]
  let U₀ : Matrix S T F := XS * R₂
  have hHU₀ : H₁S * U₀ = YT := by
    calc H₁S * U₀ = (H₁S * XS) * R₂ := by simp [U₀, Matrix.mul_assoc]
      _ = (YT * H₂T) * R₂ := by rw [hSubEq]
      _ = YT * (H₂T * R₂) := by rw [Matrix.mul_assoc]
      _ = YT := by rw [hR₂, Matrix.mul_one]
  have hU₀H : U₀ * H₂T = XS := by
    calc U₀ * H₂T = (L₁ * H₁S) * (U₀ * H₂T) := by rw [hL₁, Matrix.one_mul]
      _ = L₁ * ((H₁S * U₀) * H₂T) := by simp [Matrix.mul_assoc]
      _ = L₁ * (YT * H₂T) := by rw [hHU₀]
      _ = L₁ * (H₁S * XS) := by rw [hSubEq]
      _ = (L₁ * H₁S) * XS := by rw [Matrix.mul_assoc]
      _ = XS := by rw [hL₁, Matrix.one_mul]
  let U : Matrix n₁ m₂ F := Matrix.of fun i l ↦
    if hi : i ∈ S then if hl : l ∈ T then U₀ ⟨i, hi⟩ ⟨l, hl⟩ else 0 else 0
  have hUH₂ : U * H₂ = X := by
    ext i b
    by_cases hi : i ∈ S
    · have hsum : (U * H₂) i b = (U₀ * H₂T) ⟨i, hi⟩ b := by
        simp only [Matrix.mul_apply, U, H₂T, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
        rw [← Finset.sum_subset (Finset.subset_univ T)]
        · rw [← Finset.sum_attach T]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [hi, l.2]
        · intro l _ hl; simp [hi, hl]
      rw [hsum, hU₀H]
      rfl
    · have hrow : X.row i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      have hXib : X i b = 0 := congrFun hrow b
      rw [hXib]
      simp [Matrix.mul_apply, U, hi]
  have hH₁U : H₁ * U = Y := by
    ext a l
    by_cases hl : l ∈ T
    · have hsum : (H₁ * U) a l = (H₁S * U₀) a ⟨l, hl⟩ := by
        simp only [Matrix.mul_apply, U, H₁S, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [i.2, hl]
        · intro i _ hi; simp [hi]
      rw [hsum, hHU₀]
      rfl
    · have hcol : Y.col l = 0 := by
        by_contra hne
        exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩)
      have hYal : Y a l = 0 := congrFun hcol a
      rw [hYal]
      simp only [Matrix.mul_apply, U, Matrix.of_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs <;> simp
  exact hnotstab ⟨U, hUH₂, hH₁U⟩

/-- Core Tillich–Zémor distance lemma for `X`-logical operators of `HGP(H₁, H₂)`:
if `(X, Y)` lies in `zCode \ xStabilizer`, then either `H₂.checkedBy` contains a nonzero codeword
of weight at most `hammingNorm (ofMat X)` or `H₁ᵀ.checkedBy` contains a nonzero codeword of weight
at most `hammingNorm (ofMat Y)`. -/
theorem exists_codeword_le_of_mem_nontrivialXLogicalSet_hgpCSS
    {F m₁ n₁ m₂ n₂ : Type*} [Field F] [CharP F 2] [DecidableEq F]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ F) (H₂ : Matrix m₂ n₂ F)
    {X : Matrix n₁ n₂ F} {Y : Matrix m₁ m₂ F}
    (hlog : Sum.elim (ofMat X) (ofMat Y) ∈ (hgpCSS H₁ H₂).nontrivialXLogicalSet) :
    (∃ c ∈ H₂.checkedBy, c ≠ 0 ∧ hammingNorm c ≤ hammingNorm (ofMat X)) ∨
      (∃ c ∈ H₁ᵀ.checkedBy, c ≠ 0 ∧ hammingNorm c ≤ hammingNorm (ofMat Y)) := by
  rw [(hgpCSS H₁ H₂).mem_nontrivialXLogicalSet_iff, mem_hgpCSS_zCode_iff,
    mem_hgpCSS_xStabilizer_iff] at hlog
  obtain ⟨hcheck, hnotstab⟩ := hlog
  have hlog' : Sum.elim (ofMat Xᵀ) (ofMat Yᵀ) ∈ (hgpCSS H₂ H₁).nontrivialZLogicalSet := by
    rw [(hgpCSS H₂ H₁).mem_nontrivialZLogicalSet_iff, mem_hgpCSS_xCode_iff,
      mem_hgpCSS_zStabilizer_iff]
    refine ⟨?_, ?_⟩
    · have htr := congrArg Matrix.transpose hcheck
      simpa [Matrix.transpose_add, Matrix.transpose_mul, add_comm] using htr
    · rintro ⟨U, hU1, hU2⟩
      refine hnotstab ⟨Uᵀ, ?_, ?_⟩
      · have := congrArg Matrix.transpose hU1
        simpa [Matrix.transpose_mul] using this
      · have := congrArg Matrix.transpose hU2
        simpa [Matrix.transpose_mul] using this
  have hres := exists_codeword_le_of_mem_nontrivialZLogicalSet_hgpCSS H₂ H₁ hlog'
  have hwtX : hammingNorm (ofMat Xᵀ) = hammingNorm (ofMat X) := by
    rw [hammingNorm_ofMat_eq_sum_rows, hammingNorm_ofMat_eq_sum_cols]
    rfl
  have hwtY : hammingNorm (ofMat Yᵀ) = hammingNorm (ofMat Y) := by
    rw [hammingNorm_ofMat_eq_sum_rows, hammingNorm_ofMat_eq_sum_cols]
    rfl
  rw [hwtX, hwtY] at hres
  exact hres

/-- Exact logical dimension of a symmetric HGP code `HGP(H', H')`: `2 * dim(ker H') ^ 2`. -/
theorem hgpCSS_logicalDim_self_symm {F n : Type*} [Field F] [CharP F 2]
    [Fintype n] [DecidableEq n]
    (H' : Matrix n n F) (hsym : H'ᵀ = H') :
    (hgpCSS H' H').logicalDim = 2 * (Module.finrank F H'.checkedBy) ^ 2 := by
  rw [hgpCSS_logicalDim, hsym]
  ring

/-- Exact Tillich–Zémor distance theorem for a symmetric HGP code `HGP(H', H')`:
if `H' : Matrix n n F` is symmetric (`H'ᵀ = H'`) and `H'.checkedBy ≠ ⊥`, then
`(hgpCSS H' H').minDistance = (H'.checkedBy : Set (n → F)).hammingMinDist`. -/
theorem hgpCSS_minDistance_self_symm {F n : Type*} [Field F] [CharP F 2] [DecidableEq F]
    [Fintype n] [DecidableEq n]
    (H' : Matrix n n F) (hsym : H'ᵀ = H') (hne : H'.checkedBy ≠ ⊥) :
    (hgpCSS H' H').minDistance = (H'.checkedBy : Set (n → F)).hammingMinDist := by
  have hpos_k : 0 < Module.finrank F H'.checkedBy :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  have hdim_pos : 0 < (hgpCSS H' H').logicalDim := by
    rw [hgpCSS_logicalDim, hsym]
    positivity
  have hNontriv : (H'.checkedBy : Set (n → F)).Nontrivial := by
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨c, hc, 0, H'.checkedBy.zero_mem, hc0⟩
  apply le_antisymm
  · obtain ⟨c, hc, hc0, hwt_c⟩ : ∃ c ∈ H'.checkedBy, c ≠ 0 ∧
        hammingNorm c = (H'.checkedBy : Set (n → F)).hammingMinDist := by
      obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hNontriv
      refine ⟨x - y, H'.checkedBy.sub_mem hx hy, sub_ne_zero.mpr hxy, ?_⟩
      have hnorm : hammingNorm (x - y) = hammingDist x y := by
        simp [hammingNorm, hammingDist, sub_eq_zero]
      rw [hnorm, hdist]
    have hnot_top : LinearMap.range H'.mulVecLin ≠ ⊤ := by
      intro htop
      have hker := rank_add_finrank_checkedBy H'
      have hrk : H'.rank = Fintype.card n := by
        change Module.finrank F (LinearMap.range H'.mulVecLin) = Fintype.card n
        rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
      omega
    have hex_j : ∃ j : n, Pi.single j (1 : F) ∉ LinearMap.range H'.mulVecLin := by
      by_contra hall
      push Not at hall
      apply hnot_top
      refine eq_top_iff.mpr fun v _ ↦ ?_
      have hv : v = ∑ j : n, v j • Pi.single j (1 : F) := by
        ext k; simp [Pi.single_apply, Finset.sum_apply]
      rw [hv]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hall j)
    obtain ⟨j₀, hj₀⟩ := hex_j
    let X : Matrix n n F := Matrix.of fun i k ↦ if i = j₀ then c k else 0
    have hlog : Sum.elim (ofMat X) (ofMat (0 : Matrix n n F)) ∈
        (hgpCSS H' H').nontrivialXLogicalSet := by
      rw [(hgpCSS H' H').mem_nontrivialXLogicalSet_iff, mem_hgpCSS_zCode_iff,
        mem_hgpCSS_xStabilizer_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mul_zero, add_zero, hsym]
        ext i k
        simp only [Matrix.mul_apply, X, Matrix.of_apply, Matrix.zero_apply]
        split_ifs with hi
        · have hc_zero := congrFun (Matrix.mem_checkedBy_iff.mp hc) k
          rw [← hsym] at hc_zero
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hc_zero
        · simp
      · rintro ⟨U, hUX, _⟩
        obtain ⟨k₀, hk₀⟩ : ∃ k₀, c k₀ ≠ 0 := Function.ne_iff.mp hc0
        apply hj₀
        refine ⟨(c k₀)⁻¹ • U.col k₀, ?_⟩
        ext i
        have hi := congrFun (congrFun hUX i) k₀
        rw [hsym] at hi
        simp only [Matrix.mulVecLin_apply, map_smul, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply]
        have hmul : (H' *ᵥ U.col k₀) i = X i k₀ := by
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using hi
        rw [hmul]
        simp only [X, Matrix.of_apply]
        split_ifs with h
        · exact inv_mul_cancel₀ hk₀
        · simp
    have hwtX : hammingNorm (Sum.elim (ofMat X) (ofMat (0 : Matrix n n F))) = hammingNorm c := by
      rw [hammingNorm_sumElim, ofMat_zero, hammingNorm_zero, add_zero,
        hammingNorm_ofMat_eq_sum_rows]
      rw [Finset.sum_eq_single j₀]
      · have hrow : X.row j₀ = c := by ext k; simp [X]
        rw [hrow]
      · intro i _ hi
        have hrow : X.row i = 0 := by ext k; simp [X, hi]
        rw [hrow, hammingNorm_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hle : (hgpCSS H' H').minDistance ≤
        hammingNorm (Sum.elim (ofMat X) (ofMat (0 : Matrix n n F))) := by
      rw [(hgpCSS H' H').minDistance_def]
      exact Nat.sInf_le ⟨_, Or.inl hlog, rfl⟩
    rw [hwtX, hwt_c] at hle
    exact hle
  · obtain ⟨v, hv_log, hv_wt⟩ := (hgpCSS H' H').exists_hammingNorm_eq_minDistance hdim_pos
    rw [← hv_wt]
    let X : Matrix n n F := toMat (fun p ↦ v (.inl p))
    let Y : Matrix n n F := toMat (fun p ↦ v (.inr p))
    have hv_eq : v = Sum.elim (ofMat X) (ofMat Y) := by
      ext (p | q) <;> rfl
    rw [hv_eq] at hv_log ⊢
    rw [hammingNorm_sumElim]
    rcases hv_log with hvX | hvZ
    · rcases exists_codeword_le_of_mem_nontrivialXLogicalSet_hgpCSS H' H' hvX with
        ⟨c, hc, hc0, hle⟩ | ⟨c, hc, hc0, hle⟩
      · have hd := Set.hammingMinDist_le (C := (H'.checkedBy : Set (n → F)))
          hc H'.checkedBy.zero_mem hc0
        rw [hammingDist_zero_right] at hd
        exact hd.trans (hle.trans (Nat.le_add_right _ _))
      · rw [hsym] at hc
        have hd := Set.hammingMinDist_le (C := (H'.checkedBy : Set (n → F)))
          hc H'.checkedBy.zero_mem hc0
        rw [hammingDist_zero_right] at hd
        exact hd.trans (hle.trans (Nat.le_add_left _ _))
    · rcases exists_codeword_le_of_mem_nontrivialZLogicalSet_hgpCSS H' H' hvZ with
        ⟨c, hc, hc0, hle⟩ | ⟨c, hc, hc0, hle⟩
      · have hd := Set.hammingMinDist_le (C := (H'.checkedBy : Set (n → F)))
          hc H'.checkedBy.zero_mem hc0
        rw [hammingDist_zero_right] at hd
        exact hd.trans (hle.trans (Nat.le_add_right _ _))
      · rw [hsym] at hc
        have hd := Set.hammingMinDist_le (C := (H'.checkedBy : Set (n → F)))
          hc H'.checkedBy.zero_mem hc0
        rw [hammingDist_zero_right] at hd
        exact hd.trans (hle.trans (Nat.le_add_left _ _))

end TillichZemor

/-! ### 5. Classical and quantum syndrome-decoding specifications -/

section DecoderSpecs

/-- A noiseless syndrome decoder `D : (m → F) → (n → F)` for parity-check matrix `H` corrects
up to `t` errors if `D (H *ᵥ x) = x` for every error vector `x` of Hamming weight at most `t`. -/
@[expose] def IsSyndromeDecoder {F m n : Type*} [Semiring F] [Fintype n] [DecidableEq F]
    (H : Matrix m n F) (t : ℕ) (D : (m → F) → (n → F)) : Prop :=
  ∀ x : n → F, hammingNorm x ≤ t → D (H *ᵥ x) = x

/-- An exact 1D noisy-syndrome decoder `D : (m → F) → (n → F) × (m → F)` for `H` recovers both
`(y, e)` from `H *ᵥ y + e` whenever `hammingNorm y + hammingNorm e ≤ t`. -/
@[expose] def IsExactNoisySyndromeDecoder {F m n : Type*} [Semiring F] [Fintype m] [Fintype n]
    [DecidableEq F] (H : Matrix m n F) (t : ℕ)
    (D : (m → F) → (n → F) × (m → F)) : Prop :=
  ∀ (y : n → F) (e : m → F), hammingNorm y + hammingNorm e ≤ t → D (H *ᵥ y + e) = (y, e)

/-- A single-shot (approximate) noisy-syndrome decoder for `H` with noise-sensitivity constant `c`
and budget `(t_x, t_e)` outputs `x̂` whose residual error satisfies `wt(x - x̂) ≤ c * wt(e)`. -/
@[expose] def IsApproxNoisySyndromeDecoder {F m n : Type*} [Ring F] [Fintype m] [Fintype n]
    [DecidableEq F] (H : Matrix m n F) (t_x t_e : ℕ) (c : ℝ) (D : (m → F) → (n → F)) : Prop :=
  ∀ (x : n → F) (e : m → F),
    hammingNorm x ≤ t_x → hammingNorm e ≤ t_e →
      (hammingNorm (x - D (H *ᵥ x + e)) : ℝ) ≤ c * (hammingNorm e : ℝ)

end DecoderSpecs

end Papers.arxiv_2510_07602

end
