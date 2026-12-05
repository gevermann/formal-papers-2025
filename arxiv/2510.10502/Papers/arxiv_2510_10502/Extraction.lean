module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10502.ElemUpdate
public import Papers.arxiv_2510_10502.SubmatrixProduct

import Mathlib.Tactic.Linarith

/-!
# Condensed Submatrix Extraction (Algorithm 1) and Sequential Bidiagonal Product Assembly

This module formalizes single-row/column deletion, Algorithm 1 (`extractSubmatrixBD`) for
submatrix condensed representation extraction, and sequential assembly of condensed bidiagonal
representations for rectangular bidiagonal factors and arbitrary-rank bidiagonal product chains
for Rong Huang and Jungong Xue (`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.BDRep.castDim`: dimension-equality transport on `BDRep`.
* `Papers.arxiv_2510_10502.deleteRowBD`, `Papers.arxiv_2510_10502.deleteColBD`,
  `Papers.arxiv_2510_10502.deleteRowsBD`, `Papers.arxiv_2510_10502.deleteColsBD`,
  `Papers.arxiv_2510_10502.extractSubmatrixBD`: subtraction-free row/column deletion and
  Algorithm 1 extracting $\mathcal{BD}(A(\alpha \mid \beta))$ from $\mathcal{BD}(A)$.
* `Papers.arxiv_2510_10502.leftMulFactorBD`, `Papers.arxiv_2510_10502.rightMulFactorBD`,
  `Papers.arxiv_2510_10502.BidiagProd.leftSplitBDRep`,
  `Papers.arxiv_2510_10502.BidiagProd.rightSplitBDRep`,
  `Papers.arxiv_2510_10502.BidiagProd.toBDRep`: sequential subtraction-free condensation of
  rectangular bidiagonal factors and arbitrary-rank bidiagonal product splits.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 3
  (`\label{hh2.1}`, lines 461–497) and Section 4.2 (lines 685–689).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

/-! ### 1. Dimension transport and single row/column deletion on `BDRep` -/

section SingleDeletion

/-- Reindex the dimensions of a `BDRep n m R` along dimension equalities `hn : n = n'` and
`hm : m = m'`. -/
@[expose] def BDRep.castDim {n m n' m' : ℕ} {R : Type*} (hn : n = n') (hm : m = m')
    (B : BDRep n m R) : BDRep n' m' R :=
  ⟨B.gBar.submatrix (Fin.cast hn.symm) (Fin.cast hm.symm),
   B.g.submatrix (Fin.cast hn.symm) (Fin.cast hm.symm)⟩

/-- Matrix evaluation identity for `BDRep.castDim`. -/
theorem BDRep.castDim_eval {n m n' m' : ℕ} {R : Type*} [Semiring R] (hn : n = n') (hm : m = m')
    (B : BDRep n m R) :
    (B.castDim hn hm).eval = B.eval.submatrix (Fin.cast hn.symm) (Fin.cast hm.symm) := by
  subst hn; subst hm; rfl

/-- Nonnegativity preservation of `BDRep.castDim`. -/
theorem BDRep.castDim_isNonneg {n m n' m' : ℕ} {R : Type*} [Zero R] [Preorder R]
    (hn : n = n') (hm : m = m') {B : BDRep n m R} (hB : B.IsNonneg) :
    (B.castDim hn hm).IsNonneg := by
  subst hn; subst hm; exact hB

/-- Unit-normalization preservation of `BDRep.castDim`. -/
theorem BDRep.castDim_isUnitNormalized {n m n' m' : ℕ} {R : Type*} [Zero R] [One R]
    (hn : n = n') (hm : m = m') {B : BDRep n m R} (hB : B.IsUnitNormalized) :
    (B.castDim hn hm).IsUnitNormalized := by
  subst hn; subst hm; exact hB

/-- Single-row deletion on `BDRep`: shifts rows above `r` upward by multiplying by the unit
superdiagonal shift `biupp n r (n - 1) 0 1` and downdating the last row. -/
def deleteRowBD {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (r : Fin n) (B : BDRep n m R) : BDRep (n - 1) m R :=
  (leftMulBiuppBD (r : ℕ) (n - 1) (fun _ ↦ 0) (fun _ ↦ 1) B).takeRows (n - 1) (Nat.sub_le n 1)

/-- Unit-normalization preservation of `deleteRowBD`. -/
theorem deleteRowBD_isUnitNormalized {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (r : Fin n) {B : BDRep n m R} (hB : B.IsUnitNormalized) :
    (deleteRowBD r B).IsUnitNormalized :=
  BDRep.takeRows_isUnitNormalized _ (Nat.sub_le n 1)
    (leftMulBiuppBD_isUnitNormalized _ _ _ _ hB)

/-- Nonnegativity preservation of `deleteRowBD`. -/
theorem deleteRowBD_isNonneg {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (r : Fin n) {B : BDRep n m R} (hB : B.IsNonneg) :
    (deleteRowBD r B).IsNonneg :=
  BDRep.takeRows_isNonneg _ (Nat.sub_le n 1)
    (leftMulBiuppBD_isNonneg _ _ (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ zero_le_one) hB)

/-- Matrix evaluation identity for `deleteRowBD`: `(deleteRowBD r B).eval = deleteRow r B.eval`. -/
theorem deleteRowBD_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (r : Fin n) {B : BDRep n m R} (hB : B.IsNonneg) :
    (deleteRowBD r B).eval = deleteRow r B.eval := by
  rw [deleteRowBD, BDRep.takeRows_eval,
    leftMulBiuppBD_eval _ _ (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ zero_le_one) hB]
  ext i j
  have hi : (i : ℕ) < n - 1 := i.2
  have hr : (r : ℕ) < n := r.2
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE (Nat.sub_le n 1) i)
    (fun k _ hk ↦ by
      have hne : (i : ℕ) ≠ (k : ℕ) := fun e ↦ hk (Fin.ext e.symm)
      rw [rectId_apply, ite_eq_right hne, zero_mul]) (by simp),
    rectId_apply, Fin.val_castLE, ite_eq_left rfl, one_mul, biupp_mul_apply, deleteRow_apply]
  simp only [Fin.val_castLE]
  have hi1 : (i : ℕ) + 1 < n := by omega
  rw [dite_eq_left hi1]
  by_cases hir : (i : ℕ) < (r : ℕ)
  · rw [ite_eq_right (show ¬ ((r : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < n - 1) by omega),
      ite_eq_right (show ¬ ((r : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < n - 1) by omega),
      one_mul, zero_mul, add_zero]
    exact congrArg (fun idx ↦ B.eval idx j) (Fin.ext (by dsimp; rw [ite_eq_left hir]))
  · rw [ite_eq_left (show (r : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < n - 1 from ⟨by omega, hi⟩),
      ite_eq_left (show (r : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < n - 1 from ⟨by omega, hi⟩),
      zero_mul, one_mul, zero_add]
    exact congrArg (fun idx ↦ B.eval idx j) (Fin.ext (by dsimp; rw [ite_eq_right hir]))

/-- Single-column deletion on `BDRep` via transpose duality. -/
def deleteColBD {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (c : Fin m) (B : BDRep n m R) : BDRep n (m - 1) R :=
  (deleteRowBD c B.transpose).transpose

/-- Unit-normalization preservation of `deleteColBD`. -/
theorem deleteColBD_isUnitNormalized {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (c : Fin m) {B : BDRep n m R} (hB : B.IsUnitNormalized) :
    (deleteColBD c B).IsUnitNormalized :=
  BDRep.isUnitNormalized_transpose_iff.mpr
    (deleteRowBD_isUnitNormalized c (BDRep.isUnitNormalized_transpose_iff.mpr hB))

/-- Nonnegativity preservation of `deleteColBD`. -/
theorem deleteColBD_isNonneg {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (c : Fin m) {B : BDRep n m R} (hB : B.IsNonneg) :
    (deleteColBD c B).IsNonneg :=
  BDRep.isNonneg_transpose_iff.mpr
    (deleteRowBD_isNonneg c (BDRep.isNonneg_transpose_iff.mpr hB))

/-- Matrix evaluation identity for `deleteColBD`: `(deleteColBD c B).eval = deleteCol c B.eval`. -/
theorem deleteColBD_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (c : Fin m) {B : BDRep n m R} (hB : B.IsNonneg) :
    (deleteColBD c B).eval = deleteCol c B.eval := by
  rw [deleteColBD, BDRep.transpose_eval, deleteRowBD_eval c (BDRep.isNonneg_transpose_iff.mpr hB),
    BDRep.transpose_eval, transpose_deleteRow, Matrix.transpose_transpose]

/-- Deleting any column `c` with `1 ≤ (c : ℕ)` preserves reduced `{1, 0}` subdiagonal pairs in
column `0` (`(j : ℕ) = 0`, `1 ≤ (i : ℕ)`). -/
theorem deleteColBD_firstCol_subdiag {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    {c : Fin m} (hc : 1 ≤ (c : ℕ)) {B : BDRep n m R}
    (hcol : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → 1 ≤ (i : ℕ) → B.gBar i j = 1 ∧ B.g i j = 0)
    (i : Fin n) (j : Fin (m - 1)) (hj : (j : ℕ) = 0) (hi : 1 ≤ (i : ℕ)) :
    (deleteColBD c B).gBar i j = 1 ∧ (deleteColBD c B).g i j = 0 := by
  have hlt : (⟨(j : ℕ), Nat.lt_of_lt_of_le j.2 (Nat.sub_le m 1)⟩ : Fin m).val < (c : ℕ) := by
    dsimp; omega
  obtain ⟨h1, h2⟩ := leftMulBiuppBD_row_eq_of_lt (c : ℕ) (m - 1) (fun _ ↦ 0) (fun _ ↦ 1)
    B.transpose hlt i
  obtain ⟨hb0, hg0⟩ := hcol i ⟨(j : ℕ), Nat.lt_of_lt_of_le j.2 (Nat.sub_le m 1)⟩ hj hi
  rw [BDRep.transpose_gBar, Matrix.transpose_apply] at h1
  rw [BDRep.transpose_g, Matrix.transpose_apply] at h2
  simp only [deleteColBD, deleteRowBD, BDRep.transpose_gBar, BDRep.transpose_g,
    Matrix.transpose_apply, BDRep.takeRows_gBar_apply, BDRep.takeRows_g_apply]
  refine ⟨h1.trans hb0, ?_⟩
  split_ifs <;> simp [h2.trans hg0]

/-- Definitional expansion of `deleteRowBD`. -/
theorem deleteRowBD_def {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (r : Fin n) (B : BDRep n m R) :
    deleteRowBD r B =
      (leftMulBiuppBD (r : ℕ) (n - 1) (fun _ ↦ 0) (fun _ ↦ 1) B).takeRows (n - 1)
        (Nat.sub_le n 1) := by rfl

/-- Definitional expansion of `deleteColBD`. -/
theorem deleteColBD_def {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (c : Fin m) (B : BDRep n m R) :
    deleteColBD c B = (deleteRowBD c B.transpose).transpose := by rfl

/-- Deleting any row `r : Fin n` preserves reduced `{1, 0}` subdiagonal pairs in column `0`
(`(j : ℕ) = 0`, `1 ≤ (i : ℕ)`). -/
theorem deleteRowBD_firstCol_subdiag {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (r : Fin n) {B : BDRep n m R}
    (hcol : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → 1 ≤ (i : ℕ) →
      B.gBar i j = 1 ∧ B.g i j = 0)
    (i : Fin (n - 1)) (j : Fin m) (hj : (j : ℕ) = 0) (hi : 1 ≤ (i : ℕ)) :
    (deleteRowBD r B).gBar i j = 1 ∧ (deleteRowBD r B).g i j = 0 := by
  obtain ⟨h1, h2⟩ := leftMulBiuppBD_firstCol_subdiag (r : ℕ) (n - 1) (fun _ ↦ 0) (fun _ ↦ 1) hcol
    ⟨(i : ℕ), Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ j hj hi
  simp only [deleteRowBD, BDRep.takeRows_gBar_apply, BDRep.takeRows_g_apply]
  refine ⟨h1, ?_⟩
  split_ifs <;> simp [h2]

/-- If all first-column `gBar` entries at rows `(r : ℕ) + 2 ≤ (i : ℕ)` equal `1`, then
`(deleteRowBD r B).gBar i j = 1` for all `(r : ℕ) + 1 ≤ (i : ℕ)` and `(j : ℕ) = 0`. -/
theorem deleteRowBD_firstCol_tail {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (r : Fin n) {B : BDRep n m R}
    (htail : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → (r : ℕ) + 2 ≤ (i : ℕ) → B.gBar i j = 1)
    (i : Fin (n - 1)) (j : Fin m) (hj : (j : ℕ) = 0) (hi : (r : ℕ) + 1 ≤ (i : ℕ)) :
    (deleteRowBD r B).gBar i j = 1 := by
  dsimp [deleteRowBD]
  exact leftMulBiuppBD_zero_one_firstCol_tail (r : ℕ) (n - 1)
    (by have := i.2; omega) htail
    ⟨i, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ j hj hi

/-- If all first-row `gBar` entries at columns `(c : ℕ) + 2 ≤ (j : ℕ)` equal `1`, then
`(deleteColBD c B).gBar i j = 1` for all `(c : ℕ) + 1 ≤ (j : ℕ)` and `(i : ℕ) = 0`. -/
theorem deleteColBD_firstRow_tail {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (c : Fin m) {B : BDRep n m R}
    (htail : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = 0 → (c : ℕ) + 2 ≤ (j : ℕ) → B.gBar i j = 1)
    (i : Fin n) (j : Fin (m - 1)) (hi : (i : ℕ) = 0) (hj : (c : ℕ) + 1 ≤ (j : ℕ)) :
    (deleteColBD c B).gBar i j = 1 := by
  dsimp [deleteColBD]
  exact deleteRowBD_firstCol_tail c (fun a b ha hb ↦ htail b a ha hb) j i hi hj

end SingleDeletion

/-! ### 2. Algorithm 1: Condensed submatrix extraction `extractSubmatrixBD` -/

section SubmatrixExtraction

/-- Sequential deletion of the rows indexed by `α : Fin k ↪o Fin n` from `B : BDRep n m R`,
deleting from the largest index `α (Fin.last ...)` down to `α 0`. -/
def deleteRowsBD {m : ℕ} {R : Type*} [Field R] [DecidableEq R] :
    ∀ {k n : ℕ} (_α : Fin k ↪o Fin n), BDRep n m R → BDRep (n - k) m R
  | 0, _, _, B => B
  | k + 1, n, α, B =>
    (deleteRowsBD (initOrderEmb α) (deleteRowBD (α (Fin.last k)) B)).castDim (by omega) rfl

/-- Unit-normalization preservation of `deleteRowsBD`. -/
theorem deleteRowsBD_isUnitNormalized {m : ℕ} {R : Type*} [Field R] [DecidableEq R] :
    ∀ {k n : ℕ} (α : Fin k ↪o Fin n) {B : BDRep n m R}, B.IsUnitNormalized →
      (deleteRowsBD α B).IsUnitNormalized
  | 0, _, _, _, hB => hB
  | k + 1, _, α, _, hB =>
    BDRep.castDim_isUnitNormalized (by omega) rfl
      (deleteRowsBD_isUnitNormalized (initOrderEmb α)
        (deleteRowBD_isUnitNormalized (α (Fin.last k)) hB))

/-- Nonnegativity preservation of `deleteRowsBD`. -/
theorem deleteRowsBD_isNonneg {m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∀ {k n : ℕ} (α : Fin k ↪o Fin n) {B : BDRep n m R}, B.IsNonneg → (deleteRowsBD α B).IsNonneg
  | 0, _, _, _, hB => hB
  | k + 1, _, α, _, hB =>
    BDRep.castDim_isNonneg (by omega) rfl
      (deleteRowsBD_isNonneg (initOrderEmb α) (deleteRowBD_isNonneg (α (Fin.last k)) hB))

/-- Matrix evaluation identity for `deleteRowsBD`:
`(deleteRowsBD α B).eval = deleteRows α B.eval`. -/
theorem deleteRowsBD_eval {m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∀ {k n : ℕ} (α : Fin k ↪o Fin n) {B : BDRep n m R}, B.IsNonneg →
      (deleteRowsBD α B).eval = deleteRows α B.eval
  | 0, _, α, B, _ => by rw [deleteRowsBD, deleteRows_zero]
  | k + 1, _, α, B, hB => by
    rw [deleteRowsBD, BDRep.castDim_eval,
      deleteRowsBD_eval (initOrderEmb α) (deleteRowBD_isNonneg (α (Fin.last k)) hB),
      deleteRowBD_eval (α (Fin.last k)) hB, deleteRows_succ_eq α B.eval]
    rfl

/-- Sequential deletion of the columns indexed by `β : Fin l ↪o Fin m` from `B : BDRep n m R` via
transpose duality. -/
def deleteColsBD {l n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (β : Fin l ↪o Fin m) (B : BDRep n m R) : BDRep n (m - l) R :=
  (deleteRowsBD β B.transpose).transpose

/-- Unit-normalization preservation of `deleteColsBD`. -/
theorem deleteColsBD_isUnitNormalized {l n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (β : Fin l ↪o Fin m) {B : BDRep n m R} (hB : B.IsUnitNormalized) :
    (deleteColsBD β B).IsUnitNormalized :=
  BDRep.isUnitNormalized_transpose_iff.mpr
    (deleteRowsBD_isUnitNormalized β (BDRep.isUnitNormalized_transpose_iff.mpr hB))

/-- Nonnegativity preservation of `deleteColsBD`. -/
theorem deleteColsBD_isNonneg {l n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (β : Fin l ↪o Fin m) {B : BDRep n m R} (hB : B.IsNonneg) :
    (deleteColsBD β B).IsNonneg :=
  BDRep.isNonneg_transpose_iff.mpr
    (deleteRowsBD_isNonneg β (BDRep.isNonneg_transpose_iff.mpr hB))

/-- Matrix evaluation identity for `deleteColsBD`:
`(deleteColsBD β B).eval = deleteCols β B.eval`. -/
theorem deleteColsBD_eval {l n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (β : Fin l ↪o Fin m) {B : BDRep n m R} (hB : B.IsNonneg) :
    (deleteColsBD β B).eval = deleteCols β B.eval := by
  rw [deleteColsBD, BDRep.transpose_eval, deleteRowsBD_eval β (BDRep.isNonneg_transpose_iff.mpr hB),
    BDRep.transpose_eval, transpose_deleteRows, Matrix.transpose_transpose]

/-- Algorithm 1: subtraction-free extraction of the condensed bidiagonal representation
$\mathcal{BD}(A(\alpha \mid \beta))$ from $\mathcal{BD}(A)$ by deleting rows $\alpha$ and columns
$\beta$ sequentially in descending index order. -/
def extractSubmatrixBD {k l n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (α : Fin k ↪o Fin n) (β : Fin l ↪o Fin m) (B : BDRep n m R) : BDRep (n - k) (m - l) R :=
  deleteColsBD β (deleteRowsBD α B)

/-- Unit-normalization preservation of `extractSubmatrixBD`. -/
theorem extractSubmatrixBD_isUnitNormalized {k l n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (α : Fin k ↪o Fin n) (β : Fin l ↪o Fin m) {B : BDRep n m R} (hB : B.IsUnitNormalized) :
    (extractSubmatrixBD α β B).IsUnitNormalized :=
  deleteColsBD_isUnitNormalized β (deleteRowsBD_isUnitNormalized α hB)

/-- Nonnegativity preservation of `extractSubmatrixBD`. -/
theorem extractSubmatrixBD_isNonneg {k l n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (α : Fin k ↪o Fin n) (β : Fin l ↪o Fin m) {B : BDRep n m R} (hB : B.IsNonneg) :
    (extractSubmatrixBD α β B).IsNonneg :=
  deleteColsBD_isNonneg β (deleteRowsBD_isNonneg α hB)

/-- Matrix evaluation identity for Algorithm 1 (`extractSubmatrixBD`):
`(extractSubmatrixBD α β B).eval = deleteSubmatrix α β B.eval`. -/
theorem extractSubmatrixBD_eval {k l n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (α : Fin k ↪o Fin n) (β : Fin l ↪o Fin m) {B : BDRep n m R} (hB : B.IsNonneg) :
    (extractSubmatrixBD α β B).eval = deleteSubmatrix α β B.eval := by
  rw [extractSubmatrixBD, deleteColsBD_eval β (deleteRowsBD_isNonneg α hB),
    deleteRowsBD_eval α hB, deleteSubmatrix_eq_deleteCols_deleteRows]

end SubmatrixExtraction

/-! ### 3. Sequential rectangular bidiagonal factor updates and `BidiagProd` assembly -/

section SequentialAssembly

private def transposeFactorPriv {n m : ℕ} {R : Type*} (F : BidiagFactor n m R) :
    BidiagFactor m n R :=
  ⟨!F.isUpper, F.firstIdx, F.endIdx, F.barVal, F.offVal⟩

private theorem transposeFactorPriv_eval {n m : ℕ} {R : Type*} [CommSemiring R]
    (F : BidiagFactor n m R) : (transposeFactorPriv F).eval = F.evalᵀ := by
  cases h : F.isUpper <;>
    simp [transposeFactorPriv, BidiagFactor.eval_def, h, Matrix.transpose_mul]

private theorem transposeFactorPriv_isNonneg {n m : ℕ} {R : Type*} [Zero R] [Preorder R]
    {F : BidiagFactor n m R} (hF : F.IsNonneg) : (transposeFactorPriv F).IsNonneg := hF

/-- Subtraction-free left-multiplication of `B : BDRep n₂ m R` by a rectangular bidiagonal factor
`F : BidiagFactor n₁ n₂ R`. -/
def leftMulFactorBD {n₁ n₂ m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (F : BidiagFactor n₁ n₂ R) (B : BDRep n₂ m R) : BDRep n₁ m R :=
  if F.isUpper then
    (leftMulBiuppBD F.firstIdx F.endIdx F.barVal F.offVal B).resizeRows n₁
  else
    leftMulBilowBD F.firstIdx F.endIdx F.barVal F.offVal (B.resizeRows n₁)

/-- Unit-normalization preservation of `leftMulFactorBD`. -/
theorem leftMulFactorBD_isUnitNormalized {n₁ n₂ m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (F : BidiagFactor n₁ n₂ R) {B : BDRep n₂ m R} (hB : B.IsUnitNormalized) :
    (leftMulFactorBD F B).IsUnitNormalized := by
  dsimp [leftMulFactorBD]; split_ifs
  · exact BDRep.resizeRows_isUnitNormalized n₁ (leftMulBiuppBD_isUnitNormalized _ _ _ _ hB)
  · exact leftMulBilowBD_isUnitNormalized _ _ _ _ (BDRep.resizeRows_isUnitNormalized n₁ hB)

/-- Nonnegativity preservation of `leftMulFactorBD`. -/
theorem leftMulFactorBD_isNonneg {n₁ n₂ m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {F : BidiagFactor n₁ n₂ R} (hF : F.IsNonneg) {B : BDRep n₂ m R} (hB : B.IsNonneg) :
    (leftMulFactorBD F B).IsNonneg := by
  dsimp [leftMulFactorBD]; split_ifs
  · exact BDRep.resizeRows_isNonneg n₁ (leftMulBiuppBD_isNonneg _ _ hF.1 hF.2 hB)
  · exact leftMulBilowBD_isNonneg _ _ hF.1 hF.2 (BDRep.resizeRows_isNonneg n₁ hB)

/-- Matrix evaluation identity for `leftMulFactorBD`:
`(leftMulFactorBD F B).eval = F.eval * B.eval`. -/
theorem leftMulFactorBD_eval {n₁ n₂ m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {F : BidiagFactor n₁ n₂ R} (hF : F.IsNonneg) {B : BDRep n₂ m R} (hB : B.IsNonneg) :
    (leftMulFactorBD F B).eval = F.eval * B.eval := by
  dsimp [leftMulFactorBD]; rw [BidiagFactor.eval_def]; split_ifs
  · rw [BDRep.resizeRows_eval, leftMulBiuppBD_eval _ _ hF.1 hF.2 hB, Matrix.mul_assoc]
  · rw [leftMulBilowBD_eval _ _ hF.1 hF.2 (BDRep.resizeRows_isNonneg n₁ hB),
      BDRep.resizeRows_eval, Matrix.mul_assoc]

/-- Subtraction-free right-multiplication of `B : BDRep n m₁ R` by a rectangular bidiagonal factor
`F : BidiagFactor m₁ m₂ R` via transpose duality. -/
def rightMulFactorBD {n m₁ m₂ : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (B : BDRep n m₁ R) (F : BidiagFactor m₁ m₂ R) : BDRep n m₂ R :=
  (leftMulFactorBD (transposeFactorPriv F) B.transpose).transpose

/-- Unit-normalization preservation of `rightMulFactorBD`. -/
theorem rightMulFactorBD_isUnitNormalized {n m₁ m₂ : ℕ} {R : Type*} [Field R] [DecidableEq R]
    {B : BDRep n m₁ R} (hB : B.IsUnitNormalized) (F : BidiagFactor m₁ m₂ R) :
    (rightMulFactorBD B F).IsUnitNormalized :=
  BDRep.isUnitNormalized_transpose_iff.mpr
    (leftMulFactorBD_isUnitNormalized _ (BDRep.isUnitNormalized_transpose_iff.mpr hB))

/-- Nonnegativity preservation of `rightMulFactorBD`. -/
theorem rightMulFactorBD_isNonneg {n m₁ m₂ : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {B : BDRep n m₁ R} (hB : B.IsNonneg) {F : BidiagFactor m₁ m₂ R} (hF : F.IsNonneg) :
    (rightMulFactorBD B F).IsNonneg :=
  BDRep.isNonneg_transpose_iff.mpr
    (leftMulFactorBD_isNonneg (transposeFactorPriv_isNonneg hF)
      (BDRep.isNonneg_transpose_iff.mpr hB))

/-- Matrix evaluation identity for `rightMulFactorBD`:
`(rightMulFactorBD B F).eval = B.eval * F.eval`. -/
theorem rightMulFactorBD_eval {n m₁ m₂ : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {B : BDRep n m₁ R} (hB : B.IsNonneg) {F : BidiagFactor m₁ m₂ R} (hF : F.IsNonneg) :
    (rightMulFactorBD B F).eval = B.eval * F.eval := by
  rw [rightMulFactorBD, BDRep.transpose_eval,
    leftMulFactorBD_eval (transposeFactorPriv_isNonneg hF) (BDRep.isNonneg_transpose_iff.mpr hB),
    transposeFactorPriv_eval, BDRep.transpose_eval, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose]

private def leftRangeBDRep {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Field R] [DecidableEq R]
    (P : BidiagProd K dims R) (T : ℕ) : ∀ (a : ℕ), a ≤ T → BDRep (dims a) (dims T) R
  | a, ha =>
    if h : a < T then
      leftMulFactorBD (P.factors a) (leftRangeBDRep P T (a + 1) h)
    else
      (BDRep.identity (dims T) R).castDim (congrArg dims (by omega)) rfl
termination_by a => T - a

private theorem leftRangeBDRep_unit {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Field R] [DecidableEq R]
    (P : BidiagProd K dims R) (T : ℕ) :
    ∀ (a : ℕ) (ha : a ≤ T), (leftRangeBDRep P T a ha).IsUnitNormalized
  | a, ha => by
    rw [leftRangeBDRep]
    split_ifs with h
    · exact leftMulFactorBD_isUnitNormalized _ (leftRangeBDRep_unit P T (a + 1) h)
    · exact BDRep.castDim_isUnitNormalized (congrArg dims (by omega)) rfl fun _ _ _ ↦ Or.inr rfl
termination_by a => T - a

private theorem leftRangeBDRep_spec {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (P : BidiagProd K dims R) {T : ℕ} (hT : T ≤ K) (hP : P.IsNonneg) :
    ∀ (a : ℕ) (ha : a ≤ T),
      (leftRangeBDRep P T a ha).IsNonneg ∧
        (leftRangeBDRep P T a ha).eval =
          chainMatProd dims (fun k ↦ (P.factors k).eval) a T ha
  | a, ha => by
    rw [leftRangeBDRep]
    split_ifs with h
    · obtain ⟨hr_nn, hr_ev⟩ := leftRangeBDRep_spec P hT hP (a + 1) h
      have hFa : (P.factors a).IsNonneg := hP a (lt_of_lt_of_le h hT)
      refine ⟨leftMulFactorBD_isNonneg hFa hr_nn, ?_⟩
      rw [leftMulFactorBD_eval hFa hr_nn, hr_ev, chainMatProd_succ_left _ _ h]
    · have haT : a = T := by omega
      subst haT
      refine ⟨BDRep.castDim_isNonneg rfl rfl (BDRep.isNonneg_identity (dims a) R).1, ?_⟩
      rw [BDRep.castDim_eval, BDRep.identity_eval, chainMatProd_self]
      rfl
termination_by a => T - a

/-- Condensed bidiagonal representation of the left split factor $A_2 = B_1 \cdots B_T$,
accumulated from `BDRep.identity (dims T) R` via left factor updates from `k = T - 1` down to `0`
so every intermediate representation has column width `dims T`. -/
def BidiagProd.leftSplitBDRep {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Field R] [DecidableEq R]
    (P : BidiagProd K dims R) (T : ℕ) : BDRep (dims 0) (dims T) R :=
  leftRangeBDRep P T 0 (Nat.zero_le T)

/-- Unit-normalization preservation of `BidiagProd.leftSplitBDRep`. -/
theorem BidiagProd.leftSplitBDRep_isUnitNormalized {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    [Field R] [DecidableEq R] (P : BidiagProd K dims R) (T : ℕ) :
    (P.leftSplitBDRep T).IsUnitNormalized :=
  leftRangeBDRep_unit P T 0 (Nat.zero_le T)

/-- Nonnegativity preservation of `BidiagProd.leftSplitBDRep`. -/
theorem BidiagProd.leftSplitBDRep_isNonneg {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : BidiagProd K dims R} {T : ℕ} (hT : T ≤ K) (hP : P.IsNonneg) :
    (P.leftSplitBDRep T).IsNonneg :=
  (leftRangeBDRep_spec P hT hP 0 (Nat.zero_le T)).1

/-- Matrix evaluation identity for `BidiagProd.leftSplitBDRep`:
`(P.leftSplitBDRep T).eval = P.leftSplit T`. -/
theorem BidiagProd.leftSplitBDRep_eval {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : BidiagProd K dims R} {T : ℕ} (hT : T ≤ K) (hP : P.IsNonneg) :
    (P.leftSplitBDRep T).eval = P.leftSplit T :=
  (leftRangeBDRep_spec P hT hP 0 (Nat.zero_le T)).2

private def rightRangeBDRep {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Field R] [DecidableEq R]
    (P : BidiagProd K dims R) (T : ℕ) : ∀ (b : ℕ), T ≤ b → BDRep (dims T) (dims b) R
  | 0, hT0 => (BDRep.identity (dims T) R).castDim rfl (congrArg dims (by omega))
  | b + 1, hTb =>
    if h : T ≤ b then
      rightMulFactorBD (rightRangeBDRep P T b h) (P.factors b)
    else
      (BDRep.identity (dims T) R).castDim rfl (congrArg dims (by omega))

private theorem rightRangeBDRep_unit {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Field R] [DecidableEq R]
    (P : BidiagProd K dims R) (T : ℕ) :
    ∀ (b : ℕ) (hTb : T ≤ b), (rightRangeBDRep P T b hTb).IsUnitNormalized
  | 0, hT0 =>
    BDRep.castDim_isUnitNormalized rfl (congrArg dims (by omega)) fun _ _ _ ↦ Or.inr rfl
  | b + 1, hTb => by
    dsimp [rightRangeBDRep]; split_ifs with h
    · exact rightMulFactorBD_isUnitNormalized (rightRangeBDRep_unit P T b h) _
    · exact BDRep.castDim_isUnitNormalized rfl (congrArg dims (by omega)) fun _ _ _ ↦ Or.inr rfl

private theorem rightRangeBDRep_spec {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (P : BidiagProd K dims R) (T : ℕ) (hP : P.IsNonneg) :
    ∀ (b : ℕ) (hTb : T ≤ b), b ≤ K →
      (rightRangeBDRep P T b hTb).IsNonneg ∧
        (rightRangeBDRep P T b hTb).eval =
          chainMatProd dims (fun k ↦ (P.factors k).eval) T b hTb
  | 0, hT0, _ => by
    have hT : T = 0 := Nat.eq_zero_of_le_zero hT0
    subst hT
    refine ⟨BDRep.castDim_isNonneg rfl rfl (BDRep.isNonneg_identity (dims 0) R).1, ?_⟩
    rw [rightRangeBDRep, BDRep.castDim_eval, BDRep.identity_eval, chainMatProd_self]
    rfl
  | b + 1, hTb, hbK => by
    dsimp [rightRangeBDRep]; split_ifs with h
    · obtain ⟨hr_nn, hr_ev⟩ := rightRangeBDRep_spec P T hP b h (Nat.le_of_succ_le hbK)
      have hFb : (P.factors b).IsNonneg := hP b (Nat.lt_of_succ_le hbK)
      refine ⟨rightMulFactorBD_isNonneg hr_nn hFb, ?_⟩
      rw [rightMulFactorBD_eval hr_nn hFb, hr_ev, chainMatProd_succ_right _ _ h]
    · have hTeq : T = b + 1 := by omega
      subst hTeq
      refine ⟨BDRep.castDim_isNonneg rfl rfl (BDRep.isNonneg_identity (dims (b + 1)) R).1, ?_⟩
      rw [BDRep.castDim_eval, BDRep.identity_eval, chainMatProd_self]
      rfl

/-- Condensed bidiagonal representation of the right split factor $A_1 = B_{T+1} \cdots B_K$,
accumulated from `BDRep.identity (dims T) R` via right factor updates from `k = T` up to `K - 1`
so every intermediate representation has row height `dims T`. -/
def BidiagProd.rightSplitBDRep {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Field R] [DecidableEq R]
    (P : BidiagProd K dims R) (T : ℕ) (hT : T ≤ K) : BDRep (dims T) (dims K) R :=
  rightRangeBDRep P T K hT

/-- Unit-normalization preservation of `BidiagProd.rightSplitBDRep`. -/
theorem BidiagProd.rightSplitBDRep_isUnitNormalized {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    [Field R] [DecidableEq R] (P : BidiagProd K dims R) (T : ℕ) (hT : T ≤ K) :
    (P.rightSplitBDRep T hT).IsUnitNormalized :=
  rightRangeBDRep_unit P T K hT

/-- Nonnegativity preservation of `BidiagProd.rightSplitBDRep`. -/
theorem BidiagProd.rightSplitBDRep_isNonneg {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : BidiagProd K dims R} {T : ℕ} (hT : T ≤ K) (hP : P.IsNonneg) :
    (P.rightSplitBDRep T hT).IsNonneg :=
  (rightRangeBDRep_spec P T hP K hT le_rfl).1

/-- Matrix evaluation identity for `BidiagProd.rightSplitBDRep`:
`(P.rightSplitBDRep T hT).eval = P.rightSplit T hT`. -/
theorem BidiagProd.rightSplitBDRep_eval {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : BidiagProd K dims R} {T : ℕ} (hT : T ≤ K) (hP : P.IsNonneg) :
    (P.rightSplitBDRep T hT).eval = P.rightSplit T hT :=
  (rightRangeBDRep_spec P T hP K hT le_rfl).2

/-- Condensed bidiagonal representation of an arbitrary-rank bidiagonal product `P`, dispatching to
`leftSplitBDRep K` when `dims K ≤ dims 0` (tall/square) and `rightSplitBDRep 0` otherwise (wide)
so every intermediate update operates along `min (dims 0) (dims K)`. -/
def BidiagProd.toBDRep {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Field R] [DecidableEq R]
    (P : BidiagProd K dims R) : BDRep (dims 0) (dims K) R :=
  if dims K ≤ dims 0 then P.leftSplitBDRep K else P.rightSplitBDRep 0 (Nat.zero_le K)

/-- Unit-normalization preservation of `BidiagProd.toBDRep`. -/
theorem BidiagProd.toBDRep_isUnitNormalized {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    [Field R] [DecidableEq R] (P : BidiagProd K dims R) :
    P.toBDRep.IsUnitNormalized := by
  dsimp [BidiagProd.toBDRep]; split_ifs
  exacts [P.leftSplitBDRep_isUnitNormalized K, P.rightSplitBDRep_isUnitNormalized 0 (Nat.zero_le K)]

/-- Nonnegativity preservation of `BidiagProd.toBDRep`. -/
theorem BidiagProd.toBDRep_isNonneg {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : BidiagProd K dims R} (hP : P.IsNonneg) : P.toBDRep.IsNonneg := by
  dsimp [BidiagProd.toBDRep]; split_ifs
  exacts [P.leftSplitBDRep_isNonneg le_rfl hP, P.rightSplitBDRep_isNonneg (Nat.zero_le K) hP]

/-- Matrix evaluation identity for `BidiagProd.toBDRep`: `P.toBDRep.eval = P.eval`. -/
theorem BidiagProd.toBDRep_eval {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : BidiagProd K dims R} (hP : P.IsNonneg) : P.toBDRep.eval = P.eval := by
  dsimp [BidiagProd.toBDRep]; split_ifs
  · exact P.leftSplitBDRep_eval le_rfl hP
  · exact P.rightSplitBDRep_eval (Nat.zero_le K) hP

end SequentialAssembly

end Papers.arxiv_2510_10502
