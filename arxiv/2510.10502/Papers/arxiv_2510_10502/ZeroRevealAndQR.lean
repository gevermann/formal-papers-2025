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

public import Papers.arxiv_2510_10502.Extraction
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Row and Zero-Column Revelation, First-Column/Row Elimination, and Factor Absorption

This module formalizes the square shift-deletion identity, cyclic-shift orthogonal permutations,
block-diagonal orthogonal embeddings, zero-row and zero-column revelation on condensed bidiagonal
representations, and subtraction-free first-column and first-row bidiagonal elimination with
inverse-factor absorption across two-factor splits for Rong Huang and Jungong Xue
(`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.squareRowShift`, `Papers.arxiv_2510_10502.squareColShift`,
  `Papers.arxiv_2510_10502.cycleToEndPerm`, `Papers.arxiv_2510_10502.embedSubblockOrthog`,
  `Papers.arxiv_2510_10502.embedTopLeftOrthog`: square bidiagonal shift-deletion matrices,
  cyclic-shift permutation matrices moving a zero row/column to the end, and orthogonal subblock
  embeddings.
* `Papers.arxiv_2510_10502.BDRep.eval_row_eq_zero_of_gBar_firstCol_eq_zero`,
  `Papers.arxiv_2510_10502.BDRep.eval_col_eq_zero_of_gBar_firstRow_eq_zero`,
  `Papers.arxiv_2510_10502.innerProduct_deleteCol_deleteRow_eq`: zero-row and zero-column
  revelation from vanishing off-diagonal bar entries and rank-one index deletion in matrix products.
* `Papers.arxiv_2510_10502.BDRep.zeroFirstCol`,
  `Papers.arxiv_2510_10502.BDRep.zeroFirstRowFrom`,
  `Papers.arxiv_2510_10502.absorbColElimRightBD`,
  `Papers.arxiv_2510_10502.absorbRowElimLeftBD`: first-column and first-row elimination on
  `BDRep` and subtraction-free inverse-factor absorption across two-factor splits.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 3
  (`\label{hh2.1}`, lines 461–470), Section 4 (`\label{p1}`, lines 505–519), Section 4.1
  (lines 546–598), and Section 4.2 (`\label{def1}`, lines 700–723).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

/-! ### 1. Square shift-deletion identity and cyclic-shift orthogonal permutations -/

section ShiftAndPerm

/-- Square `n × n` upper bidiagonal row-shift matrix $\mathbf{biupp}(\{0, 1\}_{i = r}^{n - 1})$. -/
def squareRowShift (n : ℕ) (r : Fin n) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  biupp n (r : ℕ) n (fun _ ↦ 0) (fun _ ↦ 1)
/-- Definitional expansion of `squareRowShift`. -/
theorem squareRowShift_def (n : ℕ) (r : Fin n) (R : Type*) [Zero R] [One R] :
    squareRowShift n r R = biupp n (r : ℕ) n (fun _ ↦ 0) (fun _ ↦ 1) := by rfl
/-- Square `m × m` lower bidiagonal column-shift matrix. -/
def squareColShift (m : ℕ) (c : Fin m) (R : Type*) [Zero R] [One R] : Matrix (Fin m) (Fin m) R :=
  bilow m (c : ℕ) m (fun _ ↦ 0) (fun _ ↦ 1)
/-- Definitional expansion of `squareColShift`. -/
theorem squareColShift_def (m : ℕ) (c : Fin m) (R : Type*) [Zero R] [One R] :
    squareColShift m c R = bilow m (c : ℕ) m (fun _ ↦ 0) (fun _ ↦ 1) := by rfl
@[simp] theorem transpose_squareRowShift (n : ℕ) (r : Fin n) (R : Type*) [Zero R] [One R] :
    (squareRowShift n r R)ᵀ = squareColShift n r R := transpose_biupp n (r : ℕ) n _ _
@[simp] theorem transpose_squareColShift (m : ℕ) (c : Fin m) (R : Type*) [Zero R] [One R] :
    (squareColShift m c R)ᵀ = squareRowShift m c R := transpose_bilow m (c : ℕ) m _ _
/-- Entrywise action of `squareRowShift n r R * A`: top `n - 1` rows equal `deleteRow r A` and
row `n - 1` vanishes. -/
theorem squareRowShift_mul_apply {n m : ℕ} (r : Fin n) {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin n) (Fin m) R) (i : Fin n) (j : Fin m) :
    (squareRowShift n r R * A) i j =
      if hi : (i : ℕ) < n - 1 then deleteRow r A ⟨i, hi⟩ j else 0 := by
  rw [squareRowShift_def, biupp_mul_apply]; have hi_lt := i.2; have hr_lt := r.2
  by_cases hi : (i : ℕ) < n - 1
  · have hi1 : (i : ℕ) + 1 < n := by omega
    rw [dite_eq_left hi, dite_eq_left hi1, deleteRow_apply]
    by_cases hir : (i : ℕ) < (r : ℕ)
    · have hnot : ¬ ((r : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < n) := by omega
      rw [ite_eq_right hnot, ite_eq_right hnot, one_mul, zero_mul, add_zero]
      exact congrArg (fun idx ↦ A idx j) (Fin.ext (by dsimp; rw [ite_eq_left hir]))
    · have hmem : (r : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < n := ⟨by omega, hi_lt⟩
      rw [ite_eq_left hmem, ite_eq_left hmem, zero_mul, one_mul, zero_add]
      exact congrArg (fun idx ↦ A idx j) (Fin.ext (by dsimp; rw [ite_eq_right hir]))
  · rw [dite_eq_right hi, dite_eq_right (by omega), ite_eq_left ⟨by omega, hi_lt⟩, zero_mul,
      add_zero]
/-- Truncating the top `n - 1` rows of `squareRowShift n r R * A` recovers `deleteRow r A`. -/
theorem rectId_mul_squareRowShift_mul {n m : ℕ} (r : Fin n) {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin n) (Fin m) R) :
    rectId (n - 1) n R * (squareRowShift n r R * A) = deleteRow r A := by
  rw [rectId_mul_of_le (Nat.sub_le n 1)]; ext i j
  rw [submatrix_apply, id_eq, squareRowShift_mul_apply]
  simp only [Fin.val_castLE]; exact dite_eq_left i.2
/-- Entrywise action of `A * squareColShift m c R`: left `m - 1` columns equal `deleteCol c A` and
column `m - 1` vanishes. -/
theorem mul_squareColShift_apply {n m : ℕ} (c : Fin m) {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin n) (Fin m) R) (i : Fin n) (j : Fin m) :
    (A * squareColShift m c R) i j =
      if hj : (j : ℕ) < m - 1 then deleteCol c A i ⟨j, hj⟩ else 0 := by
  rw [squareColShift_def, Matrix.mul_apply]; have hj_lt := j.2; have hc_lt := c.2
  by_cases hj : (j : ℕ) < m - 1
  · rw [dite_eq_left hj, deleteCol_apply]
    let k₀ : Fin m := ⟨if (j : ℕ) < (c : ℕ) then (j : ℕ) else (j : ℕ) + 1, by split_ifs <;> omega⟩
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_) (by simp)]
    · have hk0 : bilow m (c : ℕ) m (fun _ ↦ (0 : R)) (fun _ ↦ 1) k₀ j = 1 := by
        rw [bilow_apply]; dsimp only [k₀]; split_ifs <;> first | rfl | omega
      rw [hk0, mul_one]
    · have hne : (k : ℕ) ≠ (k₀ : ℕ) := fun e ↦ hk (Fin.ext e)
      have h0 : bilow m (c : ℕ) m (fun _ ↦ (0 : R)) (fun _ ↦ 1) k j = 0 := by
        rw [bilow_apply]; dsimp only [k₀] at hne; split_ifs at hne ⊢ <;> first | rfl | omega
      rw [h0, mul_zero]
  · rw [dite_eq_right hj]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h0 : bilow m (c : ℕ) m (fun _ ↦ (0 : R)) (fun _ ↦ 1) k j = 0 := by
      rw [bilow_apply]; have := k.2; split_ifs <;> first | rfl | omega
    rw [h0, mul_zero]
/-- Truncating the first `m - 1` columns of `A * squareColShift m c R` recovers `deleteCol c A`. -/
theorem mul_squareColShift_mul_rectId {n m : ℕ} (c : Fin m) {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin n) (Fin m) R) :
    (A * squareColShift m c R) * rectId m (m - 1) R = deleteCol c A := by
  rw [mul_rectId_of_le (Nat.sub_le m 1)]; ext i j
  rw [submatrix_apply, id_eq, mul_squareColShift_apply]
  simp only [Fin.val_castLE]; exact dite_eq_left j.2
private def cycleToEndEquiv (n : ℕ) (p : Fin n) : Fin n ≃ Fin n where
  toFun j := if (j : ℕ) < (p : ℕ) then j else if hj : (j : ℕ) + 1 < n then ⟨(j : ℕ) + 1, hj⟩ else p
  invFun i :=
    if (i : ℕ) < (p : ℕ) then i
    else if i = p then ⟨n - 1, by have := p.2; omega⟩
    else ⟨(i : ℕ) - 1, by have := i.2; omega⟩
  left_inv j := by
    have := j.2; have := p.2
    by_cases h1 : (j : ℕ) < (p : ℕ); · simp [h1]
    by_cases h2 : (j : ℕ) + 1 < n
    · have h3 : ¬ ((j : ℕ) + 1 < (p : ℕ)) := by omega
      have h4 : (⟨(j : ℕ) + 1, h2⟩ : Fin n) ≠ p := fun e ↦ by
        have := congrArg Fin.val e; dsimp at this; omega
      simp [h1, h2, h3, h4]
    · dsimp only
      rw [ite_eq_right h1, dite_eq_right h2, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      exact Fin.ext (by dsimp; omega)
  right_inv i := by
    have := i.2; have := p.2
    by_cases h1 : (i : ℕ) < (p : ℕ); · simp [h1]
    by_cases h2 : i = p
    · subst h2; simp [show ¬ (n - 1 < (i : ℕ)) by omega, show ¬ (n - 1 + 1 < n) by omega]
    · have hne : (i : ℕ) ≠ (p : ℕ) := fun e ↦ h2 (Fin.ext e)
      dsimp only
      rw [ite_eq_right h1, ite_eq_right h2,
        ite_eq_right (show ¬ ((i : ℕ) - 1 < (p : ℕ)) by omega),
        dite_eq_left (show (i : ℕ) - 1 + 1 < n by omega)]
      exact Fin.ext (by dsimp; omega)
/-- Cyclic-shift permutation matrix $P = \mathbf{bilow}(\{0, 1\}_{j = p}^{n - 1}) + e_p e_{n - 1}^T$
moving index `p` to `n - 1`. -/
def cycleToEndPerm (n : ℕ) (p : Fin n) (R : Type*) [AddMonoidWithOne R] :
    Matrix (Fin n) (Fin n) R :=
  bilow n (p : ℕ) n (fun _ ↦ 0) (fun _ ↦ 1) +
    of fun (i j : Fin n) ↦ if i = p ∧ (j : ℕ) + 1 = n then (1 : R) else 0
/-- Definitional expansion of `cycleToEndPerm`. -/
theorem cycleToEndPerm_def (n : ℕ) (p : Fin n) (R : Type*) [AddMonoidWithOne R] :
    cycleToEndPerm n p R = bilow n (p : ℕ) n (fun _ ↦ 0) (fun _ ↦ 1) +
      of fun (i j : Fin n) ↦ if i = p ∧ (j : ℕ) + 1 = n then (1 : R) else 0 := by rfl
private theorem cycleToEndPerm_eq_ite_equiv (n : ℕ) (p : Fin n) (R : Type*) [AddMonoidWithOne R]
    (i j : Fin n) :
    cycleToEndPerm n p R i j = if i = cycleToEndEquiv n p j then 1 else 0 := by
  rw [cycleToEndPerm_def, Matrix.add_apply, bilow_apply, of_apply]
  have := i.2; have := j.2; have := p.2
  by_cases hjp : (j : ℕ) < (p : ℕ)
  · have hσ : cycleToEndEquiv n p j = j := by dsimp [cycleToEndEquiv]; exact ite_eq_left hjp
    rw [hσ, ite_eq_right (show ¬ (i = p ∧ (j : ℕ) + 1 = n) by omega), add_zero]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [ite_eq_left hij, ite_eq_right (by omega), ite_eq_left (Fin.ext hij)]
    · rw [ite_eq_right hij, ite_eq_right (by omega),
        ite_eq_right (fun e ↦ hij (congrArg Fin.val e))]
  · by_cases hj1 : (j : ℕ) + 1 < n
    · have hσ : cycleToEndEquiv n p j = ⟨(j : ℕ) + 1, hj1⟩ := by
        dsimp [cycleToEndEquiv]; rw [ite_eq_right hjp, dite_eq_left hj1]
      rw [hσ, ite_eq_right (show ¬ (i = p ∧ (j : ℕ) + 1 = n) by omega), add_zero]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [ite_eq_left hij, ite_eq_left ⟨by omega, by omega⟩,
          ite_eq_right (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)]
      · rw [ite_eq_right hij]; by_cases hs : (i : ℕ) = (j : ℕ) + 1
        · rw [ite_eq_left ⟨hs, by omega, by omega⟩, ite_eq_left (Fin.ext hs)]
        · rw [ite_eq_right (fun h ↦ hs h.1), ite_eq_right (fun e ↦ hs (congrArg Fin.val e))]
    · have hσ : cycleToEndEquiv n p j = p := by
        dsimp [cycleToEndEquiv]; rw [ite_eq_right hjp, dite_eq_right hj1]
      have hb0 : (if (i : ℕ) = (j : ℕ) then if (p : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < n then (0 : R) else 1
          else if (i : ℕ) = (j : ℕ) + 1 ∧ (p : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < n then 1 else 0) = 0 := by
        split_ifs <;> first | rfl | omega
      rw [hσ, hb0, zero_add]; simp [show (j : ℕ) + 1 = n by omega]
@[simp, grind =] theorem cycleToEndPerm_apply (n : ℕ) (p : Fin n) (R : Type*) [AddMonoidWithOne R]
    (i j : Fin n) : cycleToEndPerm n p R i j =
      if (j : ℕ) < (p : ℕ) then (if (i : ℕ) = (j : ℕ) then 1 else 0)
      else if (j : ℕ) + 1 < n then (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0)
      else (if i = p then 1 else 0) := by
  rw [cycleToEndPerm_eq_ite_equiv]; dsimp only [cycleToEndEquiv, Equiv.coe_fn_mk]
  by_cases h1 : (j : ℕ) < (p : ℕ); · simp [h1, Fin.ext_iff]
  by_cases h2 : (j : ℕ) + 1 < n <;> simp [h1, h2, Fin.ext_iff]
@[simp] theorem transpose_cycleToEndPerm_mul_self (n : ℕ) (p : Fin n) (R : Type*) [Semiring R] :
    (cycleToEndPerm n p R)ᵀ * cycleToEndPerm n p R = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply,
    Finset.sum_eq_single (cycleToEndEquiv n p i) (fun k _ hk ↦ ?_) (by simp)]
  · rw [transpose_apply, cycleToEndPerm_eq_ite_equiv, ite_eq_left rfl, one_mul,
      cycleToEndPerm_eq_ite_equiv]; simp [(cycleToEndEquiv n p).injective.eq_iff]
  · rw [transpose_apply, cycleToEndPerm_eq_ite_equiv, ite_eq_right hk, zero_mul]
@[simp] theorem cycleToEndPerm_mul_transpose_self (n : ℕ) (p : Fin n) (R : Type*) [Semiring R] :
    cycleToEndPerm n p R * (cycleToEndPerm n p R)ᵀ = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply,
    Finset.sum_eq_single ((cycleToEndEquiv n p).symm i) (fun k _ hk ↦ ?_) (by simp)]
  · rw [cycleToEndPerm_eq_ite_equiv, Equiv.apply_symm_apply, ite_eq_left rfl, one_mul,
      transpose_apply, cycleToEndPerm_eq_ite_equiv, Equiv.apply_symm_apply]; simp [eq_comm]
  · rw [cycleToEndPerm_eq_ite_equiv,
      ite_eq_right (fun e ↦ hk (by rw [e, Equiv.symm_apply_apply])), zero_mul]
/-- Over `ℝ`, `cycleToEndPerm n p ℝ` belongs to `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem cycleToEndPerm_mem_orthogonalGroup (n : ℕ) (p : Fin n) :
    cycleToEndPerm n p ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (cycleToEndPerm_mul_transpose_self n p ℝ)
/-- Left-multiplying `A` by `(cycleToEndPerm n p R)ᵀ` places `deleteRow p A` in the top `n - 1`
rows and row `p` of `A` in row `n - 1`. -/
theorem transpose_cycleToEndPerm_mul_apply {n m : ℕ} (p : Fin n) {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin m) R) (i : Fin n) (j : Fin m) :
    ((cycleToEndPerm n p R)ᵀ * A) i j =
      if hi : (i : ℕ) < n - 1 then deleteRow p A ⟨i, hi⟩ j else A p j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (cycleToEndEquiv n p i)
    (fun k _ hk ↦ by rw [transpose_apply, cycleToEndPerm_eq_ite_equiv, ite_eq_right hk, zero_mul])
    (by simp), transpose_apply, cycleToEndPerm_eq_ite_equiv, ite_eq_left rfl, one_mul]
  have := i.2; have := p.2; by_cases hi : (i : ℕ) < n - 1
  · rw [dite_eq_left hi, deleteRow_apply]; congr 1; dsimp [cycleToEndEquiv]
    by_cases hip : (i : ℕ) < (p : ℕ); · simp [hip]
    simp [hip, show (i : ℕ) + 1 < n by omega]
  · rw [dite_eq_right hi]; congr 1; dsimp [cycleToEndEquiv]
    simp [show ¬ ((i : ℕ) < (p : ℕ)) by omega, show ¬ ((i : ℕ) + 1 < n) by omega]
/-- When row `p` of `A` vanishes, `(cycleToEndPerm n p R)ᵀ * A` has `deleteRow p A` on top and `0`
in row `n - 1`. -/
theorem transpose_cycleToEndPerm_mul_apply_of_row_eq_zero {n m : ℕ} (p : Fin n) {R : Type*}
    [Semiring R] {A : Matrix (Fin n) (Fin m) R} (hp : ∀ j, A p j = 0) (i : Fin n) (j : Fin m) :
    ((cycleToEndPerm n p R)ᵀ * A) i j =
      if hi : (i : ℕ) < n - 1 then deleteRow p A ⟨i, hi⟩ j else 0 := by
  rw [transpose_cycleToEndPerm_mul_apply]; split_ifs; exacts [rfl, hp j]
/-- Right-multiplying `A` by `cycleToEndPerm m q R` places `deleteCol q A` in the left `m - 1`
columns and column `q` of `A` in column `m - 1`. -/
theorem mul_cycleToEndPerm_apply {n m : ℕ} (q : Fin m) {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin m) R) (i : Fin n) (j : Fin m) :
    (A * cycleToEndPerm m q R) i j =
      if hj : (j : ℕ) < m - 1 then deleteCol q A i ⟨j, hj⟩ else A i q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (cycleToEndEquiv m q j)
    (fun k _ hk ↦ by rw [cycleToEndPerm_eq_ite_equiv, ite_eq_right hk, mul_zero])
    (by simp), cycleToEndPerm_eq_ite_equiv, ite_eq_left rfl, mul_one]
  have := j.2; have := q.2; by_cases hj : (j : ℕ) < m - 1
  · rw [dite_eq_left hj, deleteCol_apply]; congr 1; dsimp [cycleToEndEquiv]
    by_cases hjq : (j : ℕ) < (q : ℕ); · simp [hjq]
    simp [hjq, show (j : ℕ) + 1 < m by omega]
  · rw [dite_eq_right hj]; congr 1; dsimp [cycleToEndEquiv]
    simp [show ¬ ((j : ℕ) < (q : ℕ)) by omega, show ¬ ((j : ℕ) + 1 < m) by omega]
/-- When column `q` of `A` vanishes, `A * cycleToEndPerm m q R` has `deleteCol q A` on the left and
`0` in column `m - 1`. -/
theorem mul_cycleToEndPerm_apply_of_col_eq_zero {n m : ℕ} (q : Fin m) {R : Type*}
    [Semiring R] {A : Matrix (Fin n) (Fin m) R} (hq : ∀ i, A i q = 0) (i : Fin n) (j : Fin m) :
    (A * cycleToEndPerm m q R) i j =
      if hj : (j : ℕ) < m - 1 then deleteCol q A i ⟨j, hj⟩ else 0 := by
  rw [mul_cycleToEndPerm_apply]; split_ifs; exacts [rfl, hq i]
private def subblockEquiv {n₀ t n' : ℕ} (h : t + n' ≤ n₀) :
    Fin t ⊕ (Fin n' ⊕ Fin (n₀ - (t + n'))) ≃ Fin n₀ :=
  ((Equiv.sumCongr (Equiv.refl (Fin t)) finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by omega))
private theorem subblockEquiv_inl {n₀ t n' : ℕ} (h : t + n' ≤ n₀) (a : Fin t) :
    subblockEquiv h (Sum.inl a) = ⟨a, by have := a.2; omega⟩ :=
  Fin.ext (by simp [subblockEquiv])
private theorem subblockEquiv_mid {n₀ t n' : ℕ} (h : t + n' ≤ n₀) (a : Fin n') :
    subblockEquiv h (Sum.inr (Sum.inl a)) = ⟨t + a, by have := a.2; omega⟩ :=
  Fin.ext (by simp [subblockEquiv])
private theorem subblockEquiv_hi {n₀ t n' : ℕ} (h : t + n' ≤ n₀) (a : Fin (n₀ - (t + n'))) :
    subblockEquiv h (Sum.inr (Sum.inr a)) = ⟨t + (n' + a), by have := a.2; omega⟩ :=
  Fin.ext (by simp [subblockEquiv])
/-- Block-diagonal embedding of `Q : Matrix (Fin n') (Fin n') R` on `[t, t + n')` inside `Fin n₀`,
equal to `1` outside `[t, t + n')`. -/
def embedSubblockOrthog {n₀ t n' : ℕ} {R : Type*} [Zero R] [One R]
    (h : t + n' ≤ n₀) (Q : Matrix (Fin n') (Fin n') R) : Matrix (Fin n₀) (Fin n₀) R :=
  Matrix.reindex (subblockEquiv h) (subblockEquiv h)
    (Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks Q 0 0 1))
@[simp, grind =] theorem embedSubblockOrthog_apply {n₀ t n' : ℕ} {R : Type*} [Zero R] [One R]
    (h : t + n' ≤ n₀) (Q : Matrix (Fin n') (Fin n') R) (i j : Fin n₀) :
    embedSubblockOrthog h Q i j =
      if hi : t ≤ (i : ℕ) ∧ (i : ℕ) < t + n' then
        if hj : t ≤ (j : ℕ) ∧ (j : ℕ) < t + n' then
          Q ⟨(i : ℕ) - t, by omega⟩ ⟨(j : ℕ) - t, by omega⟩
        else 0
      else if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  obtain ⟨x, rfl⟩ := (subblockEquiv h).surjective i
  obtain ⟨y, rfl⟩ := (subblockEquiv h).surjective j
  simp only [embedSubblockOrthog, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with a | (a | a) <;> rcases y with b | (b | b)
  all_goals
    repeat first
      | rw [fromBlocks_apply₁₁] | rw [fromBlocks_apply₁₂]
      | rw [fromBlocks_apply₂₁] | rw [fromBlocks_apply₂₂]
      | rw [Matrix.one_apply] | rw [Matrix.zero_apply]
      | rw [subblockEquiv_inl] | rw [subblockEquiv_mid] | rw [subblockEquiv_hi]
    dsimp only
    have := a.2; have := b.2
    split_ifs <;> first
      | rfl
      | (exfalso; (try simp only [Fin.ext_iff] at *); omega)
      | (congr 1 <;> exact Fin.ext (by dsimp; omega))
/-- Entrywise characterization of `embedSubblockOrthog`. -/
theorem embedSubblockOrthog_def {n₀ t n' : ℕ} {R : Type*} [Zero R] [One R]
    (h : t + n' ≤ n₀) (Q : Matrix (Fin n') (Fin n') R) :
    embedSubblockOrthog h Q = of fun (i j : Fin n₀) ↦
      if hi : t ≤ (i : ℕ) ∧ (i : ℕ) < t + n' then
        if hj : t ≤ (j : ℕ) ∧ (j : ℕ) < t + n' then
          Q ⟨(i : ℕ) - t, by omega⟩ ⟨(j : ℕ) - t, by omega⟩
        else 0
      else if (i : ℕ) = (j : ℕ) then 1 else 0 := by ext i j; exact embedSubblockOrthog_apply h Q i j
@[simp] theorem embedSubblockOrthog_one {n₀ t n' : ℕ} {R : Type*} [Zero R] [One R]
    (h : t + n' ≤ n₀) : embedSubblockOrthog h (1 : Matrix (Fin n') (Fin n') R) = 1 := by
  simp [embedSubblockOrthog, fromBlocks_one]
@[simp] theorem transpose_embedSubblockOrthog {n₀ t n' : ℕ} {R : Type*} [Zero R] [One R]
    (h : t + n' ≤ n₀) (Q : Matrix (Fin n') (Fin n') R) :
    (embedSubblockOrthog h Q)ᵀ = embedSubblockOrthog h Qᵀ := by
  simp [embedSubblockOrthog, fromBlocks_transpose]
@[simp] theorem embedSubblockOrthog_mul {n₀ t n' : ℕ} {R : Type*} [NonAssocSemiring R]
    (h : t + n' ≤ n₀) (Q₁ Q₂ : Matrix (Fin n') (Fin n') R) :
    embedSubblockOrthog h (Q₁ * Q₂) = embedSubblockOrthog h Q₁ * embedSubblockOrthog h Q₂ := by
  simp [embedSubblockOrthog, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
/-- Embedding `Q ∈ Matrix.orthogonalGroup (Fin n') ℝ` via `embedSubblockOrthog` produces an
orthogonal matrix in `Matrix.orthogonalGroup (Fin n₀) ℝ`. -/
theorem embedSubblockOrthog_mem_orthogonalGroup {n₀ t n' : ℕ} (h : t + n' ≤ n₀)
    {Q : Matrix (Fin n') (Fin n') ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n') ℝ) :
    embedSubblockOrthog h Q ∈ Matrix.orthogonalGroup (Fin n₀) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hQ ⊢
  rw [transpose_embedSubblockOrthog, ← embedSubblockOrthog_mul, hQ, embedSubblockOrthog_one]
/-- Top-left block-diagonal embedding $\mathrm{diag}(Q, I_{n_0 - n'})$ for `n' ≤ n₀`. -/
def embedTopLeftOrthog {n₀ n' : ℕ} {R : Type*} [Zero R] [One R]
    (h : n' ≤ n₀) (Q : Matrix (Fin n') (Fin n') R) : Matrix (Fin n₀) (Fin n₀) R :=
  embedSubblockOrthog (t := 0) (by omega : 0 + n' ≤ n₀) Q
/-- Definitional expansion of `embedTopLeftOrthog`. -/
theorem embedTopLeftOrthog_def {n₀ n' : ℕ} {R : Type*} [Zero R] [One R]
    (h : n' ≤ n₀) (Q : Matrix (Fin n') (Fin n') R) :
    embedTopLeftOrthog h Q = embedSubblockOrthog (t := 0) (by omega : 0 + n' ≤ n₀) Q := by rfl
@[simp, grind =] theorem embedTopLeftOrthog_apply {n₀ n' : ℕ} {R : Type*} [Zero R] [One R]
    (h : n' ≤ n₀) (Q : Matrix (Fin n') (Fin n') R) (i j : Fin n₀) :
    embedTopLeftOrthog h Q i j =
      if hi : (i : ℕ) < n' then
        if hj : (j : ℕ) < n' then Q ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  rw [embedTopLeftOrthog_def, embedSubblockOrthog_apply]
  by_cases hi : (i : ℕ) < n'
  · rw [dite_eq_left ⟨Nat.zero_le _, by omega⟩, dite_eq_left hi]
    by_cases hj : (j : ℕ) < n'
    · rw [dite_eq_left ⟨Nat.zero_le _, by omega⟩, dite_eq_left hj]; rfl
    · rw [dite_eq_right (by omega), dite_eq_right hj]
  · rw [dite_eq_right (by omega), dite_eq_right hi]
@[simp] theorem embedTopLeftOrthog_one {n₀ n' : ℕ} {R : Type*} [Zero R] [One R] (h : n' ≤ n₀) :
    embedTopLeftOrthog h (1 : Matrix (Fin n') (Fin n') R) = 1 := embedSubblockOrthog_one _
@[simp] theorem transpose_embedTopLeftOrthog {n₀ n' : ℕ} {R : Type*} [Zero R] [One R]
    (h : n' ≤ n₀) (Q : Matrix (Fin n') (Fin n') R) :
    (embedTopLeftOrthog h Q)ᵀ = embedTopLeftOrthog h Qᵀ := transpose_embedSubblockOrthog _ Q
@[simp] theorem embedTopLeftOrthog_mul {n₀ n' : ℕ} {R : Type*} [NonAssocSemiring R]
    (h : n' ≤ n₀) (Q₁ Q₂ : Matrix (Fin n') (Fin n') R) :
    embedTopLeftOrthog h (Q₁ * Q₂) = embedTopLeftOrthog h Q₁ * embedTopLeftOrthog h Q₂ :=
  embedSubblockOrthog_mul _ Q₁ Q₂
/-- Embedding `Q ∈ Matrix.orthogonalGroup (Fin n') ℝ` via `embedTopLeftOrthog` produces a member
of `Matrix.orthogonalGroup (Fin n₀) ℝ`. -/
theorem embedTopLeftOrthog_mem_orthogonalGroup {n₀ n' : ℕ} (h : n' ≤ n₀)
    {Q : Matrix (Fin n') (Fin n') ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n') ℝ) :
    embedTopLeftOrthog h Q ∈ Matrix.orthogonalGroup (Fin n₀) ℝ :=
  embedSubblockOrthog_mem_orthogonalGroup _ hQ

end ShiftAndPerm

/-! ### 2. Zero-row and zero-column revelation on `BDRep` -/

section ZeroReveal

private theorem rangeProdDesc_lowerFactor_mul_apply_of_lt {n p : ℕ} {R : Type*} [Semiring R]
    (B : BDRep n p R) (a b : ℕ) {m' : ℕ} (M : Matrix (Fin n) (Fin m') R)
    {i : Fin n} (hi : (i : ℕ) + 1 < a) (j : Fin m') :
    (rangeProdDesc a b B.lowerFactor * M) i j = M i j := by
  have aux : ∀ (d : ℕ) (N : Matrix (Fin n) (Fin m') R),
      (rangeProdDesc a (a + d) B.lowerFactor * N) i j = N i j := by
    intro d; induction d with
    | zero => intro N; rw [Nat.add_zero, rangeProdDesc_of_le le_rfl, Matrix.one_mul]
    | succ d ih =>
      intro N; rw [Nat.add_succ, rangeProdDesc_succ_right (Nat.le_add_right a d),
        Matrix.mul_assoc, B.lowerFactor_def, bilow_mul_apply, ite_eq_right (by omega), one_mul]
      have hsub : (if h : 0 < (i : ℕ) then
          (if a + d - 1 ≤ (i : ℕ) - 1 ∧ (i : ℕ) - 1 < min (n - 1) (p + (a + d) - 1) then
            if hp : (i : ℕ) - 1 + 1 < n ∧ (i : ℕ) - 1 + 1 - (a + d) < p ∧ a + d ≤ (i : ℕ) - 1 + 1
            then B.g ⟨(i : ℕ) - 1 + 1, hp.1⟩ ⟨(i : ℕ) - 1 + 1 - (a + d), hp.2.1⟩ else 0
          else 0) * (rangeProdDesc a (a + d) B.lowerFactor * N) ⟨(i : ℕ) - 1, by omega⟩ j
          else 0) = 0 := by
        by_cases h0 : 0 < (i : ℕ)
        · rw [dite_eq_left h0, ite_eq_right (by omega), zero_mul]
        · exact dite_eq_right h0
      rw [hsub, add_zero, ih N]
  rcases le_or_gt b a with hba | _
  · rw [rangeProdDesc_of_le hba, Matrix.one_mul]
  · rw [show b = a + (b - a) by omega]; exact aux (b - a) M
/-- **Zero-row revelation on $\mathcal{BD}(A)$.** If `1 ≤ (k : ℕ)` and $\bar{g}_{k, 0} = 0$, then
row `k - 1` of `B.eval` vanishes identically. -/
theorem BDRep.eval_row_eq_zero_of_gBar_firstCol_eq_zero {n m : ℕ} {R : Type*} [Semiring R]
    (B : BDRep n m R) {k : Fin n} (hk : 1 ≤ (k : ℕ))
    (hm : ∀ h : 0 < m, B.gBar k ⟨0, h⟩ = 0) (j : Fin m) :
    B.eval ⟨(k : ℕ) - 1, by omega⟩ j = 0 := by
  have hm0 : 0 < m := Nat.zero_lt_of_lt j.2; have hk_lt : (k : ℕ) < n := k.2
  let i₀ : Fin n := ⟨(k : ℕ) - 1, by omega⟩; change B.eval i₀ j = 0
  rw [BDRep.eval_def,
    ← rangeProdDesc_mul_rangeProdDesc (by omega : 1 ≤ (k : ℕ) + 1) (by omega : (k : ℕ) + 1 ≤ n),
    rangeProdDesc_succ_right hk]
  let tail := rangeProdDesc 1 (k : ℕ) B.lowerFactor * B.diagFactor * rangeProdAsc 1 m B.upperFactor
  have hassoc : rangeProdDesc ((k : ℕ) + 1) n B.lowerFactor *
      (B.lowerFactor (k : ℕ) * rangeProdDesc 1 (k : ℕ) B.lowerFactor) * B.diagFactor *
      rangeProdAsc 1 m B.upperFactor =
      rangeProdDesc ((k : ℕ) + 1) n B.lowerFactor * (B.lowerFactor (k : ℕ) * tail) := by
    dsimp [tail]; simp only [Matrix.mul_assoc]
  rw [hassoc, rangeProdDesc_lowerFactor_mul_apply_of_lt B ((k : ℕ) + 1) n _
    (by dsimp [i₀]; omega) j, B.lowerFactor_def, bilow_mul_apply]
  have hact : (k : ℕ) - 1 ≤ (i₀ : ℕ) ∧ (i₀ : ℕ) < min (n - 1) (m + (k : ℕ) - 1) := by
    dsimp [i₀]; omega
  have hp : (i₀ : ℕ) + 1 < n ∧ (i₀ : ℕ) + 1 - (k : ℕ) < m ∧ (k : ℕ) ≤ (i₀ : ℕ) + 1 := by
    dsimp [i₀]; omega
  rw [ite_eq_left hact, dite_eq_left hp,
    show (⟨(i₀ : ℕ) + 1, hp.1⟩ : Fin n) = k from Fin.ext (by dsimp [i₀]; omega),
    show (⟨(i₀ : ℕ) + 1 - (k : ℕ), hp.2.1⟩ : Fin m) = ⟨0, hm0⟩ from Fin.ext (by dsimp [i₀]; omega),
    hm hm0, zero_mul, zero_add]
  by_cases h0 : 0 < (i₀ : ℕ)
  · rw [dite_eq_left h0, ite_eq_right (by dsimp [i₀] at *; omega), zero_mul]
  · exact dite_eq_right h0
/-- **Zero-column revelation on $\mathcal{BD}(A)$.** Over a commutative semiring, if
`1 ≤ (k : ℕ)` and $\bar{g}_{0, k} = 0$, then column `k - 1` of `B.eval` vanishes identically. -/
theorem BDRep.eval_col_eq_zero_of_gBar_firstRow_eq_zero {n m : ℕ} {R : Type*} [CommSemiring R]
    (B : BDRep n m R) {k : Fin m} (hk : 1 ≤ (k : ℕ))
    (hn : ∀ h : 0 < n, B.gBar ⟨0, h⟩ k = 0) (i : Fin n) :
    B.eval i ⟨(k : ℕ) - 1, by omega⟩ = 0 := by
  have h := B.transpose.eval_row_eq_zero_of_gBar_firstCol_eq_zero hk (fun h0 ↦ hn h0) i
  rwa [B.transpose_eval, Matrix.transpose_apply] at h
/-- Deleting column `p` of `A₂` and row `p` of `A₁` preserves `A₂ * A₁` whenever row `p` of `A₁`
or column `p` of `A₂` vanishes. -/
theorem innerProduct_deleteCol_deleteRow_eq {n₀ r nK : ℕ} {R : Type*} [NonAssocSemiring R]
    (A₂ : Matrix (Fin n₀) (Fin r) R) (A₁ : Matrix (Fin r) (Fin nK) R) (p : Fin r)
    (hp : (∀ j, A₁ p j = 0) ∨ (∀ i, A₂ i p = 0)) :
    deleteCol p A₂ * deleteRow p A₁ = A₂ * A₁ := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hp0 : A₂ i p * A₁ p j = 0 := hp.elim (fun h ↦ by rw [h j, mul_zero])
    (fun h ↦ by rw [h i, zero_mul])
  rw [hp0, zero_add]
  have himg : Finset.univ.image (complOrderEmb (singleOrderEmb p)) = Finset.univ.erase p := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [show (∃ a, complOrderEmb (singleOrderEmb p) a = x) ↔
      x ∈ Set.range (complOrderEmb (singleOrderEmb p)) from Iff.rfl, mem_range_complOrderEmb_iff]
    exact ⟨fun h e ↦ h ⟨0, e.symm⟩, fun h ⟨t, ht⟩ ↦ h ht.symm⟩
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ (complOrderEmb (singleOrderEmb p)).injective h)]
  rfl

end ZeroReveal

/-! ### 3. First-column and first-row elimination and inverse-factor absorption on `BDRep` -/

section FirstColRowElim

/-- All subdiagonal bar entries in the first column (`j = 0`, `1 ≤ i`) equal `1`. -/
def BDRep.HasUnitFirstColBar {n m : ℕ} {R : Type*} [One R] (B : BDRep n m R) : Prop :=
  ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → 1 ≤ (i : ℕ) → B.gBar i j = 1
/-- Definitional expansion of `BDRep.HasUnitFirstColBar`. -/
theorem BDRep.hasUnitFirstColBar_def {n m : ℕ} {R : Type*} [One R] (B : BDRep n m R) :
    B.HasUnitFirstColBar ↔
      ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → 1 ≤ (i : ℕ) → B.gBar i j = 1 := by rfl
/-- All subdiagonal element pairs in the first column (`j = 0`, `1 ≤ i`) equal `(1, 0)`. -/
def BDRep.HasZeroFirstColSubdiag {n m : ℕ} {R : Type*} [Zero R] [One R] (B : BDRep n m R) : Prop :=
  ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → 1 ≤ (i : ℕ) → B.gBar i j = 1 ∧ B.g i j = 0
/-- Definitional expansion of `BDRep.HasZeroFirstColSubdiag`. -/
theorem BDRep.hasZeroFirstColSubdiag_def {n m : ℕ} {R : Type*} [Zero R] [One R]
    (B : BDRep n m R) : B.HasZeroFirstColSubdiag ↔
      ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → 1 ≤ (i : ℕ) → B.gBar i j = 1 ∧ B.g i j = 0 := by rfl
/-- All superdiagonal bar entries in row `0` from column `a` onward equal `1`. -/
def BDRep.HasUnitFirstRowBarFrom {n m : ℕ} {R : Type*} [One R] (a : ℕ) (B : BDRep n m R) : Prop :=
  ∀ (i : Fin n) (j : Fin m), (i : ℕ) = 0 → a ≤ (j : ℕ) → B.gBar i j = 1
/-- Definitional expansion of `BDRep.HasUnitFirstRowBarFrom`. -/
theorem BDRep.hasUnitFirstRowBarFrom_def {n m : ℕ} {R : Type*} [One R] (a : ℕ)
    (B : BDRep n m R) : B.HasUnitFirstRowBarFrom a ↔
      ∀ (i : Fin n) (j : Fin m), (i : ℕ) = 0 → a ≤ (j : ℕ) → B.gBar i j = 1 := by rfl
/-- All superdiagonal element pairs in row `0` from column `a` onward equal `(1, 0)`. -/
def BDRep.HasZeroFirstRowSuperdiagFrom {n m : ℕ} {R : Type*} [Zero R] [One R] (a : ℕ)
    (B : BDRep n m R) : Prop :=
  ∀ (i : Fin n) (j : Fin m), (i : ℕ) = 0 → a ≤ (j : ℕ) → B.gBar i j = 1 ∧ B.g i j = 0
/-- Definitional expansion of `BDRep.HasZeroFirstRowSuperdiagFrom`. -/
theorem BDRep.hasZeroFirstRowSuperdiagFrom_def {n m : ℕ} {R : Type*} [Zero R] [One R] (a : ℕ)
    (B : BDRep n m R) : B.HasZeroFirstRowSuperdiagFrom a ↔
      ∀ (i : Fin n) (j : Fin m), (i : ℕ) = 0 → a ≤ (j : ℕ) → B.gBar i j = 1 ∧ B.g i j = 0 := by rfl
private theorem elemLow_mul_apply_any {n q : ℕ} (p : ℕ) {R : Type*} [NonAssocSemiring R]
    (u v : R) (M : Matrix (Fin n) (Fin q) R) (i : Fin n) (j : Fin q) :
    (elemLow n p u v * M) i j =
      if (i : ℕ) = p then u * M i j
      else if hp : (i : ℕ) = p + 1 then M i j + v * M ⟨p, by have := i.2; omega⟩ j else M i j := by
  rw [elemLow_def, bilow_mul_apply]; by_cases hip : (i : ℕ) = p
  · rw [ite_eq_left hip, ite_eq_left ⟨by omega, by omega⟩]; by_cases h0 : 0 < (i : ℕ)
    · rw [dite_eq_left h0, ite_eq_right (by omega), zero_mul, add_zero]
    · rw [dite_eq_right h0, add_zero]
  · rw [ite_eq_right hip]; by_cases hip1 : (i : ℕ) = p + 1
    · rw [dite_eq_left hip1, ite_eq_right (by omega), one_mul, dite_eq_left (by omega),
        ite_eq_left ⟨by omega, by omega⟩,
        show (⟨(i : ℕ) - 1, _⟩ : Fin n) = ⟨p, by have := i.2; omega⟩ from Fin.ext (by dsimp; omega)]
    · rw [dite_eq_right hip1, ite_eq_right (by omega), one_mul]; by_cases h0 : 0 < (i : ℕ)
      · rw [dite_eq_left h0, ite_eq_right (by omega), zero_mul, add_zero]
      · rw [dite_eq_right h0, add_zero]
private theorem elemLow_one_mul_elemLow_one (n p : ℕ) {R : Type*} [NonAssocSemiring R] (u v : R) :
    elemLow n p 1 u * elemLow n p 1 v = elemLow n p 1 (u + v) := by
  ext i j; rw [elemLow_mul_apply_any]
  simp only [elemLow_def, bilow_apply]; have := i.2; have := j.2
  by_cases hip : (i : ℕ) = p
  · rw [ite_eq_left hip, one_mul]; split_ifs <;> first | rfl | omega
  · rw [ite_eq_right hip]; by_cases hip1 : (i : ℕ) = p + 1
    · rw [dite_eq_left hip1]
      by_cases hjp : (j : ℕ) = p
      · rw [hjp, ite_eq_right (by omega), ite_eq_left ⟨hip1, le_rfl, Nat.lt_succ_self p⟩,
          ite_eq_left rfl, ite_eq_left ⟨le_rfl, Nat.lt_succ_self p⟩, mul_one,
          ite_eq_right (by omega), ite_eq_left ⟨hip1, le_rfl, Nat.lt_succ_self p⟩, add_comm]
      · split_ifs <;> first | (exfalso; omega) | simp
    · rw [dite_eq_right hip1]; split_ifs <;> first | rfl | (exfalso; omega)
@[simp] private theorem elemLow_one_zero (n p : ℕ) (R : Type*) [Zero R] [One R] :
    elemLow n p (1 : R) 0 = 1 := by
  ext i j; rw [elemLow_def, bilow_apply, Matrix.one_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [ite_eq_left hij, ite_eq_left (Fin.ext hij)]; split_ifs <;> rfl
  · rw [ite_eq_right hij, ite_eq_right (fun e ↦ hij (congrArg Fin.val e))]; split_ifs <;> rfl
private theorem bilow_one_neg_mul_rangeProdDesc_elemLow (n a b : ℕ) {R : Type*} [Ring R]
    (v : ℕ → R) : bilow n a b (fun _ ↦ 1) (fun p ↦ -v p) *
      rangeProdDesc a b (fun p ↦ elemLow n p 1 (v p)) = 1 := by
  rw [bilow_eq_rangeProdAsc]
  have aux : ∀ d, rangeProdAsc a (a + d) (fun p ↦ elemLow n p 1 (-v p)) *
      rangeProdDesc a (a + d) (fun p ↦ elemLow n p 1 (v p)) = 1 := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, rangeProdAsc_succ_right (Nat.le_add_right a d),
        rangeProdDesc_succ_right (Nat.le_add_right a d), Matrix.mul_assoc,
        ← Matrix.mul_assoc (elemLow n (a + d) 1 (-v (a + d))),
        elemLow_one_mul_elemLow_one, neg_add_cancel, elemLow_one_zero, Matrix.one_mul, ih]
  rcases le_or_gt b a with hba | _
  · simp [hba]
  · rw [show b = a + (b - a) by omega]; exact aux (b - a)
private theorem rangeProdDesc_elemLow_mul_bilow_one_neg (n a b : ℕ) {R : Type*} [Ring R]
    (v : ℕ → R) : rangeProdDesc a b (fun p ↦ elemLow n p 1 (v p)) *
      bilow n a b (fun _ ↦ 1) (fun p ↦ -v p) = 1 := by
  rw [bilow_eq_rangeProdAsc]
  have aux : ∀ c d, rangeProdDesc c (c + d) (fun p ↦ elemLow n p 1 (v p)) *
      rangeProdAsc c (c + d) (fun p ↦ elemLow n p 1 (-v p)) = 1 := fun c d ↦ by
    induction d generalizing c with
    | zero => simp
    | succ d ih =>
      rw [rangeProdDesc_succ_left (by omega : c < c + (d + 1)),
        rangeProdAsc_succ_left (by omega : c < c + (d + 1)), Matrix.mul_assoc,
        ← Matrix.mul_assoc (elemLow n c 1 (v c)), elemLow_one_mul_elemLow_one,
        add_neg_cancel, elemLow_one_zero, Matrix.one_mul,
        show c + (d + 1) = (c + 1) + d by omega, ih (c + 1)]
  rcases le_or_gt b a with hba | _
  · simp [hba]
  · rw [show b = a + (b - a) by omega]; exact aux a (b - a)
/-- Lower bidiagonal left-elimination factor annihilating column `0` below `(0, 0)`. -/
def elimFirstColFactor {n m : ℕ} {R : Type*} [Zero R] [One R] [Neg R] (B : BDRep n m R) :
    Matrix (Fin n) (Fin n) R :=
  if hm : 0 < m then
    bilow n 0 (n - 1) (fun _ ↦ 1) (fun p ↦ if hp : p + 1 < n then -B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0)
  else 1
/-- Definitional expansion of `elimFirstColFactor`. -/
theorem elimFirstColFactor_def {n m : ℕ} {R : Type*} [Zero R] [One R] [Neg R] (B : BDRep n m R) :
    elimFirstColFactor B = if hm : 0 < m then
      bilow n 0 (n - 1) (fun _ ↦ 1)
        (fun p ↦ if hp : p + 1 < n then -B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0)
    else 1 := by rfl
/-- Nonnegative product inverse of `elimFirstColFactor B`. -/
def elimFirstColInvFactor {n m : ℕ} {R : Type*} [Semiring R] (B : BDRep n m R) :
    Matrix (Fin n) (Fin n) R :=
  if hm : 0 < m then
    rangeProdDesc 0 (n - 1)
      (fun p ↦ elemLow n p 1 (if hp : p + 1 < n then B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0))
  else 1
/-- Definitional expansion of `elimFirstColInvFactor`. -/
theorem elimFirstColInvFactor_def {n m : ℕ} {R : Type*} [Semiring R] (B : BDRep n m R) :
    elimFirstColInvFactor B = if hm : 0 < m then
      rangeProdDesc 0 (n - 1)
        (fun p ↦ elemLow n p 1 (if hp : p + 1 < n then B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0))
    else 1 := by rfl
@[simp] theorem elimFirstColFactor_mul_inv {n m : ℕ} {R : Type*} [Ring R] (B : BDRep n m R) :
    elimFirstColFactor B * elimFirstColInvFactor B = 1 := by
  rw [elimFirstColFactor_def, elimFirstColInvFactor_def]; split_ifs with hm
  · have hfun : (fun p ↦ if hp : p + 1 < n then -B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else (0 : R)) =
        fun p ↦ -(if hp : p + 1 < n then B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0) := by
      funext p; split_ifs <;> simp
    rw [hfun]; exact bilow_one_neg_mul_rangeProdDesc_elemLow n 0 (n - 1) _
  · exact Matrix.mul_one 1
@[simp] theorem elimFirstColInvFactor_mul_self {n m : ℕ} {R : Type*} [Ring R] (B : BDRep n m R) :
    elimFirstColInvFactor B * elimFirstColFactor B = 1 := by
  rw [elimFirstColFactor_def, elimFirstColInvFactor_def]; split_ifs with hm
  · have hfun : (fun p ↦ if hp : p + 1 < n then -B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else (0 : R)) =
        fun p ↦ -(if hp : p + 1 < n then B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0) := by
      funext p; split_ifs <;> simp
    rw [hfun]; exact rangeProdDesc_elemLow_mul_bilow_one_neg n 0 (n - 1) _
  · exact Matrix.mul_one 1
private def zeroFirstColFrom {n m : ℕ} {R : Type*} [Zero R] (a : ℕ) (B : BDRep n m R) :
    BDRep n m R :=
  ⟨B.gBar, of fun (i : Fin n) (j : Fin m) ↦ if (j : ℕ) = 0 ∧ a ≤ (i : ℕ) then 0 else B.g i j⟩
private theorem zeroFirstColFrom_eval {n m : ℕ} {R : Type*} [CommRing R] {a : ℕ} (ha : 1 ≤ a)
    {B : BDRep n m R}
    (hbar : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → a ≤ (i : ℕ) → B.gBar i j = 1) :
    (zeroFirstColFrom a B).eval =
      (if hm : 0 < m then
        bilow n (a - 1) (n - 1) (fun _ ↦ 1)
          (fun p ↦ if hp : p + 1 < n then -B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0)
      else 1) * B.eval := by
  by_cases hm : 0 < m
  · rw [dite_eq_left hm]
    let negG : ℕ → R := fun p ↦ if hp : p + 1 < n then -B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0
    have htrunc : ∀ (c k : ℕ), a ≤ c → c ≤ k → 1 ≤ k →
        (zeroFirstColFrom c B).lowerFactor k =
          bilow n k (min (n - 1) (m + k - 1))
            (fun p ↦ if hp : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1 then
              B.gBar ⟨p + 1, hp.1⟩ ⟨p + 1 - k, hp.2.1⟩ else 1)
            (fun p ↦ if hp : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1 then
              B.g ⟨p + 1, hp.1⟩ ⟨p + 1 - k, hp.2.1⟩ else 0) := by
      intro c k hac hck hk1; rw [(zeroFirstColFrom c B).lowerFactor_eq_bilow_zero hk1]
      refine (bilow_eq_bilow_of_outside_id n k (min (n - 1) (m + k - 1)) ?_).trans ?_
      · intro p _ hout; rcases hout with hlt | hge
        · by_cases hact : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1
          · refine ⟨(dite_eq_left hact).trans ?_, fun _ ↦ (dite_eq_left hact).trans ?_⟩
            · exact hbar ⟨p + 1, hact.1⟩ ⟨p + 1 - k, hact.2.1⟩ (by dsimp; omega) (by dsimp; omega)
            · dsimp [zeroFirstColFrom]; exact ite_eq_left ⟨by omega, by omega⟩
          · exact ⟨dite_eq_right hact, fun _ ↦ dite_eq_right hact⟩
        · have hnot : ¬ (p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1) := by omega
          exact ⟨dite_eq_right hnot, fun _ ↦ dite_eq_right hnot⟩
      · refine bilow_congr_active (fun _ _ ↦ rfl) (fun p _ ↦ ?_)
        by_cases hmem : k ≤ p ∧ p < min (n - 1) (m + k - 1)
        · rw [ite_eq_left hmem, ite_eq_left hmem]; split_ifs with hp
          · dsimp [zeroFirstColFrom]; exact ite_eq_right (by omega)
          · rfl
        · rw [ite_eq_right hmem, ite_eq_right hmem]
    have hhead : ∀ (k : ℕ), a ≤ k → ∀ (hkn : k < n),
        elemLow n (k - 1) 1 (-B.g ⟨k, hkn⟩ ⟨0, hm⟩) * B.lowerFactor k =
          (zeroFirstColFrom k B).lowerFactor k := by
      intro k hak hkn; have hk1 : 1 ≤ k := le_trans ha hak
      have hsplitB : B.lowerFactor k =
          elemLow n (k - 1) 1 (B.g ⟨k, hkn⟩ ⟨0, hm⟩) * (zeroFirstColFrom k B).lowerFactor k := by
        rw [B.lowerFactor_def, htrunc k k hak le_rfl hk1,
          ← bilow_mul_bilow n (show k - 1 ≤ k by omega) (by omega)]
        congr 1; rw [elemLow_def, show k - 1 + 1 = k by omega]
        refine bilow_congr_active (fun p _ ↦ ?_) (fun p _ ↦ ?_)
        · by_cases hmem : k - 1 ≤ p ∧ p < k
          · have hp_act : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1 := ⟨by omega, by omega, by omega⟩
            rw [ite_eq_left hmem, ite_eq_left hmem, dite_eq_left hp_act]
            exact hbar _ _ (by dsimp; omega) (by dsimp; omega)
          · rw [ite_eq_right hmem, ite_eq_right hmem]
        · by_cases hmem : k - 1 ≤ p ∧ p < k
          · have hp_act : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1 := ⟨by omega, by omega, by omega⟩
            rw [ite_eq_left hmem, ite_eq_left hmem, dite_eq_left hp_act]
            congr 1 <;> exact Fin.ext (by dsimp; omega)
          · rw [ite_eq_right hmem, ite_eq_right hmem]
      rw [hsplitB, ← Matrix.mul_assoc, elemLow_one_mul_elemLow_one, neg_add_cancel,
        elemLow_one_zero, Matrix.one_mul]
    have hmain : ∀ d : ℕ, a ≤ n - d →
        bilow n (n - d - 1) (n - 1) (fun _ ↦ 1) negG * rangeProdDesc (n - d) n B.lowerFactor =
          rangeProdDesc (n - d) n (zeroFirstColFrom a B).lowerFactor := by
      intro d; induction d with
      | zero =>
        intro _; rw [Nat.sub_zero, bilow_of_le n le_rfl, rangeProdDesc_of_le le_rfl,
          rangeProdDesc_of_le le_rfl, Matrix.mul_one]
      | succ d ih =>
        intro had; let c := n - (d + 1)
        have hcn : c < n := by omega
        have hac : a ≤ c := had; have hc1 : 1 ≤ c := le_trans ha hac
        have hc_succ : n - d = c + 1 := by omega
        have helem : bilow n (c - 1) c (fun _ ↦ 1) negG =
            elemLow n (c - 1) 1 (-B.g ⟨c, hcn⟩ ⟨0, hm⟩) := by
          rw [elemLow_def, show c - 1 + 1 = c by omega]
          refine bilow_congr_active (fun _ _ ↦ rfl) (fun p _ ↦ ?_)
          by_cases hmem : c - 1 ≤ p ∧ p < c
          · rw [ite_eq_left hmem, ite_eq_left hmem]; dsimp [negG]; rw [dite_eq_left (by omega)]
            congr 2; exact Fin.ext (by dsimp; omega)
          · rw [ite_eq_right hmem, ite_eq_right hmem]
        have hcomm_prod : ∀ t : ℕ, c + 1 + t ≤ n →
            elemLow n (c - 1) 1 (-B.g ⟨c, hcn⟩ ⟨0, hm⟩) *
              rangeProdDesc (c + 1) (c + 1 + t) (zeroFirstColFrom a B).lowerFactor =
            rangeProdDesc (c + 1) (c + 1 + t) (zeroFirstColFrom a B).lowerFactor *
              elemLow n (c - 1) 1 (-B.g ⟨c, hcn⟩ ⟨0, hm⟩) := by
          intro t; induction t with
          | zero => intro _; simp
          | succ t iht =>
            intro htn; let k' := c + 1 + t
            rw [show c + 1 + (t + 1) = k' + 1 by omega,
              rangeProdDesc_succ_right (by omega : c + 1 ≤ k'), ← Matrix.mul_assoc,
              htrunc a k' le_rfl (by omega) (by omega),
              elemLow_mul_bilow_comm (by omega : c - 1 + 1 < n) (by omega : c - 1 + 2 ≤ k'),
              ← htrunc a k' le_rfl (by omega) (by omega), Matrix.mul_assoc, iht (by omega),
              Matrix.mul_assoc]
        have hcp := hcomm_prod (n - (c + 1)) (by omega)
        rw [show c + 1 + (n - (c + 1)) = n by omega] at hcp
        have hzc_eq : (zeroFirstColFrom c B).lowerFactor c =
            (zeroFirstColFrom a B).lowerFactor c :=
          (htrunc c c hac le_rfl hc1).trans (htrunc a c le_rfl hac hc1).symm
        have ih' := ih (by omega)
        rw [hc_succ, show c + 1 - 1 = c by omega] at ih'
        calc bilow n (c - 1) (n - 1) (fun _ ↦ 1) negG * rangeProdDesc c n B.lowerFactor
            = elemLow n (c - 1) 1 (-B.g ⟨c, hcn⟩ ⟨0, hm⟩) *
                (bilow n c (n - 1) (fun _ ↦ 1) negG * rangeProdDesc (c + 1) n B.lowerFactor) *
                B.lowerFactor c := by
              rw [← bilow_mul_bilow n (show c - 1 ≤ c by omega) (by omega : c ≤ n - 1), helem,
                rangeProdDesc_succ_left hcn]; simp only [Matrix.mul_assoc]
          _ = rangeProdDesc (c + 1) n (zeroFirstColFrom a B).lowerFactor *
                (elemLow n (c - 1) 1 (-B.g ⟨c, hcn⟩ ⟨0, hm⟩) * B.lowerFactor c) := by
              rw [ih', hcp, Matrix.mul_assoc]
          _ = rangeProdDesc c n (zeroFirstColFrom a B).lowerFactor := by
              rw [hhead c hac hcn, hzc_eq, ← rangeProdDesc_succ_left hcn]
    rcases le_or_gt n a with hna | han
    · have hbil1 : bilow n (a - 1) (n - 1) (fun _ ↦ (1 : R)) negG = 1 :=
        bilow_of_le n (by omega) _ _
      have heqB : zeroFirstColFrom a B = B := by
        ext i j; · rfl
        dsimp [zeroFirstColFrom]; exact ite_eq_right (by have := i.2; omega)
      dsimp only [negG] at hbil1; rw [hbil1, heqB, Matrix.one_mul]
    · have hm_apply := hmain (n - a) (by omega)
      rw [show n - (n - a) = a by omega] at hm_apply; dsimp only [negG] at hm_apply
      have hlo : rangeProdDesc 1 a (zeroFirstColFrom a B).lowerFactor =
          rangeProdDesc 1 a B.lowerFactor := by
        refine rangeProdDesc_congr fun k _ hka ↦ ?_
        rw [(zeroFirstColFrom a B).lowerFactor_def, B.lowerFactor_def]
        refine bilow_congr_active (fun _ _ ↦ rfl) (fun p _ ↦ ?_)
        by_cases h1 : k - 1 ≤ p ∧ p < min (n - 1) (m + k - 1)
        · rw [ite_eq_left h1, ite_eq_left h1]; split_ifs with hp
          · dsimp [zeroFirstColFrom]; exact ite_eq_right (by omega)
          · rfl
        · rw [ite_eq_right h1, ite_eq_right h1]
      have hD : (zeroFirstColFrom a B).diagFactor = B.diagFactor := by
        ext i j; rw [BDRep.diagFactor_def, BDRep.diagFactor_def,
          Matrix.rectDiagMatrix_apply, Matrix.rectDiagMatrix_apply]
        split_ifs with hij; · dsimp [zeroFirstColFrom]; exact ite_eq_right (by omega)
        · rfl
      have hU : rangeProdAsc 1 m (zeroFirstColFrom a B).upperFactor =
          rangeProdAsc 1 m B.upperFactor := by
        refine rangeProdAsc_congr fun l _ _ ↦ ?_
        rw [(zeroFirstColFrom a B).upperFactor_def, B.upperFactor_def]
        refine biupp_congr_active (fun _ _ ↦ rfl) (fun p _ ↦ ?_)
        by_cases h1 : l - 1 ≤ p ∧ p < min (m - 1) (n + l - 1)
        · rw [ite_eq_left h1, ite_eq_left h1]
          by_cases hp : p + 1 - l < n ∧ p + 1 < m ∧ l ≤ p + 1
          · rw [dite_eq_left hp, dite_eq_left hp]; dsimp [zeroFirstColFrom]
          · rw [dite_eq_right hp, dite_eq_right hp]
        · rw [ite_eq_right h1, ite_eq_right h1]
      rw [BDRep.eval_def, BDRep.eval_def,
        ← rangeProdDesc_mul_rangeProdDesc ha (Nat.le_of_lt han) (zeroFirstColFrom a B).lowerFactor,
        ← rangeProdDesc_mul_rangeProdDesc ha (Nat.le_of_lt han) B.lowerFactor,
        hlo, hD, hU, ← hm_apply]; simp only [Matrix.mul_assoc]
  · rw [dite_eq_right hm, Matrix.one_mul]
    have hm0 : m = 0 := by omega
    subst hm0; ext i j; exact Fin.elim0 j
/-- Condensed representation zeroing `g i 0` (`1 ≤ i`) while preserving `gBar`. -/
def BDRep.zeroFirstCol {n m : ℕ} {R : Type*} [Zero R] (B : BDRep n m R) : BDRep n m R where
  gBar := B.gBar
  g := of fun (i : Fin n) (j : Fin m) ↦ if (j : ℕ) = 0 ∧ 1 ≤ (i : ℕ) then 0 else B.g i j
/-- Definitional expansion of `BDRep.zeroFirstCol`. -/
theorem BDRep.zeroFirstCol_def {n m : ℕ} {R : Type*} [Zero R] (B : BDRep n m R) :
    B.zeroFirstCol = ⟨B.gBar, of fun (i : Fin n) (j : Fin m) ↦
      if (j : ℕ) = 0 ∧ 1 ≤ (i : ℕ) then 0 else B.g i j⟩ := by rfl
@[simp, grind =] theorem BDRep.zeroFirstCol_gBar {n m : ℕ} {R : Type*} [Zero R] (B : BDRep n m R) :
    B.zeroFirstCol.gBar = B.gBar := by rfl
@[simp, grind =] theorem BDRep.zeroFirstCol_g {n m : ℕ} {R : Type*} [Zero R] (B : BDRep n m R)
    (i : Fin n) (j : Fin m) :
    B.zeroFirstCol.g i j = if (j : ℕ) = 0 ∧ 1 ≤ (i : ℕ) then 0 else B.g i j := by rfl
/-- When `B.HasUnitFirstColBar` holds, `B.zeroFirstCol.eval = elimFirstColFactor B * B.eval`. -/
theorem BDRep.zeroFirstCol_eval {n m : ℕ} {R : Type*} [CommRing R] {B : BDRep n m R}
    (hB : B.HasUnitFirstColBar) :
    B.zeroFirstCol.eval = elimFirstColFactor B * B.eval :=
  zeroFirstColFrom_eval (a := 1) le_rfl hB
/-- Nonnegativity preservation of `BDRep.zeroFirstCol`. -/
theorem BDRep.zeroFirstCol_isNonneg {n m : ℕ} {R : Type*} [Zero R] [Preorder R]
    {B : BDRep n m R} (hB : B.IsNonneg) : B.zeroFirstCol.IsNonneg :=
  ⟨hB.1, fun i j ↦ by rw [BDRep.zeroFirstCol_g]; split_ifs; exacts [le_rfl, hB.2 i j]⟩
/-- Unit-normalization preservation of `BDRep.zeroFirstCol`. -/
theorem BDRep.zeroFirstCol_isUnitNormalized {n m : ℕ} {R : Type*} [Zero R] [One R]
    {B : BDRep n m R} (hB : B.IsUnitNormalized) : B.zeroFirstCol.IsUnitNormalized := hB
/-- Under `B.HasUnitFirstColBar`, `B.zeroFirstCol` satisfies `HasZeroFirstColSubdiag`. -/
theorem BDRep.zeroFirstCol_hasZeroFirstColSubdiag {n m : ℕ} {R : Type*} [Zero R] [One R]
    {B : BDRep n m R} (hB : B.HasUnitFirstColBar) : B.zeroFirstCol.HasZeroFirstColSubdiag :=
  fun i j hj hi ↦ ⟨hB i j hj hi, by rw [BDRep.zeroFirstCol_g, ite_eq_left ⟨hj, hi⟩]⟩
private def foldRightElemLowDesc {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (v : ℕ → R) : ℕ → BDRep n m R → BDRep n m R
  | 0, B => B
  | d + 1, B => foldRightElemLowDesc v d (rightMulElemLowBD d 1 (v d) B)
private theorem foldRightElemLowDesc_unit {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (v : ℕ → R) : ∀ d {B : BDRep n m R}, B.IsUnitNormalized →
      (foldRightElemLowDesc v d B).IsUnitNormalized
  | 0, _, hB => hB
  | d + 1, _, hB => foldRightElemLowDesc_unit v d (rightMulElemLowBD_isUnitNormalized d 1 (v d) hB)
private theorem foldRightElemLowDesc_spec {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (v : ℕ → R) :
    ∀ d, (∀ p < d, 0 ≤ v p) → ∀ {B : BDRep n m R}, B.IsNonneg →
      (foldRightElemLowDesc v d B).IsNonneg ∧
        (foldRightElemLowDesc v d B).eval =
          B.eval * rangeProdDesc 0 d (fun p ↦ elemLow m p 1 (v p))
  | 0, _, _, hB => ⟨hB, by simp [foldRightElemLowDesc]⟩
  | d + 1, hv, B, hB => by
    have hvd : 0 ≤ v d := hv d (Nat.lt_succ_self d)
    have hstep := rightMulElemLowBD_isNonneg d zero_le_one hvd hB
    obtain ⟨h_nn, h_ev⟩ := foldRightElemLowDesc_spec v d (fun p hp ↦ hv p (by omega)) hstep
    refine ⟨h_nn, ?_⟩; dsimp [foldRightElemLowDesc]
    rw [h_ev, rightMulElemLowBD_eval d zero_le_one hvd hB,
      rangeProdDesc_succ_right (Nat.zero_le d), Matrix.mul_assoc]
/-- Subtraction-free right-absorption of `elimFirstColInvFactor B₁` into `B₂`. -/
def absorbColElimRightBD {n₀ r m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (B₂ : BDRep n₀ r R) (B₁ : BDRep r m R) : BDRep n₀ r R :=
  if hm : 0 < m then
    foldRightElemLowDesc (fun p ↦ if hp : p + 1 < r then B₁.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0) (r - 1) B₂
  else B₂
/-- Unit-normalization preservation of `absorbColElimRightBD`. -/
theorem absorbColElimRightBD_isUnitNormalized {n₀ r m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    {B₂ : BDRep n₀ r R} (hB₂ : B₂.IsUnitNormalized) (B₁ : BDRep r m R) :
    (absorbColElimRightBD B₂ B₁).IsUnitNormalized := by
  dsimp [absorbColElimRightBD]; split_ifs
  exacts [foldRightElemLowDesc_unit _ (r - 1) hB₂, hB₂]
/-- Nonnegativity preservation of `absorbColElimRightBD`. -/
theorem absorbColElimRightBD_isNonneg {n₀ r m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {B₂ : BDRep n₀ r R} (hB₂ : B₂.IsNonneg) {B₁ : BDRep r m R} (hB₁ : B₁.IsNonneg) :
    (absorbColElimRightBD B₂ B₁).IsNonneg := by
  dsimp [absorbColElimRightBD]; split_ifs with hm
  · exact (foldRightElemLowDesc_spec _ (r - 1)
      (fun p _ ↦ by split_ifs; exacts [hB₁.2 _ _, le_rfl]) hB₂).1
  · exact hB₂
/-- Matrix evaluation identity for `absorbColElimRightBD`. -/
theorem absorbColElimRightBD_eval {n₀ r m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {B₂ : BDRep n₀ r R} (hB₂ : B₂.IsNonneg) {B₁ : BDRep r m R} (hB₁ : B₁.IsNonneg) :
    (absorbColElimRightBD B₂ B₁).eval = B₂.eval * elimFirstColInvFactor B₁ := by
  dsimp [absorbColElimRightBD]; rw [elimFirstColInvFactor_def]; split_ifs with hm
  · exact (foldRightElemLowDesc_spec _ (r - 1)
      (fun p _ ↦ by split_ifs; exacts [hB₁.2 _ _, le_rfl]) hB₂).2
  · rw [Matrix.mul_one]
/-- Exact product preservation across first-column elimination and right absorption. -/
theorem absorbColElimRightBD_mul_zeroFirstCol_eval {n₀ r m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {B₂ : BDRep n₀ r R} (hB₂ : B₂.IsNonneg) {B₁ : BDRep r m R} (hB₁ : B₁.IsNonneg)
    (hbar : B₁.HasUnitFirstColBar) :
    (absorbColElimRightBD B₂ B₁).eval * B₁.zeroFirstCol.eval = B₂.eval * B₁.eval := by
  rw [absorbColElimRightBD_eval hB₂ hB₁, B₁.zeroFirstCol_eval hbar, Matrix.mul_assoc,
    ← Matrix.mul_assoc (elimFirstColInvFactor B₁), elimFirstColInvFactor_mul_self, Matrix.one_mul]
/-- Upper bidiagonal right-elimination factor annihilating row `0` from column `a` onward. -/
def elimFirstRowFactorFrom {n m : ℕ} {R : Type*} [Zero R] [One R] [Neg R] (a : ℕ)
    (B : BDRep n m R) : Matrix (Fin m) (Fin m) R :=
  if hn : 0 < n then
    biupp m (a - 1) (m - 1) (fun _ ↦ 1)
      (fun q ↦ if hq : q + 1 < m then -B.g ⟨0, hn⟩ ⟨q + 1, hq⟩ else 0)
  else 1
/-- Definitional expansion of `elimFirstRowFactorFrom`. -/
theorem elimFirstRowFactorFrom_def {n m : ℕ} {R : Type*} [Zero R] [One R] [Neg R] (a : ℕ)
    (B : BDRep n m R) : elimFirstRowFactorFrom a B = if hn : 0 < n then
      biupp m (a - 1) (m - 1) (fun _ ↦ 1)
        (fun q ↦ if hq : q + 1 < m then -B.g ⟨0, hn⟩ ⟨q + 1, hq⟩ else 0)
    else 1 := by rfl
/-- Nonnegative ascending product inverse of `elimFirstRowFactorFrom a B`. -/
def elimFirstRowInvFactorFrom {n m : ℕ} {R : Type*} [Semiring R] (a : ℕ) (B : BDRep n m R) :
    Matrix (Fin m) (Fin m) R :=
  if hn : 0 < n then
    rangeProdAsc (a - 1) (m - 1)
      (fun q ↦ elemUpp m q 1 (if hq : q + 1 < m then B.g ⟨0, hn⟩ ⟨q + 1, hq⟩ else 0))
  else 1
/-- Definitional expansion of `elimFirstRowInvFactorFrom`. -/
theorem elimFirstRowInvFactorFrom_def {n m : ℕ} {R : Type*} [Semiring R] (a : ℕ)
    (B : BDRep n m R) : elimFirstRowInvFactorFrom a B = if hn : 0 < n then
      rangeProdAsc (a - 1) (m - 1)
        (fun q ↦ elemUpp m q 1 (if hq : q + 1 < m then B.g ⟨0, hn⟩ ⟨q + 1, hq⟩ else 0))
    else 1 := by rfl
@[simp] theorem elimFirstRowFactorFrom_mul_inv {n m : ℕ} {R : Type*} [CommRing R] (a : ℕ)
    (B : BDRep n m R) :
    elimFirstRowFactorFrom a B * elimFirstRowInvFactorFrom a B = 1 := by
  rw [elimFirstRowFactorFrom_def, elimFirstRowInvFactorFrom_def]; split_ifs with hn
  · rw [← transpose_inj, Matrix.transpose_mul, transpose_one, transpose_biupp,
      transpose_rangeProdAsc]
    have hfun : (fun q ↦ if hq : q + 1 < m then -B.g ⟨0, hn⟩ ⟨q + 1, hq⟩ else (0 : R)) =
        fun q ↦ -(if hq : q + 1 < m then B.g ⟨0, hn⟩ ⟨q + 1, hq⟩ else 0) := by
      funext q; split_ifs <;> simp
    simp only [transpose_elemUpp, hfun]; exact rangeProdDesc_elemLow_mul_bilow_one_neg m _ _ _
  · exact Matrix.mul_one 1
@[simp] theorem elimFirstRowInvFactorFrom_mul_self {n m : ℕ} {R : Type*} [CommRing R] (a : ℕ)
    (B : BDRep n m R) :
    elimFirstRowInvFactorFrom a B * elimFirstRowFactorFrom a B = 1 := by
  rw [elimFirstRowFactorFrom_def, elimFirstRowInvFactorFrom_def]; split_ifs with hn
  · rw [← transpose_inj, Matrix.transpose_mul, transpose_one, transpose_biupp,
      transpose_rangeProdAsc]
    have hfun : (fun q ↦ if hq : q + 1 < m then -B.g ⟨0, hn⟩ ⟨q + 1, hq⟩ else (0 : R)) =
        fun q ↦ -(if hq : q + 1 < m then B.g ⟨0, hn⟩ ⟨q + 1, hq⟩ else 0) := by
      funext q; split_ifs <;> simp
    simp only [transpose_elemUpp, hfun]; exact bilow_one_neg_mul_rangeProdDesc_elemLow m _ _ _
  · exact Matrix.mul_one 1
/-- Condensed representation zeroing `B.g 0 j` for `a ≤ j < m` while preserving `gBar`. -/
def BDRep.zeroFirstRowFrom {n m : ℕ} {R : Type*} [Zero R] (a : ℕ) (B : BDRep n m R) :
    BDRep n m R where
  gBar := B.gBar
  g := of fun (i : Fin n) (j : Fin m) ↦ if (i : ℕ) = 0 ∧ a ≤ (j : ℕ) then 0 else B.g i j
/-- Definitional expansion of `BDRep.zeroFirstRowFrom`. -/
theorem BDRep.zeroFirstRowFrom_def {n m : ℕ} {R : Type*} [Zero R] (a : ℕ) (B : BDRep n m R) :
    B.zeroFirstRowFrom a = ⟨B.gBar, of fun (i : Fin n) (j : Fin m) ↦
      if (i : ℕ) = 0 ∧ a ≤ (j : ℕ) then 0 else B.g i j⟩ := by rfl
@[simp, grind =] theorem BDRep.zeroFirstRowFrom_gBar {n m : ℕ} {R : Type*} [Zero R] (a : ℕ)
    (B : BDRep n m R) : (B.zeroFirstRowFrom a).gBar = B.gBar := by rfl
@[simp, grind =] theorem BDRep.zeroFirstRowFrom_g {n m : ℕ} {R : Type*} [Zero R] (a : ℕ)
    (B : BDRep n m R) (i : Fin n) (j : Fin m) :
    (B.zeroFirstRowFrom a).g i j = if (i : ℕ) = 0 ∧ a ≤ (j : ℕ) then 0 else B.g i j := by rfl
/-- When `1 ≤ a` and `B.HasUnitFirstRowBarFrom a` holds,
`(B.zeroFirstRowFrom a).eval = B.eval * elimFirstRowFactorFrom a B`. -/
theorem BDRep.zeroFirstRowFrom_eval {n m : ℕ} {R : Type*} [CommRing R] {a : ℕ} (ha : 1 ≤ a)
    {B : BDRep n m R} (hB : B.HasUnitFirstRowBarFrom a) :
    (B.zeroFirstRowFrom a).eval = B.eval * elimFirstRowFactorFrom a B := by
  have htr : (B.zeroFirstRowFrom a).transpose = zeroFirstColFrom a B.transpose := rfl
  rw [← transpose_inj, ← BDRep.transpose_eval, htr,
    zeroFirstColFrom_eval ha (fun j i hi hj ↦ hB i j hi hj),
    Matrix.transpose_mul, BDRep.transpose_eval, elimFirstRowFactorFrom_def]
  congr 1; split_ifs with hn
  · rw [transpose_biupp]; rfl
  · rw [transpose_one]
/-- Nonnegativity preservation of `BDRep.zeroFirstRowFrom`. -/
theorem BDRep.zeroFirstRowFrom_isNonneg {n m : ℕ} {R : Type*} [Zero R] [Preorder R] (a : ℕ)
    {B : BDRep n m R} (hB : B.IsNonneg) : (B.zeroFirstRowFrom a).IsNonneg :=
  ⟨hB.1, fun i j ↦ by rw [BDRep.zeroFirstRowFrom_g]; split_ifs; exacts [le_rfl, hB.2 i j]⟩
/-- Unit-normalization preservation of `BDRep.zeroFirstRowFrom`. -/
theorem BDRep.zeroFirstRowFrom_isUnitNormalized {n m : ℕ} {R : Type*} [Zero R] [One R] (a : ℕ)
    {B : BDRep n m R} (hB : B.IsUnitNormalized) : (B.zeroFirstRowFrom a).IsUnitNormalized := hB
/-- Under `B.HasUnitFirstRowBarFrom a`, `B.zeroFirstRowFrom a` satisfies
`HasZeroFirstRowSuperdiagFrom a`. -/
theorem BDRep.zeroFirstRowFrom_hasZeroFirstRowSuperdiagFrom {n m : ℕ} {R : Type*} [Zero R] [One R]
    (a : ℕ) {B : BDRep n m R} (hB : B.HasUnitFirstRowBarFrom a) :
    (B.zeroFirstRowFrom a).HasZeroFirstRowSuperdiagFrom a :=
  fun i j hi hj ↦ ⟨hB i j hi hj, by rw [BDRep.zeroFirstRowFrom_g, ite_eq_left ⟨hi, hj⟩]⟩
/-- `BDRep.zeroFirstRowFrom a` preserves `HasZeroFirstColSubdiag` unconditionally. -/
theorem BDRep.zeroFirstRowFrom_hasZeroFirstColSubdiag {n m : ℕ} {R : Type*} [Zero R] [One R]
    (a : ℕ) {B : BDRep n m R} (hcol : B.HasZeroFirstColSubdiag) :
    (B.zeroFirstRowFrom a).HasZeroFirstColSubdiag :=
  fun i j hj hi ↦ ⟨(hcol i j hj hi).1, by
    rw [BDRep.zeroFirstRowFrom_g, ite_eq_right (by omega)]; exact (hcol i j hj hi).2⟩
private def foldLeftElemUppAsc {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (v : ℕ → R) : ℕ → BDRep n m R → BDRep n m R
  | 0, B => B
  | d + 1, B => foldLeftElemUppAsc v d (leftMulElemUppBD d 1 (v d) B)
private theorem foldLeftElemUppAsc_unit {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (v : ℕ → R) : ∀ d {B : BDRep n m R}, B.IsUnitNormalized →
      (foldLeftElemUppAsc v d B).IsUnitNormalized
  | 0, _, hB => hB
  | d + 1, _, hB => foldLeftElemUppAsc_unit v d (leftMulElemUppBD_isUnitNormalized d 1 (v d) hB)
private theorem foldLeftElemUppAsc_firstCol {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (v : ℕ → R) : ∀ d {B : BDRep n m R}, B.HasZeroFirstColSubdiag →
      (foldLeftElemUppAsc v d B).HasZeroFirstColSubdiag
  | 0, _, hcol => hcol
  | d + 1, _, hcol =>
    foldLeftElemUppAsc_firstCol v d
      (fun i j hj hi ↦ leftMulElemUppBD_firstCol_subdiag d 1 (v d) hcol i j hj hi)
private theorem foldLeftElemUppAsc_spec {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (v : ℕ → R) :
    ∀ d, (∀ q < d, 0 ≤ v q) → ∀ {B : BDRep n m R}, B.IsNonneg →
      (foldLeftElemUppAsc v d B).IsNonneg ∧
        (foldLeftElemUppAsc v d B).eval =
          rangeProdAsc 0 d (fun q ↦ elemUpp n q 1 (v q)) * B.eval
  | 0, _, _, hB => ⟨hB, by simp [foldLeftElemUppAsc]⟩
  | d + 1, hv, B, hB => by
    have hvd : 0 ≤ v d := hv d (Nat.lt_succ_self d)
    have hstep := leftMulElemUppBD_isNonneg d zero_le_one hvd hB
    obtain ⟨h_nn, h_ev⟩ := foldLeftElemUppAsc_spec v d (fun q hq ↦ hv q (by omega)) hstep
    refine ⟨h_nn, ?_⟩; dsimp [foldLeftElemUppAsc]
    rw [h_ev, leftMulElemUppBD_eval d zero_le_one hvd hB, ← Matrix.mul_assoc,
      ← rangeProdAsc_succ_right (Nat.zero_le d)]
/-- Subtraction-free left-absorption of `elimFirstRowInvFactorFrom 1 B₂` into `B₁`. -/
def absorbRowElimLeftBD {n₀ r m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (B₂ : BDRep n₀ r R) (B₁ : BDRep r m R) : BDRep r m R :=
  if hn₀ : 0 < n₀ then
    foldLeftElemUppAsc (fun q ↦ if hq : q + 1 < r then B₂.g ⟨0, hn₀⟩ ⟨q + 1, hq⟩ else 0) (r - 1) B₁
  else B₁
/-- Unit-normalization preservation of `absorbRowElimLeftBD`. -/
theorem absorbRowElimLeftBD_isUnitNormalized {n₀ r m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (B₂ : BDRep n₀ r R) {B₁ : BDRep r m R} (hB₁ : B₁.IsUnitNormalized) :
    (absorbRowElimLeftBD B₂ B₁).IsUnitNormalized := by
  dsimp [absorbRowElimLeftBD]; split_ifs
  exacts [foldLeftElemUppAsc_unit _ (r - 1) hB₁, hB₁]
/-- Preservation of `HasZeroFirstColSubdiag` on `B₁` by `absorbRowElimLeftBD B₂ B₁`. -/
theorem absorbRowElimLeftBD_hasZeroFirstColSubdiag {n₀ r m : ℕ} {R : Type*}
    [Field R] [DecidableEq R] (B₂ : BDRep n₀ r R) {B₁ : BDRep r m R}
    (hcol : B₁.HasZeroFirstColSubdiag) :
    (absorbRowElimLeftBD B₂ B₁).HasZeroFirstColSubdiag := by
  dsimp [absorbRowElimLeftBD]; split_ifs
  exacts [foldLeftElemUppAsc_firstCol _ (r - 1) hcol, hcol]
/-- Nonnegativity preservation of `absorbRowElimLeftBD`. -/
theorem absorbRowElimLeftBD_isNonneg {n₀ r m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {B₂ : BDRep n₀ r R} (hB₂ : B₂.IsNonneg) {B₁ : BDRep r m R} (hB₁ : B₁.IsNonneg) :
    (absorbRowElimLeftBD B₂ B₁).IsNonneg := by
  dsimp [absorbRowElimLeftBD]; split_ifs with hn₀
  · exact (foldLeftElemUppAsc_spec _ (r - 1)
      (fun q _ ↦ by split_ifs; exacts [hB₂.2 _ _, le_rfl]) hB₁).1
  · exact hB₁
/-- Matrix evaluation identity for `absorbRowElimLeftBD`. -/
theorem absorbRowElimLeftBD_eval {n₀ r m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {B₂ : BDRep n₀ r R} (hB₂ : B₂.IsNonneg) {B₁ : BDRep r m R} (hB₁ : B₁.IsNonneg) :
    (absorbRowElimLeftBD B₂ B₁).eval = elimFirstRowInvFactorFrom 1 B₂ * B₁.eval := by
  dsimp [absorbRowElimLeftBD]; rw [elimFirstRowInvFactorFrom_def, Nat.sub_self]; split_ifs with hn₀
  · exact (foldLeftElemUppAsc_spec _ (r - 1)
      (fun q _ ↦ by split_ifs; exacts [hB₂.2 _ _, le_rfl]) hB₁).2
  · rw [Matrix.one_mul]
/-- Exact product preservation across first-row elimination and left absorption. -/
theorem zeroFirstRowFrom_mul_absorbRowElimLeftBD_eval {n₀ r m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {B₂ : BDRep n₀ r R} (hB₂ : B₂.IsNonneg) (hbar : B₂.HasUnitFirstRowBarFrom 1)
    {B₁ : BDRep r m R} (hB₁ : B₁.IsNonneg) :
    (B₂.zeroFirstRowFrom 1).eval * (absorbRowElimLeftBD B₂ B₁).eval = B₂.eval * B₁.eval := by
  rw [B₂.zeroFirstRowFrom_eval le_rfl hbar, absorbRowElimLeftBD_eval hB₂ hB₁, Matrix.mul_assoc,
    ← Matrix.mul_assoc (elimFirstRowFactorFrom 1 B₂), elimFirstRowFactorFrom_mul_inv,
    Matrix.one_mul]

end FirstColRowElim

end Papers.arxiv_2510_10502
